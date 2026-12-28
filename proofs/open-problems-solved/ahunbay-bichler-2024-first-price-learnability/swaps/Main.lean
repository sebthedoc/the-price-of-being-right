/- theorem_C        no swap regret and (J) force b_i = beta(t_i) almost surely
  logconcave_nsr   log-concave laws            power_nsr   F(x) = x^k for every k > 0
  ratio_nsr        the laws of Theorem A       usual_NSR   non-vacuity -/
import Mathlib

/-! `k+1` bidders (`k ≥ 1`).  Outcome `ω = (s, x)`: `s` the common signal, `x i = (type, own randomness)`
of bidder `i`; types uniform on (0,1), everything independent: `μ = σ ⊗ ⊗ᵢ (τ ⊗ ρ)`. -/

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

/-! ## 1. The level inequality -/

lemma amgm {k : ℕ} (y : Fin (k+1) → ℝ) (hy : ∀ i, 0 ≤ y i) :
    ∏ i, y i ≤ (∑ i, y i ^ (k+1)) / (k+1) := by
  have h := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ : Fin (k+1) => ((k:ℝ)+1)⁻¹)
    (fun i => y i ^ (k+1)) (fun _ _ => by positivity)
    (by simp; field_simp) (fun i _ => pow_nonneg (hy i) _)
  have e : ∀ i, (y i ^ (k+1)) ^ (((k:ℝ)+1)⁻¹) = y i := by
    intro i
    have := Real.pow_rpow_inv_natCast (hy i) (Nat.succ_ne_zero k)
    push_cast at this; exact this
  simp only [e] at h
  rw [← Finset.mul_sum] at h
  rw [div_eq_inv_mul]; exact h

lemma amgm_eq {k : ℕ} (y : Fin (k+1) → ℝ) (hy : ∀ i, 0 ≤ y i)
    (heq : ∏ i, y i = (∑ i, y i ^ (k+1)) / (k+1)) : ∀ i j, y i = y j := by
  have h := Real.geom_mean_eq_arith_mean_weighted_iff_of_pos' Finset.univ (fun _ : Fin (k+1) => ((k:ℝ)+1)⁻¹)
    (fun i => y i ^ (k+1)) (fun _ _ => by positivity)
    (by simp; field_simp) (fun i _ => pow_nonneg (hy i) _)
  have e : ∀ i, (y i ^ (k+1)) ^ (((k:ℝ)+1)⁻¹) = y i := by
    intro i
    have := Real.pow_rpow_inv_natCast (hy i) (Nat.succ_ne_zero k)
    push_cast at this; exact this
  simp only [e] at h
  have h' := h.1 (by rw [← Finset.mul_sum, ← div_eq_inv_mul]; exact heq)
  intro i j
  have := (h' i (Finset.mem_univ _)).trans (h' j (Finset.mem_univ _)).symm
  exact (pow_left_inj₀ (hy i) (hy j) (Nat.succ_ne_zero k)).1 this

/-- The majorant used in place of Hoelder. -/
noncomputable def φ (k : ℕ) (c x : ℝ) : ℝ := (x^2)⁻¹ * (min (x/c) 1)^(k+1)

lemma inv_sq_rpow {x : ℝ} (hx : 0 < x) : x ^ (-2:ℝ) = (x^2)⁻¹ := by
  rw [Real.rpow_neg hx.le]; norm_num

lemma integrableOn_inv_sq {c : ℝ} (hc : 0 < c) : IntegrableOn (fun x : ℝ => (x^2)⁻¹) (Ioi c) := by
  refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hc).congr_fun ?_ measurableSet_Ioi
  intro x hx; exact inv_sq_rpow (lt_trans hc hx)

lemma integral_inv_sq {c : ℝ} (hc : 0 < c) : ∫ x in Ioi c, (x^2)⁻¹ = c⁻¹ := by
  have h := integral_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hc
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun x : ℝ => (x^2)⁻¹)
    (fun x hx => inv_sq_rpow (lt_trans hc hx))] at h
  rw [h]; norm_num [Real.rpow_neg_one]

lemma φ_low {k : ℕ} (hk : 1 ≤ k) {c x : ℝ} (hc : 0 < c) (hx : x ∈ Ioc 0 c) :
    φ k c x = x^(k-1) / c^(k+1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m+1 := ⟨k-1, by omega⟩
  have h1 : x / c ≤ 1 := (div_le_one hc).2 hx.2
  have hx0 : x ≠ 0 := hx.1.ne'
  unfold φ
  rw [min_eq_left h1, div_pow]
  simp only [Nat.add_sub_cancel]
  field_simp
  ring

lemma φ_high {k : ℕ} {c x : ℝ} (hc : 0 < c) (hx : x ∈ Ioi c) : φ k c x = (x^2)⁻¹ := by
  have h1 : 1 ≤ x / c := (one_le_div hc).2 (le_of_lt hx)
  unfold φ; rw [min_eq_right h1, one_pow, mul_one]

lemma φ_int {k : ℕ} (hk : 1 ≤ k) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (φ k c) (Ioi 0) ∧ ∫ x in Ioi 0, φ k c x = ((k:ℝ)+1) / (k * c) := by
  have hU : Ioc 0 c ∪ Ioi c = Ioi (0:ℝ) := Ioc_union_Ioi_eq_Ioi hc.le
  have i1 : IntegrableOn (φ k c) (Ioc 0 c) := by
    refine IntegrableOn.congr_fun ?_ (fun x hx => (φ_low hk hc hx).symm) measurableSet_Ioc
    exact ((continuous_pow (k-1)).div_const _).integrableOn_Ioc
  have i2 : IntegrableOn (φ k c) (Ioi c) :=
    (integrableOn_inv_sq hc).congr_fun (fun x hx => (φ_high hc hx).symm) measurableSet_Ioi
  refine ⟨hU ▸ i1.union i2, ?_⟩
  rw [← hU, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi i1 i2,
    setIntegral_congr_fun measurableSet_Ioc (fun x hx => φ_low hk hc hx),
    setIntegral_congr_fun measurableSet_Ioi (fun x hx => φ_high hc hx),
    integral_inv_sq hc, ← intervalIntegral.integral_of_le hc.le,
    intervalIntegral.integral_div, integral_pow]
  obtain ⟨m, rfl⟩ : ∃ m, k = m+1 := ⟨k-1, by omega⟩
  have hc0 : c ≠ 0 := hc.ne'
  have hm : ((m:ℝ)+1) ≠ 0 := by positivity
  simp only [Nat.add_sub_cancel, zero_pow (Nat.succ_ne_zero m), sub_zero]
  push_cast
  field_simp
  ring

/-- `Σᵢ ∏_{j≠i} cⱼ`. -/
noncomputable def esum {k : ℕ} (c : Fin (k+1) → ℝ) : ℝ := ∑ i, ∏ j ∈ Finset.univ.erase i, c j

noncomputable def Φ {k : ℕ} (c : Fin (k+1) → ℝ) (x : ℝ) : ℝ :=
  (∏ i, c i) / (k+1) * ∑ i, φ k (c i) x

lemma Φ_int {k : ℕ} (hk : 1 ≤ k) {c : Fin (k+1) → ℝ} (hc : ∀ i, 0 < c i) :
    IntegrableOn (Φ c) (Ioi 0) ∧ ∫ x in Ioi 0, Φ c x = esum c / k := by
  have hi : ∀ i, IntegrableOn (φ k (c i)) (Ioi 0) := fun i => (φ_int hk (hc i)).1
  refine ⟨?_, ?_⟩
  · exact (integrable_finsetSum _ (fun i _ => hi i)).const_mul _
  · unfold Φ
    rw [integral_const_mul, integral_finsetSum _ (fun i _ => hi i)]
    simp only [(φ_int hk (hc _)).2]
    have hk0 : (k:ℝ) ≠ 0 := by positivity
    have e : ∀ i, (∏ j, c j) / (k+1) * (((k:ℝ)+1) / (k * c i))
        = (∏ j ∈ Finset.univ.erase i, c j) / k := by
      intro i
      rw [← Finset.mul_prod_erase Finset.univ c (Finset.mem_univ i)]
      have := (hc i).ne'
      have h1 : (k:ℝ)+1 ≠ 0 := by positivity
      field_simp
    rw [Finset.mul_sum, Finset.sum_congr rfl (fun i _ => e i), esum, Finset.sum_div]

lemma min_prod_le_Φ {k : ℕ} {c : Fin (k+1) → ℝ} (hc : ∀ i, 0 < c i) {x : ℝ} (hx : 0 < x) :
    (x^2)⁻¹ * ∏ i, min x (c i) ≤ Φ c x := by
  have e : ∀ i, min x (c i) = c i * min (x / c i) 1 := by
    intro i
    rw [mul_min_of_nonneg _ _ (hc i).le, mul_one, mul_div_cancel₀ _ (hc i).ne']
  simp only [e, Finset.prod_mul_distrib]
  have h := amgm (fun i => min (x / c i) 1)
    (fun i => le_min (div_nonneg hx.le (hc i).le) zero_le_one)
  have hP : 0 ≤ ∏ i, c i := Finset.prod_nonneg (fun i _ => (hc i).le)
  have h2 : (x^2)⁻¹ * ((∏ i, c i) * ∏ i, min (x / c i) 1)
      ≤ (x^2)⁻¹ * ((∏ i, c i) * ((∑ i, (min (x / c i) 1)^(k+1)) / (k+1))) := by
    apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hP) (by positivity)
  refine h2.trans_eq ?_
  unfold Φ φ
  rw [← Finset.mul_sum]; ring

/-- Level inequality with its equality case.  `F i x` plays the role of `∫₀^{min x 1} cᵢ`. -/
lemma level {k : ℕ} (hk : 1 ≤ k) (c : Fin (k+1) → ℝ) (hc0 : ∀ i, 0 ≤ c i)
    (F : Fin (k+1) → ℝ → ℝ) (hFm : ∀ i, Monotone (F i)) (hF0 : ∀ i x, 0 ≤ F i x)
    (hFc : ∀ i x, 0 < x → F i x ≤ min x (c i)) :
    IntegrableOn (fun x => (x^2)⁻¹ * ∏ i, F i x) (Ioi 0) ∧
    (k:ℝ) * (∫ x in Ioi 0, (x^2)⁻¹ * ∏ i, F i x) ≤ esum c ∧
    ((k:ℝ) * (∫ x in Ioi 0, (x^2)⁻¹ * ∏ i, F i x) = esum c →
      ((∀ i, 0 < c i) → ∀ i, c i = c 0 ∧ F i (c 0) = c 0) ∧
      (∀ i, c i = 0 → ∃ j, j ≠ i ∧ c j = 0)) := by
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hes : 0 ≤ esum c :=
    Finset.sum_nonneg (fun i _ => Finset.prod_nonneg (fun j _ => hc0 j))
  have hmeas : AEStronglyMeasurable (fun x => (x^2)⁻¹ * ∏ i, F i x) (volume.restrict (Ioi 0)) := by
    have : Measurable (fun x => (x^2)⁻¹ * ∏ i, F i x) :=
      ((measurable_id.pow_const 2).inv).mul
        (Finset.measurable_prod _ (fun i _ => (hFm i).measurable))
    exact this.aestronglyMeasurable
  by_cases hpos : ∀ i, 0 < c i
  swap
  · push Not at hpos
    obtain ⟨i0, hi0⟩ := hpos
    have hci : c i0 = 0 := le_antisymm hi0 (hc0 i0)
    have hz : ∀ x ∈ Ioi (0:ℝ), (x^2)⁻¹ * ∏ i, F i x = 0 := by
      intro x hx
      have : F i0 x = 0 := le_antisymm
        ((hFc i0 x hx).trans ((min_le_right _ _).trans hci.le)) (hF0 i0 x)
      rw [Finset.prod_eq_zero (Finset.mem_univ i0) this, mul_zero]
    have hint : ∫ x in Ioi 0, (x^2)⁻¹ * ∏ i, F i x = 0 := by
      rw [setIntegral_congr_fun measurableSet_Ioi hz]; simp
    refine ⟨integrableOn_zero.congr_fun (fun x hx => (hz x hx).symm) measurableSet_Ioi,
      by rw [hint, mul_zero]; exact hes, fun heq => ⟨fun h => absurd (h i0) (by rw [hci]; simp), ?_⟩⟩
    intro i hi
    rw [hint, mul_zero] at heq
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => Finset.prod_nonneg (fun j _ => hc0 j))).1 heq.symm i (Finset.mem_univ i)
    obtain ⟨j, hj, hj0⟩ := Finset.prod_eq_zero_iff.1 h0
    exact ⟨j, (Finset.mem_erase.1 hj).1, hj0⟩
  have hle : ∀ x ∈ Ioi (0:ℝ), (x^2)⁻¹ * ∏ i, F i x ≤ (x^2)⁻¹ * ∏ i, min x (c i) := by
    intro x hx
    exact mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod₀ (fun i _ => hF0 i x) (fun i _ => hFc i x hx)) (by positivity)
  have hle2 : ∀ x ∈ Ioi (0:ℝ), (x^2)⁻¹ * ∏ i, F i x ≤ Φ c x :=
    fun x hx => (hle x hx).trans (min_prod_le_Φ hpos hx)
  have hΦ := Φ_int hk hpos
  have hint : IntegrableOn (fun x => (x^2)⁻¹ * ∏ i, F i x) (Ioi 0) := by
    refine Integrable.mono' hΦ.1 hmeas ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall (fun x hx => ?_))
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (Finset.prod_nonneg (fun i _ => hF0 i x)))]
    exact hle2 x hx
  have hI : (∫ x in Ioi 0, (x^2)⁻¹ * ∏ i, F i x) ≤ esum c / k :=
    hΦ.2 ▸ setIntegral_mono_on hint hΦ.1 measurableSet_Ioi hle2
  refine ⟨hint, by rw [le_div_iff₀ hk0] at hI; linarith, fun heq => ?_⟩
  refine ⟨fun _ => ?_, fun i hi => absurd (hpos i) (by rw [hi]; simp)⟩
  have hae : ∀ᵐ x ∂(volume.restrict (Ioi (0:ℝ))), (x^2)⁻¹ * ∏ i, F i x = Φ c x := by
    have h0 : ∫ x in Ioi 0, (Φ c x - (x^2)⁻¹ * ∏ i, F i x) = 0 := by
      rw [integral_sub hΦ.1 hint, hΦ.2, ← heq]; field_simp; ring
    have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] fun x => Φ c x - (x^2)⁻¹ * ∏ i, F i x :=
      (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall
        (fun x hx => sub_nonneg.2 (hle2 x hx)))
    have := (integral_eq_zero_iff_of_nonneg_ae hnn (hΦ.1.sub hint)).1 h0
    filter_upwards [this] with x hx
    simp only [Pi.zero_apply, sub_eq_zero] at hx; exact hx.symm
  have pick : ∀ a b : ℝ, 0 ≤ a → a < b →
      ∃ x ∈ Ioo a b, (x^2)⁻¹ * ∏ i, F i x = Φ c x := by
    intro a b ha hab
    have h1 : ∀ᵐ x ∂(volume.restrict (Ioo a b)), (x^2)⁻¹ * ∏ i, F i x = Φ c x :=
      ae_restrict_of_ae_restrict_of_subset (fun x hx => lt_of_le_of_lt ha hx.1) hae
    haveI : (ae (volume.restrict (Ioo a b))).NeBot := by
      rw [ae_neBot, Ne, Measure.restrict_eq_zero, Real.volume_Ioo, ENNReal.ofReal_eq_zero]
      linarith
    obtain ⟨x, hx, hm⟩ := (h1.and (ae_restrict_mem measurableSet_Ioo)).exists
    exact ⟨x, hm, hx⟩
  obtain ⟨i1, -, hmin⟩ := Finset.exists_min_image Finset.univ c ⟨0, Finset.mem_univ _⟩
  have hceq : ∀ i, c i = c 0 := by
    obtain ⟨x, hx, hxe⟩ := pick 0 (c i1) le_rfl (hpos i1)
    have hx0 : 0 < x := hx.1
    have hxc : ∀ i, x ≤ c i := fun i => hx.2.le.trans (hmin i (Finset.mem_univ _))
    have h1 : (x^2)⁻¹ * ∏ i, min x (c i) = Φ c x :=
      le_antisymm (min_prod_le_Φ hpos hx0) (hxe ▸ hle x hx0)
    have h2 : ∏ i, (x / c i) = (∑ i, (x / c i)^(k+1)) / (k+1) := by
      have e : ∀ i, min (x / c i) 1 = x / c i := fun i =>
        min_eq_left ((div_le_one (hpos i)).2 (hxc i))
      have e' : ∀ i, min x (c i) = c i * (x / c i) := fun i => by
        rw [min_eq_left (hxc i), mul_div_cancel₀ _ (hpos i).ne']
      unfold Φ φ at h1
      rw [Finset.prod_congr rfl (fun i _ => e' i), Finset.prod_mul_distrib] at h1
      simp only [e] at h1
      rw [← Finset.mul_sum] at h1
      have hP : (∏ i, c i) ≠ 0 := (Finset.prod_pos (fun i _ => hpos i)).ne'
      have hx2 : (x^2)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ hx0.ne')
      have h3 : ((x^2)⁻¹ * ∏ i, c i) * ∏ i, (x / c i)
          = ((x^2)⁻¹ * ∏ i, c i) * ((∑ i, (x / c i)^(k+1)) / (k+1)) := by
        rw [mul_assoc, h1]; ring
      exact mul_left_cancel₀ (mul_ne_zero hx2 hP) h3
    intro i
    have := amgm_eq (fun i => x / c i) (fun i => div_nonneg hx0.le (hpos i).le) h2 i 0
    have a := (hpos i).ne'
    have b := (hpos 0).ne'
    rw [div_eq_div_iff a b] at this
    exact (mul_left_cancel₀ hx0.ne' this).symm
  intro i
  refine ⟨hceq i, le_antisymm ?_ ?_⟩
  · exact (hFc i (c 0) (hpos 0)).trans (min_le_left _ _)
  · refine le_of_forall_lt_imp_le_of_dense (fun a ha => ?_)
    obtain ⟨x, hx, hxe⟩ := pick (max a 0) (c 0) (le_max_right _ _) (max_lt ha (hpos 0))
    have hx0 : 0 < x := lt_of_le_of_lt (le_max_right _ _) hx.1
    have h1 : (x^2)⁻¹ * ∏ i, F i x = (x^2)⁻¹ * ∏ i, min x (c i) :=
      le_antisymm (hle x hx0) (hxe ▸ min_prod_le_Φ hpos hx0)
    have h2 : ∏ i, F i x = ∏ i, min x (c i) :=
      mul_left_cancel₀ (inv_ne_zero (pow_ne_zero _ hx0.ne')) h1
    have hFx : F i x = min x (c i) := by
      by_contra hne
      have hlt : F i x < min x (c i) := lt_of_le_of_ne (hFc i x hx0) hne
      have : ∏ j, F j x < ∏ j, min x (c j) := by
        by_cases hz : ∃ j, F j x = 0
        · obtain ⟨j, hj⟩ := hz
          rw [Finset.prod_eq_zero (Finset.mem_univ j) hj]
          exact Finset.prod_pos (fun j _ => lt_min hx0 (hpos j))
        · push Not at hz
          exact Finset.prod_lt_prod₀ (fun j _ => lt_of_le_of_ne (hF0 j x) (hz j).symm)
            (fun j _ => hFc j x hx0) ⟨i, Finset.mem_univ _, hlt⟩
      exact this.ne h2
    rw [hceq i, min_eq_left hx.2.le] at hFx
    calc a ≤ x := (le_max_left _ _).trans hx.1.le
      _ = F i x := hFx.symm
      _ ≤ F i (c 0) := hFm i hx.2.le

/-! ## 2. The model -/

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

/-! ### The formula `1/t_max = ∫ x⁻² 1{t_max ≤ x} dx` -/

lemma lint_inv_sq_Ici {m : ℝ} (hm : 0 < m) :
    ∫⁻ x in Ioi 0, (Ici m).indicator (fun x => ENNReal.ofReal ((x^2)⁻¹)) x = ENNReal.ofReal m⁻¹ := by
  rw [setLIntegral_indicator measurableSet_Ici]
  have : Ici m ∩ Ioi 0 = Ici m := inter_eq_left.2 (fun x hx => lt_of_lt_of_le hm hx)
  rw [this, setLIntegral_congr Ioi_ae_eq_Ici.symm,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_inv_sq hm)
      (Eventually.of_forall (fun x => by positivity)), integral_inv_sq hm]

/-- `F(x) = P(own draw in A and type ≤ x)`. -/
noncomputable def Fm (A : Set (ℝ × R)) (x : ℝ) : ℝ := (ν ρ).real (A ∩ {z | z.1 ≤ x})

lemma Fm_mono (A : Set (ℝ × R)) : Monotone (Fm ρ A) := by
  intro x y h
  exact measureReal_mono (inter_subset_inter_right _ (fun z (hz : z.1 ≤ x) => le_trans hz h))

lemma Fm_bound (A : Set (ℝ × R)) {x : ℝ} (hx : 0 < x) : Fm ρ A x ≤ min x ((ν ρ).real A) := by
  refine le_min ?_ (measureReal_mono inter_subset_left)
  have h : Fm ρ A x ≤ (ν ρ).real {z | z.1 ≤ x} := measureReal_mono inter_subset_right
  refine h.trans ?_
  rw [Measure.real, ν_fst_le ρ hx, ENNReal.toReal_ofReal (le_min hx.le zero_le_one)]
  exact min_le_left _ _

/-- `E[1{every bidder i draws in A i} / t_max]`. -/
noncomputable def E1 (A : Fin (k+1) → Set (ℝ × R)) : ℝ≥0∞ :=
  ∫⁻ x, (univ.pi A).indicator
    (fun x => ENNReal.ofReal (tm (Finset.univ_nonempty (α := Fin (k+1))) x)⁻¹) x ∂(π ρ k)

lemma E1_eq (A : Fin (k+1) → Set (ℝ × R)) (hA : ∀ i, MeasurableSet (A i)) :
    E1 ρ A = ∫⁻ y in Ioi 0, ENNReal.ofReal ((y^2)⁻¹ * ∏ i, Fm ρ (A i) y) := by
  set T : (Fin (k+1) → ℝ × R) → ℝ := tm (Finset.univ_nonempty (α := Fin (k+1))) with hT
  have hTm : Measurable T := tm_meas _
  have hP : MeasurableSet (univ.pi A) := MeasurableSet.univ_pi hA
  have h1 : E1 ρ A = ∫⁻ x, (∫⁻ y in Ioi 0, (univ.pi A).indicator
      (fun x => (Ici (T x)).indicator (fun y => ENNReal.ofReal ((y^2)⁻¹)) y) x) ∂(π ρ k) := by
    refine lintegral_congr_ae ?_
    filter_upwards [types_ae (k := k) ρ] with x hx
    have hpos : 0 < T x :=
      lt_of_lt_of_le (hx 0).1 (Finset.le_sup' (fun j => (x j).1) (Finset.mem_univ 0))
    by_cases h : x ∈ univ.pi A
    · simp only [indicator_of_mem h]
      rw [lint_inv_sq_Ici hpos]
    · simp only [indicator_of_notMem h, lintegral_zero]
  have hm : Measurable (Function.uncurry fun (x : Fin (k+1) → ℝ × R) (y : ℝ) =>
      (univ.pi A).indicator
        (fun x => (Ici (T x)).indicator (fun y => ENNReal.ofReal ((y^2)⁻¹)) y) x) := by
    have e : (Function.uncurry fun (x : Fin (k+1) → ℝ × R) (y : ℝ) =>
        (univ.pi A).indicator
          (fun x => (Ici (T x)).indicator (fun y => ENNReal.ofReal ((y^2)⁻¹)) y) x)
        = ({w : (Fin (k+1) → ℝ × R) × ℝ | w.1 ∈ univ.pi A} ∩ {w | T w.1 ≤ w.2}).indicator
            (fun w => ENNReal.ofReal ((w.2^2)⁻¹)) := by
      funext ⟨x, y⟩
      show (univ.pi A).indicator
          (fun x => (Ici (T x)).indicator (fun y => ENNReal.ofReal ((y^2)⁻¹)) y) x = _
      by_cases h : x ∈ univ.pi A
      · by_cases h' : T x ≤ y
        · rw [indicator_of_mem h, indicator_of_mem (show y ∈ Ici (T x) from h'),
            indicator_of_mem (show (x, y) ∈ ({w : (Fin (k+1) → ℝ × R) × ℝ | w.1 ∈ univ.pi A}
              ∩ {w | T w.1 ≤ w.2}) from ⟨h, h'⟩)]
        · rw [indicator_of_mem h, indicator_of_notMem (show y ∉ Ici (T x) from h'),
            indicator_of_notMem (show (x, y) ∉ ({w : (Fin (k+1) → ℝ × R) × ℝ | w.1 ∈ univ.pi A}
              ∩ {w | T w.1 ≤ w.2}) from fun hw => h' hw.2)]
      · rw [indicator_of_notMem h, indicator_of_notMem (show (x, y) ∉ ({w : (Fin (k+1) → ℝ × R) × ℝ | w.1 ∈ univ.pi A}
              ∩ {w | T w.1 ≤ w.2}) from fun hw => h hw.1)]
    rw [e]
    exact (((measurable_snd.pow_const 2).inv).ennreal_ofReal).indicator
      ((measurable_fst hP).inter (measurableSet_le (hTm.comp measurable_fst) measurable_snd))
  rw [h1, lintegral_lintegral_swap hm.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi (fun y hy => ?_)
  have e : ∀ x : Fin (k+1) → ℝ × R, (univ.pi A).indicator
      (fun x => (Ici (T x)).indicator (fun y => ENNReal.ofReal ((y^2)⁻¹)) y) x
      = (univ.pi fun i => A i ∩ {z | z.1 ≤ y}).indicator
          (fun _ => ENNReal.ofReal ((y^2)⁻¹)) x := by
    intro x
    have hiff : x ∈ univ.pi (fun i => A i ∩ {z | z.1 ≤ y}) ↔ x ∈ univ.pi A ∧ T x ≤ y := by
      simp only [mem_univ_pi, mem_inter_iff, mem_setOf_eq, forall_and, hT, tm, Finset.sup'_le_iff,
        Finset.mem_univ, true_implies]
    by_cases h : x ∈ univ.pi A
    · by_cases h' : T x ≤ y
      · rw [indicator_of_mem h, indicator_of_mem (show y ∈ Ici (T x) from h'),
          indicator_of_mem (hiff.2 ⟨h, h'⟩)]
      · rw [indicator_of_mem h, indicator_of_notMem (show y ∉ Ici (T x) from h'),
          indicator_of_notMem (fun hw => h' (hiff.1 hw).2)]
    · rw [indicator_of_notMem h, indicator_of_notMem (fun hw => h (hiff.1 hw).1)]
  have hQ : MeasurableSet (univ.pi fun i => A i ∩ {z : ℝ × R | z.1 ≤ y}) :=
    MeasurableSet.univ_pi (fun i => (hA i).inter (measurableSet_le measurable_fst measurable_const))
  simp only [e]
  rw [lintegral_indicator_const hQ, π, Measure.pi_pi,
    ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ (y^2)⁻¹),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => by exact measureReal_nonneg)]
  congr 1
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [Fm, ofReal_measureReal]

/-- `E1` as a real integral, with the bound and the equality case. -/
lemma E1_facts (hk : 1 ≤ k) (A : Fin (k+1) → Set (ℝ × R)) (hA : ∀ i, MeasurableSet (A i)) :
    E1 ρ A = ENNReal.ofReal (∫ y in Ioi 0, (y^2)⁻¹ * ∏ i, Fm ρ (A i) y) ∧
    (k:ℝ) * (E1 ρ A).toReal ≤ esum (fun i => (ν ρ).real (A i)) ∧
    ((k:ℝ) * (E1 ρ A).toReal = esum (fun i => (ν ρ).real (A i)) →
      ((∀ i, 0 < (ν ρ).real (A i)) → ∀ i, (ν ρ).real (A i) = (ν ρ).real (A 0) ∧
          Fm ρ (A i) ((ν ρ).real (A 0)) = (ν ρ).real (A 0)) ∧
      (∀ i, (ν ρ).real (A i) = 0 → ∃ j, j ≠ i ∧ (ν ρ).real (A j) = 0)) := by
  have L := level hk (fun i => (ν ρ).real (A i)) (fun i => measureReal_nonneg)
    (fun i => Fm ρ (A i)) (fun i => Fm_mono ρ (A i)) (fun i x => measureReal_nonneg)
    (fun i x hx => Fm_bound ρ (A i) hx)
  have hnn : ∀ y ∈ Ioi (0:ℝ), 0 ≤ (y^2)⁻¹ * ∏ i, Fm ρ (A i) y := fun y _ =>
    mul_nonneg (by positivity) (Finset.prod_nonneg (fun i _ => measureReal_nonneg))
  have h1 : E1 ρ A = ENNReal.ofReal (∫ y in Ioi 0, (y^2)⁻¹ * ∏ i, Fm ρ (A i) y) := by
    rw [E1_eq ρ A hA]
    exact (ofReal_integral_eq_lintegral_ofReal L.1
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hnn))).symm
  have h2 : (E1 ρ A).toReal = ∫ y in Ioi 0, (y^2)⁻¹ * ∏ i, Fm ρ (A i) y := by
    rw [h1, ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi hnn)]
  exact ⟨h1, h2 ▸ L.2.1, h2 ▸ L.2.2⟩

/-- `E[1/t_max] = (k+1)/k`. -/
lemma E1_univ (hk : 1 ≤ k) :
    E1 ρ (fun _ : Fin (k+1) => univ) = ENNReal.ofReal (((k:ℝ)+1)/k) := by
  have hF : ∀ y ∈ Ioi (0:ℝ), (y^2)⁻¹ * ∏ _i : Fin (k+1), Fm ρ univ y = φ k 1 y := by
    intro y hy
    have : Fm ρ univ y = min y 1 := by
      rw [Fm, univ_inter, Measure.real, ν_fst_le ρ hy,
        ENNReal.toReal_ofReal (le_min (le_of_lt hy) zero_le_one)]
    simp only [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin, φ, div_one]
  have hφ := φ_int hk (c := 1) one_pos
  rw [(E1_facts ρ hk _ (fun _ => MeasurableSet.univ)).1,
    setIntegral_congr_fun measurableSet_Ioi hF, hφ.2, mul_one]

/-! ## 3. The key inequality (K) -/

variable (hk : 1 ≤ k)

namespace Play

/-- Own draws with which bidder `i` bids below `z`, given the signal `s`. -/
def A (s : S) (z : ℝ) (i : Fin (k+1)) : Set (ℝ × R) := {y | G.B i (s, y) < z}
noncomputable def c (s : S) (z : ℝ) (i : Fin (k+1)) : ℝ := (ν ρ).real (G.A s z i)

lemma Am (s : S) (z : ℝ) (i : Fin (k+1)) : MeasurableSet (G.A s z i) :=
  measurableSet_lt ((G.hBm i).comp measurable_prodMk_left) measurable_const

lemma pr_below (s : S) (z : ℝ) (J : Finset (Fin (k+1))) :
    (π ρ k).real {x | ∀ j ∈ J, x j ∈ G.A s z j} = ∏ j ∈ J, G.c ρ s z j := by
  have : {x : Fin (k+1) → ℝ × R | ∀ j ∈ J, x j ∈ G.A s z j}
      = univ.pi (fun j => if j ∈ J then G.A s z j else univ) := by
    ext x; simp only [mem_setOf_eq, mem_univ_pi]
    constructor
    · intro h j; split
      · exact h j ‹_›
      · trivial
    · intro h j hj; have := h j; rwa [if_pos hj] at this
  rw [this, Measure.real, π, Measure.pi_pi, ENNReal.toReal_prod]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ J)]
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [Finset.prod_eq_one (s := Finset.univ.filter (· ∉ J)), mul_one]
  · exact Finset.prod_congr rfl (fun j hj => by rw [if_pos hj]; rfl)
  · intro j hj
    rw [if_neg (Finset.mem_filter.1 hj).2, measure_univ, ENNReal.toReal_one]

/-- `E[1{z ≤ p}/t_max | s]`. -/
noncomputable def Ktop (s : S) (z : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, {x | z ≤ G.p (s, x)}.indicator
    (fun x => ENNReal.ofReal (tm (Finset.univ_nonempty (α := Fin (k+1))) x)⁻¹) x ∂(π ρ k)

/-- `Σᵢ P(M_i ≥ z | s)`. -/
noncomputable def Kbot (s : S) (z : ℝ) : ℝ≥0∞ :=
  ∑ i, (π ρ k) {x | z ≤ G.M hk i (s, x)}

lemma level_bids (s : S) (z : ℝ) :
    G.Kbot ρ hk s z ≤ (k:ℝ≥0∞) * G.Ktop ρ s z ∧ G.Ktop ρ s z ≠ ∞ ∧
    (G.Kbot ρ hk s z = (k:ℝ≥0∞) * G.Ktop ρ s z →
      (k:ℝ) * (E1 ρ (G.A s z)).toReal = esum (G.c ρ s z)) := by
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  set f : (Fin (k+1) → ℝ × R) → ℝ≥0∞ :=
    fun x => ENNReal.ofReal (tm (Finset.univ_nonempty (α := Fin (k+1))) x)⁻¹ with hf
  have hfm : Measurable f := ((tm_meas _).inv).ennreal_ofReal
  have hPm : MeasurableSet {x : Fin (k+1) → ℝ × R | z ≤ G.p (s, x)} :=
    measurableSet_le measurable_const (G.pm.comp measurable_prodMk_left)
  have hsplit : G.Ktop ρ s z + E1 ρ (G.A s z) = E1 ρ (fun _ : Fin (k+1) => univ) := by
    have hc : univ.pi (G.A s z) = {x | z ≤ G.p (s, x)}ᶜ := by
      ext x
      simp only [mem_univ_pi, A, mem_setOf_eq, mem_compl_iff, not_le, p, b, Finset.sup'_lt_iff,
        Finset.mem_univ, true_implies]
    unfold Ktop E1
    rw [hc, pi_univ, indicator_univ]
    rw [← lintegral_add_left (hfm.indicator hPm)]
    exact lintegral_congr (fun x => indicator_self_add_compl_apply _ _ _)
  have hF := E1_facts ρ hk (G.A s z) (G.Am s z)
  have h1 : E1 ρ (G.A s z) ≠ ∞ := by rw [hF.1]; exact ENNReal.ofReal_ne_top
  have htot : E1 ρ (fun _ : Fin (k+1) => univ) ≠ ∞ := by
    rw [E1_univ ρ hk]; exact ENNReal.ofReal_ne_top
  have h2 : G.Ktop ρ s z ≠ ∞ :=
    ne_top_of_le_ne_top htot (hsplit ▸ le_self_add)
  have hsplitR : (G.Ktop ρ s z).toReal + (E1 ρ (G.A s z)).toReal = ((k:ℝ)+1)/k := by
    rw [← ENNReal.toReal_add h2 h1, hsplit, E1_univ ρ hk,
      ENNReal.toReal_ofReal (by positivity)]
  have hbot : ∀ i, (π ρ k).real {x | z ≤ G.M hk i (s, x)}
      = 1 - ∏ j ∈ Finset.univ.erase i, G.c ρ s z j := by
    intro i
    have hc : {x : Fin (k+1) → ℝ × R | ∀ j ∈ Finset.univ.erase i, x j ∈ G.A s z j}
        = {x | z ≤ G.M hk i (s, x)}ᶜ := by
      ext x
      simp only [mem_setOf_eq, mem_compl_iff, not_le, M, b, A, Finset.sup'_lt_iff]
    have hm : MeasurableSet {x : Fin (k+1) → ℝ × R | z ≤ G.M hk i (s, x)} :=
      measurableSet_le measurable_const ((G.Mm hk i).comp measurable_prodMk_left)
    have := probReal_compl_eq_one_sub (μ := π ρ k) hm
    rw [← hc, G.pr_below ρ] at this
    linarith
  have hbotR : (G.Kbot ρ hk s z).toReal = ((k:ℝ)+1) - esum (G.c ρ s z) := by
    unfold Kbot
    rw [ENNReal.toReal_sum (fun i _ => measure_ne_top _ _)]
    simp only [← measureReal_def, hbot]
    rw [Finset.sum_sub_distrib]; simp [esum]
  have hbotf : G.Kbot ρ hk s z ≠ ∞ := by
    unfold Kbot; exact ENNReal.sum_ne_top.2 (fun i _ => measure_ne_top _ _)
  have htopf : (k:ℝ≥0∞) * G.Ktop ρ s z ≠ ∞ := ENNReal.mul_ne_top (by simp) h2
  have hR : (k:ℝ) * (G.Ktop ρ s z).toReal = ((k:ℝ)+1) - (k:ℝ) * (E1 ρ (G.A s z)).toReal := by
    have : (G.Ktop ρ s z).toReal = ((k:ℝ)+1)/k - (E1 ρ (G.A s z)).toReal := by linarith
    rw [this, mul_sub, mul_div_cancel₀ _ hk0.ne']
  have hineq : (k:ℝ) * (E1 ρ (G.A s z)).toReal ≤ esum (G.c ρ s z) := hF.2.1
  refine ⟨?_, h2, fun heq => ?_⟩
  · rw [← ENNReal.toReal_le_toReal hbotf htopf, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      hbotR, hR]
    linarith
  · have := congrArg ENNReal.toReal heq
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, hbotR, hR] at this
    linarith

end Play

/-- Layer cake with a weight: `∫∫ 1{z ≤ m} w = ∫ w m`. -/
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

/-- `1/t_max` as a weight. -/
noncomputable def wt (ω : S × (Fin (k+1) → ℝ × R)) : ℝ≥0∞ :=
  ENNReal.ofReal (tm (Finset.univ_nonempty (α := Fin (k+1))) ω.2)⁻¹

lemma wt_meas : Measurable (wt : S × (Fin (k+1) → ℝ × R) → ℝ≥0∞) :=
  (((tm_meas _).comp measurable_snd).inv).ennreal_ofReal

namespace Play

/-- (K), integrated, with the equality case level by level. -/
lemma keyK :
    ∑ i, ∫⁻ ω, ENNReal.ofReal (G.M hk i ω) ∂(μ σ ρ k)
      ≤ (k:ℝ≥0∞) * ∫⁻ ω, wt ω * ENNReal.ofReal (G.p ω) ∂(μ σ ρ k) ∧
    ((∫⁻ ω, wt ω * ENNReal.ofReal (G.p ω) ∂(μ σ ρ k)) ≠ ∞ →
      (k:ℝ≥0∞) * (∫⁻ ω, wt ω * ENNReal.ofReal (G.p ω) ∂(μ σ ρ k))
        ≤ ∑ i, ∫⁻ ω, ENNReal.ofReal (G.M hk i ω) ∂(μ σ ρ k) →
      ∀ᵐ s ∂σ, ∀ᵐ z ∂(volume.restrict (Ioi (0:ℝ))),
        (k:ℝ) * (E1 ρ (G.A s z)).toReal = esum (G.c ρ s z)) := by
  have htop := layer σ ρ G.p G.pm wt wt_meas
  have hbot := fun i => layer σ ρ (G.M hk i) (G.Mm hk i) (fun _ => (1:ℝ≥0∞)) measurable_const
  set ξ := σ.prod (volume.restrict (Ioi (0:ℝ))) with hξ
  have eT : (fun sz : S × ℝ => ∫⁻ x, {x | sz.2 ≤ G.p (sz.1, x)}.indicator
      (fun x => wt (sz.1, x)) x ∂(π ρ k)) = fun sz => G.Ktop ρ sz.1 sz.2 := rfl
  have eB : ∀ i, (fun sz : S × ℝ => ∫⁻ x, {x | sz.2 ≤ G.M hk i (sz.1, x)}.indicator
      (fun _ => (1:ℝ≥0∞)) x ∂(π ρ k)) = fun sz => (π ρ k) {x | sz.2 ≤ G.M hk i (sz.1, x)} := by
    intro i; funext sz
    have hm : MeasurableSet {x : Fin (k+1) → ℝ × R | sz.2 ≤ G.M hk i (sz.1, x)} :=
      measurableSet_le measurable_const ((G.Mm hk i).comp measurable_prodMk_left)
    rw [lintegral_indicator_const hm, one_mul]
  have hTm : Measurable (fun sz : S × ℝ => G.Ktop ρ sz.1 sz.2) := eT ▸ htop.1
  have hBm : ∀ i, Measurable (fun sz : S × ℝ => (π ρ k) {x | sz.2 ≤ G.M hk i (sz.1, x)}) :=
    fun i => eB i ▸ (hbot i).1
  have hKb : Measurable (fun sz : S × ℝ => G.Kbot ρ hk sz.1 sz.2) := by
    unfold Kbot; exact Finset.measurable_sum _ (fun i _ => hBm i)
  have iT : ∫⁻ sz, G.Ktop ρ sz.1 sz.2 ∂ξ = ∫⁻ ω, wt ω * ENNReal.ofReal (G.p ω) ∂(μ σ ρ k) := by
    rw [← eT]; exact htop.2
  have iB : ∫⁻ sz, G.Kbot ρ hk sz.1 sz.2 ∂ξ
      = ∑ i, ∫⁻ ω, ENNReal.ofReal (G.M hk i ω) ∂(μ σ ρ k) := by
    unfold Kbot
    rw [lintegral_finsetSum _ (fun i _ => hBm i)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← eB i, (hbot i).2]; simp only [one_mul]
  have hle : ∀ sz : S × ℝ, G.Kbot ρ hk sz.1 sz.2 ≤ (k:ℝ≥0∞) * G.Ktop ρ sz.1 sz.2 :=
    fun sz => (G.level_bids ρ hk sz.1 sz.2).1
  have iK : ∫⁻ sz, (k:ℝ≥0∞) * G.Ktop ρ sz.1 sz.2 ∂ξ
      = (k:ℝ≥0∞) * ∫⁻ ω, wt ω * ENNReal.ofReal (G.p ω) ∂(μ σ ρ k) := by
    rw [lintegral_const_mul _ hTm, iT]
  have h1 := lintegral_mono (μ := ξ) hle
  rw [iB, iK] at h1
  refine ⟨h1, fun hfin heq => ?_⟩
  have hfin' : ∫⁻ sz, G.Kbot ρ hk sz.1 sz.2 ∂ξ ≠ ∞ := by
    rw [iB]; exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) hfin) h1
  have hae : (fun sz : S × ℝ => G.Kbot ρ hk sz.1 sz.2)
      =ᵐ[ξ] fun sz => (k:ℝ≥0∞) * G.Ktop ρ sz.1 sz.2 :=
    ae_eq_of_ae_le_of_lintegral_le (Eventually.of_forall hle) hfin'
      (hTm.const_mul _).aemeasurable (by rw [iK, iB]; exact heq)
  have := Measure.ae_ae_of_ae_prod hae
  filter_upwards [this] with s hs
  filter_upwards [hs] with z hz
  exact (G.level_bids ρ hk s z).2.2 hz

end Play

/-! ## 4. Fubini in one bidder's type -/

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
  pos : ∀ t ∈ Ioo (0:ℝ) 1, 0 < v t
  ratio : MonotoneOn (fun t => v t / t) (Ioo 0 1)
  int : IntegrableOn v (Ioo 0 1)

noncomputable def beta (v : ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  k / t^k * ∫ r in Ioo 0 t, r^(k-1) * v r

/-- `beta'`. -/
noncomputable def gg (v : ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ := k / t * (v t - beta v k t)

namespace Value
variable {v : ℝ → ℝ} (hv : Value v)
include hv

lemma strict : StrictMonoOn v (Ioo 0 1) := by
  intro a ha b hb hab
  have h := hv.ratio ha hb hab.le
  simp only at h
  have h1 : v a / a * b ≤ v b := (le_div_iff₀ hb.1).1 h
  refine lt_of_lt_of_le ?_ h1
  have := div_pos (hv.pos a ha) ha.1
  calc v a = v a / a * a := by rw [div_mul_cancel₀ _ ha.1.ne']
    _ < v a / a * b := mul_lt_mul_of_pos_left hab this

lemma divint : IntegrableOn (fun t => v t / t) (Ioo 0 1) := by
  have h12 : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hb : IntegrableOn (fun t => 2 * v (1/2) + 2 * v t) (Ioo 0 1) :=
    (integrableOn_const (by simp)).add (hv.int.const_mul 2)
  refine Integrable.mono' hb (hv.meas.div measurable_id).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall (fun t ht => ?_))
  have hvt := hv.pos t ht
  have hvh := hv.pos _ h12
  rw [Real.norm_of_nonneg (div_nonneg hvt.le ht.1.le)]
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
  have hvt := hv.pos t ht
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg ht.1.le _) hvt.le)]
  exact mul_le_of_le_one_left hvt.le (pow_le_one₀ ht.1.le ht.2.le)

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
  exact mul_nonneg (pow_nonneg hr.1.le _) (hv.pos r ⟨hr.1, lt_of_lt_of_le hr.2 ht1⟩).le

lemma beta_lt {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : beta v k t < v t := by
  have htk : 0 < t^k := pow_pos ht.1 _
  set m := t/2 with hm
  have hm0 : 0 < m := by have := ht.1; positivity
  have hmt : m < t := by have := ht.1; linarith
  have hmI : m ∈ Ioo (0:ℝ) 1 := ⟨hm0, hmt.trans ht.2⟩
  have h1 := (hv.block hk (a := 0) (b := m) (lo := 0) (hi := v m) le_rfl hm0.le (by
    exact hmI.2.le) (fun r hr => (hv.pos r ⟨hr.1, hr.2.trans hmI.2⟩).le)
    (fun r hr => (hv.strict ⟨hr.1, hr.2.trans hmI.2⟩ hmI hr.2).le)).2
  have h2 := (hv.block hk (a := m) (b := t) (lo := 0) (hi := v t) hm0.le hmt.le ht.2.le
    (fun r hr => (hv.pos r ⟨hm0.trans hr.1, hr.2.trans ht.2⟩).le)
    (fun r hr => (hv.strict ⟨hm0.trans hr.1, hr.2.trans ht.2⟩ ht hr.2).le)).2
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
    exact mul_lt_mul_of_pos_right (hv.strict hmI ht hmt) (pow_pos hm0 _)
  have h3 : t^k * beta v k t < t^k * v t := by
    rw [hv.beta_mul hk ht.1, hsplit, mul_add]
    have : (0:ℝ)^k = 0 := zero_pow (by omega)
    rw [this] at h1 hlt
    nlinarith
  exact lt_of_mul_lt_mul_left h3 htk.le

lemma gg_pos {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : 0 < gg v k t := by
  have : (0:ℝ) < k := by exact_mod_cast hk
  have h1 : beta v k t < v t := hv.beta_lt hk ht
  have h2 : 0 < v t - beta v k t := sub_pos.2 h1
  show 0 < (k:ℝ) / t * (v t - beta v k t)
  exact mul_pos (div_pos this ht.1) h2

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
    mul_nonneg hk0.le (div_nonneg (hv.pos s (hsub hs)).le hs.1.le)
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
    mul_nonneg (mul_nonneg hk0.le (pow_nonneg hr.1.le _)) (hv.pos r (hsub hr)).le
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
    have hvr := (hv.pos r (hsub hr)).le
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

lemma beta_strict : StrictMonoOn (beta v k) (Icc 0 1) := by
  intro a ha b hb hab
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h := intervalIntegral.integral_interval_sub_left (hv.gg_ii hk h0 hb) (hv.gg_ii hk h0 ha)
  rw [hv.beta_interval hk hb, hv.beta_interval hk ha] at h
  have hp := intervalIntegral.intervalIntegral_pos_of_pos_on (hv.gg_ii hk ha hb)
    (fun x hx => hv.gg_pos hk ⟨lt_of_le_of_lt ha.1 hx.1, lt_of_lt_of_le hx.2 hb.2⟩) hab
  linarith

end Value
/-! ## 6. No regret and the chain (1) to (3) -/

namespace Play

/-- Probability (under the tie rule) that bidder `i` with type `t` wins. -/
noncomputable def W (i : Fin (k+1)) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (G.q i (upd i t ω)) ∂(μ σ ρ k)
/-- Expected payment of bidder `i` with type `t`. -/
noncomputable def Pay (i : Fin (k+1)) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (G.q i (upd i t ω) * G.b i (upd i t ω)) ∂(μ σ ρ k)

/-- No regret value by value against fixed bids `0 ≤ d < v t`. -/
def NoRegret (v : ℝ → ℝ) : Prop :=
  ∀ i, ∀ᵐ t ∂τ, ∀ d : ℝ, 0 ≤ d → d ≤ beta v k 1 → d < v t →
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
      ∀ d : ℝ, 0 ≤ d → d ≤ beta v k 1 → d < v t → (v t - d) * G.H σ ρ hk i d
        ≤ v t * (G.W σ ρ i t).toReal - (G.Pay σ ρ i t).toReal := by
  filter_upwards [hR i, τ_ae_mem] with t ht hI
  have hvt := hv.pos t hI
  have hW : G.W σ ρ i t ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (G.W_le_one σ ρ i t)
  have hvW : ENNReal.ofReal (v t) * G.W σ ρ i t ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hW
  have key : ∀ d : ℝ, 0 ≤ d → d ≤ beta v k 1 → d < v t → (v t - d) * G.H σ ρ hk i d + (G.Pay σ ρ i t).toReal
      ≤ v t * (G.W σ ρ i t).toReal := by
    intro d hd hd1 hdv
    have h := ht d hd hd1 hdv
    have hP : G.Pay σ ρ i t ≠ ∞ := ne_top_of_le_ne_top hvW (le_trans le_add_self h)
    have h0 : 0 ≤ (v t - d) * G.H σ ρ hk i d :=
      mul_nonneg (sub_nonneg.2 hdv.le) measureReal_nonneg
    have := ENNReal.toReal_mono hvW h
    rwa [ENNReal.toReal_add ENNReal.ofReal_ne_top hP, ENNReal.toReal_ofReal h0,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hvt.le] at this
  have H0 : G.H σ ρ hk i 0 = 0 := by
    have : {ω : S × (Fin (k+1) → ℝ × R) | G.M hk i ω < 0} = ∅ := by
      ext ω; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_lt]
      exact G.M0 hk i ω
    rw [H, this, measureReal_empty]
  have h0 := key 0 le_rfl (hv.beta_nonneg hk zero_le_one le_rfl) hvt
  rw [H0, mul_zero, zero_add] at h0
  refine ⟨hI, h0, fun d hd hd1 hdv => ?_⟩
  have := key d hd hd1 hdv
  linarith

lemma Pay_fin {v : ℝ → ℝ} {i : Fin (k+1)} {t : ℝ}
    (h : ENNReal.ofReal ((v t - 0) * G.H σ ρ hk i 0) + G.Pay σ ρ i t
      ≤ ENNReal.ofReal (v t) * G.W σ ρ i t) : G.Pay σ ρ i t ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ne_top_of_le_ne_top ENNReal.one_ne_top (G.W_le_one σ ρ i t))) (le_trans le_add_self h)

include hv hR in
lemma Pay_ae_fin (i : Fin (k+1)) : ∀ᵐ t ∂τ, G.Pay σ ρ i t ≠ ∞ := by
  filter_upwards [hR i, τ_ae_mem] with t ht hI
  exact G.Pay_fin σ ρ hk (ht 0 le_rfl (hv.beta_nonneg hk zero_le_one le_rfl) (hv.pos t hI))

end Play

/-- The law of `beta`'s layers: `∫ beta'(t) 1{m < beta t} dt = beta 1 - min m (beta 1)`. -/
lemma lower_inner {v : ℝ → ℝ} (hv : Value v) (hk : 1 ≤ k) {m : ℝ} (hm : 0 ≤ m) :
    ∫⁻ t, ({t | m < beta v k t}).indicator (fun t => ENNReal.ofReal (gg v k t)) t ∂τ
      = ENNReal.ofReal (beta v k 1 - min m (beta v k 1)) := by
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hmono := hv.beta_strict hk
  rcases lt_or_ge m (beta v k 1) with h | h
  swap
  · rw [min_eq_right h, sub_self, ENNReal.ofReal_zero]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [τ_ae_mem] with t ht
    refine indicator_of_notMem (fun hc : m < beta v k t => ?_) _
    exact absurd (hmono ⟨ht.1.le, ht.2.le⟩ h1 ht.2) (not_lt.2 (h.trans hc.le))
  rw [min_eq_left h.le]
  have hiv : m ∈ Icc (beta v k 0) (beta v k 1) := by
    rw [hv.beta_zero hk]; exact ⟨hm, h.le⟩
  obtain ⟨a, ha, ham⟩ := intermediate_value_Icc zero_le_one (hv.beta_cont hk) hiv
  have ha1 : a < 1 := by
    refine lt_of_le_of_ne ha.2 (fun e => ?_)
    rw [e] at ham; exact h.ne' ham
  have hset : ∀ᵐ t ∂τ, ({t | m < beta v k t}).indicator (fun t => ENNReal.ofReal (gg v k t)) t
      = (Ioi a).indicator (fun t => ENNReal.ofReal (gg v k t)) t := by
    filter_upwards [τ_ae_mem] with t ht
    have hiff : m < beta v k t ↔ a < t := by
      rw [← ham]; exact hmono.lt_iff_lt ha ⟨ht.1.le, ht.2.le⟩
    by_cases hc : a < t
    · rw [indicator_of_mem (show t ∈ {t | m < beta v k t} from hiff.2 hc),
        indicator_of_mem (show t ∈ Ioi a from hc)]
    · rw [indicator_of_notMem (show t ∉ {t | m < beta v k t} from fun x => hc (hiff.1 x)),
        indicator_of_notMem (show t ∉ Ioi a from hc)]
  have e : Ioi a ∩ Ioo (0:ℝ) 1 = Ioo a 1 := by
    ext x; simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, lt_of_le_of_lt ha.1 h.1, h.2⟩⟩
  rw [lintegral_congr_ae hset, lintegral_indicator measurableSet_Ioi, τ,
    Measure.restrict_restrict measurableSet_Ioi, e]
  have hi : IntegrableOn (gg v k) (Ioo a 1) :=
    (hv.integral_gg hk one_pos le_rfl).1.mono_set (Ioo_subset_Ioo ha.1 le_rfl)
  have hp : ∀ᵐ t ∂(volume.restrict (Ioo a 1)), 0 ≤ gg v k t :=
    (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall (fun t ht =>
      (hv.gg_pos hk ⟨lt_of_le_of_lt ha.1 ht.1, ht.2⟩).le))
  rw [← ofReal_integral_eq_lintegral_ofReal hi hp, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le ha1.le,
    ← intervalIntegral.integral_interval_sub_left (hv.gg_ii hk h0 h1) (hv.gg_ii hk h0 ha),
    hv.beta_interval hk h1, hv.beta_interval hk ha, ham]

namespace Play
variable {v : ℝ → ℝ} (hv : Value v) (hR : G.NoRegret σ ρ hk v)

include hv hR in
/-- The chain (1) to (3) and its equality cases. -/
theorem chain :
    (∀ i, ∀ᵐ t ∂τ, v t * (G.W σ ρ i t).toReal - (G.Pay σ ρ i t).toReal
        = (v t - beta v k t) * G.H σ ρ hk i (beta v k t)) ∧
    (∀ i, ∀ᵐ ω ∂(μ σ ρ k), G.M hk i ω ≤ beta v k 1) ∧
    (∀ᵐ ω ∂(μ σ ρ k), 0 < G.p ω → ∀ i, G.q i ω ≠ 0 → ∀ j, (ω.2 j).1 ≤ (ω.2 i).1) ∧
    (∀ᵐ s ∂σ, ∀ᵐ z ∂(volume.restrict (Ioi (0:ℝ))),
        (k:ℝ) * (E1 ρ (G.A s z)).toReal = esum (G.c ρ s z)) := by
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  set β1 := beta v k 1 with hβ1
  have h01 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hβ10 : 0 ≤ β1 := hv.beta_nonneg hk zero_le_one le_rfl
  -- real valued W, Pay
  set Wr : Fin (k+1) → ℝ → ℝ := fun i t => (G.W σ ρ i t).toReal with hWr
  set Pr : Fin (k+1) → ℝ → ℝ := fun i t => (G.Pay σ ρ i t).toReal with hPr
  have hreg := fun i => G.regret_real σ ρ hk hv hR i
  have hW1 : ∀ i t, Wr i t ≤ 1 := fun i t => by
    have := ENNReal.toReal_mono ENNReal.one_ne_top (G.W_le_one σ ρ i t)
    simpa using this
  have hvd : Integrable (fun t => v t / t) τ := hv.divint
  -- A and C
  have hAi : ∀ i, Integrable (fun t => v t / t * Wr i t) τ := by
    intro i
    refine Integrable.mono' hvd ((hv.meas.div measurable_id).mul
      (G.W_meas σ ρ i).ennreal_toReal).aestronglyMeasurable ?_
    filter_upwards [τ_ae_mem] with t ht
    have h0 : 0 ≤ v t / t := div_nonneg (hv.pos t ht).le ht.1.le
    rw [Real.norm_of_nonneg (mul_nonneg h0 ENNReal.toReal_nonneg)]
    exact mul_le_of_le_one_right h0 (hW1 i t)
  have hCi : ∀ i, Integrable (fun t => Pr i t / t) τ := by
    intro i
    refine Integrable.mono' hvd ((G.Pay_meas σ ρ i).ennreal_toReal.div
      measurable_id).aestronglyMeasurable ?_
    filter_upwards [hreg i] with t ht
    have h0 : 0 ≤ Pr i t / t := div_nonneg ENNReal.toReal_nonneg ht.1.1.le
    rw [Real.norm_of_nonneg h0]
    refine div_le_div_of_nonneg_right (ht.2.1.trans ?_) ht.1.1.le
    exact mul_le_of_le_one_right (hv.pos t ht.1).le (hW1 i t)
  set Ar : Fin (k+1) → ℝ := fun i => ∫ t, v t / t * Wr i t ∂τ with hAr
  set Cr : Fin (k+1) → ℝ := fun i => ∫ t, Pr i t / t ∂τ with hCr
  have hA0 : ∀ i, 0 ≤ Ar i := fun i => integral_nonneg_of_ae (by
    filter_upwards [τ_ae_mem] with t ht
    exact mul_nonneg (div_nonneg (hv.pos t ht).le ht.1.le) ENNReal.toReal_nonneg)
  have hC0 : ∀ i, 0 ≤ Cr i := fun i => integral_nonneg_of_ae (by
    filter_upwards [τ_ae_mem] with t ht
    exact div_nonneg ENNReal.toReal_nonneg ht.1.le)
  have htm : ∀ i : Fin (k+1), Measurable (fun ω : S × (Fin (k+1) → ℝ × R) => (ω.2 i).1) :=
    fun i => measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd)
  have F1 : ∀ i, ∫⁻ ω, ENNReal.ofReal (G.q i ω * (v (ω.2 i).1 / (ω.2 i).1)) ∂(μ σ ρ k)
      = ENNReal.ofReal (Ar i) := by
    intro i
    have h := fubini_type σ ρ i (fun ω => ENNReal.ofReal (G.q i ω)) (G.hqm i).ennreal_ofReal
      (fun t => ENNReal.ofReal (v t / t)) (hv.meas.div measurable_id).ennreal_ofReal
    simp only [ENNReal.ofReal_mul (G.hq0 i _)]
    rw [h, hAr]
    rw [ofReal_integral_eq_lintegral_ofReal (hAi i) (by
      filter_upwards [τ_ae_mem] with t ht
      exact mul_nonneg (div_nonneg (hv.pos t ht).le ht.1.le) ENNReal.toReal_nonneg)]
    refine lintegral_congr_ae ?_
    filter_upwards [τ_ae_mem] with t ht
    rw [ENNReal.ofReal_mul (div_nonneg (hv.pos t ht).le ht.1.le), hWr]
    simp only
    rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (G.W_le_one σ ρ i t))]
    rfl
  have F2 : ∀ i, ∫⁻ ω, ENNReal.ofReal (G.q i ω * G.b i ω / (ω.2 i).1) ∂(μ σ ρ k)
      = ENNReal.ofReal (Cr i) := by
    intro i
    have h := fubini_type σ ρ i (fun ω => ENNReal.ofReal (G.q i ω * G.b i ω))
      ((G.hqm i).mul (G.bm i)).ennreal_ofReal (fun t => ENNReal.ofReal t⁻¹)
      measurable_inv.ennreal_ofReal
    have e : ∀ ω : S × (Fin (k+1) → ℝ × R), ENNReal.ofReal (G.q i ω * G.b i ω / (ω.2 i).1)
        = ENNReal.ofReal (G.q i ω * G.b i ω) * ENNReal.ofReal ((ω.2 i).1)⁻¹ := fun ω => by
      rw [div_eq_mul_inv, ENNReal.ofReal_mul (mul_nonneg (G.hq0 i _) (G.b0 i _))]
    simp only [e]
    rw [h, hCr]
    rw [ofReal_integral_eq_lintegral_ofReal (hCi i) (by
      filter_upwards [τ_ae_mem] with t ht
      exact div_nonneg ENNReal.toReal_nonneg ht.1.le)]
    refine lintegral_congr_ae ?_
    filter_upwards [τ_ae_mem, G.Pay_ae_fin σ ρ hk hv hR i] with t ht hf
    rw [div_eq_mul_inv, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hf, mul_comm]
    rfl
  -- the pointwise inequality (1)
  set T : (Fin (k+1) → ℝ × R) → ℝ := tm (Finset.univ_nonempty (α := Fin (k+1))) with hT
  set f1 : S × (Fin (k+1) → ℝ × R) → ℝ≥0∞ := fun ω =>
    (∑ i, ENNReal.ofReal (G.q i ω * (v (ω.2 i).1 / (ω.2 i).1)))
      + wt ω * ENNReal.ofReal (G.p ω) with hf1
  set f2 : S × (Fin (k+1) → ℝ × R) → ℝ≥0∞ := fun ω =>
    ENNReal.ofReal (v (T ω.2) / T ω.2)
      + ∑ i, ENNReal.ofReal (G.q i ω * G.b i ω / (ω.2 i).1) with hf2
  have hTm : Measurable (fun ω : S × (Fin (k+1) → ℝ × R) => T ω.2) :=
    (tm_meas _).comp measurable_snd
  have m1 : ∀ i, Measurable (fun ω : S × (Fin (k+1) → ℝ × R) =>
      ENNReal.ofReal (G.q i ω * (v (ω.2 i).1 / (ω.2 i).1))) := fun i =>
    ((G.hqm i).mul ((hv.meas.comp (htm i)).div (htm i))).ennreal_ofReal
  have m2 : ∀ i, Measurable (fun ω : S × (Fin (k+1) → ℝ × R) =>
      ENNReal.ofReal (G.q i ω * G.b i ω / (ω.2 i).1)) := fun i =>
    (((G.hqm i).mul (G.bm i)).div (htm i)).ennreal_ofReal
  have mD : Measurable (fun ω => wt ω * ENNReal.ofReal (G.p ω)) :=
    wt_meas.mul G.pm.ennreal_ofReal
  have mV : Measurable (fun ω : S × (Fin (k+1) → ℝ × R) =>
      ENNReal.ofReal (v (T ω.2) / T ω.2)) := ((hv.meas.comp hTm).div hTm).ennreal_ofReal
  have hae : ∀ᵐ ω ∂(μ σ ρ k), ∀ i, (ω.2 i).1 ∈ Ioo (0:ℝ) 1 :=
    (Measure.quasiMeasurePreserving_snd (μ := σ) (ν := π ρ k)).ae (types_ae (k := k) ρ)
  have hpt : ∀ ω : S × (Fin (k+1) → ℝ × R), (∀ i, (ω.2 i).1 ∈ Ioo (0:ℝ) 1) →
      (0 < T ω.2 ∧ T ω.2 ∈ Ioo (0:ℝ) 1 ∧ ∀ i, (ω.2 i).1 ≤ T ω.2) ∧
      wt ω * ENNReal.ofReal (G.p ω) = ENNReal.ofReal (G.p ω / T ω.2) ∧
      (∀ i, G.q i ω * ((v (ω.2 i).1 - G.p ω) / (ω.2 i).1)
          ≤ G.q i ω * ((v (T ω.2) - G.p ω) / T ω.2)) ∧
      G.p ω / T ω.2 ≤ ∑ i, G.q i ω * G.b i ω / (ω.2 i).1 := by
    intro ω h
    have hle : ∀ i, (ω.2 i).1 ≤ T ω.2 := fun i =>
      Finset.le_sup' (fun j => (ω.2 j).1) (Finset.mem_univ i)
    have hT1 : T ω.2 < 1 := (Finset.sup'_lt_iff _).2 (fun i _ => (h i).2)
    have hT0 : 0 < T ω.2 := lt_of_lt_of_le (h 0).1 (hle 0)
    have hTI : T ω.2 ∈ Ioo (0:ℝ) 1 := ⟨hT0, hT1⟩
    refine ⟨⟨hT0, hTI, hle⟩, ?_, fun i => ?_, ?_⟩
    · rw [wt, ← ENNReal.ofReal_mul (inv_nonneg.2 hT0.le), inv_mul_eq_div]
    · refine mul_le_mul_of_nonneg_left ?_ (G.hq0 i ω)
      have hm := hv.ratio (h i) hTI (hle i)
      simp only at hm
      have hp : G.p ω / T ω.2 ≤ G.p ω / (ω.2 i).1 :=
        div_le_div_of_nonneg_left (G.p0 ω) (h i).1 (hle i)
      rw [sub_div, sub_div]; linarith
    · have : G.p ω / T ω.2 = ∑ i, G.q i ω * (G.p ω / T ω.2) := by
        rw [← Finset.sum_mul, G.hq1, one_mul]
      rw [this]
      refine Finset.sum_le_sum (fun i _ => ?_)
      rw [G.q_b, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (G.p0 ω) (h i).1 (hle i))
        (G.hq0 i ω)
  have hq_sum : ∀ (ω : S × (Fin (k+1) → ℝ × R)) (x : ℝ), ∑ i, G.q i ω * x = x := fun ω x => by
    rw [← Finset.sum_mul, G.hq1, one_mul]
  have hf12 : ∀ᵐ ω ∂(μ σ ρ k), f1 ω ≤ f2 ω := by
    filter_upwards [hae] with ω h
    obtain ⟨⟨hT0, hTI, hle⟩, hD, h1, h2⟩ := hpt ω h
    have n1 : ∀ i, 0 ≤ G.q i ω * (v (ω.2 i).1 / (ω.2 i).1) := fun i =>
      mul_nonneg (G.hq0 i ω) (div_nonneg (hv.pos _ (h i)).le (h i).1.le)
    have n2 : ∀ i, 0 ≤ G.q i ω * G.b i ω / (ω.2 i).1 := fun i =>
      div_nonneg (mul_nonneg (G.hq0 i ω) (G.b0 i ω)) (h i).1.le
    have nV : 0 ≤ v (T ω.2) / T ω.2 := div_nonneg (hv.pos _ hTI).le hT0.le
    simp only [hf1, hf2]
    rw [hD, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => n1 i),
      ← ENNReal.ofReal_sum_of_nonneg (fun i _ => n2 i),
      ← ENNReal.ofReal_add (Finset.sum_nonneg (fun i _ => n1 i)) (div_nonneg (G.p0 ω) hT0.le),
      ← ENNReal.ofReal_add nV (Finset.sum_nonneg (fun i _ => n2 i))]
    refine ENNReal.ofReal_le_ofReal ?_
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h1 i)
    rw [hq_sum] at hs
    have e : ∀ i, G.q i ω * ((v (ω.2 i).1 - G.p ω) / (ω.2 i).1)
        = G.q i ω * (v (ω.2 i).1 / (ω.2 i).1) - G.q i ω * G.b i ω / (ω.2 i).1 := by
      intro i; rw [G.q_b]; ring
    simp only [e, Finset.sum_sub_distrib] at hs
    rw [sub_div] at hs
    linarith
  -- D is finite
  set D := ∫⁻ ω, wt ω * ENNReal.ofReal (G.p ω) ∂(μ σ ρ k) with hDdef
  have hDle : D ≤ ∑ i, ENNReal.ofReal (Cr i) := by
    simp only [← F2]
    rw [← lintegral_finsetSum _ (fun i _ => m2 i)]
    refine lintegral_mono_ae ?_
    filter_upwards [hae] with ω h
    obtain ⟨⟨hT0, hTI, hle⟩, hD, h1, h2⟩ := hpt ω h
    have n2 : ∀ i, 0 ≤ G.q i ω * G.b i ω / (ω.2 i).1 := fun i =>
      div_nonneg (mul_nonneg (G.hq0 i ω) (G.b0 i ω)) (h i).1.le
    rw [hD, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => n2 i)]
    exact ENNReal.ofReal_le_ofReal h2
  have hDfin : D ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 (fun i _ => ENNReal.ofReal_ne_top)) hDle
  set Dr := D.toReal with hDr
  have hDr' : D = ENNReal.ofReal Dr := (ENNReal.ofReal_toReal hDfin).symm
  -- the value side
  have hVint : ∫⁻ ω, ENNReal.ofReal (v (T ω.2) / T ω.2) ∂(μ σ ρ k)
      = ENNReal.ofReal (((k:ℝ)+1)/k * β1) := by
    have hm : Measurable (fun t : ℝ => ENNReal.ofReal (v t / t)) :=
      (hv.meas.div measurable_id).ennreal_ofReal
    rw [μ, lintegral_prod _ mV.aemeasurable]
    simp only [lintegral_const, measure_univ, mul_one]
    rw [← lintegral_map hm (tm_meas _), tm_law ρ,
      lintegral_withDensity_eq_lintegral_mul _
        (show Measurable (fun t : ℝ => ENNReal.ofReal
          (((Finset.univ : Finset (Fin (k+1))).card:ℝ)
            * t^((Finset.univ : Finset (Fin (k+1))).card-1))) from
          ((measurable_id.pow_const _).const_mul _).ennreal_ofReal) hm]
    have hcard : (Finset.univ : Finset (Fin (k+1))).card = k+1 := by simp
    have e : ∀ᵐ t ∂τ, ((fun t : ℝ => ENNReal.ofReal
          (((Finset.univ : Finset (Fin (k+1))).card:ℝ)
            * t^((Finset.univ : Finset (Fin (k+1))).card-1)))
          * fun t => ENNReal.ofReal (v t / t)) t
        = ENNReal.ofReal (((k:ℝ)+1) * (t^(k-1) * v t)) := by
      filter_upwards [τ_ae_mem] with t ht
      rw [Pi.mul_apply, hcard, Nat.add_sub_cancel,
        ← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht.1.le _))]
      congr 1
      have e4 : t^k = t^(k-1) * t := by rw [← pow_succ, Nat.sub_add_cancel hk]
      have := ht.1.ne'
      rw [e4]; push_cast; field_simp
    have hi : Integrable (fun t => ((k:ℝ)+1) * (t^(k-1) * v t)) τ := hv.wint.const_mul _
    rw [lintegral_congr_ae e, ← ofReal_integral_eq_lintegral_ofReal hi (by
      filter_upwards [τ_ae_mem] with t ht
      exact mul_nonneg (by positivity) (mul_nonneg (pow_nonneg ht.1.le _) (hv.pos t ht).le))]
    congr 1
    rw [integral_const_mul, hβ1, beta, one_pow, div_one, τ]
    field_simp
  have I1 : ∫⁻ ω, f1 ω ∂(μ σ ρ k) = ENNReal.ofReal ((∑ i, Ar i) + Dr) := by
    simp only [hf1]
    rw [lintegral_add_left (Finset.measurable_sum _ (fun i _ => m1 i)),
      lintegral_finsetSum _ (fun i _ => m1 i)]
    simp only [F1]
    rw [← hDdef, hDr', ← ENNReal.ofReal_sum_of_nonneg (fun i _ => hA0 i),
      ← ENNReal.ofReal_add (Finset.sum_nonneg (fun i _ => hA0 i)) ENNReal.toReal_nonneg]
  have I2 : ∫⁻ ω, f2 ω ∂(μ σ ρ k)
      = ENNReal.ofReal (((k:ℝ)+1)/k * β1 + ∑ i, Cr i) := by
    simp only [hf2]
    rw [lintegral_add_left mV, lintegral_finsetSum _ (fun i _ => m2 i), hVint]
    simp only [F2]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hC0 i), ← ENNReal.ofReal_add
      (mul_nonneg (by positivity) hβ10) (Finset.sum_nonneg (fun i _ => hC0 i))]
  have h12 : (∑ i, Ar i) + Dr ≤ ((k:ℝ)+1)/k * β1 + ∑ i, Cr i := by
    have := lintegral_mono_ae hf12
    rw [I1, I2] at this
    exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (mul_nonneg (by positivity) hβ10)
      (Finset.sum_nonneg (fun i _ => hC0 i)))).1 this
  -- (K)
  have K := G.keyK σ ρ hk
  have hMfin : ∀ i, ∫⁻ ω, ENNReal.ofReal (G.M hk i ω) ∂(μ σ ρ k) ≠ ∞ := by
    intro i
    have h1 := (Finset.single_le_sum (s := Finset.univ)
      (f := fun i => ∫⁻ ω, ENNReal.ofReal (G.M hk i ω) ∂(μ σ ρ k)) (fun _ _ => zero_le)
      (Finset.mem_univ i)).trans K.1
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) hDfin) h1
  have hMi : ∀ i, Integrable (G.M hk i) (μ σ ρ k) := fun i =>
    (lintegral_ofReal_ne_top_iff_integrable (G.Mm hk i).aestronglyMeasurable
      (Eventually.of_forall (G.M0 hk i))).1 (hMfin i)
  set EM : Fin (k+1) → ℝ := fun i => ∫ ω, G.M hk i ω ∂(μ σ ρ k) with hEM
  have hEM' : ∀ i, ∫⁻ ω, ENNReal.ofReal (G.M hk i ω) ∂(μ σ ρ k) = ENNReal.ofReal (EM i) :=
    fun i => (ofReal_integral_eq_lintegral_ofReal (hMi i) (Eventually.of_forall (G.M0 hk i))).symm
  have hEM0 : ∀ i, 0 ≤ EM i := fun i => integral_nonneg (G.M0 hk i)
  have hK : ∑ i, EM i ≤ (k:ℝ) * Dr := by
    have h := K.1
    simp only [hEM'] at h
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hEM0 i), ← hDdef, hDr',
      ← ENNReal.ofReal_natCast k, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at h
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg)).1 h
  -- (3)
  have hmin : ∀ i, Integrable (fun ω => min (G.M hk i ω) β1) (μ σ ρ k) := fun i =>
    (hMi i).inf (integrable_const β1)
  set Em : Fin (k+1) → ℝ := fun i => ∫ ω, min (G.M hk i ω) β1 ∂(μ σ ρ k) with hEm
  set bt : ℝ → ℝ := fun t => beta v k (max 0 (min t 1)) with hbt
  have hbtc : Continuous bt := by
    refine (hv.beta_cont hk).comp_continuous (by fun_prop) (fun t => ?_)
    exact ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hbteq : ∀ t ∈ Ioo (0:ℝ) 1, bt t = beta v k t := fun t ht => by
    simp only [hbt]; rw [min_eq_left ht.2.le, max_eq_right ht.1.le]
  have hHmono : ∀ i, Monotone (G.H σ ρ hk i) := fun i a b hab =>
    measureReal_mono (fun ω (h : G.M hk i ω < a) => lt_of_lt_of_le h hab)
  set L : Fin (k+1) → ℝ → ℝ := fun i t => gg v k t * G.H σ ρ hk i (bt t) with hL
  have hggm : AEStronglyMeasurable (gg v k) τ := by
    refine AEStronglyMeasurable.congr (f := fun t => k / t * (v t - bt t)) ?_ ?_
    · exact ((measurable_const.div measurable_id).mul
        (hv.meas.sub hbtc.measurable)).aestronglyMeasurable
    · filter_upwards [τ_ae_mem] with t ht
      rw [hbteq t ht]; rfl
  have hLm : ∀ i, AEStronglyMeasurable (L i) τ := fun i =>
    hggm.mul ((hHmono i).measurable.comp hbtc.measurable).aestronglyMeasurable
  have hL0 : ∀ i, ∀ᵐ t ∂τ, 0 ≤ L i t := fun i => by
    filter_upwards [τ_ae_mem] with t ht
    exact mul_nonneg (hv.gg_pos hk ht).le measureReal_nonneg
  have hLint : ∀ i, ∫⁻ t, ENNReal.ofReal (L i t) ∂τ = ENNReal.ofReal (β1 - Em i) := by
    intro i
    set F : ℝ → (S × (Fin (k+1) → ℝ × R)) → ℝ≥0∞ := fun t ω =>
      ({w : ℝ × (S × (Fin (k+1) → ℝ × R)) | G.M hk i w.2 < bt w.1}).indicator
        (fun w => ENNReal.ofReal (k / w.1 * (v w.1 - bt w.1))) (t, ω) with hF
    have hFm : Measurable (Function.uncurry F) := by
      refine Measurable.indicator ?_ (measurableSet_lt ((G.Mm hk i).comp measurable_snd)
        (hbtc.measurable.comp measurable_fst))
      exact ((measurable_const.div measurable_fst).mul
        ((hv.meas.comp measurable_fst).sub (hbtc.measurable.comp measurable_fst))).ennreal_ofReal
    have h1 : ∀ᵐ t ∂τ, ENNReal.ofReal (L i t) = ∫⁻ ω, F t ω ∂(μ σ ρ k) := by
      filter_upwards [τ_ae_mem] with t ht
      have hs : MeasurableSet {ω : S × (Fin (k+1) → ℝ × R) | G.M hk i ω < bt t} :=
        measurableSet_lt (G.Mm hk i) measurable_const
      have e : ∀ ω, F t ω = ({ω | G.M hk i ω < bt t}).indicator
          (fun _ => ENNReal.ofReal (k / t * (v t - bt t))) ω := fun ω => rfl
      simp only [e]
      rw [lintegral_indicator_const hs, hL]
      simp only [H, gg]
      rw [ENNReal.ofReal_mul (by
        have := (hv.gg_pos hk ht).le; unfold gg at this; exact this),
        ofReal_measureReal, hbteq t ht]
    rw [lintegral_congr_ae h1, lintegral_lintegral_swap hFm.aemeasurable]
    have h2 : ∀ ω, ∫⁻ t, F t ω ∂τ = ENNReal.ofReal (β1 - min (G.M hk i ω) β1) := by
      intro ω
      rw [hβ1, ← lower_inner hv hk (G.M0 hk i ω)]
      refine lintegral_congr_ae ?_
      filter_upwards [τ_ae_mem] with t ht
      have e : F t ω = ({w : ℝ × (S × (Fin (k+1) → ℝ × R)) | G.M hk i w.2 < bt w.1}).indicator
        (fun w => ENNReal.ofReal (k / w.1 * (v w.1 - bt w.1))) (t, ω) := rfl
      rw [e]
      by_cases hc : G.M hk i ω < beta v k t
      · have hc' : (t, ω) ∈ {w : ℝ × (S × (Fin (k+1) → ℝ × R)) | G.M hk i w.2 < bt w.1} := by
          show G.M hk i ω < bt t
          rwa [hbteq t ht]
        rw [indicator_of_mem hc', indicator_of_mem (show t ∈ {t | G.M hk i ω < beta v k t} from hc)]
        simp only [gg, hbteq t ht]
      · have hc' : (t, ω) ∉ {w : ℝ × (S × (Fin (k+1) → ℝ × R)) | G.M hk i w.2 < bt w.1} := by
          show ¬ G.M hk i ω < bt t
          rwa [hbteq t ht]
        rw [indicator_of_notMem hc',
          indicator_of_notMem (show t ∉ {t | G.M hk i ω < beta v k t} from hc)]
    simp only [h2]
    have hi : Integrable (fun ω => β1 - min (G.M hk i ω) β1) (μ σ ρ k) :=
      (integrable_const β1).sub (hmin i)
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall
      (fun ω => sub_nonneg.2 (min_le_right _ _))), integral_sub (integrable_const _) (hmin i)]
    simp [hEm]
  have hEmle : ∀ i, Em i ≤ β1 := fun i => by
    have := integral_mono (hmin i) (integrable_const β1) (fun ω => min_le_right _ _)
    simpa using this
  have hLi : ∀ i, Integrable (L i) τ ∧ ∫ t, L i t ∂τ = β1 - Em i := by
    intro i
    have hi : Integrable (L i) τ :=
      (lintegral_ofReal_ne_top_iff_integrable (hLm i) (hL0 i)).1
        (by rw [hLint i]; exact ENNReal.ofReal_ne_top)
    refine ⟨hi, ?_⟩
    have h := hLint i
    rw [← ofReal_integral_eq_lintegral_ofReal hi (hL0 i)] at h
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae (hL0 i))
      (sub_nonneg.2 (hEmle i))).1 h
  set U : Fin (k+1) → ℝ → ℝ := fun i t => (k:ℝ) * (v t / t * Wr i t - Pr i t / t) with hU
  have hUi : ∀ i, Integrable (U i) τ := fun i => ((hAi i).sub (hCi i)).const_mul _
  have hUint : ∀ i, ∫ t, U i t ∂τ = (k:ℝ) * (Ar i - Cr i) := fun i => by
    simp only [hU]
    rw [integral_const_mul, integral_sub (hAi i) (hCi i)]
  have hLU : ∀ i, ∀ᵐ t ∂τ, L i t ≤ U i t ∧ (L i t = U i t →
      v t * Wr i t - Pr i t = (v t - beta v k t) * G.H σ ρ hk i (beta v k t)) := by
    intro i
    filter_upwards [hreg i] with t ht
    have hI := ht.1
    have hβ0 : 0 ≤ beta v k t := hv.beta_nonneg hk hI.1.le hI.2.le
    have h := ht.2.2 _ hβ0 ((hv.beta_strict hk).monotoneOn ⟨hI.1.le, hI.2.le⟩ ⟨zero_le_one, le_rfl⟩ hI.2.le) (hv.beta_lt hk hI)
    have eL : L i t = k / t * ((v t - beta v k t) * G.H σ ρ hk i (beta v k t)) := by
      simp only [hL, gg, hbteq t hI]; ring
    have eU : U i t = k / t * (v t * Wr i t - Pr i t) := by
      simp only [hU]; ring
    have hkt : 0 < (k:ℝ)/t := div_pos hk0 hI.1
    refine ⟨?_, fun he => ?_⟩
    · rw [eL, eU]; exact mul_le_mul_of_nonneg_left h hkt.le
    · rw [eL, eU] at he
      exact (mul_left_cancel₀ hkt.ne' he).symm
  have h3 : ∀ i, β1 - Em i ≤ (k:ℝ) * (Ar i - Cr i) := fun i => by
    rw [← (hLi i).2, ← hUint i]
    exact integral_mono_ae (hLi i).1 (hUi i) ((hLU i).mono (fun t h => h.1))
  -- closing the circle
  have hsum3 := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h3 i)
  have hEmEM : ∀ i, Em i ≤ EM i := fun i =>
    integral_mono (hmin i) (hMi i) (fun ω => min_le_left _ _)
  have hsumEm := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hEmEM i)
  have hcard : ∑ _i : Fin (k+1), β1 = ((k:ℝ)+1) * β1 := by simp
  have hsplit : ∑ i, (k:ℝ) * (Ar i - Cr i) = (k:ℝ) * ((∑ i, Ar i) - ∑ i, Cr i) := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [Finset.sum_sub_distrib, hcard, hsplit] at hsum3
  have h12' : (k:ℝ) * ((∑ i, Ar i) - ∑ i, Cr i) ≤ ((k:ℝ)+1) * β1 - (k:ℝ) * Dr := by
    have := mul_le_mul_of_nonneg_left h12 hk0.le
    have e : (k:ℝ) * (((k:ℝ)+1)/k * β1) = ((k:ℝ)+1) * β1 := by
      rw [← mul_assoc, mul_div_cancel₀ _ hk0.ne']
    rw [mul_add, mul_add, e] at this
    rw [mul_sub]; linarith
  have eqK : ∑ i, EM i = (k:ℝ) * Dr := by linarith
  have eqM : ∑ i, Em i = ∑ i, EM i := by linarith
  have eq12 : (∑ i, Ar i) + Dr = ((k:ℝ)+1)/k * β1 + ∑ i, Cr i := by
    have : (k:ℝ) * ((∑ i, Ar i) + Dr) = (k:ℝ) * (((k:ℝ)+1)/k * β1 + ∑ i, Cr i) := by
      have e : (k:ℝ) * (((k:ℝ)+1)/k * β1) = ((k:ℝ)+1) * β1 := by
        rw [← mul_assoc, mul_div_cancel₀ _ hk0.ne']
      rw [mul_add, mul_add, e]
      rw [mul_sub] at hsum3 h12'; linarith
    exact mul_left_cancel₀ hk0.ne' this
  have eq3 : ∀ i, β1 - Em i = (k:ℝ) * (Ar i - Cr i) := by
    have hs : ∑ i, ((k:ℝ) * (Ar i - Cr i) - (β1 - Em i)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hsplit, hcard]; linarith
    intro i
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sub_nonneg.2 (h3 i))).1 hs i
      (Finset.mem_univ i)
    linarith
  refine ⟨fun i => ?_, fun i => ?_, ?_, ?_⟩
  · have h0 : ∫ t, (U i t - L i t) ∂τ = 0 := by
      rw [integral_sub (hUi i) (hLi i).1, hUint i, (hLi i).2, eq3 i, sub_self]
    have := (integral_eq_zero_iff_of_nonneg_ae ((hLU i).mono (fun t h => sub_nonneg.2 h.1))
      ((hUi i).sub (hLi i).1)).1 h0
    filter_upwards [this, hLU i] with t ht h
    simp only [Pi.zero_apply, sub_eq_zero] at ht
    exact h.2 ht.symm
  · have hs : ∑ i, (EM i - Em i) = 0 := by rw [Finset.sum_sub_distrib, eqM, sub_self]
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sub_nonneg.2 (hEmEM i))).1 hs i
      (Finset.mem_univ i)
    have h0 : ∫ ω, (G.M hk i ω - min (G.M hk i ω) β1) ∂(μ σ ρ k) = 0 := by
      rw [integral_sub (hMi i) (hmin i)]; exact h1
    have := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall
      (fun ω => sub_nonneg.2 (min_le_left (G.M hk i ω) β1))) ((hMi i).sub (hmin i))).1 h0
    filter_upwards [this] with ω h
    simp only [Pi.zero_apply, sub_eq_zero] at h
    exact h.le.trans (min_le_right _ _)
  · have hae2 : f1 =ᵐ[μ σ ρ k] f2 := by
      refine ae_eq_of_ae_le_of_lintegral_le hf12 (by rw [I1]; exact ENNReal.ofReal_ne_top)
        (mV.add (Finset.measurable_sum _ (fun i _ => m2 i))).aemeasurable ?_
      rw [I1, I2, eq12]
    filter_upwards [hae2, hae] with ω he h hp i hqi j
    obtain ⟨⟨hT0, hTI, hle⟩, hD, h1, h2⟩ := hpt ω h
    have n1 : ∀ i, 0 ≤ G.q i ω * (v (ω.2 i).1 / (ω.2 i).1) := fun i =>
      mul_nonneg (G.hq0 i ω) (div_nonneg (hv.pos _ (h i)).le (h i).1.le)
    have n2 : ∀ i, 0 ≤ G.q i ω * G.b i ω / (ω.2 i).1 := fun i =>
      div_nonneg (mul_nonneg (G.hq0 i ω) (G.b0 i ω)) (h i).1.le
    have nV : 0 ≤ v (T ω.2) / T ω.2 := div_nonneg (hv.pos _ hTI).le hT0.le
    simp only [hf1, hf2] at he
    rw [hD, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => n1 i),
      ← ENNReal.ofReal_sum_of_nonneg (fun i _ => n2 i),
      ← ENNReal.ofReal_add (Finset.sum_nonneg (fun i _ => n1 i)) (div_nonneg (G.p0 ω) hT0.le),
      ← ENNReal.ofReal_add nV (Finset.sum_nonneg (fun i _ => n2 i)),
      ENNReal.ofReal_eq_ofReal_iff (add_nonneg (Finset.sum_nonneg (fun i _ => n1 i))
        (div_nonneg (G.p0 ω) hT0.le))
        (add_nonneg nV (Finset.sum_nonneg (fun i _ => n2 i)))] at he
    have hs : ∑ i, (G.q i ω * ((v (T ω.2) - G.p ω) / T ω.2)
        - G.q i ω * ((v (ω.2 i).1 - G.p ω) / (ω.2 i).1)) = 0 := by
      have e : ∀ i, G.q i ω * ((v (ω.2 i).1 - G.p ω) / (ω.2 i).1)
          = G.q i ω * (v (ω.2 i).1 / (ω.2 i).1) - G.q i ω * G.b i ω / (ω.2 i).1 := by
        intro i; rw [G.q_b]; ring
      rw [Finset.sum_sub_distrib, hq_sum]
      simp only [e, Finset.sum_sub_distrib]
      rw [sub_div]; linarith
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sub_nonneg.2 (h1 i))).1 hs i
      (Finset.mem_univ i)
    have heq : (v (ω.2 i).1 - G.p ω) / (ω.2 i).1 = (v (T ω.2) - G.p ω) / T ω.2 :=
      (mul_left_cancel₀ hqi (sub_eq_zero.1 h0)).symm
    refine (hle j).trans (le_of_not_gt (fun hlt => ?_))
    have hm := hv.ratio (h i) hTI (hle i)
    simp only at hm
    have hp' : G.p ω / T ω.2 < G.p ω / (ω.2 i).1 :=
      div_lt_div_of_pos_left hp (h i).1 hlt
    rw [sub_div, sub_div] at heq
    linarith
  · refine K.2 hDfin ?_
    simp only [hEM']
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hEM0 i), ← hDdef, hDr',
      ← ENNReal.ofReal_natCast k, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), eqK]

end Play
end B73

section Second
set_option linter.all false
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace B73b

/-! ## The quantile function and the equilibrium bid -/

/-- Hypotheses on the quantile function `v` of the value law. Jumps are allowed. -/
structure Quantile (v : ℝ → ℝ) : Prop where
  pos : ∀ t ∈ Ioo (0:ℝ) 1, 0 < v t
  ratio : MonotoneOn (fun t => v t / t) (Ioo 0 1)
  int : IntegrableOn v (Ioo 0 1)

/-- The usual equilibrium bid `β(t) = t^{-(N-1)} ∫_0^t (N-1) s^{N-2} v(s) ds`. -/
def beta (N : ℕ) (v : ℝ → ℝ) (t : ℝ) : ℝ :=
  (t ^ (N-1))⁻¹ * ∫ s in (0:ℝ)..t, ((N:ℝ)-1) * s ^ (N-2) * v s

variable {N : ℕ} {v : ℝ → ℝ} (hN : 2 ≤ N) (hv : Quantile v)

include hv in
lemma v_strict : StrictMonoOn v (Ioo 0 1) := by
  intro s hs t ht hst
  have h := hv.ratio hs ht hst.le
  have h1 : v s / s * t ≤ v t := (le_div_iff₀ ht.1).1 h
  refine lt_of_lt_of_le ?_ h1
  have h2 : 0 < v s / s := div_pos (hv.pos s hs) hs.1
  calc v s = v s / s * s := by rw [div_mul_cancel₀ _ hs.1.ne']
    _ < v s / s * t := mul_lt_mul_of_pos_left hst h2

include hv in
lemma wv_ii {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable (fun s => ((N:ℝ)-1) * s ^ (N-2) * v s) volume a b := by
  have h : IntervalIntegrable v volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 hv.int
  have hs : uIcc a b ⊆ uIcc (0:ℝ) 1 := by
    rw [uIcc_of_le (zero_le_one : (0:ℝ) ≤ 1)]; exact uIcc_subset_Icc ha hb
  have h' := h.mono_set hs
  exact h'.continuousOn_mul (by fun_prop : Continuous fun s : ℝ => ((N:ℝ)-1) * s ^ (N-2)).continuousOn

include hN in
/-- `∫_a^b (N-1) s^{N-2} ds = b^{N-1} - a^{N-1}` -/
lemma w_int (a b : ℝ) :
    ∫ s in a..b, ((N:ℝ)-1) * s ^ (N-2) = b ^ (N-1) - a ^ (N-1) := by
  have h : ∀ s : ℝ, HasDerivAt (fun s : ℝ => s ^ (N-1)) (((N:ℝ)-1) * s ^ (N-2)) s := by
    intro s
    have := hasDerivAt_pow (N-1) s
    rw [show N - 1 - 1 = N - 2 by omega, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at this
    exact this
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h s)
    ((by fun_prop : Continuous fun s : ℝ => ((N:ℝ)-1) * s ^ (N-2)).intervalIntegrable _ _)

lemma w_nonneg (hN : 2 ≤ N) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ ((N:ℝ)-1) * s ^ (N-2) := by
  have : (2:ℝ) ≤ N := by exact_mod_cast hN
  exact mul_nonneg (by linarith) (pow_nonneg hs _)

include hN hv in
lemma beta_le {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : beta N v t ≤ ((N:ℝ)-1) / N * v t := by
  have hNr : (2:ℝ) ≤ N := by exact_mod_cast hN
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  have htI : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  have hp : (0:ℝ) < t ^ (N-1) := pow_pos ht.1 _
  unfold beta
  rw [inv_mul_le_iff₀ hp]
  have h := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume)
    (f := fun s => ((N:ℝ)-1) * s ^ (N-2) * v s)
    (g := fun s => ((N:ℝ)-1) * (v t / t) * s ^ (N-1)) ht.1.le (wv_ii hv h0 htI)
    ((by fun_prop : Continuous fun s : ℝ => ((N:ℝ)-1) * (v t / t) * s ^ (N-1)).intervalIntegrable
      _ _) fun s hs => by
    have hsI : s ∈ Ioo (0:ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
    have h1 : v s ≤ v t / t * s := (div_le_iff₀ hs.1).1 (hv.ratio hsI ht hs.2.le)
    have h2 := mul_le_mul_of_nonneg_left h1 (w_nonneg hN hs.1.le)
    refine h2.trans_eq ?_
    rw [show N - 1 = (N - 2) + 1 by omega, pow_succ]
    ring
  refine h.trans_eq ?_
  rw [intervalIntegral.integral_const_mul, integral_pow, show N - 1 + 1 = N by omega,
    zero_pow (by omega : N ≠ 0), sub_zero, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one,
    sub_add_cancel]
  have e : t ^ N = t ^ (N-1) * t := by
    rw [← pow_succ, show N - 1 + 1 = N by omega]
  have hN0 : (N:ℝ) ≠ 0 := by linarith
  rw [e]
  field_simp [ht.1.ne']

include hN hv in
/-- `v - β ≥ v / N` -/
lemma sub_beta {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : v t / N ≤ v t - beta N v t := by
  have h := beta_le hN hv ht
  have hNr : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (N:ℝ) ≠ 0 := by linarith
  have e : ((N:ℝ)-1) / N * v t = v t - v t / N := by field_simp
  linarith

include hN hv in
lemma beta_lt {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : beta N v t < v t := by
  have h := sub_beta hN hv ht
  have hNr : (2:ℝ) ≤ N := by exact_mod_cast hN
  have := div_pos (hv.pos t ht) (show (0:ℝ) < N by linarith)
  linarith

include hN hv in
lemma beta_nonneg {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : 0 ≤ beta N v t := by
  refine mul_nonneg (inv_nonneg.2 (pow_nonneg ht.1.le _)) ?_
  refine intervalIntegral.integral_nonneg_of_ae_restrict ht.1.le ?_
  rw [Filter.EventuallyLE, ← Measure.restrict_congr_set Ioo_ae_eq_Icc,
    ae_restrict_iff' measurableSet_Ioo]
  exact ae_of_all _ fun s hs =>
    mul_nonneg (w_nonneg hN hs.1.le) (hv.pos s ⟨hs.1, hs.2.trans ht.2⟩).le

include hN hv in
/-- `β(t) - β(s) = t^{-(N-1)} ∫_s^t (N-1) r^{N-2} (v(r) - β(s)) dr` -/
lemma beta_diff {s t : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1) :
    beta N v t - beta N v s
      = (t ^ (N-1))⁻¹ * ∫ r in s..t, ((N:ℝ)-1) * r ^ (N-2) * (v r - beta N v s) := by
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  have hsI : s ∈ Icc (0:ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
  have htI : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  have hsp : s ^ (N-1) ≠ 0 := (pow_pos hs.1 _).ne'
  have htp : t ^ (N-1) ≠ 0 := (pow_pos ht.1 _).ne'
  have e1 : ∫ r in s..t, ((N:ℝ)-1) * r ^ (N-2) * (v r - beta N v s)
      = (∫ r in s..t, ((N:ℝ)-1) * r ^ (N-2) * v r)
        - (t ^ (N-1) - s ^ (N-1)) * beta N v s := by
    simp only [mul_sub]
    rw [intervalIntegral.integral_sub (wv_ii hv hsI htI)
      ((by fun_prop : Continuous fun r : ℝ => ((N:ℝ)-1) * r ^ (N-2) * beta N v s).intervalIntegrable
        _ _), intervalIntegral.integral_mul_const, w_int hN]
  have e2 : ∫ r in (0:ℝ)..s, ((N:ℝ)-1) * r ^ (N-2) * v r = s ^ (N-1) * beta N v s := by
    unfold beta; rw [mul_inv_cancel_left₀ hsp]
  have e3 : ∫ r in (0:ℝ)..t, ((N:ℝ)-1) * r ^ (N-2) * v r = t ^ (N-1) * beta N v t := by
    unfold beta; rw [mul_inv_cancel_left₀ htp]
  have e4 := intervalIntegral.integral_add_adjacent_intervals (wv_ii (N := N) hv h0 hsI)
    (wv_ii hv hsI htI)
  rw [e2, e3] at e4
  rw [e1, eq_inv_mul_iff_mul_eq₀ htp]
  linear_combination -e4

include hN hv in
/-- Two-sided bound for the increments of `β`. -/
lemma beta_bounds {s t : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1) (hst : s < t) :
    (t ^ (N-1) - s ^ (N-1)) / t ^ (N-1) * (v s - beta N v s) ≤ beta N v t - beta N v s ∧
    beta N v t - beta N v s
      ≤ (t ^ (N-1) - s ^ (N-1)) / t ^ (N-1) * (v t - beta N v s) := by
  have hsI : s ∈ Icc (0:ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
  have htI : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  have htp : (0:ℝ) < t ^ (N-1) := pow_pos ht.1 _
  have hi : IntervalIntegrable (fun r => ((N:ℝ)-1) * r ^ (N-2) * (v r - beta N v s))
      volume s t := by
    simp only [mul_sub]
    exact (wv_ii hv hsI htI).sub ((by fun_prop : Continuous fun r : ℝ =>
      ((N:ℝ)-1) * r ^ (N-2) * beta N v s).intervalIntegrable _ _)
  have hc : ∀ c : ℝ, IntervalIntegrable (fun r : ℝ => ((N:ℝ)-1) * r ^ (N-2) * c) volume s t :=
    fun c => (by fun_prop : Continuous fun r : ℝ => ((N:ℝ)-1) * r ^ (N-2) * c).intervalIntegrable
      _ _
  have key : ∀ c : ℝ, (t ^ (N-1) - s ^ (N-1)) / t ^ (N-1) * c
      = (t ^ (N-1))⁻¹ * ∫ r in s..t, ((N:ℝ)-1) * r ^ (N-2) * c := by
    intro c
    rw [intervalIntegral.integral_mul_const, w_int hN, div_eq_inv_mul, mul_assoc]
  have hr : ∀ r ∈ Ioo s t, r ∈ Ioo (0:ℝ) 1 := fun r hr => ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩
  rw [beta_diff hN hv hs ht, key, key]
  constructor
  · refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 htp.le)
    refine intervalIntegral.integral_mono_on_of_le_Ioo hst.le (hc _) hi fun r h => ?_
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub_right ((v_strict hv).monotoneOn hs (hr r h) h.1.le) _)
      (w_nonneg hN (hr r h).1.le)
  · refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 htp.le)
    refine intervalIntegral.integral_mono_on_of_le_Ioo hst.le hi (hc _) fun r h => ?_
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub_right ((v_strict hv).monotoneOn (hr r h) ht h.2.le) _)
      (w_nonneg hN (hr r h).1.le)

include hN hv in
lemma beta_strict : StrictMonoOn (beta N v) (Ioo 0 1) := by
  intro s hs t ht hst
  have h := (beta_bounds hN hv hs ht hst).1
  have htp : (0:ℝ) < t ^ (N-1) := pow_pos ht.1 _
  have h1 : 0 < (t ^ (N-1) - s ^ (N-1)) / t ^ (N-1) :=
    div_pos (sub_pos.2 (pow_lt_pow_left₀ hst hs.1.le (by omega))) htp
  have := mul_pos h1 (sub_pos.2 (beta_lt hN hv hs))
  linarith

include hN in
lemma pow_diff {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : 0 < t) :
    (t ^ (N-1) - s ^ (N-1)) / t ^ (N-1) ≤ ((N:ℝ)-1) * (t - s) / t := by
  have htp : (0:ℝ) < t ^ (N-1) := pow_pos ht _
  have h := intervalIntegral.integral_mono_on hst
    ((by fun_prop : Continuous fun r : ℝ => ((N:ℝ)-1) * r ^ (N-2)).intervalIntegrable
      (μ := volume) _ _)
    (intervalIntegrable_const (c := ((N:ℝ)-1) * t ^ (N-2)))
    (fun r hr => by
      have : (2:ℝ) ≤ N := by exact_mod_cast hN
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hs.trans hr.1) hr.2 _) (by linarith))
  rw [w_int hN, intervalIntegral.integral_const, smul_eq_mul] at h
  rw [div_le_div_iff₀ htp ht]
  have e : t ^ (N-1) = t ^ (N-2) * t := by
    rw [← pow_succ, show N - 2 + 1 = N - 1 by omega]
  have := mul_le_mul_of_nonneg_right h ht.le
  refine this.trans_eq ?_
  rw [e]; ring

include hN hv in
/-- `β` is locally Lipschitz: on `[a,b]` with constant `(N-1) v(b) / a`. -/
lemma beta_lip {a b s t : ℝ} (ha : 0 < a) (hb : b < 1) (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) :
    beta N v t - beta N v s ≤ ((N:ℝ)-1) * v b / a * (t - s) := by
  have hNr : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hs : s ∈ Ioo (0:ℝ) 1 := ⟨ha.trans_le has, lt_of_le_of_lt (hst.trans htb) hb⟩
  have ht : t ∈ Ioo (0:ℝ) 1 := ⟨hs.1.trans_le hst, lt_of_le_of_lt htb hb⟩
  have hbI : b ∈ Ioo (0:ℝ) 1 := ⟨ht.1.trans_le htb, hb⟩
  have hvb := hv.pos b hbI
  rcases hst.eq_or_lt with rfl | hlt
  · simp
  have h := (beta_bounds hN hv hs ht hlt).2
  have h1 : v t - beta N v s ≤ v b := by
    have := (v_strict hv).monotoneOn ht hbI htb
    linarith [beta_nonneg hN hv hs]
  have h2 : 0 ≤ v t - beta N v s := by
    have := (v_strict hv).monotoneOn hs ht hst
    linarith [beta_lt hN hv hs]
  have h3 := pow_diff hN hs.1.le hst ht.1
  have h4 : ((N:ℝ)-1) * (t - s) / t ≤ ((N:ℝ)-1) * (t - s) / a :=
    div_le_div_of_nonneg_left (mul_nonneg (by linarith) (by linarith)) ha (has.trans hst)
  refine h.trans ((mul_le_mul (h3.trans h4) h1 h2
    (div_nonneg (mul_nonneg (by linarith) (by linarith)) ha.le)).trans_eq ?_)
  ring

include hN hv in
/-- `β(0+) = 0`, and also `v(0+) = 0`. -/
lemma beta_zero : Tendsto v (𝓝[>] 0) (𝓝 0) ∧ Tendsto (beta N v) (𝓝[>] 0) (𝓝 0) := by
  have hmem : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo (0:ℝ) (1/2) := Ioo_mem_nhdsGT (by norm_num)
  have hh : (1/2 : ℝ) ∈ Ioo (0:ℝ) 1 := by norm_num
  have h1 : Tendsto v (𝓝[>] 0) (𝓝 0) := by
    have h2 : Tendsto (fun t : ℝ => v (1/2) / (1/2) * t) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun t : ℝ => v (1/2) / (1/2) * t) (𝓝 0) (𝓝 (v (1/2) / (1/2) * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 ?_ ?_
    · filter_upwards [hmem] with t ht using (hv.pos t ⟨ht.1, ht.2.trans hh.2⟩).le
    · filter_upwards [hmem] with t ht
      exact (div_le_iff₀ ht.1).1 (hv.ratio ⟨ht.1, ht.2.trans hh.2⟩ hh ht.2.le)
  refine ⟨h1, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_⟩
  · filter_upwards [hmem] with t ht using beta_nonneg hN hv ⟨ht.1, ht.2.trans hh.2⟩
  · filter_upwards [hmem] with t ht using (beta_lt hN hv ⟨ht.1, ht.2.trans hh.2⟩).le

include hN hv in
/-- `t β' = (N-1)(v - β)` at every continuity point of `v`. -/
lemma beta_deriv {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hc : ContinuousAt v t) :
    HasDerivAt (beta N v) (((N:ℝ)-1) * (v t - beta N v t) / t) t := by
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  have htI : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  have hsm : StronglyMeasurableAtFilter (fun s => ((N:ℝ)-1) * s ^ (N-2) * v s) (𝓝 t) volume :=
    ⟨Ioo 0 1, Ioo_mem_nhds ht.1 ht.2, ((by fun_prop : Continuous fun s : ℝ =>
      ((N:ℝ)-1) * s ^ (N-2)).aestronglyMeasurable).mul hv.int.aestronglyMeasurable⟩
  have h1 := intervalIntegral.integral_hasDerivAt_right (wv_ii (N := N) hv h0 htI) hsm
    ((by fun_prop : Continuous fun s : ℝ => ((N:ℝ)-1) * s ^ (N-2)).continuousAt.mul hc)
  have h2 : HasDerivAt (fun s : ℝ => s ^ (N-1)) (((N:ℝ)-1) * t ^ (N-2)) t := by
    have := hasDerivAt_pow (N-1) t
    rw [show N - 1 - 1 = N - 2 by omega, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at this
    exact this
  have htp : t ^ (N-1) ≠ 0 := (pow_pos ht.1 _).ne'
  have h3 := (h2.inv htp).mul h1
  refine h3.congr_deriv ?_
  have e : t ^ (N-1) = t ^ (N-2) * t := by
    rw [← pow_succ, show N - 2 + 1 = N - 1 by omega]
  have eb : ∫ s in (0:ℝ)..t, ((N:ℝ)-1) * s ^ (N-2) * v s = t ^ (N-1) * beta N v t := by
    unfold beta; rw [mul_inv_cancel_left₀ htp]
  show -(((N:ℝ)-1) * t ^ (N-2)) / (t ^ (N-1)) ^ 2
      * (∫ s in (0:ℝ)..t, ((N:ℝ)-1) * s ^ (N-2) * v s)
      + (t ^ (N-1))⁻¹ * (((N:ℝ)-1) * t ^ (N-2) * v t) = _
  rw [eb, e]
  have : t ^ (N-2) ≠ 0 := (pow_pos ht.1 _).ne'
  have := ht.1.ne'
  field_simp
  ring

/-! ## Step (d): the law of the highest other bid -/

/-- Auxiliary part. -/
def Pair (N : ℕ) (v G : ℝ → ℝ) (s t : ℝ) : Prop :=
  G s * (beta N v t - beta N v s) ≤ (G t - G s) * (v t - beta N v t) ∧
  (G t - G s) * (v s - beta N v s) ≤ G t * (beta N v t - beta N v s)

/-- `G` is monotone, left continuous, with values in `[0,1]`, and satisfies (d) for almost every
pair `0 < s < t < 1` (product Lebesgue measure). -/
structure LawStep (N : ℕ) (v G : ℝ → ℝ) : Prop where
  mono : MonotoneOn G (Ioo 0 1)
  left : ∀ t ∈ Ioo (0:ℝ) 1, ContinuousWithinAt G (Iic t) t
  range : ∀ t ∈ Ioo (0:ℝ) 1, G t ∈ Icc (0:ℝ) 1
  pairs : ∀ᵐ p ∂(volume : Measure ℝ).prod volume,
    0 < p.1 → p.1 < p.2 → p.2 < 1 → Pair N v G p.1 p.2

/-- A full-measure set of pairs meets every small square below `(s,t)`. -/
lemma good_pairs {Q : ℝ → ℝ → Prop}
    (h : ∀ᵐ p ∂(volume : Measure ℝ).prod volume, Q p.1 p.2) {a b c d : ℝ} (hab : a < b)
    (hcd : c < d) : ∃ x ∈ Ioo a b, ∃ y ∈ Ioo c d, Q x y := by
  by_contra hc
  push Not at hc
  have h0 : (volume.prod volume) (Ioo a b ×ˢ Ioo c d) = 0 := by
    refine measure_mono_null (fun p hp => ?_) (ae_iff.1 h)
    exact hc p.1 hp.1 p.2 hp.2
  rw [Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo, mul_eq_zero,
    ENNReal.ofReal_eq_zero, ENNReal.ofReal_eq_zero] at h0
  rcases h0 with h0 | h0 <;> linarith

variable {G : ℝ → ℝ} (hG : LawStep N v G)

include hN hv hG in
/-- (d) holds at every pair of continuity points of `v`. -/
lemma pair_cont {s t : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1) (hst : s < t)
    (cs : ContinuousAt v s) (ct : ContinuousAt v t) : Pair N v G s t := by
  have pick : ∀ n : ℕ, ∃ x ∈ Ioo (max 0 (s - 1/((n:ℝ)+1))) s,
      ∃ y ∈ Ioo (max s (t - 1/((n:ℝ)+1))) t,
      (0 < x → x < y → y < 1 → Pair N v G x y) := fun n =>
    good_pairs (Q := fun x y => 0 < x → x < y → y < 1 → Pair N v G x y) hG.pairs
      (max_lt hs.1 (sub_lt_self _ Nat.one_div_pos_of_nat))
      (max_lt hst (sub_lt_self _ Nat.one_div_pos_of_nat))
  choose x hx y hy hp using pick
  have hx0 : ∀ n, 0 < x n := fun n => (le_max_left _ _).trans_lt (hx n).1
  have hxy : ∀ n, x n < y n := fun n => (hx n).2.trans ((le_max_left _ _).trans_lt (hy n).1)
  have hy1 : ∀ n, y n < 1 := fun n => (hy n).2.trans ht.2
  have lim : ∀ (c : ℝ) (z : ℕ → ℝ), (∀ n : ℕ, c - 1/((n:ℝ)+1) ≤ z n) → (∀ n : ℕ, z n ≤ c) →
      Tendsto z atTop (𝓝 c) := by
    intro c z h1 h2
    have h : Tendsto (fun n : ℕ => c - 1/((n:ℝ)+1)) atTop (𝓝 c) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_sub c
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds h1 h2
  have lx : Tendsto x atTop (𝓝 s) :=
    lim s x (fun n => ((le_max_right _ _).trans_lt (hx n).1).le) fun n => (hx n).2.le
  have ly : Tendsto y atTop (𝓝 t) :=
    lim t y (fun n => ((le_max_right _ _).trans_lt (hy n).1).le) fun n => (hy n).2.le
  have lG : ∀ (c : ℝ), c ∈ Ioo (0:ℝ) 1 → ∀ z : ℕ → ℝ, Tendsto z atTop (𝓝 c) → (∀ n, z n ≤ c) →
      Tendsto (fun n => G (z n)) atTop (𝓝 (G c)) := by
    intro c hc z h1 h2
    exact (hG.left c hc).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨h1, Eventually.of_forall h2⟩)
  have lGx := lG s hs x lx fun n => (hx n).2.le
  have lGy := lG t ht y ly fun n => (hy n).2.le
  have lbx : Tendsto (fun n => beta N v (x n)) atTop (𝓝 (beta N v s)) :=
    (beta_deriv hN hv hs cs).continuousAt.tendsto.comp lx
  have lby : Tendsto (fun n => beta N v (y n)) atTop (𝓝 (beta N v t)) :=
    (beta_deriv hN hv ht ct).continuousAt.tendsto.comp ly
  have lvx : Tendsto (fun n => v (x n)) atTop (𝓝 (v s)) := cs.tendsto.comp lx
  have lvy : Tendsto (fun n => v (y n)) atTop (𝓝 (v t)) := ct.tendsto.comp ly
  have q := fun n => hp n (hx0 n) (hxy n) (hy1 n)
  exact ⟨le_of_tendsto_of_tendsto' (lGx.mul (lby.sub lbx)) ((lGy.sub lGx).mul (lvy.sub lby))
      fun n => (q n).1,
    le_of_tendsto_of_tendsto' ((lGy.sub lGx).mul (lvx.sub lbx)) (lGy.mul (lby.sub lbx))
      fun n => (q n).2⟩

include hv in
/-- `v` is continuous off a countable set, so continuity points are everywhere. -/
lemma cont_point {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ x ∈ Ioo a b, ContinuousAt v x := by
  set D := {x ∈ Ioo (0:ℝ) 1 | ¬ ContinuousWithinAt v (Ioo 0 1) x} with hD
  have hc : D.Countable := (v_strict hv).monotoneOn.countable_not_continuousWithinAt
  obtain ⟨x, hxD, hx⟩ := (hc.dense_compl ℝ).exists_between hab
  have hxI : x ∈ Ioo (0:ℝ) 1 := ⟨ha.trans_lt hx.1, hx.2.trans_le hb⟩
  refine ⟨x, hx, ?_⟩
  have : ContinuousWithinAt v (Ioo 0 1) x := by
    by_contra h
    exact hxD ⟨hxI, h⟩
  exact this.continuousAt (Ioo_mem_nhds hxI.1 hxI.2)

include hN hv hG in
/-- `G` is locally Lipschitz. -/
lemma G_lip {a b s t : ℝ} (ha : 0 < a) (hb : b < 1) (has : a < s) (hst : s < t) (htb : t < b) :
    G t - G s ≤ (N:ℝ) * ((N:ℝ)-1) * v b / (a * v a) * (t - s) := by
  have hNr : (2:ℝ) ≤ N := by exact_mod_cast hN
  have haI : a ∈ Ioo (0:ℝ) 1 := ⟨ha, has.trans (hst.trans (htb.trans hb))⟩
  have hbI : b ∈ Ioo (0:ℝ) 1 := ⟨haI.1.trans (has.trans (hst.trans htb)), hb⟩
  have hva := hv.pos a haI
  have hvb := hv.pos b hbI
  set L := (N:ℝ) * ((N:ℝ)-1) * v b / (a * v a) with hL
  have hsI : s ∈ Ioo (0:ℝ) 1 := ⟨ha.trans has, hst.trans (htb.trans hb)⟩
  have htI : t ∈ Ioo (0:ℝ) 1 := ⟨hsI.1.trans hst, htb.trans hb⟩
  have at_cont : ∀ x y : ℝ, a < x → x < y → y < b → ContinuousAt v x → ContinuousAt v y →
      G y - G x ≤ L * (y - x) := by
    intro x y hax hxy hyb cx cy
    have hx : x ∈ Ioo (0:ℝ) 1 := ⟨ha.trans hax, hxy.trans (hyb.trans hb)⟩
    have hy : y ∈ Ioo (0:ℝ) 1 := ⟨hx.1.trans hxy, hyb.trans hb⟩
    have h := (pair_cont hN hv hG hx hy hxy cx cy).2
    have h1 : v a / N ≤ v x - beta N v x := le_trans
      (div_le_div_of_nonneg_right ((v_strict hv).monotoneOn haI hx hax.le) (by linarith))
      (sub_beta hN hv hx)
    have h2 := beta_lip hN hv ha hb hax.le hxy.le hyb.le
    have h3 : 0 ≤ G y - G x := sub_nonneg.2 (hG.mono hx hy hxy.le)
    have h4 : 0 ≤ beta N v y - beta N v x :=
      sub_nonneg.2 ((beta_strict hN hv).monotoneOn hx hy hxy.le)
    have h5 : (G y - G x) * (v a / N) ≤ ((N:ℝ)-1) * v b / a * (y - x) := by
      refine (mul_le_mul_of_nonneg_left h1 h3).trans (h.trans ?_)
      exact (mul_le_of_le_one_left h4 (hG.range y hy).2).trans h2
    have h6 : 0 < v a / N := div_pos hva (by linarith)
    rw [← le_div_iff₀ h6] at h5
    refine h5.trans_eq ?_
    rw [hL]
    field_simp
  -- approach `s` and `t` from below by continuity points
  have pick : ∀ n : ℕ, ∃ x ∈ Ioo (max a (s - 1/((n:ℝ)+1))) s, ContinuousAt v x := fun n =>
    cont_point hv (ha.le.trans (le_max_left _ _))
      (max_lt has (sub_lt_self _ Nat.one_div_pos_of_nat)) hsI.2.le
  have pick' : ∀ n : ℕ, ∃ y ∈ Ioo (max s (t - 1/((n:ℝ)+1))) t, ContinuousAt v y := fun n =>
    cont_point hv (hsI.1.le.trans (le_max_left _ _))
      (max_lt hst (sub_lt_self _ Nat.one_div_pos_of_nat)) htI.2.le
  choose x hx cx using pick
  choose y hy cy using pick'
  have lim : ∀ (c : ℝ) (z : ℕ → ℝ), (∀ n : ℕ, c - 1/((n:ℝ)+1) ≤ z n) → (∀ n : ℕ, z n ≤ c) →
      Tendsto z atTop (𝓝 c) := by
    intro c z h1 h2
    have h : Tendsto (fun n : ℕ => c - 1/((n:ℝ)+1)) atTop (𝓝 c) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_sub c
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds h1 h2
  have lx : Tendsto x atTop (𝓝 s) :=
    lim s x (fun n => ((le_max_right _ _).trans_lt (hx n).1).le) fun n => (hx n).2.le
  have ly : Tendsto y atTop (𝓝 t) :=
    lim t y (fun n => ((le_max_right _ _).trans_lt (hy n).1).le) fun n => (hy n).2.le
  have lGx : Tendsto (fun n => G (x n)) atTop (𝓝 (G s)) := (hG.left s hsI).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨lx, Eventually.of_forall fun n => (hx n).2.le⟩)
  have lGy : Tendsto (fun n => G (y n)) atTop (𝓝 (G t)) := (hG.left t htI).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨ly, Eventually.of_forall fun n => (hy n).2.le⟩)
  refine le_of_tendsto_of_tendsto' (lGy.sub lGx) ((ly.sub lx).const_mul L) fun n => ?_
  exact at_cont _ _ ((le_max_left _ _).trans_lt (hx n).1)
    ((hx n).2.trans ((le_max_left _ _).trans_lt (hy n).1)) ((hy n).2.trans htb) (cx n) (cy n)

include hN hv hG in
/-- `G' = (N-1) G / t` where `v` is continuous and `G` differentiable. -/
lemma G_deriv {t D : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (ct : ContinuousAt v t) (hD : HasDerivAt G D t) :
    D = ((N:ℝ)-1) * G t / t := by
  have pick : ∀ n : ℕ, ∃ y ∈ Ioo t (min 1 (t + 1/((n:ℝ)+1))), ContinuousAt v y := fun n =>
    cont_point hv ht.1.le (lt_min ht.2 (lt_add_of_pos_right _ Nat.one_div_pos_of_nat))
      (min_le_left _ _)
  choose y hy cy using pick
  have hyI : ∀ n, y n ∈ Ioo (0:ℝ) 1 := fun n =>
    ⟨ht.1.trans (hy n).1, (hy n).2.trans_le (min_le_left _ _)⟩
  have ly : Tendsto y atTop (𝓝 t) := by
    have h : Tendsto (fun n : ℕ => t + 1/((n:ℝ)+1)) atTop (𝓝 t) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add t
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun n => (hy n).1.le)
      fun n => ((hy n).2.trans_le (min_le_right _ _)).le
  have ly' : Tendsto y atTop (𝓝[≠] t) :=
    tendsto_nhdsWithin_iff.2 ⟨ly, Eventually.of_forall fun n => (hy n).1.ne'⟩
  have sG : Tendsto (fun n => slope G t (y n)) atTop (𝓝 D) :=
    (hasDerivAt_iff_tendsto_slope.1 hD).comp ly'
  have sB := (hasDerivAt_iff_tendsto_slope.1 (beta_deriv hN hv ht ct)).comp ly'
  have lG : Tendsto (fun n => G (y n)) atTop (𝓝 (G t)) := hD.continuousAt.tendsto.comp ly
  have lb : Tendsto (fun n => beta N v (y n)) atTop (𝓝 (beta N v t)) :=
    (beta_deriv hN hv ht ct).continuousAt.tendsto.comp ly
  have lv : Tendsto (fun n => v (y n)) atTop (𝓝 (v t)) := ct.tendsto.comp ly
  have hm : 0 < v t - beta N v t := sub_pos.2 (beta_lt hN hv ht)
  have q := fun n => pair_cont hN hv hG ht (hyI n) (hy n).1 ct (cy n)
  have le1 : G t * (((N:ℝ)-1) * (v t - beta N v t) / t) ≤ D * (v t - beta N v t) := by
    refine le_of_tendsto_of_tendsto' (sB.const_mul (G t)) (sG.mul (lv.sub lb)) fun n => ?_
    have hd : 0 < y n - t := sub_pos.2 (hy n).1
    simp only [Function.comp, slope_def_field]
    rw [mul_div_assoc', div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (q n).1 hd.le
  have le2 : D * (v t - beta N v t) ≤ G t * (((N:ℝ)-1) * (v t - beta N v t) / t) := by
    refine le_of_tendsto_of_tendsto' (sG.mul_const (v t - beta N v t)) (lG.mul sB) fun n => ?_
    have hd : 0 < y n - t := sub_pos.2 (hy n).1
    simp only [Function.comp, slope_def_field]
    rw [div_mul_eq_mul_div, mul_div_assoc']
    exact div_le_div_of_nonneg_right (q n).2 hd.le
  have h := le_antisymm le2 le1
  have e : G t * (((N:ℝ)-1) * (v t - beta N v t) / t)
      = ((N:ℝ)-1) * G t / t * (v t - beta N v t) := by ring
  rw [e] at h
  exact mul_right_cancel₀ hm.ne' h

include hN hv hG in
/-- **Step (d).** `G = C t^{N-1}` on `(0,1)`, with `0 ≤ C ≤ 1`. -/
theorem G_power : ∃ C : ℝ, C ∈ Icc (0:ℝ) 1 ∧ ∀ t ∈ Ioo (0:ℝ) 1, G t = C * t ^ (N-1) := by
  set F := fun t : ℝ => G t * (t ^ (N-1))⁻¹ with hF
  have const : ∀ s t, s ∈ Ioo (0:ℝ) 1 → t ∈ Ioo (0:ℝ) 1 → s < t → F s = F t := by
    intro s t hs ht hst
    obtain ⟨a, ha0, has⟩ := exists_between hs.1
    obtain ⟨b, htb, hb1⟩ := exists_between ht.2
    obtain ⟨a', haa', has'⟩ := exists_between has
    obtain ⟨b', htb', hbb'⟩ := exists_between htb
    have hsub : uIcc s t ⊆ Ioo a b := by
      rw [uIcc_of_le hst.le]; exact Icc_subset_Ioo has htb
    have hsub1 : uIcc s t ⊆ Ioo (0:ℝ) 1 := hsub.trans (Ioo_subset_Ioo ha0.le hb1.le)
    have haI : a ∈ Ioo (0:ℝ) 1 := ⟨ha0, has.trans hs.2⟩
    have hbI : b ∈ Ioo (0:ℝ) 1 := ⟨ht.1.trans htb, hb1⟩
    have hNr : (2:ℝ) ≤ N := by exact_mod_cast hN
    have hL : 0 ≤ (N:ℝ) * ((N:ℝ)-1) * v b / (a * v a) :=
      div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (hv.pos b hbI).le)
        (mul_nonneg ha0.le (hv.pos a haI).le)
    have hLip : LipschitzOnWith ((N:ℝ) * ((N:ℝ)-1) * v b / (a * v a)).toNNReal G (uIcc s t) := by
      refine LipschitzOnWith.of_le_add_mul' _ fun x hx y hy => ?_
      have hx' := hsub hx
      have hy' := hsub hy
      rw [Real.dist_eq]
      rcases lt_trichotomy x y with h | h | h
      · have := hG.mono (hsub1 hx) (hsub1 hy) h.le
        have := mul_nonneg hL (abs_nonneg (x - y))
        linarith
      · rw [h, sub_self, abs_zero, mul_zero, add_zero]
      · have := G_lip hN hv hG ha0 hb1 hy'.1 h hx'.2
        rw [abs_of_pos (sub_pos.2 h)]
        linarith
    have hac1 := hLip.absolutelyContinuousOnInterval
    have hac2 : AbsolutelyContinuousOnInterval (fun x : ℝ => (x ^ (N-1))⁻¹) s t := by
      have hc : ContDiffOn ℝ 1 (fun x : ℝ => (x ^ (N-1))⁻¹) (uIcc s t) :=
        ((contDiff_id.pow (N-1)).contDiffOn).inv fun x hx => (pow_pos (hsub1 hx).1 _).ne'
      obtain ⟨K, hK⟩ := hc.exists_lipschitzOnWith one_ne_zero (convex_uIcc s t) isCompact_uIcc
      exact hK.absolutelyContinuousOnInterval
    have hac : AbsolutelyContinuousOnInterval F s t := hac1.mul hac2
    have hd : ∀ᵐ x ∂volume, x ∈ uIoc s t → deriv F x = 0 := by
      have h1 := hac.ae_differentiableAt
      have h2 := hac1.ae_differentiableAt
      have h3 : ∀ᵐ x ∂volume, x ∈ Ioo (0:ℝ) 1 → ContinuousAt v x := by
        have hc := (v_strict hv).monotoneOn.countable_not_continuousWithinAt
        filter_upwards [hc.ae_notMem volume] with x hx hxI
        have : ContinuousWithinAt v (Ioo 0 1) x := by
          by_contra h
          exact hx ⟨hxI, h⟩
        exact this.continuousAt (Ioo_mem_nhds hxI.1 hxI.2)
      filter_upwards [h2, h3] with x gx cx hx
      have hxu : x ∈ uIcc s t := uIoc_subset_uIcc hx
      have hx1 := hsub1 hxu
      have hG' := (gx hxu).hasDerivAt
      have e := G_deriv hN hv hG hx1 (cx hx1) hG'
      have hp : HasDerivAt (fun x : ℝ => x ^ (N-1)) (((N:ℝ)-1) * x ^ (N-2)) x := by
        have := hasDerivAt_pow (N-1) x
        rw [show N - 1 - 1 = N - 2 by omega, Nat.cast_sub (by omega : 1 ≤ N),
          Nat.cast_one] at this
        exact this
      have hxp : x ^ (N-1) ≠ 0 := (pow_pos hx1.1 _).ne'
      have := hG'.mul (hp.inv hxp)
      refine this.deriv.trans ?_
      show deriv G x * (x ^ (N-1))⁻¹
        + G x * (-(((N:ℝ)-1) * x ^ (N-2)) / (x ^ (N-1)) ^ 2) = 0
      have e2 : x ^ (N-1) = x ^ (N-2) * x := by
        rw [← pow_succ, show N - 2 + 1 = N - 1 by omega]
      have : x ^ (N-2) ≠ 0 := (pow_pos hx1.1 _).ne'
      have := hx1.1.ne'
      rw [e, e2]
      field_simp
      ring
    have h := hac.integral_deriv_eq_sub
    rw [intervalIntegral.integral_congr_ae hd, intervalIntegral.integral_zero] at h
    linarith
  have h12 : (1/2 : ℝ) ∈ Ioo (0:ℝ) 1 := by norm_num
  set C := F (1/2) with hC
  have hall : ∀ t ∈ Ioo (0:ℝ) 1, G t = C * t ^ (N-1) := by
    intro t ht
    have : F t = C := by
      rcases lt_trichotomy t (1/2) with h | h | h
      · exact const _ _ ht h12 h
      · rw [h]
      · exact (const _ _ h12 ht h).symm
    rw [← this, hF]
    simp only
    rw [mul_assoc, inv_mul_cancel₀ (pow_pos ht.1 _).ne', mul_one]
  refine ⟨C, ⟨mul_nonneg (hG.range _ h12).1 (inv_nonneg.2 (pow_nonneg h12.1.le _)), ?_⟩, hall⟩
  have h1 : Tendsto (fun t : ℝ => C * t ^ (N-1)) (𝓝[<] 1) (𝓝 C) := by
    have : Tendsto (fun t : ℝ => C * t ^ (N-1)) (𝓝 1) (𝓝 (C * 1 ^ (N-1))) :=
      (by fun_prop : Continuous fun t : ℝ => C * t ^ (N-1)).tendsto 1
    rw [one_pow, mul_one] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto h1 ?_
  filter_upwards [Ioo_mem_nhdsLT (show (1/2:ℝ) < 1 by norm_num)] with t ht
  have htI : t ∈ Ioo (0:ℝ) 1 := ⟨h12.1.trans ht.1, ht.2⟩
  rw [← hall t htI]
  exact (hG.range t htI).2

/-! ## The constant is 1 -/

include hN hv in
/-- If `(1-C) v + C β ≤ β(1)` for almost every `t` and `C ≤ 1`, then `C = 1`. -/
lemma constant_one {C : ℝ} (hC : C ≤ 1)
    (h : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1), (1 - C) * v t + C * beta N v t ≤ beta N v 1) :
    C = 1 := by
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  have hNr : (2:ℝ) ≤ N := by exact_mod_cast hN
  have h12 : (1/2 : ℝ) ∈ Ioo (0:ℝ) 1 := by norm_num
  have pick : ∀ n : ℕ, ∃ t ∈ Ioo (max (1/2) (1 - 1/((n:ℝ)+1))) 1,
      (1 - C) * v t + C * beta N v t ≤ beta N v 1 := by
    intro n
    have hlt : max (1/2) (1 - 1/((n:ℝ)+1)) < 1 :=
      max_lt (by norm_num) (sub_lt_self _ Nat.one_div_pos_of_nat)
    by_contra hc
    push Not at hc
    have h2 : volume (Ioo (max (1/2) (1 - 1/((n:ℝ)+1))) (1:ℝ)) = 0 := by
      have h3 := (ae_restrict_iff' measurableSet_Ioo).1 h
      refine measure_mono_null (fun t ht => ?_) (ae_iff.1 h3)
      intro hh
      exact absurd (hh ⟨lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2)
        ((le_max_left _ _).trans ht.1.le), ht.2⟩) (not_le.2 (hc t ht))
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h2
    linarith
  choose t ht hle using pick
  have htI : ∀ n, t n ∈ Ioo (0:ℝ) 1 := fun n =>
    ⟨lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) ((le_max_left _ _).trans (ht n).1.le), (ht n).2⟩
  have lt : Tendsto t atTop (𝓝 1) := by
    have h : Tendsto (fun n : ℕ => 1 - 1/((n:ℝ)+1)) atTop (𝓝 1) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_sub (1:ℝ)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
      (fun n => (le_max_right _ _).trans (ht n).1.le) fun n => (ht n).2.le
  -- `β(t) → β(1)`
  have lb : Tendsto (fun n => beta N v (t n)) atTop (𝓝 (beta N v 1)) := by
    have hc : ContinuousOn (fun x => ∫ s in (0:ℝ)..x, ((N:ℝ)-1) * s ^ (N-2) * v s)
        (Icc 0 1) := by
      have := intervalIntegral.continuousOn_primitive_interval' (wv_ii (N := N) hv h0 h1)
        (a := 0) left_mem_uIcc
      rwa [uIcc_of_le zero_le_one] at this
    have l1 : Tendsto t atTop (𝓝[Icc 0 1] 1) := tendsto_nhdsWithin_iff.2
      ⟨lt, Eventually.of_forall fun n => ⟨(htI n).1.le, (htI n).2.le⟩⟩
    have l2 := (hc 1 h1).tendsto.comp l1
    have l3 : Tendsto (fun n => ((t n) ^ (N-1))⁻¹) atTop (𝓝 ((1:ℝ) ^ (N-1))⁻¹) :=
      (lt.pow _).inv₀ (by simp)
    exact l3.mul l2
  have hc0 : 0 < v (1/2) / N := div_pos (hv.pos _ h12) (by linarith)
  have key : (1 - C) * (v (1/2) / N) ≤ 0 := by
    have l : Tendsto (fun n => beta N v 1 - beta N v (t n)) atTop (𝓝 0) := by
      simpa using lb.const_sub (beta N v 1)
    refine ge_of_tendsto' l fun n => ?_
    have h2 : v (1/2) / N ≤ v (t n) - beta N v (t n) := le_trans
      (div_le_div_of_nonneg_right ((v_strict hv).monotoneOn h12 (htI n)
        ((le_max_left _ _).trans (ht n).1.le)) (by linarith)) (sub_beta hN hv (htI n))
    have h3 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hC)
    have h4 := hle n
    linear_combination h3 + h4
  refine le_antisymm hC (le_of_not_gt fun hlt => ?_)
  exact absurd key (not_le.2 (mul_pos (sub_pos.2 hlt) hc0))

end B73b

end
end Second

section Third
noncomputable section

namespace B73
open MeasureTheory Filter Set

instance : NullSingletonClass τ := by unfold τ; infer_instance

variable {k : ℕ} {S R : Type*} [MeasurableSpace S] [MeasurableSpace R]
  (G : Play k S R) (σ : Measure S) (ρ : Measure R)
  [IsProbabilityMeasure σ] [IsProbabilityMeasure ρ]

def W (i : Fin (k+1)) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (G.q i (upd i t ω)) ∂(μ σ ρ k)
def Pay (i : Fin (k+1)) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (G.q i (upd i t ω) * G.b i (upd i t ω)) ∂(μ σ ρ k)

/-- Auxiliary part. -/
structure Chain (hk : 1 ≤ k) (v : ℝ → ℝ) : Prop where
  values : B73b.Quantile v
  below : ∀ t ∈ Ioo (0:ℝ) 1, beta v k t ≤ beta v k 1
  noRegret : ∀ i, ∀ᵐ t ∂τ, ∀ d, 0 ≤ d → d ≤ beta v k 1 → d < v t →
    ENNReal.ofReal ((v t - d) * G.H σ ρ hk i d) + Pay G σ ρ i t
      ≤ ENNReal.ofReal (v t) * W G σ ρ i t
  payoff_a : ∀ i, ∀ᵐ t ∂τ,
    v t * (W G σ ρ i t).toReal - (Pay G σ ρ i t).toReal
      = (v t - beta v k t) * G.H σ ρ hk i (beta v k t)
  bound_b : ∀ i, ∀ᵐ ω ∂(μ σ ρ k), G.M hk i ω ≤ beta v k 1
  winner_c : ∀ᵐ ω ∂(μ σ ρ k), 0 < G.p ω → ∀ i, G.q i ω ≠ 0 → ∀ j, (ω.2 j).1 ≤ (ω.2 i).1

/-- `k * E1 (A s z) = esum (c s z)`.  `c i` is the probability that `i` bids below `z`. -/
def EqCase (s : S) (z : ℝ) : Prop :=
  let A := fun i => {y : ℝ × R | G.B i (s, y) < z}
  let c := fun i => (ν ρ).real (A i)
  ((∀ i, 0 < c i) → ∀ i, c i = c 0 ∧ (ν ρ).real (A i ∩ {y | y.1 ≤ c 0}) = c 0) ∧
  (∀ i, c i = 0 → ∃ j, j ≠ i ∧ c j = 0)

/-! ### Facts on the measures -/

lemma τ_Iio {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : τ (Iio y) = ENNReal.ofReal y := by
  rw [τ, Measure.restrict_apply measurableSet_Iio, inter_comm, Ioo_inter_Iio, min_eq_right h1,
    Real.volume_Ioo, sub_zero]

lemma τ_Iic2 {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : τ (Iic y) = ENNReal.ofReal y := by
  have : (Iio y : Set ℝ) =ᵐ[τ] Iic y :=
    (show (Iio y : Set ℝ) =ᵐ[volume] Iic y from Iio_ae_eq_Iic).filter_mono
      (ae_mono Measure.restrict_le_self)
  rw [← measure_congr this, τ_Iio h0 h1]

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

/-- Drawing the type of `i` afresh does not change the law. -/
lemma upd_pres (i : Fin (k+1)) :
    MeasurePreserving (fun q : ℝ × (Fin (k+1) → ℝ × R) =>
      Function.update q.2 i (q.1, (q.2 i).2)) (τ.prod (π ρ k)) (π ρ k) := by
  have hm : Measurable (fun q : ℝ × (Fin (k+1) → ℝ × R) =>
      Function.update q.2 i (q.1, (q.2 i).2)) := by
    refine measurable_pi_iff.2 fun j => ?_
    by_cases h : j = i
    · subst h
      simp only [Function.update_self]
      exact measurable_fst.prodMk (((measurable_pi_apply j).comp measurable_snd).snd)
    · simp only [Function.update_of_ne h]
      exact (measurable_pi_apply j).comp measurable_snd
  refine ⟨hm, ?_⟩
  refine (Measure.pi_eq (μ := fun _ : Fin (k+1) => ν ρ) fun A hA => ?_).symm
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hA), Measure.prod_apply
    (hm (MeasurableSet.univ_pi hA))]
  have e : ∀ t : ℝ, Prod.mk t ⁻¹' ((fun q : ℝ × (Fin (k+1) → ℝ × R) =>
        Function.update q.2 i (q.1, (q.2 i).2)) ⁻¹' univ.pi A)
      = univ.pi (Function.update A i {y : ℝ × R | (t, y.2) ∈ A i}) := by
    intro t; ext x
    simp only [mem_preimage, mem_univ_pi]
    refine forall_congr' fun j => ?_
    by_cases h : j = i
    · subst h; simp
    · simp [Function.update_of_ne h]
  have e2 : ∀ t : ℝ, π ρ k (univ.pi (Function.update A i {y : ℝ × R | (t, y.2) ∈ A i}))
      = ρ (Prod.mk t ⁻¹' A i) * ∏ j ∈ Finset.univ.erase i, ν ρ (A j) := by
    intro t
    rw [π, Measure.pi_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    · have : {y : ℝ × R | (t, y.2) ∈ A i} = univ ×ˢ (Prod.mk t ⁻¹' A i) := by ext; simp
      rw [this, ν, Measure.prod_prod, measure_univ, one_mul]
    · exact Finset.prod_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  simp only [e, e2]
  rw [lintegral_mul_const _ (measurable_measure_prodMk_left (hA i)),
    ← Measure.prod_apply (hA i), ← ν,
    Finset.mul_prod_erase Finset.univ (fun j => ν ρ (A j)) (Finset.mem_univ i)]

lemma upd_pres_μ (i : Fin (k+1)) :
    MeasurePreserving (fun q : ℝ × (S × (Fin (k+1) → ℝ × R)) => upd i q.1 q.2)
      (τ.prod (μ σ ρ k)) (μ σ ρ k) := by
  have h1 := (measurePreserving_prodAssoc τ σ (π ρ k)).symm
  have h2 := (Measure.measurePreserving_swap (μ := τ) (ν := σ)).prod
    (MeasurePreserving.id (π ρ k))
  have h3 := measurePreserving_prodAssoc σ τ (π ρ k)
  have h4 := (MeasurePreserving.id σ).prod (upd_pres ρ i)
  exact ((h4.comp h3).comp h2).comp h1

section
variable (hk : 1 ≤ k) {v : ℝ → ℝ} (h : Chain G σ ρ hk v)

lemma two_le (hk : 1 ≤ k) : 2 ≤ k + 1 := by omega

lemma beta_eq {t : ℝ} (ht : 0 ≤ t) : beta v k t = B73b.beta (k+1) v t := by
  unfold beta B73b.beta
  rw [intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo]
  have e : (fun s : ℝ => (((k+1:ℕ):ℝ)-1) * s ^ (k+1-2) * v s)
      = fun s => (k:ℝ) * (s ^ (k-1) * v s) := by
    funext s
    rw [show k + 1 - 2 = k - 1 by omega]; push_cast; ring
  rw [e, integral_const_mul, show k + 1 - 1 = k by omega]
  ring

include hk h in
lemma beta_facts :
    (∀ t ∈ Ioo (0:ℝ) 1, 0 < beta v k t ∧ beta v k t < v t) ∧
    StrictMonoOn (beta v k) (Ioo 0 1) ∧ ContinuousOn (beta v k) (Ioo 0 1) ∧
    Tendsto (beta v k) (𝓝[>] 0) (𝓝 0) := by
  have h2 := two_le hk
  have hv := h.values
  have e : EqOn (beta v k) (B73b.beta (k+1) v) (Ioo 0 1) := fun t ht => beta_eq ht.1.le
  have hmono := B73b.beta_strict h2 hv
  refine ⟨fun t ht => ?_, ?_, ?_, ?_⟩
  · rw [e ht]
    refine ⟨?_, B73b.beta_lt h2 hv ht⟩
    have hh : t / 2 ∈ Ioo (0:ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.1, ht.2]⟩
    exact (B73b.beta_nonneg h2 hv hh).trans_lt (hmono hh ht (by linarith [ht.1]))
  · exact fun a ha b hb hab => by rw [e ha, e hb]; exact hmono ha hb hab
  · refine ContinuousOn.congr (fun t ht => ?_) e
    obtain ⟨a, ha0, hat⟩ := exists_between ht.1
    obtain ⟨b, htb, hb1⟩ := exists_between ht.2
    have hL : LipschitzOnWith ((((k+1:ℕ):ℝ)-1) * v b / a).toNNReal (B73b.beta (k+1) v)
        (Icc a b) := by
      refine LipschitzOnWith.of_le_add_mul' _ fun x hx y hy => ?_
      have hc : 0 ≤ (((k+1:ℕ):ℝ)-1) * v b / a := by
        have := (hv.pos b ⟨ht.1.trans htb, hb1⟩).le
        have : (0:ℝ) ≤ ((k+1:ℕ):ℝ)-1 := by push_cast; simp
        positivity
      rw [Real.dist_eq]
      rcases le_total x y with hxy | hxy
      · have hm := hmono.monotoneOn
          (show x ∈ Ioo (0:ℝ) 1 from ⟨ha0.trans_le hx.1, hx.2.trans_lt hb1⟩)
          (show y ∈ Ioo (0:ℝ) 1 from ⟨ha0.trans_le hy.1, hy.2.trans_lt hb1⟩) hxy
        have := mul_nonneg hc (abs_nonneg (x - y))
        linarith
      · have := B73b.beta_lip h2 hv ha0 hb1 hy.1 hxy hx.2
        rw [abs_of_nonneg (sub_nonneg.2 hxy)]
        linarith
    exact (hL.continuousOn.continuousAt (Icc_mem_nhds hat htb)).continuousWithinAt
  · refine (B73b.beta_zero h2 hv).2.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht using (e ht).symm

lemma H_mono (i : Fin (k+1)) : Monotone (G.H σ ρ hk i) := fun a b hab =>
  measureReal_mono fun ω (hω : G.M hk i ω < a) => show G.M hk i ω < b from hω.trans_le hab

/-- `H` is left continuous. -/
lemma H_left (i : Fin (k+1)) {D a : ℝ} (ha : a < G.H σ ρ hk i D) :
    ∃ d < D, a < G.H σ ρ hk i d := by
  have mono : Monotone (fun n : ℕ => {ω | G.M hk i ω < D - 1/((n:ℝ)+1)}) := by
    intro n m hnm ω hω
    have hω : G.M hk i ω < D - 1/((n:ℝ)+1) := hω
    show G.M hk i ω < D - 1/((m:ℝ)+1)
    have := Nat.one_div_le_one_div (α := ℝ) hnm
    linarith
  have U : (⋃ n : ℕ, {ω | G.M hk i ω < D - 1/((n:ℝ)+1)}) = {ω | G.M hk i ω < D} := by
    ext ω
    simp only [mem_iUnion, mem_setOf_eq]
    constructor
    · rintro ⟨n, hn⟩
      exact hn.trans (sub_lt_self _ Nat.one_div_pos_of_nat)
    · intro hω
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hω)
      exact ⟨n, by linarith⟩
  have t := tendsto_measure_iUnion_atTop (μ := μ σ ρ k) mono
  rw [U] at t
  have t' : Tendsto (fun n : ℕ => G.H σ ρ hk i (D - 1/((n:ℝ)+1))) atTop (𝓝 (G.H σ ρ hk i D)) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp t
  obtain ⟨n, hn⟩ := (t'.eventually_const_lt ha).exists
  exact ⟨_, sub_lt_self _ Nat.one_div_pos_of_nat, hn⟩

lemma W_le (i : Fin (k+1)) (t : ℝ) : W G σ ρ i t ≤ 1 := by
  refine (lintegral_mono (g := fun _ => 1) fun ω => ?_).trans_eq (by simp)
  exact ENNReal.ofReal_le_one.2 (G.q_le_one _ _)

/-! ### Item 2: the constant is 1 -/

include h in
/-- `H i ∘ β` satisfies the hypotheses of step (d). -/
lemma lawStep (i : Fin (k+1)) :
    B73b.LawStep (k+1) v (fun t => G.H σ ρ hk i (beta v k t)) := by
  obtain ⟨hb, hm, hc, _⟩ := beta_facts G σ ρ hk h
  refine ⟨fun a ha b hb' hab => H_mono G σ ρ hk i (hm.monotoneOn ha hb' hab), ?_, ?_, ?_⟩
  · intro t ht
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · obtain ⟨d, hd, had⟩ := H_left G σ ρ hk i ha
      have := ((hc.continuousAt (Ioo_mem_nhds ht.1 ht.2)).eventually_const_lt hd)
      filter_upwards [this.filter_mono nhdsWithin_le_nhds] with x hx
      exact had.trans_le (H_mono G σ ρ hk i hx.le)
    · filter_upwards [self_mem_nhdsWithin,
        (eventually_gt_nhds ht.1).filter_mono nhdsWithin_le_nhds] with x hx hx0
      exact (H_mono G σ ρ hk i (hm.monotoneOn ⟨hx0, (show x ≤ t from hx).trans_lt ht.2⟩ ht
        hx)).trans_lt ha
  · exact fun t _ => ⟨measureReal_nonneg, measureReal_le_one⟩
  · have good : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ioo (0:ℝ) 1 →
        (∀ d, 0 ≤ d → d ≤ beta v k 1 → d < v t →
          ENNReal.ofReal ((v t - d) * G.H σ ρ hk i d) + Pay G σ ρ i t
            ≤ ENNReal.ofReal (v t) * W G σ ρ i t) ∧
        v t * (W G σ ρ i t).toReal - (Pay G σ ρ i t).toReal
          = (v t - beta v k t) * G.H σ ρ hk i (beta v k t) := by
      refine (ae_restrict_iff' measurableSet_Ioo).1 ?_
      exact (h.noRegret i).and (h.payoff_a i)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae good,
      Measure.quasiMeasurePreserving_snd.ae good] with q g1 g2 h0 hlt h1
    have hs : q.1 ∈ Ioo (0:ℝ) 1 := ⟨h0, hlt.trans h1⟩
    have ht : q.2 ∈ Ioo (0:ℝ) 1 := ⟨h0.trans hlt, h1⟩
    obtain ⟨nrs, as⟩ := g1 hs
    obtain ⟨nrt, at'⟩ := g2 ht
    -- a deviation of type `x` to the bid `d`
    have dev : ∀ x, x ∈ Ioo (0:ℝ) 1 → (∀ d, 0 ≤ d → d ≤ beta v k 1 → d < v x →
          ENNReal.ofReal ((v x - d) * G.H σ ρ hk i d) + Pay G σ ρ i x
            ≤ ENNReal.ofReal (v x) * W G σ ρ i x) →
        v x * (W G σ ρ i x).toReal - (Pay G σ ρ i x).toReal
          = (v x - beta v k x) * G.H σ ρ hk i (beta v k x) →
        ∀ d, 0 ≤ d → d ≤ beta v k 1 → d < v x → (v x - d) * G.H σ ρ hk i d
          ≤ (v x - beta v k x) * G.H σ ρ hk i (beta v k x) := by
      intro x hx nr a d hd0 hd1 hd
      have hW : W G σ ρ i x ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (W_le G σ ρ i x)
      have hR : ENNReal.ofReal (v x) * W G σ ρ i x ≠ ∞ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hW
      have hN := nr d hd0 hd1 hd
      have hP : Pay G σ ρ i x ≠ ∞ := ne_top_of_le_ne_top hR (le_add_self.trans hN)
      have h0 : 0 ≤ (v x - d) * G.H σ ρ hk i d :=
        mul_nonneg (sub_nonneg.2 hd.le) measureReal_nonneg
      have := ENNReal.toReal_mono hR hN
      rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hP, ENNReal.toReal_ofReal h0,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (h.values.pos x hx).le] at this
      linarith
    have hst := hm hs ht hlt
    have d1 := dev _ ht nrt at' (beta v k q.1) (hb _ hs).1.le (h.below _ hs) (hst.trans (hb _ ht).2)
    unfold B73b.Pair
    rw [← beta_eq h0.le, ← beta_eq (h0.trans hlt).le]
    constructor
    · linear_combination d1
    · have key : (v q.1 - beta v k q.2) * G.H σ ρ hk i (beta v k q.2)
          ≤ (v q.1 - beta v k q.1) * G.H σ ρ hk i (beta v k q.1) := by
        by_cases hc : beta v k q.2 < v q.1
        · exact dev _ hs nrs as _ (hb _ ht).1.le (h.below _ ht) hc
        · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (not_lt.1 hc))
            measureReal_nonneg).trans (mul_nonneg (sub_nonneg.2 (hb _ hs).2.le)
            measureReal_nonneg)
      linear_combination key

include h in
/-- Conclusions of item 2: `H i (β t) = t^k`, ties of types and zero bids do not matter, the winner
is the highest type, `W = t^k` and `Pay = t^k β`. -/
theorem law :
    (∀ i, ∀ t ∈ Ioo (0:ℝ) 1, G.H σ ρ hk i (beta v k t) = t^k) ∧
    (∀ i, ∀ᵐ ω ∂(μ σ ρ k), 0 < G.M hk i ω) ∧
    (∀ i, ∀ᵐ t ∂τ, ∀ᵐ ω ∂(μ σ ρ k), G.q i (upd i t ω)
      = {ω : S × (Fin (k+1) → ℝ × R) | ∀ j, j ≠ i → (ω.2 j).1 < t}.indicator (fun _ => 1) ω) ∧
    (∀ i, ∀ᵐ t ∂τ, Pay G σ ρ i t = ENNReal.ofReal (t^k * beta v k t)) := by
  have h2 := two_le hk
  obtain ⟨hb, hm, hc, _⟩ := beta_facts G σ ρ hk h
  have pow : ∀ i, ∃ C : ℝ, C ∈ Icc (0:ℝ) 1 ∧
      ∀ t ∈ Ioo (0:ℝ) 1, G.H σ ρ hk i (beta v k t) = C * t^k := fun i => by
    simpa using B73b.G_power h2 h.values (lawStep G σ ρ hk h i)
  choose C hC hH using pow
  -- no atom at 0
  have Mpos : ∀ i, ∀ᵐ ω ∂(μ σ ρ k), 0 < G.M hk i ω := by
    intro i
    have h0 : (μ σ ρ k).real {ω | G.M hk i ω ≤ 0} ≤ 0 := by
      have l : Tendsto (fun t : ℝ => C i * t^k) (𝓝[>] 0) (𝓝 0) := by
        have : Tendsto (fun t : ℝ => C i * t^k) (𝓝 0) (𝓝 (C i * 0^k)) :=
          (by fun_prop : Continuous fun t : ℝ => C i * t^k).tendsto 0
        rw [zero_pow (by omega : k ≠ 0), mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      refine ge_of_tendsto l ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
      rw [← hH i t ht]
      exact measureReal_mono fun ω (hω : G.M hk i ω ≤ 0) =>
        show G.M hk i ω < beta v k t from hω.trans_lt (hb t ht).1
    have h1 : (μ σ ρ k) {ω | G.M hk i ω ≤ 0} = 0 :=
      (measureReal_eq_zero_iff (measure_ne_top _ _)).1 (le_antisymm h0 measureReal_nonneg)
    rw [ae_iff]
    simpa only [not_lt] using h1
  -- the highest type wins
  have win : ∀ i, ∀ᵐ t ∂τ, ∀ᵐ ω ∂(μ σ ρ k), G.q i (upd i t ω)
      = {ω : S × (Fin (k+1) → ℝ × R) | ∀ j, j ≠ i → (ω.2 j).1 < t}.indicator (fun _ => 1) ω := by
    intro i
    have base : ∀ᵐ ω ∂(μ σ ρ k), ∀ l, G.q l ω ≠ 0 → ∀ j, (ω.2 j).1 ≤ (ω.2 l).1 := by
      filter_upwards [h.winner_c, Mpos 0] with ω hc h0
      exact hc (h0.trans_le (G.M_le_p hk 0 ω))
    have U := (upd_pres_μ σ ρ i).quasiMeasurePreserving.ae base
    filter_upwards [Measure.ae_ae_of_ae_prod U] with t ht
    have ne : ∀ᵐ ω ∂(μ σ ρ k), ∀ j, (ω.2 j).1 ≠ t := by
      have : ∀ᵐ x ∂(π ρ k), ∀ j, (x j).1 ≠ t := ae_all_iff.2 fun j =>
        π_ae_coord ρ j (ν_ae_fst ρ (Measure.ae_ne _ _))
      exact (show MeasurePreserving Prod.snd (μ σ ρ k) (π ρ k) from by
        unfold μ; exact measurePreserving_snd).quasiMeasurePreserving.ae this
    filter_upwards [ht, ne] with ω hω hne
    set ω' := upd i t ω with hω'
    have ti : (ω'.2 i).1 = t := by simp [hω', upd]
    have tj : ∀ j, j ≠ i → (ω'.2 j).1 = (ω.2 j).1 := fun j hj => by
      simp [hω', upd, Function.update_of_ne hj]
    by_cases hA : ∀ j, j ≠ i → (ω.2 j).1 < t
    · rw [indicator_of_mem (show ω ∈ {ω : S × (Fin (k+1) → ℝ × R) | ∀ j, j ≠ i → (ω.2 j).1 < t}
        from hA)]
      have z : ∀ j, j ≠ i → G.q j ω' = 0 := by
        intro j hj
        by_contra hq
        have := hω j hq i
        rw [ti, tj j hj] at this
        exact absurd (hA j hj) (not_lt.2 this)
      have := G.hq1 ω'
      rwa [Finset.sum_eq_single i (fun j _ hj => z j hj)
        (fun h => absurd (Finset.mem_univ i) h)] at this
    · rw [indicator_of_notMem (show ω ∉ {ω : S × (Fin (k+1) → ℝ × R) |
        ∀ j, j ≠ i → (ω.2 j).1 < t} from hA)]
      by_contra hq
      refine hA fun j hj => ?_
      have := hω i hq j
      rw [ti, tj j hj] at this
      exact lt_of_le_of_ne this (hne j)
  have Wt : ∀ i, ∀ᵐ t ∂τ, W G σ ρ i t = ENNReal.ofReal (t^k) := by
    intro i
    filter_upwards [win i, (ae_restrict_mem measurableSet_Ioo : ∀ᵐ t ∂τ, t ∈ Ioo (0:ℝ) 1)]
      with t ht t01
    set A := {ω : S × (Fin (k+1) → ℝ × R) | ∀ j, j ≠ i → (ω.2 j).1 < t} with hA
    have e : A = univ ×ˢ {x : Fin (k+1) → ℝ × R | ∀ j, j ≠ i → (x j).1 ∈ Iio t} := by
      ext ω; simp [hA]
    have Am : MeasurableSet A := by
      have : A = ⋂ j, ⋂ (_ : j ≠ i), {ω : S × (Fin (k+1) → ℝ × R) | (ω.2 j).1 < t} := by
        ext; simp [hA]
      rw [this]
      exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        measurableSet_lt (((measurable_pi_apply j).comp measurable_snd).fst) measurable_const
    have : W G σ ρ i t = ∫⁻ ω, A.indicator 1 ω ∂(μ σ ρ k) := by
      refine lintegral_congr_ae (ht.mono fun ω hω => ?_)
      show ENNReal.ofReal (G.q i (upd i t ω)) = _
      rw [hω]
      by_cases h : ω ∈ A
      · simp [indicator_of_mem h]
      · simp [indicator_of_notMem h]
    rw [this, lintegral_indicator_one Am, e, μ, Measure.prod_prod, measure_univ, one_mul,
      π_others ρ i measurableSet_Iio, τ_Iio t01.1.le t01.2.le, ENNReal.ofReal_pow t01.1.le]
  -- all bids are at most `β 1`
  have bb : ∀ i, ∀ᵐ ω ∂(μ σ ρ k), G.b i ω ≤ beta v k 1 := by
    intro i
    obtain ⟨j, hj⟩ := Play.others_nonempty hk i
    filter_upwards [h.bound_b j] with ω hω
    refine le_trans ?_ hω
    exact Finset.le_sup' (fun j => G.b j ω)
      (Finset.mem_erase.2 ⟨(Finset.ne_of_mem_erase hj).symm, Finset.mem_univ i⟩)
  have B1 : ∀ i, ∀ᵐ t ∂τ, Pay G σ ρ i t ≤ ENNReal.ofReal (beta v k 1) * W G σ ρ i t := by
    intro i
    have U := (upd_pres_μ σ ρ i).quasiMeasurePreserving.ae (bb i)
    filter_upwards [Measure.ae_ae_of_ae_prod U] with t ht
    unfold Pay W
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae (ht.mono fun ω hω => ?_)
    rw [mul_comm, ENNReal.ofReal_mul' (G.hq0 _ _)]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hω) _
  have b1 : 0 ≤ beta v k 1 := by
    have := (bb 0).exists
    obtain ⟨ω, hω⟩ := this
    exact (G.hB0 _ _).trans hω
  have pay : ∀ i, ∀ᵐ t ∂τ, (Pay G σ ρ i t) ≠ ∞ ∧
      (Pay G σ ρ i t).toReal = t^k * ((1 - C i) * v t + C i * beta v k t) ∧
      (1 - C i) * v t + C i * beta v k t ≤ beta v k 1 := by
    intro i
    filter_upwards [Wt i, B1 i, h.payoff_a i,
      (ae_restrict_mem measurableSet_Ioo : ∀ᵐ t ∂τ, t ∈ Ioo (0:ℝ) 1)] with t hW hB ha t01
    have htk : (0:ℝ) < t^k := pow_pos t01.1 _
    rw [hW] at hB ha
    rw [← ENNReal.ofReal_mul b1] at hB
    have fin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hB
    have le := ENNReal.toReal_mono ENNReal.ofReal_ne_top hB
    rw [ENNReal.toReal_ofReal (mul_nonneg b1 htk.le)] at le
    rw [ENNReal.toReal_ofReal htk.le, hH i t t01] at ha
    have e : (Pay G σ ρ i t).toReal = t^k * ((1 - C i) * v t + C i * beta v k t) := by
      linear_combination -ha
    refine ⟨fin, e, ?_⟩
    rw [e, mul_comm (beta v k 1)] at le
    exact le_of_mul_le_mul_left le htk
  have one : ∀ i, C i = 1 := by
    intro i
    refine B73b.constant_one h2 h.values (hC i).2 ?_
    refine (pay i).mp ((ae_restrict_mem measurableSet_Ioo :
      ∀ᵐ t ∂τ, t ∈ Ioo (0:ℝ) 1).mono fun t t01 ht => ?_)
    rw [← beta_eq t01.1.le, ← beta_eq zero_le_one]
    exact ht.2.2
  refine ⟨fun i t ht => by rw [hH i t ht, one i, one_mul], Mpos, win, fun i => ?_⟩
  filter_upwards [pay i] with t ht
  rw [← ENNReal.ofReal_toReal ht.1, ht.2.1, one i]
  congr 1
  ring

end

end B73

/-! ## Item 3: step (e), the strategies -/

namespace B73

variable {k : ℕ} {S R : Type*} [MeasurableSpace S] [MeasurableSpace R]
  (G : Play k S R) (σ : Measure S) (ρ : Measure R)
  [IsProbabilityMeasure σ] [IsProbabilityMeasure ρ]

/-- At a fixed signal, from the equality case at a.e. level: a floor `z0`, one nondecreasing
function `bs` with `max (b_i) z0 = bs (t_i)`, and no highest rival bid below `z0`. -/
lemma common (hk : 1 ≤ k) {s : S} (he : ∀ᵐ z ∂(volume : Measure ℝ), 0 < z → EqCase G ρ s z) :
    ∃ (z0 : ℝ) (bs : ℝ → ℝ), 0 ≤ z0 ∧ MonotoneOn bs (Ioo 0 1) ∧
      (∀ t ∈ Ioo (0:ℝ) 1, z0 ≤ bs t) ∧
      (∀ i, ∀ᵐ y ∂(ν ρ), max (G.B i (s, y)) z0 = bs y.1) ∧
      (∀ i, ∀ᵐ x ∂(π ρ k), z0 ≤ G.M hk i (s, x)) := by
  set A : Fin (k+1) → ℝ → Set (ℝ × R) := fun i z => {y | G.B i (s, y) < z} with hA
  set c : Fin (k+1) → ℝ → ℝ := fun i z => (ν ρ).real (A i z) with hc
  have Am : ∀ i z, MeasurableSet (A i z) := fun i z =>
    measurableSet_lt ((G.hBm i).comp measurable_prodMk_left) measurable_const
  have cm : ∀ i, Monotone (c i) := fun i a b hab =>
    measureReal_mono fun y (hy : G.B i (s, y) < a) => show G.B i (s, y) < b from hy.trans_le hab
  have c1 : ∀ i, Tendsto (c i) atTop (𝓝 1) := by
    intro i
    have mono : Monotone (A i) := fun a b hab y (hy : G.B i (s, y) < a) =>
      show G.B i (s, y) < b from hy.trans_le hab
    have U : (⋃ z, A i z) = univ := by
      refine eq_univ_of_forall fun y => mem_iUnion.2 ⟨G.B i (s, y) + 1, ?_⟩
      exact lt_add_one (G.B i (s, y))
    have t := tendsto_measure_iUnion_atTop (μ := ν ρ) mono
    rw [U, measure_univ] at t
    exact (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp t
  -- the levels at which some bidder never bids below
  set Z : Set ℝ := {z | 0 < z ∧ ∃ i, c i z = 0} with hZ
  have bdd : BddAbove (insert 0 Z) := by
    have : ∀ᶠ z in atTop, ∀ i, 0 < c i z :=
      eventually_all.2 fun i => (c1 i).eventually_const_lt zero_lt_one
    obtain ⟨n, hn⟩ := this.exists
    refine BddAbove.insert 0 ⟨n, fun z hz => le_of_not_gt fun hlt => ?_⟩
    obtain ⟨_, i, hi⟩ := hz
    have := cm i hlt.le
    linarith [hn i]
  set z0 := sSup (insert (0:ℝ) Z) with hz0
  have z00 : 0 ≤ z0 := le_csSup bdd (mem_insert _ _)
  have above : ∀ z, z0 < z → ∀ i, 0 < c i z := by
    intro z hz i
    refine lt_of_le_of_ne measureReal_nonneg fun h => ?_
    have : z ∈ Z := ⟨z00.trans_lt hz, i, h.symm⟩
    exact absurd (le_csSup bdd (mem_insert_of_mem _ this)) (not_le.2 hz)
  have good : ∀ a b : ℝ, 0 ≤ a → a < b → ∃ z ∈ Ioo a b, EqCase G ρ s z := by
    intro a b ha hab
    by_contra hcon
    push Not at hcon
    have : volume (Ioo a b) = 0 := by
      refine measure_mono_null (fun z hz => ?_) (ae_iff.1 he)
      intro h
      exact hcon z hz (h (ha.trans_lt hz.1))
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at this
    linarith
  -- countably many good levels above `z0`, dense there
  have pick : ∀ q : {q : ℚ × ℚ // max (q.1:ℝ) z0 < q.2}, ∃ z ∈ Ioo (max (q.1.1:ℝ) z0) q.1.2,
      EqCase G ρ s z := fun q => good _ _ (z00.trans (le_max_right _ _)) q.2
  choose d hd hde using pick
  set D := range d with hD
  have Dc : D.Countable := countable_range d
  have Dz : ∀ z ∈ D, z0 < z := by
    rintro z ⟨q, rfl⟩; exact (le_max_right _ _).trans_lt (hd q).1
  have Dd : ∀ a b : ℝ, z0 ≤ a → a < b → ∃ z ∈ D, z ∈ Ioo a b := by
    intro a b ha hab
    obtain ⟨p, hap, hpb⟩ := exists_rat_btwn hab
    obtain ⟨q, hpq, hqb⟩ := exists_rat_btwn hpb
    have h : max (p:ℝ) z0 < q := max_lt hpq ((ha.trans_lt hap).trans hpq)
    refine ⟨d ⟨(p, q), h⟩, mem_range_self _, ?_, ?_⟩
    · exact hap.trans ((le_max_left _ _).trans_lt (hd ⟨(p, q), h⟩).1)
    · exact (hd ⟨(p, q), h⟩).2.trans hqb
  have De : ∀ z ∈ D, EqCase G ρ s z := by
    rintro z ⟨q, rfl⟩; exact hde q
  -- at such a level everybody bids below exactly when the type is below `c 0 z`
  have same : ∀ z ∈ D, ∀ i, c i z = c 0 z ∧
      ∀ᵐ y ∂(ν ρ), (G.B i (s, y) < z ↔ y.1 < c 0 z) := by
    intro z hz i
    have h := (De z hz).1 (above z (Dz z hz)) i
    have h1 : c i z = c 0 z := h.1
    have h2 : (ν ρ).real (A i z ∩ {y | y.1 ≤ c 0 z}) = c 0 z := h.2
    refine ⟨h1, ?_⟩
    have c01 : c 0 z ≤ 1 := measureReal_le_one
    have c00 : 0 ≤ c 0 z := measureReal_nonneg
    have Tm : MeasurableSet {y : ℝ × R | y.1 ≤ c 0 z} :=
      measurableSet_le measurable_fst measurable_const
    have T : (ν ρ).real {y | y.1 ≤ c 0 z} = c 0 z := by
      have := ν_fst ρ (A := Iic (c 0 z)) measurableSet_Iic
      rw [τ_Iic2 c00 c01] at this
      rw [Measure.real, show {y : ℝ × R | y.1 ≤ c 0 z} = {y | y.1 ∈ Iic (c 0 z)} from rfl,
        this, ENNReal.toReal_ofReal c00]
    have e1 : (A i z ∩ {y | y.1 ≤ c 0 z} : Set (ℝ × R)) =ᵐ[ν ρ] A i z := by
      refine ae_eq_of_subset_of_measure_ge inter_subset_left ?_
        ((Am i z).inter Tm).nullMeasurableSet (measure_ne_top _ _)
      exact ((ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
        (h1.trans h2.symm)).le
    have e2 : (A i z ∩ {y | y.1 ≤ c 0 z} : Set (ℝ × R)) =ᵐ[ν ρ] {y | y.1 ≤ c 0 z} := by
      refine ae_eq_of_subset_of_measure_ge inter_subset_right ?_
        ((Am i z).inter Tm).nullMeasurableSet (measure_ne_top _ _)
      exact ((ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
        (T.trans h2.symm)).le
    have e := e1.symm.trans e2
    filter_upwards [e.mem_iff, ν_ae_fst ρ (Measure.ae_ne τ (c 0 z))] with y hy hne
    exact hy.trans ⟨fun h => lt_of_le_of_ne h hne, fun h => le_of_lt h⟩
  set bs : ℝ → ℝ := fun t => sInf {z | z ∈ D ∧ t < c 0 z} with hbs
  have bdb : ∀ t, BddBelow {z | z ∈ D ∧ t < c 0 z} := fun t =>
    ⟨z0, fun z hz => (Dz z hz.1).le⟩
  have ne : ∀ t < (1:ℝ), {z | z ∈ D ∧ t < c 0 z}.Nonempty := by
    intro t ht
    obtain ⟨n, hn⟩ := eventually_atTop.1 ((c1 0).eventually_const_lt ht)
    obtain ⟨z, hz, hz'⟩ := Dd (max n z0) (max n z0 + 1) (le_max_right _ _) (lt_add_one _)
    exact ⟨z, hz, hn z ((le_max_left _ _).trans hz'.1.le)⟩
  have low : ∀ t < (1:ℝ), z0 ≤ bs t := fun t ht =>
    le_csInf (ne t ht) fun z hz => (Dz z hz.1).le
  refine ⟨z0, bs, z00, ?_, fun t ht => low t ht.2, ?_, ?_⟩
  · intro a _ b hb hab
    exact csInf_le_csInf (bdb a) (ne b hb.2) fun z hz => ⟨hz.1, hab.trans_lt hz.2⟩
  · intro i
    have all : ∀ᵐ y ∂(ν ρ), ∀ z ∈ D, (G.B i (s, y) < z ↔ y.1 < c 0 z) :=
      (ae_ball_iff Dc).2 fun z hz => (same z hz i).2
    filter_upwards [all, ν_ae_fst ρ (ae_restrict_mem measurableSet_Ioo : ∀ᵐ t ∂τ,
      t ∈ Ioo (0:ℝ) 1)] with y hy y01
    refine le_antisymm (le_csInf (ne _ y01.2) fun z hz => ?_) (le_of_forall_gt_imp_ge_of_dense
      fun w hw => ?_)
    · exact max_le ((hy z hz.1).2 hz.2).le (Dz z hz.1).le
    · obtain ⟨z, hz, hz'⟩ := Dd _ w (le_max_right _ _) hw
      refine le_trans (csInf_le (bdb _) ⟨hz, (hy z hz).1 ?_⟩) hz'.2.le
      exact (le_max_left _ _).trans_lt hz'.1
  · intro i
    rcases z00.eq_or_lt with h0 | h0
    · exact ae_of_all _ fun x => h0 ▸ G.M0 hk i _
    have below : ∀ w < z0, ∀ᵐ x ∂(π ρ k), w < G.M hk i (s, x) := by
      intro w hw
      obtain ⟨z, hz, hze⟩ := good (max w 0) z0 (le_max_right _ _) (max_lt hw h0)
      have zpos : 0 < z := (le_max_right _ _).trans_lt hz.1
      obtain ⟨z', hz', hlt⟩ := exists_lt_of_lt_csSup (insert_nonempty _ _) hz.2
      rcases hz' with rfl | ⟨_, l, hl⟩
      · exact absurd hlt (not_lt.2 zpos.le)
      have hl0 : c l z = 0 := le_antisymm (hl ▸ cm l hlt.le) measureReal_nonneg
      have : ∃ m, m ≠ i ∧ c m z = 0 := by
        by_cases h : l = i
        · obtain ⟨j, hj, hj0⟩ := hze.2 l hl0
          exact ⟨j, h ▸ hj, hj0⟩
        · exact ⟨l, h, hl0⟩
      obtain ⟨m, hm, hm0⟩ := this
      have : ∀ᵐ y ∂(ν ρ), z ≤ G.B m (s, y) := by
        rw [ae_iff]
        simp only [not_le]
        exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 hm0
      filter_upwards [π_ae_coord ρ m this] with x hx
      refine ((le_max_left _ _).trans_lt hz.1).trans_le (hx.trans ?_)
      exact Finset.le_sup' (fun j => G.b j (s, x))
        (Finset.mem_erase.2 ⟨hm, Finset.mem_univ m⟩)
    have : ∀ᵐ x ∂(π ρ k), ∀ n : ℕ, z0 - 1/((n:ℝ)+1) < G.M hk i (s, x) :=
      ae_all_iff.2 fun n => below _ (sub_lt_self _ Nat.one_div_pos_of_nat)
    filter_upwards [this] with x hx
    have l : Tendsto (fun n : ℕ => z0 - 1/((n:ℝ)+1)) atTop (𝓝 z0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_sub z0
    exact le_of_tendsto' l fun n => (hx n).le

/-- Highest type among the others. -/
def topT (hk : 1 ≤ k) (i : Fin (k+1)) (x : Fin (k+1) → ℝ × R) : ℝ :=
  (Finset.univ.erase i).sup' (Play.others_nonempty hk i) (fun j => (x j).1)

lemma topT_meas (hk : 1 ≤ k) (i : Fin (k+1)) : Measurable (topT (R := R) hk i) := by
  have := Finset.measurable_sup' (Play.others_nonempty hk i)
    (f := fun j => fun x : Fin (k+1) → ℝ × R => (x j).1)
    (fun j _ => (measurable_pi_apply j).fst)
  unfold topT; convert this using 1; funext x; rw [Finset.sup'_apply]

/-- **Step (e).** Under the chain conclusions and the equality case of (K) at a.e. signal and level,
every bidder bids `β(type)` almost surely. -/
theorem strategies (hk : 1 ≤ k) {v : ℝ → ℝ} (h : Chain G σ ρ hk v)
    (he : ∀ᵐ s ∂σ, ∀ᵐ z ∂(volume : Measure ℝ), 0 < z → EqCase G ρ s z) :
    ∀ i, ∀ᵐ ω ∂(μ σ ρ k), G.b i ω = beta v k (ω.2 i).1 := by
  intro i
  obtain ⟨hb, hm, hc, hz⟩ := beta_facts G σ ρ hk h
  obtain ⟨hH, Mpos, win, pay⟩ := law G σ ρ hk h
  set T := topT (R := R) hk i with hT
  set η : Measure ℝ := (π ρ k).map T with hη
  have Tm : Measurable T := topT_meas hk i
  have T01 : ∀ᵐ x ∂(π ρ k), T x ∈ Ioo (0:ℝ) 1 := by
    filter_upwards [π_types ρ (k := k)] with x hx
    constructor
    · obtain ⟨j, hj⟩ := Play.others_nonempty hk i
      exact (hx j).1.trans_le (Finset.le_sup' (fun j => (x j).1) hj)
    · exact (Finset.sup'_lt_iff _).2 fun j _ => (hx j).2
  -- the law of the highest rival type has the density `k t^(k-1)`
  have Tlt : ∀ t : ℝ, {x : Fin (k+1) → ℝ × R | T x < t} = {x | ∀ j, j ≠ i → (x j).1 ∈ Iio t} := by
    intro t; ext x
    simp [hT, topT, Finset.sup'_lt_iff]
  have Tlaw : η = τ.withDensity (fun t => ENNReal.ofReal (k * t^(k-1))) := by
    have : IsProbabilityMeasure η := (Measure.isProbabilityMeasure_map_iff Tm.aemeasurable).2 inferInstance
    refine Measure.ext_of_Iic _ _ fun y => ?_
    have key : ∀ y ∈ Icc (0:ℝ) 1, η (Iic y) = ENNReal.ofReal (y^k) ∧
        τ.withDensity (fun t => ENNReal.ofReal (k * t^(k-1))) (Iic y) = ENNReal.ofReal (y^k) := by
      intro y hy
      constructor
      · rw [hη, Measure.map_apply Tm measurableSet_Iic]
        have : T ⁻¹' Iic y = {x | ∀ j, j ≠ i → (x j).1 ∈ Iic y} := by
          ext x; simp [hT, topT, Finset.sup'_le_iff]
        rw [this, π_others ρ i measurableSet_Iic, τ_Iic2 hy.1 hy.2, ENNReal.ofReal_pow hy.1]
      · rw [withDensity_apply _ measurableSet_Iic, τ, Measure.restrict_restrict measurableSet_Iic]
        have e : (Iic y ∩ Ioo (0:ℝ) 1 : Set ℝ) =ᵐ[volume] Ioc 0 y := by
          refine eventuallyEq_set.2 ((Measure.ae_ne volume (1:ℝ)).mono fun x hx => ?_)
          exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, lt_of_le_of_ne (h.2.trans hy.2) hx⟩⟩
        rw [setLIntegral_congr e, ← ofReal_integral_eq_lintegral_ofReal]
        · rw [← intervalIntegral.integral_of_le hy.1]
          have hw := B73b.w_int (N := k+1) (two_le hk) 0 y
          rw [show k + 1 - 2 = k - 1 by omega, show k + 1 - 1 = k by omega] at hw
          push_cast at hw
          simp only [add_sub_cancel_right] at hw
          rw [hw, zero_pow (by omega : k ≠ 0), sub_zero]
        · exact (by fun_prop : Continuous fun t : ℝ => (k:ℝ) * t^(k-1)).integrableOn_Ioc
        · exact (ae_restrict_mem measurableSet_Ioc).mono fun t ht =>
            mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht.1.le _)
    rcases lt_trichotomy y 0 with hy | hy | hy
    · have a := key 0 (by simp)
      rw [zero_pow (by omega : k ≠ 0), ENNReal.ofReal_zero] at a
      rw [measure_mono_null (Iic_subset_Iic.2 hy.le) a.1,
        measure_mono_null (Iic_subset_Iic.2 hy.le) a.2]
    · have a := key y (by rw [hy]; simp)
      rw [a.1, a.2]
    rcases le_or_gt y 1 with hy1 | hy1
    · have a := key y ⟨hy.le, hy1⟩
      rw [a.1, a.2]
    · have a := key 1 (by simp)
      rw [one_pow, ENNReal.ofReal_one] at a
      have : IsProbabilityMeasure (τ.withDensity (fun t => ENNReal.ofReal (k * t^(k-1)))) := by
        constructor
        refine le_antisymm ?_ (a.2 ▸ measure_mono (subset_univ _))
        refine le_of_eq_of_le (measure_congr ?_) a.2.le
        have : ∀ᵐ t ∂τ, t ≤ 1 := (ae_restrict_mem measurableSet_Ioo).mono fun t ht => ht.2.le
        exact (eventuallyEq_univ.2 ((withDensity_absolutelyContinuous τ _).ae_le this)).symm
      have up : ∀ (m : Measure ℝ) [IsProbabilityMeasure m], m (Iic 1) = 1 → m (Iic y) = 1 :=
        fun m _ h => le_antisymm prob_le_one (h ▸ measure_mono (Iic_subset_Iic.2 hy1.le))
      rw [up _ a.1, up _ a.2]
  have ητ : η ≪ τ := Tlaw ▸ withDensity_absolutelyContinuous τ _
  have τη : τ ≪ η := by
    rw [Tlaw]
    refine withDensity_absolutelyContinuous' (by fun_prop) ?_
    refine (ae_restrict_mem measurableSet_Ioo).mono fun t ht => ?_
    have : (0:ℝ) < k := by exact_mod_cast hk
    exact (ENNReal.ofReal_pos.2 (mul_pos this (pow_pos ht.1 _))).ne'
  have qmp : Measure.QuasiMeasurePreserving T (π ρ k) τ := ⟨Tm.aemeasurable, ητ⟩
  -- the bid of the winning type, read off the payments
  set f : S × (Fin (k+1) → ℝ × R) → ℝ≥0∞ :=
    fun ω => ENNReal.ofReal (G.q i ω * G.b i ω) with hf
  have fm : Measurable f := ((G.hqm i).mul (G.bm i)).ennreal_ofReal
  set F : S × ℝ → ℝ≥0∞ := fun p => ∫⁻ x, f (p.1, Function.update x i (p.2, (x i).2)) ∂(π ρ k)
    with hF
  have Fm : Measurable F := by
    refine Measurable.lintegral_prod_right'
      (f := fun q : (S × ℝ) × (Fin (k+1) → ℝ × R) =>
        f (q.1.1, Function.update q.2 i (q.1.2, (q.2 i).2))) ?_
    refine fm.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_pi_iff.2 fun j => ?_))
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self]
      exact (measurable_snd.comp measurable_fst).prodMk
        (((measurable_pi_apply j).comp measurable_snd).snd)
    · simp only [Function.update_of_ne hj]
      exact (measurable_pi_apply j).comp measurable_snd
  set g : S × ℝ → ℝ := fun p => (F p / ENNReal.ofReal (p.2^k)).toReal with hg
  have gm : Measurable g :=
    (Fm.div (measurable_snd.pow_const k).ennreal_ofReal).ennreal_toReal
  -- what holds at a good signal
  have at_s : ∀ᵐ s ∂σ, ∃ bs : ℝ → ℝ, ∃ z0 : ℝ, 0 ≤ z0 ∧ (∀ t ∈ Ioo (0:ℝ) 1, z0 ≤ bs t) ∧
      (∀ᵐ y ∂(ν ρ), max (G.B i (s, y)) z0 = bs y.1) ∧
      (∀ᵐ x ∂(π ρ k), G.M hk i (s, x) = bs (T x)) ∧
      (∀ᵐ t ∂τ, F (s, t) = ENNReal.ofReal (bs t) * ENNReal.ofReal (t^k)) := by
    have wc : ∀ᵐ s ∂σ, ∀ᵐ x ∂(π ρ k), 0 < G.p (s, x) →
        ∀ l, G.q l (s, x) ≠ 0 → ∀ j, (x j).1 ≤ (x l).1 :=
      Measure.ae_ae_of_ae_prod h.winner_c
    have mp : ∀ᵐ s ∂σ, ∀ᵐ x ∂(π ρ k), 0 < G.M hk i (s, x) :=
      Measure.ae_ae_of_ae_prod (Mpos i)
    filter_upwards [he, wc, mp] with s hes hwc hmp
    obtain ⟨z0, bs, z00, mono, low, hmax, hM⟩ := common G ρ hk hes
    have all : ∀ᵐ x ∂(π ρ k), ∀ j, max (G.B j (s, x j)) z0 = bs (x j).1 :=
      ae_all_iff.2 fun j => π_ae_coord ρ j (hmax j)
    refine ⟨bs, z0, z00, low, hmax i, ?_, ?_⟩
    · filter_upwards [all, hM i, π_types ρ (k := k)] with x hx hMx h01
      have e : G.M hk i (s, x) = (Finset.univ.erase i).sup' (Play.others_nonempty hk i)
          (fun j => bs (x j).1) := by
        refine le_antisymm (Finset.sup'_le _ _ fun j hj => ?_) (Finset.sup'_le _ _ fun j hj => ?_)
        · exact (le_max_left _ _).trans ((hx j).le.trans
            (Finset.le_sup' (fun j => bs (x j).1) hj))
        · rw [← hx j]
          exact max_le (Finset.le_sup' (fun j => G.b j (s, x)) hj) hMx
      obtain ⟨j, hj, hjT⟩ := Finset.exists_mem_eq_sup' (Play.others_nonempty hk i)
        (fun j => (x j).1)
      have hjT : T x = (x j).1 := hjT
      rw [e, hjT]
      refine le_antisymm (Finset.sup'_le _ _ fun l hl => ?_)
        (Finset.le_sup' (fun j => bs (x j).1) hj)
      exact mono (h01 l) (h01 j) (hjT ▸ Finset.le_sup' (fun j => (x j).1) hl)
    · have P : ∀ᵐ x ∂(π ρ k), G.q i (s, x) * G.b i (s, x) = G.q i (s, x) * bs (x i).1 := by
        filter_upwards [all, hM i] with x hx hMx
        by_cases hq : G.q i (s, x) = 0
        · rw [hq, zero_mul, zero_mul]
        have : G.M hk i (s, x) ≤ G.b i (s, x) :=
          Finset.sup'_le _ _ fun j _ => G.hqw i (s, x) hq j
        rw [← hx i, max_eq_left (show z0 ≤ G.B i (s, x i) from hMx.trans this)]
        rfl
      have U1 := (upd_pres ρ (k := k) i).quasiMeasurePreserving.ae P
      have U2 : ∀ᵐ t ∂τ, ∀ᵐ x ∂(π ρ k),
          G.q i (upd i t (s, x)) = {ω : S × (Fin (k+1) → ℝ × R) |
            ∀ j, j ≠ i → (ω.2 j).1 < t}.indicator (fun _ => 1) (s, x) := by
        have base : ∀ᵐ x ∂(π ρ k), G.M hk i (s, x) > 0 := hmp
        have both : ∀ᵐ x ∂(π ρ k), (∀ l, G.q l (s, x) ≠ 0 → ∀ j, (x j).1 ≤ (x l).1) := by
          filter_upwards [hwc, base] with x h1 h2
          exact h1 (h2.trans_le (G.M_le_p hk i (s, x)))
        have U := (upd_pres ρ (k := k) i).quasiMeasurePreserving.ae both
        filter_upwards [Measure.ae_ae_of_ae_prod U] with t ht
        have ne : ∀ᵐ x ∂(π ρ k), ∀ j, (x j).1 ≠ t := ae_all_iff.2 fun j =>
          π_ae_coord ρ j (ν_ae_fst ρ (Measure.ae_ne _ _))
        filter_upwards [ht, ne] with x hx hne
        set x' := Function.update x i (t, (x i).2) with hx'
        have eu : upd i t (s, x) = (s, x') := rfl
        rw [eu]
        have ti : (x' i).1 = t := by simp [hx']
        have tj : ∀ j, j ≠ i → (x' j).1 = (x j).1 := fun j hj => by
          simp [hx', Function.update_of_ne hj]
        by_cases hA : ∀ j, j ≠ i → (x j).1 < t
        · rw [indicator_of_mem (show (s, x) ∈ {ω : S × (Fin (k+1) → ℝ × R) |
            ∀ j, j ≠ i → (ω.2 j).1 < t} from hA)]
          have z : ∀ j, j ≠ i → G.q j (s, x') = 0 := by
            intro j hj
            by_contra hq
            have := hx j hq i
            rw [ti, tj j hj] at this
            exact absurd (hA j hj) (not_lt.2 this)
          have := G.hq1 (s, x')
          rwa [Finset.sum_eq_single i (fun j _ hj => z j hj)
            (fun h => absurd (Finset.mem_univ i) h)] at this
        · rw [indicator_of_notMem (show (s, x) ∉ {ω : S × (Fin (k+1) → ℝ × R) |
            ∀ j, j ≠ i → (ω.2 j).1 < t} from hA)]
          by_contra hq
          refine hA fun j hj => ?_
          have := hx i hq j
          rw [ti, tj j hj] at this
          exact lt_of_le_of_ne this (hne j)
      filter_upwards [Measure.ae_ae_of_ae_prod U1, U2,
        (ae_restrict_mem measurableSet_Ioo : ∀ᵐ t ∂τ, t ∈ Ioo (0:ℝ) 1)] with t h1 h2 t01
      set E := {x : Fin (k+1) → ℝ × R | ∀ j, j ≠ i → (x j).1 ∈ Iio t} with hE
      have Em : MeasurableSet E := by
        rw [hE, ← Tlt t]
        exact measurableSet_lt Tm measurable_const
      have : F (s, t) = ∫⁻ x, E.indicator (fun _ => ENNReal.ofReal (bs t)) x ∂(π ρ k) := by
        refine lintegral_congr_ae ?_
        filter_upwards [h1, h2] with x hx1 hx2
        show ENNReal.ofReal (G.q i (s, Function.update x i (t, (x i).2))
          * G.b i (s, Function.update x i (t, (x i).2))) = _
        rw [hx1, Function.update_self]
        have : G.q i (s, Function.update x i (t, (x i).2))
            = E.indicator (fun _ => 1) x := by
          refine (show _ = _ from hx2).trans ?_
          by_cases hA : ∀ j, j ≠ i → (x j).1 < t
          · rw [indicator_of_mem (show x ∈ E from hA), indicator_of_mem
              (show (s, x) ∈ {ω : S × (Fin (k+1) → ℝ × R) | ∀ j, j ≠ i → (ω.2 j).1 < t} from hA)]
          · rw [indicator_of_notMem (show x ∉ E from hA), indicator_of_notMem
              (show (s, x) ∉ {ω : S × (Fin (k+1) → ℝ × R) | ∀ j, j ≠ i → (ω.2 j).1 < t} from hA)]
        rw [this]
        by_cases hx : x ∈ E
        · simp [indicator_of_mem hx]
        · simp [indicator_of_notMem hx]
      rw [this, lintegral_indicator_const Em, π_others ρ i measurableSet_Iio,
        τ_Iio t01.1.le t01.2.le, ENNReal.ofReal_pow t01.1.le]
  -- `g` is the bid of the winning type
  have at_g : ∀ᵐ s ∂σ, ∃ bs : ℝ → ℝ, ∃ z0 : ℝ, 0 ≤ z0 ∧ (∀ t ∈ Ioo (0:ℝ) 1, z0 ≤ bs t) ∧
      (∀ᵐ y ∂(ν ρ), max (G.B i (s, y)) z0 = bs y.1) ∧
      (∀ᵐ x ∂(π ρ k), G.M hk i (s, x) = bs (T x)) ∧
      (∀ᵐ t ∂τ, F (s, t) = ENNReal.ofReal (g (s, t)) * ENNReal.ofReal (t^k)) ∧
      (∀ᵐ t ∂τ, g (s, t) = bs t) := by
    filter_upwards [at_s] with s ⟨bs, z0, z00, low, hmax, hM, hFs⟩
    have e : ∀ᵐ t ∂τ, g (s, t) = bs t := by
      filter_upwards [hFs, (ae_restrict_mem measurableSet_Ioo : ∀ᵐ t ∂τ, t ∈ Ioo (0:ℝ) 1)]
        with t ht t01
      have htk : (0:ℝ) < t^k := pow_pos t01.1 _
      show (F (s, t) / ENNReal.ofReal (t^k)).toReal = _
      rw [ht, ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.2 htk).ne' ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (z00.trans (low t t01))]
    refine ⟨bs, z0, z00, low, hmax, hM, ?_, e⟩
    filter_upwards [hFs, e] with t ht ht'
    rw [ht, ht']
  have gs : ∀ᵐ s ∂σ, (∀ᵐ x ∂(π ρ k), G.M hk i (s, x) = g (s, T x)) ∧
      (∀ᵐ t ∂τ, F (s, t) = ENNReal.ofReal (g (s, t)) * ENNReal.ofReal (t^k)) := by
    filter_upwards [at_g] with s ⟨bs, z0, _, _, _, hM, hF', e⟩
    refine ⟨?_, hF'⟩
    filter_upwards [hM, (Measure.QuasiMeasurePreserving.ae qmp e)] with x hx hx'
    rw [hx, hx']
  -- `E[g(s,t) | t] = β(t)`
  have mean : ∀ᵐ t ∂τ, ∫⁻ s, ENNReal.ofReal (g (s, t)) ∂σ = ENNReal.ofReal (beta v k t) := by
    have sw : ∀ᵐ t ∂τ, ∀ᵐ s ∂σ,
        F (s, t) = ENNReal.ofReal (g (s, t)) * ENNReal.ofReal (t^k) := by
      have m : MeasurableSet {p : S × ℝ | F p = ENNReal.ofReal (g p) * ENNReal.ofReal (p.2^k)} :=
        measurableSet_eq_fun Fm (gm.ennreal_ofReal.mul
          (measurable_snd.pow_const k).ennreal_ofReal)
      exact (Measure.ae_ae_comm (μ := σ) (ν := τ)
        (p := fun s t => F (s, t) = ENNReal.ofReal (g (s, t)) * ENNReal.ofReal (t^k)) m).1
        (gs.mono fun s hs => hs.2)
    filter_upwards [sw, pay i, (ae_restrict_mem measurableSet_Ioo : ∀ᵐ t ∂τ, t ∈ Ioo (0:ℝ) 1)]
      with t ht hp t01
    have htk : (0:ℝ) < t^k := pow_pos t01.1 _
    have P : Pay G σ ρ i t = ∫⁻ s, F (s, t) ∂σ := by
      have m : Measurable (fun ω => f (upd i t ω)) := by
        refine fm.comp (measurable_fst.prodMk (measurable_pi_iff.2 fun j => ?_))
        by_cases hj : j = i
        · subst hj
          simp only [Function.update_self]
          exact measurable_const.prodMk (((measurable_pi_apply j).comp measurable_snd).snd)
        · simp only [Function.update_of_ne hj]
          exact (measurable_pi_apply j).comp measurable_snd
      exact lintegral_prod _ m.aemeasurable
    rw [lintegral_congr_ae ht, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, hp,
      ENNReal.ofReal_mul htk.le, mul_comm (ENNReal.ofReal (t^k))] at P
    exact ((ENNReal.mul_left_inj (ENNReal.ofReal_pos.2 htk).ne' ENNReal.ofReal_ne_top).1 P).symm
  -- the highest rival bid has the law of `β(highest rival type)`
  have β0 : ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ beta v k t := fun t ht => (hb t ht).1.le
  have b1 : ∀ t ∈ Ioo (0:ℝ) 1, beta v k t ≤ beta v k 1 := by
    intro t ht
    obtain ⟨ω, hω⟩ := (h.bound_b i).exists
    have lim : Tendsto (fun u : ℝ => G.H σ ρ hk i (beta v k u)) (𝓝[<] 1) (𝓝 1) := by
      have : Tendsto (fun u : ℝ => u^k) (𝓝 1) (𝓝 (1^k)) :=
        (continuous_pow k).tendsto 1
      rw [one_pow] at this
      refine (this.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with u hu using (hH i u hu).symm
    refine le_of_not_gt fun hlt => ?_
    have H1 : G.H σ ρ hk i (beta v k t) = 1 := by
      refine le_antisymm measureReal_le_one ?_
      have : (μ σ ρ k).real univ ≤ G.H σ ρ hk i (beta v k t) := by
        refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
        filter_upwards [h.bound_b i] with ω hω _
        exact hω.trans_lt hlt
      simpa using this
    rw [hH i t ht] at H1
    exact absurd H1 (pow_lt_one₀ ht.1.le ht.2 (by omega)).ne
  have βm : AEMeasurable (beta v k) τ :=
    aemeasurable_restrict_of_monotoneOn measurableSet_Ioo hm.monotoneOn
  have Zm : AEMeasurable (fun ω : S × (Fin (k+1) → ℝ × R) => beta v k (T ω.2)) (μ σ ρ k) := by
    have q2 : Measure.QuasiMeasurePreserving Prod.snd (μ σ ρ k) (π ρ k) := by
      unfold μ; exact Measure.quasiMeasurePreserving_snd
    have qT : Measure.QuasiMeasurePreserving (fun ω : S × (Fin (k+1) → ℝ × R) => T ω.2)
        (μ σ ρ k) τ :=
      ⟨(Tm.comp measurable_snd).aemeasurable,
        (Measure.QuasiMeasurePreserving.comp qmp q2).absolutelyContinuous⟩
    exact βm.comp_quasiMeasurePreserving qT
  set X := G.M hk i with hX
  set Y := fun ω : S × (Fin (k+1) → ℝ × R) => beta v k (T ω.2) with hY
  have Xm : Measurable X := G.Mm hk i
  have q2 : Measure.QuasiMeasurePreserving Prod.snd (μ σ ρ k) (π ρ k) := by
    unfold μ; exact Measure.quasiMeasurePreserving_snd
  have Y01 : ∀ᵐ ω ∂(μ σ ρ k), 0 ≤ Y ω ∧ Y ω ≤ beta v k 1 := by
    filter_upwards [(Measure.QuasiMeasurePreserving.ae q2 T01)] with ω hω using ⟨β0 _ hω, b1 _ hω⟩
  have X01 : ∀ᵐ ω ∂(μ σ ρ k), 0 ≤ X ω ∧ X ω ≤ beta v k 1 := by
    filter_upwards [h.bound_b i] with ω hω using ⟨G.M0 hk i ω, hω⟩
  have inv : ∀ {Q : S × (Fin (k+1) → ℝ × R) → ℝ}, AEMeasurable Q (μ σ ρ k) →
      (∀ᵐ ω ∂(μ σ ρ k), 0 ≤ Q ω ∧ Q ω ≤ beta v k 1) →
      ∀ {P : S × (Fin (k+1) → ℝ × R) → ℝ}, AEMeasurable P (μ σ ρ k) →
      (∀ᵐ ω ∂(μ σ ρ k), 0 ≤ P ω ∧ P ω ≤ beta v k 1) →
      Integrable (fun ω => P ω * Q ω) (μ σ ρ k) := by
    intro Q Qm hQ P Pm hP
    refine Integrable.of_bound (Pm.mul Qm).aestronglyMeasurable (beta v k 1 * beta v k 1) ?_
    filter_upwards [hP, hQ] with ω h1 h2
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1.1 h2.1)]
    exact mul_le_mul h1.2 h2.2 h2.1 (h1.1.trans h1.2)
  have law_eq : (μ σ ρ k).map X = (μ σ ρ k).map Y := by
    have : IsProbabilityMeasure ((μ σ ρ k).map X) :=
      (Measure.isProbabilityMeasure_map_iff Xm.aemeasurable).2 inferInstance
    have : IsProbabilityMeasure ((μ σ ρ k).map Y) := (Measure.isProbabilityMeasure_map_iff Zm).2 inferInstance
    refine Measure.ext_of_Ico _ _ fun a b hab => ?_
    -- compare the two distribution functions on `Iio`
    have io : ∀ d : ℝ, (μ σ ρ k).map X (Iio d) = (μ σ ρ k).map Y (Iio d) := by
      intro d
      rw [Measure.map_apply Xm measurableSet_Iio, Measure.map_apply_of_aemeasurable Zm
        measurableSet_Iio]
      rcases le_or_gt d 0 with hd | hd
      · have z : ∀ W : S × (Fin (k+1) → ℝ × R) → ℝ, (∀ᵐ ω ∂(μ σ ρ k), 0 ≤ W ω ∧ W ω ≤ beta v k 1) →
            (μ σ ρ k) (W ⁻¹' Iio d) = 0 := by
          intro W hW
          refine measure_mono_null (fun ω (hω : W ω < d) => ?_) (ae_iff.1 hW)
          exact fun c => absurd (hω.trans_le hd) (not_lt.2 c.1)
        rw [z X X01, z Y Y01]
      rcases le_or_gt (beta v k 1) d with h1 | h1
      · -- above `β 1` both are 1: use levels `β t` with `t → 1`
        have one : ∀ W : S × (Fin (k+1) → ℝ × R) → ℝ,
            (∀ t ∈ Ioo (0:ℝ) 1, ENNReal.ofReal (t^k) ≤ (μ σ ρ k) (W ⁻¹' Iio (beta v k t))) →
            (μ σ ρ k) (W ⁻¹' Iio d) = 1 := by
          intro W hW
          refine le_antisymm prob_le_one ?_
          have l : Tendsto (fun t : ℝ => ENNReal.ofReal (t^k)) (𝓝[<] 1) (𝓝 1) := by
            have : Tendsto (fun u : ℝ => u^k) (𝓝 1) (𝓝 (1^k)) := (continuous_pow k).tendsto 1
            rw [one_pow] at this
            simpa using ENNReal.tendsto_ofReal (this.mono_left nhdsWithin_le_nhds)
          refine le_of_tendsto l ?_
          filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with t ht
          exact (hW t ht).trans (measure_mono
            (preimage_mono (Iio_subset_Iio ((b1 t ht).trans h1))))
        have hX' : ∀ t ∈ Ioo (0:ℝ) 1, (μ σ ρ k) (X ⁻¹' Iio (beta v k t))
            = ENNReal.ofReal (t^k) := fun t ht => by
          rw [← hH i t ht]; exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
        have hY' : ∀ t ∈ Ioo (0:ℝ) 1, (μ σ ρ k) (Y ⁻¹' Iio (beta v k t))
            = ENNReal.ofReal (t^k) := by
          intro t ht
          have e : (Y ⁻¹' Iio (beta v k t) : Set _) =ᵐ[μ σ ρ k]
              (univ ×ˢ {x | T x < t} : Set (S × (Fin (k+1) → ℝ × R))) := by
            refine eventuallyEq_set.2 (((Measure.QuasiMeasurePreserving.ae q2 T01)).mono fun ω hω => ?_)
            show beta v k (T ω.2) < beta v k t ↔ ω ∈ (univ ×ˢ {x | T x < t} : Set _)
            rw [hm.lt_iff_lt hω ht]; simp
          rw [measure_congr e, μ, Measure.prod_prod, measure_univ, one_mul, Tlt,
            π_others ρ i measurableSet_Iio, τ_Iio ht.1.le ht.2.le, ENNReal.ofReal_pow ht.1.le]
        rw [one X fun t ht => (hX' t ht).ge, one Y fun t ht => (hY' t ht).ge]
      · -- `d = β t`
        have : ∃ t ∈ Ioo (0:ℝ) 1, beta v k t = d := by
          obtain ⟨a, ha, had⟩ : ∃ a ∈ Ioo (0:ℝ) 1, beta v k a < d :=
            ((show ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo (0:ℝ) 1 from Ioo_mem_nhdsGT (by norm_num)).and
              (hz.eventually_lt_const hd) |> Eventually.exists)
          obtain ⟨c, hc1, hcd⟩ : ∃ c ∈ Ioo (0:ℝ) 1, d < beta v k c := by
            by_contra hcon
            push Not at hcon
            have lim : Tendsto (fun u : ℝ => G.H σ ρ hk i d) (𝓝[<] 1) (𝓝 (G.H σ ρ hk i d)) :=
              tendsto_const_nhds
            have H1 : G.H σ ρ hk i d = 1 := by
              refine le_antisymm measureReal_le_one ?_
              have l : Tendsto (fun u : ℝ => u^k) (𝓝[<] 1) (𝓝 1) := by
                have : Tendsto (fun u : ℝ => u^k) (𝓝 1) (𝓝 (1^k)) := (continuous_pow k).tendsto 1
                rw [one_pow] at this
                exact this.mono_left nhdsWithin_le_nhds
              refine le_of_tendsto l ?_
              filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with u hu
              rw [← hH i u hu]
              exact H_mono G σ ρ hk i (hcon u hu)
            -- `β 1 = lim β t ≤ d`
            have lb : Tendsto (beta v k) (𝓝[<] 1) (𝓝 (beta v k 1)) := by
              have hv := h.values
              have hi : IntegrableOn (fun r => r^(k-1) * v r) (Ioc 0 1) := by
                have : IntegrableOn v (Ioc 0 1) := hv.int.congr_set_ae Ioo_ae_eq_Ioc.symm
                refine this.bdd_mul (c := 1) (by fun_prop) ?_
                refine (ae_restrict_mem measurableSet_Ioc).mono fun r hr => ?_
                rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr.1.le _)]
                exact pow_le_one₀ hr.1.le hr.2
              have ii : IntervalIntegrable (fun r => r^(k-1) * v r) volume 0 1 :=
                (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 hi
              have cp := intervalIntegral.continuousOn_primitive_interval' ii (a := 0)
                left_mem_uIcc
              rw [uIcc_of_le zero_le_one] at cp
              have e : ∀ u : ℝ, 0 ≤ u → beta v k u = k / u^k * ∫ r in (0:ℝ)..u, r^(k-1) * v r := by
                intro u hu
                unfold beta
                rw [intervalIntegral.integral_of_le hu, integral_Ioc_eq_integral_Ioo]
              have l1 : Tendsto (fun u : ℝ => u) (𝓝[<] 1) (𝓝[Icc 0 1] 1) := by
                refine tendsto_nhdsWithin_iff.2 ⟨nhdsWithin_le_nhds, ?_⟩
                filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with u hu
                  using ⟨hu.1.le, hu.2.le⟩
              have l2 := (cp 1 (by simp)).tendsto.comp l1
              have l3 : Tendsto (fun u : ℝ => (k:ℝ) / u^k) (𝓝[<] 1) (𝓝 ((k:ℝ) / 1^k)) :=
                (tendsto_const_nhds.div ((continuous_pow k).tendsto 1) (by simp)).mono_left
                  nhdsWithin_le_nhds
              rw [e 1 zero_le_one]
              refine (l3.mul l2).congr' ?_
              filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with u hu
                using (e u hu.1.le).symm
            refine absurd h1 (not_lt.2 (le_of_tendsto lb ?_))
            filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with u hu using hcon u hu
          have hac : a < c := (hm.lt_iff_lt ha hc1).1 (had.trans hcd)
          obtain ⟨t, ht, e⟩ := intermediate_value_Icc hac.le
            (hc.mono (Icc_subset_Ioo ha.1 hc1.2)) ⟨had.le, hcd.le⟩
          exact ⟨t, ⟨ha.1.trans_le ht.1, ht.2.trans_lt hc1.2⟩, e⟩
        obtain ⟨t, ht, rfl⟩ := this
        have e : (Y ⁻¹' Iio (beta v k t) : Set _) =ᵐ[μ σ ρ k]
            (univ ×ˢ {x | T x < t} : Set (S × (Fin (k+1) → ℝ × R))) := by
          refine eventuallyEq_set.2 (((Measure.QuasiMeasurePreserving.ae q2 T01)).mono fun ω hω => ?_)
          show beta v k (T ω.2) < beta v k t ↔ ω ∈ (univ ×ˢ {x | T x < t} : Set _)
          rw [hm.lt_iff_lt hω ht]; simp
        rw [measure_congr e, μ, Measure.prod_prod, measure_univ, one_mul, Tlt,
          π_others ρ i measurableSet_Iio, τ_Iio ht.1.le ht.2.le, ← ENNReal.ofReal_pow ht.1.le,
          ← hH i t ht]
        exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    rw [← Iio_sdiff_Iio, measure_sdiff (Iio_subset_Iio hab.le)
        measurableSet_Iio.nullMeasurableSet (measure_ne_top _ _),
      measure_sdiff (Iio_subset_Iio hab.le) measurableSet_Iio.nullMeasurableSet
        (measure_ne_top _ _), io, io]
  -- second moments agree
  have sq : ∫ ω, X ω * X ω ∂(μ σ ρ k) = ∫ ω, Y ω * Y ω ∂(μ σ ρ k) := by
    have m : AEStronglyMeasurable (fun d : ℝ => d * d) ((μ σ ρ k).map X) :=
      (continuous_id.mul continuous_id).aestronglyMeasurable
    have a := integral_map (μ := μ σ ρ k) Xm.aemeasurable m
    have b := integral_map (μ := μ σ ρ k) Zm (f := fun d : ℝ => d * d)
      (continuous_id.mul continuous_id).aestronglyMeasurable
    rw [← a, ← b, law_eq]
  -- the cross moment
  have cross : ∫ ω, X ω * Y ω ∂(μ σ ρ k) = ∫ ω, Y ω * Y ω ∂(μ σ ρ k) := by
    have XY := inv Zm Y01 Xm.aemeasurable X01
    have YY := inv Zm Y01 Zm Y01
    unfold μ at XY YY ⊢
    rw [integral_prod_symm _ XY, integral_prod_symm _ YY]
    have XgY : ∀ᵐ x ∂(π ρ k), ∀ᵐ s ∂σ, X (s, x) = g (s, T x) := by
      have m : MeasurableSet {p : S × (Fin (k+1) → ℝ × R) | X p = g (p.1, T p.2)} :=
        measurableSet_eq_fun Xm (gm.comp (measurable_fst.prodMk (Tm.comp measurable_snd)))
      exact (Measure.ae_ae_comm (μ := σ) (ν := π ρ k)
        (p := fun s x => X (s, x) = g (s, T x)) m).1 (gs.mono fun s hs => hs.1)
    refine integral_congr_ae ?_
    filter_upwards [XgY, (Measure.QuasiMeasurePreserving.ae qmp mean), T01] with x h1 h2 h3
    have : ∫ s, g (s, T x) ∂σ = beta v k (T x) := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun s => ENNReal.toReal_nonneg)
        (gm.comp measurable_prodMk_right).aestronglyMeasurable, h2,
        ENNReal.toReal_ofReal (β0 _ h3)]
    calc ∫ s, X (s, x) * Y (s, x) ∂σ = ∫ s, g (s, T x) * beta v k (T x) ∂σ :=
          integral_congr_ae (h1.mono fun s hs => by simp only [hs, hY])
      _ = ∫ s, Y (s, x) * Y (s, x) ∂σ := by
          rw [integral_mul_const, this]; simp [hY]
  have XeqY : X =ᵐ[μ σ ρ k] Y := by
    have XX := inv Xm.aemeasurable X01 Xm.aemeasurable X01
    have XY := inv Zm Y01 Xm.aemeasurable X01
    have YY := inv Zm Y01 Zm Y01
    have int : Integrable (fun ω => (X ω - Y ω)^2) (μ σ ρ k) := by
      refine ((XX.sub (XY.const_mul 2)).add YY).congr (ae_of_all _ fun ω => ?_)
      simp only [Pi.add_apply, Pi.sub_apply]; ring
    have zero : ∫ ω, (X ω - Y ω)^2 ∂(μ σ ρ k) = 0 := by
      have e : (fun ω => (X ω - Y ω)^2)
          = fun ω => X ω * X ω - 2 * (X ω * Y ω) + Y ω * Y ω := by
        funext ω; ring
      rw [e, integral_add (XX.sub' (XY.const_mul 2)) YY, integral_sub XX (XY.const_mul 2),
        integral_const_mul, sq, cross]
      ring
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) int).1 zero] with ω hω
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hω)
  -- conclude at a.e. signal
  have final : ∀ᵐ s ∂σ, ∀ᵐ y ∂(ν ρ), G.B i (s, y) = beta v k y.1 := by
    have XY : ∀ᵐ s ∂σ, ∀ᵐ x ∂(π ρ k), X (s, x) = Y (s, x) :=
      Measure.ae_ae_of_ae_prod XeqY
    filter_upwards [XY, gs, at_g] with s h1 h2 ⟨bs, z0, z00, low, hmax, _, _, e⟩
    set β' := βm.mk (beta v k) with hβ'
    have eβ : beta v k =ᵐ[τ] β' := βm.ae_eq_mk
    have e1 : ∀ᵐ x ∂(π ρ k), g (s, T x) = β' (T x) := by
      filter_upwards [h1, h2.1, (Measure.QuasiMeasurePreserving.ae qmp eβ)] with x a b c
      exact b.symm.trans (a.trans c)
    have m : MeasurableSet {t : ℝ | g (s, t) = β' t} :=
      measurableSet_eq_fun (gm.comp measurable_prodMk_left) βm.measurable_mk
    have e2 : ∀ᵐ t ∂τ, bs t = beta v k t := by
      have : ∀ᵐ t ∂η, g (s, t) = β' t := (ae_map_iff Tm.aemeasurable m).2 e1
      filter_upwards [τη.ae_le this, eβ, e] with t a b c
      rw [← c, a, ← b]
    have z0le : z0 = 0 := by
      refine le_antisymm (le_of_not_gt fun hpos => ?_) z00
      have small : ∀ᶠ t in 𝓝[>] (0:ℝ), beta v k t < z0 ∧ t ∈ Ioo (0:ℝ) 1 :=
        (hz.eventually_lt_const hpos).and (Ioo_mem_nhdsGT (by norm_num))
      obtain ⟨c, hc0, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 small
      have c0 : (0:ℝ) < min c 1 := lt_min hc0 one_pos
      have h0 : τ (Iio (min c 1)) = 0 := by
        refine measure_mono_null_ae ?_ (ae_iff.1 e2)
        filter_upwards [(ae_restrict_mem measurableSet_Ioo : ∀ᵐ t ∂τ, t ∈ Ioo (0:ℝ) 1)]
          with t t01 ht heq
        have := hsub ⟨t01.1, lt_of_lt_of_le ht (min_le_left _ _)⟩
        exact absurd (heq ▸ low t t01) (not_le.2 this.1)
      rw [τ_Iio c0.le (min_le_right _ _), ENNReal.ofReal_eq_zero] at h0
      exact absurd h0 (not_le.2 c0)
    filter_upwards [hmax, ν_ae_fst ρ e2] with y a b
    rw [z0le, max_eq_left (G.hB0 _ _), b] at a
    exact a
  have βq : Measure.QuasiMeasurePreserving (fun ω : S × (Fin (k+1) → ℝ × R) => (ω.2 i).1)
      (μ σ ρ k) τ := by
    have q1 := (show MeasurePreserving Prod.fst (ν ρ) τ from by
      unfold ν; exact measurePreserving_fst).comp
      (measurePreserving_eval (fun _ : Fin (k+1) => ν ρ) i)
    have q2 : Measure.QuasiMeasurePreserving Prod.snd (μ σ ρ k) (π ρ k) := by
      unfold μ; exact Measure.quasiMeasurePreserving_snd
    exact q1.quasiMeasurePreserving.comp q2
  have eβ := βm.ae_eq_mk
  have m : MeasurableSet {ω : S × (Fin (k+1) → ℝ × R) | G.b i ω = βm.mk (beta v k) (ω.2 i).1} :=
    measurableSet_eq_fun (G.bm i) (βm.measurable_mk.comp
      (((measurable_pi_apply i).comp measurable_snd).fst))
  have : ∀ᵐ ω ∂(μ σ ρ k), G.b i ω = βm.mk (beta v k) (ω.2 i).1 := by
    unfold μ at m ⊢
    refine (Measure.ae_prod_iff_ae_ae m).2 (final.mono fun s hs => ?_)
    refine π_ae_coord ρ i (P := fun y => G.B i (s, y) = βm.mk (beta v k) y.1) ?_
    filter_upwards [hs, ν_ae_fst ρ eβ] with y a b
    exact a.trans b
  filter_upwards [this, (Measure.QuasiMeasurePreserving.ae βq eβ)] with ω a b
  exact a.trans b.symm

end B73


end
end Third

/-! ## The theorem -/
namespace B73
open MeasureTheory Filter Set

variable {k : ℕ} {S R : Type*} [MeasurableSpace S] [MeasurableSpace R]
  (G : Play k S R) (σ : Measure S) (ρ : Measure R)
  [IsProbabilityMeasure σ] [IsProbabilityMeasure ρ]

/-- `k+1 ≥ 2` bidders: every bidder bids the usual equilibrium bid of their type almost surely. -/
theorem bids_eq_beta (hk : 1 ≤ k) {v : ℝ → ℝ} (hv : Value v) (hR : G.NoRegret σ ρ hk v) :
    ∀ i, ∀ᵐ ω ∂(μ σ ρ k), G.b i ω = beta v k (ω.2 i).1 := by
  obtain ⟨ha, hb, hc, hd⟩ := G.chain σ ρ hk hv hR
  have h : Chain G σ ρ hk v :=
    { values := ⟨hv.pos, hv.ratio, hv.int⟩
      below := fun t ht => (hv.beta_strict hk).monotoneOn ⟨ht.1.le, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩
        ht.2.le
      noRegret := hR
      payoff_a := ha
      bound_b := hb
      winner_c := hc }
  refine strategies G σ ρ hk h ?_
  filter_upwards [hd] with s hs
  have hs' := (ae_restrict_iff' measurableSet_Ioi).1 hs
  filter_upwards [hs'] with z hz hz0
  exact (E1_facts ρ hk (G.A s z) (G.Am s z)).2.2 (hz hz0)

end B73


/-! Auxiliary part. -/
section NV
noncomputable section
namespace B73
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal
variable {k : ℕ} {S R : Type*} [MeasurableSpace S] [MeasurableSpace R] (σ : Measure S) (ρ : Measure R) [IsProbabilityMeasure σ] [IsProbabilityMeasure ρ]
namespace Play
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
    ∃ G : Play k S R, (∀ i y, G.B i y = usualB v k y) ∧ G.NoRegret σ ρ hk v := by
  have hbc : Continuous (fun x : ℝ => beta v k (max 0 (min x 1))) :=
    (hv.beta_cont hk).comp_continuous (by fun_prop)
      (fun x => ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩)
  have hm : Measurable (usualB v k : S × (ℝ × R) → ℝ) :=
    hbc.measurable.comp (measurable_fst.comp measurable_snd)
  have h0 : ∀ y : S × (ℝ × R), 0 ≤ usualB v k y := fun y =>
    hv.beta_nonneg hk (le_max_left _ _) (max_le zero_le_one (min_le_right _ _))
  set G : Play k S R := mkPlay (fun _ => usualB v k) (fun _ => hm) (fun _ => h0) with hG
  refine ⟨G, fun _ _ => rfl, fun i => ?_⟩
  filter_upwards [τ_ae_mem] with t ht d hd _ hdv
  have hmono := hv.beta_strict hk
  have tI : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  have hcl : ∀ x ∈ Ioo (0:ℝ) 1, max 0 (min x 1) = x := fun x hx => by
    rw [min_eq_left hx.2.le, max_eq_right hx.1.le]
  have hbI : ∀ (j : Fin (k+1)) (ω : S × (Fin (k+1) → ℝ × R)), (ω.2 j).1 ∈ Ioo (0:ℝ) 1 →
      G.b j ω = beta v k (ω.2 j).1 := fun j ω h => by
    show beta v k (max 0 (min (ω.2 j).1 1)) = _
    rw [hcl _ h]
  -- winning with type t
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
        exact absurd h1 (not_le.2 (hmono (hjI j) tI hlt))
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
      exact absurd h1 (not_le.2 (hmono tI (hjI j) hjt))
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
  have hb0 : 0 ≤ beta v k t := hv.beta_nonneg hk ht.1.le ht.2.le
  have hP : G.Pay σ ρ i t = ENNReal.ofReal (beta v k t * t^k) := by
    have : G.Pay σ ρ i t = ENNReal.ofReal (beta v k t) * G.W σ ρ i t := by
      rw [Play.Pay, Play.W, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr_ae ?_
      filter_upwards [hwin] with ω h
      rw [h.2, mul_comm, ENNReal.ofReal_mul hb0]
    rw [this, hW, ENNReal.ofReal_mul hb0]
  -- a cut-off r for the deviation d
  obtain ⟨r, hr0, hr1, hrd, hHr⟩ : ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ beta v k r ≤ d ∧
      G.H σ ρ hk i d ≤ r^k := by
    rcases lt_or_ge d (beta v k 1) with h | h
    swap
    · refine ⟨1, zero_le_one, le_rfl, h, ?_⟩
      rw [one_pow]; exact measureReal_le_one
    have hiv : d ∈ Icc (beta v k 0) (beta v k 1) := by rw [hv.beta_zero hk]; exact ⟨hd, h.le⟩
    obtain ⟨r, hr, hrd⟩ := intermediate_value_Icc zero_le_one (hv.beta_cont hk) hiv
    refine ⟨r, hr.1, hr.2, hrd.le, ?_⟩
    have hle : μ σ ρ k {ω | G.M hk i ω < d}
        ≤ μ σ ρ k {ω | ∀ j ∈ Finset.univ.erase i, (ω.2 j).1 ≤ r} := by
      refine measure_mono_ae ?_
      filter_upwards [types_ae_μ σ ρ] with ω hty
      intro (hM : G.M hk i ω < d)
      show ∀ j ∈ Finset.univ.erase i, (ω.2 j).1 ≤ r
      intro j hj
      have h1 : G.b j ω < d := lt_of_le_of_lt (Finset.le_sup' (fun j => G.b j ω) hj) hM
      rw [hbI j ω (hty j), ← hrd] at h1
      exact ((hmono.lt_iff_lt ⟨(hty j).1.le, (hty j).2.le⟩ hr).1 h1).le
    rw [others_le σ ρ i hr.1 hr.2] at hle
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rwa [ENNReal.toReal_ofReal (pow_nonneg hr.1 _)] at this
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
          (fun s hs => (hv.pos s ⟨lt_of_le_of_lt hr0 hs.1, hs.2.trans ht.2⟩).le)
          (fun s hs => (hv.strict ⟨lt_of_le_of_lt hr0 hs.1, hs.2.trans ht.2⟩ ht hs.2).le)).2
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
            (hv.strict ht ⟨ht.1.trans hs.1, lt_of_lt_of_le hs.2 hr1⟩ hs.1).le
            (pow_nonneg (ht.1.trans hs.1).le _)) (Nat.cast_nonneg _)
        have := hsplit t r ht.1.le h hr1
        rw [this, mul_add] at er
        nlinarith
    nlinarith
  have hH0 : 0 ≤ G.H σ ρ hk i d := measureReal_nonneg
  rw [hP, hW, ← ENNReal.ofReal_add (mul_nonneg (by linarith) hH0)
    (mul_nonneg hb0 (pow_nonneg ht.1.le _)), ← ENNReal.ofReal_mul (hv.pos t ht).le]
  exact ENNReal.ofReal_le_ofReal key

end Play
end B73
end
end NV


/-! Auxiliary part. -/

section SwapA
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace B77
open B73

variable {k : ℕ} {S R : Type*} [MeasurableSpace S] [MeasurableSpace R]
  (G : Play k S R) (σ : Measure S) (ρ : Measure R)
  [IsProbabilityMeasure σ] [IsProbabilityMeasure ρ]

lemma upd_meas2 (i : Fin (k+1)) (t : ℝ) {S : Type*} [MeasurableSpace S] :
    Measurable (fun ω : S × (Fin (k+1) → ℝ × R) => upd i t ω) := by
  refine measurable_fst.prodMk (measurable_pi_iff.2 fun j => ?_)
  by_cases hj : j = i
  · subst hj
    simp only [upd, Function.update_self]
    exact measurable_const.prodMk (((measurable_pi_apply j).comp measurable_snd).snd)
  · simp only [upd, Function.update_of_ne hj]
    exact (measurable_pi_apply j).comp measurable_snd

/-- Winning probability and payment of type `t` on the event that its bid is below `y`. -/
def Wlow (i : Fin (k+1)) (y t : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, {ω | G.b i (upd i t ω) < y}.indicator
    (fun ω => ENNReal.ofReal (G.q i (upd i t ω))) ω ∂(μ σ ρ k)
def Plow (i : Fin (k+1)) (y t : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, {ω | G.b i (upd i t ω) < y}.indicator
    (fun ω => ENNReal.ofReal (G.q i (upd i t ω) * G.b i (upd i t ω))) ω ∂(μ σ ρ k)

/-- The weakest form of "no swap regret" used for Theorem A: fixed bids, and the upward swaps
`b ↦ max b y` with `y < a`, a deviator winning only if every rival is below `y`. -/
structure WeakSwap (hk : 1 ≤ k) (a : ℝ) (v : ℝ → ℝ) : Prop where
  fixed : G.NoRegret σ ρ hk v
  up : ∀ y, 0 ≤ y → y < a → ∀ i, ∀ᵐ t ∂τ,
    ENNReal.ofReal (v t - y)
        * μ σ ρ k {ω | G.b i (upd i t ω) < y ∧ G.M hk i (upd i t ω) < y}
      + Plow G σ ρ i y t ≤ ENNReal.ofReal (v t) * Wlow G σ ρ i y t

lemma W_le (i : Fin (k+1)) (t : ℝ) : G.W σ ρ i t ≤ 1 := by
  refine (lintegral_mono (g := fun _ => 1) fun ω => ?_).trans_eq (by simp)
  exact ENNReal.ofReal_le_one.2 (G.q_le_one _ _)

lemma b_nonneg (i : Fin (k+1)) (ω) : 0 ≤ G.b i ω := G.hB0 _ _
lemma p_nonneg (ω) : 0 ≤ G.p ω :=
  (b_nonneg G 0 ω).trans (Finset.le_sup' (fun i => G.b i ω) (Finset.mem_univ 0))
lemma p_meas : Measurable G.p := by
  have := Finset.measurable_sup' (s := (Finset.univ : Finset (Fin (k+1)))) Finset.univ_nonempty
    (f := fun i ω => G.b i ω) (fun i _ => G.bm i)
  have e : G.p = Finset.univ.sup' Finset.univ_nonempty (fun i ω => G.b i ω) := by
    funext ω; rw [Finset.sup'_apply]; rfl
  rw [e]; exact this

lemma win_p (i : Fin (k+1)) (ω) : G.q i ω * G.b i ω = G.q i ω * G.p ω := by
  by_cases h : G.q i ω = 0
  · rw [h, zero_mul, zero_mul]
  · congr 1
    exact le_antisymm (Finset.le_sup' (fun i => G.b i ω) (Finset.mem_univ i))
      (Finset.sup'_le _ _ fun j _ => G.hqw i ω h j)

lemma lt_p (hk : 1 ≤ k) (i : Fin (k+1)) (ω) (y : ℝ) :
    (G.b i ω < y ∧ G.M hk i ω < y) ↔ G.p ω < y := by
  unfold Play.p Play.M
  rw [Finset.sup'_lt_iff, Finset.sup'_lt_iff]
  constructor
  · rintro ⟨h1, h2⟩ j _
    by_cases h : j = i
    · rw [h]; exact h1
    · exact h2 j (Finset.mem_erase.2 ⟨h, Finset.mem_univ j⟩)
  · exact fun h => ⟨h i (Finset.mem_univ i), fun j _ => h j (Finset.mem_univ j)⟩

/-- The type of `i` is uniform. -/
lemma type_pres (i : Fin (k+1)) :
    MeasurePreserving (fun ω : S × (Fin (k+1) → ℝ × R) => (ω.2 i).1) (μ σ ρ k) τ := by
  have h1 : MeasurePreserving (Prod.snd : S × (Fin (k+1) → ℝ × R) → _) (μ σ ρ k) (π ρ k) := by
    unfold μ; exact measurePreserving_snd
  have h2 : MeasurePreserving (fun x : Fin (k+1) → ℝ × R => x i) (π ρ k) (ν ρ) := by
    unfold π; exact measurePreserving_eval (fun _ : Fin (k+1) => ν ρ) i
  have h3 : MeasurePreserving (Prod.fst : ℝ × R → ℝ) (ν ρ) τ := by
    unfold ν; exact measurePreserving_fst
  exact h3.comp (h2.comp h1)

/-! Auxiliary part. -/

lemma gron {f : ℝ → ℝ} (hf : Monotone f) (f0 : ∀ y, 0 ≤ f y) {c a : ℝ} (c0 : 0 < c)
    (h0 : f 0 = 0) (h : ∀ y, 0 ≤ y → y < a → c * (a - y) * f y ≤ ∫ z in (0:ℝ)..y, f z)
    {y : ℝ} (y0 : 0 ≤ y) (ya : y < a) : f y = 0 := by
  set δ := min (c * (a - y) / 2) (a - y) with hδ
  have δ0 : 0 < δ := lt_min (by have := sub_pos.2 ya; positivity) (sub_pos.2 ya)
  have step : ∀ n : ℕ, ∀ x, 0 ≤ x → x ≤ y → x ≤ n * δ → f x = 0 := by
    intro n
    induction n with
    | zero =>
      intro x x0 _ hx
      rw [Nat.cast_zero, zero_mul] at hx
      rw [le_antisymm hx x0, h0]
    | succ n ih =>
      intro x x0 xy hx
      by_cases hxn : x ≤ n * δ
      · exact ih x x0 xy hxn
      push Not at hxn
      set s := (n:ℝ) * δ with hs
      have s0 : 0 ≤ s := by positivity
      have fs : f s = 0 := ih s s0 (hxn.le.trans xy) le_rfl
      have ii : ∀ p q : ℝ, IntervalIntegrable f volume p q := fun p q => hf.intervalIntegrable
      have low : ∫ z in (0:ℝ)..s, f z = 0 := by
        refine intervalIntegral.integral_zero_ae (ae_of_all _ fun z hz => ?_)
        rw [uIoc_of_le s0] at hz
        exact le_antisymm (fs ▸ hf hz.2) (f0 z)
      have high : ∫ z in s..x, f z ≤ (x - s) * f x := by
        refine (intervalIntegral.integral_mono_on hxn.le (ii _ _) intervalIntegrable_const
          (fun z hz => hf hz.2)).trans_eq ?_
        rw [intervalIntegral.integral_const, smul_eq_mul]
      have tot := h x x0 (xy.trans_lt ya)
      rw [← intervalIntegral.integral_add_adjacent_intervals (ii 0 s) (ii s x), low,
        zero_add] at tot
      have d1 : x - s ≤ δ := by
        have : x ≤ (n:ℝ) * δ + δ := by
          refine hx.trans_eq ?_
          push_cast; ring
        linarith
      have d2 : x - s ≤ c * (a - y) / 2 := d1.trans (min_le_left _ _)
      have l : c * (a - y) ≤ c * (a - x) := by
        exact mul_le_mul_of_nonneg_left (by linarith) c0.le
      have : c * (a - y) * f x ≤ c * (a - y) / 2 * f x :=
        (mul_le_mul_of_nonneg_right l (f0 x)).trans
          (tot.trans (high.trans (mul_le_mul_of_nonneg_right d2 (f0 x))))
      have pos : 0 < c * (a - y) := mul_pos c0 (sub_pos.2 ya)
      have := f0 x
      nlinarith
  obtain ⟨n, hn⟩ := exists_nat_ge (y / δ)
  exact step n y y0 le_rfl ((div_le_iff₀ δ0).1 hn)

section Floor
variable (hk : 1 ≤ k) {a : ℝ} (ha : 0 ≤ a) {v : ℝ → ℝ} (hv : Value (fun t => v t - a))
  (h : WeakSwap G σ ρ hk a v)

lemma v_meas (hv : Value (fun t => v t - a)) : Measurable v := by
  have := hv.meas.add_const a
  simpa using this

lemma v_int (hv : Value (fun t => v t - a)) : Integrable v τ := by
  have i : Integrable (fun t => v t - a) τ := hv.int
  have := i.add (integrable_const a)
  refine this.congr (ae_of_all _ fun t => ?_)
  simp

lemma a_lt (hv : Value (fun t => v t - a)) : ∀ᵐ t ∂τ, a < v t :=
  τ_ae_mem.mono fun t ht => sub_pos.1 (hv.pos t ht)

include ha hv h in
lemma floor_ineq {y : ℝ} (y0 : 0 ≤ y) (ya : y < a) :
    (k:ℝ) * (a - y) * (μ σ ρ k).real {ω | G.p ω < y}
      ≤ ∫ ω, {ω | G.p ω < y}.indicator (fun ω => y - G.p ω) ω ∂(μ σ ρ k) := by
  set m := μ σ ρ k with hm
  set J : Set (S × (Fin (k+1) → ℝ × R)) := {ω | G.p ω < y} with hJ
  have Jm : MeasurableSet J := measurableSet_lt (p_meas G) measurable_const
  set T : Fin (k+1) → S × (Fin (k+1) → ℝ × R) → ℝ := fun i ω => v (ω.2 i).1 with hT
  set I : Fin (k+1) → Set (S × (Fin (k+1) → ℝ × R)) := fun i => {ω | G.b i ω < y} with hI
  have Im : ∀ i, MeasurableSet (I i) := fun i => measurableSet_lt (G.bm i) measurable_const
  have Ti : ∀ i, Integrable (T i) m := fun i =>
    (type_pres σ ρ i).integrable_comp_of_integrable (v_int hv)
  have q1 : ∀ i ω, |G.q i ω| ≤ 1 := fun i ω => by
    rw [abs_of_nonneg (G.hq0 _ _)]; exact G.q_le_one _ _
  set f1 : Fin (k+1) → S × (Fin (k+1) → ℝ × R) → ℝ := fun i =>
    J.indicator (fun ω => T i ω - y) with hf1
  set f2 : Fin (k+1) → S × (Fin (k+1) → ℝ × R) → ℝ := fun i =>
    (I i).indicator (fun ω => G.q i ω * G.b i ω) with hf2
  set f3 : Fin (k+1) → S × (Fin (k+1) → ℝ × R) → ℝ := fun i =>
    (I i).indicator (fun ω => G.q i ω * T i ω) with hf3
  have i1 : ∀ i, Integrable (f1 i) m := fun i => ((Ti i).sub (integrable_const y)).indicator Jm
  have i2 : ∀ i, Integrable (f2 i) m := by
    intro i
    refine Integrable.of_bound
      (((G.hqm i).mul (G.bm i)).indicator (Im i)).aestronglyMeasurable y (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs]
    show |(I i).indicator (fun ω => G.q i ω * G.b i ω) ω| ≤ y
    by_cases hω : ω ∈ I i
    · rw [indicator_of_mem hω, abs_of_nonneg (mul_nonneg (G.hq0 _ _) (b_nonneg G _ _))]
      exact (mul_le_of_le_one_left (b_nonneg G _ _) (G.q_le_one _ _)).trans (le_of_lt hω)
    · rw [indicator_of_notMem hω, abs_zero]; exact y0
  have i3 : ∀ i, Integrable (f3 i) m := fun i =>
    ((Ti i).bdd_mul (c := 1) (G.hqm i).aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs]; exact q1 i ω)).indicator (Im i)
  -- the swap condition, integrated over the type
  have le : ∀ i, ∫ ω, f1 i ω ∂m + ∫ ω, f2 i ω ∂m - ∫ ω, f3 i ω ∂m ≤ 0 := by
    intro i
    set Φ : S × (Fin (k+1) → ℝ × R) → ℝ := fun ω => f1 i ω + f2 i ω - f3 i ω with hΦ
    have Φi : Integrable Φ m := ((i1 i).add (i2 i)).sub (i3 i)
    have U := upd_pres_μ σ ρ i
    have Ui : Integrable (fun w : ℝ × (S × (Fin (k+1) → ℝ × R)) => Φ (upd i w.1 w.2))
        (τ.prod m) := U.integrable_comp_of_integrable Φi
    have e : ∫ ω, Φ ω ∂m = ∫ t, ∫ ω, Φ (upd i t ω) ∂m ∂τ := by
      rw [← integral_prod _ Ui]
      have := integral_map (μ := τ.prod m) U.measurable.aemeasurable (f := Φ)
        (by rw [U.map_eq]; exact Φi.aestronglyMeasurable)
      rw [U.map_eq] at this
      exact this
    have nonpos : ∫ ω, Φ ω ∂m ≤ 0 := by
      rw [e]
      refine integral_nonpos_of_ae ?_
      filter_upwards [h.up y y0 ya i, a_lt hv, Ui.prod_right_ae] with t ht hat hΦt
      have vy : 0 ≤ v t - y := by linarith
      have v0 : 0 ≤ v t := by linarith
      set J' := {ω | G.b i (upd i t ω) < y ∧ G.M hk i (upd i t ω) < y} with hJ'
      set I' := {ω | G.b i (upd i t ω) < y} with hI'
      have um := upd_meas2 (R := R) i t (S := S)
      have Im' : MeasurableSet I' := measurableSet_lt ((G.bm i).comp um) measurable_const
      have Jm' : MeasurableSet J' :=
        Im'.inter (measurableSet_lt ((G.Mm hk i).comp um) measurable_const)
      have ty : ∀ ω : S × (Fin (k+1) → ℝ × R), T i (upd i t ω) = v t := fun ω => by
        simp [hT, upd]
      set g2 : S × (Fin (k+1) → ℝ × R) → ℝ :=
        I'.indicator (fun ω => G.q i (upd i t ω) * G.b i (upd i t ω)) with hg2
      set g3 : S × (Fin (k+1) → ℝ × R) → ℝ := I'.indicator (fun ω => G.q i (upd i t ω)) with hg3
      have g20 : ∀ ω, 0 ≤ g2 ω := fun ω =>
        indicator_nonneg (fun ω _ => mul_nonneg (G.hq0 _ _) (b_nonneg G _ _)) ω
      have g30 : ∀ ω, 0 ≤ g3 ω := fun ω => indicator_nonneg (fun ω _ => G.hq0 _ _) ω
      have g2i : Integrable g2 m := by
        refine Integrable.of_bound ((((G.hqm i).comp um).mul
          ((G.bm i).comp um)).indicator Im').aestronglyMeasurable y (ae_of_all _ fun ω => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (g20 ω), hg2]
        by_cases hω : ω ∈ I'
        · rw [indicator_of_mem hω]
          exact (mul_le_of_le_one_left (b_nonneg G _ _) (G.q_le_one _ _)).trans (le_of_lt hω)
        · rw [indicator_of_notMem hω]; exact y0
      have g3i : Integrable g3 m := by
        refine Integrable.of_bound
          (((G.hqm i).comp um).indicator Im').aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (g30 ω), hg3]
        exact indicator_le' (fun _ _ => G.q_le_one _ _) (fun _ _ => zero_le_one) ω
      have split : ∀ ω, Φ (upd i t ω)
          = J'.indicator (fun _ => v t - y) ω + g2 ω - v t * g3 ω := by
        intro ω
        have e1 : f1 i (upd i t ω) = J'.indicator (fun _ => v t - y) ω := by
          have mem : upd i t ω ∈ J ↔ ω ∈ J' := (lt_p G hk i (upd i t ω) y).symm
          by_cases hω : ω ∈ J'
          · simp only [hf1, indicator_of_mem (mem.2 hω), indicator_of_mem hω, ty]
          · simp only [hf1, indicator_of_notMem (mt mem.1 hω), indicator_of_notMem hω]
        have e2 : f2 i (upd i t ω) = g2 ω := rfl
        have e3 : f3 i (upd i t ω) = v t * g3 ω := by
          by_cases hω : ω ∈ I'
          · have hω' : upd i t ω ∈ I i := hω
            simp only [hf3, hg3, indicator_of_mem hω', indicator_of_mem hω, ty, mul_comm]
          · have hω' : upd i t ω ∉ I i := hω
            simp only [hf3, hg3, indicator_of_notMem hω', indicator_of_notMem hω, mul_zero]
        simp only [hΦ, e1, e2, e3]
      have real : (v t - y) * m.real J' + ∫ ω, g2 ω ∂m ≤ v t * ∫ ω, g3 ω ∂m := by
        have P : Plow G σ ρ i y t = ENNReal.ofReal (∫ ω, g2 ω ∂m) := by
          rw [ofReal_integral_eq_lintegral_ofReal g2i (ae_of_all _ g20)]
          refine lintegral_congr fun ω => ?_
          by_cases hω : ω ∈ I'
          · simp only [hg2, indicator_of_mem hω]; rw [indicator_of_mem hω]
          · simp only [hg2, indicator_of_notMem hω, ENNReal.ofReal_zero]
            rw [indicator_of_notMem hω]
        have W : Wlow G σ ρ i y t = ENNReal.ofReal (∫ ω, g3 ω ∂m) := by
          rw [ofReal_integral_eq_lintegral_ofReal g3i (ae_of_all _ g30)]
          refine lintegral_congr fun ω => ?_
          by_cases hω : ω ∈ I'
          · simp only [hg3, indicator_of_mem hω]; rw [indicator_of_mem hω]
          · simp only [hg3, indicator_of_notMem hω, ENNReal.ofReal_zero]
            rw [indicator_of_notMem hω]
        have mj : m J' = ENNReal.ofReal (m.real J') := (ofReal_measureReal).symm
        have n2 : 0 ≤ ∫ ω, g2 ω ∂m := integral_nonneg g20
        have n3 : 0 ≤ ∫ ω, g3 ω ∂m := integral_nonneg g30
        rw [P, W, ← hm, mj, ← ENNReal.ofReal_mul vy, ← ENNReal.ofReal_mul v0,
          ← ENNReal.ofReal_add (mul_nonneg vy measureReal_nonneg) n2,
          ENNReal.ofReal_le_ofReal_iff (mul_nonneg v0 n3)] at ht
        exact ht
      have ji : Integrable (J'.indicator (fun _ => v t - y)) m :=
        (integrable_const (v t - y)).indicator Jm'
      have s1 : Integrable (fun ω => J'.indicator (fun _ => v t - y) ω + g2 ω) m := ji.add g2i
      have : ∫ ω, Φ (upd i t ω) ∂m
          = (v t - y) * m.real J' + ∫ ω, g2 ω ∂m - v t * ∫ ω, g3 ω ∂m := by
        rw [integral_congr_ae (ae_of_all _ split), integral_sub s1 (g3i.const_mul _),
          integral_add ji g2i, integral_const_mul, integral_indicator_const _ Jm', smul_eq_mul,
          mul_comm (m.real J')]
      show ∫ ω, Φ (upd i t ω) ∂m ≤ (0 : ℝ)
      rw [this]; linarith
    have : ∫ ω, Φ ω ∂m = ∫ ω, f1 i ω ∂m + ∫ ω, f2 i ω ∂m - ∫ ω, f3 i ω ∂m := by
      have s : Integrable (fun ω => f1 i ω + f2 i ω) m := (i1 i).add (i2 i)
      rw [integral_sub s (i3 i), integral_add (i1 i) (i2 i)]
    rw [← this]; exact nonpos
  -- the sum over bidders
  have aty : ∀ᵐ ω ∂m, ∀ i, a < T i ω := by
    refine ae_all_iff.2 fun i => ?_
    have := a_lt hv
    rw [← (type_pres σ ρ (k := k) i).map_eq] at this
    exact ae_of_ae_map (type_pres σ ρ i).measurable.aemeasurable this
  have pt : ∀ᵐ ω ∂m, J.indicator (fun ω => (k:ℝ) * (a - y) - (y - G.p ω)) ω
      ≤ ∑ i, (f1 i ω + f2 i ω - f3 i ω) := by
    filter_upwards [aty] with ω hω
    have low : ∀ i, G.b i ω < y → ω ∉ J → G.q i ω = 0 := by
      intro i hb hJ'
      by_contra hq
      have le : G.p ω ≤ G.b i ω := Finset.sup'_le _ _ fun j _ => G.hqw i ω hq j
      exact hJ' (show G.p ω < y from lt_of_le_of_lt le hb)
    by_cases hJω : ω ∈ J
    · rw [indicator_of_mem hJω]
      have bi : ∀ i, ω ∈ I i := fun i =>
        (Finset.le_sup' (fun i => G.b i ω) (Finset.mem_univ i)).trans_lt hJω
      have each : ∀ i, (a - y) * (1 - G.q i ω) - G.q i ω * (y - G.p ω)
          ≤ f1 i ω + f2 i ω - f3 i ω := by
        intro i
        simp only [hf1, hf2, hf3, indicator_of_mem hJω, indicator_of_mem (bi i), win_p G i ω]
        have q0 := G.hq0 i ω
        have q1' := G.q_le_one i ω
        have := mul_le_mul_of_nonneg_right (show a - y ≤ T i ω - y by linarith [hω i])
          (show 0 ≤ 1 - G.q i ω by linarith)
        nlinarith
      refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun i _ => each i)
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_sub_distrib,
        G.hq1]
      simp
      ring
    · rw [indicator_of_notMem hJω]
      refine Finset.sum_nonneg fun i _ => ?_
      have z : f1 i ω = 0 := by simp only [hf1, indicator_of_notMem hJω]
      rw [z, zero_add]
      by_cases hb : ω ∈ I i
      · simp only [hf2, hf3, indicator_of_mem hb, low i hb hJω, zero_mul, sub_zero, le_refl]
      · simp only [hf2, hf3, indicator_of_notMem hb, sub_zero, le_refl]
  have gi : Integrable (J.indicator (fun ω => y - G.p ω)) m := by
    refine Integrable.of_bound ((measurable_const.sub (p_meas G)).indicator Jm).aestronglyMeasurable
      y (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs]
    by_cases hω : ω ∈ J
    · have : G.p ω < y := hω
      rw [indicator_of_mem hω, abs_of_nonneg (by linarith)]
      linarith [p_nonneg G ω]
    · rw [indicator_of_notMem hω, abs_zero]; exact y0
  have ci : Integrable (J.indicator (fun _ => (k:ℝ) * (a - y))) m :=
    (integrable_const _).indicator Jm
  have si : ∀ i, Integrable (fun ω => f1 i ω + f2 i ω - f3 i ω) m := fun i =>
    ((i1 i).add (i2 i)).sub (i3 i)
  have li : Integrable (J.indicator (fun ω => (k:ℝ) * (a - y) - (y - G.p ω))) m := by
    refine (ci.sub gi).congr (ae_of_all _ fun ω => ?_)
    by_cases hω : ω ∈ J
    · simp only [Pi.sub_apply, indicator_of_mem hω]
    · simp only [Pi.sub_apply, indicator_of_notMem hω, sub_zero]
  have tot := integral_mono_ae li (integrable_finsetSum _ fun i _ => si i) pt
  have z : ∫ ω, ∑ i, (f1 i ω + f2 i ω - f3 i ω) ∂m ≤ 0 := by
    rw [integral_finsetSum _ fun i _ => si i]
    refine Finset.sum_nonpos fun i _ => ?_
    have s : Integrable (fun ω => f1 i ω + f2 i ω) m := (i1 i).add (i2 i)
    rw [integral_sub s (i3 i), integral_add (i1 i) (i2 i)]
    exact le i
  have lhs : ∫ ω, J.indicator (fun ω => (k:ℝ) * (a - y) - (y - G.p ω)) ω ∂m
      = (k:ℝ) * (a - y) * m.real J - ∫ ω, J.indicator (fun ω => y - G.p ω) ω ∂m := by
    have e : ∀ ω, J.indicator (fun ω => (k:ℝ) * (a - y) - (y - G.p ω)) ω
        = J.indicator (fun _ => (k:ℝ) * (a - y)) ω - J.indicator (fun ω => y - G.p ω) ω := by
      intro ω
      by_cases hω : ω ∈ J
      · simp only [indicator_of_mem hω]
      · simp only [indicator_of_notMem hω, sub_zero]
    rw [integral_congr_ae (ae_of_all _ e), integral_sub ci gi, integral_indicator_const _ Jm,
      smul_eq_mul, mul_comm (m.real J)]
  linarith

include hk ha hv h in
/-- **The price floor.**  No swap regret forces the price to be at least `a`. -/
lemma price_floor : ∀ᵐ ω ∂(μ σ ρ k), a ≤ G.p ω := by
  set m := μ σ ρ k with hm
  set f : ℝ → ℝ := fun y => m.real {ω | G.p ω < y} with hf
  have fm : Monotone f := fun x y h =>
    measureReal_mono fun ω (hω : G.p ω < x) => lt_of_lt_of_le hω h
  have f0 : f 0 = 0 := by
    have : {ω | G.p ω < 0} = ∅ := eq_empty_of_forall_notMem fun ω (hω : G.p ω < 0) =>
      absurd hω (not_lt.2 (p_nonneg G ω))
    simp only [hf, this, measureReal_empty]
  have zero : ∀ y, 0 ≤ y → y < a → f y = 0 := by
    intro y y0 ya
    refine gron (c := (k:ℝ)) fm (fun _ => measureReal_nonneg) (by exact_mod_cast hk) f0
      (fun y y0 ya => (floor_ineq G σ ρ hk ha hv h y0 ya).trans_eq ?_) y0 ya
    -- `E (y - p)^+ = ∫_0^y P(p < z) dz`
    have pm := p_meas G
    have e : ∀ ω, {ω | G.p ω < y}.indicator (fun ω => y - G.p ω) ω
        = ∫ z in Ioc 0 y, (Ioi (G.p ω)).indicator (fun _ => (1:ℝ)) z := by
      intro ω
      rw [integral_indicator_const _ measurableSet_Ioi, smul_eq_mul, mul_one,
        measureReal_restrict_apply measurableSet_Ioi]
      have : Ioi (G.p ω) ∩ Ioc 0 y = Ioc (G.p ω) y := by
        ext z
        simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
        constructor
        · exact fun h => ⟨h.1, h.2.2⟩
        · exact fun h => ⟨h.1, (p_nonneg G ω).trans_lt h.1, h.2⟩
      rw [this, Real.volume_real_Ioc]
      by_cases hω : G.p ω < y
      · rw [indicator_of_mem (show ω ∈ {ω | G.p ω < y} from hω), max_eq_left (by linarith)]
      · rw [indicator_of_notMem (show ω ∉ {ω | G.p ω < y} from hω),
          max_eq_right (by linarith [not_lt.1 hω])]
    have A : MeasurableSet {w : (S × (Fin (k+1) → ℝ × R)) × ℝ | G.p w.1 < w.2} :=
      measurableSet_lt (pm.comp measurable_fst) measurable_snd
    have I : Integrable (Function.uncurry fun (ω : S × (Fin (k+1) → ℝ × R)) (z : ℝ) =>
        (Ioi (G.p ω)).indicator (fun _ => (1:ℝ)) z) (m.prod (volume.restrict (Ioc 0 y))) :=
      (integrable_const (1:ℝ)).indicator A
    rw [integral_congr_ae (ae_of_all _ e), integral_integral_swap I,
      intervalIntegral.integral_of_le y0]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    have s : MeasurableSet {ω | G.p ω < z} := measurableSet_lt pm measurable_const
    show ∫ ω, {ω | G.p ω < z}.indicator (fun _ => (1:ℝ)) ω ∂m = m.real {ω | G.p ω < z}
    rw [integral_indicator_const _ s, smul_eq_mul, mul_one]
  have : m {ω | G.p ω < a} = 0 := by
    have U : {ω | G.p ω < a} ⊆ ⋃ n : ℕ, {ω | G.p ω < a - 1/(n+1)} := by
      intro ω (hω : G.p ω < a)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hω)
      exact mem_iUnion.2 ⟨n, show G.p ω < a - 1/(n+1) by linarith⟩
    refine measure_mono_null U (measure_iUnion_null fun n => ?_)
    set y := a - 1/((n:ℝ)+1) with hy
    have ya : y < a := by
      have : (0:ℝ) < 1/((n:ℝ)+1) := by positivity
      linarith
    by_cases y0 : 0 ≤ y
    · exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 (zero y y0 ya)
    · have : {ω | G.p ω < y} = ∅ := eq_empty_of_forall_notMem fun ω (hω : G.p ω < y) =>
        y0 ((p_nonneg G ω).trans hω.le)
      rw [this, measure_empty]
  rw [ae_iff]
  simpa only [not_le] using this

end Floor

/-! ### The shift -/

/-- The auction with bids `max b a - a`. -/
def shift (a : ℝ) : Play k S R where
  B i y := max (G.B i y) a - a
  hBm i := ((G.hBm i).max measurable_const).sub_const a
  hB0 i y := sub_nonneg.2 (le_max_right _ _)
  q := G.q
  hqm := G.hqm
  hq0 := G.hq0
  hq1 := G.hq1
  hqw i ω h j := sub_le_sub_right (max_le_max (G.hqw i ω h j) le_rfl) a

lemma beta_shift (hk : 1 ≤ k) {a : ℝ} {v : ℝ → ℝ} (hv : Value (fun t => v t - a)) {t : ℝ}
    (ht : t ∈ Ioc (0:ℝ) 1) : beta (fun t => v t - a) k t = beta v k t - a := by
  have sub : Ioo (0:ℝ) t ⊆ Ioo 0 1 := Ioo_subset_Ioo le_rfl ht.2
  have pm : ∀ᵐ r ∂(volume.restrict (Ioo (0:ℝ) t)), ‖r^(k-1)‖ ≤ (1:ℝ) := by
    refine (ae_restrict_mem measurableSet_Ioo).mono fun r hr => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr.1.le _)]
    exact pow_le_one₀ hr.1.le (hr.2.le.trans ht.2)
  have i1 : IntegrableOn (fun r => r^(k-1) * (v r - a)) (Ioo 0 t) := by
    have i : IntegrableOn (fun t => v t - a) (Ioo 0 t) := hv.int.mono_set sub
    exact Integrable.bdd_mul (c := 1) i (measurable_id.pow_const _).aestronglyMeasurable pm
  have i2 : IntegrableOn (fun r => r^(k-1) * a) (Ioo 0 t) :=
    Integrable.bdd_mul (c := 1) (integrable_const a)
      (measurable_id.pow_const _).aestronglyMeasurable pm
  have e : ∫ r in Ioo 0 t, r^(k-1) * v r
      = (∫ r in Ioo 0 t, r^(k-1) * (v r - a)) + a * t^k / k := by
    have c : ∫ r in Ioo 0 t, r^(k-1) * a = a * t^k / k := by
      rw [integral_mul_const, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le ht.1.le, integral_pow, Nat.sub_add_cancel hk,
        zero_pow (by omega), sub_zero]
      have : ((k-1 : ℕ):ℝ) + 1 = k := by rw [Nat.cast_sub hk]; push_cast; ring
      rw [this]; ring
    rw [← c, ← integral_add i1 i2]
    exact integral_congr_ae (ae_of_all _ fun r => by ring)
  have k0 : (k:ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have tk : t^k ≠ 0 := pow_ne_zero _ ht.1.ne'
  unfold beta
  rw [e]
  field_simp
  ring

/-- **Theorem A.**  `(v t - a)/t` nondecreasing with `v > a ≥ 0` on `(0,1)`: a play with no
regret against fixed bids and against upward threshold swaps below `a` bids `beta(type)`. -/
theorem theorem_A (hk : 1 ≤ k) {a : ℝ} (ha : 0 ≤ a) {v : ℝ → ℝ} (hv : Value (fun t => v t - a))
    (h : WeakSwap G σ ρ hk a v) :
    ∀ i, ∀ᵐ ω ∂(μ σ ρ k), G.b i ω = beta v k (ω.2 i).1 := by
  set G' := shift G a with hG'
  set v' : ℝ → ℝ := fun t => v t - a with hv'
  have floor := price_floor G σ ρ hk ha hv h
  have q' : ∀ i ω, G'.q i ω = G.q i ω := fun _ _ => rfl
  have b' : ∀ i ω, G'.b i ω = max (G.b i ω) a - a := fun _ _ => rfl
  have NR : G'.NoRegret σ ρ hk v' := by
    intro i
    have U := upd_pres_μ σ ρ (k := k) i
    have fl : ∀ᵐ t ∂τ, ∀ᵐ ω ∂(μ σ ρ k), a ≤ G.p (upd i t ω) := by
      have := floor
      rw [← U.map_eq] at this
      have h2 : ∀ᵐ w ∂(τ.prod (μ σ ρ k)), a ≤ G.p (upd i w.1 w.2) :=
        ae_of_ae_map U.measurable.aemeasurable this
      exact Measure.ae_ae_of_ae_prod h2
    filter_upwards [h.fixed i, fl, a_lt hv, τ_ae_mem] with t reg hfl hat ht d d0 dβ dv
    have β1 : beta v' k 1 = beta v k 1 - a := beta_shift hk hv ⟨one_pos, le_rfl⟩
    have dv1 : a + d < v t := by simp only [hv'] at dv; linarith
    have dβ1 : a + d ≤ beta v k 1 := by rw [β1] at dβ; linarith
    have v0 : 0 ≤ v' t := by simp only [hv']; linarith
    have Wq : G'.W σ ρ i t = G.W σ ρ i t := rfl
    have PP : G.Pay σ ρ i t = G'.Pay σ ρ i t + ENNReal.ofReal a * G.W σ ρ i t := by
      have um := upd_meas2 (R := R) i t (S := S)
      have m2 : Measurable (fun ω => ENNReal.ofReal (G.q i (upd i t ω))) :=
        ((G.hqm i).comp um).ennreal_ofReal
      unfold Play.Pay Play.W
      rw [← lintegral_const_mul _ m2, ← lintegral_add_right _ (m2.const_mul _)]
      refine lintegral_congr_ae (hfl.mono fun ω hω => ?_)
      have e : G.q i (upd i t ω) * G.b i (upd i t ω)
          = G'.q i (upd i t ω) * G'.b i (upd i t ω) + a * G.q i (upd i t ω) := by
        rw [q', b']
        by_cases hq : G.q i (upd i t ω) = 0
        · simp [hq]
        · have : a ≤ G.b i (upd i t ω) :=
            hω.trans (Finset.sup'_le _ _ fun j _ => G.hqw i _ hq j)
          rw [max_eq_left this]; ring
      show ENNReal.ofReal (G.q i (upd i t ω) * G.b i (upd i t ω))
        = ENNReal.ofReal (G'.q i (upd i t ω) * G'.b i (upd i t ω))
          + ENNReal.ofReal a * ENNReal.ofReal (G.q i (upd i t ω))
      rw [e, ENNReal.ofReal_add (mul_nonneg (G'.hq0 _ _) (b_nonneg G' _ _))
        (mul_nonneg ha (G.hq0 _ _)), ENNReal.ofReal_mul ha]
    have fin : ENNReal.ofReal a * G.W σ ρ i t ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top
        (W_le G σ ρ i t))
    have split : ENNReal.ofReal (v t) * G.W σ ρ i t
        = ENNReal.ofReal (v' t) * G.W σ ρ i t + ENNReal.ofReal a * G.W σ ρ i t := by
      rw [← add_mul, ← ENNReal.ofReal_add v0 ha]
      congr 2; simp [hv']
    have key : ENNReal.ofReal ((v' t - d) * G'.H σ ρ hk i d) + G.Pay σ ρ i t
        ≤ ENNReal.ofReal (v t) * G.W σ ρ i t := by
      rcases d0.eq_or_lt with d0' | dpos
      · have : G'.H σ ρ hk i d = 0 := by
          have : {ω | G'.M hk i ω < d} = ∅ := by
            refine eq_empty_of_forall_notMem fun ω (hω : G'.M hk i ω < d) => ?_
            obtain ⟨j, hj⟩ := Play.others_nonempty hk i
            have := (Finset.le_sup' (fun j => G'.b j ω) hj).trans_lt hω
            exact absurd this (not_lt.2 (d0' ▸ b_nonneg G' j ω))
          unfold Play.H
          rw [this, measureReal_empty]
        rw [this, mul_zero, ENNReal.ofReal_zero, zero_add]
        have r0 := reg 0 le_rfl (ha.trans ((le_add_of_nonneg_right d0).trans dβ1))
          (ha.trans_lt hat)
        exact (le_add_self).trans r0
      · have r := reg (a + d) (add_nonneg ha d0) dβ1 dv1
        have HH : G'.H σ ρ hk i d = G.H σ ρ hk i (a + d) := by
          have : {ω | G'.M hk i ω < d} = {ω | G.M hk i ω < a + d} := by
            ext ω
            show G'.M hk i ω < d ↔ G.M hk i ω < a + d
            unfold Play.M
            rw [Finset.sup'_lt_iff, Finset.sup'_lt_iff]
            refine forall₂_congr fun j _ => ?_
            rw [b', sub_lt_iff_lt_add, max_lt_iff, add_comm d a]
            exact ⟨fun h => h.1, fun h => ⟨h, lt_add_of_pos_right a dpos⟩⟩
          unfold Play.H
          rw [this]
        have e : v t - (a + d) = v' t - d := by simp only [hv']; ring
        rwa [HH, ← e]
    rw [Wq]
    rw [PP, split, ← add_assoc] at key
    exact (ENNReal.add_le_add_iff_right fin).1 key
  intro i
  have types : ∀ᵐ ω ∂(μ σ ρ k), (ω.2 i).1 ∈ Ioo (0:ℝ) 1 := by
    have := τ_ae_mem
    rw [← (type_pres σ ρ (k := k) i).map_eq] at this
    exact ae_of_ae_map (type_pres σ ρ i).measurable.aemeasurable this
  filter_upwards [bids_eq_beta G' σ ρ hk hv NR i, types] with ω hω ht
  set t := (ω.2 i).1 with htt
  have e := beta_shift hk hv (t := t) ⟨ht.1, ht.2.le⟩
  have pos : 0 < beta v' k t := by
    have z : beta v' k 0 = 0 := by
      unfold beta; rw [zero_pow (by omega), div_zero, zero_mul]
    have := hv.beta_strict hk (show (0:ℝ) ∈ Icc (0:ℝ) 1 from ⟨le_rfl, zero_le_one⟩)
      (show t ∈ Icc (0:ℝ) 1 from ⟨ht.1.le, ht.2.le⟩) ht.1
    rwa [z] at this
  have eq : max (G.b i ω) a - a = beta v k t - a := by
    rw [← e]; exact hω
  have : a < beta v k t := by linarith
  have le : a < G.b i ω := by
    by_contra hc
    rw [max_eq_right (not_lt.1 hc)] at eq
    linarith
  rw [max_eq_left le.le] at eq
  linarith

end B77
end
end SwapA

/-! ### No swap regret against all measurable maps implies the weak form -/

section SwapDef
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace B77
open B73

variable {k : ℕ} {S R : Type*} [MeasurableSpace S] [MeasurableSpace R]

/-- A play with its tie rule written as a function of the bids, so that it can be applied to a
deviator. `Q i ω b` is the probability that `i` wins at state `ω` with the bids `b`. -/
structure Rule (k : ℕ) (S R : Type*) [MeasurableSpace S] [MeasurableSpace R] where
  B : Fin (k+1) → S × (ℝ × R) → ℝ
  hBm : ∀ i, Measurable (B i)
  hB0 : ∀ i y, 0 ≤ B i y
  Q : Fin (k+1) → S × (Fin (k+1) → ℝ × R) → (Fin (k+1) → ℝ) → ℝ
  hQm : ∀ i, Measurable (fun p : (S × (Fin (k+1) → ℝ × R)) × (Fin (k+1) → ℝ) => Q i p.1 p.2)
  hQ0 : ∀ i ω b, 0 ≤ Q i ω b
  hQ1 : ∀ ω b, ∑ i, Q i ω b = 1
  hQw : ∀ i ω b, Q i ω b ≠ 0 → ∀ j, b j ≤ b i

variable (G : Rule k S R) (σ : Measure S) (ρ : Measure R)
  [IsProbabilityMeasure σ] [IsProbabilityMeasure ρ]

def Rule.bids (ω : S × (Fin (k+1) → ℝ × R)) : Fin (k+1) → ℝ := fun j => G.B j (ω.1, ω.2 j)

lemma Rule.bids_meas : Measurable G.bids :=
  measurable_pi_iff.2 fun j => (G.hBm j).comp
    (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))

def Rule.play : Play k S R where
  B := G.B
  hBm := G.hBm
  hB0 := G.hB0
  q i ω := G.Q i ω (G.bids ω)
  hqm i := (G.hQm i).comp (measurable_id.prodMk G.bids_meas)
  hq0 i ω := G.hQ0 _ _ _
  hq1 ω := G.hQ1 _ _
  hqw i ω h j := G.hQw i ω _ h j

/-- Win probability of `i`, of type `t`, when its bid `b` is replaced by `g b`. -/
def Rule.Wg (g : ℝ → ℝ) (i : Fin (k+1)) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (G.Q i (upd i t ω)
    (Function.update (G.bids (upd i t ω)) i (g (G.play.b i (upd i t ω))))) ∂(μ σ ρ k)
/-- Its expected payment. -/
def Rule.Pg (g : ℝ → ℝ) (i : Fin (k+1)) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (G.Q i (upd i t ω)
      (Function.update (G.bids (upd i t ω)) i (g (G.play.b i (upd i t ω))))
    * g (G.play.b i (upd i t ω))) ∂(μ σ ρ k)

/-- **No swap regret**: for every measurable `g` (keeping bids nonnegative), almost every type
does not gain by replacing its bid `b` with `g b`, the tie rule applied to the new bid.
Written without subtraction: `v W_g - P_g ≤ v W - P`. -/
def Rule.NSR (v : ℝ → ℝ) : Prop :=
  ∀ i, ∀ g : ℝ → ℝ, Measurable g → (∀ x, 0 ≤ x → 0 ≤ g x) → ∀ᵐ t ∂τ,
    ENNReal.ofReal (v t) * G.Wg σ ρ g i t + G.play.Pay σ ρ i t
      ≤ ENNReal.ofReal (v t) * G.play.W σ ρ i t + G.Pg σ ρ g i t

lemma Rule.win_alone (i : Fin (k+1)) (ω) (b : Fin (k+1) → ℝ) (h : ∀ j, j ≠ i → b j < b i) :
    G.Q i ω b = 1 := by
  have z : ∀ j, j ≠ i → G.Q j ω b = 0 := by
    intro j hj
    by_contra hq
    exact absurd (G.hQw j ω b hq i) (not_le.2 (h j hj))
  have one := G.hQ1 ω b
  rwa [Finset.sum_eq_single i (fun j _ hj => z j hj) (fun h => absurd (Finset.mem_univ i) h)]
    at one

lemma Rule.Qup_meas (g : ℝ → ℝ) (hg : Measurable g) (i : Fin (k+1)) (t : ℝ) :
    Measurable (fun ω => G.Q i (upd i t ω)
      (Function.update (G.bids (upd i t ω)) i (g (G.play.b i (upd i t ω))))) := by
  have um := upd_meas2 (R := R) i t (S := S)
  have bm : Measurable (fun ω => Function.update (G.bids (upd i t ω)) i
      (g (G.play.b i (upd i t ω)))) := by
    refine measurable_pi_iff.2 fun j => ?_
    by_cases hj : j = i
    · subst hj; simp only [Function.update_self]; exact hg.comp ((G.play.bm j).comp um)
    · simp only [Function.update_of_ne hj]
      exact (measurable_pi_apply j).comp (G.bids_meas.comp um)
  exact (G.hQm i).comp (um.prodMk bm)

lemma Rule.M_lt (hk : 1 ≤ k) (i : Fin (k+1)) (ω) {y : ℝ} (h : G.play.M hk i ω < y) :
    G.Q i ω (Function.update (G.bids ω) i y) = 1 := by
  refine G.win_alone i ω _ fun j hj => ?_
  rw [Function.update_self, Function.update_of_ne hj]
  exact (Finset.le_sup' (fun j => G.play.b j ω)
    (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)).trans_lt h

theorem weakSwap_of_nsr (hk : 1 ≤ k) {a : ℝ} (ha : 0 ≤ a) {v : ℝ → ℝ}
    (hv : Value (fun t => v t - a)) (h : G.NSR σ ρ v) : WeakSwap G.play σ ρ hk a v := by
  have vpos : ∀ᵐ t ∂τ, 0 < v t := (a_lt hv).mono fun t ht => ha.trans_lt ht
  have W1 : ∀ i t, G.play.W σ ρ i t ≤ 1 := W_le G.play σ ρ
  have Wg1 : ∀ g i t, G.Wg σ ρ g i t ≤ 1 := by
    intro g i t
    refine (lintegral_mono (g := fun _ => 1) fun ω => ?_).trans_eq (by simp)
    refine ENNReal.ofReal_le_one.2 ?_
    exact (Finset.single_le_sum (f := fun j => G.Q j (upd i t ω) _)
      (fun _ _ => G.hQ0 _ _ _) (Finset.mem_univ i)).trans_eq (G.hQ1 _ _)
  have mul_fin : ∀ (x : ℝ) (w : ℝ≥0∞), w ≤ 1 → ENNReal.ofReal x * w ≠ ∞ := fun x w hw =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top hw)
  -- fixed bids
  have fixed : ∀ i, ∀ d : ℝ, 0 ≤ d → ∀ᵐ t ∂τ, d < v t →
      ENNReal.ofReal ((v t - d) * G.play.H σ ρ hk i d) + G.play.Pay σ ρ i t
        ≤ ENNReal.ofReal (v t) * G.play.W σ ρ i t := by
    intro i d d0
    filter_upwards [h i (fun _ => d) measurable_const (fun _ _ => d0)] with t ht dv
    have Pe : G.Pg σ ρ (fun _ => d) i t = ENNReal.ofReal d * G.Wg σ ρ (fun _ => d) i t := by
      unfold Rule.Pg Rule.Wg
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun ω => ?_
      rw [ENNReal.ofReal_mul (G.hQ0 _ _ _), mul_comm]
    have Hle : ENNReal.ofReal (G.play.H σ ρ hk i d) ≤ G.Wg σ ρ (fun _ => d) i t := by
      have m : MeasurableSet {ω | G.play.M hk i ω < d} :=
        measurableSet_lt (G.play.Mm hk i) measurable_const
      unfold Play.H
      rw [ofReal_measureReal, ← lintegral_indicator_one m]
      refine lintegral_mono fun ω => ?_
      by_cases hω : G.play.M hk i ω < d
      · rw [indicator_of_mem (show ω ∈ {ω | G.play.M hk i ω < d} from hω)]
        have : G.play.M hk i (upd i t ω) < d := by
          have e : G.play.M hk i (upd i t ω) = G.play.M hk i ω := by
            refine Finset.sup'_congr _ rfl fun j hj => ?_
            have hj' := Finset.ne_of_mem_erase hj
            show G.B j (ω.1, Function.update ω.2 i _ j) = _
            rw [Function.update_of_ne hj']; rfl
          rwa [e]
        rw [G.M_lt hk i _ this]; simp
      · rw [indicator_of_notMem (show ω ∉ {ω | G.play.M hk i ω < d} from hω)]; exact zero_le
    have e : ENNReal.ofReal (v t) = ENNReal.ofReal (v t - d) + ENNReal.ofReal d := by
      rw [← ENNReal.ofReal_add (by linarith) d0, sub_add_cancel]
    rw [Pe] at ht
    have ht' : ENNReal.ofReal (v t - d) * G.Wg σ ρ (fun _ => d) i t + G.play.Pay σ ρ i t
        ≤ ENNReal.ofReal (v t) * G.play.W σ ρ i t := by
      refine (ENNReal.add_le_add_iff_right (mul_fin d _ (Wg1 _ i t))).1 (le_of_eq_of_le ?_ ht)
      rw [e, add_mul, add_right_comm]
    refine le_trans (add_le_add ?_ le_rfl) ht'
    rw [ENNReal.ofReal_mul (by linarith)]
    exact mul_le_mul_right Hle _
  refine ⟨?_, ?_⟩
  · 
    intro i
    have z := fixed i 0 le_rfl
    have dense : ∀ᵐ t ∂τ, ∀ r : ℚ, (0:ℝ) ≤ r → (r:ℝ) < v t →
        ENNReal.ofReal ((v t - r) * G.play.H σ ρ hk i r) + G.play.Pay σ ρ i t
          ≤ ENNReal.ofReal (v t) * G.play.W σ ρ i t := by
      refine ae_all_iff.2 fun r => ?_
      by_cases r0 : (0:ℝ) ≤ r
      · exact (fixed i r r0).mono fun t ht _ => ht
      · exact ae_of_all _ fun t h => absurd h r0
    filter_upwards [dense, z, vpos] with t ht h0 v0 d d0 _ dv
    rcases d0.eq_or_lt with d0' | dpos
    · rw [← d0']; exact h0 v0
    -- approximate `d` from below by rationals, using left continuity of `H`
    have : ∀ n : ℕ, ∃ r : ℚ, max 0 (d - 1/(n+1)) < r ∧ (r:ℝ) < d := fun n =>
      exists_rat_btwn (max_lt dpos (by
        have : (0:ℝ) < 1/(n+1) := by positivity
        linarith))
    choose r hr1 hr2 using this
    have rt : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 d) := by
      have l : Tendsto (fun n : ℕ => d - 1/((n:ℝ)+1)) atTop (𝓝 d) := by
        simpa using (tendsto_const_nhds (x := d)).sub tendsto_one_div_add_atTop_nhds_zero_nat
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le l tendsto_const_nhds
        (fun n => (le_max_right _ _).trans (hr1 n).le) (fun n => (hr2 n).le)
    have Ht : Tendsto (fun n => G.play.H σ ρ hk i (r n)) atTop (𝓝 (G.play.H σ ρ hk i d)) := by
      have mono : Monotone (G.play.H σ ρ hk i) := fun x y h =>
        measureReal_mono fun ω (hω : G.play.M hk i ω < x) => lt_of_lt_of_le hω h
      have bdd : ∀ n, G.play.H σ ρ hk i (r n) ≤ G.play.H σ ρ hk i d := fun n => mono (hr2 n).le
      refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => Eventually.of_forall fun n =>
        (bdd n).trans_lt hc⟩
      -- the sets `M < d - 1/(m+1)` increase to `M < d`
      have U : Tendsto (fun m : ℕ => (μ σ ρ k) {ω | G.play.M hk i ω < d - 1/((m:ℝ)+1)}) atTop
          (𝓝 ((μ σ ρ k) {ω | G.play.M hk i ω < d})) := by
        have e : {ω | G.play.M hk i ω < d}
            = ⋃ m : ℕ, {ω | G.play.M hk i ω < d - 1/((m:ℝ)+1)} := by
          ext ω
          simp only [mem_iUnion]
          constructor
          · intro (hω : G.play.M hk i ω < d)
            obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 hω)
            exact ⟨m, show G.play.M hk i ω < d - 1/((m:ℝ)+1) by linarith⟩
          · rintro ⟨m, hm⟩
            have : (0:ℝ) < 1/((m:ℝ)+1) := by positivity
            exact lt_trans (show G.play.M hk i ω < d - 1/((m:ℝ)+1) from hm) (by linarith)
        rw [e]
        have mn : Monotone fun m : ℕ => {ω | G.play.M hk i ω < d - 1/((m:ℝ)+1)} := by
          intro x y h ω (hω : G.play.M hk i ω < d - 1/((x:ℝ)+1))
          show G.play.M hk i ω < d - 1/((y:ℝ)+1)
          exact lt_of_lt_of_le hω (sub_le_sub_left (Nat.one_div_le_one_div h) d)
        exact tendsto_measure_iUnion_atTop mn
      have U' := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp U
      obtain ⟨m, hm⟩ := (U'.eventually (lt_mem_nhds hc)).exists
      have lt : d - 1/((m:ℝ)+1) < d := by
        have : (0:ℝ) < 1/((m:ℝ)+1) := by positivity
        linarith
      filter_upwards [rt.eventually (lt_mem_nhds lt)] with n hn
      exact lt_of_lt_of_le hm (mono hn.le)
    have lim : Tendsto (fun n => ENNReal.ofReal ((v t - r n) * G.play.H σ ρ hk i (r n))
        + G.play.Pay σ ρ i t) atTop
        (𝓝 (ENNReal.ofReal ((v t - d) * G.play.H σ ρ hk i d) + G.play.Pay σ ρ i t)) :=
      (ENNReal.tendsto_ofReal ((tendsto_const_nhds.sub rt).mul Ht)).add tendsto_const_nhds
    refine le_of_tendsto lim (Eventually.of_forall fun n => ?_)
    exact ht (r n) ((le_max_left _ _).trans (hr1 n).le) ((hr2 n).trans dv)
  · -- upward swaps
    intro y y0 ya i
    have gm : Measurable (fun x : ℝ => max x y) := measurable_id.max measurable_const
    filter_upwards [h i (fun x => max x y) gm (fun x _ => y0.trans (le_max_right _ _)),
      fixed i 0 le_rfl, vpos, a_lt hv] with t ht h0 v0 hat
    set m := μ σ ρ k with hm
    set I : Set (S × (Fin (k+1) → ℝ × R)) := {ω | G.play.b i (upd i t ω) < y} with hI
    have um := upd_meas2 (R := R) i t (S := S)
    have Im : MeasurableSet I := measurableSet_lt ((G.play.bm i).comp um) measurable_const
    set q : S × (Fin (k+1) → ℝ × R) → ℝ≥0∞ :=
      fun ω => ENNReal.ofReal (G.play.q i (upd i t ω)) with hq
    set qb : S × (Fin (k+1) → ℝ × R) → ℝ≥0∞ :=
      fun ω => ENNReal.ofReal (G.play.q i (upd i t ω) * G.play.b i (upd i t ω)) with hqb
    set Qy : S × (Fin (k+1) → ℝ × R) → ℝ≥0∞ := fun ω => ENNReal.ofReal
      (G.Q i (upd i t ω) (Function.update (G.bids (upd i t ω)) i y)) with hQy
    have qm : Measurable q := ((G.play.hqm i).comp um).ennreal_ofReal
    set A := ∫⁻ ω in Iᶜ, q ω ∂m with hA
    set C := ∫⁻ ω in Iᶜ, qb ω ∂m with hC
    set Wl := ∫⁻ ω in I, q ω ∂m with hWl
    set Pl := ∫⁻ ω in I, qb ω ∂m with hPl
    set X := ∫⁻ ω in I, Qy ω ∂m with hX
    have Wsplit : G.play.W σ ρ i t = Wl + A := (lintegral_add_compl q Im).symm
    have Psplit : G.play.Pay σ ρ i t = Pl + C := (lintegral_add_compl qb Im).symm
    have same : ∀ ω ∈ Iᶜ, Function.update (G.bids (upd i t ω)) i
        (max (G.play.b i (upd i t ω)) y) = G.bids (upd i t ω) := by
      intro ω hω
      rw [max_eq_left (not_lt.1 hω)]
      exact Function.update_eq_self i (G.bids (upd i t ω))
    have low : ∀ ω ∈ I, max (G.play.b i (upd i t ω)) y = y := fun ω hω =>
      max_eq_right (le_of_lt hω)
    have Wg : G.Wg σ ρ (fun x => max x y) i t = X + A := by
      unfold Rule.Wg
      rw [← lintegral_add_compl _ Im]
      congr 1
      · exact setLIntegral_congr_fun Im fun ω hω => by simp only [low ω hω, hQy]
      · exact setLIntegral_congr_fun Im.compl fun ω hω => by
          simp only [same ω hω]; rfl
    have Pg : G.Pg σ ρ (fun x => max x y) i t = ENNReal.ofReal y * X + C := by
      unfold Rule.Pg
      rw [← lintegral_add_compl _ Im, hX, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1
      · refine setLIntegral_congr_fun Im fun ω hω => ?_
        simp only [low ω hω, hQy]
        rw [ENNReal.ofReal_mul (G.hQ0 _ _ _), mul_comm]
      · refine setLIntegral_congr_fun Im.compl fun ω hω => ?_
        simp only [same ω hω, hqb]
        rw [max_eq_left (not_lt.1 hω)]
        rfl
    have Pfin : G.play.Pay σ ρ i t ≠ ∞ :=
      ne_top_of_le_ne_top (mul_fin (v t) _ (W1 i t)) (le_add_self.trans (h0 v0))
    have Cfin : C ≠ ∞ := ne_top_of_le_ne_top Pfin (Psplit ▸ le_add_self)
    have Afin : ENNReal.ofReal (v t) * A ≠ ∞ :=
      mul_fin _ _ ((Wsplit ▸ le_add_self : A ≤ G.play.W σ ρ i t).trans (W1 i t))
    have X1 : X ≤ 1 := by
      refine (le_self_add.trans_eq Wg.symm).trans (Wg1 _ i t)
    rw [Wg, Pg, Wsplit, Psplit, mul_add, mul_add] at ht
    have ht1 : ENNReal.ofReal (v t) * X + Pl ≤ ENNReal.ofReal (v t) * Wl + ENNReal.ofReal y * X := by
      refine (ENNReal.add_le_add_iff_right (ENNReal.add_ne_top.2 ⟨Afin, Cfin⟩)).1
        (le_of_eq_of_le ?_ (ht.trans_eq ?_))
      · ring
      · ring
    have e : ENNReal.ofReal (v t) = ENNReal.ofReal (v t - y) + ENNReal.ofReal y := by
      rw [← ENNReal.ofReal_add (by linarith) y0, sub_add_cancel]
    have ht2 : ENNReal.ofReal (v t - y) * X + Pl ≤ ENNReal.ofReal (v t) * Wl := by
      refine (ENNReal.add_le_add_iff_right (mul_fin y _ X1)).1 (le_of_eq_of_le ?_ ht1)
      rw [e, add_mul, add_right_comm]
    have PL : Plow G.play σ ρ i y t = Pl := by
      unfold Plow; rw [lintegral_indicator Im]
    have WL : Wlow G.play σ ρ i y t = Wl := by
      unfold Wlow; rw [lintegral_indicator Im]
    rw [PL, WL]
    refine le_trans (add_le_add (mul_le_mul_right ?_ _) le_rfl) ht2
    have Jm : MeasurableSet
        {ω | G.play.b i (upd i t ω) < y ∧ G.play.M hk i (upd i t ω) < y} :=
      Im.inter (measurableSet_lt ((G.play.Mm hk i).comp um) measurable_const)
    rw [hX, ← lintegral_indicator Im, ← lintegral_indicator_one Jm]
    refine lintegral_mono fun ω => ?_
    by_cases hω : G.play.b i (upd i t ω) < y ∧ G.play.M hk i (upd i t ω) < y
    · rw [indicator_of_mem (show ω ∈ {ω | G.play.b i (upd i t ω) < y ∧ G.play.M hk i (upd i t ω) < y} from hω),
        indicator_of_mem (show ω ∈ I from hω.1)]
      simp only [hQy, G.M_lt hk i _ hω.2, ENNReal.ofReal_one, Pi.one_apply, le_refl]
    · rw [indicator_of_notMem (show ω ∉ {ω | G.play.b i (upd i t ω) < y ∧ G.play.M hk i (upd i t ω) < y} from hω)]
      exact zero_le

/-- **Theorem A for no swap regret.** -/
theorem theorem_A_nsr (hk : 1 ≤ k) {a : ℝ} (ha : 0 ≤ a) {v : ℝ → ℝ}
    (hv : Value (fun t => v t - a)) (h : G.NSR σ ρ v) :
    ∀ i, ∀ᵐ ω ∂(μ σ ρ k), G.play.b i ω = beta v k (ω.2 i).1 :=
  theorem_A G.play σ ρ hk ha hv (weakSwap_of_nsr G σ ρ hk ha hv h)

/-- **Values uniform on `[a, b]`**, `v t = a + (b - a) t`. -/
theorem uniform_nsr (hk : 1 ≤ k) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (h : G.NSR σ ρ (fun t => a + (b - a) * t)) :
    ∀ i, ∀ᵐ ω ∂(μ σ ρ k),
      G.play.b i ω = beta (fun t => a + (b - a) * t) k (ω.2 i).1 := by
  refine theorem_A_nsr G σ ρ hk ha ?_ h
  have e : (fun t => a + (b - a) * t - a) = fun t => (b - a) * t := by funext t; ring
  rw [e]
  have c : (0:ℝ) < b - a := sub_pos.2 hab
  refine
    { meas := measurable_id.const_mul _
      pos := fun t ht => mul_pos c ht.1
      ratio := fun s hs t ht _ => ?_
      int := ((continuous_const.mul continuous_id).integrableOn_Icc
        (a := 0) (b := 1)).mono_set Ioo_subset_Icc_self }
  show (b - a) * s / s ≤ (b - a) * t / t
  rw [mul_div_cancel_right₀ _ hs.1.ne', mul_div_cancel_right₀ _ ht.1.ne']

end B77
end
end SwapDef

#print axioms B77.theorem_A
#print axioms B77.theorem_A_nsr
#print axioms B77.uniform_nsr
/-! Auxiliary part. -/

section Weights
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace B77B

/-- Auxiliary part. -/
def bet (v : ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ := k / t^k * ∫ r in Ioo 0 t, r^(k-1) * v r

/-- **Condition (J)**, without derivatives.  `kap` is nondecreasing with `0 ≤ kap ≤ v - a`;
`v` grows at least like `∫ kap dt/t`, and exactly like it (and without jumps) where `kap < v - a`.
For differentiable `v` this says that `min (t v'(t)) (v t - a)` is nondecreasing. -/
structure Cond (v : ℝ → ℝ) (a : ℝ) (kap : ℝ → ℝ) : Prop where
  mono : MonotoneOn kap (Ioo 0 1)
  nonneg : ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ kap t
  le : ∀ t ∈ Ioo (0:ℝ) 1, kap t ≤ v t - a
  lower : ∀ s ∈ Ioo (0:ℝ) 1, ∀ t ∈ Ioo (0:ℝ) 1, s ≤ t →
    kap s * (Real.log t - Real.log s) ≤ v t - v s
  upper : ∀ s ∈ Ioo (0:ℝ) 1, ∀ t ∈ Ioo (0:ℝ) 1, s ≤ t →
    v t - a ≤ max (v s - a) (kap t) + kap t * (Real.log t - Real.log s)

/-- Values: `v` the (right continuous) quantile function of an atomless law with finite mean,
`a = v(0+)`, satisfying (J). -/
structure JC (v : ℝ → ℝ) (a : ℝ) : Prop where
  a0 : 0 ≤ a
  meas : Measurable v
  rc : ∀ t ∈ Ioo (0:ℝ) 1, ContinuousWithinAt v (Ici t) t
  mono : StrictMonoOn v (Ioo 0 1)
  lim : Tendsto v (𝓝[>] 0) (𝓝 a)
  int : IntegrableOn v (Ioo 0 1)
  cond : ∃ kap, Cond v a kap

namespace JC

variable {v : ℝ → ℝ} {a : ℝ} (hv : JC v a) {k : ℕ} (hk : 1 ≤ k)

include hv in
lemma a_lt {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : a < v t := by
  have h2 : t/2 ∈ Ioo (0:ℝ) 1 := ⟨half_pos ht.1, (half_lt_self ht.1).trans ht.2⟩
  have : a ≤ v (t/2) := by
    refine le_of_tendsto hv.lim ?_
    filter_upwards [Ioo_mem_nhdsGT h2.1] with s hs
    exact (hv.mono ⟨hs.1, hs.2.trans h2.2⟩ h2 hs.2).le
  exact this.trans_lt (hv.mono h2 ht (half_lt_self ht.1))

/-! ### The equilibrium bid -/

include hv in
lemma intg {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) (n : ℕ) :
    IntegrableOn (fun r => r^n * v r) (Ioo 0 t) := by
  have i : IntegrableOn v (Ioo 0 t) := hv.int.mono_set (Ioo_subset_Ioo le_rfl ht.2)
  refine Integrable.bdd_mul (c := 1) i (measurable_id.pow_const _).aestronglyMeasurable ?_
  refine (ae_restrict_mem measurableSet_Ioo).mono fun r hr => ?_
  show ‖r^n‖ ≤ 1
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr.1.le _)]
  exact pow_le_one₀ hr.1.le (hr.2.le.trans ht.2)

include hk in
lemma int_pow {t : ℝ} (ht : 0 ≤ t) : ∫ r in Ioo 0 t, r^(k-1) = t^k / k := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht, integral_pow,
    Nat.sub_add_cancel hk, zero_pow (by omega), sub_zero]
  have : ((k-1 : ℕ):ℝ) + 1 = k := by rw [Nat.cast_sub hk]; push_cast; ring
  rw [this]

include hk in
lemma int_const {t c : ℝ} (ht : 0 < t) : (k:ℝ) / t^k * ∫ r in Ioo 0 t, r^(k-1) * c = c := by
  rw [integral_mul_const, int_pow hk ht.le]
  have : (k:ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have : t^k ≠ 0 := pow_ne_zero _ ht.ne'
  field_simp

lemma ipow {t : ℝ} : IntegrableOn (fun r : ℝ => r^(k-1)) (Ioo 0 t) :=
  ((continuous_pow _).integrableOn_Icc (a := 0) (b := t)).mono_set Ioo_subset_Icc_self

include hv hk in
lemma bet_lt {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : bet v k t < v t := by
  have c : (0:ℝ) < (k:ℝ) / t^k := by
    have : (0:ℝ) < k := by exact_mod_cast hk
    have := pow_pos ht.1 k
    positivity
  have h2 : t/2 < t := half_lt_self ht.1
  have i := hv.intg ⟨ht.1, ht.2.le⟩ (k-1)
  have ic : IntegrableOn (fun r => r^(k-1) * v t) (Ioo 0 t) := (ipow (k := k)).mul_const _
  have pos : 0 < ∫ r in Ioo 0 t, (r^(k-1) * v t - r^(k-1) * v r) := by
    have nn : ∀ᵐ r ∂(volume.restrict (Ioo (0:ℝ) t)), 0 ≤ r^(k-1) * v t - r^(k-1) * v r := by
      refine (ae_restrict_mem measurableSet_Ioo).mono fun r hr => sub_nonneg.2 ?_
      exact mul_le_mul_of_nonneg_left (hv.mono ⟨hr.1, hr.2.trans ht.2⟩ ht hr.2).le
        (pow_nonneg hr.1.le _)
    have s : Integrable (fun r => r^(k-1) * v t - r^(k-1) * v r) (volume.restrict (Ioo 0 t)) :=
      ic.sub i
    rw [integral_pos_iff_support_of_nonneg_ae nn s]
    refine lt_of_lt_of_le ?_ (measure_mono (show Ioo (0:ℝ) t ⊆ Function.support _ ∩ Ioo 0 t from
      fun r hr => ⟨?_, hr⟩) |>.trans (Measure.le_restrict_apply _ _))
    · rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.2 (by linarith [ht.1])
    · refine ne_of_gt (sub_pos.2 ?_)
      exact mul_lt_mul_of_pos_left (hv.mono ⟨hr.1, hr.2.trans ht.2⟩ ht hr.2) (pow_pos hr.1 _)
  rw [integral_sub ic i] at pos
  have := mul_pos c pos
  rw [mul_sub, int_const hk ht.1] at this
  unfold bet; linarith

include hv hk in
lemma bet_deriv {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hc : ContinuousAt v t) :
    HasDerivAt (bet v k) (k * (v t - bet v k t) / t) t := by
  have ii : IntervalIntegrable (fun r => r^(k-1) * v r) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le).2 (hv.intg ⟨ht.1, ht.2.le⟩ _)
  have ca : ContinuousAt (fun r => r^(k-1) * v r) t :=
    (continuousAt_id.pow _).mul hc
  have sm : StronglyMeasurableAtFilter (fun r => r^(k-1) * v r) (𝓝 t) volume :=
    ((measurable_id.pow_const _).mul hv.meas).stronglyMeasurable.stronglyMeasurableAtFilter
  have F := intervalIntegral.integral_hasDerivAt_right ii sm ca
  have P : HasDerivAt (fun x : ℝ => (k:ℝ) / x^k) (-(k:ℝ) * k / t^(k+1)) t := by
    have h := ((hasDerivAt_pow k t).inv (pow_ne_zero _ ht.1.ne')).const_mul (k:ℝ)
    have e : (fun x : ℝ => (k:ℝ) * (x^k)⁻¹) = fun x => (k:ℝ) / x^k := by
      funext x; rw [div_eq_mul_inv]
    rw [show ((fun x : ℝ => x^k)⁻¹) = fun x => (x^k)⁻¹ from rfl, e] at h
    refine h.congr_deriv ?_
    have : t^k = t^(k-1) * t := by rw [← pow_succ, Nat.sub_add_cancel hk]
    have t1 : t^(k-1) ≠ 0 := pow_ne_zero _ ht.1.ne'
    have t0 := ht.1.ne'
    have e1 : t^(k+1) = t^(k-1) * t * t := by rw [pow_succ, this]
    rw [this, e1]; field_simp
  have G := P.mul F
  have e : bet v k =ᶠ[𝓝 t] fun x => (k:ℝ) / x^k * ∫ r in (0:ℝ)..x, r^(k-1) * v r := by
    filter_upwards [Ioi_mem_nhds ht.1] with x hx
    unfold bet
    rw [intervalIntegral.integral_of_le (le_of_lt hx), integral_Ioc_eq_integral_Ioo]
  refine (G.congr_of_eventuallyEq e).congr_deriv ?_
  have b : bet v k t = (k:ℝ) / t^k * ∫ r in (0:ℝ)..t, r^(k-1) * v r := e.self_of_nhds
  rw [b]
  have : t^k = t^(k-1) * t := by rw [← pow_succ, Nat.sub_add_cancel hk]
  have t1 : t^(k-1) ≠ 0 := pow_ne_zero _ ht.1.ne'
  have := ht.1.ne'
  rw [pow_succ, ‹t^k = _›]; field_simp
  ring

include hv hk in
lemma bet_mono : StrictMonoOn (bet v k) (Ioo 0 1) := by
  intro s hs t ht h
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  have sk := pow_pos hs.1 k
  have tk := pow_pos ht.1 k
  -- `t^k β t - s^k β s = k ∫_s^t r^(k-1) v ≥ v s (t^k - s^k)`
  have e : ∀ u ∈ Ioo (0:ℝ) 1, u^k * bet v k u = k * ∫ r in (0:ℝ)..u, r^(k-1) * v r := by
    intro u hu
    unfold bet
    rw [intervalIntegral.integral_of_le hu.1.le, integral_Ioc_eq_integral_Ioo]
    have := (pow_pos hu.1 k).ne'
    field_simp
  have ii : ∀ u ∈ Ioo (0:ℝ) 1, IntervalIntegrable (fun r => r^(k-1) * v r) volume 0 u :=
    fun u hu => (intervalIntegrable_iff_integrableOn_Ioo_of_le hu.1.le).2
      (hv.intg ⟨hu.1, hu.2.le⟩ _)
  have ist : IntervalIntegrable (fun r => r^(k-1) * v r) volume s t :=
    (ii s hs).symm.trans (ii t ht)
  have low : (∫ r in s..t, r^(k-1) * v s) ≤ ∫ r in s..t, r^(k-1) * v r := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo h.le
      (((continuous_pow _).mul continuous_const).intervalIntegrable _ _) ist fun r hr => ?_
    exact mul_le_mul_of_nonneg_left (hv.mono hs ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩ hr.1).le
      (pow_nonneg (hs.1.trans hr.1).le _)
  have val : ∫ r in s..t, r^(k-1) * v s = (t^k - s^k)/k * v s := by
    rw [intervalIntegral.integral_mul_const, integral_pow, Nat.sub_add_cancel hk]
    have : ((k-1 : ℕ):ℝ) + 1 = k := by rw [Nat.cast_sub hk]; push_cast; ring
    rw [this]
  rw [val] at low
  have split := intervalIntegral.integral_add_adjacent_intervals (ii s hs) ist
  have low' := mul_le_mul_of_nonneg_left low k0.le
  have c : (k:ℝ) * ((t^k - s^k)/k * v s) = (t^k - s^k) * v s := by
    field_simp
  rw [c] at low'
  have pw : s^k < t^k := pow_lt_pow_left₀ h hs.1.le (by omega)
  have bs := hv.bet_lt hk hs
  have m := mul_lt_mul_of_pos_left bs (sub_pos.2 pw)
  have : t^k * bet v k s < t^k * bet v k t := by
    rw [e t ht, ← split, mul_add, ← e s hs]
    nlinarith
  exact lt_of_mul_lt_mul_left this tk.le

include hv hk in
lemma bet_cont : ContinuousOn (bet v k) (Ioo 0 1) := by
  intro t ht
  have ii : IntegrableOn (fun r => r^(k-1) * v r) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one, integrableOn_Icc_iff_integrableOn_Ioo]
    exact hv.intg ⟨one_pos, le_rfl⟩ _
  have c := intervalIntegral.continuousOn_primitive_interval ii
  rw [uIcc_of_le zero_le_one] at c
  have c' : ContinuousAt (fun x => ∫ r in (0:ℝ)..x, r^(k-1) * v r) t :=
    c.continuousAt (Icc_mem_nhds ht.1 ht.2)
  have p : ContinuousAt (fun x : ℝ => (k:ℝ) / x^k) t :=
    continuousAt_const.div (continuousAt_id.pow _) (pow_ne_zero _ ht.1.ne')
  refine ((p.mul c').congr ?_).continuousWithinAt
  filter_upwards [Ioi_mem_nhds ht.1] with x hx
  unfold bet
  simp only [Pi.mul_apply]
  rw [intervalIntegral.integral_of_le (le_of_lt hx), integral_Ioc_eq_integral_Ioo]

include hv hk in
/-- **Fact 1** of 4.1: `v t - β t ≤ kap t`. -/
lemma gap_le {kap : ℝ → ℝ} (hc : Cond v a kap) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    v t - bet v k t ≤ kap t := by
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  have tk : 0 < t^k := pow_pos ht.1 k
  have bge : a ≤ bet v k t := by
    have i := hv.intg ⟨ht.1, ht.2.le⟩ (k-1)
    have ic : IntegrableOn (fun r => r^(k-1) * a) (Ioo 0 t) := (ipow (k := k)).mul_const _
    have le : ∫ r in Ioo 0 t, r^(k-1) * a ≤ ∫ r in Ioo 0 t, r^(k-1) * v r := by
      refine setIntegral_mono_on ic i measurableSet_Ioo fun r hr => ?_
      exact mul_le_mul_of_nonneg_left (hv.a_lt ⟨hr.1, hr.2.trans ht.2⟩).le (pow_nonneg hr.1.le _)
    have := mul_le_mul_of_nonneg_left le (show (0:ℝ) ≤ (k:ℝ)/t^k by positivity)
    rwa [int_const hk ht.1] at this
  by_cases h : v t - a ≤ kap t
  · linarith
  have h' := not_le.1 h
  set K := kap t with hK
  have K0 : 0 ≤ K := hc.nonneg t ht
  have Kpos : 0 < K := by
    refine K0.lt_of_ne fun e => ?_
    have s2 : t/2 ∈ Ioo (0:ℝ) 1 := ⟨half_pos ht.1, (half_lt_self ht.1).trans ht.2⟩
    have u := hc.upper _ s2 t ht (half_le_self ht.1.le)
    rw [← hK, ← e, zero_mul, add_zero, max_eq_left (by linarith [hv.a_lt s2] : (0:ℝ) ≤ v (t/2) - a)]
      at u
    have := hv.mono s2 ht (half_lt_self ht.1)
    linarith
  -- `r0`: up to it `v - a ≤ K`
  set E := {r | r ∈ Ioo (0:ℝ) 1 ∧ v r - a ≤ K} with hE
  have Ene : E.Nonempty := by
    have l : Tendsto (fun r => v r - a) (𝓝[>] 0) (𝓝 0) := by
      simpa using hv.lim.sub_const a
    have e1 := l.eventually (gt_mem_nhds Kpos)
    have e2 : ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhdsGT one_pos
    obtain ⟨r, h1, h2⟩ := (e1.and e2).exists
    exact ⟨r, h2, h1.le⟩
  have lt_t : ∀ r ∈ E, r < t := by
    intro r hr
    by_contra c
    have := hv.mono.monotoneOn ht hr.1 (not_lt.1 c)
    linarith [hr.2]
  have Eb : BddAbove E := ⟨t, fun r hr => (lt_t r hr).le⟩
  set r0 := sSup E with hr0
  have r00 : 0 < r0 := by
    obtain ⟨r, hr⟩ := Ene
    exact hr.1.1.trans_le (le_csSup Eb hr)
  have r0t : r0 ≤ t := csSup_le Ene fun r hr => (lt_t r hr).le
  set ρ := r0/t with hρ
  have ρ0 : 0 < ρ := div_pos r00 ht.1
  have ρ1 : ρ ≤ 1 := (div_le_one ht.1).2 r0t
  have up : ∀ s ∈ E, v t - a ≤ K + K * (Real.log t - Real.log s) := by
    intro s hs
    have := hc.upper s hs.1 t ht (lt_t s hs).le
    rwa [← hK, max_eq_right hs.2] at this
  have low : ∀ r ∈ Ioo (0:ℝ) r0, v t - v r ≤ K * (Real.log t - Real.log r0 + 1) := by
    intro r hr
    have rI : r ∈ Ioo (0:ℝ) 1 := ⟨hr.1, hr.2.trans_le (r0t.trans ht.2.le)⟩
    have T : v t - a ≤ K + K * (Real.log t - Real.log r0) := by
      have cont : Tendsto (fun s => K + K * (Real.log t - Real.log s)) (𝓝[<] r0)
          (𝓝 (K + K * (Real.log t - Real.log r0))) := by
        refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
        exact tendsto_const_nhds.add (tendsto_const_nhds.mul
          (tendsto_const_nhds.sub (Real.continuousAt_log r00.ne')))
      refine ge_of_tendsto cont ?_
      filter_upwards [Ioo_mem_nhdsLT r00] with s hs
      obtain ⟨p, hp, sp⟩ := exists_lt_of_lt_csSup Ene hs.2
      have sI : s ∈ Ioo (0:ℝ) 1 := ⟨hs.1, sp.trans hp.1.2⟩
      refine up s ⟨sI, ?_⟩
      have := hv.mono.monotoneOn sI hp.1 sp.le
      linarith [hp.2]
    have := hv.a_lt rI
    linarith
  have high : ∀ r ∈ Ioo r0 t, v t - v r ≤ K * (Real.log t - Real.log r) := by
    intro r hr
    have rI : r ∈ Ioo (0:ℝ) 1 := ⟨r00.trans hr.1, hr.2.trans ht.2⟩
    have big : K < v r - a := by
      by_contra c
      exact absurd (le_csSup Eb ⟨rI, not_lt.1 c⟩) (not_le.2 hr.1)
    have := hc.upper r rI t ht hr.2.le
    rw [← hK, max_eq_left big.le] at this
    linarith
  -- integrate against `r^(k-1)`
  have i := hv.intg ⟨ht.1, ht.2.le⟩ (k-1)
  have ii : IntervalIntegrable (fun r => r^(k-1) * (v t - v r)) volume 0 t := by
    have i1 : IntervalIntegrable (fun r => r^(k-1) * v r) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le).2 i
    have i2 : IntervalIntegrable (fun r : ℝ => r^(k-1) * v t) volume 0 t :=
      ((continuous_pow _).mul continuous_const).intervalIntegrable _ _
    refine (i2.sub i1).congr fun r _ => ?_
    ring
  have i01 : IntervalIntegrable (fun r => r^(k-1) * (v t - v r)) volume 0 r0 :=
    ii.mono_set (by
      rw [uIcc_of_le r00.le, uIcc_of_le ht.1.le]; exact Icc_subset_Icc le_rfl r0t)
  have i12 : IntervalIntegrable (fun r => r^(k-1) * (v t - v r)) volume r0 t :=
    ii.mono_set (by
      rw [uIcc_of_le r0t, uIcc_of_le ht.1.le]; exact Icc_subset_Icc r00.le le_rfl)
  have pk : ∫ r in (0:ℝ)..r0, r^(k-1) = r0^k/k := by
    rw [integral_pow, Nat.sub_add_cancel hk, zero_pow (by omega), sub_zero]
    have : ((k-1 : ℕ):ℝ) + 1 = k := by rw [Nat.cast_sub hk]; push_cast; ring
    rw [this]
  have A : ∫ r in (0:ℝ)..r0, r^(k-1) * (v t - v r)
      ≤ r0^k/k * (K * (Real.log t - Real.log r0 + 1)) := by
    rw [← pk, ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_mono_on_of_le_Ioo r00.le i01
      (((continuous_pow _).mul continuous_const).intervalIntegrable _ _) fun r hr => ?_
    exact mul_le_mul_of_nonneg_left (low r hr) (pow_nonneg hr.1.le _)
  set F : ℝ → ℝ := fun r => r^k * ((Real.log t - Real.log r)/k + 1/(k:ℝ)^2) with hF
  have FD : ∀ x ∈ uIcc r0 t, HasDerivAt F (x^(k-1) * (Real.log t - Real.log x)) x := by
    intro x hx
    rw [uIcc_of_le r0t] at hx
    have x0 : 0 < x := r00.trans_le hx.1
    have h := (hasDerivAt_pow k x).mul
      ((((Real.hasDerivAt_log x0.ne').const_sub (Real.log t)).div_const (k:ℝ)).add_const
        (1/(k:ℝ)^2))
    refine h.congr_deriv ?_
    have e : x^k = x^(k-1) * x := by rw [← pow_succ, Nat.sub_add_cancel hk]
    have := x0.ne'
    have := k0.ne'
    rw [e]; field_simp; ring
  have il : IntervalIntegrable (fun x => x^(k-1) * (Real.log t - Real.log x)) volume r0 t := by
    refine ContinuousOn.intervalIntegrable ?_
    refine (continuous_pow _).continuousOn.mul (continuousOn_const.sub
      (Real.continuousOn_log.mono fun x hx => ?_))
    rw [uIcc_of_le r0t] at hx
    exact (r00.trans_le hx.1).ne'
  have B : ∫ r in r0..t, r^(k-1) * (v t - v r) ≤ K * (F t - F r0) := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt FD il,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on_of_le_Ioo r0t i12 (il.const_mul _) fun r hr => ?_
    have := mul_le_mul_of_nonneg_left (high r hr) (pow_nonneg (r00.trans hr.1).le (k-1))
    refine this.trans_eq (by ring)
  have tot := add_le_add A B
  rw [intervalIntegral.integral_add_adjacent_intervals i01 i12] at tot
  have val : r0^k/k * (K * (Real.log t - Real.log r0 + 1)) + K * (F t - F r0)
      = K * (t^k/(k:ℝ)^2 + r0^k * (1/k - 1/(k:ℝ)^2)) := by
    simp only [hF, sub_self, zero_div, zero_add]
    have := k0.ne'
    field_simp
    ring
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have bnd : t^k/(k:ℝ)^2 + r0^k * (1/k - 1/(k:ℝ)^2) ≤ t^k/k := by
    have p : r0^k ≤ t^k := pow_le_pow_left₀ r00.le r0t _
    have nn : (0:ℝ) ≤ 1/k - 1/(k:ℝ)^2 := by
      rw [sub_nonneg]
      exact one_div_le_one_div_of_le k0 (by nlinarith)
    have := mul_le_mul_of_nonneg_right p nn
    have e : t^k/(k:ℝ)^2 + t^k * (1/k - 1/(k:ℝ)^2) = t^k/k := by ring
    linarith
  have fin : ∫ r in (0:ℝ)..t, r^(k-1) * (v t - v r) ≤ K * (t^k/k) :=
    (tot.trans_eq val).trans (mul_le_mul_of_nonneg_left bnd K0)
  have lhs : ∫ r in (0:ℝ)..t, r^(k-1) * (v t - v r) = t^k/k * (v t - bet v k t) := by
    have i2 : IntegrableOn (fun r => r^(k-1) * v t) (Ioo 0 t) := (ipow (k := k)).mul_const _
    rw [intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo,
      integral_congr_ae (ae_of_all _ fun r => show r^(k-1) * (v t - v r)
        = r^(k-1) * v t - r^(k-1) * v r by ring), integral_sub i2 i, integral_mul_const,
      int_pow hk ht.1.le]
    unfold bet
    have := k0.ne'
    have := tk.ne'
    field_simp
  rw [lhs, mul_comm K] at fin
  exact le_of_mul_le_mul_left fin (div_pos tk k0)

/-! ### `sup_{s ≤ t} (v s - z)/s` and its largest maximiser -/

def fz (v : ℝ → ℝ) (z s : ℝ) : ℝ := (v s - z) / s
def gz (v : ℝ → ℝ) (z t : ℝ) : ℝ := sSup (fz v z '' Ioc 0 t)
def rs (v : ℝ → ℝ) (z t : ℝ) : ℝ := sSup {s | s ∈ Ioc 0 t ∧ fz v z s = gz v z t}

variable {z t : ℝ}

include hv in
lemma rs_spec (hz : a < z) (ht : t ∈ Ioo (0:ℝ) 1) :
    rs v z t ∈ Ioc 0 t ∧ fz v z (rs v z t) = gz v z t ∧ ∀ s ∈ Ioc 0 t, fz v z s ≤ gz v z t := by
  -- near `0` the quotient is below its value at `t`
  have low : ∃ δ ∈ Ioo (0:ℝ) t, ∀ s ∈ Ioo 0 δ, fz v z s < fz v z t := by
    set c := fz v z t with hc
    have e1 : ∀ᶠ s in 𝓝[>] (0:ℝ), v s < z + c * s := by
      have l : Tendsto (fun s => v s - c * s) (𝓝[>] 0) (𝓝 (a - c * 0)) :=
        hv.lim.sub ((tendsto_const_nhds.mul tendsto_id).mono_left nhdsWithin_le_nhds)
      rw [mul_zero, sub_zero] at l
      filter_upwards [l.eventually (gt_mem_nhds hz)] with s hs
      linarith
    obtain ⟨u, u0, hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 e1
    refine ⟨min u (t/2), ⟨lt_min u0 (half_pos ht.1),
      (min_le_right _ _).trans_lt (half_lt_self ht.1)⟩, fun s hs => ?_⟩
    have := hu (show s ∈ Ioo (0:ℝ) u from ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩)
    have : v s < z + c * s := this
    unfold fz; rw [div_lt_iff₀ hs.1]; linarith
  obtain ⟨δ, hδ, hlow⟩ := low
  have sub : Icc δ t ⊆ Ioo 0 1 := fun s hs => ⟨hδ.1.trans_le hs.1, hs.2.trans_lt ht.2⟩
  -- `fz` is upper semicontinuous
  have usc : ∀ x ∈ Ioo (0:ℝ) 1, ∀ y, fz v z x < y → ∀ᶠ s in 𝓝 x, fz v z s < y := by
    intro x hx y hy
    have q : ContinuousAt (fun s => (v x - z) / s) x :=
      continuousAt_const.div continuousAt_id hx.1.ne'
    have h1 : ∀ᶠ s in 𝓝 x, (v x - z) / s < y := q.eventually (gt_mem_nhds hy)
    have r : ContinuousWithinAt (fz v z) (Ici x) x :=
      ((hv.rc x hx).sub continuousWithinAt_const).div continuousWithinAt_id hx.1.ne'
    have h2 : ∀ᶠ s in 𝓝 x, s ∈ Ici x → fz v z s < y :=
      eventually_nhdsWithin_iff.1 (r.eventually (gt_mem_nhds hy))
    filter_upwards [h1, h2, Ioo_mem_nhds hx.1 hx.2] with s s1 s2 sI
    rcases le_or_gt x s with h | h
    · exact s2 h
    · refine lt_of_le_of_lt ?_ s1
      unfold fz
      exact div_le_div_of_nonneg_right (by linarith [hv.mono.monotoneOn sI hx h.le]) sI.1.le
  -- a maximising sequence
  have attain : ∀ s : ℕ → ℝ, (∀ n, s n ∈ Icc δ t) →
      ∃ m ∈ Icc δ t, ∀ y, fz v z m < y → ∃ᶠ n in atTop, fz v z (s n) < y ∧ True := by
    intro s hs
    obtain ⟨m, hm, φ, φm, lim⟩ := isCompact_Icc.tendsto_subseq hs
    refine ⟨m, hm, fun y hy => ?_⟩
    have := lim.eventually (usc m (sub hm) y hy)
    exact (φm.tendsto_atTop.frequently this.frequently).mono fun n hn => ⟨hn, trivial⟩
  have bdd : BddAbove (fz v z '' Icc δ t) := by
    by_contra c
    have : ∀ n : ℕ, ∃ s ∈ Icc δ t, (n:ℝ) < fz v z s := by
      intro n
      obtain ⟨y, ⟨s, hs, rfl⟩, h⟩ := not_bddAbove_iff.1 c n
      exact ⟨s, hs, h⟩
    choose s hs hlt using this
    obtain ⟨m, hm, φ, φm, lim⟩ := isCompact_Icc.tendsto_subseq hs
    have e1 := lim.eventually (usc m (sub hm) (fz v z m + 1) (lt_add_one _))
    obtain ⟨N, hN⟩ := exists_nat_ge (fz v z m + 1)
    obtain ⟨n, h1, h2⟩ := (e1.and (eventually_ge_atTop N)).exists
    have h3 : (N:ℝ) ≤ φ n := by exact_mod_cast h2.trans φm.le_apply
    have h4 := hlt (φ n)
    have h5 : fz v z (s (φ n)) < fz v z m + 1 := h1
    linarith
  have ne : (fz v z '' Icc δ t).Nonempty := ⟨_, mem_image_of_mem _ (right_mem_Icc.2 hδ.2.le)⟩
  obtain ⟨m, hm, max'⟩ : ∃ m ∈ Icc δ t, ∀ s ∈ Icc δ t, fz v z s ≤ fz v z m := by
    set S := sSup (fz v z '' Icc δ t) with hS
    have : ∀ n : ℕ, ∃ s ∈ Icc δ t, S - 1/(n+1) < fz v z s := by
      intro n
      have h0 : (0:ℝ) < 1/(n+1) := by positivity
      obtain ⟨y, ⟨s, hs, rfl⟩, h⟩ := exists_lt_of_lt_csSup ne (sub_lt_self S h0)
      exact ⟨s, hs, h⟩
    choose s hs hlt using this
    obtain ⟨m, hm, φ, φm, lim⟩ := isCompact_Icc.tendsto_subseq hs
    have Sm : S ≤ fz v z m := by
      by_contra c
      have c' := not_le.1 c
      set y := (fz v z m + S)/2 with hy
      have e1 := lim.eventually (usc m (sub hm) y (by rw [hy]; linarith))
      have e2 : ∀ᶠ n in atTop, y < S - 1/((φ n:ℝ)+1) := by
        have l : Tendsto (fun n => S - 1/((φ n:ℝ)+1)) atTop (𝓝 (S - 0)) :=
          tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat.comp φm.tendsto_atTop)
        rw [sub_zero] at l
        exact l.eventually (lt_mem_nhds (by rw [hy]; linarith))
      obtain ⟨n, h1, h2⟩ := (e1.and e2).exists
      have h3 : fz v z (s (φ n)) < y := h1
      linarith [hlt (φ n)]
    exact ⟨m, hm, fun s hs => (le_csSup bdd (mem_image_of_mem _ hs)).trans Sm⟩
  have max : ∀ s ∈ Ioc 0 t, fz v z s ≤ fz v z m := by
    intro s hs
    by_cases h : δ ≤ s
    · exact max' s ⟨h, hs.2⟩
    · exact (hlow s ⟨hs.1, not_le.1 h⟩).le.trans (max' t ⟨hδ.2.le, le_rfl⟩)
  have mI : m ∈ Ioc (0:ℝ) t := ⟨hδ.1.trans_le hm.1, hm.2⟩
  have g : gz v z t = fz v z m := by
    refine IsGreatest.csSup_eq ⟨mem_image_of_mem _ mI, ?_⟩
    rintro y ⟨s, hs, rfl⟩; exact max s hs
  -- the maximisers form a compact set
  set E := {s | s ∈ Ioc 0 t ∧ fz v z s = gz v z t} with hE
  have Ene : E.Nonempty := ⟨m, mI, g.symm⟩
  have Ebdd : BddAbove E := ⟨t, fun s hs => hs.1.2⟩
  have r1 : m ≤ rs v z t := le_csSup Ebdd ⟨mI, g.symm⟩
  have r2 : rs v z t ≤ t := csSup_le Ene fun s hs => hs.1.2
  have rI : rs v z t ∈ Ioc (0:ℝ) t := ⟨mI.1.trans_le r1, r2⟩
  set C := {s | s ∈ Icc δ t ∧ gz v z t ≤ fz v z s} with hC
  have Cc : IsClosed C := by
    refine isClosed_of_closure_subset fun x hx => ?_
    have xI : x ∈ Icc δ t := by
      have : C ⊆ Icc δ t := fun s hs => hs.1
      exact isClosed_Icc.closure_subset (closure_mono this hx)
    refine ⟨xI, ?_⟩
    by_contra c
    have ev := usc x (sub xI) (gz v z t) (not_le.1 c)
    obtain ⟨s, s1, s2⟩ := ((mem_closure_iff_frequently.1 hx).and_eventually ev).exists
    exact absurd s1.2 (not_le.2 s2)
  have mC : m ∈ C := ⟨hm, g.le⟩
  have Cb : BddAbove C := ⟨t, fun s hs => hs.1.2⟩
  have sC : sSup C ∈ C := Cc.csSup_mem ⟨m, mC⟩ Cb
  have inE : ∀ s ∈ C, s ∈ E := fun s hs => by
    have sI : s ∈ Ioc (0:ℝ) t := ⟨hδ.1.trans_le hs.1.1, hs.1.2⟩
    exact ⟨sI, le_antisymm (g ▸ max s sI) hs.2⟩
  have eq : rs v z t = sSup C := by
    apply le_antisymm
    · refine csSup_le Ene fun s hs => ?_
      by_cases h : δ ≤ s
      · exact le_csSup Cb ⟨⟨h, hs.1.2⟩, hs.2.ge⟩
      · exact (not_le.1 h).le.trans (le_csSup_of_le Cb mC hm.1)
    · exact csSup_le ⟨m, mC⟩ fun s hs => le_csSup Ebdd (inE s hs)
  refine ⟨rI, ?_, fun s hs => g ▸ max s hs⟩
  rw [eq]; exact (inE _ sC).2

lemma rs_bdd : BddAbove {s | s ∈ Ioc 0 t ∧ fz v z s = gz v z t} := ⟨t, fun _ hs => hs.1.2⟩

include hv in
lemma le_rs (hz : a < z) (ht : t ∈ Ioo (0:ℝ) 1) {s : ℝ} (hs : s ∈ Ioc 0 t)
    (h : gz v z t ≤ fz v z s) : s ≤ rs v z t :=
  le_csSup rs_bdd ⟨hs, le_antisymm ((hv.rs_spec hz ht).2.2 s hs) h⟩

include hv in
/-- Plateaus: the maximiser does not change between itself and `t`. -/
lemma rs_eq (hz : a < z) (ht : t ∈ Ioo (0:ℝ) 1) {u : ℝ} (hu : u ∈ Icc (rs v z t) t) :
    rs v z u = rs v z t ∧ gz v z u = gz v z t := by
  obtain ⟨rI, rv, rmax⟩ := hv.rs_spec hz ht
  have uI : u ∈ Ioo (0:ℝ) 1 := ⟨rI.1.trans_le hu.1, hu.2.trans_lt ht.2⟩
  obtain ⟨sI, sv, smax⟩ := hv.rs_spec hz uI
  have g : gz v z u = gz v z t := by
    refine le_antisymm ?_ (rv ▸ smax _ ⟨rI.1, hu.1⟩)
    exact sv ▸ rmax _ ⟨sI.1, sI.2.trans hu.2⟩
  refine ⟨le_antisymm ?_ ?_, g⟩
  · exact hv.le_rs hz ht ⟨sI.1, sI.2.trans hu.2⟩ (g ▸ sv.ge)
  · exact hv.le_rs hz uI ⟨rI.1, hu.1⟩ (g.le.trans rv.ge)

include hv in
lemma rs_mono_t (hz : a < z) {t t' : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (ht' : t' ∈ Ioo (0:ℝ) 1)
    (h : t ≤ t') : rs v z t ≤ rs v z t' := by
  by_cases c : rs v z t' ≤ t
  · exact (hv.rs_eq hz ht' ⟨c, h⟩).1.le
  · exact (hv.rs_spec hz ht).1.2.trans (not_le.1 c).le

include hv in
lemma gz_mono_t (hz : a < z) {t t' : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (ht' : t' ∈ Ioo (0:ℝ) 1)
    (h : t ≤ t') : gz v z t ≤ gz v z t' := by
  obtain ⟨rI, rv, _⟩ := hv.rs_spec hz ht
  exact rv ▸ (hv.rs_spec hz ht').2.2 _ ⟨rI.1, rI.2.trans h⟩

include hv in
/-- The envelope inequalities: `d gz / dz = - 1 / rs`. -/
lemma env (hz : a < z) {z' : ℝ} (h : z ≤ z') (ht : t ∈ Ioo (0:ℝ) 1) :
    (z' - z) / rs v z' t ≤ gz v z t - gz v z' t ∧ gz v z t - gz v z' t ≤ (z' - z) / rs v z t := by
  have hz' : a < z' := hz.trans_le h
  obtain ⟨rI, rv, rmax⟩ := hv.rs_spec hz ht
  obtain ⟨sI, sv, smax⟩ := hv.rs_spec hz' ht
  have e : ∀ s, fz v z s - fz v z' s = (z' - z) / s := fun s => by unfold fz; ring
  constructor
  · have := rmax _ sI
    rw [← e, sv]; linarith
  · have := smax _ rI
    rw [← e, rv]; linarith

include hv in
lemma rs_mono_z (hz : a < z) {z' : ℝ} (h : z ≤ z') (ht : t ∈ Ioo (0:ℝ) 1) :
    rs v z t ≤ rs v z' t := by
  rcases h.eq_or_lt with e | h'
  · rw [e]
  have E := hv.env hz h ht
  have r := (hv.rs_spec hz ht).1.1
  have r' := (hv.rs_spec (hz.trans h') ht).1.1
  have := E.1.trans E.2
  rw [div_le_div_iff₀ r' r] at this
  exact le_of_mul_le_mul_left this (sub_pos.2 h')

include hv hk in
/-- Below the equilibrium bid the quotient is nondecreasing, so the maximiser is `t` itself. -/
lemma rs_low (hz : a < z) (ht : t ∈ Ioo (0:ℝ) 1) (h : bet v k t ≤ z) : rs v z t = t := by
  obtain ⟨kap, hc⟩ := hv.cond
  obtain ⟨rI, rv, rmax⟩ := hv.rs_spec hz ht
  refine le_antisymm rI.2 (hv.le_rs hz ht ⟨ht.1, le_rfl⟩ ?_)
  rw [← rv]
  set r := rs v z t with hr
  have rI1 : r ∈ Ioo (0:ℝ) 1 := ⟨rI.1, rI.2.trans_lt ht.2⟩
  set L := Real.log t - Real.log r with hL
  have L0 : 0 ≤ L := sub_nonneg.2 (Real.log_le_log rI.1 rI.2)
  -- `w t ≥ w r (1 + L/n)^n`
  have step : ∀ n : ℕ, 0 < n → (v r - z) * (1 + L/n)^n ≤ v t - z := by
    intro n n0
    have n0' : (0:ℝ) < n := by exact_mod_cast n0
    set p : ℕ → ℝ := fun i => r * Real.exp (i * (L/n)) with hp
    have pmono : ∀ i j : ℕ, i ≤ j → p i ≤ p j := fun i j ij =>
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
        (by exact_mod_cast ij) (div_nonneg L0 n0'.le))) rI.1.le
    have p0 : p 0 = r := by simp [hp]
    have pn : p n = t := by
      simp only [hp]
      rw [mul_div_cancel₀ _ n0'.ne', hL, Real.exp_sub, Real.exp_log ht.1, Real.exp_log rI.1,
        mul_div_cancel₀ _ rI.1.ne']
    have pI : ∀ i ≤ n, p i ∈ Ioo (0:ℝ) 1 := fun i hi =>
      ⟨mul_pos rI.1 (Real.exp_pos _), (pmono i n hi).trans_lt (pn ▸ ht.2)⟩
    have q : (0:ℝ) ≤ 1 + L/n := add_nonneg zero_le_one (div_nonneg L0 n0'.le)
    have all : ∀ i ≤ n, (v r - z) * (1 + L/n)^i ≤ v (p i) - z := by
      intro i
      induction i with
      | zero => intro _; rw [p0, pow_zero, mul_one]
      | succ i ih =>
        intro hi
        have xI := pI i (by omega)
        have yI := pI (i+1) hi
        have xt : p i ≤ t := pn ▸ pmono i n (by omega)
        have bx : bet v k (p i) ≤ z := ((hv.bet_mono hk).monotoneOn xI ht xt).trans h
        have kw : v (p i) - z ≤ kap (p i) := le_trans (by linarith) (hv.gap_le hk hc xI)
        have lg : Real.log (p (i+1)) - Real.log (p i) = L/n := by
          simp only [hp]
          rw [Real.log_mul rI.1.ne' (Real.exp_pos _).ne', Real.log_mul rI.1.ne'
            (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
          push_cast; ring
        have l := hc.lower _ xI _ yI (pmono i (i+1) (Nat.le_succ _))
        rw [lg] at l
        have m := mul_le_mul_of_nonneg_right kw (div_nonneg L0 n0'.le)
        have := mul_le_mul_of_nonneg_right (ih (by omega)) q
        rw [pow_succ, ← mul_assoc]
        refine this.trans ?_
        nlinarith
    have := all n le_rfl
    rwa [pn] at this
  have lim : (v r - z) * Real.exp L ≤ v t - z := by
    refine le_of_tendsto ((Real.tendsto_one_add_div_pow_exp L).const_mul (v r - z)) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact step n hn
  have e : Real.exp L = t / r := by
    rw [hL, Real.exp_sub, Real.exp_log ht.1, Real.exp_log rI.1]
  rw [e, mul_div_assoc', div_le_iff₀ rI.1] at lim
  unfold fz
  rw [div_le_div_iff₀ rI.1 ht.1]
  exact lim

include hv hk in
/-- `rs` is at least the type whose equilibrium bid is below `z`. -/
lemma le_rs_of_bet (hz : a < z) (ht : t ∈ Ioo (0:ℝ) 1) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1)
    (hut : u ≤ t) (h : bet v k u ≤ z) : u ≤ rs v z t :=
  (hv.rs_low hk hz hu h).ge.trans (hv.rs_mono_t hz hu ht hut)

include hv in
/-- On a plateau: `w σ > 0` and `w t ≥ w σ (1 + log (t/σ))`, formula (3.1a). -/
lemma plateau (hz : a < z) (ht : t ∈ Ioo (0:ℝ) 1) (hr : rs v z t < t) :
    0 < v (rs v z t) - z ∧
      (v (rs v z t) - z) * (1 + (Real.log t - Real.log (rs v z t))) ≤ v t - z := by
  obtain ⟨rI, rv, rmax⟩ := hv.rs_spec hz ht
  set s := rs v z t with hs
  have sI : s ∈ Ioo (0:ℝ) 1 := ⟨rI.1, hr.trans ht.2⟩
  have m := hv.mono sI ht hr
  have le : fz v z t ≤ fz v z s := rv ▸ rmax t ⟨ht.1, le_rfl⟩
  have W : 0 < v s - z := by
    by_contra c
    have c' := not_lt.1 c
    unfold fz at le
    rw [div_le_div_iff₀ ht.1 rI.1] at le
    nlinarith [mul_nonneg (sub_nonneg.2 hr.le) (neg_nonneg.2 c'),
      mul_lt_mul_of_pos_right m rI.1]
  refine ⟨W, ?_⟩
  obtain ⟨kap, hc⟩ := hv.cond
  have Ks : 0 ≤ kap s := hc.nonneg s sI
  -- at the maximiser `kap s ≥ w s`
  have Kge : v s - z ≤ kap s := by
    by_contra c
    have c' := not_le.1 c
    have Kv : kap s < v s - a := by linarith
    have ev : ∀ᶠ x in 𝓝[<] s, (v s - z) * (1 - x/s) ≤ kap s * (Real.log s - Real.log x) := by
      by_cases low : ∀ x ∈ Ioo (0:ℝ) s, v x - a < kap s
      · exfalso
        have T : Tendsto (fun x => kap s + kap s * (Real.log s - Real.log x)) (𝓝[<] s)
            (𝓝 (kap s + kap s * (Real.log s - Real.log s))) := by
          refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
          exact tendsto_const_nhds.add (tendsto_const_nhds.mul
            (tendsto_const_nhds.sub (Real.continuousAt_log rI.1.ne')))
        rw [sub_self, mul_zero, add_zero] at T
        have : v s - a ≤ kap s := by
          refine ge_of_tendsto T ?_
          filter_upwards [Ioo_mem_nhdsLT rI.1] with x hx
          have xI : x ∈ Ioo (0:ℝ) 1 := ⟨hx.1, hx.2.trans sI.2⟩
          have := hc.upper x xI s sI hx.2.le
          rwa [max_eq_right (low x hx).le] at this
        linarith
      · push Not at low
        obtain ⟨x0, hx0, big⟩ := low
        filter_upwards [Ioo_mem_nhdsLT hx0.2] with x hx
        have xI : x ∈ Ioo (0:ℝ) 1 := ⟨hx0.1.trans hx.1, hx.2.trans sI.2⟩
        have x0I : x0 ∈ Ioo (0:ℝ) 1 := ⟨hx0.1, hx0.2.trans sI.2⟩
        have vx : kap s ≤ v x - a := big.trans (by linarith [hv.mono.monotoneOn x0I xI hx.1.le])
        have u := hc.upper x xI s sI hx.2.le
        rw [max_eq_left vx] at u
        have h1 : fz v z x ≤ fz v z s := by
          rw [rv]; exact rmax x ⟨xI.1, hx.2.le.trans hr.le⟩
        unfold fz at h1
        rw [div_le_div_iff₀ xI.1 rI.1] at h1
        have h3 : (v x - z) ≤ (v s - z) * (x/s) := by
          rw [mul_div_assoc', le_div_iff₀ rI.1]; exact h1
        linarith
    -- let `x → s`
    have T : Tendsto (fun x => (v s - z) * ((1 - x/s) / (Real.log s - Real.log x))) (𝓝[<] s)
        (𝓝 (v s - z)) := by
      have d : HasDerivAt Real.log s⁻¹ s := Real.hasDerivAt_log rI.1.ne'
      have sl : Tendsto (fun x => (Real.log s - Real.log x) / (s - x)) (𝓝[<] s) (𝓝 s⁻¹) := by
        have := d.tendsto_slope.mono_left
          (nhdsWithin_mono s (show Iio s ⊆ {s}ᶜ from fun x hx => ne_of_lt hx))
        refine this.congr' (eventually_nhdsWithin_of_forall fun x (hx : x < s) => ?_)
        rw [slope_def_field, ← neg_div_neg_eq, neg_sub, neg_sub]
      have inv := (sl.inv₀ (inv_ne_zero rI.1.ne')).div_const s
      rw [inv_inv, div_self rI.1.ne'] at inv
      have := inv.const_mul (v s - z)
      rw [mul_one] at this
      refine this.congr' (eventually_nhdsWithin_of_forall fun x (hx : x < s) => ?_)
      have h1 : s - x ≠ 0 := (sub_pos.2 hx).ne'
      have := rI.1.ne'
      have e : 1 - x/s = (s - x)/s := by field_simp
      simp only [e, inv_div]
      ring
    have : v s - z ≤ kap s := by
      refine le_of_tendsto T ?_
      filter_upwards [ev, Ioo_mem_nhdsLT rI.1] with x h1 hx
      have L : 0 < Real.log s - Real.log x := sub_pos.2 (Real.log_lt_log hx.1 hx.2)
      rw [mul_div_assoc', div_le_iff₀ L]
      exact h1
    linarith
  have h := hc.lower s sI t ht hr.le
  have L : 0 ≤ Real.log t - Real.log s := sub_nonneg.2 (Real.log_le_log rI.1 hr.le)
  have := mul_le_mul_of_nonneg_right Kge L
  nlinarith

end JC
end B77B
end
end Weights

/-! Auxiliary part. -/

section LemmaP
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace B77B
namespace JC

variable {v : ℝ → ℝ} {a : ℝ} (hv : JC v a) {k : ℕ} (hk : 1 ≤ k) {z : ℝ}

local notation "𝕌" => (volume.restrict (Set.Ioo (0:ℝ) 1))

instance : IsProbabilityMeasure 𝕌 := ⟨by simp⟩

lemma meas_on {f : ℝ → ℝ} (hf : MonotoneOn f (Ioo 0 1)) : Measurable ((Ioo (0:ℝ) 1).indicator f) := by
  refine measurable_of_Iic fun c => ?_
  have e : (Ioo (0:ℝ) 1).indicator f ⁻¹' Iic c
      = (Ioo (0:ℝ) 1 ∩ {t | f t ≤ c}) ∪ ((Ioo (0:ℝ) 1)ᶜ ∩ {t | (0:ℝ) ≤ c}) := by
    ext t
    by_cases h : t ∈ Ioo (0:ℝ) 1
    · simp only [mem_preimage, indicator_of_mem h, mem_Iic, mem_union, mem_inter_iff, h,
        true_and, mem_compl_iff, not_true, false_and, or_false, mem_setOf_eq]
    · simp only [mem_preimage, indicator_of_notMem h, mem_Iic, mem_union, mem_inter_iff, h,
        false_and, mem_compl_iff, not_false_eq_true, true_and, false_or, mem_setOf_eq]
  rw [e]
  refine MeasurableSet.union (Set.OrdConnected.measurableSet ?_)
    (measurableSet_Ioo.compl.inter (MeasurableSet.const _))
  refine ⟨fun x hx y hy u hu => ?_⟩
  have uI : u ∈ Ioo (0:ℝ) 1 := ⟨hx.1.1.trans_le hu.1, hu.2.trans_lt hy.1.2⟩
  exact ⟨uI, (hf uI hy.1 hu.2).trans hy.2⟩

/-- `rs` and `gz`, extended by `0`, are measurable in the type. -/
def Rm (v : ℝ → ℝ) (z : ℝ) : ℝ → ℝ := (Ioo (0:ℝ) 1).indicator (rs v z)
def Gm (v : ℝ → ℝ) (z : ℝ) : ℝ → ℝ := (Ioo (0:ℝ) 1).indicator (gz v z)

include hv in
lemma Rm_meas (hz : a < z) : Measurable (Rm v z) :=
  meas_on fun _ h _ h' l => hv.rs_mono_t hz h h' l
include hv in
lemma Gm_meas (hz : a < z) : Measurable (Gm v z) :=
  meas_on fun _ h _ h' l => hv.gz_mono_t hz h h' l

lemma Rm_eq {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : Rm v z t = rs v z t := indicator_of_mem ht _
lemma Gm_eq {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : Gm v z t = gz v z t := indicator_of_mem ht _

/-- The weights `rho` and `gamma`. -/
def rho (v : ℝ → ℝ) (k : ℕ) (z t : ℝ) : ℝ := k / Rm v z t
def gam (v : ℝ → ℝ) (k : ℕ) (z t : ℝ) : ℝ :=
  if z < bet v k t then k * (1 / Rm v z t - Gm v z t / (v t - z)) else 0

include hv hk in
lemma bet_meas_on : Measurable ((Ioo (0:ℝ) 1).indicator (bet v k)) :=
  meas_on (hv.bet_mono hk).monotoneOn

include hv hk in
lemma gam_meas (hz : a < z) :
    Measurable ((Ioo (0:ℝ) 1).indicator (gam v k z)) := by
  have e : (Ioo (0:ℝ) 1).indicator (gam v k z) = (Ioo (0:ℝ) 1).indicator
      (fun t => if z < (Ioo (0:ℝ) 1).indicator (bet v k) t
        then (k:ℝ) * (1 / Rm v z t - Gm v z t / (v t - z)) else 0) := by
    funext t
    by_cases h : t ∈ Ioo (0:ℝ) 1
    · simp only [indicator_of_mem h, gam]
    · simp only [indicator_of_notMem h]
  rw [e]
  refine Measurable.indicator (Measurable.ite (measurableSet_lt measurable_const
    (hv.bet_meas_on hk)) (measurable_const.mul ?_) measurable_const) measurableSet_Ioo
  exact (measurable_const.div (hv.Rm_meas hz)).sub
    ((hv.Gm_meas hz).div (hv.meas.sub_const z))

include hv hk in
lemma bet_le_low (hz : a < z) : ∃ u ∈ Ioo (0:ℝ) 1, bet v k u ≤ z := by
  have e1 : ∀ᶠ s in 𝓝[>] (0:ℝ), v s < z := hv.lim.eventually (gt_mem_nhds hz)
  have e2 : ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhdsGT one_pos
  obtain ⟨u, h1, h2⟩ := (e1.and e2).exists
  exact ⟨u, h2, (hv.bet_lt hk h2).le.trans h1.le⟩

variable {t : ℝ}

include hv in
lemma rs_pos (hz : a < z) (ht : t ∈ Ioo (0:ℝ) 1) : rs v z t ∈ Ioc 0 t := (hv.rs_spec hz ht).1

include hv hk in
/-- `gamma ≥ 0`, and `gamma = 0` exactly when the maximiser is the type itself. -/
lemma gam_facts (hz : a < z) (ht : t ∈ Ioo (0:ℝ) 1) :
    0 ≤ gam v k z t ∧ (gam v k z t = 0 ↔ rs v z t = t) := by
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  unfold gam
  rw [Rm_eq ht, Gm_eq ht]
  split
  · rename_i h
    obtain ⟨rI, rv, _⟩ := hv.rs_spec hz ht
    have rI' : rs v z t ∈ Ioo (0:ℝ) 1 := ⟨rI.1, rI.2.trans_lt ht.2⟩
    have W : 0 < v t - z := sub_pos.2 (h.trans (hv.bet_lt hk ht))
    have le : v (rs v z t) ≤ v t := (hv.mono.monotoneOn rI' ht rI.2)
    have e : gz v z t / (v t - z) = (v (rs v z t) - z) / (v t - z) / rs v z t := by
      rw [← rv]; unfold fz; rw [div_right_comm]
    have q : (v (rs v z t) - z) / (v t - z) ≤ 1 := (div_le_one W).2 (by linarith)
    have nn : 0 ≤ 1 / rs v z t - gz v z t / (v t - z) := by
      rw [e, sub_nonneg]; exact div_le_div_of_nonneg_right q rI.1.le
    refine ⟨mul_nonneg k0.le nn, fun h0 => ?_, fun h0 => ?_⟩
    · have h1 := (mul_eq_zero.1 h0).resolve_left k0.ne'
      rw [e, sub_eq_zero, div_left_inj' rI.1.ne', eq_comm, div_eq_one_iff_eq W.ne'] at h1
      exact hv.mono.injOn rI' ht (by linarith)
    · have : gz v z t / (v t - z) = 1 / t := by
        rw [e, h0, div_self W.ne']
      rw [this, h0, sub_self, mul_zero]
  · rename_i h
    exact ⟨le_rfl, fun _ => hv.rs_low hk hz ht (not_lt.1 h), fun _ => rfl⟩

include hv hk in
/-- `gamma` is bounded, since it vanishes for low types. -/
lemma gam_bdd (hz : a < z) : ∃ C, 0 ≤ C ∧ ∀ t ∈ Ioo (0:ℝ) 1, gam v k z t ≤ C := by
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  obtain ⟨u, hu, bu⟩ := hv.bet_le_low hk hz
  refine ⟨k / u, div_nonneg k0.le hu.1.le, fun t ht => ?_⟩
  unfold gam
  split
  · rename_i h
    have ut : u ≤ t := by
      by_contra c
      have := (hv.bet_mono hk) ht hu (not_le.1 c)
      linarith
    have ur := hv.le_rs_of_bet hk hz ht hu ut bu
    have W : 0 < v t - z := sub_pos.2 (h.trans (hv.bet_lt hk ht))
    obtain ⟨rI, rv, _⟩ := hv.rs_spec hz ht
    have g : 0 ≤ Gm v z t / (v t - z) := by
      rw [Gm_eq ht]
      refine div_nonneg ?_ W.le
      have := (hv.rs_spec hz ht).2.2 t ⟨ht.1, le_rfl⟩
      exact (div_nonneg W.le ht.1.le).trans this
    rw [Rm_eq ht]
    calc (k:ℝ) * (1 / rs v z t - Gm v z t / (v t - z)) ≤ k * (1 / u) :=
          mul_le_mul_of_nonneg_left
            (le_trans (sub_le_self _ g) (one_div_le_one_div_of_le hu.1 ur)) k0.le
      _ = k / u := by ring
  · exact div_nonneg k0.le hu.1.le

/-! ### The calculus inequality at the end of the Lemma -/

include hk in
lemma calc_pos {Y : ℝ} (hY : 1 < Y) :
    ∫ u in (1:ℝ)..Y, 1 / (1 + Real.log u)
      < Y - 1 + (1 - (Y^k)⁻¹) / k - (Y - (Y^k)⁻¹) / (k+1) := by
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  have pos : ∀ u ∈ Ici (1:ℝ), 0 < 1 + Real.log u := fun u hu => by
    have := Real.log_nonneg (show (1:ℝ) ≤ u from hu); linarith
  have c : ContinuousOn (fun u : ℝ => 1 / (1 + Real.log u)) (Ici 1) :=
    continuousOn_const.div (continuousOn_const.add (Real.continuousOn_log.mono fun u hu =>
      (one_pos.trans_le hu).ne')) fun u hu => (pos u hu).ne'
  set H : ℝ → ℝ := fun y => y - 1 + (1 - (y^k)⁻¹) / k - (y - (y^k)⁻¹) / (k+1)
    - ∫ u in (1:ℝ)..y, 1 / (1 + Real.log u) with hH
  have D : ∀ y, 1 < y → HasDerivAt H
      (((k:ℝ) + (y^(k+1))⁻¹) / (k+1) - 1 / (1 + Real.log y)) y := by
    intro y hy
    have y0 : 0 < y := one_pos.trans hy
    have ii : IntervalIntegrable (fun u : ℝ => 1 / (1 + Real.log u)) volume 1 y := by
      refine ContinuousOn.intervalIntegrable (c.mono ?_)
      rw [uIcc_of_le hy.le]; exact Icc_subset_Ici_self
    have F := intervalIntegral.integral_hasDerivAt_right ii
      ((c.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi y hy)
      (c.continuousAt (Ici_mem_nhds hy))
    have P : HasDerivAt (fun y : ℝ => (y^k)⁻¹) (-((k:ℝ) * (y^(k+1))⁻¹)) y := by
      have h := (hasDerivAt_pow k y).inv (pow_ne_zero _ y0.ne')
      refine h.congr_deriv ?_
      have e : y^k = y^(k-1) * y := by rw [← pow_succ, Nat.sub_add_cancel hk]
      have t1 : y^(k-1) ≠ 0 := pow_ne_zero _ y0.ne'
      have t0 := y0.ne'
      have e1 : y^(k+1) = y^(k-1) * y * y := by rw [pow_succ, e]
      rw [e, e1]; field_simp
    have := ((((hasDerivAt_id y).sub_const 1).add ((P.const_sub 1).div_const (k:ℝ))).sub
      (((hasDerivAt_id y).sub P).div_const ((k:ℝ)+1))).sub F
    refine this.congr_deriv ?_
    have : (k:ℝ) + 1 ≠ 0 := by positivity
    have := k0.ne'
    field_simp
    ring
  have dpos : ∀ y, 1 < y → 0 < ((k:ℝ) + (y^(k+1))⁻¹) / (k+1) - 1 / (1 + Real.log y) := by
    intro y hy
    have y0 : 0 < y := one_pos.trans hy
    set L := Real.log y with hL
    have L0 : 0 < L := Real.log_pos hy
    have yk : (y^(k+1))⁻¹ = Real.exp (-((k:ℝ)+1) * L) := by
      rw [neg_mul, Real.exp_neg]
      congr 1
      rw [show ((k:ℝ)+1) = ((k+1 : ℕ):ℝ) by push_cast; ring, Real.exp_nat_mul,
        hL, Real.exp_log y0]
    -- `(1 + L)(k + e^{-(k+1)L}) > k + 1`
    set f : ℝ → ℝ := fun L => (1 + L) * ((k:ℝ) + Real.exp (-((k:ℝ)+1) * L)) with hf
    have fd : ∀ x, HasDerivAt f ((k:ℝ) - Real.exp (-((k:ℝ)+1) * x) * ((k:ℝ) + ((k:ℝ)+1) * x)) x := by
      intro x
      have e := (((hasDerivAt_id x).const_mul (-((k:ℝ)+1))).exp).const_add (k:ℝ)
      have := ((hasDerivAt_id x).const_add 1).mul e
      refine this.congr_deriv ?_
      simp only [id]; ring
    have mono : StrictMonoOn f (Ici 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici 0)
        (fun x _ => (fd x).continuousAt.continuousWithinAt) fun x hx => ?_
      rw [interior_Ici] at hx
      have x0 : (0:ℝ) < x := hx
      rw [(fd x).deriv, sub_pos, neg_mul, Real.exp_neg, inv_mul_lt_iff₀ (Real.exp_pos _)]
      have e1 := Real.add_one_lt_exp (mul_pos (show (0:ℝ) < k+1 by positivity) x0).ne'
      have k1 : (1:ℝ) ≤ k := by exact_mod_cast hk
      have e2 := mul_lt_mul_of_pos_right e1 k0
      nlinarith [mul_le_mul_of_nonneg_left k1 (mul_pos (show (0:ℝ) < k+1 by positivity) x0).le]
    have := mono (self_mem_Ici) L0.le L0
    have f0 : f 0 = (k:ℝ) + 1 := by simp [hf]
    rw [f0] at this
    rw [yk, sub_pos, div_lt_div_iff₀ (by linarith) (by positivity)]
    simp only [hf] at this
    linarith
  have mono : StrictMonoOn H (Ici 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 1) ?_ fun y hy => ?_
    · have ne : ∀ y ∈ Ici (1:ℝ), y^k ≠ 0 := fun y hy =>
        pow_ne_zero _ (one_pos.trans_le hy).ne'
      have ci : ContinuousOn (fun y : ℝ => (y^k)⁻¹) (Ici 1) :=
        (continuous_pow k).continuousOn.inv₀ ne
      have cI : ContinuousOn (fun y => ∫ u in (1:ℝ)..y, 1 / (1 + Real.log u)) (Ici 1) := by
        intro y hy
        have sub : uIcc (1:ℝ) (y+1) ⊆ Ici 1 := by
          rw [uIcc_of_le (by linarith [show (1:ℝ) ≤ y from hy])]; exact Icc_subset_Ici_self
        have ii : IntegrableOn (fun u : ℝ => 1 / (1 + Real.log u)) (uIcc 1 (y+1)) :=
          (c.mono sub).integrableOn_compact isCompact_uIcc
        have := intervalIntegral.continuousOn_primitive_interval ii
        refine (this y ?_).mono_of_mem_nhdsWithin ?_
        · rw [uIcc_of_le (by linarith [show (1:ℝ) ≤ y from hy])]
          exact ⟨hy, by linarith⟩
        · rw [uIcc_of_le (by linarith [show (1:ℝ) ≤ y from hy])]
          exact mem_of_superset (inter_mem_nhdsWithin (Ici 1) (Iic_mem_nhds (lt_add_one y)))
            fun u hu => ⟨hu.1, hu.2⟩
      exact (((continuousOn_id.sub continuousOn_const).add
        ((continuousOn_const.sub ci).div_const _)).sub
        ((continuousOn_id.sub ci).div_const _)).sub cI
    · rw [interior_Ici] at hy
      rw [(D y hy).deriv]; exact dpos y hy
  have := mono self_mem_Ici hY.le hY
  have H1 : H 1 = 0 := by simp [hH]
  rw [H1] at this
  simp only [hH] at this
  linarith

/-! ### The Lemma -/

/-- `h(q, t) = q^k / r*(t) - gamma(t)/k`. -/
def hh (v : ℝ → ℝ) (k : ℕ) (z q t : ℝ) : ℝ := q^k / Rm v z t - gam v k z t / k

include hv hk in
/-- Auxiliary part. -/
theorem lemma_one (hz : a < z) {x : ℝ} (hx : 0 < x) {T : ℝ → ℝ} (Tm : Measurable T)
    (Tmono : MonotoneOn T (Ioo 0 1)) (TI : ∀ q ∈ Ioo (0:ℝ) 1, T q ∈ Ioo (0:ℝ) 1)
    (Tx : ∀ q ∈ Ioo (0:ℝ) 1, q / x ≤ T q) :
    Integrable (fun q => hh v k z q (T q)) 𝕌 ∧
      ∫ q, hh v k z q (T q) ∂𝕌 ≤ x / k ∧
      (∫ q, hh v k z q (T q) ∂𝕌 = x / k → ∀ᵐ q ∂𝕌, T q = q / x) := by
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  obtain ⟨u, hu, bu⟩ := hv.bet_le_low hk hz
  obtain ⟨C, C0, hC⟩ := hv.gam_bdd hk hz
  have qx : ∀ q ∈ Ioo (0:ℝ) 1, q / x ∈ Ioo (0:ℝ) 1 := fun q hq =>
    ⟨div_pos hq.1 hx, (Tx q hq).trans_lt (TI q hq).2⟩
  -- integrability
  have low : ∀ q ∈ Ioo (0:ℝ) 1, min (q/x) u ≤ rs v z (T q) := by
    intro q hq
    by_cases h : u ≤ T q
    · exact (min_le_right _ _).trans (hv.le_rs_of_bet hk hz (TI q hq) hu h bu)
    · have b : bet v k (T q) ≤ z := ((hv.bet_mono hk).monotoneOn (TI q hq) hu
        (not_le.1 h).le).trans bu
      rw [hv.rs_low hk hz (TI q hq) b]
      exact (min_le_left _ _).trans (Tx q hq)
  have hbd : ∀ q ∈ Ioo (0:ℝ) 1, |hh v k z q (T q)| ≤ (x + 1/u) + C/k := by
    intro q hq
    have rp := (hv.rs_pos hz (TI q hq)).1
    have g0 := (hv.gam_facts hk hz (TI q hq)).1
    have q0 : 0 ≤ q^k := pow_nonneg hq.1.le _
    have qk : q^k ≤ q := by
      calc q^k ≤ q^1 := pow_le_pow_of_le_one hq.1.le hq.2.le hk
        _ = q := pow_one q
    have h1 : q^k / rs v z (T q) ≤ x + 1/u := by
      rw [div_le_iff₀ rp]
      refine qk.trans ?_
      have l := low q hq
      have s0 : (0:ℝ) ≤ x + 1/u := by
        have := hu.1; positivity
      refine le_trans ?_ (mul_le_mul_of_nonneg_left l s0)
      rcases le_total (q/x) u with m | m
      · rw [min_eq_left m, add_mul, mul_div_cancel₀ _ hx.ne']
        have := hu.1
        have : 0 ≤ 1/u * (q/x) := mul_nonneg (by positivity) (qx q hq).1.le
        linarith
      · rw [min_eq_right m, add_mul, one_div_mul_cancel hu.1.ne']
        have := mul_nonneg hx.le hu.1.le
        linarith [hq.2]
    unfold hh
    rw [Rm_eq (TI q hq)]
    have n1 : 0 ≤ q^k / rs v z (T q) := div_nonneg q0 rp.le
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rwa [abs_of_nonneg n1]
    · rw [abs_of_nonneg (div_nonneg g0 k0.le)]
      exact div_le_div_of_nonneg_right (hC _ (TI q hq)) k0.le
  have hm : AEMeasurable (fun q => hh v k z q (T q)) 𝕌 := by
    have gm := hv.gam_meas hk hz
    have m : Measurable (fun q => q^k / Rm v z (T q)
        - (Ioo (0:ℝ) 1).indicator (gam v k z) (T q) / k) :=
      ((measurable_id.pow_const _).div ((hv.Rm_meas hz).comp Tm)).sub
        ((gm.comp Tm).div_const _)
    refine m.aemeasurable.congr ((ae_restrict_mem measurableSet_Ioo).mono fun q hq => ?_)
    simp only [hh, indicator_of_mem (TI q hq)]
  have hi : Integrable (fun q => hh v k z q (T q)) 𝕌 :=
    Integrable.of_bound hm.aestronglyMeasurable _
      ((ae_restrict_mem measurableSet_Ioo).mono fun q hq => by
        rw [Real.norm_eq_abs]; exact hbd q hq)
  refine ⟨hi, ?_⟩
  set φ : ℝ → ℝ := fun q => x * q^(k-1) - hh v k z q (T q) with hφ
  have pi' : Integrable (fun q : ℝ => x * q^(k-1)) 𝕌 := (ipow (k := k) (t := 1)).const_mul x
  have φi : Integrable φ 𝕌 := pi'.sub hi
  have val : ∫ q, x * q^(k-1) ∂𝕌 = x / k := by
    rw [integral_const_mul, int_pow hk zero_le_one, one_pow]; ring
  have dif : ∫ q, φ q ∂𝕌 = x / k - ∫ q, hh v k z q (T q) ∂𝕌 := by
    rw [integral_sub pi' hi, val]
  -- the plateaus
  set Q : ℝ → Set ℝ := fun s =>
    {q | q ∈ Ioo (0:ℝ) 1 ∧ s < q/x ∧ rs v z (q/x) = s ∧ rs v z (T q) = s} with hQ
  have down : ∀ s, ∀ q ∈ Q s, ∀ q', s * x < q' → q' ≤ q → q' ∈ Q s := by
    intro s q hq q' h1 h2
    obtain ⟨qI, sq, r1, r2⟩ := hq
    have s0 : 0 < s := r1 ▸ (hv.rs_pos hz (qx q qI)).1
    have q'I : q' ∈ Ioo (0:ℝ) 1 := ⟨(mul_pos s0 hx).trans h1, h2.trans_lt qI.2⟩
    have s1 : s < q'/x := (lt_div_iff₀ hx).2 h1
    have s2 : q'/x ≤ q/x := div_le_div_of_nonneg_right h2 hx.le
    refine ⟨q'I, s1, ?_, ?_⟩
    · exact (hv.rs_eq hz (qx q qI) ⟨r1.le.trans s1.le, s2⟩).1.trans r1
    · exact (hv.rs_eq hz (TI q qI) ⟨r2.le.trans (s1.le.trans (Tx q' q'I)),
        Tmono q'I qI h2⟩).1.trans r2
  have Qm : ∀ s, MeasurableSet (Q s) := by
    intro s
    refine Set.OrdConnected.measurableSet ⟨fun p hp q hq w hw => ?_⟩
    have s0 : 0 < s := hp.2.2.1 ▸ (hv.rs_pos hz (qx p hp.1)).1
    exact down s q hq w (((lt_div_iff₀ hx).1 hp.2.1).trans_le hw.1) hw.2
  have Qpos : ∀ s, (Q s).Nonempty → 0 < ∫ q in Q s, φ q ∂𝕌 := by
    intro s ⟨q0, hq0⟩
    have s0 : 0 < s := hq0.2.2.1 ▸ (hv.rs_pos hz (qx q0 hq0.1)).1
    have bdd : BddAbove (Q s) := ⟨1, fun q hq => hq.1.2.le⟩
    set e := sSup (Q s) with he
    have q0e : q0 ≤ e := le_csSup bdd hq0
    have e1 : e ≤ 1 := csSup_le ⟨q0, hq0⟩ fun q hq => hq.1.2.le
    have sx : s * x < q0 := (lt_div_iff₀ hx).1 hq0.2.1
    have se : s * x < e := sx.trans_le q0e
    have inQ : ∀ q ∈ Ioo (s*x) e, q ∈ Q s := by
      intro q hq
      obtain ⟨p, hp, qp⟩ := exists_lt_of_lt_csSup ⟨q0, hq0⟩ hq.2
      exact down s p hp q hq.1 qp.le
    have sub : Ioo (s*x) e ⊆ Q s := inQ
    have sub' : Q s ⊆ Ioc (s*x) e := fun q hq =>
      ⟨(lt_div_iff₀ hx).1 hq.2.1, le_csSup bdd hq⟩
    have Qae : Q s =ᵐ[volume] Ioc (s*x) e := by
      refine ae_eq_set.2 ⟨?_, ?_⟩
      · rw [sdiff_eq_empty.2 sub', measure_empty]
      · refine measure_mono_null (fun q hq => ?_) (measure_singleton e)
        rcases hq.1.2.lt_or_eq with h | h
        · exact absurd (sub ⟨hq.1.1, h⟩) hq.2
        · exact h
    have Qsub : Q s ⊆ Ioo (0:ℝ) 1 := fun q hq => hq.1
    have res : (𝕌).restrict (Q s) = volume.restrict (Ioc (s*x) e) := by
      rw [Measure.restrict_restrict (Qm s), inter_eq_left.2 Qsub, Measure.restrict_congr_set Qae]
    set Y := e / (x * s) with hY
    have xs : 0 < x * s := mul_pos hx s0
    have Y1 : 1 < Y := by
      rw [hY, lt_div_iff₀ xs, one_mul, mul_comm]; exact se
    have eY : x * s * Y = e := mul_div_cancel₀ e xs.ne'
    set ψ : ℝ → ℝ := fun q => x * q^(k-1) - q^k / s + (1/s) * (1 - 1/(1 + Real.log (q/(x*s))))
      with hψ
    have le : ∀ q ∈ Ioo (s*x) e, ψ q ≤ φ q := by
      intro q hq
      have qQ := inQ q hq
      have qI := qQ.1
      have r1 := qQ.2.2.1
      have r2 := qQ.2.2.2
      have sq := qQ.2.1
      have tI := qx q qI
      have pl := hv.plateau hz tI (r1.le.trans_lt sq)
      rw [r1] at pl
      have zb : z < bet v k (q/x) := by
        by_contra c
        have := hv.rs_low hk hz tI (not_lt.1 c)
        rw [r1] at this
        exact sq.ne this
      have W : 0 < v (q/x) - z := sub_pos.2 (zb.trans (hv.bet_lt hk tI))
      have gq : gz v z (q/x) = (v s - z) / s := by
        rw [← (hv.rs_spec hz tI).2.1, r1]; rfl
      have hq' : hh v k z q (q/x) = q^k/s - (1/s - (v s - z) / (v (q/x) - z) / s) := by
        unfold hh gam
        rw [Rm_eq tI, Gm_eq tI, r1, if_pos zb, gq, mul_div_cancel_left₀ _ k0.ne', div_right_comm]
      have mono : hh v k z q (T q) ≤ hh v k z q (q/x) := by
        have TqI := TI q qI
        have m : v (q/x) ≤ v (T q) := hv.mono.monotoneOn tI TqI (Tx q qI)
        have zb' : z < bet v k (T q) :=
          zb.trans_le ((hv.bet_mono hk).monotoneOn tI TqI (Tx q qI))
        have gT : gz v z (T q) = (v s - z) / s := by
          rw [← (hv.rs_spec hz TqI).2.1, r2]; rfl
        have W' : 0 < v (T q) - z := W.trans_le (by linarith)
        have hT : hh v k z q (T q) = q^k/s - (1/s - (v s - z) / (v (T q) - z) / s) := by
          unfold hh gam
          rw [Rm_eq TqI, Gm_eq TqI, r2, if_pos zb', gT, mul_div_cancel_left₀ _ k0.ne',
            div_right_comm]
        rw [hT, hq']
        have : (v s - z) / (v (T q) - z) ≤ (v s - z) / (v (q/x) - z) :=
          div_le_div_of_nonneg_left pl.1.le W (by linarith)
        have := div_le_div_of_nonneg_right this s0.le
        linarith
      have Lnn : 0 ≤ Real.log (q/x) - Real.log s := sub_nonneg.2 (Real.log_le_log s0 sq.le)
      have Le : Real.log (q/(x*s)) = Real.log (q/x) - Real.log s := by
        rw [← div_div, Real.log_div tI.1.ne' s0.ne']
      have frac : (v s - z) / (v (q/x) - z) ≤ 1/(1 + Real.log (q/(x*s))) := by
        rw [div_le_div_iff₀ W (by rw [Le]; linarith), one_mul, Le]
        exact pl.2
      have fr := div_le_div_of_nonneg_right frac s0.le
      simp only [hψ, hφ]
      have : (1/s) * (1 - 1/(1 + Real.log (q/(x*s))))
          = 1/s - (1/(1 + Real.log (q/(x*s))))/s := by ring
      rw [this]
      rw [hq'] at mono
      linarith
    have ψc : ContinuousOn ψ (Icc (s*x) e) := by
      have sxp : 0 < s * x := mul_pos s0 hx
      have lc : ContinuousOn (fun q => Real.log (q/(x*s))) (Icc (s*x) e) :=
        (continuousOn_id.div_const _).log fun q hq =>
          (div_pos (sxp.trans_le hq.1) xs).ne'
      have ne : ∀ q ∈ Icc (s*x) e, 1 + Real.log (q/(x*s)) ≠ 0 := by
        intro q hq
        have : 1 ≤ q/(x*s) := by
          rw [le_div_iff₀ xs, one_mul, mul_comm]; exact hq.1
        have := Real.log_nonneg this
        exact (by linarith : (0:ℝ) < 1 + Real.log (q/(x*s))).ne'
      exact (((continuousOn_const.mul (continuousOn_pow _)).sub
        ((continuousOn_pow _).div_const _)).add (continuousOn_const.mul
        (continuousOn_const.sub (continuousOn_const.div (continuousOn_const.add lc) ne))))
    have ψi : IntervalIntegrable ψ volume (s*x) e := by
      refine ContinuousOn.intervalIntegrable ?_
      rwa [uIcc_of_le se.le]
    have φi' : IntegrableOn φ (Ioc (s*x) e) volume := by
      have := φi.restrict (s := Q s)
      unfold IntegrableOn
      rwa [res] at this
    have step : ∫ q in (s*x)..e, ψ q ≤ ∫ q in Q s, φ q ∂𝕌 := by
      rw [res, intervalIntegral.integral_of_le se.le]
      refine integral_mono_ae ((intervalIntegrable_iff_integrableOn_Ioc_of_le se.le).1 ψi) φi' ?_
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact (ae_restrict_mem measurableSet_Ioo).mono le
    refine lt_of_lt_of_le ?_ step
    -- substitute `q = x s u`
    have sub1 : ∫ q in (s*x)..e, ψ q = (x*s) * ∫ u in (1:ℝ)..Y, ψ ((x*s) * u) := by
      rw [intervalIntegral.integral_comp_mul_left ψ xs.ne', mul_one, eY, smul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ xs.ne', one_mul, mul_comm x s]
    have expand : ∀ u ∈ uIcc (1:ℝ) Y, (x*s) * ψ ((x*s) * u)
        = x * ((x*s)^k * (u^(k-1) - u^k) + (1 - 1/(1 + Real.log u))) := by
      intro u _
      simp only [hψ]
      rw [mul_div_cancel_left₀ u xs.ne']
      obtain ⟨n, hn⟩ : ∃ n, k = n+1 := ⟨k-1, by omega⟩
      have := s0.ne'
      simp only [hn, Nat.add_sub_cancel, mul_pow, pow_succ]
      field_simp
    rw [sub1, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_congr expand, intervalIntegral.integral_const_mul]
    refine mul_pos hx ?_
    have uIc : uIcc (1:ℝ) Y = Icc 1 Y := uIcc_of_le Y1.le
    have cl : ContinuousOn (fun u : ℝ => 1/(1 + Real.log u)) (uIcc 1 Y) := by
      rw [uIc]
      refine continuousOn_const.div (continuousOn_const.add (Real.continuousOn_log.mono
        fun u hu => (one_pos.trans_le hu.1).ne')) fun u hu => ?_
      have := Real.log_nonneg hu.1
      exact (by linarith : (0:ℝ) < 1 + Real.log u).ne'
    have il := cl.intervalIntegrable (μ := volume)
    have p1 : IntervalIntegrable (fun u : ℝ => u^(k-1) - u^k) volume 1 Y :=
      ((continuous_pow _).sub (continuous_pow _)).intervalIntegrable _ _
    have p2 : IntervalIntegrable (fun u : ℝ => 1 - 1/(1 + Real.log u)) volume 1 Y :=
      intervalIntegrable_const.sub il
    have I1 : ∫ u in (1:ℝ)..Y, (u^(k-1) - u^k) = (Y^k - 1)/k - (Y^(k+1) - 1)/(k+1) := by
      rw [intervalIntegral.integral_sub ((continuous_pow _).intervalIntegrable _ _)
        ((continuous_pow _).intervalIntegrable _ _), integral_pow, integral_pow,
        Nat.sub_add_cancel hk]
      have : ((k-1 : ℕ):ℝ) + 1 = k := by rw [Nat.cast_sub hk]; push_cast; ring
      rw [this, one_pow, one_pow]
    have I2 : ∫ u in (1:ℝ)..Y, (1 - 1/(1 + Real.log u))
        = Y - 1 - ∫ u in (1:ℝ)..Y, 1/(1 + Real.log u) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const il,
        intervalIntegral.integral_const, smul_eq_mul, mul_one]
    rw [intervalIntegral.integral_add (p1.const_mul _) p2,
      intervalIntegral.integral_const_mul, I1, I2]
    have neg : (Y^k - 1)/k - (Y^(k+1) - 1)/(k+1) ≤ 0 := by
      rw [← I1]
      have : 0 ≤ ∫ u in (1:ℝ)..Y, (u^k - u^(k-1)) := by
        refine intervalIntegral.integral_nonneg Y1.le fun u hu => sub_nonneg.2 ?_
        exact pow_le_pow_right₀ hu.1 (Nat.sub_le _ _)
      have e : ∫ u in (1:ℝ)..Y, (u^(k-1) - u^k) = - ∫ u in (1:ℝ)..Y, (u^k - u^(k-1)) := by
        rw [← intervalIntegral.integral_neg]; simp only [neg_sub]
      linarith
    have bnd : (x*s)^k ≤ (Y^k)⁻¹ := by
      rw [← inv_pow]
      refine pow_le_pow_left₀ xs.le ?_ _
      rw [← one_div, le_div_iff₀ (one_pos.trans Y1), eY]; exact e1
    have m := mul_le_mul_of_nonpos_right bnd neg
    have Yk : Y^k ≠ 0 := pow_ne_zero _ (one_pos.trans Y1).ne'
    have alg : (Y^k)⁻¹ * ((Y^k - 1)/k - (Y^(k+1) - 1)/(k+1))
        = (1 - (Y^k)⁻¹)/k - (Y - (Y^k)⁻¹)/(k+1) := by
      have : (k:ℝ) + 1 ≠ 0 := by positivity
      have := k0.ne'
      rw [pow_succ]; field_simp
    have := calc_pos hk Y1
    rw [alg] at m
    linarith
  -- assemble
  set S : Set ℝ := {s | (Q s).Nonempty} with hS
  have Sc : S.Countable := by
    have ex : ∀ s ∈ S, ∃ r : ℚ, (r:ℝ) ∈ Q s := by
      intro s ⟨q, hq⟩
      have sx : s * x < q := (lt_div_iff₀ hx).1 hq.2.1
      obtain ⟨r, r1, r2⟩ := exists_rat_btwn sx
      exact ⟨r, down s q hq r r1 r2.le⟩
    choose! f hf using ex
    refine Set.MapsTo.countable_of_injOn (f := f) (t := (univ : Set ℚ)) (mapsTo_univ _ _)
      (fun s hs s' hs' e => ?_) countable_univ
    exact (hf s hs).2.2.1.symm.trans (e ▸ (hf s' hs').2.2.1)
  have : Countable S := Sc.to_subtype
  set Bd : Set ℝ := ⋃ s : S, Q s with hBd
  have Bm : MeasurableSet Bd := MeasurableSet.iUnion fun s => Qm _
  have disj : Pairwise (Function.onFun Disjoint fun s : S => Q s) := by
    intro s s' h
    refine Set.disjoint_left.2 fun q h1 h2 => h (Subtype.ext ?_)
    exact h1.2.2.1.symm.trans h2.2.2.1
  have out : ∀ q ∈ Ioo (0:ℝ) 1, q ∉ Bd →
      q/x ≤ rs v z (T q) ∧ gam v k z (T q) / k ≤ φ q := by
    intro q qI hq
    have r : q/x ≤ rs v z (T q) := by
      by_contra c
      have c' := not_le.1 c
      set s := rs v z (T q) with hs
      have e := (hv.rs_eq hz (TI q qI) ⟨c'.le, Tx q qI⟩).1
      have mem : q ∈ Q s := ⟨qI, c', e, rfl⟩
      exact hq (mem_iUnion.2 ⟨⟨s, ⟨q, mem⟩⟩, mem⟩)
    refine ⟨r, ?_⟩
    have rp := (hv.rs_pos hz (TI q qI)).1
    have : q^k / rs v z (T q) ≤ x * q^(k-1) := by
      rw [div_le_iff₀ rp]
      have e : q^k = q^(k-1) * q := by rw [← pow_succ, Nat.sub_add_cancel hk]
      rw [e]
      have := (div_le_iff₀ hx).1 r
      have q0 : 0 ≤ q^(k-1) := pow_nonneg qI.1.le _
      nlinarith [mul_le_mul_of_nonneg_left this q0]
    simp only [hφ, hh, Rm_eq (TI q qI)]
    linarith
  have compl : ∀ᵐ q ∂(𝕌).restrict Bdᶜ, 0 ≤ φ q := by
    rw [ae_restrict_iff' Bm.compl]
    refine (ae_restrict_mem measurableSet_Ioo).mono fun q qI hq => ?_
    exact (div_nonneg (hv.gam_facts hk hz (TI q qI)).1 k0.le).trans (out q qI hq).2
  have tot : ∫ q, φ q ∂𝕌 = (∑' s : S, ∫ q in Q s, φ q ∂𝕌) + ∫ q in Bdᶜ, φ q ∂𝕌 := by
    rw [← integral_add_compl Bm φi, hBd,
      integral_iUnion (fun s : S => Qm _) disj φi.integrableOn]
  have sum : Summable (fun s : S => ∫ q in Q s, φ q ∂𝕌) :=
    (hasSum_integral_iUnion (fun s : S => Qm _) disj φi.integrableOn).summable
  have nn1 : ∀ s : S, 0 ≤ ∫ q in Q s, φ q ∂𝕌 := fun s => (Qpos s s.2).le
  have n2 : 0 ≤ ∫ q in Bdᶜ, φ q ∂𝕌 := integral_nonneg_of_ae compl
  have n1 : 0 ≤ ∑' s : S, ∫ q in Q s, φ q ∂𝕌 := tsum_nonneg nn1
  refine ⟨by linarith, fun eq => ?_⟩
  have z0 : ∫ q, φ q ∂𝕌 = 0 := by rw [dif, eq, sub_self]
  have Se : ∀ s : S, False := by
    intro s
    have : ∫ q in Q s, φ q ∂𝕌 ≤ ∑' s : S, ∫ q in Q s, φ q ∂𝕌 := sum.le_tsum s fun j _ => nn1 j
    have := Qpos s s.2
    linarith
  have Bde : Bd = ∅ := by
    rw [hBd]; exact iUnion_eq_empty.2 fun s => (Se s).elim
  have φ0 : ∫ q, φ q ∂𝕌 = 0 := z0
  have nn : ∀ᵐ q ∂𝕌, 0 ≤ φ q := by
    have := compl
    rwa [Bde, compl_empty, Measure.restrict_univ] at this
  have ae0 := (integral_eq_zero_iff_of_nonneg_ae nn φi).1 φ0
  filter_upwards [ae0, ae_restrict_mem measurableSet_Ioo] with q h0 qI
  have h0' : φ q = 0 := h0
  have o := out q qI (by rw [Bde]; exact notMem_empty q)
  have g := hv.gam_facts hk hz (TI q qI)
  have D0 : gam v k z (T q) = 0 := by
    have h1 : gam v k z (T q) / k ≤ 0 := h0' ▸ o.2
    have h2 := (div_le_iff₀ k0).1 h1
    rw [zero_mul] at h2
    exact le_antisymm h2 g.1
  have rT := g.2.1 D0
  have rp := (hv.rs_pos hz (TI q qI)).1
  have e : x * q^(k-1) = q^k / rs v z (T q) := by
    have := h0'
    simp only [hφ, hh, Rm_eq (TI q qI), D0, zero_div, sub_zero] at this
    linarith
  rw [rT] at e
  have t0 : T q ≠ 0 := (TI q qI).1.ne'
  have e1 : q^k = q^(k-1) * q := by rw [← pow_succ, Nat.sub_add_cancel hk]
  rw [eq_div_iff t0, e1] at e
  have q0 : q^(k-1) ≠ 0 := pow_ne_zero _ qI.1.ne'
  have : x * T q = q := mul_left_cancel₀ q0 (by linear_combination e)
  rw [eq_div_iff hx.ne', mul_comm]; exact this

end JC
end B77B
end
end LemmaP

/-! Auxiliary part. -/

section IneqP
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace B77B
namespace JC

variable {v : ℝ → ℝ} {a : ℝ} (hv : JC v a) {k : ℕ} (hk : 1 ≤ k) {z : ℝ}

local notation "𝕌" => (volume.restrict (Set.Ioo (0:ℝ) 1))

/-- Quantile function of the distribution with density `c / ∫ c` on `(0,1)`. -/
lemma quantile {c : ℝ → ℝ} (cm : Measurable c) (c0 : ∀ t, 0 ≤ c t) (c1 : ∀ t, c t ≤ 1)
    {m : ℝ} (hm : m = ∫ t, c t ∂𝕌) (m0 : 0 < m) :
    ∃ T : ℝ → ℝ, Measurable T ∧ MonotoneOn T (Ioo 0 1) ∧ (∀ q ∈ Ioo (0:ℝ) 1, T q ∈ Ioo (0:ℝ) 1)
      ∧ (∀ q ∈ Ioo (0:ℝ) 1, q * m ≤ T q)
      ∧ (𝕌).map T = (𝕌).withDensity (fun t => ENNReal.ofReal (c t / m)) := by
  have ci : ∀ s t : ℝ, IntervalIntegrable c volume s t := fun s t => by
    refine (intervalIntegrable_const (c := (1:ℝ))).mono_fun cm.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    show ‖c x‖ ≤ ‖(1:ℝ)‖
    rw [Real.norm_eq_abs, abs_of_nonneg (c0 x), norm_one]; exact c1 x
  set Φ : ℝ → ℝ := fun t => (∫ r in (0:ℝ)..t, c r) / m with hΦ
  have Φc : Continuous Φ := (intervalIntegral.continuous_primitive ci 0).div_const _
  have Φ0 : Φ 0 = 0 := by simp [hΦ]
  have Φ1 : Φ 1 = 1 := by
    simp only [hΦ]
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, ← hm,
      div_self m0.ne']
  have Φdiff : ∀ s t, s ≤ t → 0 ≤ Φ t - Φ s ∧ Φ t - Φ s ≤ (t - s)/m := by
    intro s t h
    have e : Φ t - Φ s = (∫ r in s..t, c r) / m := by
      simp only [hΦ]
      rw [← sub_div, intervalIntegral.integral_interval_sub_left (ci _ _) (ci _ _)]
    rw [e]
    refine ⟨div_nonneg (intervalIntegral.integral_nonneg h fun x _ => c0 x) m0.le,
      div_le_div_of_nonneg_right ?_ m0.le⟩
    refine (intervalIntegral.integral_mono_on h (ci _ _) intervalIntegrable_const
      fun x _ => c1 x).trans_eq ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
  have Φmono : Monotone Φ := fun s t h => sub_nonneg.1 (Φdiff s t h).1
  set E : ℝ → Set ℝ := fun q => {t | t ∈ Icc (0:ℝ) 1 ∧ q ≤ Φ t} with hE
  have Ec : ∀ q, IsClosed (E q) := fun q => isClosed_Icc.inter (isClosed_le continuous_const Φc)
  have Eb : ∀ q, BddBelow (E q) := fun q => ⟨0, fun t ht => ht.1.1⟩
  have Ene : ∀ q ∈ Ioo (0:ℝ) 1, (E q).Nonempty := fun q hq =>
    ⟨1, ⟨zero_le_one, le_rfl⟩, show q ≤ Φ 1 by rw [Φ1]; exact hq.2.le⟩
  set T0 : ℝ → ℝ := fun q => sInf (E q) with hT0
  have mem : ∀ q ∈ Ioo (0:ℝ) 1, T0 q ∈ E q := fun q hq => (Ec q).csInf_mem (Ene q hq) (Eb q)
  have gal : ∀ q ∈ Ioo (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, (T0 q ≤ t ↔ q ≤ Φ t) := by
    intro q hq t ht
    exact ⟨fun h => (mem q hq).2.trans (Φmono h), fun h => csInf_le (Eb q) ⟨ht, h⟩⟩
  have TI : ∀ q ∈ Ioo (0:ℝ) 1, T0 q ∈ Ioo (0:ℝ) 1 := by
    intro q hq
    have h := mem q hq
    refine ⟨h.1.1.lt_of_ne fun e => ?_, ?_⟩
    · have := h.2; rw [← e, Φ0] at this; exact absurd this (not_le.2 hq.1)
    · have : q ∈ Ioo (Φ 0) (Φ 1) := by rw [Φ0, Φ1]; exact hq
      obtain ⟨t, ht, e⟩ := intermediate_value_Ioo zero_le_one Φc.continuousOn this
      exact ((gal q hq t ⟨ht.1.le, ht.2.le⟩).2 e.ge).trans_lt ht.2
  have Tmono : MonotoneOn T0 (Ioo 0 1) := fun p hp q hq h =>
    (gal p hp _ (mem q hq).1).2 (h.trans (mem q hq).2)
  have Tx : ∀ q ∈ Ioo (0:ℝ) 1, q * m ≤ T0 q := by
    intro q hq
    have h := (Φdiff 0 (T0 q) (mem q hq).1.1).2
    rw [Φ0, sub_zero, sub_zero, le_div_iff₀ m0] at h
    exact (mul_le_mul_of_nonneg_right (mem q hq).2 m0.le).trans h
  set T : ℝ → ℝ := (Ioo (0:ℝ) 1).indicator T0 with hT
  have eq : ∀ q ∈ Ioo (0:ℝ) 1, T q = T0 q := fun q hq => indicator_of_mem hq _
  have Tm : Measurable T := meas_on Tmono
  refine ⟨T, Tm, fun p hp q hq h => by rw [eq p hp, eq q hq]; exact Tmono hp hq h,
    fun q hq => eq q hq ▸ TI q hq, fun q hq => eq q hq ▸ Tx q hq, ?_⟩
  have dI : Integrable (fun t => c t / m) 𝕌 := by
    refine Integrable.of_bound (cm.div_const _).aestronglyMeasurable (1/m) (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (c0 t) m0.le)]
    exact div_le_div_of_nonneg_right (c1 t) m0.le
  have dnn : ∀ t, 0 ≤ c t / m := fun t => div_nonneg (c0 t) m0.le
  have : IsFiniteMeasure ((𝕌).withDensity (fun t => ENNReal.ofReal (c t / m))) :=
    isFiniteMeasure_withDensity_ofReal dI.hasFiniteIntegral
  -- both sides are the distribution function `Φ`, clamped to `[0,1]`
  refine Measure.ext_of_Iic _ _ fun t => ?_
  rw [Measure.map_apply Tm measurableSet_Iic, withDensity_apply _ measurableSet_Iic,
    ← ofReal_integral_eq_lintegral_ofReal dI.restrict (ae_of_all _ dnn),
    Measure.restrict_restrict measurableSet_Iic,
    Measure.restrict_apply (Tm measurableSet_Iic)]
  set s : ℝ := max 0 (min t 1) with hs
  have sI : s ∈ Icc (0:ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have set2 : Iic t ∩ Ioo (0:ℝ) 1 =ᵐ[volume] Ioc 0 s := by
    have h1 : Iic t ∩ Ioo (0:ℝ) 1 ⊆ Ioc 0 s := fun r hr =>
      ⟨hr.2.1, le_max_of_le_right (le_min hr.1 hr.2.2.le)⟩
    refine ae_eq_set.2 ⟨by rw [sdiff_eq_empty.2 h1, measure_empty], ?_⟩
    refine measure_mono_null (fun r hr => ?_) (measure_singleton (1:ℝ))
    have r0 : 0 < r := hr.1.1
    have rs : r ≤ min t 1 := by
      rcases le_max_iff.1 hr.1.2 with h | h
      · exact absurd h (not_le.2 r0)
      · exact h
    rcases (rs.trans (min_le_right _ _)).lt_or_eq with h | h
    · exact absurd ⟨rs.trans (min_le_left _ _), r0, h⟩ hr.2
    · exact h
  have rhs : ∫ r in Iic t ∩ Ioo 0 1, c r / m = Φ s := by
    rw [setIntegral_congr_set set2, integral_div]
    simp only [hΦ]
    rw [intervalIntegral.integral_of_le sI.1]
  have Φs : Φ s ∈ Icc (0:ℝ) 1 := ⟨Φ0 ▸ Φmono sI.1, Φ1 ▸ Φmono sI.2⟩
  have lhs : volume (T ⁻¹' Iic t ∩ Ioo 0 1) = volume (Ioc (0:ℝ) (Φ s)) := by
    refine measure_congr (ae_eq_set.2 ⟨?_, ?_⟩)
    · refine measure_mono_null (fun q hq => ?_) (measure_empty (μ := volume))
      obtain ⟨⟨h1, qI⟩, h2⟩ := hq
      refine h2 ⟨qI.1, ?_⟩
      have h1' : T0 q ≤ t := eq q qI ▸ h1
      have t0 : 0 < t := (TI q qI).1.trans_le h1'
      have le : T0 q ≤ s := le_max_of_le_right (le_min h1' (TI q qI).2.le)
      exact (gal q qI s sI).1 le
    · refine measure_mono_null (fun q hq => ?_) (measure_singleton (1:ℝ))
      obtain ⟨⟨q0, qs⟩, h2⟩ := hq
      rcases (qs.trans Φs.2).lt_or_eq with h | h
      · have qI : q ∈ Ioo (0:ℝ) 1 := ⟨q0, h⟩
        refine absurd ⟨?_, qI⟩ h2
        have le := (gal q qI s sI).2 qs
        show T q ≤ t
        rw [eq q qI]
        have s0 : 0 < s := (TI q qI).1.trans_le le
        have st : s ≤ t := by
          rcases le_max_iff.1 (le_refl s) with h' | h'
          · exact absurd h' (not_le.2 s0)
          · exact h'.trans (min_le_left _ _)
        exact le.trans st
      · exact h
  rw [lhs, rhs, Real.volume_Ioc, sub_zero]

lemma pi_dens {n : ℕ} {f : Fin n → ℝ → ℝ≥0∞} (fm : ∀ i, Measurable (f i))
    [∀ i, IsFiniteMeasure ((𝕌).withDensity (f i))] :
    (Measure.pi fun _ : Fin n => 𝕌).withDensity (fun t => ∏ i, f i (t i))
      = Measure.pi fun i => (𝕌).withDensity (f i) := by
  symm
  refine Measure.pi_eq (μ := fun i => (𝕌).withDensity (f i)) fun s hs => ?_
  have gm : ∀ i, Measurable ((s i).indicator (f i)) := fun i => (fm i).indicator (hs i)
  have e : ∀ t : Fin n → ℝ, (univ.pi s).indicator (fun t => ∏ i, f i (t i)) t
      = ∏ i, (s i).indicator (f i) (t i) := by
    intro t
    by_cases h : t ∈ univ.pi s
    · rw [indicator_of_mem h]
      exact Finset.prod_congr rfl fun i _ => (indicator_of_mem (h i (mem_univ i)) _).symm
    · rw [indicator_of_notMem h]
      obtain ⟨i, hi⟩ : ∃ i, t i ∉ s i := by
        by_contra c; push Not at c; exact h fun i _ => c i
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator
    (MeasurableSet.univ_pi hs), lintegral_congr e]
  have I := ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin n => 𝕌) (X := fun i => (s i).indicator (f i))
    fun i => (gm i).aemeasurable
  rw [ProbabilityTheory.lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ I
    fun i => (gm i).comp (measurable_pi_apply i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [withDensity_apply _ (hs i), ← lintegral_indicator (hs i)]
  exact (measurePreserving_eval (fun _ : Fin n => 𝕌) i).lintegral_comp (gm i)

/-- A down-closed set of `(0,1)` with measure `e`: its `N`-th power is `∫ N q^(N-1)` over it. -/
lemma down_pow {E : Set ℝ} (k : ℕ) (sub : E ⊆ Ioo (0:ℝ) 1)
    (down : ∀ q ∈ E, ∀ p ∈ Ioo (0:ℝ) 1, p ≤ q → p ∈ E) :
    (𝕌 E)^(k+1) = ∫⁻ q in E, ENNReal.ofReal ((k+1) * q^k) ∂𝕌 := by
  have res : (𝕌).restrict E = volume.restrict E := by
    have Em : MeasurableSet E := by
      refine Set.OrdConnected.measurableSet ⟨fun p hp q hq w hw => ?_⟩
      exact down q hq w ⟨(sub hp).1.trans_le hw.1, hw.2.trans_lt (sub hq).2⟩ hw.2
    rw [Measure.restrict_restrict Em, inter_eq_left.2 sub]
  have UE : 𝕌 E = volume E := by
    have := congrArg (fun μ : Measure ℝ => μ univ) res
    simpa only [Measure.restrict_apply_univ] using this
  rcases E.eq_empty_or_nonempty with h | h
  · simp [h]
  have bdd : BddAbove E := ⟨1, fun q hq => (sub hq).2.le⟩
  set e := sSup E with he
  obtain ⟨q0, hq0⟩ := h
  have e0 : 0 < e := (sub hq0).1.trans_le (le_csSup bdd hq0)
  have e1 : e ≤ 1 := csSup_le ⟨q0, hq0⟩ fun q hq => (sub hq).2.le
  have s1 : Ioo 0 e ⊆ E := by
    intro q hq
    obtain ⟨p, hp, qp⟩ := exists_lt_of_lt_csSup ⟨q0, hq0⟩ hq.2
    exact down p hp q ⟨hq.1, hq.2.trans_le e1⟩ qp.le
  have ae : E =ᵐ[volume] Ioc 0 e := by
    have s2 : E ⊆ Ioc 0 e := fun q hq => ⟨(sub hq).1, le_csSup bdd hq⟩
    refine ae_eq_set.2 ⟨by rw [sdiff_eq_empty.2 s2, measure_empty], ?_⟩
    refine measure_mono_null (fun q hq => ?_) (measure_singleton e)
    rcases hq.1.2.lt_or_eq with h | h
    · exact absurd (s1 ⟨hq.1.1, h⟩) hq.2
    · exact h
  rw [UE, res, measure_congr ae, Real.volume_Ioc, sub_zero,
    setLIntegral_congr ae, ← ofReal_integral_eq_lintegral_ofReal,
    ← intervalIntegral.integral_of_le e0.le, intervalIntegral.integral_const_mul, integral_pow,
    zero_pow (Nat.succ_ne_zero k), sub_zero, mul_div_cancel₀, ENNReal.ofReal_pow e0.le]
  · positivity
  · exact (by fun_prop : Continuous fun q : ℝ => ((k:ℝ)+1) * q^k).integrableOn_Ioc
  · refine (ae_restrict_mem measurableSet_Ioc).mono fun q hq => ?_
    have := hq.1
    positivity

lemma amgm {n : ℕ} (a : Fin (n+1) → ℝ) (a0 : ∀ i, 0 ≤ a i) :
    ∏ i, a i ≤ ∑ i, (1/((n:ℝ)+1)) * a i^(n+1) ∧
      (∏ i, a i = ∑ i, (1/((n:ℝ)+1)) * a i^(n+1) → ∀ i j, a i = a j) := by
  have w0 : ∀ i ∈ (Finset.univ : Finset (Fin (n+1))), (0:ℝ) < 1/((n:ℝ)+1) := fun _ _ => by
    positivity
  have w1 : ∑ _i : Fin (n+1), 1/((n:ℝ)+1) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; field_simp
  have z0 : ∀ i ∈ (Finset.univ : Finset (Fin (n+1))), 0 ≤ a i^(n+1) := fun i _ =>
    pow_nonneg (a0 i) _
  have e : ∀ i, (a i^(n+1))^(1/((n:ℝ)+1)) = a i := fun i => by
    rw [one_div, show ((n:ℝ)+1) = ((n+1 : ℕ):ℝ) by push_cast; ring,
      Real.pow_rpow_inv_natCast (a0 i) (Nat.succ_ne_zero n)]
  have P : ∏ i, (a i^(n+1))^(1/((n:ℝ)+1)) = ∏ i, a i := Finset.prod_congr rfl fun i _ => e i
  constructor
  · rw [← P]
    exact Real.geom_mean_le_arith_mean_weighted _ _ _ (fun i h => (w0 i h).le) w1 z0
  · intro h i j
    rw [← P] at h
    have := (Real.geom_mean_eq_arith_mean_weighted_iff' _ _ _ w0 w1 z0).1 h
    have h' := (this i (Finset.mem_univ i)).trans (this j (Finset.mem_univ j)).symm
    exact (pow_left_inj₀ (a0 i) (a0 j) (Nat.succ_ne_zero n)).1 h'

/-- The largest type. -/
def tmax {k : ℕ} (t : Fin (k+1) → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty t

lemma tmax_meas {k : ℕ} : Measurable (tmax (k := k)) := by
  have := Finset.measurable_sup' (s := (Finset.univ : Finset (Fin (k+1)))) Finset.univ_nonempty
    (f := fun j (t : Fin (k+1) → ℝ) => t j) (fun j _ => measurable_pi_apply j)
  convert this using 1
  funext t; rw [Finset.sup'_apply]; rfl

/-- `kappa`. -/
def kap (v : ℝ → ℝ) (k : ℕ) (z : ℝ) (t : Fin (k+1) → ℝ) : ℝ :=
  rho v k z (tmax t) - ∑ i, gam v k z (t i)

include hv hk in
/-- Auxiliary part. -/
theorem ineqP (hz : a < z) (c : Fin (k+1) → ℝ → ℝ) (cm : ∀ i, Measurable (c i))
    (c0 : ∀ i t, 0 ≤ c i t) (c1 : ∀ i t, c i t ≤ 1) (m : Fin (k+1) → ℝ)
    (hm : ∀ i, m i = ∫ t, c i t ∂𝕌) :
    Integrable (fun t => (∏ i, c i (t i)) * kap v k z t) (Measure.pi fun _ => 𝕌) ∧
      ∫ t, (∏ i, c i (t i)) * kap v k z t ∂(Measure.pi fun _ => 𝕌)
        ≤ ∑ i, ∏ j ∈ Finset.univ.erase i, m j ∧
      (∫ t, (∏ i, c i (t i)) * kap v k z t ∂(Measure.pi fun _ => 𝕌)
          = ∑ i, ∏ j ∈ Finset.univ.erase i, m j →
        (∃ i j, i ≠ j ∧ m i = 0 ∧ m j = 0) ∨
          (∃ m0, ∀ i, m i = m0 ∧ ∀ᵐ t ∂𝕌, c i t = if t < m0 then 1 else 0)) := by
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  have mnn : ∀ i, 0 ≤ m i := fun i => hm i ▸ integral_nonneg (c0 i)
  set P := Measure.pi fun _ : Fin (k+1) => 𝕌 with hP
  have RHSnn : 0 ≤ ∑ i, ∏ j ∈ Finset.univ.erase i, m j :=
    Finset.sum_nonneg fun i _ => Finset.prod_nonneg fun j _ => mnn j
  by_cases hz0 : ∃ j, m j = 0
  · obtain ⟨j, hj⟩ := hz0
    have cj : ∀ᵐ t ∂𝕌, c j t = 0 := by
      have i : Integrable (c j) 𝕌 := Integrable.of_bound (cm j).aestronglyMeasurable 1
        (ae_of_all _ fun t => by rw [Real.norm_eq_abs, abs_of_nonneg (c0 j t)]; exact c1 j t)
      exact (integral_eq_zero_iff_of_nonneg (c0 j) i).1 (hm j ▸ hj)
    have z0 : (fun t => (∏ i, c i (t i)) * kap v k z t) =ᵐ[P] fun _ => 0 := by
      have := (measurePreserving_eval (fun _ : Fin (k+1) => 𝕌) j).quasiMeasurePreserving.ae cj
      filter_upwards [this] with t ht
      rw [Finset.prod_eq_zero (Finset.mem_univ j) ht, zero_mul]
    have I0 : ∫ t, (∏ i, c i (t i)) * kap v k z t ∂P = 0 := by
      rw [integral_congr_ae z0, integral_zero]
    refine ⟨(integrable_zero _ _ _).congr z0.symm, I0 ▸ RHSnn, fun eq => Or.inl ?_⟩
    rw [I0] at eq
    have each := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      Finset.prod_nonneg fun j _ => mnn j).1 eq.symm
    obtain ⟨i, hi, mi⟩ := Finset.prod_eq_zero_iff.1 (each j (Finset.mem_univ j))
    exact ⟨i, j, Finset.ne_of_mem_erase hi, mi, hj⟩
  push Not at hz0
  have mpos : ∀ i, 0 < m i := fun i => (mnn i).lt_of_ne (hz0 i).symm
  choose T Tm Tmono TI Tx Tlaw using fun i => quantile (cm i) (c0 i) (c1 i) (hm i) (mpos i)
  have Tx' : ∀ i, ∀ q ∈ Ioo (0:ℝ) 1, q / (1/m i) ≤ T i q := fun i q hq => by
    rw [div_div_eq_mul_div, div_one]; exact Tx i q hq
  have L1 := fun i => hv.lemma_one hk hz (one_div_pos.2 (mpos i)) (Tm i) (Tmono i) (TI i) (Tx' i)
  obtain ⟨u, hu, bu⟩ := hv.bet_le_low hk hz
  obtain ⟨C, C0, hC⟩ := hv.gam_bdd hk hz
  -- the change of variables
  have dfin : ∀ i, IsFiniteMeasure ((𝕌).withDensity (fun t => ENNReal.ofReal (c i t / m i))) := by
    intro i; rw [← Tlaw i]; infer_instance
  set d : (Fin (k+1) → ℝ) → ℝ≥0∞ := fun t => ∏ i, ENNReal.ofReal (c i (t i) / m i) with hd
  have dm : Measurable d := Finset.measurable_prod _ fun i _ =>
    (((cm i).comp (measurable_pi_apply i)).div_const _).ennreal_ofReal
  have CV : ∀ F : (Fin (k+1) → ℝ) → ℝ≥0∞, Measurable F →
      ∫⁻ t, d t * F t ∂P = ∫⁻ q, F (fun j => T j (q j)) ∂P := by
    intro F Fm
    have e : P.withDensity d = P.map (fun q j => T j (q j)) := by
      have := dfin
      rw [hd, pi_dens (f := fun i t => ENNReal.ofReal (c i t / m i))
        (fun i => ((cm i).div_const _).ennreal_ofReal)]
      have : ∀ i, SigmaFinite ((𝕌).map (T i)) := fun i => by infer_instance
      rw [hP, Measure.pi_map_pi fun i => (Tm i).aemeasurable]
      congr 1; funext i; exact (Tlaw i).symm
    have := lintegral_withDensity_eq_lintegral_mul P dm Fm
    simp only [Pi.mul_apply] at this
    rw [← this, e]
    exact lintegral_map Fm (measurable_pi_iff.2 fun j => (Tm j).comp (measurable_pi_apply j))
  have box : ∀ᵐ q ∂P, ∀ j, q j ∈ Ioo (0:ℝ) 1 := by
    refine ae_all_iff.2 fun j => ?_
    exact (measurePreserving_eval (fun _ : Fin (k+1) => 𝕌) j).quasiMeasurePreserving.ae
      (ae_restrict_mem measurableSet_Ioo)
  -- `rho` on `(0,1)`
  have rpos : ∀ t ∈ Ioo (0:ℝ) 1, 0 < rho v k z t := fun t ht => by
    unfold rho; rw [Rm_eq ht]; exact div_pos k0 (hv.rs_pos hz ht).1
  have ranti : ∀ s ∈ Ioo (0:ℝ) 1, ∀ t ∈ Ioo (0:ℝ) 1, s ≤ t → rho v k z t ≤ rho v k z s := by
    intro s hs t ht h
    unfold rho; rw [Rm_eq hs, Rm_eq ht]
    exact div_le_div_of_nonneg_left k0.le (hv.rs_pos hz hs).1 (hv.rs_mono_t hz hs ht h)
  have rm : Measurable (rho v k z) := measurable_const.div (hv.Rm_meas hz)
  -- integrability of `q^k rho (T q)`
  have gmT : ∀ i, Measurable (fun q => (Ioo (0:ℝ) 1).indicator (gam v k z) (T i q)) := fun i =>
    (hv.gam_meas hk hz).comp (Tm i)
  have gi : ∀ i, Integrable (fun q => gam v k z (T i q)) 𝕌 := by
    intro i
    refine Integrable.of_bound ((gmT i).aemeasurable.congr
      ((ae_restrict_mem measurableSet_Ioo).mono fun q hq =>
        indicator_of_mem (TI i q hq) _)).aestronglyMeasurable C
      ((ae_restrict_mem measurableSet_Ioo).mono fun q hq => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hv.gam_facts hk hz (TI i q hq)).1]
    exact hC _ (TI i q hq)
  set W : Fin (k+1) → ℝ → ℝ := fun i q => q^k * rho v k z (T i q) with hW
  have We : ∀ i q, W i q = (k:ℝ) * hh v k z q (T i q) + gam v k z (T i q) := by
    intro i q
    simp only [hW, hh, rho]
    have := k0.ne'
    field_simp
    ring
  have Wi : ∀ i, Integrable (W i) 𝕌 := fun i =>
    (((L1 i).1.const_mul (k:ℝ)).add (gi i)).congr (ae_of_all _ fun q => (We i q).symm)
  have Wnn : ∀ i, 0 ≤ᵐ[𝕌] W i := fun i => (ae_restrict_mem measurableSet_Ioo).mono
    fun q hq => mul_nonneg (pow_nonneg hq.1.le _) (rpos _ (TI i q hq)).le
  -- the layers
  set E : Fin (k+1) → ℝ → Set ℝ := fun i y => {q | q ∈ Ioo (0:ℝ) 1 ∧ y < rho v k z (T i q)}
    with hE
  have Em : ∀ i y, MeasurableSet (E i y) := fun i y =>
    measurableSet_Ioo.inter (measurableSet_lt measurable_const (rm.comp (Tm i)))
  set l : Fin (k+1) → ℝ → ℝ≥0∞ := fun i y => 𝕌 (E i y) with hl
  have lfin : ∀ i y, l i y ≠ ∞ := fun i y => measure_ne_top _ _
  have lm : ∀ i, Measurable (l i) := fun i =>
    (show Antitone (l i) from fun y y' h => measure_mono fun q hq => ⟨hq.1, h.trans_lt hq.2⟩).measurable
  set L : ℝ≥0∞ := ∫⁻ t, d t * ENNReal.ofReal (rho v k z (tmax t)) ∂P with hL
  have layer : L = ∫⁻ y in Ioi (0:ℝ), ∏ i, l i y := by
    rw [hL, CV (fun t => ENNReal.ofReal (rho v k z (tmax t)))
      ((rm.comp tmax_meas).ennreal_ofReal)]
    have nn : 0 ≤ᵐ[P] fun q => rho v k z (tmax fun j => T j (q j)) := by
      filter_upwards [box] with q hq
      obtain ⟨j, _, e⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j => T j (q j))
      unfold tmax; rw [e]; exact (rpos _ (TI j _ (hq j))).le
    have me : AEMeasurable (fun q => rho v k z (tmax fun j => T j (q j))) P :=
      (rm.comp (tmax_meas.comp (measurable_pi_iff.2 fun j =>
        (Tm j).comp (measurable_pi_apply j)))).aemeasurable
    rw [lintegral_eq_lintegral_meas_lt P nn me]
    refine setLIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
    have : {q | y < rho v k z (tmax fun j => T j (q j))} =ᵐ[P] univ.pi fun i => E i y := by
      refine Filter.eventuallyEq_set.2 ?_
      filter_upwards [box] with q hq
      obtain ⟨j, _, e⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j => T j (q j))
      have e' : tmax (fun j => T j (q j)) = T j (q j) := e
      simp only [mem_setOf_eq, mem_univ_pi, hE]
      constructor
      · intro h i
        refine ⟨hq i, h.trans_le ?_⟩
        refine ranti _ (TI i _ (hq i)) _ (e' ▸ TI j _ (hq j)) ?_
        exact Finset.le_sup' (fun j => T j (q j)) (Finset.mem_univ i)
      · intro h; rw [e']; exact (h j).2
    rw [measure_congr this, hP, Measure.pi_pi]
  have power : ∀ i y, l i y^(k+1) = ∫⁻ q in E i y, ENNReal.ofReal ((k+1) * q^k) ∂𝕌 := by
    intro i y
    refine down_pow k (fun q hq => hq.1) fun q hq p hp h => ⟨hp, hq.2.trans_le ?_⟩
    exact ranti _ (TI i p hp) _ (TI i q hq.1) (Tmono i hp hq.1 h)
  have sumW : ∫⁻ y in Ioi (0:ℝ), ∑ i, ENNReal.ofReal (1/((k:ℝ)+1)) * l i y^(k+1)
      = ∑ i, ENNReal.ofReal (∫ q, W i q ∂𝕌) := by
    rw [lintegral_finsetSum _ fun i _ => ((lm i).pow_const _).const_mul _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [lintegral_const_mul _ ((lm i).pow_const _), ofReal_integral_eq_lintegral_ofReal (Wi i) (Wnn i)]
    have F : Measurable (fun p : ℝ × ℝ => {p : ℝ × ℝ | p.1 < rho v k z (T i p.2)}.indicator
        (fun p => ENNReal.ofReal ((k+1) * p.2^k)) p) := by
      refine Measurable.indicator ?_ (measurableSet_lt measurable_fst
        (rm.comp ((Tm i).comp measurable_snd)))
      exact ((measurable_snd.pow_const _).const_mul _).ennreal_ofReal
    have e1 : ∀ y, l i y^(k+1) = ∫⁻ q, {p : ℝ × ℝ | p.1 < rho v k z (T i p.2)}.indicator
        (fun p => ENNReal.ofReal ((k+1) * p.2^k)) (y, q) ∂𝕌 := by
      intro y
      rw [power, ← lintegral_indicator (Em i y)]
      refine lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun q hq => ?_)
      beta_reduce
      by_cases h : y < rho v k z (T i q)
      · rw [indicator_of_mem (show q ∈ E i y from ⟨hq, h⟩), indicator_of_mem
          (show (y, q) ∈ {p : ℝ × ℝ | p.1 < rho v k z (T i p.2)} from h)]
      · rw [indicator_of_notMem (show q ∉ E i y from fun c => h c.2), indicator_of_notMem
          (show (y, q) ∉ {p : ℝ × ℝ | p.1 < rho v k z (T i p.2)} from h)]
    simp only [e1]
    have F' : AEMeasurable (Function.uncurry fun y q => {p : ℝ × ℝ | p.1 < rho v k z (T i p.2)}.indicator
        (fun p => ENNReal.ofReal ((k+1) * p.2^k)) (y, q)) ((volume.restrict (Ioi (0:ℝ))).prod 𝕌) :=
      F.aemeasurable
    rw [lintegral_lintegral_swap F', ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun q hq => ?_)
    have r0 := rpos _ (TI i q hq)
    have inner : ∫⁻ y in Ioi (0:ℝ), {p : ℝ × ℝ | p.1 < rho v k z (T i p.2)}.indicator
        (fun p => ENNReal.ofReal ((k+1) * p.2^k)) (y, q)
        = ENNReal.ofReal ((k+1) * q^k) * ENNReal.ofReal (rho v k z (T i q)) := by
      have e : ∀ y, {p : ℝ × ℝ | p.1 < rho v k z (T i p.2)}.indicator
          (fun p => ENNReal.ofReal ((k+1) * p.2^k)) (y, q)
          = (Iio (rho v k z (T i q))).indicator
              (fun _ => ENNReal.ofReal ((k+1) * q^k)) y := by
        intro y
        have mem : (y, q) ∈ {p : ℝ × ℝ | p.1 < rho v k z (T i p.2)}
            ↔ y ∈ Iio (rho v k z (T i q)) := Iff.rfl
        by_cases h : y ∈ Iio (rho v k z (T i q))
        · exact (indicator_of_mem (mem.2 h) _).trans
            (indicator_of_mem h (fun _ => ENNReal.ofReal ((k+1) * q^k))).symm
        · exact (indicator_of_notMem (mt mem.1 h) _).trans
            (indicator_of_notMem h (fun _ => ENNReal.ofReal ((k+1) * q^k))).symm
      rw [lintegral_congr e]
      rw [lintegral_indicator_const measurableSet_Iio,
        Measure.restrict_apply measurableSet_Iio]
      have : Iio (rho v k z (T i q)) ∩ Ioi 0 = Ioo 0 (rho v k z (T i q)) := by
        rw [inter_comm]; rfl
      rw [this, Real.volume_Ioo, sub_zero]
    have q0 := hq.1
    beta_reduce
    rw [inner, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp only [hW]
    have : (k:ℝ)+1 ≠ 0 := by positivity
    field_simp
  have pt : ∀ y, ∏ i, l i y ≤ ∑ i, ENNReal.ofReal (1/((k:ℝ)+1)) * l i y^(k+1) ∧
      (∏ i, l i y = ∑ i, ENNReal.ofReal (1/((k:ℝ)+1)) * l i y^(k+1) →
        ∀ i j, (l i y).toReal = (l j y).toReal) := by
    intro y
    set b : Fin (k+1) → ℝ := fun i => (l i y).toReal with hb
    have b0 : ∀ i, 0 ≤ b i := fun i => ENNReal.toReal_nonneg
    have eb : ∀ i, l i y = ENNReal.ofReal (b i) := fun i => (ENNReal.ofReal_toReal (lfin i y)).symm
    have h1 : ∏ i, l i y = ENNReal.ofReal (∏ i, b i) := by
      rw [ENNReal.ofReal_prod_of_nonneg fun i _ => b0 i]
      exact Finset.prod_congr rfl fun i _ => eb i
    have h2 : ∑ i, ENNReal.ofReal (1/((k:ℝ)+1)) * l i y^(k+1)
        = ENNReal.ofReal (∑ i, (1/((k:ℝ)+1)) * b i^(k+1)) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (by positivity) (pow_nonneg (b0 i) _)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (b0 i), ← eb]
    have s0 : 0 ≤ ∑ i, (1/((k:ℝ)+1)) * b i^(k+1) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (pow_nonneg (b0 i) _)
    have A := amgm b b0
    rw [h1, h2]
    refine ⟨ENNReal.ofReal_le_ofReal A.1, fun e => A.2 ?_⟩
    exact (ENNReal.ofReal_eq_ofReal_iff (Finset.prod_nonneg fun i _ => b0 i) s0).1 e
  have Lle : L ≤ ∑ i, ENNReal.ofReal (∫ q, W i q ∂𝕌) := by
    rw [layer, ← sumW]; exact lintegral_mono fun y => (pt y).1
  have Sfin : ∑ i, ENNReal.ofReal (∫ q, W i q ∂𝕌) ≠ ∞ :=
    ENNReal.sum_ne_top.2 fun i _ => ENNReal.ofReal_ne_top
  have Lfin : L ≠ ∞ := ne_top_of_le_ne_top Sfin Lle
  have Wint0 : ∀ i, 0 ≤ ∫ q, W i q ∂𝕌 := fun i => integral_nonneg_of_ae (Wnn i)
  have Lr : L.toReal ≤ ∑ i, ∫ q, W i q ∂𝕌 := by
    have := ENNReal.toReal_mono Sfin Lle
    rw [ENNReal.toReal_sum fun i _ => ENNReal.ofReal_ne_top] at this
    simpa only [ENNReal.toReal_ofReal (Wint0 _)] using this
  -- back to the weights with `c`
  set dr : (Fin (k+1) → ℝ) → ℝ := fun t => ∏ i, c i (t i) / m i with hdr
  have drnn : ∀ t, 0 ≤ dr t := fun t =>
    Finset.prod_nonneg fun i _ => div_nonneg (c0 i _) (mnn i)
  have drm : Measurable dr := Finset.measurable_prod _ fun i _ =>
    ((cm i).comp (measurable_pi_apply i)).div_const _
  have dd : ∀ t, d t = ENNReal.ofReal (dr t) := fun t =>
    (ENNReal.ofReal_prod_of_nonneg fun i _ => div_nonneg (c0 i _) (mnn i)).symm
  have tbox : ∀ᵐ t ∂P, ∀ j, t j ∈ Ioo (0:ℝ) 1 := box
  have tm : ∀ t : Fin (k+1) → ℝ, (∀ j, t j ∈ Ioo (0:ℝ) 1) → tmax t ∈ Ioo (0:ℝ) 1 := by
    intro t h
    obtain ⟨j, _, e⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty t
    unfold tmax; rw [e]; exact h j
  set A : (Fin (k+1) → ℝ) → ℝ := fun t => dr t * rho v k z (tmax t) with hA
  have Ann : 0 ≤ᵐ[P] A := tbox.mono fun t ht => mul_nonneg (drnn t) (rpos _ (tm t ht)).le
  have Am : Measurable A := drm.mul (rm.comp tmax_meas)
  have AL : ∫⁻ t, ENNReal.ofReal (A t) ∂P = L := by
    refine lintegral_congr fun t => ?_
    simp only [hA]
    rw [ENNReal.ofReal_mul (drnn t), dd]
  have Ai : Integrable A P := by
    refine ⟨Am.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal Ann, AL]
    exact Lfin.lt_top
  have Aint : ∫ t, A t ∂P = L.toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae Ann Am.aestronglyMeasurable, AL]
  set Bf : Fin (k+1) → (Fin (k+1) → ℝ) → ℝ := fun i t => dr t * gam v k z (t i) with hBf
  have B : ∀ i, Integrable (Bf i) P ∧ ∫ t, Bf i t ∂P = ∫ q, gam v k z (T i q) ∂𝕌 := by
    intro i
    set g' := (Ioo (0:ℝ) 1).indicator (gam v k z) with hg'
    have g'm : Measurable g' := hv.gam_meas hk hz
    have g'nn : ∀ s, 0 ≤ g' s := fun s =>
      indicator_nonneg (fun s hs => (hv.gam_facts hk hz hs).1) s
    have e : Bf i =ᵐ[P] fun t => dr t * g' (t i) := tbox.mono fun t ht => by
      simp only [hBf, hg', indicator_of_mem (ht i)]
    have nn : 0 ≤ᵐ[P] fun t => dr t * g' (t i) := ae_of_all _ fun t => mul_nonneg (drnn t) (g'nn _)
    have me : Measurable (fun t : Fin (k+1) → ℝ => dr t * g' (t i)) :=
      drm.mul (g'm.comp (measurable_pi_apply i))
    have val : ∫⁻ t, ENNReal.ofReal (dr t * g' (t i)) ∂P
        = ENNReal.ofReal (∫ q, gam v k z (T i q) ∂𝕌) := by
      have h1 : ∫⁻ t, ENNReal.ofReal (dr t * g' (t i)) ∂P
          = ∫⁻ t, d t * ENNReal.ofReal (g' (t i)) ∂P := by
        refine lintegral_congr fun t => ?_
        rw [ENNReal.ofReal_mul (drnn t), dd]
      have h2 : ∫⁻ q, ENNReal.ofReal (g' (T i (q i))) ∂P = ∫⁻ q, ENNReal.ofReal (g' (T i q)) ∂𝕌 :=
        (measurePreserving_eval (fun _ : Fin (k+1) => 𝕌) i).lintegral_comp
          (g'm.comp (Tm i)).ennreal_ofReal
      rw [h1, CV (fun t => ENNReal.ofReal (g' (t i)))
        (g'm.comp (measurable_pi_apply i)).ennreal_ofReal, h2,
        ofReal_integral_eq_lintegral_ofReal (gi i)
          ((ae_restrict_mem measurableSet_Ioo).mono fun q hq => (hv.gam_facts hk hz (TI i q hq)).1)]
      refine lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun q hq => ?_)
      simp only [hg', indicator_of_mem (TI i q hq)]
    have int : Integrable (fun t => dr t * g' (t i)) P := by
      refine ⟨me.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal nn, val]
      exact ENNReal.ofReal_lt_top
    refine ⟨int.congr e.symm, ?_⟩
    rw [integral_congr_ae e, integral_eq_lintegral_of_nonneg_ae nn me.aestronglyMeasurable, val,
      ENNReal.toReal_ofReal]
    exact integral_nonneg_of_ae
      ((ae_restrict_mem measurableSet_Ioo).mono fun q hq => (hv.gam_facts hk hz (TI i q hq)).1)
  -- assemble
  have prodm : 0 < ∏ i, m i := Finset.prod_pos fun i _ => mpos i
  have fe : (fun t => (∏ i, c i (t i)) * kap v k z t)
      = fun t => (∏ i, m i) * (A t - ∑ i, Bf i t) := by
    funext t
    have e : ∏ i, c i (t i) = (∏ i, m i) * dr t := by
      simp only [hdr, Finset.prod_div_distrib]
      rw [mul_div_cancel₀ _ prodm.ne']
    simp only [hA, hBf, kap, ← Finset.mul_sum]
    rw [e]; ring
  have Bsum : Integrable (fun t => ∑ i, Bf i t) P := integrable_finsetSum _ fun i _ => (B i).1
  have fi : Integrable (fun t => (∏ i, c i (t i)) * kap v k z t) P := by
    rw [fe]; exact (Ai.sub Bsum).const_mul _
  have val : ∫ t, (∏ i, c i (t i)) * kap v k z t ∂P
      = (∏ i, m i) * (L.toReal - ∑ i, ∫ q, gam v k z (T i q) ∂𝕌) := by
    rw [fe, integral_const_mul, integral_sub Ai Bsum, Aint,
      integral_finsetSum _ fun i _ => (B i).1]
    congr 2
    exact Finset.sum_congr rfl fun i _ => (B i).2
  have Wsplit : ∀ i, ∫ q, W i q ∂𝕌 = k * ∫ q, hh v k z q (T i q) ∂𝕌 + ∫ q, gam v k z (T i q) ∂𝕌 := by
    intro i
    have h1 : Integrable (fun q => (k:ℝ) * hh v k z q (T i q)) 𝕌 := (L1 i).1.const_mul _
    rw [integral_congr_ae (ae_of_all _ (We i)), integral_add h1 (gi i), integral_const_mul]
  have each : ∀ i, (k:ℝ) * ∫ q, hh v k z q (T i q) ∂𝕌 ≤ 1/m i := by
    intro i
    have := mul_le_mul_of_nonneg_left (L1 i).2.1 k0.le
    rwa [mul_div_cancel₀ _ k0.ne'] at this
  have RHS : (∏ i, m i) * ∑ i, 1/m i = ∑ i, ∏ j ∈ Finset.univ.erase i, m j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have := (mpos i).ne'
    field_simp
  have chain : L.toReal - ∑ i, ∫ q, gam v k z (T i q) ∂𝕌
      ≤ ∑ i, (k:ℝ) * ∫ q, hh v k z q (T i q) ∂𝕌 := by
    have : ∑ i, ∫ q, W i q ∂𝕌 = ∑ i, (k:ℝ) * ∫ q, hh v k z q (T i q) ∂𝕌
        + ∑ i, ∫ q, gam v k z (T i q) ∂𝕌 := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => Wsplit i
    linarith
  have chain2 : ∑ i, (k:ℝ) * ∫ q, hh v k z q (T i q) ∂𝕌 ≤ ∑ i, 1/m i :=
    Finset.sum_le_sum fun i _ => each i
  refine ⟨fi, ?_, fun eq => ?_⟩
  · rw [val, ← RHS]
    exact mul_le_mul_of_nonneg_left (chain.trans chain2) prodm.le
  rw [val, ← RHS] at eq
  have e0 := mul_left_cancel₀ prodm.ne' eq
  have e1 : ∑ i, (k:ℝ) * ∫ q, hh v k z q (T i q) ∂𝕌 = ∑ i, 1/m i :=
    le_antisymm chain2 (e0 ▸ chain)
  have e2 : L.toReal = ∑ i, ∫ q, W i q ∂𝕌 := by
    have : ∑ i, ∫ q, W i q ∂𝕌 = ∑ i, (k:ℝ) * ∫ q, hh v k z q (T i q) ∂𝕌
        + ∑ i, ∫ q, gam v k z (T i q) ∂𝕌 := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => Wsplit i
    linarith
  have Tq : ∀ i, ∀ᵐ q ∂𝕌, T i q = q * m i := by
    intro i
    have eqi : (k:ℝ) * ∫ q, hh v k z q (T i q) ∂𝕌 = 1/m i :=
      (Finset.sum_eq_sum_iff_of_le fun i _ => each i).1 e1 i (Finset.mem_univ i)
    have : ∫ q, hh v k z q (T i q) ∂𝕌 = 1/m i/k := by
      rw [eq_div_iff k0.ne', mul_comm]; exact eqi
    refine ((L1 i).2.2 this).mono fun q hq => ?_
    rw [hq, div_div_eq_mul_div, div_one]
  -- equality in the means inequality at large levels
  have LS : L = ∑ i, ENNReal.ofReal (∫ q, W i q ∂𝕌) := by
    rw [← ENNReal.ofReal_toReal Lfin, e2, ENNReal.ofReal_sum_of_nonneg fun i _ => Wint0 i]
  have aeq : ∀ᵐ y ∂(volume.restrict (Ioi (0:ℝ))),
      ∏ i, l i y = ∑ i, ENNReal.ofReal (1/((k:ℝ)+1)) * l i y^(k+1) := by
    refine ae_eq_of_ae_le_of_lintegral_le (ae_of_all _ fun y => (pt y).1) (layer ▸ Lfin) ?_ ?_
    · exact (Finset.measurable_sum _ fun i _ => ((lm i).pow_const _).const_mul _).aemeasurable
    · rw [sumW, ← LS, layer]
  set Y : ℝ := k/u + ∑ i, (k:ℝ)/m i with hY
  have Y1 : (k:ℝ)/u ≤ Y := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
    div_nonneg k0.le (mnn i))
  have Y2 : ∀ i, (k:ℝ)/m i ≤ Y := fun i =>
    (Finset.single_le_sum (f := fun i => (k:ℝ)/m i) (fun i _ => div_nonneg k0.le (mnn i))
      (Finset.mem_univ i)).trans (le_add_of_nonneg_left (div_nonneg k0.le hu.1.le))
  have Y0 : 0 < Y := (div_pos k0 hu.1).trans_le Y1
  obtain ⟨y, yY, ye⟩ : ∃ y, Y < y ∧
      ∏ i, l i y = ∑ i, ENNReal.ofReal (1/((k:ℝ)+1)) * l i y^(k+1) := by
    by_contra h
    push Not at h
    have : (volume.restrict (Ioi (0:ℝ))) (Ioi Y) = 0 := by
      refine measure_mono_null (fun y (hy : Y < y) => ?_) (ae_iff.1 aeq)
      exact h y hy
    rw [Measure.restrict_apply measurableSet_Ioi,
      inter_eq_left.2 (Ioi_subset_Ioi Y0.le), Real.volume_Ioi] at this
    exact ENNReal.top_ne_zero this
  have y0 : 0 < y := Y0.trans yY
  have ly : ∀ i, (l i y).toReal = (k:ℝ)/y/m i := by
    intro i
    have yk : (k:ℝ)/y < u := by
      have := Y1.trans_lt yY
      rw [div_lt_iff₀ hu.1] at this
      rw [div_lt_iff₀ y0, mul_comm]; exact this
    have ym : (k:ℝ)/y/m i < 1 := by
      have := (Y2 i).trans_lt yY
      rw [div_lt_iff₀ (mpos i)] at this
      rw [div_lt_iff₀ (mpos i), one_mul, div_lt_iff₀ y0, mul_comm]; exact this
    have p0 : 0 ≤ (k:ℝ)/y/m i := div_nonneg (div_nonneg k0.le y0.le) (mnn i)
    have key : ∀ t ∈ Ioo (0:ℝ) 1, (y < rho v k z t ↔ t < (k:ℝ)/y) := by
      intro t ht
      unfold rho; rw [Rm_eq ht]
      by_cases h : t ≤ u
      · have b : bet v k t ≤ z := ((hv.bet_mono hk).monotoneOn ht hu h).trans bu
        rw [hv.rs_low hk hz ht b, lt_div_iff₀ ht.1, lt_div_iff₀ y0, mul_comm]
      · have ur := hv.le_rs_of_bet hk hz ht hu (not_le.1 h).le bu
        have le : (k:ℝ)/rs v z t ≤ k/u := div_le_div_of_nonneg_left k0.le hu.1 ur
        refine iff_of_false (not_lt.2 (le.trans (Y1.trans yY.le))) (not_lt.2 ?_)
        exact yk.le.trans (not_le.1 h).le
    have : E i y =ᵐ[𝕌] Ioo 0 ((k:ℝ)/y/m i) := by
      refine Filter.eventuallyEq_set.2 ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo, Tq i] with q hq hT
      simp only [hE, mem_setOf_eq, mem_Ioo]
      rw [key _ (TI i q hq), hT, ← lt_div_iff₀ (mpos i)]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans ym⟩, h.2⟩⟩
    have UI : 𝕌 (Ioo 0 ((k:ℝ)/y/m i)) = ENNReal.ofReal ((k:ℝ)/y/m i) := by
      rw [Measure.restrict_apply measurableSet_Ioo,
        inter_eq_left.2 (Ioo_subset_Ioo le_rfl ym.le), Real.volume_Ioo, sub_zero]
    simp only [hl]
    rw [measure_congr this, UI, ENNReal.toReal_ofReal p0]
  have meq : ∀ i j, m i = m j := by
    intro i j
    have := (pt y).2 ye i j
    rw [ly, ly] at this
    have ky : (k:ℝ)/y ≠ 0 := (div_pos k0 y0).ne'
    have := congrArg (fun r => (k:ℝ)/y/r) this
    simpa only [div_div_cancel₀ ky] using this
  refine Or.inr ⟨m 0, fun i => ⟨meq i 0, ?_⟩⟩
  have mi : m i = m 0 := meq i 0
  set m0 := m 0 with hm0
  have m00 : 0 < m0 := mpos 0
  have ci : Integrable (c i) 𝕌 := Integrable.of_bound (cm i).aestronglyMeasurable 1
    (ae_of_all _ fun t => by rw [Real.norm_eq_abs, abs_of_nonneg (c0 i t)]; exact c1 i t)
  have m01 : m0 ≤ 1 := by
    rw [← mi, hm i]
    refine (integral_mono ci (integrable_const 1) (c1 i)).trans_eq ?_
    rw [integral_const, probReal_univ, one_smul]
  -- all the mass of `c i` lies below `m0`
  have full : ∫ t in Iio m0, c i t ∂𝕌 = m0 := by
    have h1 : (𝕌).map (T i) (Iio m0) = 1 := by
      rw [Measure.map_apply (Tm i) measurableSet_Iio]
      have : T i ⁻¹' Iio m0 =ᵐ[𝕌] univ := by
        refine Filter.eventuallyEq_set.2 ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo, Tq i] with q hq hT
        refine iff_of_true ?_ (mem_univ q)
        show T i q < m0
        rw [hT, mi]; exact mul_lt_of_lt_one_left m00 hq.2
      rw [measure_congr this, measure_univ]
    rw [Tlaw i, withDensity_apply _ measurableSet_Iio,
      ← ofReal_integral_eq_lintegral_ofReal (ci.div_const _).restrict
        (ae_of_all _ fun t => div_nonneg (c0 i t) (mnn i)), ENNReal.ofReal_eq_one,
      integral_div, mi, div_eq_one_iff_eq m00.ne'] at h1
    exact h1
  have tot : ∫ t, c i t ∂𝕌 = m0 := (hm i).symm.trans mi
  have out : ∫ t in (Iio m0)ᶜ, c i t ∂𝕌 = 0 := by
    have := integral_add_compl (measurableSet_Iio (a := m0)) ci
    rw [full, tot] at this
    linarith
  have vol : ∫ t in Iio m0, (1:ℝ) ∂𝕌 = m0 := by
    rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_restrict_apply measurableSet_Iio]
    have : Iio m0 ∩ Ioo (0:ℝ) 1 = Ioo 0 m0 := by
      ext t
      simp only [mem_inter_iff, mem_Iio, mem_Ioo]
      exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans_le m01⟩⟩
    rw [this, Real.volume_real_Ioo_of_le m00.le, sub_zero]
  have ins : ∀ᵐ t ∂(𝕌).restrict (Iio m0), 1 - c i t = 0 := by
    have f : Integrable (fun t => 1 - c i t) ((𝕌).restrict (Iio m0)) :=
      (integrable_const 1).sub ci.restrict
    refine (integral_eq_zero_iff_of_nonneg (fun t => sub_nonneg.2 (c1 i t)) f).1 ?_
    rw [integral_sub (integrable_const 1) ci.restrict, vol, full, sub_self]
  have outs : ∀ᵐ t ∂(𝕌).restrict (Iio m0)ᶜ, c i t = 0 :=
    (integral_eq_zero_iff_of_nonneg (c0 i) ci.restrict).1 out
  rw [ae_restrict_iff' measurableSet_Iio] at ins
  rw [ae_restrict_iff' measurableSet_Iio.compl] at outs
  filter_upwards [ins, outs] with t h1 h2
  by_cases h : t < m0
  · rw [if_pos h]; have := h1 h; linarith
  · rw [if_neg h]; exact h2 h

end JC
end B77B
end
end IneqP

section AnalyticD
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace B77B

/-- A monotone sandwich determines the increment. -/
lemma sandwich_integral {F r : ℝ → ℝ} {p q : ℝ} (pq : p ≤ q) (ra : AntitoneOn r (Icc p q))
    (h : ∀ z ∈ Icc p q, ∀ w ∈ Icc p q, z ≤ w → (w - z) * r w ≤ F w - F z ∧
      F w - F z ≤ (w - z) * r z) : F q - F p = ∫ z in p..q, r z := by
  have ri : ∀ z ∈ Icc p q, ∀ w ∈ Icc p q, IntervalIntegrable r volume z w := by
    intro z hz w hw
    exact (ra.mono (uIcc_subset_Icc hz hw)).intervalIntegrable
  have bound : ∀ n : ℕ, |F q - F p - ∫ z in p..q, r z| ≤ (q-p)/(n+1) * (r p - r q) := by
    intro n
    set d : ℝ := (q-p)/(n+1) with hd
    have d0 : 0 ≤ d := div_nonneg (sub_nonneg.2 pq) (by positivity)
    set x : ℕ → ℝ := fun i => p + i * d with hx
    have xn : x (n+1) = q := by
      simp only [hx, hd]; push_cast; field_simp; ring
    have x0 : x 0 = p := by simp [hx]
    have mem : ∀ i ≤ n+1, x i ∈ Icc p q := by
      intro i hi
      have : (i:ℝ) * d ≤ ((n+1 : ℕ):ℝ) * d :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hi) d0
      constructor
      · have := mul_nonneg (Nat.cast_nonneg (α := ℝ) i) d0
        simp only [hx]; linarith
      · rw [← xn]; simp only [hx]; linarith
    have ind : ∀ m ≤ n+1, |F (x m) - F p - ∫ z in p..(x m), r z| ≤ d * (r p - r (x m)) := by
      intro m
      induction m with
      | zero => intro _; rw [x0]; simp
      | succ m ih =>
        intro hm
        have m1 := mem m (by omega)
        have m2 := mem (m+1) hm
        have step : x (m+1) - x m = d := by simp only [hx]; push_cast; ring
        have le : x m ≤ x (m+1) := by linarith
        have pI : p ∈ Icc p q := ⟨le_rfl, pq⟩
        have S := h _ m1 _ m2 le
        rw [step] at S
        have I1 : d * r (x (m+1)) ≤ ∫ z in (x m)..(x (m+1)), r z := by
          have := intervalIntegral.integral_mono_on le intervalIntegrable_const (ri _ m1 _ m2)
            (f := fun _ => r (x (m+1))) fun z hz =>
              ra ⟨m1.1.trans hz.1, hz.2.trans m2.2⟩ m2 hz.2
          rwa [intervalIntegral.integral_const, step, smul_eq_mul] at this
        have I2 : ∫ z in (x m)..(x (m+1)), r z ≤ d * r (x m) := by
          have := intervalIntegral.integral_mono_on le (ri _ m1 _ m2) intervalIntegrable_const
            (g := fun _ => r (x m)) fun z hz =>
              ra m1 ⟨m1.1.trans hz.1, hz.2.trans m2.2⟩ hz.1
          rwa [intervalIntegral.integral_const, step, smul_eq_mul] at this
        rw [← intervalIntegral.integral_add_adjacent_intervals (ri _ pI _ m1) (ri _ m1 _ m2)]
        have a := abs_le.1 (ih (by omega))
        rw [abs_le]
        constructor <;> nlinarith [a.1, a.2, S.1, S.2]
    have := ind (n+1) le_rfl
    rwa [xn] at this
  have lim : Tendsto (fun n : ℕ => (q-p)/(n+1) * (r p - r q)) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (q-p)).mul_const (r p - r q)
    rw [mul_zero, zero_mul] at this
    exact this.congr fun n => by ring
  have := le_of_tendsto_of_tendsto' tendsto_const_nhds lim bound
  exact sub_eq_zero.1 (abs_nonpos_iff.1 this)

namespace JC

variable {v : ℝ → ℝ} {a : ℝ} (hv : JC v a) {k : ℕ} (hk : 1 ≤ k)

include hv hk in
lemma a_le_bet {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : a ≤ bet v k t := by
  have i := hv.intg ⟨ht.1, ht.2.le⟩ (k-1)
  have ic : IntegrableOn (fun r => r^(k-1) * a) (Ioo 0 t) := (ipow (k := k)).mul_const _
  have le : ∫ r in Ioo 0 t, r^(k-1) * a ≤ ∫ r in Ioo 0 t, r^(k-1) * v r := by
    refine setIntegral_mono_on ic i measurableSet_Ioo fun r hr => ?_
    exact mul_le_mul_of_nonneg_left (hv.a_lt ⟨hr.1, hr.2.trans ht.2⟩).le (pow_nonneg hr.1.le _)
  have := mul_le_mul_of_nonneg_left le (show (0:ℝ) ≤ (k:ℝ)/t^k from
    div_nonneg (Nat.cast_nonneg k) (pow_nonneg ht.1.le k))
  rwa [int_const hk ht.1] at this

include hv hk in
lemma bet_cont_Ioc : ContinuousOn (bet v k) (Ioc 0 1) := by
  intro t ht
  have ii : IntegrableOn (fun r => r^(k-1) * v r) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one, integrableOn_Icc_iff_integrableOn_Ioo]
    exact hv.intg ⟨one_pos, le_rfl⟩ _
  have c := intervalIntegral.continuousOn_primitive_interval ii
  rw [uIcc_of_le zero_le_one] at c
  have c' : ContinuousWithinAt (fun x => ∫ r in (0:ℝ)..x, r^(k-1) * v r) (Ioc 0 1) t :=
    (c t ⟨ht.1.le, ht.2⟩).mono Ioc_subset_Icc_self
  have p : ContinuousWithinAt (fun x : ℝ => (k:ℝ) / x^k) (Ioc 0 1) t :=
    (continuousAt_const.div (continuousAt_id.pow _) (pow_ne_zero _ ht.1.ne')).continuousWithinAt
  have e : ∀ x ∈ Ioc (0:ℝ) 1, bet v k x = (k:ℝ) / x^k * ∫ r in (0:ℝ)..x, r^(k-1) * v r := by
    intro x hx
    unfold bet
    rw [intervalIntegral.integral_of_le hx.1.le, integral_Ioc_eq_integral_Ioo]
  exact (p.mul c').congr e (e t ht)

include hv hk in
/-- `B = β 1` is above `β t`. -/
lemma bet_lt_one {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : bet v k t < bet v k 1 := by
  set s := (t+1)/2 with hs
  have sI : s ∈ Ioo (0:ℝ) 1 := ⟨by have := ht.1; positivity, by have := ht.2; linarith⟩
  have ts : t < s := by have := ht.2; rw [hs]; linarith
  refine (hv.bet_mono hk ht sI ts).trans_le ?_
  have c : Tendsto (bet v k) (𝓝[<] 1) (𝓝 (bet v k 1)) := by
    have := (hv.bet_cont_Ioc hk) 1 ⟨one_pos, le_rfl⟩
    have h := this.mono (show Ioo (0:ℝ) 1 ⊆ Ioc 0 1 from Ioo_subset_Ioc_self)
    rwa [ContinuousWithinAt, nhdsWithin_Ioo_eq_nhdsLT one_pos] at h
  refine ge_of_tendsto c ?_
  filter_upwards [Ioo_mem_nhdsLT sI.2] with u hu
  exact (hv.bet_mono hk sI ⟨sI.1.trans hu.1, hu.2⟩ hu.1).le

include hv hk in
lemma bet_deriv_right {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivWithinAt (bet v k) (k / t * (v t - bet v k t)) (Ioi t) t := by
  have t0 := ht.1
  have ii : IntervalIntegrable (fun r => r^(k-1) * v r) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le t0.le).2 (hv.intg ⟨t0, ht.2.le⟩ _)
  have mem : Ioo (0:ℝ) 1 ∈ 𝓝[Ioi t] t := mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds t0 ht.2)
  have dF : HasDerivWithinAt (fun x => ∫ r in (0:ℝ)..x, r^(k-1) * v r) (t^(k-1) * v t) (Ici t) t := by
    refine intervalIntegral.integral_hasDerivWithinAt_of_tendsto_ae_right (t := Ioi t) ii
      ⟨_, mem, ((measurable_id.pow_const _).mul hv.meas).aestronglyMeasurable⟩ ?_
    refine Tendsto.mono_left (Tendsto.mul ?_ ((hv.rc t ht).mono Ioi_subset_Ici_self)) inf_le_left
    exact (continuous_pow (k-1)).continuousAt.mono_left nhdsWithin_le_nhds
  have dp : HasDerivAt (fun x : ℝ => (k:ℝ) / x^k) (-(k * (k * t^(k-1))) / (t^k)^2) t := by
    have := (hasDerivAt_const t (k:ℝ)).div (hasDerivAt_pow k t) (pow_ne_zero _ t0.ne')
    refine this.congr_deriv ?_
    ring
  have d := (dp.hasDerivWithinAt (s := Ioi t)).mul (dF.mono Ioi_subset_Ici_self)
  have e : ∀ x, 0 < x → bet v k x = (k:ℝ) / x^k * ∫ r in (0:ℝ)..x, r^(k-1) * v r := by
    intro x hx
    unfold bet
    rw [intervalIntegral.integral_of_le hx.le, integral_Ioc_eq_integral_Ioo]
  have d' := d.congr_of_eventuallyEq (f₁ := bet v k)
    (by filter_upwards [self_mem_nhdsWithin] with x (hx : t < x); exact e x (t0.trans hx))
    (e t t0)
  refine d'.congr_deriv ?_
  have p : t^k = t^(k-1) * t := by
    rw [← pow_succ, Nat.sub_add_cancel hk]
  rw [e t t0, p]
  have := (pow_pos t0 (k-1)).ne'
  field_simp
  ring

/-- `β'`. -/
def gg' (v : ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ := k / t * (v t - bet v k t)

include hv hk in
lemma gg_ii {s t : ℝ} (s0 : 0 < s) (st : s ≤ t) (t1 : t ≤ 1) :
    IntervalIntegrable (gg' v k) volume s t := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le st]
  have sub : Ioo s t ⊆ Ioo (0:ℝ) 1 := Ioo_subset_Ioo s0.le t1
  have cb : ContinuousOn (bet v k) (Icc s t) :=
    (hv.bet_cont_Ioc hk).mono fun u hu => ⟨s0.trans_le hu.1, hu.2.trans t1⟩
  have bi : IntegrableOn (bet v k) (Ioo s t) :=
    (cb.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have vi : IntegrableOn v (Ioo s t) := hv.int.mono_set sub
  have i : IntegrableOn (fun u => v u - bet v k u) (Ioo s t) := vi.sub bi
  refine Integrable.bdd_mul i (c := k/s) (measurable_const.div measurable_id).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioo).mono fun u hu => ?_)
  have u0 : 0 < u := s0.trans hu.1
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg k) s0 hu.1.le

include hv hk in
/-- `β` is the integral of `β'`. -/
lemma bet_ftc {s t : ℝ} (s0 : 0 < s) (st : s ≤ t) (t1 : t ≤ 1) :
    ∫ u in s..t, gg' v k u = bet v k t - bet v k s := by
  refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le st
    ((hv.bet_cont_Ioc hk).mono fun u hu => ⟨s0.trans_le hu.1, hu.2.trans t1⟩)
    (fun u hu => hv.bet_deriv_right hk ⟨s0.trans hu.1, hu.2.trans_le t1⟩) (hv.gg_ii hk s0 st t1)

include hv hk in
/-- Every level between `a` and `B` is an equilibrium bid. -/
lemma bet_surj {c : ℝ} (ac : a < c) (cB : c < bet v k 1) : ∃ t ∈ Ioo (0:ℝ) 1, bet v k t = c := by
  obtain ⟨u, hu, bu⟩ := hv.bet_le_low hk ac
  have cont : ContinuousOn (bet v k) (Icc u 1) :=
    (hv.bet_cont_Ioc hk).mono fun x hx => ⟨hu.1.trans_le hx.1, hx.2⟩
  obtain ⟨t, ht, e⟩ := intermediate_value_Icc hu.2.le cont ⟨bu, cB.le⟩
  refine ⟨t, ⟨hu.1.trans_le ht.1, lt_of_le_of_ne ht.2 fun h => ?_⟩, e⟩
  rw [h] at e; exact cB.ne' e

/-! ### The envelope integrals -/

include hv in
lemma rs_anti (hz : a < p) {t q : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    AntitoneOn (fun z => 1 / rs v z t) (Icc p q) := by
  intro x hx y hy xy
  have r := (hv.rs_spec (hz.trans_le hx.1) ht).1.1
  exact one_div_le_one_div_of_le r (hv.rs_mono_z (hz.trans_le hx.1) xy ht)

include hv in
lemma gz_integral {p q t : ℝ} (hp : a < p) (pq : p ≤ q) (ht : t ∈ Ioo (0:ℝ) 1) :
    gz v p t - gz v q t = ∫ z in p..q, 1 / rs v z t := by
  have := sandwich_integral (F := fun z => - gz v z t) (r := fun z => 1 / rs v z t) pq
    (hv.rs_anti hp ht) (fun z hz w _ zw => by
      have E := hv.env (hp.trans_le hz.1) zw ht
      rw [mul_one_div, mul_one_div]
      constructor
      · linarith [E.1]
      · linarith [E.2])
  rw [← this]; ring

include hv in
lemma gz_deriv {t z : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) {p : ℝ} (hp : a < p) (pz : p < z)
    (hc : ContinuousAt (fun w => rs v (max w p) t) z) :
    HasDerivAt (fun w => gz v w t) (-(1 / rs v z t)) z := by
  have az : a < z := hp.trans pz
  have r0 := (hv.rs_spec az ht).1.1
  have ev : ∀ᶠ w in 𝓝 z, p < w := Ioi_mem_nhds pz
  have rc : Tendsto (fun w => rs v w t) (𝓝 z) (𝓝 (rs v z t)) := by
    have e : rs v (max z p) t = rs v z t := by rw [max_eq_left pz.le]
    rw [← e]
    exact hc.tendsto.congr' (ev.mono fun w hw => by show rs v (max w p) t = rs v w t; rw [max_eq_left hw.le])
  have lim : Tendsto (fun w => -(1 / rs v w t)) (𝓝[≠] z) (𝓝 (-(1 / rs v z t))) :=
    ((tendsto_const_nhds.div rc r0.ne').neg).mono_left nhdsWithin_le_nhds
  rw [hasDerivAt_iff_tendsto_slope]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun w => min (-(1 / rs v z t)) (-(1 / rs v w t)))
    (h := fun w => max (-(1 / rs v z t)) (-(1 / rs v w t))) ?_ ?_ ?_ ?_
  · have c : Tendsto (fun _ : ℝ => -(1 / rs v z t)) (𝓝[≠] z) (𝓝 (-(1 / rs v z t))) :=
      tendsto_const_nhds
    have := c.min lim
    rwa [min_self] at this
  · have c : Tendsto (fun _ : ℝ => -(1 / rs v z t)) (𝓝[≠] z) (𝓝 (-(1 / rs v z t))) :=
      tendsto_const_nhds
    have := c.max lim
    rwa [max_self] at this
  all_goals
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ev] with w (wz : w ≠ z) wp
    have aw : a < w := hp.trans wp
    rw [slope_def_field]
    rcases lt_or_gt_of_ne wz with h | h
    · have E := hv.env aw h.le ht
      have d : w - z < 0 := sub_neg.2 h
      have E1 : 1 / rs v z t ≤ (gz v w t - gz v z t) / (z - w) := by
        rw [le_div_iff₀ (sub_pos.2 h), one_div_mul_eq_div]; exact E.1
      have E2 : (gz v w t - gz v z t) / (z - w) ≤ 1 / rs v w t := by
        rw [div_le_iff₀ (sub_pos.2 h), one_div_mul_eq_div]; exact E.2
      have s : (gz v w t - gz v z t) / (w - z) = -((gz v w t - gz v z t) / (z - w)) := by
        rw [← div_neg, neg_sub]
      rw [s]
      first
        | exact le_trans (min_le_right _ _) (neg_le_neg E2)
        | exact le_trans (neg_le_neg E1) (le_max_left _ _)
    · have E := hv.env az h.le ht
      have E1 : 1 / rs v w t ≤ (gz v z t - gz v w t) / (w - z) := by
        rw [le_div_iff₀ (sub_pos.2 h), one_div_mul_eq_div]; exact E.1
      have E2 : (gz v z t - gz v w t) / (w - z) ≤ 1 / rs v z t := by
        rw [div_le_iff₀ (sub_pos.2 h), one_div_mul_eq_div]; exact E.2
      have s : (gz v w t - gz v z t) / (w - z) = -((gz v z t - gz v w t) / (w - z)) := by
        rw [← neg_div, neg_sub]
      rw [s]
      first
        | exact le_trans (min_le_left _ _) (neg_le_neg E2)
        | exact le_trans (neg_le_neg E1) (le_max_right _ _)

include hv hk in
/-- The total mass of the weights above level `q` (the identity behind 3.4). -/
lemma m_identity {t q : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (aq : a < q) (qb : q ≤ bet v k t) :
    IntervalIntegrable (fun z => (k:ℝ) * (1 / rs v z t - gz v z t / (v t - z)) / (v t - z))
      volume q (bet v k t) ∧
    ∫ z in q..(bet v k t), (k:ℝ) * (1 / rs v z t - gz v z t / (v t - z)) / (v t - z)
      = k * (gz v q t / (v t - q) - 1 / t) := by
  set B := bet v k t with hB
  have Bv : B < v t := hv.bet_lt hk ht
  set p := (a+q)/2 with hp
  have ap : a < p := by rw [hp]; linarith
  have pq : p < q := by rw [hp]; linarith
  have r0 : ∀ z, a < z → 0 < rs v z t := fun z az => (hv.rs_spec az ht).1.1
  have lipg : LipschitzOnWith (Real.toNNReal (1 / rs v q t)) (fun z => gz v z t) (Icc q B) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    have key : ∀ x ∈ Icc q B, ∀ y ∈ Icc q B, x ≤ y →
        |gz v x t - gz v y t| ≤ 1 / rs v q t * |x - y| := by
      intro x hx y _ xy
      have ax : a < x := aq.trans_le hx.1
      have E := hv.env ax xy ht
      have nn : 0 ≤ gz v x t - gz v y t :=
        le_trans (div_nonneg (sub_nonneg.2 xy) (r0 y (ax.trans_le xy)).le) E.1
      rw [abs_of_nonneg nn, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 xy)]
      refine E.2.trans ?_
      rw [div_eq_inv_mul, one_div]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ (r0 q aq) (hv.rs_mono_z aq hx.1 ht))
        (sub_nonneg.2 xy)
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (one_div_nonneg.2 (r0 q aq).le)]
    rcases le_total x y with h | h
    · exact key x hx y hy h
    · rw [abs_sub_comm, abs_sub_comm x]; exact key y hy x hx h
  have lipi : LipschitzOnWith (Real.toNNReal (1 / (v t - B)^2)) (fun z => (v t - z)⁻¹) (Icc q B) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    have px : 0 < v t - x := by linarith [hx.2]
    have py : 0 < v t - y := by linarith [hy.2]
    have pB : 0 < v t - B := sub_pos.2 Bv
    have e : (v t - x)⁻¹ - (v t - y)⁻¹ = (x - y) * ((v t - x)⁻¹ * (v t - y)⁻¹) := by
      field_simp; ring
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity), e, abs_mul,
      abs_of_nonneg (mul_nonneg (inv_nonneg.2 px.le) (inv_nonneg.2 py.le)), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [one_div, sq, mul_inv]
    exact mul_le_mul (inv_anti₀ pB (by linarith [hx.2])) (inv_anti₀ pB (by linarith [hy.2]))
      (inv_nonneg.2 py.le) (inv_nonneg.2 pB.le)
  have u : uIcc q B = Icc q B := uIcc_of_le qb
  have acF : AbsolutelyContinuousOnInterval (fun z => gz v z t * (v t - z)⁻¹) q B := by
    have h1 : LipschitzOnWith _ (fun z => gz v z t) (uIcc q B) := u ▸ lipg
    have h2 : LipschitzOnWith _ (fun z => (v t - z)⁻¹) (uIcc q B) := u ▸ lipi
    exact h1.absolutelyContinuousOnInterval.fun_mul h2.absolutelyContinuousOnInterval
  have mono : Monotone (fun w => rs v (max w p) t) := fun x y xy =>
    hv.rs_mono_z (ap.trans_le (le_max_right _ _)) (max_le_max xy le_rfl) ht
  have der : ∀ᵐ z, z ∈ uIoc q B → deriv (fun z => gz v z t * (v t - z)⁻¹) z
      = -((1 / rs v z t - gz v z t / (v t - z)) / (v t - z)) := by
    have nc : ∀ᵐ z, ContinuousAt (fun w => rs v (max w p) t) z := by
      rw [ae_iff]; exact mono.countable_not_continuousAt.measure_zero _
    have nB : ∀ᵐ z : ℝ, z ≠ B := by simp [ae_iff, measure_singleton]
    filter_upwards [nc, nB] with z zc zB hz
    rw [uIoc_of_le qb] at hz
    have pz : p < z := pq.trans hz.1
    have vz : 0 < v t - z := by have := hz.2; linarith
    have d1 := hv.gz_deriv ht ap pz zc
    have d2 : HasDerivAt (fun z => (v t - z)⁻¹) (1 / (v t - z)^2) z := by
      have := ((hasDerivAt_id z).const_sub (v t)).fun_inv vz.ne'
      refine this.congr_deriv ?_
      simp
    refine (d1.fun_mul d2).deriv.trans ?_
    field_simp
    ring
  have I := acF.intervalIntegrable_deriv
  have F := acF.integral_deriv_eq_sub
  have ae : (fun z => deriv (fun z => gz v z t * (v t - z)⁻¹) z) =ᵐ[volume.restrict (uIoc q B)]
      fun z => -((1 / rs v z t - gz v z t / (v t - z)) / (v t - z)) :=
    (ae_restrict_iff' measurableSet_uIoc).2 der
  have I' : IntervalIntegrable (fun z => -((1 / rs v z t - gz v z t / (v t - z)) / (v t - z)))
      volume q B := I.congr_ae ae
  have e : (fun z => (k:ℝ) * (1 / rs v z t - gz v z t / (v t - z)) / (v t - z))
      = fun z => (-(k:ℝ)) * -((1 / rs v z t - gz v z t / (v t - z)) / (v t - z)) := by
    funext z; ring
  refine ⟨?_, ?_⟩
  · rw [e]; exact I'.const_mul _
  rw [e, intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).1 ae), F]
  have rB : rs v B t = t := hv.rs_low hk (aq.trans_le qb) ht le_rfl
  have gB : gz v B t = (v t - B) / t := by
    have := (hv.rs_spec (aq.trans_le qb) ht).2.1
    rw [rB] at this
    exact this.symm
  have vB : v t - B ≠ 0 := (sub_pos.2 Bv).ne'
  have t0 := ht.1.ne'
  rw [gB]
  have : (v t - B) / t * (v t - B)⁻¹ = 1 / t := by field_simp
  rw [this]
  ring

/-! ### Joint measurability -/

include hv in
lemma rs_right {t z : ℝ} (az : a < z) (ht : t ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun w => rs v w t) (𝓝[>] z) (𝓝 (rs v z t)) := by
  set r : ℝ → ℝ := fun w => rs v (max w z) t with hr
  have mono : Monotone r := fun x y xy =>
    hv.rs_mono_z (az.trans_le (le_max_right _ _)) (max_le_max xy le_rfl) ht
  set L := Function.rightLim r z with hL
  have lim : Tendsto (fun w => rs v w t) (𝓝[>] z) (𝓝 L) :=
    (mono.tendsto_rightLim z).congr' (eventually_nhdsWithin_of_forall fun w (hw : z < w) => by
      simp only [hr, max_eq_left hw.le])
  have low : rs v z t ≤ L := ge_of_tendsto lim (eventually_nhdsWithin_of_forall fun w (hw : z < w) =>
    hv.rs_mono_z az hw.le ht)
  have zI := (hv.rs_spec az ht).1
  have L0 : 0 < L := zI.1.trans_le low
  have above : ∀ w, z < w → L ≤ rs v w t := by
    intro w hw
    refine le_of_tendsto lim ?_
    filter_upwards [Ioo_mem_nhdsGT hw] with u hu
    exact hv.rs_mono_z (az.trans hu.1) hu.2.le ht
  have Lt : L ≤ t := (above (z+1) (lt_add_one z)).trans (hv.rs_spec (by linarith) ht).1.2
  have LI : L ∈ Ioo (0:ℝ) 1 := ⟨L0, Lt.trans_lt ht.2⟩
  have gc : Tendsto (fun w => gz v w t) (𝓝[>] z) (𝓝 (gz v z t)) := by
    have l : Tendsto (fun w => gz v z t - (w - z) / rs v z t) (𝓝[>] z) (𝓝 (gz v z t)) := by
      have : Tendsto (fun w => gz v z t - (w - z) / rs v z t) (𝓝 z)
          (𝓝 (gz v z t - (z - z) / rs v z t)) :=
        tendsto_const_nhds.sub ((tendsto_id.sub_const z).div_const _)
      rw [sub_self, zero_div, sub_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l tendsto_const_nhds ?_ ?_
    · refine eventually_nhdsWithin_of_forall fun w (hw : z < w) => ?_
      have := (hv.env az hw.le ht).2; linarith
    · refine eventually_nhdsWithin_of_forall fun w (hw : z < w) => ?_
      have E := (hv.env az hw.le ht).1
      have := div_nonneg (sub_nonneg.2 hw.le) (hv.rs_spec (az.trans hw) ht).1.1.le
      linarith
  have vc : Tendsto (fun w => v (rs v w t)) (𝓝[>] z) (𝓝 (v L)) := by
    have into : Tendsto (fun w => rs v w t) (𝓝[>] z) (𝓝[≥] L) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ lim
        (eventually_nhdsWithin_of_forall fun w hw => above w hw)
    exact (hv.rc L LI).tendsto.comp into
  have q : Tendsto (fun w => (v (rs v w t) - w) / rs v w t) (𝓝[>] z) (𝓝 ((v L - z) / L)) :=
    (vc.sub (tendsto_id.mono_left nhdsWithin_le_nhds)).div lim L0.ne'
  have eq : gz v z t = (v L - z) / L := by
    refine tendsto_nhds_unique gc (q.congr' ?_)
    exact eventually_nhdsWithin_of_forall fun w (hw : z < w) =>
      (hv.rs_spec (az.trans hw) ht).2.1
  have up : L ≤ rs v z t := hv.le_rs az ht ⟨L0, Lt⟩ eq.le
  rwa [le_antisymm up low] at lim

/-- The largest maximiser as a function of `(z, t)`, extended by `0`. -/
noncomputable def R2 (v : ℝ → ℝ) (a : ℝ) (w : ℝ × ℝ) : ℝ :=
  if a < w.1 then Rm v w.1 w.2 else 0

include hv in
lemma R2_meas : Measurable (R2 v a) := by
  set up : ℕ → ℝ → ℝ := fun n z => ((⌊z * 2^n⌋ : ℤ) + 1) / 2^n with hup
  set H : ℕ → ℤ × ℝ → ℝ := fun n p =>
    if a < ((p.1:ℝ) + 1) / 2^n then Rm v (((p.1:ℝ) + 1) / 2^n) p.2 else 0 with hH
  have Hm : ∀ n, Measurable (H n) := by
    intro n
    refine measurable_from_prod_countable_right fun m => ?_
    by_cases c : a < ((m:ℝ) + 1) / 2^n
    · simp only [hH, if_pos c]; exact hv.Rm_meas c
    · simp only [hH, if_neg c]; exact measurable_const
  set F : ℕ → ℝ × ℝ → ℝ := fun n w => if a < w.1 then H n (⌊w.1 * 2^n⌋, w.2) else 0 with hF
  have Fm : ∀ n, Measurable (F n) := by
    intro n
    refine Measurable.ite (measurableSet_lt measurable_const measurable_fst) ?_ measurable_const
    exact (Hm n).comp (((measurable_fst.mul_const _).floor).prodMk measurable_snd)
  refine measurable_of_tendsto_metrizable Fm (tendsto_pi_nhds.2 fun w => ?_)
  by_cases c : a < w.1
  swap
  · have e : ∀ n, F n w = R2 v a w := fun n => by simp only [hF, R2, if_neg c]
    simp only [e, tendsto_const_nhds]
  have p2 : ∀ n : ℕ, (0:ℝ) < 2^n := fun n => by positivity
  have gt : ∀ n, w.1 < up n w.1 := by
    intro n
    rw [hup]; simp only
    rw [lt_div_iff₀ (p2 n)]
    exact Int.lt_floor_add_one _
  have le : ∀ n, up n w.1 ≤ w.1 + (1/2)^n := by
    intro n
    rw [hup]; simp only
    rw [div_le_iff₀ (p2 n), add_mul, ← mul_pow]
    norm_num
    exact Int.floor_le _
  have ul : Tendsto (fun n => up n w.1) atTop (𝓝[>] w.1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall gt)
    have h : Tendsto (fun n : ℕ => w.1 + (1/2:ℝ)^n) atTop (𝓝 w.1) := by
      simpa using tendsto_const_nhds.add (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun n => (gt n).le) le
  have eF : ∀ n, F n w = Rm v (up n w.1) w.2 := by
    intro n
    have : a < up n w.1 := c.trans (gt n)
    simp only [hF, hH, if_pos c]
    exact if_pos this
  simp only [eF, R2, if_pos c]
  by_cases t : w.2 ∈ Ioo (0:ℝ) 1
  · simp only [Rm_eq t]
    exact (hv.rs_right c t).comp ul
  · simp only [Rm, indicator_of_notMem t, tendsto_const_nhds]

end JC

open JC in
/-- The largest of `k+1` uniform types has density `(k+1) s^k`. -/
lemma tmax_law (k : ℕ) {f : ℝ → ℝ} (fm : Measurable f) :
    ∫ t, f (tmax t) ∂(Measure.pi fun _ : Fin (k+1) => B73.τ)
      = ∫ s, ((k:ℝ)+1) * s^k * f s ∂B73.τ := by
  set d : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (((k:ℝ)+1) * s^k) with hd
  have dm : Measurable d := (measurable_const.mul (measurable_id.pow_const _)).ennreal_ofReal
  have prob : ∀ c : ℝ, (B73.τ.withDensity d) (Iic c) = (B73.τ (Iic c))^(k+1) := by
    intro c
    set m := min (max c 0) 1 with hm
    have m0 : 0 ≤ m := le_min (le_max_right _ _) zero_le_one
    have set_eq : Iic c ∩ Ioo (0:ℝ) 1 =ᵐ[volume] Ioc 0 m := by
      have : ∀ᵐ x : ℝ, x ≠ 1 := by simp [ae_iff, measure_singleton]
      refine eventuallyEq_set.2 (this.mono fun x x1 => ?_)
      simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_Ioc, hm, le_min_iff, le_max_iff]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h2, Or.inl h1, h3.le⟩
      · rintro ⟨h2, h1, h3⟩
        refine ⟨?_, h2, lt_of_le_of_ne h3 x1⟩
        rcases h1 with h | h
        · exact h
        · exact absurd h (not_le.2 h2)
    have t1 : B73.τ (Iic c) = ENNReal.ofReal m := by
      unfold B73.τ
      rw [Measure.restrict_apply measurableSet_Iic, measure_congr set_eq, Real.volume_Ioc, sub_zero]
    rw [t1, withDensity_apply _ measurableSet_Iic]
    unfold B73.τ
    rw [Measure.restrict_restrict measurableSet_Iic, Measure.restrict_congr_set set_eq]
    have i : IntegrableOn (fun s : ℝ => ((k:ℝ)+1) * s^k) (Ioc 0 m) :=
      (continuous_const.mul (continuous_pow k)).integrableOn_Ioc
    rw [hd, ← ofReal_integral_eq_lintegral_ofReal i ((ae_restrict_mem measurableSet_Ioc).mono
      fun s hs => mul_nonneg (by positivity) (pow_nonneg hs.1.le _)),
      ← intervalIntegral.integral_of_le m0, intervalIntegral.integral_const_mul, integral_pow,
      ← ENNReal.ofReal_pow m0]
    congr 1
    rw [zero_pow (by omega), sub_zero]
    field_simp
  have law : (Measure.pi fun _ : Fin (k+1) => B73.τ).map tmax = B73.τ.withDensity d := by
    have P : IsProbabilityMeasure ((Measure.pi fun _ : Fin (k+1) => B73.τ).map tmax) :=
      ⟨by rw [Measure.map_apply tmax_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
    refine Measure.ext_of_Iic _ _ fun c => ?_
    rw [Measure.map_apply tmax_meas measurableSet_Iic, prob]
    have e : tmax ⁻¹' Iic c = Set.pi univ (fun _ : Fin (k+1) => Iic c) := by
      ext t
      simp only [mem_preimage, mem_Iic, tmax, Finset.sup'_le_iff, Finset.mem_univ, true_implies,
        mem_univ_pi]
    rw [e, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← integral_map (μ := Measure.pi fun _ : Fin (k+1) => B73.τ) tmax_meas.aemeasurable
    fm.aestronglyMeasurable, law,
    integral_withDensity_eq_integral_toReal_smul dm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  have : ∀ᵐ s ∂B73.τ, 0 ≤ s := B73.τ_ae_mem.mono fun s hs => hs.1.le
  filter_upwards [this] with s hs
  rw [hd, smul_eq_mul, ENNReal.toReal_ofReal (mul_nonneg (by positivity) (pow_nonneg hs _))]

end B77B
end
end AnalyticD

section PlayC
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace B77B
open B73 B77

variable {k : ℕ} {S R : Type*} [MeasurableSpace S] [MeasurableSpace R]
  (G : Rule k S R) (σ : Measure S) (ρ : Measure R)
  [IsProbabilityMeasure σ] [IsProbabilityMeasure ρ]

lemma lint_types (i : Fin (k+1)) {Φ : S × (Fin (k+1) → ℝ × R) → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ ω, Φ ω ∂(μ σ ρ k) = ∫⁻ t, ∫⁻ ω, Φ (upd i t ω) ∂(μ σ ρ k) ∂τ := by
  have U := upd_pres_μ σ ρ (k := k) i
  exact (U.lintegral_comp hΦ).symm.trans (lintegral_prod _ (hΦ.comp U.measurable).aemeasurable)

lemma of_types (i : Fin (k+1)) {P : S × (Fin (k+1) → ℝ × R) → Prop}
    (hP : MeasurableSet {ω | P ω}) (h : ∀ᵐ t ∂τ, ∀ᵐ ω ∂(μ σ ρ k), P (upd i t ω)) :
    ∀ᵐ ω ∂(μ σ ρ k), P ω := by
  have U := upd_pres_μ σ ρ (k := k) i
  have h1 : ∀ᵐ w ∂(τ.prod (μ σ ρ k)), P (upd i w.1 w.2) :=
    (Measure.ae_prod_iff_ae_ae (U.measurable hP)).2 h
  have h2 := (ae_map_iff U.measurable.aemeasurable hP).2 h1
  rwa [U.map_eq] at h2

variable {a : ℝ} {v : ℝ → ℝ}

lemma vpos (hv : JC v a) : ∀ᵐ t ∂τ, 0 < v t :=
  τ_ae_mem.mono fun t ht => hv.a0.trans_lt (hv.a_lt ht)

lemma Wg_le_one (g : ℝ → ℝ) (i : Fin (k+1)) (t : ℝ) : G.Wg σ ρ g i t ≤ 1 := by
  refine (lintegral_mono (g := fun _ => 1) fun ω => ?_).trans_eq (by simp)
  refine ENNReal.ofReal_le_one.2 ?_
  exact (Finset.single_le_sum (f := fun j => G.Q j (upd i t ω) _)
    (fun _ _ => G.hQ0 _ _ _) (Finset.mem_univ i)).trans_eq (G.hQ1 _ _)

lemma mul_fin (x : ℝ) {w : ℝ≥0∞} (hw : w ≤ 1) : ENNReal.ofReal x * w ≠ ∞ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top hw)

/-- 1.1: a winner does not bid above its value. -/
lemma over_zero (hv : JC v a) (h : G.NSR σ ρ v) (i : Fin (k+1)) (r : ℚ) : ∀ᵐ t ∂τ, v t < r →
    ∫⁻ ω, {ω | (r:ℝ) < G.play.b i (upd i t ω)}.indicator
      (fun ω => ENNReal.ofReal (G.play.q i (upd i t ω))) ω ∂(μ σ ρ k) = 0 := by
  set g : ℝ → ℝ := fun x => if (r:ℝ) < x then 0 else x with hg
  have gm : Measurable g := Measurable.ite measurableSet_Ioi measurable_const measurable_id
  have g0 : ∀ x, 0 ≤ x → 0 ≤ g x := by
    intro x x0; simp only [hg]; split <;> [exact le_rfl; exact x0]
  filter_upwards [h i g gm g0, τ_ae_mem, vpos hv] with t ht tm v0 vr
  set m := μ σ ρ k with hm
  set I : Set (S × (Fin (k+1) → ℝ × R)) := {ω | (r:ℝ) < G.play.b i (upd i t ω)} with hI
  have um := upd_meas2 (R := R) i t (S := S)
  have Im : MeasurableSet I := measurableSet_lt measurable_const ((G.play.bm i).comp um)
  set q : S × (Fin (k+1) → ℝ × R) → ℝ≥0∞ :=
    fun ω => ENNReal.ofReal (G.play.q i (upd i t ω)) with hq
  set qb : S × (Fin (k+1) → ℝ × R) → ℝ≥0∞ :=
    fun ω => ENNReal.ofReal (G.play.q i (upd i t ω) * G.play.b i (upd i t ω)) with hqb
  have qm : Measurable q := ((G.play.hqm i).comp um).ennreal_ofReal
  set A := ∫⁻ ω in Iᶜ, q ω ∂m with hA
  set C := ∫⁻ ω in Iᶜ, qb ω ∂m with hC
  set Wl := ∫⁻ ω in I, q ω ∂m with hWl
  set Pl := ∫⁻ ω in I, qb ω ∂m with hPl
  have Wsplit : G.play.W σ ρ i t = Wl + A := (lintegral_add_compl q Im).symm
  have Psplit : G.play.Pay σ ρ i t = Pl + C := (lintegral_add_compl qb Im).symm
  have same : ∀ ω ∈ Iᶜ, Function.update (G.bids (upd i t ω)) i
      (g (G.play.b i (upd i t ω))) = G.bids (upd i t ω) := by
    intro ω hω
    have : g (G.play.b i (upd i t ω)) = G.play.b i (upd i t ω) := by
      simp only [hg]; exact if_neg hω
    rw [this]; exact Function.update_eq_self i (G.bids (upd i t ω))
  have low : ∀ ω ∈ I, g (G.play.b i (upd i t ω)) = 0 := fun ω hω => by
    simp only [hg]; exact if_pos hω
  set X := ∫⁻ ω in I, ENNReal.ofReal
      (G.Q i (upd i t ω) (Function.update (G.bids (upd i t ω)) i 0)) ∂m with hX
  have Wg : G.Wg σ ρ g i t = X + A := by
    unfold Rule.Wg
    rw [← lintegral_add_compl _ Im]
    congr 1
    · exact setLIntegral_congr_fun Im fun ω hω => by simp only [low ω hω]
    · exact setLIntegral_congr_fun Im.compl fun ω hω => by simp only [same ω hω]; rfl
  have Pg : G.Pg σ ρ g i t = C := by
    unfold Rule.Pg
    rw [← lintegral_add_compl _ Im]
    have z : ∫⁻ ω in I, ENNReal.ofReal (G.Q i (upd i t ω)
        (Function.update (G.bids (upd i t ω)) i (g (G.play.b i (upd i t ω))))
        * g (G.play.b i (upd i t ω))) ∂m = 0 := by
      rw [setLIntegral_congr_fun (g := fun _ => 0) Im (fun ω hω => by
        simp only [low ω hω, mul_zero, ENNReal.ofReal_zero]), lintegral_zero]
    rw [← hm, z, zero_add]
    refine setLIntegral_congr_fun Im.compl fun ω hω => ?_
    simp only [same ω hω, hqb]
    have : g (G.play.b i (upd i t ω)) = G.play.b i (upd i t ω) := by
      simp only [hg]; exact if_neg hω
    rw [this]; rfl
  have Wl1 : Wl ≤ 1 := (Wsplit ▸ le_self_add : Wl ≤ G.play.W σ ρ i t).trans
    (B77.W_le G.play σ ρ i t)
  have A1 : A ≤ 1 := (Wsplit ▸ le_add_self : A ≤ G.play.W σ ρ i t).trans (B77.W_le G.play σ ρ i t)
  have PlW : ENNReal.ofReal r * Wl ≤ Pl := by
    rw [hWl, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' Im fun ω hω => ?_
    simp only [hq, hqb]
    rw [ENNReal.ofReal_mul (G.play.hq0 _ _), mul_comm]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (le_of_lt hω)) _
  have Cfin : C ≠ ∞ := by
    have bC : C ≤ ENNReal.ofReal r := by
      refine (setLIntegral_mono' (g := fun _ => ENNReal.ofReal r) Im.compl fun ω hω => ?_).trans ?_
      · simp only [hqb]
        refine ENNReal.ofReal_le_ofReal ?_
        exact (mul_le_of_le_one_left (b_nonneg G.play _ _) (G.play.q_le_one _ _)).trans
          (not_lt.1 hω)
      · rw [setLIntegral_const]
        exact mul_le_of_le_one_right' prob_le_one
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top bC
  have key : ENNReal.ofReal r * Wl ≤ ENNReal.ofReal (v t) * Wl := by
    rw [Wg, Pg, Wsplit, Psplit, mul_add, mul_add] at ht
    refine PlW.trans ?_
    refine (ENNReal.add_le_add_iff_right (ENNReal.add_ne_top.2 ⟨mul_fin (v t) A1, Cfin⟩)).1 ?_
    have h1 : Pl + (ENNReal.ofReal (v t) * A + C)
        ≤ ENNReal.ofReal (v t) * X + ENNReal.ofReal (v t) * A + (Pl + C) := by
      rw [add_left_comm]
      exact add_le_add le_add_self le_rfl
    refine h1.trans (ht.trans_eq (by ring))
  have zero : Wl = 0 := by
    by_contra ne
    have fin : Wl ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top Wl1
    have := (ENNReal.mul_le_mul_iff_left ne fin).1 key
    exact absurd ((ENNReal.ofReal_le_ofReal_iff v0.le).1 this) (not_le.2 vr)
  rw [lintegral_indicator Im]; exact zero

lemma no_overbid (hv : JC v a) (h : G.NSR σ ρ v) :
    ∀ᵐ ω ∂(μ σ ρ k), ∀ i, G.play.q i ω ≠ 0 → G.play.b i ω ≤ v (ω.2 i).1 := by
  refine ae_all_iff.2 fun i => ?_
  have Tm : Measurable (fun ω : S × (Fin (k+1) → ℝ × R) => (ω.2 i).1) :=
    measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd)
  have r1 : ∀ r : ℚ, ∀ᵐ ω ∂(μ σ ρ k), v (ω.2 i).1 < r → (r:ℝ) < G.play.b i ω →
      G.play.q i ω = 0 := by
    intro r
    refine of_types σ ρ i ?_ ?_
    · have e : {ω : S × (Fin (k+1) → ℝ × R) | v (ω.2 i).1 < r → (r:ℝ) < G.play.b i ω →
          G.play.q i ω = 0} = ({ω | v (ω.2 i).1 < r} ∩ {ω | (r:ℝ) < G.play.b i ω})ᶜ
            ∪ {ω | G.play.q i ω = 0} := by
        ext ω
        simp only [mem_setOf_eq, mem_union, mem_compl_iff, mem_inter_iff]
        tauto
      rw [e]
      exact ((measurableSet_lt (hv.meas.comp Tm) measurable_const).inter
        (measurableSet_lt measurable_const (G.play.bm i))).compl.union
        (G.play.hqm i (measurableSet_singleton 0))
    · filter_upwards [over_zero G σ ρ hv h i r] with t ht
      by_cases hr : v t < r
      · have um := upd_meas2 (R := R) i t (S := S)
        have z := (lintegral_eq_zero_iff (((G.play.hqm i).comp um).ennreal_ofReal.indicator
          (measurableSet_lt measurable_const ((G.play.bm i).comp um)))).1 (ht hr)
        filter_upwards [z] with ω hω _ hb
        replace hω : {ω | (r:ℝ) < G.play.b i (upd i t ω)}.indicator
            (fun ω => ENNReal.ofReal (G.play.q i (upd i t ω))) ω = 0 := hω
        rw [indicator_of_mem (s := {ω | (r:ℝ) < G.play.b i (upd i t ω)}) hb] at hω
        exact le_antisymm (ENNReal.ofReal_eq_zero.1 hω) (G.play.hq0 _ _)
      · refine ae_of_all _ fun ω hv' => absurd ?_ hr
        simpa only [upd, Function.update_self] using hv'
  filter_upwards [ae_all_iff.2 r1] with ω hω hq
  by_contra hc
  obtain ⟨r, h1, h2⟩ := exists_rat_btwn (not_le.1 hc)
  exact hq (hω r h1 h2)

/-- 1.2: fixed bids. -/
lemma noRegretC (hk : 1 ≤ k) (hv : JC v a) (h : G.NSR σ ρ v) : G.play.NoRegret σ ρ hk v := by
  have vpos := vpos (v := v) hv
  have W1 : ∀ i t, G.play.W σ ρ i t ≤ 1 := B77.W_le G.play σ ρ
  have Wg1 : ∀ g i t, G.Wg σ ρ g i t ≤ 1 := Wg_le_one G σ ρ
  have mul_fin : ∀ (x : ℝ) (w : ℝ≥0∞), w ≤ 1 → ENNReal.ofReal x * w ≠ ∞ :=
    fun x _ hw => mul_fin x hw
  -- fixed bids
  have fixed : ∀ i, ∀ d : ℝ, 0 ≤ d → ∀ᵐ t ∂τ, d < v t →
      ENNReal.ofReal ((v t - d) * G.play.H σ ρ hk i d) + G.play.Pay σ ρ i t
        ≤ ENNReal.ofReal (v t) * G.play.W σ ρ i t := by
    intro i d d0
    filter_upwards [h i (fun _ => d) measurable_const (fun _ _ => d0)] with t ht dv
    have Pe : G.Pg σ ρ (fun _ => d) i t = ENNReal.ofReal d * G.Wg σ ρ (fun _ => d) i t := by
      unfold Rule.Pg Rule.Wg
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun ω => ?_
      rw [ENNReal.ofReal_mul (G.hQ0 _ _ _), mul_comm]
    have Hle : ENNReal.ofReal (G.play.H σ ρ hk i d) ≤ G.Wg σ ρ (fun _ => d) i t := by
      have m : MeasurableSet {ω | G.play.M hk i ω < d} :=
        measurableSet_lt (G.play.Mm hk i) measurable_const
      unfold Play.H
      rw [ofReal_measureReal, ← lintegral_indicator_one m]
      refine lintegral_mono fun ω => ?_
      by_cases hω : G.play.M hk i ω < d
      · rw [indicator_of_mem (show ω ∈ {ω | G.play.M hk i ω < d} from hω)]
        have : G.play.M hk i (upd i t ω) < d := by
          have e : G.play.M hk i (upd i t ω) = G.play.M hk i ω := by
            refine Finset.sup'_congr _ rfl fun j hj => ?_
            have hj' := Finset.ne_of_mem_erase hj
            show G.B j (ω.1, Function.update ω.2 i _ j) = _
            rw [Function.update_of_ne hj']; rfl
          rwa [e]
        rw [G.M_lt hk i _ this]; simp
      · rw [indicator_of_notMem (show ω ∉ {ω | G.play.M hk i ω < d} from hω)]; exact zero_le
    have e : ENNReal.ofReal (v t) = ENNReal.ofReal (v t - d) + ENNReal.ofReal d := by
      rw [← ENNReal.ofReal_add (by linarith) d0, sub_add_cancel]
    rw [Pe] at ht
    have ht' : ENNReal.ofReal (v t - d) * G.Wg σ ρ (fun _ => d) i t + G.play.Pay σ ρ i t
        ≤ ENNReal.ofReal (v t) * G.play.W σ ρ i t := by
      refine (ENNReal.add_le_add_iff_right (mul_fin d _ (Wg1 _ i t))).1 (le_of_eq_of_le ?_ ht)
      rw [e, add_mul, add_right_comm]
    refine le_trans (add_le_add ?_ le_rfl) ht'
    rw [ENNReal.ofReal_mul (by linarith)]
    exact mul_le_mul_right Hle _
  intro i
  have z := fixed i 0 le_rfl
  have dense : ∀ᵐ t ∂τ, ∀ r : ℚ, (0:ℝ) ≤ r → (r:ℝ) < v t →
      ENNReal.ofReal ((v t - r) * G.play.H σ ρ hk i r) + G.play.Pay σ ρ i t
        ≤ ENNReal.ofReal (v t) * G.play.W σ ρ i t := by
    refine ae_all_iff.2 fun r => ?_
    by_cases r0 : (0:ℝ) ≤ r
    · exact (fixed i r r0).mono fun t ht _ => ht
    · exact ae_of_all _ fun t h => absurd h r0
  filter_upwards [dense, z, vpos] with t ht h0 v0 d d0 _ dv
  rcases d0.eq_or_lt with d0' | dpos
  · rw [← d0']; exact h0 v0
  -- approximate `d` from below by rationals, using left continuity of `H`
  have : ∀ n : ℕ, ∃ r : ℚ, max 0 (d - 1/(n+1)) < r ∧ (r:ℝ) < d := fun n =>
    exists_rat_btwn (max_lt dpos (by
      have : (0:ℝ) < 1/(n+1) := by positivity
      linarith))
  choose r hr1 hr2 using this
  have rt : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 d) := by
    have l : Tendsto (fun n : ℕ => d - 1/((n:ℝ)+1)) atTop (𝓝 d) := by
      simpa using (tendsto_const_nhds (x := d)).sub tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le l tendsto_const_nhds
      (fun n => (le_max_right _ _).trans (hr1 n).le) (fun n => (hr2 n).le)
  have Ht : Tendsto (fun n => G.play.H σ ρ hk i (r n)) atTop (𝓝 (G.play.H σ ρ hk i d)) := by
    have mono : Monotone (G.play.H σ ρ hk i) := fun x y h =>
      measureReal_mono fun ω (hω : G.play.M hk i ω < x) => lt_of_lt_of_le hω h
    have bdd : ∀ n, G.play.H σ ρ hk i (r n) ≤ G.play.H σ ρ hk i d := fun n => mono (hr2 n).le
    refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => Eventually.of_forall fun n =>
      (bdd n).trans_lt hc⟩
    -- the sets `M < d - 1/(m+1)` increase to `M < d`
    have U : Tendsto (fun m : ℕ => (μ σ ρ k) {ω | G.play.M hk i ω < d - 1/((m:ℝ)+1)}) atTop
        (𝓝 ((μ σ ρ k) {ω | G.play.M hk i ω < d})) := by
      have e : {ω | G.play.M hk i ω < d}
          = ⋃ m : ℕ, {ω | G.play.M hk i ω < d - 1/((m:ℝ)+1)} := by
        ext ω
        simp only [mem_iUnion]
        constructor
        · intro (hω : G.play.M hk i ω < d)
          obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 hω)
          exact ⟨m, show G.play.M hk i ω < d - 1/((m:ℝ)+1) by linarith⟩
        · rintro ⟨m, hm⟩
          have : (0:ℝ) < 1/((m:ℝ)+1) := by positivity
          exact lt_trans (show G.play.M hk i ω < d - 1/((m:ℝ)+1) from hm) (by linarith)
      rw [e]
      have mn : Monotone fun m : ℕ => {ω | G.play.M hk i ω < d - 1/((m:ℝ)+1)} := by
        intro x y h ω (hω : G.play.M hk i ω < d - 1/((x:ℝ)+1))
        show G.play.M hk i ω < d - 1/((y:ℝ)+1)
        exact lt_of_lt_of_le hω (sub_le_sub_left (Nat.one_div_le_one_div h) d)
      exact tendsto_measure_iUnion_atTop mn
    have U' := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp U
    obtain ⟨m, hm⟩ := (U'.eventually (lt_mem_nhds hc)).exists
    have lt : d - 1/((m:ℝ)+1) < d := by
      have : (0:ℝ) < 1/((m:ℝ)+1) := by positivity
      linarith
    filter_upwards [rt.eventually (lt_mem_nhds lt)] with n hn
    exact lt_of_lt_of_le hm (mono hn.le)
  have lim : Tendsto (fun n => ENNReal.ofReal ((v t - r n) * G.play.H σ ρ hk i (r n))
      + G.play.Pay σ ρ i t) atTop
      (𝓝 (ENNReal.ofReal ((v t - d) * G.play.H σ ρ hk i d) + G.play.Pay σ ρ i t)) :=
    (ENNReal.tendsto_ofReal ((tendsto_const_nhds.sub rt).mul Ht)).add tendsto_const_nhds
  refine le_of_tendsto lim (Eventually.of_forall fun n => ?_)
  exact ht (r n) ((le_max_left _ _).trans (hr1 n).le) ((hr2 n).trans dv)

/-- The integrand of the upward swap to `y`. -/
noncomputable def Phi (v : ℝ → ℝ) (y : ℝ) (i : Fin (k+1)) (ω : S × (Fin (k+1) → ℝ × R)) : ℝ :=
  {ω | G.play.p ω < y}.indicator
    (fun ω => (v (ω.2 i).1 - y) - G.play.q i ω * (v (ω.2 i).1 - G.play.p ω)) ω

lemma T_upd (i : Fin (k+1)) (t : ℝ) (ω : S × (Fin (k+1) → ℝ × R)) : ((upd i t ω).2 i).1 = t := by
  simp only [upd, Function.update_self]

lemma M_upd (hk : 1 ≤ k) (i : Fin (k+1)) (t : ℝ) (ω : S × (Fin (k+1) → ℝ × R)) :
    G.play.M hk i (upd i t ω) = G.play.M hk i ω := by
  refine Finset.sup'_congr _ rfl fun j hj => ?_
  have hj' := Finset.ne_of_mem_erase hj
  show G.B j (ω.1, Function.update ω.2 i _ j) = _
  rw [Function.update_of_ne hj']; rfl

lemma swap_up (hk : 1 ≤ k) (hv : JC v a) (h : G.NSR σ ρ v) (i : Fin (k+1)) :
    ∀ᵐ t ∂τ, ∀ y, 0 ≤ y → ∫ ω, Phi G v y i (upd i t ω) ∂(μ σ ρ k) ≤ 0 := by
  set m := μ σ ρ k with hm
  -- a countable dense set of levels that are not atoms of the rivals' highest bid
  set At : Set ℝ := {y | 0 < m {ω | G.play.M hk i ω = y}} with hAt
  have Atc : At.Countable := Measure.countable_meas_level_set_pos (G.play.Mm hk i)
  obtain ⟨D, Dsub, Dc, Dd⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace (Atᶜ)).exists_countable_dense_subset
  have Dd' : Dense D := fun x => by
    have := (Atc.dense_compl ℝ) x
    exact (closure_minimal Dd isClosed_closure) this
  have key : ∀ᵐ t ∂τ, ∀ d ∈ D, 0 ≤ d → ∫ ω, Phi G v d i (upd i t ω) ∂m ≤ 0 := by
    refine (ae_ball_iff Dc).2 fun d hd => ?_
    by_cases d0 : 0 ≤ d
    swap
    · exact ae_of_all _ fun t h => absurd h d0
    have gm : Measurable (fun x : ℝ => max x d) := measurable_id.max measurable_const
    filter_upwards [h i (fun x => max x d) gm (fun x _ => d0.trans (le_max_right _ _)),
      noRegretC G σ ρ hk hv h i, vpos hv, τ_ae_mem] with t ht h0 v0 tm
    intro _
    set I : Set (S × (Fin (k+1) → ℝ × R)) := {ω | G.play.b i (upd i t ω) < d} with hI
    have um := upd_meas2 (R := R) i t (S := S)
    have Im : MeasurableSet I := measurableSet_lt ((G.play.bm i).comp um) measurable_const
    set q : S × (Fin (k+1) → ℝ × R) → ℝ≥0∞ :=
      fun ω => ENNReal.ofReal (G.play.q i (upd i t ω)) with hq
    set qb : S × (Fin (k+1) → ℝ × R) → ℝ≥0∞ :=
      fun ω => ENNReal.ofReal (G.play.q i (upd i t ω) * G.play.b i (upd i t ω)) with hqb
    have qm : Measurable q := ((G.play.hqm i).comp um).ennreal_ofReal
    set Qy : S × (Fin (k+1) → ℝ × R) → ℝ≥0∞ := fun ω => ENNReal.ofReal
      (G.Q i (upd i t ω) (Function.update (G.bids (upd i t ω)) i d)) with hQy
    set A := ∫⁻ ω in Iᶜ, q ω ∂m with hA
    set C := ∫⁻ ω in Iᶜ, qb ω ∂m with hC
    set Wl := ∫⁻ ω in I, q ω ∂m with hWl
    set Pl := ∫⁻ ω in I, qb ω ∂m with hPl
    set X := ∫⁻ ω in I, Qy ω ∂m with hX
    have Wsplit : G.play.W σ ρ i t = Wl + A := (lintegral_add_compl q Im).symm
    have Psplit : G.play.Pay σ ρ i t = Pl + C := (lintegral_add_compl qb Im).symm
    have same : ∀ ω ∈ Iᶜ, Function.update (G.bids (upd i t ω)) i
        (max (G.play.b i (upd i t ω)) d) = G.bids (upd i t ω) := by
      intro ω hω
      rw [max_eq_left (not_lt.1 hω)]
      exact Function.update_eq_self i (G.bids (upd i t ω))
    have low : ∀ ω ∈ I, max (G.play.b i (upd i t ω)) d = d := fun ω hω =>
      max_eq_right (le_of_lt hω)
    have Wg : G.Wg σ ρ (fun x => max x d) i t = X + A := by
      unfold Rule.Wg
      rw [← lintegral_add_compl _ Im]
      congr 1
      · exact setLIntegral_congr_fun Im fun ω hω => by simp only [low ω hω, hQy]
      · exact setLIntegral_congr_fun Im.compl fun ω hω => by
          simp only [same ω hω]; rfl
    have Pg : G.Pg σ ρ (fun x => max x d) i t = ENNReal.ofReal d * X + C := by
      unfold Rule.Pg
      rw [← lintegral_add_compl _ Im, hX, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1
      · refine setLIntegral_congr_fun Im fun ω hω => ?_
        simp only [low ω hω, hQy]
        rw [ENNReal.ofReal_mul (G.hQ0 _ _ _), mul_comm]
      · refine setLIntegral_congr_fun Im.compl fun ω hω => ?_
        simp only [same ω hω, hqb]
        rw [max_eq_left (not_lt.1 hω)]
        rfl
    have W1 := B77.W_le G.play σ ρ i t
    have Pfin : G.play.Pay σ ρ i t ≠ ∞ := by
      refine ne_top_of_le_ne_top (mul_fin (v t) W1) (le_add_self.trans (h0 0 le_rfl ?_ v0))
      have : ∀ᵐ r ∂(volume.restrict (Ioo (0:ℝ) 1)), 0 ≤ r^(k-1) * v r :=
        (ae_restrict_mem measurableSet_Ioo).mono fun r hr =>
          mul_nonneg (pow_nonneg hr.1.le _) (hv.a0.trans (hv.a_lt hr).le)
      unfold beta
      exact mul_nonneg (by positivity) (integral_nonneg_of_ae this)
    have Cfin : C ≠ ∞ := ne_top_of_le_ne_top Pfin (Psplit ▸ le_add_self)
    have Plfin : Pl ≠ ∞ := ne_top_of_le_ne_top Pfin (Psplit ▸ le_self_add)
    have Afin : A ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top
      ((Wsplit ▸ le_add_self : A ≤ G.play.W σ ρ i t).trans W1)
    have Wlfin : Wl ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top
      ((Wsplit ▸ le_self_add : Wl ≤ G.play.W σ ρ i t).trans W1)
    have Xfin : X ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top
      ((le_self_add.trans_eq Wg.symm).trans (Wg_le_one G σ ρ _ i t))
    have vfin : ∀ {w : ℝ≥0∞}, w ≠ ∞ → ENNReal.ofReal (v t) * w ≠ ∞ :=
      fun hw => ENNReal.mul_ne_top ENNReal.ofReal_ne_top hw
    rw [Wg, Pg, Wsplit, Psplit, mul_add, mul_add] at ht
    have ht1 : ENNReal.ofReal (v t) * X + Pl
        ≤ ENNReal.ofReal (v t) * Wl + ENNReal.ofReal d * X := by
      refine (ENNReal.add_le_add_iff_right (ENNReal.add_ne_top.2 ⟨vfin Afin, Cfin⟩)).1
        (le_of_eq_of_le ?_ (ht.trans_eq ?_))
      · ring
      · ring
    have r := ENNReal.toReal_mono (ENNReal.add_ne_top.2
      ⟨vfin Wlfin, ENNReal.mul_ne_top ENNReal.ofReal_ne_top Xfin⟩) ht1
    rw [ENNReal.toReal_add (vfin Xfin) Plfin, ENNReal.toReal_add (vfin Wlfin)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top Xfin), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal v0.le, ENNReal.toReal_ofReal d0] at r
    -- rewrite the three quantities as integrals over `p < d`
    set J : Set (S × (Fin (k+1) → ℝ × R)) := {ω | G.play.p (upd i t ω) < d} with hJ
    have Jm : MeasurableSet J := measurableSet_lt ((p_meas G.play).comp um) measurable_const
    have JI : J ⊆ I := fun ω hω => lt_of_le_of_lt
      (Finset.le_sup' (fun j => G.play.b j (upd i t ω)) (Finset.mem_univ i)) hω
    have noatom : ∀ᵐ ω ∂m, G.play.M hk i ω ≠ d := by
      have : ¬ 0 < m {ω | G.play.M hk i ω = d} := Dsub hd
      have z : m {ω | G.play.M hk i ω = d} = 0 := by simpa using this
      rw [ae_iff]; simpa using z
    have XJ : X = m J := by
      rw [hX, ← lintegral_indicator Im, ← lintegral_indicator_one Jm]
      refine lintegral_congr_ae ?_
      filter_upwards [noatom] with ω hω
      by_cases hI' : ω ∈ I
      swap
      · rw [indicator_of_notMem hI', indicator_of_notMem (fun c => hI' (JI c))]
      rw [indicator_of_mem hI']
      rcases lt_or_gt_of_ne hω with hM | hM
      · have hM' : G.play.M hk i (upd i t ω) < d := by rwa [M_upd]
        rw [indicator_of_mem (show ω ∈ J from (lt_p G.play hk i _ d).1 ⟨hI', hM'⟩)]
        simp only [hQy, G.M_lt hk i _ hM', ENNReal.ofReal_one, Pi.one_apply]
      · have nJ : ω ∉ J := fun c => by
          have := ((lt_p G.play hk i _ d).2 c).2
          rw [M_upd] at this
          exact absurd this (not_lt.2 hM.le)
        rw [indicator_of_notMem nJ]
        simp only [hQy, ENNReal.ofReal_eq_zero]
        refine le_of_eq (by
          by_contra ne
          have hM' : d < G.play.M hk i (upd i t ω) := by rwa [M_upd]
          obtain ⟨j, hj, hlt⟩ := (Finset.lt_sup'_iff _).1 hM'
          have := G.hQw i (upd i t ω) _ ne j
          rw [Function.update_self, Function.update_of_ne (Finset.ne_of_mem_erase hj)] at this
          exact absurd hlt (not_lt.2 this))
    -- the winner's terms
    have inJ : ∀ (f : ℝ → ℝ) (ω),
        G.play.q i (upd i t ω) * I.indicator (fun _ => (1:ℝ)) ω
          = G.play.q i (upd i t ω) * J.indicator (fun _ => (1:ℝ)) ω := by
      intro _ ω
      by_cases z : G.play.q i (upd i t ω) = 0
      · rw [z, zero_mul, zero_mul]
      have e : G.play.p (upd i t ω) = G.play.b i (upd i t ω) :=
        le_antisymm (Finset.sup'_le _ _ fun j _ => G.play.hqw i _ z j)
          (Finset.le_sup' (fun j => G.play.b j (upd i t ω)) (Finset.mem_univ i))
      have : ω ∈ I ↔ ω ∈ J := by
        show G.play.b i (upd i t ω) < d ↔ G.play.p (upd i t ω) < d
        rw [e]
      by_cases c : ω ∈ I
      · rw [indicator_of_mem c, indicator_of_mem (this.1 c)]
      · rw [indicator_of_notMem c, indicator_of_notMem (mt this.2 c)]
    set f1 : S × (Fin (k+1) → ℝ × R) → ℝ := fun ω => G.play.q i (upd i t ω) with hf1
    set f2 : S × (Fin (k+1) → ℝ × R) → ℝ :=
      fun ω => G.play.q i (upd i t ω) * G.play.b i (upd i t ω) with hf2
    have f1m : Measurable f1 := (G.play.hqm i).comp um
    have f2m : Measurable f2 := f1m.mul ((G.play.bm i).comp um)
    have f10 : ∀ ω, 0 ≤ f1 ω := fun ω => G.play.hq0 _ _
    have f20 : ∀ ω, 0 ≤ f2 ω := fun ω => mul_nonneg (f10 ω) (b_nonneg G.play _ _)
    have Wr : Wl.toReal = ∫ ω in I, f1 ω ∂m :=
      (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ f10) f1m.aestronglyMeasurable).symm
    have Pr : Pl.toReal = ∫ ω in I, f2 ω ∂m :=
      (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ f20) f2m.aestronglyMeasurable).symm
    have Xr : X.toReal = m.real J := by rw [XJ]; rfl
    have i1 : Integrable (fun ω => f1 ω) (m.restrict I) :=
      Integrable.of_bound f1m.aestronglyMeasurable 1 (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (f10 ω)]; exact G.play.q_le_one _ _)
    have i2 : Integrable (fun ω => f2 ω) (m.restrict I) := by
      refine Integrable.of_bound f2m.aestronglyMeasurable d
        ((ae_restrict_mem Im).mono fun ω hω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (f20 ω)]
      exact (mul_le_of_le_one_left (b_nonneg G.play _ _) (G.play.q_le_one _ _)).trans (le_of_lt hω)
    have E : ∫ ω, Phi G v d i (upd i t ω) ∂m
        = (v t - d) * m.real J - (v t * (∫ ω in I, f1 ω ∂m) - ∫ ω in I, f2 ω ∂m) := by
      have i3 : Integrable (fun ω => I.indicator (fun ω => v t * f1 ω - f2 ω) ω) m := by
        rw [integrable_indicator_iff Im]
        exact (i1.const_mul (v t)).sub i2
      have i4 : Integrable (fun ω => J.indicator (fun _ => v t - d) ω) m :=
        (integrable_const _).indicator Jm
      have e : ∀ ω, Phi G v d i (upd i t ω) = J.indicator (fun _ => v t - d) ω
          - I.indicator (fun ω => v t * f1 ω - f2 ω) ω := by
        intro ω
        have w := inJ id ω
        have wp : f2 ω = G.play.q i (upd i t ω) * G.play.p (upd i t ω) := win_p G.play i _
        have : I.indicator (fun ω => v t * f1 ω - f2 ω) ω
            = J.indicator (fun _ => (1:ℝ)) ω
              * (G.play.q i (upd i t ω) * (v t - G.play.p (upd i t ω))) := by
          have e1 : I.indicator (fun ω => v t * f1 ω - f2 ω) ω
              = (v t - G.play.p (upd i t ω))
                * (G.play.q i (upd i t ω) * I.indicator (fun _ => (1:ℝ)) ω) := by
            by_cases c : ω ∈ I
            · rw [indicator_of_mem c, indicator_of_mem c, wp]
              show v t * G.play.q i (upd i t ω) - _ = _
              ring
            · rw [indicator_of_notMem c, indicator_of_notMem c]; ring
          rw [e1, w]; ring
        rw [this]
        unfold Phi
        by_cases c : ω ∈ J
        · rw [indicator_of_mem (show upd i t ω ∈ {ω | G.play.p ω < d} from c),
            indicator_of_mem c, indicator_of_mem c, T_upd]
          ring
        · rw [indicator_of_notMem (show upd i t ω ∉ {ω | G.play.p ω < d} from c),
            indicator_of_notMem c, indicator_of_notMem c]; ring
      rw [integral_congr_ae (ae_of_all _ e), integral_sub i4 i3, integral_indicator_const _ Jm,
        integral_indicator Im, integral_sub (i1.const_mul (v t)) i2, integral_const_mul,
        smul_eq_mul, mul_comm (m.real J)]
    rw [E]
    rw [Wr, Pr, Xr] at r
    linarith
  -- left continuity in `y`
  filter_upwards [key, τ_ae_mem] with t ht tm y y0
  rcases y0.eq_or_lt with y0' | ypos
  · have z : ∀ ω, Phi G v y i (upd i t ω) = 0 := fun ω =>
      indicator_of_notMem (fun (c : G.play.p (upd i t ω) < y) =>
        absurd (y0' ▸ c) (not_lt.2 (p_nonneg G.play _))) _
    simp only [z, integral_zero, le_refl]
  have : ∀ n : ℕ, ∃ d ∈ D, d ∈ Ioo (max 0 (y - 1/(n+1))) y := fun n =>
    Dd'.exists_between (max_lt ypos (by
      have : (0:ℝ) < 1/(n+1) := by positivity
      linarith))
  choose d dD dI using this
  have dt : Tendsto d atTop (𝓝 y) := by
    have l : Tendsto (fun n : ℕ => y - 1/((n:ℝ)+1)) atTop (𝓝 y) := by
      simpa using (tendsto_const_nhds (x := y)).sub tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le l tendsto_const_nhds
      (fun n => (le_max_right _ _).trans (dI n).1.le) (fun n => (dI n).2.le)
  have um := upd_meas2 (R := R) i t (S := S)
  have Phim : ∀ z, Measurable (fun ω => Phi G v z i (upd i t ω)) := by
    intro z
    have : Measurable (Phi G v z i) := by
      refine Measurable.indicator ?_ (measurableSet_lt (p_meas G.play) measurable_const)
      have Tm : Measurable (fun ω : S × (Fin (k+1) → ℝ × R) => v (ω.2 i).1) :=
        hv.meas.comp (measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd))
      exact (Tm.sub_const z).sub ((G.play.hqm i).mul (Tm.sub (p_meas G.play)))
    exact this.comp um
  have lim : Tendsto (fun n => ∫ ω, Phi G v (d n) i (upd i t ω) ∂m) atTop
      (𝓝 (∫ ω, Phi G v y i (upd i t ω) ∂m)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (|v t| + y) + (|v t| + y))
      (fun n => (Phim _).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
    · have dy : d n < y := (dI n).2
      have d0 : 0 < d n := (le_max_left _ _).trans_lt (dI n).1
      rw [Real.norm_eq_abs]
      unfold Phi
      by_cases c : upd i t ω ∈ {ω | G.play.p ω < d n}
      swap
      · rw [indicator_of_notMem c, abs_zero]; have := abs_nonneg (v t); linarith
      rw [indicator_of_mem c, T_upd]
      have pd : G.play.p (upd i t ω) < d n := c
      have p0 := p_nonneg G.play (upd i t ω)
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · exact (abs_sub _ _).trans (add_le_add le_rfl (by rw [abs_of_pos d0]; exact dy.le))
      · rw [abs_mul, abs_of_nonneg (G.play.hq0 _ _)]
        refine (mul_le_of_le_one_left (abs_nonneg _) (G.play.q_le_one _ _)).trans ?_
        exact (abs_sub _ _).trans (add_le_add le_rfl (by rw [abs_of_nonneg p0]; linarith))
    · unfold Phi
      by_cases c : G.play.p (upd i t ω) < y
      · rw [indicator_of_mem (show upd i t ω ∈ {ω | G.play.p ω < y} from c)]
        have ev : ∀ᶠ n in atTop, G.play.p (upd i t ω) < d n := dt.eventually (lt_mem_nhds c)
        refine Tendsto.congr' (f₁ := fun n => (v t - d n)
          - G.play.q i (upd i t ω) * (v t - G.play.p (upd i t ω))) ?_ ?_
        · filter_upwards [ev] with n hn
          rw [indicator_of_mem (show upd i t ω ∈ {ω | G.play.p ω < d n} from hn), T_upd]
        · rw [T_upd]; exact (tendsto_const_nhds.sub dt).sub tendsto_const_nhds
      · rw [indicator_of_notMem (show upd i t ω ∉ {ω | G.play.p ω < y} from c)]
        refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
        exact (indicator_of_notMem (s := {ω | G.play.p ω < d n}) (a := upd i t ω)
          (fun (h' : G.play.p (upd i t ω) < d n) => c (h'.trans (dI n).2)) _).symm
  exact le_of_tendsto lim (Eventually.of_forall fun n =>
    ht (d n) (dD n) ((le_max_left _ _).trans (dI n).1.le))


lemma T_pres (i : Fin (k+1)) :
    MeasurePreserving (fun ω : S × (Fin (k+1) → ℝ × R) => (ω.2 i).1) (μ σ ρ k) τ :=
  type_pres σ ρ i

lemma T_ae (i : Fin (k+1)) :
    ∀ᵐ ω ∂(μ σ ρ k), (ω.2 i).1 ∈ Ioo (0:ℝ) 1 :=
  (T_pres σ ρ i).quasiMeasurePreserving.ae τ_ae_mem

lemma vT_int (hv : JC v a) (i : Fin (k+1)) :
    Integrable (fun ω : S × (Fin (k+1) → ℝ × R) => v (ω.2 i).1) (μ σ ρ k) :=
  (T_pres σ ρ i).integrable_comp_of_integrable (show Integrable v τ from hv.int)

lemma Phi_int (hv : JC v a) {y : ℝ} (y0 : 0 ≤ y) (i : Fin (k+1)) :
    Integrable (Phi G v y i) (μ σ ρ k) := by
  have vT := vT_int σ ρ hv i
  have m : Measurable (Phi G v y i) := by
    refine Measurable.indicator ?_ (measurableSet_lt (p_meas G.play) measurable_const)
    have Tm : Measurable (fun ω : S × (Fin (k+1) → ℝ × R) => v (ω.2 i).1) :=
      hv.meas.comp (measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd))
    exact (Tm.sub_const y).sub ((G.play.hqm i).mul (Tm.sub (p_meas G.play)))
  refine Integrable.mono' (g := fun ω => (|v (ω.2 i).1| + y) + (|v (ω.2 i).1| + y))
    ((vT.abs.add (integrable_const y)).add (vT.abs.add (integrable_const y)))
    m.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs]
  unfold Phi
  by_cases c : ω ∈ {ω | G.play.p ω < y}
  swap
  · rw [indicator_of_notMem c, abs_zero]; have := abs_nonneg (v (ω.2 i).1); linarith
  rw [indicator_of_mem c]
  have py : G.play.p ω < y := c
  have p0 := p_nonneg G.play ω
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · exact (abs_sub _ _).trans (add_le_add le_rfl (by rw [abs_of_nonneg y0]))
  · rw [abs_mul, abs_of_nonneg (G.play.hq0 _ _)]
    refine (mul_le_of_le_one_left (abs_nonneg _) (G.play.q_le_one _ _)).trans ?_
    exact (abs_sub _ _).trans (add_le_add le_rfl (by rw [abs_of_nonneg p0]; exact py.le))

lemma swap_int (hk : 1 ≤ k) (hv : JC v a) (h : G.NSR σ ρ v) {y : ℝ} (y0 : 0 ≤ y)
    (i : Fin (k+1)) : ∫ ω, Phi G v y i ω ∂(μ σ ρ k) ≤ 0 := by
  have U := upd_pres_μ σ ρ (k := k) i
  have Φi := Phi_int G σ ρ hv y0 i
  have Ui : Integrable (fun w : ℝ × (S × (Fin (k+1) → ℝ × R)) => Phi G v y i (upd i w.1 w.2))
      (τ.prod (μ σ ρ k)) := U.integrable_comp_of_integrable Φi
  have e : ∫ ω, Phi G v y i ω ∂(μ σ ρ k)
      = ∫ t, ∫ ω, Phi G v y i (upd i t ω) ∂(μ σ ρ k) ∂τ := by
    rw [← integral_prod _ Ui]
    have := integral_map (μ := τ.prod (μ σ ρ k)) U.measurable.aemeasurable (f := Phi G v y i)
      (by rw [U.map_eq]; exact Φi.aestronglyMeasurable)
    rw [U.map_eq] at this
    exact this
  rw [e]
  refine integral_nonpos_of_ae ?_
  filter_upwards [swap_up G σ ρ hk hv h i] with t ht
  exact ht y y0

/-- Losers' surplus over `a`, the winner counted out. -/
noncomputable def Los (v : ℝ → ℝ) (a : ℝ) (ω : S × (Fin (k+1) → ℝ × R)) : ℝ :=
  ∑ i, (1 - G.play.q i ω) * (v (ω.2 i).1 - a)

lemma sum_Phi (v : ℝ → ℝ) (a y : ℝ) (ω : S × (Fin (k+1) → ℝ × R)) :
    ∑ i, Phi G v y i ω = {ω | G.play.p ω < y}.indicator
      (fun ω => Los G v a ω - k * (y - a) - (y - G.play.p ω)) ω := by
  unfold Phi Los
  by_cases c : ω ∈ {ω | G.play.p ω < y}
  swap
  · simp only [indicator_of_notMem c, Finset.sum_const_zero]
  simp only [indicator_of_mem c]
  have q1 : ∑ i, G.play.q i ω = 1 := G.play.hq1 ω
  have e : ∀ i : Fin (k+1), (v (ω.2 i).1 - y) - G.play.q i ω * (v (ω.2 i).1 - G.play.p ω)
      = (1 - G.play.q i ω) * (v (ω.2 i).1 - a) + (a - y) + G.play.q i ω * (G.play.p ω - a) := by
    intro i; ring
  rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, q1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

lemma Los_int (hv : JC v a) : Integrable (Los G v a) (μ σ ρ k) := by
  refine integrable_finsetSum _ fun i _ => ?_
  exact ((vT_int σ ρ hv i).sub (integrable_const a)).bdd_mul (c := 1)
    ((measurable_const.sub (G.play.hqm i)).aestronglyMeasurable) (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_le]
      have := G.play.hq0 i ω
      have := G.play.q_le_one i ω
      constructor <;> linarith)

lemma Los_nonneg (hv : JC v a) : ∀ᵐ ω ∂(μ σ ρ k), 0 ≤ Los G v a ω := by
  filter_upwards [ae_all_iff.2 (T_ae σ ρ (k := k))] with ω hω
  refine Finset.sum_nonneg fun i _ => mul_nonneg ?_ ?_
  · linarith [G.play.q_le_one i ω]
  · linarith [hv.a_lt (hω i)]

/-- `P(p < z)`. -/
noncomputable def Fp (z : ℝ) : ℝ := (μ σ ρ k).real {ω | G.play.p ω < z}

lemma Fp_mono : Monotone (Fp G σ ρ) := fun _ _ h =>
  measureReal_mono fun _ hω => lt_of_lt_of_le hω h

lemma Fp_nonneg (z) : 0 ≤ Fp G σ ρ z := measureReal_nonneg

lemma Ep_eq {y : ℝ} (y0 : 0 ≤ y) :
    ∫ ω, {ω | G.play.p ω < y}.indicator (fun ω => y - G.play.p ω) ω ∂(μ σ ρ k)
      = ∫ z in (0:ℝ)..y, Fp G σ ρ z := by
  set m := μ σ ρ k with hm
  have pm := p_meas G.play
  have e : ∀ ω, {ω | G.play.p ω < y}.indicator (fun ω => y - G.play.p ω) ω
      = ∫ z in Ioc 0 y, (Ioi (G.play.p ω)).indicator (fun _ => (1:ℝ)) z := by
    intro ω
    have p0 := p_nonneg G.play ω
    rw [integral_indicator_const _ measurableSet_Ioi, smul_eq_mul, mul_one,
      measureReal_restrict_apply measurableSet_Ioi]
    have : Ioi (G.play.p ω) ∩ Ioc 0 y = Ioc (G.play.p ω) y := by
      ext z
      simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
      constructor
      · exact fun h => ⟨h.1, h.2.2⟩
      · exact fun h => ⟨h.1, p0.trans_lt h.1, h.2⟩
    rw [this, Real.volume_real_Ioc]
    by_cases hω : G.play.p ω < y
    · rw [indicator_of_mem (show ω ∈ {ω | G.play.p ω < y} from hω), max_eq_left (by linarith)]
    · rw [indicator_of_notMem (show ω ∉ {ω | G.play.p ω < y} from hω),
        max_eq_right (by linarith [not_lt.1 hω])]
  have A : MeasurableSet {w : (S × (Fin (k+1) → ℝ × R)) × ℝ | G.play.p w.1 < w.2} :=
    measurableSet_lt (pm.comp measurable_fst) measurable_snd
  have I : Integrable (Function.uncurry fun (ω : S × (Fin (k+1) → ℝ × R)) (z : ℝ) =>
      (Ioi (G.play.p ω)).indicator (fun _ => (1:ℝ)) z) (m.prod (volume.restrict (Ioc 0 y))) :=
    (integrable_const (1:ℝ)).indicator A
  rw [integral_congr_ae (ae_of_all _ e), integral_integral_swap I,
    intervalIntegral.integral_of_le y0]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have s : MeasurableSet {ω | G.play.p ω < z} := measurableSet_lt pm measurable_const
  show ∫ ω, {ω | G.play.p ω < z}.indicator (fun _ => (1:ℝ)) ω ∂m = m.real {ω | G.play.p ω < z}
  rw [integral_indicator_const _ s, smul_eq_mul, mul_one]

/-- The summed swap condition at level `y`. -/
lemma swap_sum (hk : 1 ≤ k) (hv : JC v a) (h : G.NSR σ ρ v) {y : ℝ} (y0 : 0 ≤ y) :
    ∫ ω, {ω | G.play.p ω < y}.indicator (Los G v a) ω ∂(μ σ ρ k)
      ≤ k * (y - a) * Fp G σ ρ y + ∫ z in (0:ℝ)..y, Fp G σ ρ z := by
  set m := μ σ ρ k with hm
  set J : Set (S × (Fin (k+1) → ℝ × R)) := {ω | G.play.p ω < y} with hJ
  have Jm : MeasurableSet J := measurableSet_lt (p_meas G.play) measurable_const
  have i1 : Integrable (J.indicator (Los G v a)) m := (Los_int G σ ρ hv).indicator Jm
  have i2 : Integrable (J.indicator fun _ => (k:ℝ) * (y - a)) m :=
    (integrable_const _).indicator Jm
  have i3 : Integrable (J.indicator fun ω => y - G.play.p ω) m := by
    refine Integrable.of_bound ((measurable_const.sub (p_meas G.play)).indicator
      Jm).aestronglyMeasurable y (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs]
    by_cases c : ω ∈ J
    · rw [indicator_of_mem c, abs_of_nonneg (sub_nonneg.2 (le_of_lt c))]
      linarith [p_nonneg G.play ω]
    · rw [indicator_of_notMem c, abs_zero]; exact y0
  have le : ∫ ω, ∑ i, Phi G v y i ω ∂m ≤ 0 := by
    rw [integral_finsetSum _ fun i _ => Phi_int G σ ρ hv y0 i]
    exact Finset.sum_nonpos fun i _ => swap_int G σ ρ hk hv h y0 i
  have e : ∀ ω, ∑ i, Phi G v y i ω = J.indicator (Los G v a) ω
      - J.indicator (fun _ => (k:ℝ) * (y - a)) ω
      - J.indicator (fun ω => y - G.play.p ω) ω := by
    intro ω
    rw [sum_Phi G v a y ω]
    by_cases c : ω ∈ J
    · simp only [← hJ, indicator_of_mem c]
    · simp only [← hJ, indicator_of_notMem c, sub_zero]
  have i12 : Integrable (fun ω => J.indicator (Los G v a) ω
      - J.indicator (fun _ => (k:ℝ) * (y - a)) ω) m := i1.sub i2
  rw [integral_congr_ae (ae_of_all _ e), integral_sub i12 i3, integral_sub i1 i2,
    integral_indicator_const _ Jm, Ep_eq G σ ρ y0, smul_eq_mul] at le
  unfold Fp
  rw [← hm, ← hJ]
  unfold Fp at le
  rw [← hm] at le
  linarith

/-- 1.4: the price is above `a`. -/
lemma Fp_floor (hk : 1 ≤ k) (hv : JC v a) (h : G.NSR σ ρ v) {y : ℝ} (y0 : 0 ≤ y) (ya : y < a) :
    Fp G σ ρ y = 0 := by
  have f0 : Fp G σ ρ 0 = 0 := by
    have : {ω | G.play.p ω < 0} = ∅ := eq_empty_of_forall_notMem fun ω (hω : G.play.p ω < 0) =>
      absurd hω (not_lt.2 (p_nonneg G.play ω))
    unfold Fp
    rw [this, measureReal_empty]
  refine gron (c := (k:ℝ)) (Fp_mono G σ ρ) (Fp_nonneg G σ ρ) (by exact_mod_cast hk) f0
    (fun y y0 ya => ?_) y0 ya
  have s := swap_sum G σ ρ hk hv h y0
  have nn : 0 ≤ ∫ ω, {ω | G.play.p ω < y}.indicator (Los G v a) ω ∂(μ σ ρ k) := by
    refine integral_nonneg_of_ae ((Los_nonneg G σ ρ hv).mono fun ω hω => ?_)
    exact indicator_apply_nonneg fun _ => hω
  nlinarith

lemma Fp_a (hk : 1 ≤ k) (hv : JC v a) (h : G.NSR σ ρ v) : Fp G σ ρ a = 0 := by
  have U : {ω | G.play.p ω < a} ⊆ ⋃ n : ℕ, {ω | G.play.p ω < a - 1/(n+1)} := by
    intro ω (hω : G.play.p ω < a)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hω)
    exact mem_iUnion.2 ⟨n, show G.play.p ω < a - 1/(n+1) by linarith⟩
  have z : (μ σ ρ k) {ω | G.play.p ω < a} = 0 := by
    refine measure_mono_null U (measure_iUnion_null fun n => ?_)
    set y := a - 1/((n:ℝ)+1) with hy
    have ya : y < a := by
      have : (0:ℝ) < 1/((n:ℝ)+1) := by positivity
      linarith
    by_cases y0 : 0 ≤ y
    · exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 (Fp_floor G σ ρ hk hv h y0 ya)
    · have : {ω | G.play.p ω < y} = ∅ := eq_empty_of_forall_notMem fun ω (hω : G.play.p ω < y) =>
        y0 ((p_nonneg G.play ω).trans hω.le)
      rw [this, measure_empty]
  unfold Fp; rw [measureReal_def, z, ENNReal.toReal_zero]

lemma int_Fp_a (hk : 1 ≤ k) (hv : JC v a) (h : G.NSR σ ρ v) (x : ℝ) :
    ∫ z in (0:ℝ)..(a+x), Fp G σ ρ z = ∫ z in (0:ℝ)..x, Fp G σ ρ (a+z) := by
  have ii : ∀ p q : ℝ, IntervalIntegrable (Fp G σ ρ) volume p q :=
    fun p q => (Fp_mono G σ ρ).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii 0 a) (ii a (a+x))]
  have z : ∫ z in (0:ℝ)..a, Fp G σ ρ z = 0 := by
    refine intervalIntegral.integral_zero_ae (ae_of_all _ fun z hz => ?_)
    rw [uIoc_of_le hv.a0] at hz
    exact le_antisymm (Fp_a G σ ρ hk hv h ▸ Fp_mono G σ ρ hz.2) (Fp_nonneg G σ ρ z)
  rw [z, zero_add, intervalIntegral.integral_comp_add_left (Fp G σ ρ) a, add_zero]

/-- 1.4, strict: `p > a` almost surely. -/
lemma p_gt (hk : 1 ≤ k) (hv : JC v a) (h : G.NSR σ ρ v) :
    ∀ᵐ ω ∂(μ σ ρ k), a < G.play.p ω := by
  set m := μ σ ρ k with hm
  set J : Set (S × (Fin (k+1) → ℝ × R)) := {ω | G.play.p ω ≤ a} with hJ
  have Jm : MeasurableSet J := measurableSet_le (p_meas G.play) measurable_const
  have nn := Los_nonneg G σ ρ hv
  have le : ∀ n : ℕ, ∫ ω, J.indicator (Los G v a) ω ∂m ≤ ((k:ℝ) + 1) * (1/((n:ℝ)+1)) := by
    intro n
    set x : ℝ := 1/((n:ℝ)+1) with hx
    have x0 : 0 < x := by positivity
    have y0 : 0 ≤ a + x := add_nonneg hv.a0 x0.le
    have s := swap_sum G σ ρ hk hv h y0
    rw [int_Fp_a G σ ρ hk hv h, add_sub_cancel_left] at s
    have F1 : ∀ z, Fp G σ ρ z ≤ 1 := fun z => measureReal_le_one
    have i1 : (k:ℝ) * x * Fp G σ ρ (a+x) ≤ k * x :=
      mul_le_of_le_one_right (by positivity) (F1 _)
    have i2 : ∫ z in (0:ℝ)..x, Fp G σ ρ (a+z) ≤ x := by
      have mono : Monotone (fun z => Fp G σ ρ (a+z)) := fun _ _ h =>
        Fp_mono G σ ρ (by linarith)
      refine (intervalIntegral.integral_mono_on x0.le mono.intervalIntegrable
        intervalIntegrable_const (fun z _ => F1 _)).trans_eq ?_
      simp
    have mono : ∫ ω, J.indicator (Los G v a) ω ∂m
        ≤ ∫ ω, {ω | G.play.p ω < a + x}.indicator (Los G v a) ω ∂m := by
      refine integral_mono_ae ((Los_int G σ ρ hv).indicator Jm)
        ((Los_int G σ ρ hv).indicator (measurableSet_lt (p_meas G.play) measurable_const))
        (nn.mono fun ω hω => ?_)
      by_cases c : ω ∈ J
      · have c' : ω ∈ {ω | G.play.p ω < a + x} := by
          have : G.play.p ω ≤ a := c
          exact show G.play.p ω < a + x by linarith
        rw [indicator_of_mem c, indicator_of_mem c']
      · rw [indicator_of_notMem c]
        exact indicator_apply_nonneg fun _ => hω
    linarith
  have zero : ∫ ω, J.indicator (Los G v a) ω ∂m = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae (nn.mono fun ω hω =>
      indicator_apply_nonneg fun _ => hω))
    have : Tendsto (fun n : ℕ => ((k:ℝ) + 1) * (1/((n:ℝ)+1))) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ((k:ℝ)+1)
    exact ge_of_tendsto this (Eventually.of_forall le)
  have z := (integral_eq_zero_iff_of_nonneg_ae (nn.mono fun ω hω =>
    indicator_apply_nonneg fun _ => hω) ((Los_int G σ ρ hv).indicator Jm)).1 zero
  filter_upwards [z, ae_all_iff.2 (T_ae σ ρ (k := k))] with ω hω ht
  by_contra c
  have cJ : ω ∈ J := not_lt.1 c
  rw [indicator_of_mem cJ] at hω
  -- some bidder loses with positive probability and has a value above `a`
  have pos : ∀ i, 0 ≤ (1 - G.play.q i ω) * (v (ω.2 i).1 - a) := fun i =>
    mul_nonneg (by linarith [G.play.q_le_one i ω]) (by linarith [hv.a_lt (ht i)])
  have each := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => pos i).1 hω
  have q1 : ∀ i, G.play.q i ω = 1 := fun i => by
    rcases mul_eq_zero.1 (each i (Finset.mem_univ i)) with h' | h'
    · linarith
    · linarith [hv.a_lt (ht i)]
  have s : ∑ i, G.play.q i ω = 1 := G.play.hq1 ω
  simp only [q1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at s
  have : k + 1 = 1 := by exact_mod_cast s
  omega


end B77B
end
end PlayC

section PriceB
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace B77B

/-- The analytic core of the price bound. `mu x = P(p < a + x) / (k+1)`, `V = v - a`. -/
theorem price_core {k : ℕ} (hk : 1 ≤ k) {V mu : ℝ → ℝ}
    (Vmono : MonotoneOn V (Ioo 0 1)) (V0 : ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ V t)
    (Vint : IntegrableOn V (Ioo 0 1))
    (Vrc : ∀ t ∈ Ioo (0:ℝ) 1, ContinuousWithinAt V (Ici t) t)
    (mm : Monotone mu) (m0 : ∀ z, 0 ≤ mu z) (m1 : ∀ z, mu z ≤ 1/((k:ℝ)+1))
    (mz : ∀ z ≤ 0, mu z = 0)
    (mlc : ∀ z, Tendsto mu (𝓝[<] z) (𝓝 (mu z))) (mlim : Tendsto mu (𝓝[>] 0) (𝓝 0))
    (h : ∀ x, 0 < x → (k:ℝ) * ((∫ r in (0:ℝ)..(mu x), V r) - x * mu x) ≤ ∫ z in (0:ℝ)..x, mu z)
    {x : ℝ} (x0 : 0 < x) {s : ℝ} (s0 : 0 < s) (sm : s ≤ mu x) :
    (k:ℝ) / ((k:ℝ)+1) * s ^ (-((k:ℝ) / ((k:ℝ)+1)))
      * (∫ r in (0:ℝ)..s, V r * r ^ (-(1 / ((k:ℝ)+1)))) ≤ x := by
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  set N : ℝ := (k:ℝ)+1 with hN
  have N0 : 0 < N := by positivity
  set β : ℝ := 1/N with hβ
  have β0 : 0 < β := by positivity
  have β1 : β < 1 := by rw [hβ, div_lt_one N0]; linarith
  set m := mu x with hm
  have m01 : 0 < m := s0.trans_le sm
  have mlt : m < 1 := by
    refine lt_of_le_of_lt (m1 x) ?_
    rw [div_lt_one N0]; linarith
  -- the generalised inverse of `mu`
  set g : ℝ → ℝ := fun r => sInf {z | 0 ≤ z ∧ min r m ≤ mu z} with hg
  have ne : ∀ r, {z | 0 ≤ z ∧ min r m ≤ mu z}.Nonempty := fun r => ⟨x, x0.le, min_le_right _ _⟩
  have bb : ∀ r, BddBelow {z | 0 ≤ z ∧ min r m ≤ mu z} := fun r => ⟨0, fun z hz => hz.1⟩
  have gmono : Monotone g := fun r r' rr =>
    csInf_le_csInf (bb r) (ne r') fun z hz => ⟨hz.1, (min_le_min_right _ rr).trans hz.2⟩
  have g0 : ∀ r, 0 ≤ g r := fun r => le_csInf (ne r) fun z hz => hz.1
  have gx : ∀ r, g r ≤ x := fun r => csInf_le (bb r) ⟨x0.le, min_le_right _ _⟩
  have glt : ∀ r, 0 < r → r ≤ m → ∀ z, z < g r → mu z < r := by
    intro r r0 rm z hz
    by_contra c
    rcases lt_or_ge z 0 with z0 | z0
    · rw [mz z z0.le] at c; exact c r0
    · exact absurd (csInf_le (bb r) ⟨z0, (min_le_left _ _).trans (not_lt.1 c)⟩) (not_le.2 hz)
  have gge : ∀ r, r ≤ m → ∀ z, g r < z → r ≤ mu z := by
    intro r rm z hz
    obtain ⟨w, hw, wz⟩ := exists_lt_of_csInf_lt (ne r) hz
    rw [min_eq_left rm] at hw
    exact hw.2.trans (mm wz.le)
  have gat : ∀ r, r ≤ m → 0 < r → mu (g r) ≤ r := by
    intro r rm r0
    refine le_of_tendsto (mlc (g r)) ?_
    exact eventually_nhdsWithin_of_forall fun z hz => (glt r r0 rm z hz).le
  have mi : ∀ p q : ℝ, IntervalIntegrable mu volume p q := fun p q => mm.intervalIntegrable
  have gi : ∀ p q : ℝ, IntervalIntegrable g volume p q := fun p q => gmono.intervalIntegrable
  -- Young's identity
  have young : ∀ r, 0 < r → r ≤ m →
      (∫ z in (0:ℝ)..(g r), mu z) + ∫ u in (0:ℝ)..r, g u = r * g r := by
    intro r r0 rm
    set X := g r with hX
    have X0 : 0 ≤ X := g0 r
    set A : Set (ℝ × ℝ) := {w | w.2 < g w.1} with hA
    have Am : MeasurableSet A := measurableSet_lt measurable_snd
      (gmono.measurable.comp measurable_fst)
    have I : Integrable (Function.uncurry fun (u : ℝ) (z : ℝ) => A.indicator (fun _ => (1:ℝ)) (u, z))
        ((volume.restrict (Ioc 0 r)).prod (volume.restrict (Ioc 0 X))) :=
      (integrable_const (1:ℝ)).indicator Am
    have sw := integral_integral_swap I
    have L : ∫ u in (0:ℝ)..r, g u
        = ∫ u in Ioc 0 r, ∫ z in Ioc 0 X, A.indicator (fun _ => (1:ℝ)) (u, z) := by
      rw [intervalIntegral.integral_of_le r0.le]
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
      have e : (fun z => A.indicator (fun _ => (1:ℝ)) (u, z))
          = (Iio (g u)).indicator (fun _ => 1) := by
        funext z
        simp only [hA, indicator_apply, mem_setOf_eq, mem_Iio]
      have gu : g u ≤ X := gmono hu.2
      have s : Iio (g u) ∩ Ioc 0 X = Ioo 0 (g u) := by
        ext z
        simp only [mem_inter_iff, mem_Iio, mem_Ioc, mem_Ioo]
        constructor
        · exact fun c => ⟨c.2.1, c.1⟩
        · exact fun c => ⟨c.2, c.1, (c.2.trans_le gu).le⟩
      show g u = ∫ z in Ioc 0 X, A.indicator (fun _ => (1:ℝ)) (u, z)
      rw [e, integral_indicator_const _ measurableSet_Iio, smul_eq_mul, mul_one,
        measureReal_restrict_apply measurableSet_Iio, s, Real.volume_real_Ioo_of_le (g0 u),
        sub_zero]
    have R : ∫ z in Ioc 0 X, ∫ u in Ioc 0 r, A.indicator (fun _ => (1:ℝ)) (u, z)
        = ∫ z in Ioc 0 X, (r - mu z) := by
      have nX : ∀ᵐ z ∂(volume.restrict (Ioc (0:ℝ) X)), z ≠ X :=
        ae_restrict_of_ae (by simp [ae_iff, measure_singleton])
      have nc : ∀ᵐ z ∂(volume.restrict (Ioc (0:ℝ) X)), ContinuousAt mu z := by
        refine ae_restrict_of_ae ?_
        rw [ae_iff]
        exact mm.countable_not_continuousAt.measure_zero _
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc, nX, nc] with z hz zX zc
      have zlt : z < X := lt_of_le_of_ne hz.2 zX
      have mzr : mu z < r := glt r r0 rm z zlt
      have mz0 : 0 ≤ mu z := m0 z
      have e : (fun u => A.indicator (fun _ => (1:ℝ)) (u, z))
          = {u | z < g u}.indicator (fun _ => 1) := by
        funext u
        simp only [hA, indicator_apply, mem_setOf_eq]
      have s : {u | z < g u} ∩ Ioc 0 r = Ioc (mu z) r := by
        ext u
        constructor
        · rintro ⟨c, u0, u2⟩
          exact ⟨glt u u0 (u2.trans rm) z c, u2⟩
        · rintro ⟨u1, u2⟩
          refine ⟨?_, mz0.trans_lt u1, u2⟩
          show z < g u
          by_contra c
          have : u ≤ mu z := by
            refine ge_of_tendsto (zc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi z))) ?_
            exact eventually_nhdsWithin_of_forall fun y (hy : z < y) =>
              gge u (u2.trans rm) y ((not_lt.1 c).trans_lt hy)
          exact absurd this (not_le.2 u1)
      have mg : MeasurableSet {u | z < g u} := measurableSet_lt measurable_const gmono.measurable
      rw [e, integral_indicator_const _ mg, smul_eq_mul, mul_one, measureReal_restrict_apply mg, s,
        Real.volume_real_Ioc_of_le mzr.le]
    rw [L]
    refine (congrArg _ (sw.trans R)).trans ?_
    rw [← intervalIntegral.integral_of_le X0, intervalIntegral.integral_sub
      intervalIntegrable_const (mi 0 X), intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    ring
  -- integrability of `V`
  have Vi : ∀ u, 0 ≤ u → u < 1 → IntervalIntegrable V volume 0 u := by
    intro u u0 u1
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le u0]
    exact Vint.mono_set (Ioo_subset_Ioo le_rfl u1.le)
  -- averages of `V` increase
  have avg : ∀ r M, 0 < r → r ≤ M → M < 1 → M * (∫ u in (0:ℝ)..r, V u)
      ≤ r * ∫ u in (0:ℝ)..M, V u := by
    intro r M r0 rM M1
    have r1 : r < 1 := rM.trans_lt M1
    have rI : r ∈ Ioo (0:ℝ) 1 := ⟨r0, r1⟩
    have i0 := Vi r r0.le r1
    have i1 : IntervalIntegrable V volume r M := (Vi r r0.le r1).symm.trans
      (Vi M (r0.le.trans rM) M1)
    have up : ∫ u in (0:ℝ)..r, V u ≤ r * V r := by
      refine (intervalIntegral.integral_mono_on_of_le_Ioo r0.le i0 intervalIntegrable_const
        (g := fun _ => V r) fun u hu => Vmono ⟨hu.1, hu.2.trans r1⟩ rI hu.2.le).trans_eq ?_
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    have lo : (M - r) * V r ≤ ∫ u in r..M, V u := by
      have := intervalIntegral.integral_mono_on_of_le_Ioo rM intervalIntegrable_const i1
        (f := fun _ => V r) fun u hu => Vmono rI ⟨r0.trans hu.1, hu.2.trans M1⟩ hu.1.le
      rwa [intervalIntegral.integral_const, smul_eq_mul] at this
    rw [← intervalIntegral.integral_add_adjacent_intervals i0 i1]
    have a := mul_le_mul_of_nonneg_left up (sub_nonneg.2 rM)
    have b := mul_le_mul_of_nonneg_left lo r0.le
    nlinarith
  -- the key inequality
  have key : ∀ r, 0 < r → r ≤ m →
      (k:ℝ) * (∫ u in (0:ℝ)..r, V u) + (∫ u in (0:ℝ)..r, g u) ≤ N * (r * g r) := by
    intro r r0 rm
    have step : ∀ z, g r < z →
        (k:ℝ) * ((∫ u in (0:ℝ)..r, V u) - z * r) ≤ ∫ y in (0:ℝ)..z, mu y := by
      intro z hz
      have z0 : 0 < z := (g0 r).trans_lt hz
      have rz : r ≤ mu z := gge r rm z hz
      set M := mu z with hM
      have M1 : M < 1 := by
        refine lt_of_le_of_lt (m1 z) ?_
        rw [div_lt_one N0]; linarith
      have M0 : 0 < M := r0.trans_le rz
      have I0 : 0 ≤ ∫ y in (0:ℝ)..z, mu y :=
        intervalIntegral.integral_nonneg z0.le fun y _ => m0 y
      have H := h z z0
      rw [← hM] at H
      have a := avg r M r0 rz M1
      by_cases c : (∫ u in (0:ℝ)..r, V u) - z * r ≤ 0
      · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) c).trans I0
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) H
      push Not at c
      have h1 : M * ((∫ u in (0:ℝ)..r, V u) - z * r)
          ≤ r * ((∫ u in (0:ℝ)..M, V u) - z * M) := by nlinarith
      have h2 : r * ((∫ u in (0:ℝ)..r, V u) - z * r)
          ≤ M * ((∫ u in (0:ℝ)..r, V u) - z * r) := mul_le_mul_of_nonneg_right rz c.le
      exact le_of_mul_le_mul_left (h2.trans h1) r0
    have lim : (k:ℝ) * ((∫ u in (0:ℝ)..r, V u) - g r * r) ≤ ∫ y in (0:ℝ)..(g r), mu y := by
      have c1 : Tendsto (fun z => (k:ℝ) * ((∫ u in (0:ℝ)..r, V u) - z * r)) (𝓝[>] (g r))
          (𝓝 ((k:ℝ) * ((∫ u in (0:ℝ)..r, V u) - g r * r))) := by
        refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
        exact (tendsto_const_nhds.sub (tendsto_id.mul_const r)).const_mul (k:ℝ)
      have c2 : Tendsto (fun z => ∫ y in (0:ℝ)..z, mu y) (𝓝[>] (g r))
          (𝓝 (∫ y in (0:ℝ)..(g r), mu y)) :=
        ((intervalIntegral.continuous_primitive mi 0).tendsto (g r)).mono_left nhdsWithin_le_nhds
      exact le_of_tendsto_of_tendsto c1 c2 (eventually_nhdsWithin_of_forall step)
    have Y := young r r0 rm
    rw [hN]
    nlinarith
  -- one monotone quantity
  set G : ℝ → ℝ := fun u => ∫ y in (0:ℝ)..u, g y with hG
  set W : ℝ → ℝ := fun u => ∫ y in (0:ℝ)..u, V y with hW
  set J : ℝ → ℝ := fun u => ∫ y in (0:ℝ)..u, V y * y ^ (-β) with hJ
  set E : ℝ → ℝ := fun u => u ^ (-β) * G u - k * J u + k * (u ^ (-β) * W u) with hE
  have s1 : s < 1 := sm.trans_lt mlt
  have sI : s ∈ Ioo (0:ℝ) 1 := ⟨s0, s1⟩
  have pI : IntervalIntegrable (fun y : ℝ => y ^ (-β)) volume 0 s :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have Ji : IntervalIntegrable (fun y => V y * y ^ (-β)) volume 0 s := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le s0.le]
    have p := (intervalIntegrable_iff_integrableOn_Ioo_of_le s0.le).1 pI
    refine Integrable.bdd_mul p (c := V s)
      (Vint.mono_set (Ioo_subset_Ioo le_rfl s1.le)).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioo).mono fun y hy => ?_)
    have yI : y ∈ Ioo (0:ℝ) 1 := ⟨hy.1, hy.2.trans s1⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (V0 y yI)]
    exact Vmono yI sI hy.2.le
  have J0 : ∀ u, 0 ≤ u → u ≤ s → 0 ≤ J u := by
    intro u u0 us
    refine intervalIntegral.integral_nonneg_of_ae_restrict u0 ?_
    have : ∀ᵐ y ∂(volume.restrict (Icc (0:ℝ) u)), y ≠ 0 :=
      ae_restrict_of_ae (by simp [ae_iff, measure_singleton])
    filter_upwards [ae_restrict_mem measurableSet_Icc, this] with y hy y0
    have yp : 0 < y := lt_of_le_of_ne hy.1 (Ne.symm y0)
    exact mul_nonneg (V0 y ⟨yp, (hy.2.trans us).trans_lt s1⟩) (Real.rpow_nonneg yp.le _)
  have mono : ∀ ε, 0 < ε → ε ≤ s → E ε ≤ E s := by
    intro ε ε0 εs
    have cG : Continuous G := intervalIntegral.continuous_primitive gi 0
    have sub : Icc ε s ⊆ uIcc 0 s := by
      rw [uIcc_of_le s0.le]; exact Icc_subset_Icc ε0.le le_rfl
    have cW : ContinuousOn W (Icc ε s) :=
      (intervalIntegral.continuousOn_primitive_interval' (Vi s s0.le s1) left_mem_uIcc).mono sub
    have cJ : ContinuousOn J (Icc ε s) :=
      (intervalIntegral.continuousOn_primitive_interval' Ji left_mem_uIcc).mono sub
    have cp : ContinuousOn (fun u : ℝ => u ^ (-β)) (Icc ε s) := fun u hu =>
      (Real.continuousAt_rpow_const u (-β) (Or.inl (ε0.trans_le hu.1).ne')).continuousWithinAt
    have cE : ContinuousOn E (Icc ε s) :=
      ((cp.mul cG.continuousOn).sub (cJ.const_smul (k:ℝ))).add ((cp.mul cW).const_smul (k:ℝ))
    set E' : ℝ → ℝ := fun u => u ^ (-β - 1) * (u * Function.rightLim g u - β * (G u + k * W u))
      with hE'
    have dE : ∀ u ∈ Ico ε s, HasDerivWithinAt E (E' u) (Ici u) u := by
      intro u hu
      have u0 : 0 < u := ε0.trans_le hu.1
      have u1 : u < 1 := hu.2.trans s1
      have uI : u ∈ Ioo (0:ℝ) 1 := ⟨u0, u1⟩
      have dG : HasDerivWithinAt G (Function.rightLim g u) (Ici u) u :=
        intervalIntegral.integral_hasDerivWithinAt_of_tendsto_ae_right (t := Ioi u) (gi 0 u)
          gmono.measurable.stronglyMeasurable.stronglyMeasurableAtFilter
          ((gmono.tendsto_rightLim u).mono_left inf_le_left)
      have mem : Ioo (0:ℝ) 1 ∈ 𝓝[Ioi u] u := mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds u0 u1)
      have Vsm : StronglyMeasurableAtFilter V (𝓝[Ioi u] u) :=
        ⟨_, mem, Vint.aestronglyMeasurable⟩
      have Vc : Tendsto V (𝓝[Ioi u] u ⊓ ae volume) (𝓝 (V u)) :=
        ((Vrc u uI).mono Ioi_subset_Ici_self).mono_left inf_le_left
      have dW : HasDerivWithinAt W (V u) (Ici u) u :=
        intervalIntegral.integral_hasDerivWithinAt_of_tendsto_ae_right (t := Ioi u)
          (Vi u u0.le u1) Vsm Vc
      have Jsm : StronglyMeasurableAtFilter (fun y => V y * y ^ (-β)) (𝓝[Ioi u] u) :=
        ⟨_, mem, Vint.aestronglyMeasurable.mul
          (measurable_id.pow_const (-β)).aestronglyMeasurable⟩
      have Jc : Tendsto (fun y => V y * y ^ (-β)) (𝓝[Ioi u] u ⊓ ae volume)
          (𝓝 (V u * u ^ (-β))) := by
        refine Tendsto.mul Vc (Tendsto.mono_left ?_ inf_le_left)
        exact (Real.continuousAt_rpow_const u (-β) (Or.inl u0.ne')).mono_left nhdsWithin_le_nhds
      have Jiu : IntervalIntegrable (fun y => V y * y ^ (-β)) volume 0 u := by
        refine Ji.mono_set ?_
        rw [uIcc_of_le u0.le, uIcc_of_le s0.le]
        exact Icc_subset_Icc le_rfl hu.2.le
      have dJ : HasDerivWithinAt J (V u * u ^ (-β)) (Ici u) u :=
        intervalIntegral.integral_hasDerivWithinAt_of_tendsto_ae_right (t := Ioi u) Jiu Jsm Jc
      have dp : HasDerivWithinAt (fun u : ℝ => u ^ (-β)) (-β * u ^ (-β - 1)) (Ici u) u :=
        (Real.hasDerivAt_rpow_const (Or.inl u0.ne')).hasDerivWithinAt
      have d := ((dp.mul dG).sub (dJ.const_mul (k:ℝ))).add ((dp.mul dW).const_mul (k:ℝ))
      refine d.congr_deriv ?_
      have e : u ^ (-β) = u ^ (-β - 1) * u := by
        conv_rhs => rw [← Real.rpow_add_one u0.ne', sub_add_cancel]
      rw [hE']
      simp only
      rw [e]
      ring
    have E'0 : ∀ u ∈ Ico ε s, 0 ≤ E' u := by
      intro u hu
      have u0 : 0 < u := ε0.trans_le hu.1
      refine mul_nonneg (Real.rpow_nonneg u0.le _) (sub_nonneg.2 ?_)
      have k' := key u u0 (hu.2.le.trans sm)
      have gr : g u ≤ Function.rightLim g u := gmono.le_rightLim le_rfl
      have : β * (G u + k * W u) ≤ u * g u := by
        rw [hβ, div_mul_eq_mul_div, one_mul, div_le_iff₀ N0]
        calc G u + k * W u = k * W u + G u := by ring
          _ ≤ N * (u * g u) := k'
          _ = u * g u * N := by ring
      exact this.trans (mul_le_mul_of_nonneg_left gr u0.le)
    have := image_le_of_deriv_right_le_deriv_boundary (f := fun u => -E u) (f' := fun u => -E' u)
      (a := ε) (b := s) cE.neg (fun u hu => (dE u hu).neg) (B := fun _ => -E ε) (B' := fun _ => 0)
      le_rfl continuousOn_const (fun u _ => hasDerivWithinAt_const _ _ _)
      (fun u hu => neg_nonpos.2 (E'0 u hu)) (right_mem_Icc.2 εs)
    exact neg_le_neg_iff.1 this
  have G0 : ∀ u, 0 ≤ u → 0 ≤ G u := fun u u0 =>
    intervalIntegral.integral_nonneg u0 fun y _ => g0 y
  have W0 : ∀ u, 0 ≤ u → u ≤ s → 0 ≤ W u := by
    intro u u0 us
    refine intervalIntegral.integral_nonneg_of_ae_restrict u0 ?_
    have : ∀ᵐ y ∂(volume.restrict (Icc (0:ℝ) u)), y ≠ 0 :=
      ae_restrict_of_ae (by simp [ae_iff, measure_singleton])
    filter_upwards [ae_restrict_mem measurableSet_Icc, this] with y hy y0
    exact V0 y ⟨lt_of_le_of_ne hy.1 (Ne.symm y0), (hy.2.trans us).trans_lt s1⟩
  have Es : 0 ≤ E s := by
    have low : ∀ ε, 0 < ε → ε ≤ s → -((k:ℝ) * J ε) ≤ E s := by
      intro ε ε0 εs
      refine le_trans ?_ (mono ε ε0 εs)
      have a := mul_nonneg (Real.rpow_nonneg ε0.le (-β)) (G0 ε ε0.le)
      have b := mul_nonneg (Nat.cast_nonneg k)
        (mul_nonneg (Real.rpow_nonneg ε0.le (-β)) (W0 ε ε0.le εs))
      show _ ≤ ε ^ (-β) * G ε - k * J ε + k * (ε ^ (-β) * W ε)
      linarith
    have J00 : J 0 = 0 := intervalIntegral.integral_same
    have lim : Tendsto (fun ε => -((k:ℝ) * J ε)) (𝓝[Ioo 0 s] 0) (𝓝 0) := by
      have c := intervalIntegral.continuousOn_primitive_interval' Ji left_mem_uIcc
      have : Tendsto J (𝓝[Ioo 0 s] 0) (𝓝 (J 0)) := by
        refine (c 0 left_mem_uIcc).mono_left (nhdsWithin_mono _ ?_)
        rw [uIcc_of_le s0.le]; exact Ioo_subset_Icc_self
      rw [J00] at this
      simpa using (this.const_mul (k:ℝ)).neg
    have nb : (𝓝[Ioo 0 s] (0:ℝ)).NeBot := left_nhdsWithin_Ioo_neBot s0
    exact le_of_tendsto lim (eventually_nhdsWithin_of_forall fun ε hε => low ε hε.1 hε.2.le)
  have fin : (k:ℝ) * (s ^ β * J s) ≤ N * (s * g s) := by
    refine le_trans ?_ (key s s0 sm)
    have pos : 0 < s ^ β := Real.rpow_pos_of_pos s0 _
    have e : s ^ β * s ^ (-β) = 1 := by
      rw [← Real.rpow_add s0, add_neg_cancel, Real.rpow_zero]
    have := mul_nonneg pos.le Es
    have x1 : s ^ β * E s = G s - k * (s ^ β * J s) + k * W s := by
      show s ^ β * (s ^ (-β) * G s - k * J s + k * (s ^ (-β) * W s)) = _
      linear_combination (G s + k * W s) * e
    show _ ≤ k * W s + G s
    linarith
  have e : s ^ (-((k:ℝ) / N)) = s ^ β / s := by
    rw [← Real.rpow_sub_one s0.ne']
    congr 1
    rw [hβ, hN]; field_simp; ring
  show (k:ℝ) / N * s ^ (-((k:ℝ) / N)) * J s ≤ x
  refine le_trans ?_ (gx s)
  rw [e]
  have : (k:ℝ) / N * (s ^ β / s) * J s = k * (s ^ β * J s) / (N * s) := by
    field_simp
  rw [this, div_le_iff₀ (mul_pos N0 s0)]
  calc (k:ℝ) * (s ^ β * J s) ≤ N * (s * g s) := fin
    _ = g s * (N * s) := by ring

end B77B
end
end PriceB

section PriceC
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace B77B
open B73 B77

variable {k : ℕ} {S R : Type*} [MeasurableSpace S] [MeasurableSpace R]
  (G : Rule k S R) (σ : Measure S) (ρ : Measure R)
  [IsProbabilityMeasure σ] [IsProbabilityMeasure ρ]
variable {a : ℝ} {v : ℝ → ℝ}

lemma Fp_tendsto {l : Filter ℝ} [l.IsCountablyGenerated] {P : Set (S × (Fin (k+1) → ℝ × R))}
    (Pm : MeasurableSet P)
    (h : ∀ ω, ∀ᶠ z in l, G.play.p ω < z ↔ ω ∈ P) :
    Tendsto (Fp G σ ρ) l (𝓝 ((μ σ ρ k).real P)) := by
  have pm := p_meas G.play
  have e : ∀ z, Fp G σ ρ z = ∫ ω, {ω | G.play.p ω < z}.indicator (fun _ => (1:ℝ)) ω ∂(μ σ ρ k) := by
    intro z
    rw [integral_indicator_const _ (show MeasurableSet {ω | G.play.p ω < z} from
      measurableSet_lt pm measurable_const), smul_eq_mul, mul_one]
    rfl
  have eP : (μ σ ρ k).real P = ∫ ω, P.indicator (fun _ => (1:ℝ)) ω ∂(μ σ ρ k) := by
    rw [integral_indicator_const _ Pm, smul_eq_mul, mul_one]
  rw [eP, funext e]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
    (Eventually.of_forall fun z => (measurable_const.indicator
      (measurableSet_lt pm measurable_const)).aestronglyMeasurable)
    (Eventually.of_forall fun z => ae_of_all _ fun ω => ?_) (integrable_const _)
    (ae_of_all _ fun ω => ?_)
  · rw [Real.norm_eq_abs, abs_le]
    constructor
    · exact le_trans (by norm_num) (indicator_apply_nonneg fun _ => zero_le_one)
    · exact indicator_apply_le' (fun _ => le_rfl) (fun _ => zero_le_one)
  · refine tendsto_const_nhds.congr' ((h ω).mono fun z hz => ?_)
    show _ = {ω | G.play.p ω < z}.indicator (fun _ => (1:ℝ)) ω
    by_cases c : ω ∈ P
    · rw [indicator_of_mem c, indicator_of_mem (show ω ∈ {ω | G.play.p ω < z} from hz.2 c)]
    · rw [indicator_of_notMem c,
        indicator_of_notMem (show ω ∉ {ω | G.play.p ω < z} from mt hz.1 c)]

lemma Fp_lc (y : ℝ) : Tendsto (Fp G σ ρ) (𝓝[<] y) (𝓝 (Fp G σ ρ y)) := by
  refine Fp_tendsto G σ ρ (measurableSet_lt (p_meas G.play) measurable_const) fun ω => ?_
  show ∀ᶠ z in 𝓝[<] y, G.play.p ω < z ↔ G.play.p ω < y
  by_cases c : G.play.p ω < y
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds c)] with z hz
    exact iff_of_true hz c
  · filter_upwards [self_mem_nhdsWithin] with z (hz : z < y)
    exact iff_of_false (fun h => c (h.trans hz)) c

/-- `mu x = P(p < a + x) / (k+1)`. -/
noncomputable def muP (a : ℝ) (x : ℝ) : ℝ := if 0 < x then Fp G σ ρ (a+x) / ((k:ℝ)+1) else 0

/-- The union bound and layer cake: the lowest type on an event of probability `M`. -/
lemma low_types {V : ℝ → ℝ} (Vm : Measurable V) (Vmono : MonotoneOn V (Ioo 0 1))
    (V0 : ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ V t) (E : Set (S × (Fin (k+1) → ℝ × R))) (Em : MeasurableSet E)
    (Z : S × (Fin (k+1) → ℝ × R) → ℝ) (Zm : Measurable Z)
    (hZ : ∀ᵐ ω ∂(μ σ ρ k), ∃ j : Fin (k+1), Z ω = V (ω.2 j).1) :
    ENNReal.ofReal ((k:ℝ)+1)
        * ∫⁻ s in Ioo 0 ((μ σ ρ k).real E / ((k:ℝ)+1)), ENNReal.ofReal (V s)
      ≤ ∫⁻ ω in E, ENNReal.ofReal (Z ω) ∂(μ σ ρ k) := by
  set m := μ σ ρ k with hm
  set N : ℝ := (k:ℝ)+1 with hN
  have N0 : 0 < N := by positivity
  set c : ℝ := m.real E / N with hc
  have c0 : 0 ≤ c := div_nonneg measureReal_nonneg N0.le
  have c1 : c ≤ 1 := by
    rw [hc, div_le_one N0]
    have : m.real E ≤ 1 := measureReal_le_one
    have : (0:ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have sub : Ioo 0 c ⊆ Ioo (0:ℝ) 1 := Ioo_subset_Ioo le_rfl c1
  have Z0 : 0 ≤ᵐ[m] Z := by
    filter_upwards [hZ, ae_all_iff.2 (T_ae σ ρ (k := k))] with ω ⟨j, hj⟩ ht
    rw [hj]; exact V0 _ (ht j)
  have V0' : 0 ≤ᵐ[volume.restrict (Ioo 0 c)] V :=
    (ae_restrict_mem measurableSet_Ioo).mono fun s hs => V0 s (sub hs)
  rw [lintegral_eq_lintegral_meas_lt _ V0' Vm.aemeasurable,
    lintegral_eq_lintegral_meas_lt _ (ae_restrict_of_ae Z0) Zm.aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun l => ?_
  set D : Set ℝ := {s | s ∈ Ioo (0:ℝ) 1 ∧ V s ≤ l} with hD
  have Dm : MeasurableSet D := measurableSet_Ioo.inter (measurableSet_le Vm measurable_const)
  have Dfin : volume D ≠ ∞ := ne_top_of_le_ne_top (by simp [Real.volume_Ioo])
    (measure_mono (fun s (hs : s ∈ D) => hs.1))
  set b : ℝ := volume.real D with hb
  -- `D` is a lower set of `(0,1)`
  have inter : volume.real (D ∩ Ioo 0 c) = min b c := by
    by_cases all : Ioo 0 c ⊆ D
    · rw [inter_eq_right.2 all, Real.volume_real_Ioo_of_le c0, sub_zero, min_eq_right]
      have := measureReal_mono all Dfin
      rwa [Real.volume_real_Ioo_of_le c0, sub_zero] at this
    · obtain ⟨s, hs, sD⟩ := not_subset.1 all
      have low : D ⊆ Ioo 0 s := by
        intro u hu
        refine ⟨hu.1.1, lt_of_not_ge fun su => sD ⟨sub hs, ?_⟩⟩
        exact (Vmono (sub hs) hu.1 su).trans hu.2
      have e : D ∩ Ioo 0 c = D := inter_eq_left.2 (low.trans (Ioo_subset_Ioo le_rfl hs.2.le))
      rw [e, min_eq_left]
      have := measureReal_mono low (measure_Ioo_lt_top (μ := volume) (a := (0:ℝ)) (b := s)).ne
      rw [Real.volume_real_Ioo_of_le hs.1.le, sub_zero] at this
      exact this.trans hs.2.le
  have left : (volume.restrict (Ioo 0 c)).real {s | l < V s} = c - min b c := by
    rw [measureReal_restrict_apply (measurableSet_lt measurable_const Vm)]
    have e : {s | l < V s} ∩ Ioo 0 c = Ioo 0 c \ (D ∩ Ioo 0 c) := by
      ext s
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h2, fun h => (not_lt.2 h.1.2) h1⟩
      · rintro ⟨h1, h2⟩
        exact ⟨lt_of_not_ge fun h => h2 ⟨⟨sub h1, h⟩, h1⟩, h1⟩
    rw [e, measureReal_diff inter_subset_right (Dm.inter measurableSet_Ioo) (by
      simp [Real.volume_Ioo]), inter, Real.volume_real_Ioo_of_le c0, sub_zero]
  have bad : m.real {ω | Z ω ≤ l} ≤ N * b := by
    have U : m {ω | Z ω ≤ l} ≤ ∑ j : Fin (k+1), m ((fun ω => (ω.2 j).1) ⁻¹' D) := by
      refine le_trans (measure_mono_ae ?_) (measure_iUnion_fintype_le m _)
      filter_upwards [hZ, ae_all_iff.2 (T_ae σ ρ (k := k))] with ω ⟨j, hj⟩ ht
      intro (h : Z ω ≤ l)
      exact mem_iUnion.2 ⟨j, ht j, hj ▸ h⟩
    have each : ∀ j : Fin (k+1), m ((fun ω => (ω.2 j).1) ⁻¹' D) = volume D := by
      intro j
      rw [(T_pres σ ρ j).measure_preimage Dm.nullMeasurableSet]
      unfold τ
      rw [Measure.restrict_apply Dm, inter_eq_left.2 (fun s (hs : s ∈ D) => hs.1)]
    rw [Finset.sum_congr rfl fun j _ => each j, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at U
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) Dfin) U
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at this
    push_cast at this
    exact this
  have right : m.real E - N * b ≤ (m.restrict E).real {ω | l < Z ω} := by
    rw [measureReal_restrict_apply (measurableSet_lt measurable_const Zm)]
    have : E ⊆ ({ω | l < Z ω} ∩ E) ∪ {ω | Z ω ≤ l} := by
      intro ω hω
      rcases lt_or_ge l (Z ω) with h | h
      · exact Or.inl ⟨h, hω⟩
      · exact Or.inr h
    have := (measureReal_mono this (measure_ne_top m _)).trans (measureReal_union_le _ _)
    linarith
  have main : N * (volume.restrict (Ioo 0 c)).real {s | l < V s}
      ≤ (m.restrict E).real {ω | l < Z ω} := by
    rw [left]
    have Nc : N * c = m.real E := by rw [hc]; field_simp
    rcases le_total b c with h | h
    · rw [min_eq_left h, mul_sub, Nc]; exact right
    · rw [min_eq_right h, sub_self, mul_zero]; exact measureReal_nonneg
  have f1 : (volume.restrict (Ioo 0 c)) {s | l < V s} ≠ ∞ :=
    ne_top_of_le_ne_top (by simp [Real.volume_Ioo]) (measure_mono (subset_univ _))
  have := ENNReal.ofReal_le_ofReal main
  rwa [ENNReal.ofReal_mul N0.le, ofReal_measureReal f1, ofReal_measureReal (measure_ne_top _ _)]
    at this

/-- Auxiliary part. -/
lemma mu_ineq (hk : 1 ≤ k) (hv : JC v a) (h : G.NSR σ ρ v) {x : ℝ} (x0 : 0 < x) :
    (k:ℝ) * ((∫ r in (0:ℝ)..(muP G σ ρ a x), (v r - a)) - x * muP G σ ρ a x)
      ≤ ∫ z in (0:ℝ)..x, muP G σ ρ a z := by
  set m := μ σ ρ k with hm
  set N : ℝ := (k:ℝ)+1 with hN
  have N0 : 0 < N := by positivity
  set y := a + x with hy
  have y0 : 0 ≤ y := add_nonneg hv.a0 x0.le
  set E : Set (S × (Fin (k+1) → ℝ × R)) := {ω | G.play.p ω < y} with hE
  have Em : MeasurableSet E := measurableSet_lt (p_meas G.play) measurable_const
  have Vm : Measurable (fun t => v t - a) := hv.meas.sub_const a
  have V0 : ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ v t - a := fun t ht => sub_nonneg.2 (hv.a_lt ht).le
  have Vmono : MonotoneOn (fun t => v t - a) (Ioo 0 1) := fun s hs t ht st =>
    sub_le_sub_right (hv.mono.monotoneOn hs ht st) a
  set Z : S × (Fin (k+1) → ℝ × R) → ℝ :=
    fun ω => Finset.univ.inf' Finset.univ_nonempty (fun j => v (ω.2 j).1 - a) with hZ
  have vj : ∀ j : Fin (k+1), Measurable (fun ω : S × (Fin (k+1) → ℝ × R) => v (ω.2 j).1 - a) :=
    fun j => Vm.comp (measurable_fst.comp ((measurable_pi_apply j).comp measurable_snd))
  have Zm : Measurable Z := by
    have := Finset.inf'_induction (s := (Finset.univ : Finset (Fin (k+1)))) Finset.univ_nonempty
      (fun j (ω : S × (Fin (k+1) → ℝ × R)) => v (ω.2 j).1 - a) (p := Measurable)
      (fun _ h1 _ h2 => h1.inf h2) (fun j _ => vj j)
    have e : Z = Finset.univ.inf' Finset.univ_nonempty
        (fun j (ω : S × (Fin (k+1) → ℝ × R)) => v (ω.2 j).1 - a) := by
      funext ω; rw [Finset.inf'_apply]
    rw [e]; exact this
  have hZ' : ∀ᵐ ω ∂m, ∃ j : Fin (k+1), Z ω = v (ω.2 j).1 - a := ae_of_all _ fun ω => by
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun j : Fin (k+1) => v (ω.2 j).1 - a)
    exact ⟨j, hj⟩
  have low := low_types σ ρ Vm Vmono V0 E Em Z Zm hZ'
  have Z0 : ∀ᵐ ω ∂m, 0 ≤ Z ω := by
    filter_upwards [ae_all_iff.2 (T_ae σ ρ (k := k))] with ω ht
    exact Finset.le_inf' _ _ fun j _ => V0 _ (ht j)
  have kZ : ∀ᵐ ω ∂m, (k:ℝ) * Z ω ≤ Los G v a ω := by
    filter_upwards [Z0] with ω _
    have s : ∑ i, G.play.q i ω = 1 := G.play.hq1 ω
    have e : ∑ i : Fin (k+1), (1 - G.play.q i ω) * Z ω = (k:ℝ) * Z ω := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, s, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    rw [← e]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (Finset.inf'_le _ (Finset.mem_univ i)) (by linarith [G.play.q_le_one i ω])
  have Zi : Integrable Z m := by
    refine Integrable.mono' ((vT_int σ ρ hv 0).sub (integrable_const a)).abs
      Zm.aestronglyMeasurable ?_
    filter_upwards [Z0] with ω h0
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact (Finset.inf'_le _ (Finset.mem_univ 0)).trans (le_abs_self _)
  set c : ℝ := m.real E / N with hc
  have c0 : 0 ≤ c := div_nonneg measureReal_nonneg N0.le
  have c1 : c < 1 := by
    rw [hc, div_lt_one N0]
    have : m.real E ≤ 1 := measureReal_le_one
    have : (1:ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have Vic : IntegrableOn (fun t => v t - a) (Ioo 0 c) := by
    have i : IntegrableOn (fun t => v t - a) (Ioo (0:ℝ) 1) :=
      Integrable.sub hv.int (integrableOn_const (by simp [Real.volume_Ioo]))
    exact i.mono_set (Ioo_subset_Ioo le_rfl c1.le)
  have lowR : N * (∫ r in (0:ℝ)..c, (v r - a)) ≤ ∫ ω in E, Z ω ∂m := by
    have l1 : ∫⁻ s in Ioo 0 c, ENNReal.ofReal (v s - a)
        = ENNReal.ofReal (∫ s in Ioo 0 c, (v s - a)) :=
      (ofReal_integral_eq_lintegral_ofReal Vic ((ae_restrict_mem measurableSet_Ioo).mono
        fun s hs => V0 s ⟨hs.1, hs.2.trans c1⟩)).symm
    have l2 : ∫⁻ ω in E, ENNReal.ofReal (Z ω) ∂m = ENNReal.ofReal (∫ ω in E, Z ω ∂m) :=
      (ofReal_integral_eq_lintegral_ofReal Zi.integrableOn (ae_restrict_of_ae Z0)).symm
    rw [l1, l2, ← ENNReal.ofReal_mul N0.le] at low
    rw [intervalIntegral.integral_of_le c0, integral_Ioc_eq_integral_Ioo]
    exact (ENNReal.ofReal_le_ofReal_iff (setIntegral_nonneg_of_ae_restrict
      (ae_restrict_of_ae Z0))).1 low
  have mid : (k:ℝ) * (∫ ω in E, Z ω ∂m) ≤ ∫ ω, E.indicator (Los G v a) ω ∂m := by
    rw [integral_indicator Em, ← integral_const_mul]
    exact integral_mono_ae (Zi.const_mul _).integrableOn (Los_int G σ ρ hv).integrableOn
      (ae_restrict_of_ae kZ)
  have s := swap_sum G σ ρ hk hv h y0
  rw [int_Fp_a G σ ρ hk hv h, show y - a = x by rw [hy]; ring] at s
  have e1 : muP G σ ρ a x = c := by
    unfold muP; rw [if_pos x0]; rfl
  have e2 : ∫ z in (0:ℝ)..x, muP G σ ρ a z = (∫ z in (0:ℝ)..x, Fp G σ ρ (a+z)) / N := by
    rw [← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun z hz => ?_)
    rw [uIoc_of_le x0.le] at hz
    unfold muP; rw [if_pos hz.1]
  have Fc : Fp G σ ρ y = N * c := by
    rw [hc]; unfold Fp; rw [← hm, ← hE]; field_simp
  rw [e1, e2, le_div_iff₀ N0]
  rw [Fc] at s
  have := mul_le_mul_of_nonneg_left lowR (Nat.cast_nonneg (α := ℝ) k)
  nlinarith

/-- **4.2, the price bound**: `P(p < beta(tau)) ≤ (k+1) e^6 tau`. -/
theorem price_bound (hk : 1 ≤ k) (hv : JC v a) (h : G.NSR σ ρ v) {tau : ℝ}
    (tm : tau ∈ Ioo (0:ℝ) 1) :
    Fp G σ ρ (bet v k tau) ≤ ((k:ℝ)+1) * Real.exp 6 * tau := by
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  set N : ℝ := (k:ℝ)+1 with hN
  have N0 : 0 < N := by positivity
  have t0 : 0 < tau := tm.1
  obtain ⟨kap, hc⟩ := hv.cond
  set x := bet v k tau - a with hx
  have Fb : bet v k tau = a + x := by rw [hx]; ring
  by_cases x0 : x ≤ 0
  · have : Fp G σ ρ (bet v k tau) ≤ Fp G σ ρ a := Fp_mono G σ ρ (by rw [Fb]; linarith)
    rw [Fp_a G σ ρ hk hv h] at this
    exact this.trans (by positivity)
  push Not at x0
  have muX : muP G σ ρ a x = Fp G σ ρ (bet v k tau) / N := by
    unfold muP; rw [if_pos x0, Fb]
  by_contra con
  push Not at con
  set s := Real.exp 6 * tau with hs
  have s0 : 0 < s := mul_pos (Real.exp_pos _) t0
  have sm : s ≤ muP G σ ρ a x := by
    rw [muX, le_div_iff₀ N0]
    exact le_of_lt (lt_of_eq_of_lt (by rw [hs]; ring) con)
  have F1 : ∀ z, Fp G σ ρ z ≤ 1 := fun z => measureReal_le_one
  have s1 : s < 1 := by
    refine sm.trans_lt ?_
    rw [muX, div_lt_one N0]
    exact (F1 _).trans_lt (by linarith)
  have ts : tau ≤ s := by
    have : 1 ≤ Real.exp 6 := Real.one_le_exp (by norm_num)
    nlinarith
  have V0 : ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ v t - a := fun t ht => sub_nonneg.2 (hv.a_lt ht).le
  have Vmono : MonotoneOn (fun t => v t - a) (Ioo 0 1) := fun s hs t ht st =>
    sub_le_sub_right (hv.mono.monotoneOn hs ht st) a
  have Vint : IntegrableOn (fun t => v t - a) (Ioo 0 1) :=
    Integrable.sub hv.int (integrableOn_const (by simp [Real.volume_Ioo]))
  have Fp0 : ∀ z, 0 ≤ Fp G σ ρ z := Fp_nonneg G σ ρ
  have mum : Monotone (muP G σ ρ a) := by
    intro p q pq
    unfold muP
    split
    · rename_i hp
      rw [if_pos (hp.trans_le pq)]
      exact div_le_div_of_nonneg_right (Fp_mono G σ ρ (by linarith)) N0.le
    · split
      · exact div_nonneg (Fp0 _) N0.le
      · exact le_rfl
  have core := price_core hk (V := fun t => v t - a) (mu := muP G σ ρ a) Vmono V0 Vint
    (fun t ht => (hv.rc t ht).sub continuousWithinAt_const) mum
    (fun z => by unfold muP; split <;> [exact div_nonneg (Fp0 _) N0.le; exact le_rfl])
    (fun z => by
      unfold muP
      split
      · exact div_le_div_of_nonneg_right (F1 _) N0.le
      · exact div_nonneg zero_le_one N0.le)
    (fun z hz => by unfold muP; rw [if_neg (not_lt.2 hz)])
    (fun z => by
      by_cases z0 : 0 < z
      swap
      · push Not at z0
        have e : muP G σ ρ a z = 0 := by unfold muP; rw [if_neg (not_lt.2 z0)]
        rw [e]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with w (hw : w < z)
        unfold muP; rw [if_neg (not_lt.2 (hw.le.trans z0))]
      have e : muP G σ ρ a z = Fp G σ ρ (a+z) / N := by unfold muP; rw [if_pos z0]
      rw [e]
      have sh : Tendsto (fun w => a + w) (𝓝[<] z) (𝓝[<] (a+z)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · exact (tendsto_const_nhds.add tendsto_id).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with w (hw : w < z)
          exact show a + w < a + z by linarith
      refine (((Fp_lc G σ ρ (a+z)).comp sh).div_const N).congr' ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds z0)] with w (hw : 0 < w)
      unfold muP; rw [if_pos hw]; rfl)
    (by
      have Pm : MeasurableSet {ω | G.play.p ω ≤ a} :=
        measurableSet_le (p_meas G.play) measurable_const
      have z : (μ σ ρ k).real {ω | G.play.p ω ≤ a} = 0 := by
        have : (μ σ ρ k) {ω | G.play.p ω ≤ a} = 0 := by
          have := p_gt G σ ρ hk hv h
          rw [ae_iff] at this
          simpa only [not_lt] using this
        rw [measureReal_def, this, ENNReal.toReal_zero]
      have lim : Tendsto (fun w => Fp G σ ρ (a+w)) (𝓝[>] 0) (𝓝 0) := by
        suffices Tendsto (fun w => Fp G σ ρ (a+w)) (𝓝[>] 0)
            (𝓝 ((μ σ ρ k).real {ω | G.play.p ω ≤ a})) by rwa [z] at this
        have sh : Tendsto (fun w => a + w) (𝓝[>] 0) (𝓝[>] a) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have : Tendsto (fun w => a + w) (𝓝 0) (𝓝 (a+0)) := tendsto_const_nhds.add tendsto_id
            rw [add_zero] at this
            exact this.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with w (hw : 0 < w)
            exact show a < a + w by linarith
        refine (Fp_tendsto G σ ρ (l := 𝓝[>] a) Pm fun ω => ?_).comp sh
        show ∀ᶠ z in 𝓝[>] a, G.play.p ω < z ↔ G.play.p ω ≤ a
        by_cases c : G.play.p ω ≤ a
        · filter_upwards [self_mem_nhdsWithin] with z (hz : a < z)
          exact iff_of_true (c.trans_lt hz) c
        · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (not_le.1 c))]
            with z (hz : z < G.play.p ω)
          exact iff_of_false (not_lt.2 hz.le) c
      have := lim.div_const N
      rw [zero_div] at this
      refine this.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w (hw : 0 < w)
      unfold muP; rw [if_pos hw])
    (fun x x0 => mu_ineq G σ ρ hk hv h x0) x0 s0 sm
  -- the law condition: the weighted average of `V` up to `e^6 tau` exceeds `V tau`
  set V : ℝ → ℝ := fun t => v t - a with hV
  set K := kap tau with hK
  have K0' : 0 ≤ K := hc.nonneg tau tm
  have KV : K ≤ V tau := hc.le tau tm
  have K0 : 0 < K := by
    refine lt_of_le_of_ne K0' fun e => ?_
    have h2 : tau/2 ∈ Ioo (0:ℝ) 1 := ⟨half_pos t0, (half_lt_self t0).trans tm.2⟩
    have u := hc.upper (tau/2) h2 tau tm (half_le_self t0.le)
    rw [← hK, ← e, zero_mul, add_zero, max_eq_left (V0 _ h2)] at u
    have := hv.mono h2 tm (half_lt_self t0)
    linarith
  set β : ℝ := 1/N with hβ
  set α : ℝ := (k:ℝ)/N with hα
  have αβ : -β + 1 = α := by rw [hα, hβ, hN]; field_simp; ring
  have α2 : 1/2 ≤ α := by rw [hα, le_div_iff₀ N0]; linarith
  have α0 : 0 < α := by linarith
  have α4 : 0 < α - 1/4 := by linarith
  have β1 : -1 < -β := by linarith
  have β2 : -1 < -β - 1/4 := by linarith
  have low : ∀ r ∈ Ioo (0:ℝ) s, V tau + K * (10 - 4 * (s/r)^((1:ℝ)/4))
      - (Iio tau).indicator (fun _ => K) r ≤ V r := by
    intro r hr
    have rI : r ∈ Ioo (0:ℝ) 1 := ⟨hr.1, hr.2.trans s1⟩
    have sr : 0 < s/r := div_pos s0 hr.1
    have lg : Real.log (s/r) ≤ 4 * ((s/r)^((1:ℝ)/4) - 1) := by
      have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos sr ((1:ℝ)/4))
      rw [Real.log_rpow sr] at this
      linarith
    have lr : Real.log r - Real.log tau = 6 - Real.log (s/r) := by
      rw [Real.log_div s0.ne' hr.1.ne', hs, Real.log_mul (Real.exp_pos 6).ne' t0.ne',
        Real.log_exp]
      ring
    have base : 10 - 4 * (s/r)^((1:ℝ)/4) ≤ Real.log r - Real.log tau := by
      rw [lr]; linarith
    have Kb := mul_le_mul_of_nonneg_left base K0.le
    by_cases c : r < tau
    · rw [indicator_of_mem (show r ∈ Iio tau from c)]
      have u := hc.upper r rI tau tm c.le
      rw [← hK] at u
      have mx : max (v r - a) K ≤ V r + K :=
        max_le (le_add_of_nonneg_right K0.le) (le_add_of_nonneg_left (V0 r rI))
      have eq : K * (Real.log tau - Real.log r) = -(K * (Real.log r - Real.log tau)) := by ring
      have : V tau ≤ V r + K + K * (Real.log tau - Real.log r) := by
        refine u.trans (add_le_add mx le_rfl)
      linarith
    · rw [indicator_of_notMem (show r ∉ Iio tau from c), sub_zero]
      have l := hc.lower tau tm r rI (not_lt.1 c)
      rw [← hK] at l
      have : V tau + K * (Real.log r - Real.log tau) ≤ V r := by
        show v tau - a + _ ≤ v r - a
        linarith
      linarith
  have ii : ∀ e : ℝ, -1 < e → ∀ c : ℝ, IntervalIntegrable (fun r : ℝ => r^e) volume 0 c :=
    fun e he c => intervalIntegral.intervalIntegrable_rpow' he
  have ip : ∀ e : ℝ, -1 < e → ∀ c : ℝ, ∫ r in (0:ℝ)..c, r^e = c^(e+1) / (e+1) := by
    intro e he c
    rw [integral_rpow (Or.inl he), Real.zero_rpow (by linarith), sub_zero]
  have Ji : IntervalIntegrable (fun r => V r * r^(-β)) volume 0 s := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le s0.le]
    have p := (intervalIntegrable_iff_integrableOn_Ioo_of_le s0.le).1 (ii _ β1 s)
    refine Integrable.bdd_mul p (c := V s)
      (Vint.mono_set (Ioo_subset_Ioo le_rfl s1.le)).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioo).mono fun y hy => ?_)
    have yI : y ∈ Ioo (0:ℝ) 1 := ⟨hy.1, hy.2.trans s1⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (V0 y yI)]
    exact Vmono yI ⟨s0, s1⟩ hy.2.le
  set A : ℝ := V tau + 10 * K with hA
  set B : ℝ := 4 * K * s^((1:ℝ)/4) with hB
  set Ind : ℝ → ℝ := (Iio tau).indicator (fun r => K * r^(-β)) with hInd
  have Indi : IntervalIntegrable Ind volume 0 s := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le s0.le]
    have p := (intervalIntegrable_iff_integrableOn_Ioo_of_le s0.le).1 (ii _ β1 s)
    exact (p.const_mul K).indicator measurableSet_Iio
  have IndI : ∫ r in (0:ℝ)..s, Ind r = K * (tau^α / α) := by
    rw [intervalIntegral.integral_of_le s0.le, integral_Ioc_eq_integral_Ioo,
      setIntegral_indicator measurableSet_Iio]
    have e : Ioo 0 s ∩ Iio tau = Ioo 0 tau := by
      ext r
      simp only [mem_inter_iff, mem_Ioo, mem_Iio]
      constructor
      · exact fun h => ⟨h.1.1, h.2⟩
      · exact fun h => ⟨⟨h.1, h.2.trans_le ts⟩, h.2⟩
    rw [e, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le t0.le,
      intervalIntegral.integral_const_mul, ip _ β1, αβ]
  have i1 : IntervalIntegrable (fun r => A * r^(-β)) volume 0 s := (ii _ β1 s).const_mul A
  have i2 : IntervalIntegrable (fun r => B * r^(-β - 1/4)) volume 0 s := (ii _ β2 s).const_mul B
  have i12 : IntervalIntegrable (fun r => A * r^(-β) - B * r^(-β - 1/4)) volume 0 s := i1.sub i2
  have mono : ∫ r in (0:ℝ)..s, (A * r^(-β) - B * r^(-β - 1/4) - Ind r)
      ≤ ∫ r in (0:ℝ)..s, V r * r^(-β) := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo s0.le (i12.sub Indi) Ji fun r hr => ?_
    have rp : 0 ≤ r^(-β) := Real.rpow_nonneg hr.1.le _
    have m := mul_le_mul_of_nonneg_right (low r hr) rp
    have e1 : (s/r)^((1:ℝ)/4) * r^(-β) = s^((1:ℝ)/4) * r^(-β - 1/4) := by
      rw [Real.div_rpow s0.le hr.1.le, Real.rpow_sub hr.1]
      ring
    have e2 : Ind r = (Iio tau).indicator (fun _ => K) r * r^(-β) := by
      rw [hInd]
      by_cases c : r ∈ Iio tau
      · rw [indicator_of_mem c, indicator_of_mem c]
      · rw [indicator_of_notMem c, indicator_of_notMem c, zero_mul]
    have e3 : A * r^(-β) - B * r^(-β - 1/4) - Ind r
        = (V tau + K * (10 - 4 * (s/r)^((1:ℝ)/4)) - (Iio tau).indicator (fun _ => K) r)
          * r^(-β) := by
      rw [e2, hA, hB]
      linear_combination (4 * K) * e1
    rw [e3]; exact m
  rw [intervalIntegral.integral_sub i12 Indi, intervalIntegral.integral_sub i1 i2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ip _ β1,
    ip _ β2, IndI, αβ, show -β - 1/4 + 1 = α - 1/4 by rw [← αβ]; ring] at mono
  have sa : 0 < s^α := Real.rpow_pos_of_pos s0 _
  have e4 : B * (s^(α - 1/4) / (α - 1/4)) = 4 * K * s^α / (α - 1/4) := by
    rw [hB]
    have : s^((1:ℝ)/4) * s^(α - 1/4) = s^α := by
      rw [← Real.rpow_add s0]; congr 1; ring
    rw [← this]; ring
  rw [e4] at mono
  have ta : tau^α ≤ s^α := Real.rpow_le_rpow t0.le ts α0.le
  have core' : α * s^(-α) * (∫ r in (0:ℝ)..s, V r * r^(-β)) ≤ x := core
  have big : V tau + K ≤ α * s^(-α) * (∫ r in (0:ℝ)..s, V r * r^(-β)) := by
    have c0 : 0 ≤ α * s^(-α) := mul_nonneg α0.le (Real.rpow_nonneg s0.le _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left mono c0)
    have inv : s^(-α) = (s^α)⁻¹ := Real.rpow_neg s0.le α
    have e5 : α * s^(-α) * (A * (s^α / α) - 4 * K * s^α / (α - 1/4) - K * (tau^α / α))
        = A - 4 * K * (α / (α - 1/4)) - K * (tau^α / s^α) := by
      rw [inv]; field_simp
    rw [e5, hA]
    have q1 : α / (α - 1/4) ≤ 2 := by
      rw [div_le_iff₀ α4]; linarith
    have q2 : tau^α / s^α ≤ 1 := (div_le_one sa).2 ta
    have p1 := mul_le_mul_of_nonneg_left q1 (by linarith : 0 ≤ 4 * K)
    have p2 := mul_le_mul_of_nonneg_left q2 K0.le
    linarith
  have xV : x ≤ V tau := by
    have := hv.bet_lt hk tm
    show bet v k tau - a ≤ v tau - a
    linarith
  linarith

end B77B
end
end PriceC

section ChainE
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace B77B
open B73 B77

/-- The weight `gamma_z(t)`, jointly measurable. -/
noncomputable def Gam (v : ℝ → ℝ) (k : ℕ) (a : ℝ) (w : ℝ × ℝ) : ℝ :=
  if a < w.1 ∧ w.2 ∈ Ioo (0:ℝ) 1 ∧ w.1 < bet v k w.2 then
    k * (1 / JC.R2 v a w - (v (JC.R2 v a w) - w.1) / JC.R2 v a w / (v w.2 - w.1)) else 0

variable {a : ℝ} {v : ℝ → ℝ} {k : ℕ}

lemma R2_eq {y t : ℝ} (ay : a < y) (ht : t ∈ Ioo (0:ℝ) 1) : JC.R2 v a (y, t) = JC.rs v y t := by
  unfold JC.R2
  rw [if_pos ay, JC.Rm_eq ht]

lemma Gam_eq (hv : JC v a) {y t : ℝ} (ay : a < y) (ht : t ∈ Ioo (0:ℝ) 1) :
    Gam v k a (y, t) = if y < bet v k t then
      k * (1 / JC.rs v y t - JC.gz v y t / (v t - y)) else 0 := by
  unfold Gam
  by_cases c : y < bet v k t
  · rw [if_pos c, if_pos ⟨ay, ht, c⟩, R2_eq ay ht, ← (hv.rs_spec ay ht).2.1]; rfl
  · rw [if_neg c, if_neg fun h => c h.2.2]

lemma Gam_meas (hv : JC v a) (hk : 1 ≤ k) : Measurable (Gam v k a) := by
  have R := hv.R2_meas
  have bm : Measurable fun w : ℝ × ℝ => (Ioo (0:ℝ) 1).indicator (bet v k) w.2 :=
    (hv.bet_meas_on hk).comp measurable_snd
  have S : MeasurableSet {w : ℝ × ℝ | a < w.1 ∧ w.2 ∈ Ioo (0:ℝ) 1 ∧ w.1 < bet v k w.2} := by
    have e : {w : ℝ × ℝ | a < w.1 ∧ w.2 ∈ Ioo (0:ℝ) 1 ∧ w.1 < bet v k w.2}
        = {w | a < w.1} ∩ ({w | w.2 ∈ Ioo (0:ℝ) 1}
          ∩ {w | w.1 < (Ioo (0:ℝ) 1).indicator (bet v k) w.2}) := by
      ext w
      simp only [mem_setOf_eq, mem_inter_iff]
      refine and_congr_right fun _ => and_congr_right fun h => ?_
      rw [indicator_of_mem h]
    rw [e]
    exact (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_Ioo.preimage measurable_snd).inter (measurableSet_lt measurable_fst bm))
  refine Measurable.ite S (measurable_const.mul ?_) measurable_const
  exact (measurable_const.div R).sub ((((hv.meas.comp R).sub measurable_fst).div R).div
    ((hv.meas.comp measurable_snd).sub measurable_fst))

/-- Bounds on the weights at levels above `c = beta tau`. -/
lemma Gam_facts (hv : JC v a) (hk : 1 ≤ k) {c tau y t : ℝ} (ac : a < c) (tm : tau ∈ Ioo (0:ℝ) 1)
    (bt : bet v k tau = c) (cy : c ≤ y) (ht : t ∈ Ioo (0:ℝ) 1) :
    0 ≤ Gam v k a (y, t) ∧ Gam v k a (y, t) ≤ k / tau ∧ (t ≤ tau → Gam v k a (y, t) = 0) := by
  have ay : a < y := ac.trans_le cy
  have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have nn : (0:ℝ) ≤ k / tau := div_nonneg k0 tm.1.le
  have e0 : t ≤ tau → ¬ y < bet v k t := fun h => by
    have : bet v k t ≤ bet v k tau := (hv.bet_mono hk).monotoneOn ht tm h
    exact not_lt.2 (this.trans (bt ▸ cy))
  rw [Gam_eq hv ay ht]
  refine ⟨?_, ?_, fun h => if_neg (e0 h)⟩
  swap
  all_goals split
  swap
  · exact nn
  · rename_i h
    have tt : tau < t := lt_of_not_ge fun c' => e0 c' h
    have r : tau ≤ JC.rs v y t := hv.le_rs_of_bet hk ay ht tm tt.le (bt ▸ cy)
    have r0 := tm.1.trans_le r
    have vy : 0 < v t - y := sub_pos.2 (h.trans (hv.bet_lt hk ht))
    have g0 : 0 ≤ JC.gz v y t := by
      have := (hv.rs_spec ay ht).2.2 t ⟨ht.1, le_rfl⟩
      exact le_trans (div_nonneg vy.le ht.1.le) this
    have d := div_nonneg g0 vy.le
    calc (k:ℝ) * (1 / JC.rs v y t - JC.gz v y t / (v t - y)) ≤ k * (1 / tau) :=
          mul_le_mul_of_nonneg_left (by
            have := one_div_le_one_div_of_le tm.1 r; linarith) k0
      _ = k / tau := by ring
  · have := hv.gam_facts hk ay ht (k := k)
    have e : JC.gam v k y t = k * (1 / JC.rs v y t - JC.gz v y t / (v t - y)) := by
      rename_i h
      unfold JC.gam
      rw [if_pos h, JC.Rm_eq ht, JC.Gm_eq ht]
    rw [← e]; exact this.1
  · exact le_rfl

variable {S R : Type*} [MeasurableSpace S] [MeasurableSpace R]
  (G : Rule k S R) (σ : Measure S) (ρ : Measure R)
  [IsProbabilityMeasure σ] [IsProbabilityMeasure ρ]

/-- `P(M_i < z)`. -/
noncomputable def Hm (hk : 1 ≤ k) (i : Fin (k+1)) (z : ℝ) : ℝ := G.play.H σ ρ hk i z

/-- The lower bound of 3.4 for one bidder. -/
lemma lower_i (hk : 1 ≤ k) (hv : JC v a) (h : G.NSR σ ρ v) {c tau : ℝ} (ac : a < c)
    (cB : c < bet v k 1) (tm : tau ∈ Ioo (0:ℝ) 1) (bt : bet v k tau = c) (i : Fin (k+1)) :
    ∫ z in c..(bet v k 1), Hm G σ ρ hk i z
      ≤ ∫ ω, {ω | tau < (ω.2 i).1}.indicator (fun ω =>
          (k:ℝ) / (ω.2 i).1 * (G.play.q i ω * (v (ω.2 i).1 - G.play.p ω))) ω ∂(μ σ ρ k) := by
  set m := μ σ ρ k with hm
  set B := bet v k 1 with hB
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  have Mm := G.play.Mm hk i
  have t1 := tm.2
  -- `∫_c^B H = ∫_tau^1 β' H(β)`
  have mono : StrictMonoOn (bet v k) (Ioc 0 1) := by
    intro x hx y hy xy
    have xI : x ∈ Ioo (0:ℝ) 1 := ⟨hx.1, xy.trans_le hy.2⟩
    rcases hy.2.eq_or_lt with e | h'
    · rw [e]; exact hv.bet_lt_one hk xI
    · exact hv.bet_mono hk xI ⟨hy.1, h'⟩ xy
  have path : ∀ x : ℝ, a < x ∨ x < c →
      (∫ t in Ioo tau 1, {t | x < bet v k t}.indicator (JC.gg' v k) t)
        = (volume.restrict (Ioo c B)).real (Ioi x) := by
    intro x _
    have R : (volume.restrict (Ioo c B)).real (Ioi x) = max (B - max c x) 0 := by
      rw [measureReal_restrict_apply measurableSet_Ioi]
      have : Ioi x ∩ Ioo c B = Ioo (max c x) B := by
        ext z
        simp only [mem_inter_iff, mem_Ioi, mem_Ioo, max_lt_iff]
        tauto
      rw [this, Real.volume_real_Ioo]
    have part : ∀ s, s ∈ Ioo (0:ℝ) 1 → tau ≤ s →
        (∀ t ∈ Ioo tau 1, x < bet v k t ↔ s < t) →
        (∫ t in Ioo tau 1, {t | x < bet v k t}.indicator (JC.gg' v k) t) = B - bet v k s := by
      intro s sI ts iff
      have e : ∫ t in Ioo tau 1, {t | x < bet v k t}.indicator (JC.gg' v k) t
          = ∫ t in Ioo tau 1, (Ioi s).indicator (JC.gg' v k) t := by
        refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
        have := iff t ht
        by_cases c' : s < t
        · rw [indicator_of_mem (show t ∈ {t | x < bet v k t} from this.2 c'),
            indicator_of_mem (show t ∈ Ioi s from c')]
        · rw [indicator_of_notMem (show t ∉ {t | x < bet v k t} from mt this.1 c'),
            indicator_of_notMem (show t ∉ Ioi s from c')]
      have s' : Ioo tau 1 ∩ Ioi s = Ioo s 1 := by
        ext t
        simp only [mem_inter_iff, mem_Ioo, mem_Ioi]
        exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨ts.trans_lt h.1, h.2⟩, h.1⟩⟩
      rw [e, setIntegral_indicator measurableSet_Ioi, s', ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le sI.2.le, hv.bet_ftc hk sI.1 sI.2.le le_rfl]
    have tI : ∀ t ∈ Ioo tau 1, t ∈ Ioc (0:ℝ) 1 := fun t ht => ⟨tm.1.trans ht.1, ht.2.le⟩
    have tauI : tau ∈ Ioc (0:ℝ) 1 := ⟨tm.1, tm.2.le⟩
    rw [R]
    by_cases x1 : x < c
    · rw [part tau tm le_rfl fun t ht => iff_of_true
        (x1.trans (bt ▸ mono tauI (tI t ht) ht.1)) ht.1, bt, max_eq_left x1.le,
        max_eq_left (sub_nonneg.2 cB.le)]
    push Not at x1
    by_cases x2 : x < B
    · have ax : a < x := ac.trans_le x1
      obtain ⟨s, sI, bs⟩ := hv.bet_surj hk ax x2
      have sI' : s ∈ Ioc (0:ℝ) 1 := ⟨sI.1, sI.2.le⟩
      have ts : tau ≤ s := le_of_not_gt fun c' => by
        have := mono sI' tauI c'
        rw [bs, bt] at this
        exact absurd this (not_lt.2 x1)
      rw [part s sI ts fun t ht => by rw [← bs]; exact mono.lt_iff_lt sI' (tI t ht), bs,
        max_eq_right x1, max_eq_left (sub_nonneg.2 x2.le)]
    · push Not at x2
      have z : ∀ t ∈ Ioo tau 1, {t | x < bet v k t}.indicator (JC.gg' v k) t = 0 := by
        intro t ht
        refine indicator_of_notMem (fun (c' : x < bet v k t) => ?_) _
        have := hv.bet_lt_one hk ⟨tm.1.trans ht.1, ht.2⟩
        exact absurd (c'.trans this) (not_lt.2 x2)
      rw [setIntegral_congr_fun measurableSet_Ioo z, integral_zero,
        max_eq_right (by have := le_max_right c x; linarith)]
  have ggI : IntegrableOn (JC.gg' v k) (Ioo tau 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le t1.le).1 (hv.gg_ii hk tm.1 t1.le le_rfl)
  have bmon : Measurable ((Ioo (0:ℝ) 1).indicator (bet v k)) := hv.bet_meas_on hk
  have swap : ∫ z in c..B, Hm G σ ρ hk i z
      = ∫ t in Ioo tau 1, JC.gg' v k t * Hm G σ ρ hk i (bet v k t) := by
    have H1 : ∀ z, Hm G σ ρ hk i z
        = ∫ ω, {ω | G.play.M hk i ω < z}.indicator (fun _ => (1:ℝ)) ω ∂m := by
      intro z
      rw [integral_indicator_const _ (show MeasurableSet {ω | G.play.M hk i ω < z} from
        measurableSet_lt Mm measurable_const), smul_eq_mul, mul_one]
      rfl
    have L : ∫ z in c..B, Hm G σ ρ hk i z
        = ∫ ω, (volume.restrict (Ioo c B)).real (Ioi (G.play.M hk i ω)) ∂m := by
      rw [intervalIntegral.integral_of_le cB.le, integral_Ioc_eq_integral_Ioo]
      have A : MeasurableSet {w : ℝ × (S × (Fin (k+1) → ℝ × R)) | G.play.M hk i w.2 < w.1} :=
        measurableSet_lt (Mm.comp measurable_snd) measurable_fst
      have I : Integrable (Function.uncurry fun (z : ℝ) (ω : S × (Fin (k+1) → ℝ × R)) =>
          {ω | G.play.M hk i ω < z}.indicator (fun _ => (1:ℝ)) ω)
          ((volume.restrict (Ioo c B)).prod m) := (integrable_const (1:ℝ)).indicator A
      rw [show (fun z => Hm G σ ρ hk i z) = _ from funext H1, integral_integral_swap I]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      have e : (fun z => {ω | G.play.M hk i ω < z}.indicator (fun _ => (1:ℝ)) ω)
          = (Ioi (G.play.M hk i ω)).indicator (fun _ => 1) := by
        funext z; simp only [indicator_apply, mem_setOf_eq, mem_Ioi]
      show ∫ z in Ioo c B, {ω | G.play.M hk i ω < z}.indicator (fun _ => (1:ℝ)) ω = _
      rw [e, integral_indicator_const _ measurableSet_Ioi, smul_eq_mul, mul_one]
    have Rr : ∫ t in Ioo tau 1, JC.gg' v k t * Hm G σ ρ hk i (bet v k t)
        = ∫ ω, (∫ t in Ioo tau 1, {t | G.play.M hk i ω < bet v k t}.indicator (JC.gg' v k) t)
          ∂m := by
      have e : ∀ t ∈ Ioo tau 1, JC.gg' v k t * Hm G σ ρ hk i (bet v k t)
          = ∫ ω, {t | G.play.M hk i ω < bet v k t}.indicator (JC.gg' v k) t ∂m := by
        intro t _
        rw [H1, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun ω => ?_)
        by_cases c' : G.play.M hk i ω < bet v k t
        · simp only [indicator_of_mem (show ω ∈ {ω | G.play.M hk i ω < bet v k t} from c'),
            indicator_of_mem (show t ∈ {t | G.play.M hk i ω < bet v k t} from c'), mul_one]
        · simp only [indicator_of_notMem (show ω ∉ {ω | G.play.M hk i ω < bet v k t} from c'),
            indicator_of_notMem (show t ∉ {t | G.play.M hk i ω < bet v k t} from c'), mul_zero]
      rw [setIntegral_congr_fun measurableSet_Ioo e]
      refine integral_integral_swap ?_
      have A : MeasurableSet {w : ℝ × (S × (Fin (k+1) → ℝ × R)) |
          G.play.M hk i w.2 < (Ioo (0:ℝ) 1).indicator (bet v k) w.1} :=
        measurableSet_lt (Mm.comp measurable_snd) (bmon.comp measurable_fst)
      have I : Integrable (fun w : ℝ × (S × (Fin (k+1) → ℝ × R)) =>
          {w : ℝ × (S × (Fin (k+1) → ℝ × R)) |
            G.play.M hk i w.2 < (Ioo (0:ℝ) 1).indicator (bet v k) w.1}.indicator
            (fun w => JC.gg' v k w.1) w) ((volume.restrict (Ioo tau 1)).prod m) :=
        (ggI.comp_fst m).indicator A
      refine I.congr ?_
      have : ∀ᵐ w ∂((volume.restrict (Ioo tau 1)).prod m), w.1 ∈ Ioo tau 1 :=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
      filter_upwards [this] with w hw
      have w1 : w.1 ∈ Ioo (0:ℝ) 1 := ⟨tm.1.trans hw.1, hw.2⟩
      show _ = {t | G.play.M hk i w.2 < bet v k t}.indicator (JC.gg' v k) w.1
      simp only [indicator_apply, mem_setOf_eq, w1, if_true]
    rw [L, Rr]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    refine (path _ ?_).symm
    rcases lt_or_ge (G.play.M hk i ω) c with h' | h'
    · exact Or.inr h'
    · exact Or.inl (ac.trans_le h')
  -- pointwise in the type
  set F : S × (Fin (k+1) → ℝ × R) → ℝ := {ω | tau < (ω.2 i).1}.indicator (fun ω =>
    (k:ℝ) / (ω.2 i).1 * (G.play.q i ω * (v (ω.2 i).1 - G.play.p ω))) with hF
  have Tm : Measurable (fun ω : S × (Fin (k+1) → ℝ × R) => (ω.2 i).1) :=
    measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd)
  have Fm : Measurable F := (((measurable_const.div Tm)).mul ((G.play.hqm i).mul
    ((hv.meas.comp Tm).sub (p_meas G.play)))).indicator (measurableSet_lt measurable_const Tm)
  have ob := no_overbid G σ ρ hv h
  have qpv : ∀ᵐ ω ∂m, |G.play.q i ω * (v (ω.2 i).1 - G.play.p ω)| ≤ |v (ω.2 i).1| := by
    filter_upwards [ob, T_ae σ ρ (k := k) i] with ω ho ht
    by_cases z : G.play.q i ω = 0
    · rw [z, zero_mul, abs_zero]; exact abs_nonneg _
    have e : G.play.p ω = G.play.b i ω := le_antisymm
      (Finset.sup'_le _ _ fun j _ => G.play.hqw i ω z j)
      (Finset.le_sup' (fun j => G.play.b j ω) (Finset.mem_univ i))
    have le := ho i z
    have v0 : 0 ≤ v (ω.2 i).1 := hv.a0.trans (hv.a_lt ht).le
    have p0 := p_nonneg G.play ω
    rw [abs_mul, abs_of_nonneg (G.play.hq0 _ _), abs_of_nonneg v0,
      abs_of_nonneg (by rw [e]; linarith)]
    exact (mul_le_of_le_one_left (by rw [e]; linarith) (G.play.q_le_one _ _)).trans (by linarith)
  have Fi : Integrable F m := by
    refine Integrable.mono' (g := fun ω => k/tau * |v (ω.2 i).1|)
      ((vT_int σ ρ hv i).abs.const_mul _) Fm.aestronglyMeasurable ?_
    filter_upwards [qpv] with ω hω
    rw [Real.norm_eq_abs, hF]
    by_cases c' : ω ∈ {ω | tau < (ω.2 i).1}
    swap
    · rw [indicator_of_notMem c', abs_zero]
      exact mul_nonneg (div_nonneg k0.le tm.1.le) (abs_nonneg _)
    rw [indicator_of_mem c', abs_mul, abs_of_nonneg (div_nonneg k0.le (tm.1.trans c').le)]
    exact mul_le_mul (div_le_div_of_nonneg_left k0.le tm.1 (le_of_lt c')) hω (abs_nonneg _)
      (div_nonneg k0.le tm.1.le)
  have U := upd_pres_μ σ ρ (k := k) i
  have Ui : Integrable (fun w : ℝ × (S × (Fin (k+1) → ℝ × R)) => F (upd i w.1 w.2))
      (τ.prod m) := U.integrable_comp_of_integrable Fi
  have e : ∫ ω, F ω ∂m = ∫ t, ∫ ω, F (upd i t ω) ∂m ∂τ := by
    rw [← integral_prod _ Ui]
    have := integral_map (μ := τ.prod m) U.measurable.aemeasurable (f := F)
      (by rw [U.map_eq]; exact Fi.aestronglyMeasurable)
    rw [U.map_eq] at this
    exact this
  have FT : IntegrableOn (fun t => ∫ ω, F (upd i t ω) ∂m) (Ioo (0:ℝ) 1) := Ui.integral_prod_left
  have FTz : ∀ t ∈ Ioo (0:ℝ) 1, t ∉ Ioo tau 1 → ∫ ω, F (upd i t ω) ∂m = 0 := by
    intro t ht nt
    have : ∀ ω, F (upd i t ω) = 0 := fun ω => by
      refine indicator_of_notMem (fun (c' : tau < ((upd i t ω).2 i).1) => nt ⟨?_, ht.2⟩) _
      rwa [T_upd] at c'
    simp only [this, integral_zero]
  have e2 : ∫ t, ∫ ω, F (upd i t ω) ∂m ∂τ = ∫ t in Ioo tau 1, ∫ ω, F (upd i t ω) ∂m := by
    unfold τ
    exact (setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioo
      (Ioo_subset_Ioo tm.1.le le_rfl) fun t ht => FTz t ht.1 ht.2)
  rw [swap, e, e2]
  refine integral_mono_of_nonneg ?_ (FT.mono_set (Ioo_subset_Ioo tm.1.le le_rfl)) ?_
  · refine (ae_restrict_mem measurableSet_Ioo).mono fun t ht => ?_
    have tI : t ∈ Ioo (0:ℝ) 1 := ⟨tm.1.trans ht.1, ht.2⟩
    exact mul_nonneg (mul_nonneg (div_nonneg k0.le tI.1.le)
      (sub_nonneg.2 (hv.bet_lt hk tI).le)) measureReal_nonneg
  have NR := noRegretC G σ ρ hk hv h i
  have NR' : ∀ᵐ t ∂(volume.restrict (Ioo tau 1)), ∀ d : ℝ, 0 ≤ d → d ≤ beta v k 1 → d < v t →
      ENNReal.ofReal ((v t - d) * G.play.H σ ρ hk i d) + G.play.Pay σ ρ i t
        ≤ ENNReal.ofReal (v t) * G.play.W σ ρ i t :=
    ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo tm.1.le le_rfl) NR
  filter_upwards [NR', ae_restrict_mem measurableSet_Ioo] with t ht htm
  have tI : t ∈ Ioo (0:ℝ) 1 := ⟨tm.1.trans htm.1, htm.2⟩
  have b0 : 0 ≤ bet v k t := hv.a0.trans (hv.a_le_bet hk tI)
  have bv := hv.bet_lt hk tI
  have v0 : 0 < v t := b0.trans_lt bv
  have NRt := ht (bet v k t) b0 (hv.bet_lt_one hk tI).le bv
  have um := upd_meas2 (R := R) i t (S := S)
  have Wfin : G.play.W σ ρ i t ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (B77.W_le G.play σ ρ i t)
  have Rfin : ENNReal.ofReal (v t) * G.play.W σ ρ i t ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top Wfin
  have Pfin : G.play.Pay σ ρ i t ≠ ∞ := ne_top_of_le_ne_top Rfin (le_add_self.trans NRt)
  have HHnn : 0 ≤ (v t - bet v k t) * G.play.H σ ρ hk i (bet v k t) :=
    mul_nonneg (sub_nonneg.2 bv.le) measureReal_nonneg
  have r := ENNReal.toReal_mono Rfin NRt
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top Pfin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal HHnn, ENNReal.toReal_ofReal v0.le] at r
  have f1m : Measurable (fun ω => G.play.q i (upd i t ω)) := (G.play.hqm i).comp um
  have f2m : Measurable (fun ω => G.play.q i (upd i t ω) * G.play.b i (upd i t ω)) :=
    f1m.mul ((G.play.bm i).comp um)
  have f10 : ∀ ω, 0 ≤ G.play.q i (upd i t ω) := fun ω => G.play.hq0 _ _
  have f20 : ∀ ω, 0 ≤ G.play.q i (upd i t ω) * G.play.b i (upd i t ω) :=
    fun ω => mul_nonneg (f10 ω) (b_nonneg G.play _ _)
  have i1 : Integrable (fun ω => G.play.q i (upd i t ω)) m :=
    Integrable.of_bound f1m.aestronglyMeasurable 1 (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (f10 ω)]; exact G.play.q_le_one _ _)
  have i2 : Integrable (fun ω => G.play.q i (upd i t ω) * G.play.b i (upd i t ω)) m :=
    (lintegral_ofReal_ne_top_iff_integrable f2m.aestronglyMeasurable (ae_of_all _ f20)).1 Pfin
  have Wr : (G.play.W σ ρ i t).toReal = ∫ ω, G.play.q i (upd i t ω) ∂m :=
    (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ f10) f1m.aestronglyMeasurable).symm
  have Pr : (G.play.Pay σ ρ i t).toReal
      = ∫ ω, G.play.q i (upd i t ω) * G.play.b i (upd i t ω) ∂m :=
    (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ f20) f2m.aestronglyMeasurable).symm
  have E : ∫ ω, F (upd i t ω) ∂m = (k:ℝ)/t * (v t * (∫ ω, G.play.q i (upd i t ω) ∂m)
      - ∫ ω, G.play.q i (upd i t ω) * G.play.b i (upd i t ω) ∂m) := by
    rw [← integral_const_mul, ← integral_sub (i1.const_mul _) i2, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    have wp : G.play.q i (upd i t ω) * G.play.b i (upd i t ω)
        = G.play.q i (upd i t ω) * G.play.p (upd i t ω) := win_p G.play i _
    have c' : upd i t ω ∈ {ω | tau < (ω.2 i).1} := by
      show tau < ((upd i t ω).2 i).1
      rw [T_upd]; exact htm.1
    show F (upd i t ω) = _
    rw [hF, indicator_of_mem c', T_upd]; beta_reduce; rw [wp]; ring
  rw [E, ← Wr, ← Pr]
  show (k:ℝ)/t * (v t - bet v k t) * G.play.H σ ρ hk i (bet v k t) ≤ _
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) (div_nonneg k0.le tI.1.le)

end B77B
end
end ChainE

section ChainF
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace B77B
open B73 B77

variable {a : ℝ} {v : ℝ → ℝ} {k : ℕ}
variable {S R : Type*} [MeasurableSpace S] [MeasurableSpace R]
  (G : Rule k S R) (σ : Measure S) (ρ : Measure R)
  [IsProbabilityMeasure σ] [IsProbabilityMeasure ρ]

lemma int_types (i : Fin (k+1)) {F : S × (Fin (k+1) → ℝ × R) → ℝ}
    (Fi : Integrable F (μ σ ρ k)) :
    ∫ ω, F ω ∂(μ σ ρ k) = ∫ t, ∫ ω, F (upd i t ω) ∂(μ σ ρ k) ∂τ := by
  have U := upd_pres_μ σ ρ (k := k) i
  have Ui : Integrable (fun w : ℝ × (S × (Fin (k+1) → ℝ × R)) => F (upd i w.1 w.2))
      (τ.prod (μ σ ρ k)) := U.integrable_comp_of_integrable Fi
  rw [← integral_prod _ Ui]
  have := integral_map (μ := τ.prod (μ σ ρ k)) U.measurable.aemeasurable (f := F)
    (by rw [U.map_eq]; exact Fi.aestronglyMeasurable)
  rw [U.map_eq] at this
  exact this

/-- The weights above level `q`. -/
lemma mass (hv : JC v a) (hk : 1 ≤ k) {c tau q t : ℝ} (ac : a < c)
    (tm : tau ∈ Ioo (0:ℝ) 1) (bt : bet v k tau = c) (cq : c ≤ q) (ht : t ∈ Ioo (0:ℝ) 1)
    (tt : tau < t) (qb : q ≤ bet v k t) :
    IntegrableOn (fun y => Gam v k a (y, t) / (v t - y)) (Ioo q (bet v k 1)) ∧
    ∫ y in Ioo q (bet v k 1), Gam v k a (y, t) / (v t - y)
      = k * (JC.gz v q t / (v t - q) - 1 / t) ∧ JC.gz v q t / (v t - q) ≤ 1 / tau := by
  have aq : a < q := ac.trans_le cq
  set B := bet v k t with hB
  have BB : B < bet v k 1 := hv.bet_lt_one hk ht
  have Bv : B < v t := hv.bet_lt hk ht
  have M := hv.m_identity hk ht aq qb
  have eq1 : EqOn (fun y => Gam v k a (y, t) / (v t - y))
      (fun z => (k:ℝ) * (1 / JC.rs v z t - JC.gz v z t / (v t - z)) / (v t - z)) (Ioo q B) := by
    intro y hy
    simp only [Gam_eq hv (aq.trans hy.1) ht, ← hB, if_pos hy.2]
  have eq2 : ∀ y ∈ Ioo q (bet v k 1) \ Ioo q B, Gam v k a (y, t) / (v t - y) = 0 := by
    intro y hy
    have By : B ≤ y := le_of_not_gt fun h => hy.2 ⟨hy.1.1, h⟩
    rw [Gam_eq hv (aq.trans hy.1.1) ht, ← hB, if_neg (not_lt.2 By), zero_div]
  have sub : Ioo q B ⊆ Ioo q (bet v k 1) := Ioo_subset_Ioo le_rfl BB.le
  have i1 : IntegrableOn (fun y => Gam v k a (y, t) / (v t - y)) (Ioo q B) :=
    IntegrableOn.congr_fun ((intervalIntegrable_iff_integrableOn_Ioo_of_le qb).1 M.1) eq1.symm
      measurableSet_Ioo
  refine ⟨i1.of_forall_diff_eq_zero measurableSet_Ioo eq2, ?_, ?_⟩
  · rw [setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioo sub eq2,
      setIntegral_congr_fun measurableSet_Ioo eq1, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le qb]
    exact M.2
  · have r : tau ≤ JC.rs v q t := hv.le_rs_of_bet hk aq ht tm tt.le (bt ▸ cq)
    have S' := hv.rs_spec aq ht
    have r0 := S'.1.1
    have rI : JC.rs v q t ∈ Ioo (0:ℝ) 1 := ⟨r0, S'.1.2.trans_lt ht.2⟩
    have vq : 0 < v t - q := sub_pos.2 (qb.trans_lt Bv)
    have vr : v (JC.rs v q t) ≤ v t := hv.mono.monotoneOn rI ht S'.1.2
    rw [div_le_div_iff₀ vq tm.1, one_mul, ← S'.2.1]
    unfold JC.fz
    rw [div_mul_eq_mul_div, div_le_iff₀ r0]
    have h1 : (v (JC.rs v q t) - q) * tau ≤ (v t - q) * tau :=
      mul_le_mul_of_nonneg_right (by linarith) tm.1.le
    exact h1.trans (mul_le_mul_of_nonneg_left r vq.le)

/-- `∫` over `(c,B)` of the weights of one bidder against the swap integrand. -/
noncomputable def Dm (v : ℝ → ℝ) (a c : ℝ) (i : Fin (k+1))
    (ω : S × (Fin (k+1) → ℝ × R)) : ℝ :=
  ∫ y in Ioo c (bet v k 1), Gam v k a (y, (ω.2 i).1) / (v (ω.2 i).1 - y) * Phi G v y i ω

lemma Phi_weight (hv : JC v a) (hk : 1 ≤ k) {y : ℝ} (ay : a < y) (i : Fin (k+1))
    (ω : S × (Fin (k+1) → ℝ × R)) (ht : (ω.2 i).1 ∈ Ioo (0:ℝ) 1) :
    Gam v k a (y, (ω.2 i).1) / (v (ω.2 i).1 - y) * Phi G v y i ω
      = {ω | G.play.p ω < y}.indicator (fun ω => Gam v k a (y, (ω.2 i).1) * (1 - G.play.q i ω)
        - Gam v k a (y, (ω.2 i).1) / (v (ω.2 i).1 - y)
          * (G.play.q i ω * (y - G.play.p ω))) ω := by
  unfold Phi
  by_cases c : ω ∈ {ω | G.play.p ω < y}
  swap
  · rw [indicator_of_notMem c, indicator_of_notMem c, mul_zero]
  rw [indicator_of_mem c, indicator_of_mem c]
  by_cases z : Gam v k a (y, (ω.2 i).1) = 0
  · rw [z]; simp
  have yb : y < bet v k (ω.2 i).1 := by
    by_contra h
    exact z (by rw [Gam_eq hv ay ht, if_neg h])
  have vy : v (ω.2 i).1 - y ≠ 0 := (sub_pos.2 (yb.trans (hv.bet_lt hk ht))).ne'
  field_simp
  ring

variable (hk : 1 ≤ k) (hv : JC v a) (h : G.NSR σ ρ v) {c tau : ℝ} (ac : a < c)
  (cB : c < bet v k 1) (tm : tau ∈ Ioo (0:ℝ) 1) (bt : bet v k tau = c)

include hk hv h ac cB tm bt in
lemma Dm_le (i : Fin (k+1)) :
    Integrable (Dm G v a c i) (μ σ ρ k) ∧ ∫ ω, Dm G v a c i ω ∂(μ σ ρ k) ≤ 0 := by
  set m := μ σ ρ k with hm
  set B := bet v k 1 with hB
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  have kt : (0:ℝ) ≤ k/tau := div_nonneg k0.le tm.1.le
  have c0 : 0 ≤ c := hv.a0.trans ac.le
  have Tm : Measurable (fun ω : S × (Fin (k+1) → ℝ × R) => (ω.2 i).1) :=
    measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd)
  have pm := p_meas G.play
  set W : ℝ × (S × (Fin (k+1) → ℝ × R)) → ℝ := fun w => Gam v k a (w.1, (w.2.2 i).1) with hW
  have Wm : Measurable W := (Gam_meas hv hk).comp
    (measurable_fst.prodMk (Tm.comp measurable_snd))
  have vm : Measurable (fun w : ℝ × (S × (Fin (k+1) → ℝ × R)) => v (w.2.2 i).1 - w.1) :=
    ((hv.meas.comp Tm).comp measurable_snd).sub measurable_fst
  have Jm : MeasurableSet {w : ℝ × (S × (Fin (k+1) → ℝ × R)) | G.play.p w.2 < w.1} :=
    measurableSet_lt (pm.comp measurable_snd) measurable_fst
  have qm : Measurable (fun w : ℝ × (S × (Fin (k+1) → ℝ × R)) => G.play.q i w.2) :=
    (G.play.hqm i).comp measurable_snd
  set P1 : ℝ × (S × (Fin (k+1) → ℝ × R)) → ℝ :=
    {w | G.play.p w.2 < w.1}.indicator (fun w => W w * (1 - G.play.q i w.2)) with hP1
  set P2 : ℝ × (S × (Fin (k+1) → ℝ × R)) → ℝ :=
    {w | G.play.p w.2 < w.1}.indicator (fun w => W w / (v (w.2.2 i).1 - w.1)
      * (G.play.q i w.2 * (w.1 - G.play.p w.2))) with hP2
  have P1m : Measurable P1 := (Wm.mul (measurable_const.sub qm)).indicator Jm
  have P2m : Measurable P2 :=
    ((Wm.div vm).mul (qm.mul (measurable_fst.sub (pm.comp measurable_snd)))).indicator Jm
  set l := volume.restrict (Ioo c B) with hl
  have ae1 : ∀ᵐ w ∂(l.prod m), w.1 ∈ Ioo c B :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  have ae2 : ∀ᵐ w ∂(l.prod m), (w.2.2 i).1 ∈ Ioo (0:ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.ae (T_ae σ ρ (k := k) i)
  have P1i : Integrable P1 (l.prod m) := by
    refine Integrable.of_bound P1m.aestronglyMeasurable (k/tau) ?_
    filter_upwards [ae1, ae2] with w h1 h2
    rw [Real.norm_eq_abs, hP1]
    by_cases c' : w ∈ {w : ℝ × (S × (Fin (k+1) → ℝ × R)) | G.play.p w.2 < w.1}
    swap
    · rw [indicator_of_notMem c', abs_zero]; exact kt
    have F := Gam_facts hv hk ac tm bt h1.1.le h2
    have q0 := G.play.hq0 i w.2
    have q1 := G.play.q_le_one i w.2
    rw [indicator_of_mem c', abs_of_nonneg (mul_nonneg F.1 (by linarith))]
    exact (mul_le_of_le_one_right F.1 (by linarith)).trans F.2.1
  -- the singular part: its integral in `y` is bounded
  have sec : ∀ ω : S × (Fin (k+1) → ℝ × R), (ω.2 i).1 ∈ Ioo (0:ℝ) 1 →
      IntegrableOn (fun y => Gam v k a (y, (ω.2 i).1) / (v (ω.2 i).1 - y)) (Ioo c B) ∧
      (∫ y in Ioo c B, Gam v k a (y, (ω.2 i).1) / (v (ω.2 i).1 - y)) ≤ k/tau ∧
      ∀ y ∈ Ioo c B, 0 ≤ Gam v k a (y, (ω.2 i).1) / (v (ω.2 i).1 - y) := by
    intro ω ht
    have nn : ∀ y ∈ Ioo c B, 0 ≤ Gam v k a (y, (ω.2 i).1) / (v (ω.2 i).1 - y) := by
      intro y hy
      by_cases z : Gam v k a (y, (ω.2 i).1) = 0
      · rw [z, zero_div]
      have yb : y < bet v k (ω.2 i).1 := by
        by_contra h'
        exact z (by rw [Gam_eq hv (ac.trans hy.1) ht, if_neg h'])
      exact div_nonneg (Gam_facts hv hk ac tm bt hy.1.le ht).1
        (sub_pos.2 (yb.trans (hv.bet_lt hk ht))).le
    by_cases tt : tau < (ω.2 i).1
    swap
    · have z : ∀ y ∈ Ioo c B, Gam v k a (y, (ω.2 i).1) / (v (ω.2 i).1 - y) = 0 := by
        intro y hy
        rw [(Gam_facts hv hk ac tm bt hy.1.le ht).2.2 (not_lt.1 tt), zero_div]
      refine ⟨?_, ?_, nn⟩
      · exact IntegrableOn.congr_fun integrableOn_zero (fun y hy => (z y hy).symm)
          measurableSet_Ioo
      · rw [setIntegral_congr_fun measurableSet_Ioo z, integral_zero]; exact kt
    have cb : c ≤ bet v k (ω.2 i).1 :=
      bt ▸ (hv.bet_mono hk tm ht tt).le
    obtain ⟨i1, i2, i3⟩ := mass hv hk ac tm bt le_rfl ht tt cb
    refine ⟨i1, ?_, nn⟩
    rw [i2]
    have h1 : JC.gz v c (ω.2 i).1 / (v (ω.2 i).1 - c) - 1 / (ω.2 i).1 ≤ 1/tau := by
      have : 0 ≤ 1 / (ω.2 i).1 := one_div_nonneg.2 ht.1.le
      linarith
    exact (mul_le_mul_of_nonneg_left h1 k0.le).trans_eq (by ring)
  have P2b : ∀ ω : S × (Fin (k+1) → ℝ × R), (ω.2 i).1 ∈ Ioo (0:ℝ) 1 → ∀ y ∈ Ioo c B,
      ‖P2 (y, ω)‖ ≤ B * (Gam v k a (y, (ω.2 i).1) / (v (ω.2 i).1 - y)) := by
    intro ω ht y hy
    have nn := (sec ω ht).2.2 y hy
    have B0 : 0 ≤ B := c0.trans cB.le
    rw [Real.norm_eq_abs, hP2]
    by_cases c' : (y, ω) ∈ {w : ℝ × (S × (Fin (k+1) → ℝ × R)) | G.play.p w.2 < w.1}
    swap
    · rw [indicator_of_notMem c', abs_zero]; exact mul_nonneg B0 nn
    have py : G.play.p ω < y := c'
    have p0 := p_nonneg G.play ω
    have q0 := G.play.hq0 i ω
    have q1 := G.play.q_le_one i ω
    rw [indicator_of_mem c']
    show |Gam v k a (y, (ω.2 i).1) / (v (ω.2 i).1 - y) * (G.play.q i ω * (y - G.play.p ω))| ≤ _
    rw [abs_of_nonneg (mul_nonneg nn (mul_nonneg q0 (by linarith))), mul_comm B]
    refine mul_le_mul_of_nonneg_left ?_ nn
    exact (mul_le_of_le_one_left (by linarith) q1).trans (by linarith [hy.2])
  have P2i : Integrable P2 (l.prod m) := by
    refine (integrable_prod_iff' P2m.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [T_ae σ ρ (k := k) i] with ω ht
      refine Integrable.mono' ((sec ω ht).1.const_mul B)
        (P2m.comp measurable_prodMk_right).aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Ioo).mono fun y hy => P2b ω ht y hy)
    · refine Integrable.mono' (integrable_const (B * (k/tau)))
        (P2m.norm.stronglyMeasurable.integral_prod_left' (μ := l)).aestronglyMeasurable ?_
      filter_upwards [T_ae σ ρ (k := k) i] with ω ht
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun y => norm_nonneg _)]
      have B0 : 0 ≤ B := c0.trans cB.le
      refine le_trans (integral_mono_of_nonneg (ae_of_all _ fun y => norm_nonneg _)
        ((sec ω ht).1.const_mul B)
        ((ae_restrict_mem measurableSet_Ioo).mono fun y hy => P2b ω ht y hy)) ?_
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (sec ω ht).2.1 B0
  have Pi' : Integrable (fun w => P1 w - P2 w) (l.prod m) := P1i.sub P2i
  have eqD : ∀ᵐ ω ∂m, Dm G v a c i ω = ∫ y, (P1 (y, ω) - P2 (y, ω)) ∂l := by
    filter_upwards [T_ae σ ρ (k := k) i] with ω ht
    refine setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
    show _ = P1 (y, ω) - P2 (y, ω)
    rw [Phi_weight G hv hk (ac.trans hy.1) i ω ht, hP1, hP2]
    by_cases c' : G.play.p ω < y
    · rw [indicator_of_mem (show ω ∈ {ω | G.play.p ω < y} from c'),
        indicator_of_mem (show (y, ω) ∈ {w : ℝ × (S × (Fin (k+1) → ℝ × R)) |
          G.play.p w.2 < w.1} from c'),
        indicator_of_mem (show (y, ω) ∈ {w : ℝ × (S × (Fin (k+1) → ℝ × R)) |
          G.play.p w.2 < w.1} from c')]
    · rw [indicator_of_notMem (show ω ∉ {ω | G.play.p ω < y} from c'),
        indicator_of_notMem (show (y, ω) ∉ {w : ℝ × (S × (Fin (k+1) → ℝ × R)) |
          G.play.p w.2 < w.1} from c'),
        indicator_of_notMem (show (y, ω) ∉ {w : ℝ × (S × (Fin (k+1) → ℝ × R)) |
          G.play.p w.2 < w.1} from c'), sub_zero]
  have Di : Integrable (Dm G v a c i) m :=
    (Pi'.integral_prod_right).congr (eqD.mono fun ω e => e.symm)
  refine ⟨Di, ?_⟩
  rw [integral_congr_ae eqD, ← integral_integral_swap (f := fun y ω => P1 (y, ω) - P2 (y, ω)) Pi']
  refine integral_nonpos_of_ae ?_
  have sl : ∀ᵐ y ∂l, Integrable (fun ω => P1 (y, ω) - P2 (y, ω)) m := Pi'.prod_right_ae
  filter_upwards [sl, ae_restrict_mem measurableSet_Ioo] with y hy yI
  have ay : a < y := ac.trans yI.1
  have y0 : 0 ≤ y := hv.a0.trans ay.le
  have Fe : (fun ω => P1 (y, ω) - P2 (y, ω)) =ᵐ[m]
      fun ω => Gam v k a (y, (ω.2 i).1) / (v (ω.2 i).1 - y) * Phi G v y i ω := by
    filter_upwards [T_ae σ ρ (k := k) i] with ω ht
    rw [Phi_weight G hv hk ay i ω ht, hP1, hP2]
    by_cases c' : G.play.p ω < y
    · rw [indicator_of_mem (show ω ∈ {ω | G.play.p ω < y} from c'),
        indicator_of_mem (show (y, ω) ∈ {w : ℝ × (S × (Fin (k+1) → ℝ × R)) |
          G.play.p w.2 < w.1} from c'),
        indicator_of_mem (show (y, ω) ∈ {w : ℝ × (S × (Fin (k+1) → ℝ × R)) |
          G.play.p w.2 < w.1} from c')]
    · rw [indicator_of_notMem (show ω ∉ {ω | G.play.p ω < y} from c'),
        indicator_of_notMem (show (y, ω) ∉ {w : ℝ × (S × (Fin (k+1) → ℝ × R)) |
          G.play.p w.2 < w.1} from c'),
        indicator_of_notMem (show (y, ω) ∉ {w : ℝ × (S × (Fin (k+1) → ℝ × R)) |
          G.play.p w.2 < w.1} from c'), sub_zero]
  have Fi := hy.congr Fe
  rw [integral_congr_ae Fe, int_types σ ρ i Fi]
  refine integral_nonpos_of_ae ?_
  filter_upwards [swap_up G σ ρ hk hv h i, τ_ae_mem] with t ht tI
  have e : ∀ ω : S × (Fin (k+1) → ℝ × R),
      Gam v k a (y, ((upd i t ω).2 i).1) / (v ((upd i t ω).2 i).1 - y) * Phi G v y i (upd i t ω)
        = Gam v k a (y, t) / (v t - y) * Phi G v y i (upd i t ω) := fun ω => by rw [T_upd]
  rw [integral_congr_ae (ae_of_all _ e), integral_const_mul]
  refine mul_nonpos_of_nonneg_of_nonpos ?_ (ht y y0)
  by_cases z : Gam v k a (y, t) = 0
  · rw [z, zero_div]
  have yb : y < bet v k t := by
    by_contra h'
    exact z (by rw [Gam_eq hv ay tI, if_neg h'])
  exact div_nonneg (Gam_facts hv hk ac tm bt yI.1.le tI).1
    (sub_pos.2 (yb.trans (hv.bet_lt hk tI))).le

end B77B
end
end ChainF

section ChainG
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace B77B
open B73 B77

variable {a : ℝ} {v : ℝ → ℝ} {k : ℕ}
variable {S R : Type*} [MeasurableSpace S] [MeasurableSpace R]
  (G : Rule k S R) (σ : Measure S) (ρ : Measure R)
  [IsProbabilityMeasure σ] [IsProbabilityMeasure ρ]

/-- `P(b_i < y | type t, state s)`. -/
noncomputable def cf (y : ℝ) (s : S) (i : Fin (k+1)) (t : ℝ) : ℝ :=
  ∫ r, {r | G.B i (s, (t, r)) < y}.indicator (fun _ => (1:ℝ)) r ∂ρ

noncomputable def mmf (y : ℝ) (s : S) (i : Fin (k+1)) : ℝ := ∫ t, cf G ρ y s i t ∂τ

lemma cf_meas (i : Fin (k+1)) :
    Measurable (fun w : (ℝ × S) × ℝ => cf G ρ w.1.1 w.1.2 i w.2) := by
  have A : MeasurableSet {z : ((ℝ × S) × ℝ) × R | G.B i (z.1.1.2, (z.1.2, z.2)) < z.1.1.1} :=
    measurableSet_lt ((G.hBm i).comp ((measurable_fst.comp measurable_fst).snd.prodMk
      (measurable_fst.snd.prodMk measurable_snd))) (measurable_fst.comp measurable_fst).fst
  have : StronglyMeasurable (fun z : ((ℝ × S) × ℝ) × R =>
      {z : ((ℝ × S) × ℝ) × R | G.B i (z.1.1.2, (z.1.2, z.2)) < z.1.1.1}.indicator
        (fun _ => (1:ℝ)) z) := (measurable_const.indicator A).stronglyMeasurable
  exact (this.integral_prod_right' (ν := ρ)).measurable

lemma cf_nonneg (y : ℝ) (s : S) (i : Fin (k+1)) (t : ℝ) : 0 ≤ cf G ρ y s i t :=
  integral_nonneg fun _ => indicator_apply_nonneg fun _ => zero_le_one

lemma cf_le_one (y : ℝ) (s : S) (i : Fin (k+1)) (t : ℝ) : cf G ρ y s i t ≤ 1 := by
  have m : MeasurableSet {r : R | G.B i (s, (t, r)) < y} :=
    measurableSet_lt ((G.hBm i).comp (measurable_const.prodMk
      (measurable_const.prodMk measurable_id))) measurable_const
  unfold cf
  rw [integral_indicator_const _ m, smul_eq_mul, mul_one]
  exact measureReal_le_one

lemma cf_t (y : ℝ) (s : S) (i : Fin (k+1)) : Measurable (cf G ρ y s i) :=
  (cf_meas G ρ i).comp ((measurable_const (a := (y, s))).prodMk measurable_id)

lemma mmf_meas (i : Fin (k+1)) : Measurable (fun w : ℝ × S => mmf G ρ w.1 w.2 i) :=
  ((cf_meas G ρ i).stronglyMeasurable.integral_prod_right' (ν := τ)).measurable

lemma mmf_nonneg (y : ℝ) (s : S) (i : Fin (k+1)) : 0 ≤ mmf G ρ y s i :=
  integral_nonneg fun _ => cf_nonneg G ρ y s i _

lemma mmf_le_one (y : ℝ) (s : S) (i : Fin (k+1)) : mmf G ρ y s i ≤ 1 := by
  refine (integral_mono_of_nonneg (ae_of_all _ fun t => cf_nonneg G ρ y s i t)
    (integrable_const (1:ℝ)) (ae_of_all _ fun t => cf_le_one G ρ y s i t)).trans_eq ?_
  simp

/-- The types. -/
def Ty (ω : S × (Fin (k+1) → ℝ × R)) : Fin (k+1) → ℝ := fun j => (ω.2 j).1

lemma Ty_meas : Measurable (Ty (k := k) (S := S) (R := R)) :=
  measurable_pi_iff.2 fun j => measurable_fst.comp ((measurable_pi_apply j).comp measurable_snd)

lemma Ty_pres : MeasurePreserving (Ty (k := k) (S := S) (R := R)) (μ σ ρ k)
    (Measure.pi fun _ : Fin (k+1) => τ) := by
  have h1 : MeasurePreserving (Prod.snd : S × (Fin (k+1) → ℝ × R) → _) (μ σ ρ k) (π ρ k) := by
    unfold μ; exact measurePreserving_snd
  have h2 : MeasurePreserving (fun (x : Fin (k+1) → ℝ × R) (j : Fin (k+1)) => (x j).1) (π ρ k)
      (Measure.pi fun _ : Fin (k+1) => τ) := by
    unfold π
    exact measurePreserving_pi (fun _ => ν ρ) (fun _ => τ)
      (f := fun _ => Prod.fst) (fun _ => by unfold ν; exact measurePreserving_fst)
  exact h2.comp h1

lemma Ty_ae : ∀ᵐ t ∂(Measure.pi fun _ : Fin (k+1) => τ), ∀ i, t i ∈ Ioo (0:ℝ) 1 :=
  ae_all_iff.2 fun i =>
    (measurePreserving_eval (fun _ : Fin (k+1) => τ) i).quasiMeasurePreserving.ae τ_ae_mem

/-- Independence: given `s`, the events `b_j < y`, `j ∈ J`, factorise over the types. -/
lemma decomp (y : ℝ) (J : Finset (Fin (k+1))) (K : (Fin (k+1) → ℝ) → ℝ) (Km : Measurable K)
    (C : ℝ) (KC : ∀ᵐ t ∂(Measure.pi fun _ : Fin (k+1) => τ), |K t| ≤ C) :
    ∫ ω, {ω | ∀ j ∈ J, G.play.b j ω < y}.indicator (fun ω => K (Ty ω)) ω ∂(μ σ ρ k)
      = ∫ s, (∫ t, (∏ j ∈ J, cf G ρ y s j (t j)) * K t
          ∂(Measure.pi fun _ : Fin (k+1) => τ)) ∂σ := by
  set F : S × (Fin (k+1) → ℝ × R) → ℝ :=
    {ω | ∀ j ∈ J, G.play.b j ω < y}.indicator (fun ω => K (Ty ω)) with hF
  have Am : MeasurableSet {ω : S × (Fin (k+1) → ℝ × R) | ∀ j ∈ J, G.play.b j ω < y} := by
    have : {ω : S × (Fin (k+1) → ℝ × R) | ∀ j ∈ J, G.play.b j ω < y}
        = ⋂ j ∈ J, {ω | G.play.b j ω < y} := by
      ext ω; simp
    rw [this]
    exact J.measurableSet_biInter fun j _ => measurableSet_lt (G.play.bm j) measurable_const
  have Fm : Measurable F := (Km.comp Ty_meas).indicator Am
  have Fi : Integrable F (μ σ ρ k) := by
    refine Integrable.of_bound Fm.aestronglyMeasurable (max C 0) ?_
    filter_upwards [(Ty_pres σ ρ (k := k)).quasiMeasurePreserving.ae KC] with ω hω
    rw [Real.norm_eq_abs, hF]
    by_cases c : ω ∈ {ω | ∀ j ∈ J, G.play.b j ω < y}
    · rw [indicator_of_mem c]; exact hω.trans (le_max_left _ _)
    · rw [indicator_of_notMem c, abs_zero]; exact le_max_right _ _
  have Fi' : Integrable F (σ.prod (π ρ k)) := Fi
  show ∫ ω, F ω ∂(σ.prod (π ρ k)) = _
  rw [integral_prod F Fi']
  refine integral_congr_ae ?_
  filter_upwards [Fi'.prod_right_ae] with s hs
  have mp := measurePreserving_arrowProdEquivProdArrow ℝ R (Fin (k+1)) (fun _ => τ) (fun _ => ρ)
  set e := MeasurableEquiv.arrowProdEquivProdArrow ℝ R (Fin (k+1)) with he
  have mp' := mp.symm e
  have hs' : Integrable (fun x => F (s, x))
      (Measure.pi fun _ : Fin (k+1) => (τ.prod ρ)) := hs
  have I2 : Integrable (fun z => F (s, e.symm z))
      ((Measure.pi fun _ : Fin (k+1) => τ).prod (Measure.pi fun _ : Fin (k+1) => ρ)) :=
    mp'.integrable_comp_of_integrable hs'
  have E : ∫ x, F (s, x) ∂(π ρ k) = ∫ z, F (s, e.symm z)
      ∂((Measure.pi fun _ : Fin (k+1) => τ).prod (Measure.pi fun _ : Fin (k+1) => ρ)) :=
    (mp'.integral_comp' (fun x => F (s, x))).symm
  rw [E, integral_prod _ I2]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  set f : Fin (k+1) → R → ℝ := fun j r =>
    if j ∈ J then {r | G.B j (s, (t j, r)) < y}.indicator (fun _ => (1:ℝ)) r else 1 with hf
  have pt : ∀ u : Fin (k+1) → R, F (s, e.symm (t, u)) = (∏ j, f j (u j)) * K t := by
    intro u
    have b : ∀ j, G.play.b j (s, e.symm (t, u)) = G.B j (s, (t j, u j)) := fun j => rfl
    have T : Ty (s, e.symm (t, u)) = t := rfl
    by_cases c : ∀ j ∈ J, G.B j (s, (t j, u j)) < y
    · have c' : (s, e.symm (t, u)) ∈ {ω | ∀ j ∈ J, G.play.b j ω < y} :=
        fun j hj => by rw [b]; exact c j hj
      have p : ∏ j, f j (u j) = 1 := by
        refine Finset.prod_eq_one fun j _ => ?_
        simp only [hf]
        split
        · rename_i hj
          exact indicator_of_mem (show u j ∈ {r | G.B j (s, (t j, r)) < y} from c j hj) _
        · rfl
      rw [hF, indicator_of_mem c', p, one_mul, T]
    · have c' : (s, e.symm (t, u)) ∉ {ω | ∀ j ∈ J, G.play.b j ω < y} :=
        fun h => c fun j hj => by rw [← b]; exact h j hj
      push Not at c
      obtain ⟨j, hj, ny⟩ := c
      have p : ∏ j, f j (u j) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        simp only [hf, if_pos hj]
        exact indicator_of_notMem (show u j ∉ {r | G.B j (s, (t j, r)) < y} from not_lt.2 ny) _
      rw [hF, indicator_of_notMem c', p, zero_mul]
  show ∫ u, F (s, e.symm (t, u)) ∂(Measure.pi fun _ : Fin (k+1) => ρ) = _
  rw [integral_congr_ae (ae_of_all _ pt), integral_mul_const,
    integral_fintype_prod_eq_prod (μ := fun _ : Fin (k+1) => ρ) f]
  congr 1
  rw [← Finset.prod_subset (Finset.subset_univ J) (fun j _ hj => by
    simp only [hf, if_neg hj, integral_const, probReal_univ, smul_eq_mul, mul_one])]
  refine Finset.prod_congr rfl fun j hj => ?_
  simp only [hf, if_pos hj]
  rfl

end B77B
end
end ChainG

section ChainH
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace B77B
open B73 B77

attribute [local irreducible] cf

set_option maxHeartbeats 2000000

variable {a : ℝ} {v : ℝ → ℝ} {k : ℕ}
variable {S R : Type*} [MeasurableSpace S] [MeasurableSpace R]
  (G : Rule k S R) (σ : Measure S) (ρ : Measure R)
  [IsProbabilityMeasure σ] [IsProbabilityMeasure ρ]

/-- Right side of (P): `∑_i ∏_{j≠i} m_j`. -/
noncomputable def Yf (y : ℝ) (s : S) : ℝ := ∑ i, ∏ j ∈ Finset.univ.erase i, mmf G ρ y s j

/-- Left side of (P): `∫ ∏ c_i · kappa`. -/
noncomputable def Xf (v : ℝ → ℝ) (y : ℝ) (s : S) : ℝ :=
  ∫ t, (∏ i, cf G ρ y s i (t i)) * JC.kap v k y t ∂(Measure.pi fun _ : Fin (k+1) => τ)

noncomputable def K0 (v : ℝ → ℝ) (k : ℕ) (a y : ℝ) (t : Fin (k+1) → ℝ) : ℝ :=
  k / JC.R2 v a (y, JC.tmax t) - ∑ i, Gam v k a (y, t i)

lemma tmax_mem {t : Fin (k+1) → ℝ} (ht : ∀ i, t i ∈ Ioo (0:ℝ) 1) : JC.tmax t ∈ Ioo (0:ℝ) 1 := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin (k+1))) t
  unfold JC.tmax; rw [hj]; exact ht j

lemma le_tmax (t : Fin (k+1) → ℝ) (i : Fin (k+1)) : t i ≤ JC.tmax t :=
  Finset.le_sup' t (Finset.mem_univ i)

lemma Gam_gam (hv : JC v a) {y t : ℝ} (ay : a < y) (ht : t ∈ Ioo (0:ℝ) 1) :
    Gam v k a (y, t) = JC.gam v k y t := by
  rw [Gam_eq hv ay ht]
  unfold JC.gam
  rw [JC.Rm_eq ht, JC.Gm_eq ht]

lemma K0_kap (hv : JC v a) {y : ℝ} (ay : a < y) {t : Fin (k+1) → ℝ}
    (ht : ∀ i, t i ∈ Ioo (0:ℝ) 1) : K0 v k a y t = JC.kap v k y t := by
  have tm := tmax_mem ht
  unfold K0 JC.kap JC.rho
  rw [R2_eq ay tm, JC.Rm_eq tm]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Gam_gam hv ay (ht i)

lemma K0_meas (hv : JC v a) (hk : 1 ≤ k) :
    Measurable (fun w : ℝ × (Fin (k+1) → ℝ) => K0 v k a w.1 w.2) := by
  refine (measurable_const.div (hv.R2_meas.comp (measurable_fst.prodMk
    (JC.tmax_meas.comp measurable_snd)))).sub ?_
  exact Finset.measurable_fun_sum _ fun i _ => (Gam_meas hv hk).comp
    (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))

lemma mmf_eq (y : ℝ) (s : S) (j : Fin (k+1)) : mmf G ρ y s j = ∫ t, cf G ρ y s j t ∂τ := rfl

lemma XY (hk : 1 ≤ k) (hv : JC v a) {y : ℝ} (ay : a < y) (s : S) :
    Integrable (fun t => (∏ i, cf G ρ y s i (t i)) * JC.kap v k y t)
      (Measure.pi fun _ : Fin (k+1) => τ) ∧ Xf G ρ v y s ≤ Yf G ρ y s := by
  have := hv.ineqP hk ay (fun i => cf G ρ y s i) (fun i => cf_t G ρ y s i)
    (fun i t => cf_nonneg G ρ y s i t) (fun i t => cf_le_one G ρ y s i t)
    (fun i => mmf G ρ y s i) (fun i => rfl)
  exact ⟨this.1, this.2.1⟩

lemma Yf_meas : Measurable (fun w : ℝ × S => Yf G ρ w.1 w.2) :=
  Finset.measurable_fun_sum _ fun _ _ => Finset.measurable_fun_prod _ fun j _ => mmf_meas G ρ j

lemma Xf_meas (hk : 1 ≤ k) (hv : JC v a) :
    ∃ X : ℝ × S → ℝ, Measurable X ∧ ∀ y, a < y → ∀ s, X (y, s) = Xf G ρ v y s := by
  set F : (ℝ × S) × (Fin (k+1) → ℝ) → ℝ :=
    fun w => (∏ i, cf G ρ w.1.1 w.1.2 i (w.2 i)) * K0 v k a w.1.1 w.2 with hF
  have Fm : Measurable F := by
    refine (Finset.measurable_fun_prod _ fun i _ => ?_).mul
      ((K0_meas hv hk).comp (measurable_fst.fst.prodMk measurable_snd))
    exact (cf_meas G ρ i).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp
      measurable_snd))
  refine ⟨fun p => ∫ t, F (p, t) ∂(Measure.pi fun _ : Fin (k+1) => τ),
    (Fm.stronglyMeasurable.integral_prod_right'
      (ν := Measure.pi fun _ : Fin (k+1) => τ)).measurable, fun y ay s => ?_⟩
  refine integral_congr_ae (Ty_ae.mono fun t ht => ?_)
  simp only [hF]
  rw [K0_kap hv ay ht]

variable (hk : 1 ≤ k) (hv : JC v a) (h : G.NSR σ ρ v)

/-- The penalty for prices above `B`. -/
noncomputable def pen (v : ℝ → ℝ) (tau : ℝ) (ω : S × (Fin (k+1) → ℝ × R)) : ℝ :=
  {ω | tau < JC.tmax (Ty ω)}.indicator (fun ω => k * max (G.play.p ω - bet v k 1) 0
    / JC.tmax (Ty ω)) ω

lemma pen_meas (tau : ℝ) : Measurable (pen G v tau) := by
  have tm : Measurable (fun ω : S × (Fin (k+1) → ℝ × R) => JC.tmax (Ty ω)) :=
    JC.tmax_meas.comp Ty_meas
  exact ((measurable_const.mul (((p_meas G.play).sub_const _).max measurable_const)).div
    tm).indicator (measurableSet_lt measurable_const tm)

lemma pen_nonneg {tau : ℝ} (t0 : 0 ≤ tau) (ω : S × (Fin (k+1) → ℝ × R)) : 0 ≤ pen G v tau ω := by
  unfold pen
  by_cases c : ω ∈ {ω | tau < JC.tmax (Ty ω)}
  swap
  · rw [indicator_of_notMem c]
  rw [indicator_of_mem c]
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg k) (le_max_right _ _))
    (t0.trans (le_of_lt c))

include hv h in
/-- A winner does not bid above its value, so the price is below the highest value. -/
lemma good_ae : ∀ᵐ ω ∂(μ σ ρ k), (∀ i, Ty ω i ∈ Ioo (0:ℝ) 1) ∧ G.play.p ω ≤ v (JC.tmax (Ty ω))
    ∧ (∀ i, G.play.q i ω ≠ 0 → G.play.p ω = G.play.b i ω ∧ G.play.p ω ≤ v (Ty ω i)) := by
  filter_upwards [no_overbid G σ ρ hv h, ae_all_iff.2 (T_ae σ ρ (k := k))] with ω ho ht
  have w : ∀ i, G.play.q i ω ≠ 0 → G.play.p ω = G.play.b i ω ∧ G.play.p ω ≤ v (Ty ω i) := by
    intro i z
    have e : G.play.p ω = G.play.b i ω := le_antisymm
      (Finset.sup'_le _ _ fun j _ => G.play.hqw i ω z j)
      (Finset.le_sup' (fun j => G.play.b j ω) (Finset.mem_univ i))
    exact ⟨e, e ▸ ho i z⟩
  refine ⟨ht, ?_, w⟩
  have s : ∑ i, G.play.q i ω = 1 := G.play.hq1 ω
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ i, G.play.q i ω ≠ 0 by
    rw [s]; exact one_ne_zero)
  exact (w i hi).2.trans (hv.mono.monotoneOn (ht i) (tmax_mem ht) (le_tmax _ i))

include hv h in
lemma vmax_int : Integrable (fun ω : S × (Fin (k+1) → ℝ × R) => ∑ i, |v (ω.2 i).1|) (μ σ ρ k) :=
  integrable_finsetSum _ fun i _ => (vT_int σ ρ hv i).abs

include hv h in
lemma vmax_le : ∀ᵐ ω ∂(μ σ ρ k), |v (JC.tmax (Ty ω))| ≤ ∑ i, |v (ω.2 i).1| := by
  refine ae_of_all _ fun ω => ?_
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin (k+1))) (Ty ω)
  unfold JC.tmax
  rw [hj]
  exact Finset.single_le_sum (f := fun i => |v (ω.2 i).1|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ j)

include hk hv h in
lemma pen_int {tau : ℝ} (t0 : 0 < tau) : Integrable (pen G v tau) (μ σ ρ k) := by
  have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
  refine Integrable.mono' (g := fun ω => k/tau * ∑ i, |v (ω.2 i).1|)
    ((vmax_int G σ ρ hv h).const_mul _) (pen_meas G tau).aestronglyMeasurable ?_
  filter_upwards [good_ae G σ ρ hv h, vmax_le G σ ρ hv h] with ω g vm
  rw [Real.norm_eq_abs, abs_of_nonneg (pen_nonneg G t0.le ω)]
  unfold pen
  by_cases c : ω ∈ {ω | tau < JC.tmax (Ty ω)}
  swap
  · rw [indicator_of_notMem c]
    exact mul_nonneg (div_nonneg k0 t0.le) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  rw [indicator_of_mem c]
  have B0 : 0 ≤ bet v k 1 := by
    have h2 : (1/2 : ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
    exact (hv.a0.trans (hv.a_le_bet hk h2)).trans (hv.bet_lt_one hk h2).le
  have m : max (G.play.p ω - bet v k 1) 0 ≤ ∑ i, |v (ω.2 i).1| := by
    refine max_le ?_ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    have := (g.2.1.trans (le_abs_self _)).trans vm
    linarith
  rw [div_mul_eq_mul_div]
  exact div_le_div₀ (mul_nonneg k0 (Finset.sum_nonneg fun _ _ => abs_nonneg _))
    (mul_le_mul_of_nonneg_left m k0) t0 (le_of_lt c)

include hk hv h in
/-- **The chain 3.4.** -/
theorem chain_bound {c tau : ℝ} (ac : a < c) (cB : c < bet v k 1) (tm : tau ∈ Ioo (0:ℝ) 1)
    (bt : bet v k tau = c) :
    IntegrableOn (fun y => ∫ s, (Yf G ρ y s - Xf G ρ v y s) ∂σ) (Ioo c (bet v k 1)) ∧
    (∀ y ∈ Ioo c (bet v k 1), Integrable (fun s => Yf G ρ y s - Xf G ρ v y s) σ) ∧
    (∫ y in Ioo c (bet v k 1), ∫ s, (Yf G ρ y s - Xf G ρ v y s) ∂σ)
      + ∫ ω, pen G v tau ω ∂(μ σ ρ k)
    ≤ ((k:ℝ)+1) * bet v k 1 * tau^k + k * (((k:ℝ)+1) * Real.exp 6) * (c - a) := by
  set m := μ σ ρ k with hm
  set B := bet v k 1 with hB
  set l := volume.restrict (Ioo c B) with hl
  set P := Measure.pi fun _ : Fin (k+1) => τ with hP
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  have kt : (0:ℝ) ≤ k/tau := div_nonneg k0.le tm.1.le
  have c0 : 0 ≤ c := hv.a0.trans ac.le
  have B0 : 0 ≤ B := c0.trans cB.le
  have pm := p_meas G.play
  have tmm : Measurable (fun ω : S × (Fin (k+1) → ℝ × R) => JC.tmax (Ty ω)) :=
    JC.tmax_meas.comp Ty_meas
  have Tm : ∀ i, Measurable (fun ω : S × (Fin (k+1) → ℝ × R) => (ω.2 i).1) := fun i =>
    measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd)
  have rs_tau : ∀ y, c ≤ y → ∀ t ∈ Ioo (0:ℝ) 1, tau < t → tau ≤ JC.rs v y t :=
    fun y cy t ht tt => hv.le_rs_of_bet hk (ac.trans_le cy) ht tm tt.le (bt ▸ cy)
  -- the weight function with the indicator
  set K : ℝ → (Fin (k+1) → ℝ) → ℝ := fun y t =>
    (if tau < JC.tmax t then k / JC.R2 v a (y, JC.tmax t) else 0) - ∑ i, Gam v k a (y, t i) with hK
  have Kj : Measurable (fun w : ℝ × (Fin (k+1) → ℝ) => K w.1 w.2) := by
    have tm' : Measurable (fun w : ℝ × (Fin (k+1) → ℝ) => JC.tmax w.2) :=
      JC.tmax_meas.comp measurable_snd
    refine (Measurable.ite (measurableSet_lt measurable_const tm')
      (measurable_const.div (hv.R2_meas.comp (measurable_fst.prodMk tm')))
      measurable_const).sub ?_
    exact Finset.measurable_fun_sum _ fun i _ => (Gam_meas hv hk).comp
      (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  set C : ℝ := k/tau + ((k:ℝ)+1) * (k/tau) with hC
  have C0 : 0 ≤ C := add_nonneg kt (mul_nonneg (by positivity) kt)
  have Kb : ∀ y ∈ Ioo c B, ∀ t : Fin (k+1) → ℝ, (∀ i, t i ∈ Ioo (0:ℝ) 1) → |K y t| ≤ C := by
    intro y hy t ht
    have ay : a < y := ac.trans hy.1
    have tM := tmax_mem ht
    have A : 0 ≤ (if tau < JC.tmax t then (k:ℝ) / JC.R2 v a (y, JC.tmax t) else 0) ∧
        (if tau < JC.tmax t then (k:ℝ) / JC.R2 v a (y, JC.tmax t) else 0) ≤ k/tau := by
      split
      · rename_i c'
        rw [R2_eq ay tM]
        have r := rs_tau y hy.1.le _ tM c'
        exact ⟨div_nonneg k0.le (tm.1.le.trans r), div_le_div_of_nonneg_left k0.le tm.1 r⟩
      · exact ⟨le_rfl, kt⟩
    have G0 : 0 ≤ ∑ i, Gam v k a (y, t i) :=
      Finset.sum_nonneg fun i _ => (Gam_facts hv hk ac tm bt hy.1.le (ht i)).1
    have G1 : ∑ i, Gam v k a (y, t i) ≤ ((k:ℝ)+1) * (k/tau) := by
      refine (Finset.sum_le_sum fun i _ =>
        (Gam_facts hv hk ac tm bt hy.1.le (ht i)).2.1).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    have n1 : 0 ≤ ((k:ℝ)+1) * (k/tau) := G0.trans G1
    simp only [hK, hC, abs_le]
    constructor <;> linarith [A.1, A.2]
  -- `J`, the integral over the levels
  set W : ℝ × (S × (Fin (k+1) → ℝ × R)) → ℝ :=
    {w | G.play.p w.2 < w.1}.indicator (fun w => K w.1 (Ty w.2)) with hW
  have Wm : Measurable W := (Kj.comp (measurable_fst.prodMk (Ty_meas.comp measurable_snd))).indicator
    (measurableSet_lt (pm.comp measurable_snd) measurable_fst)
  have Wi : Integrable W (l.prod m) := by
    refine Integrable.of_bound Wm.aestronglyMeasurable C ?_
    have ae1 : ∀ᵐ w ∂(l.prod m), w.1 ∈ Ioo c B :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
    have ae2 : ∀ᵐ w ∂(l.prod m), ∀ i, Ty w.2 i ∈ Ioo (0:ℝ) 1 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_all_iff.2 (T_ae σ ρ (k := k)))
    filter_upwards [ae1, ae2] with w h1 h2
    rw [Real.norm_eq_abs, hW]
    by_cases c' : w ∈ {w : ℝ × (S × (Fin (k+1) → ℝ × R)) | G.play.p w.2 < w.1}
    · rw [indicator_of_mem c']; exact Kb w.1 h1 _ h2
    · rw [indicator_of_notMem c', abs_zero]; exact C0
  set J : S × (Fin (k+1) → ℝ × R) → ℝ := fun ω => ∫ y, W (y, ω) ∂l with hJ
  have Ji : Integrable J m := Wi.integral_prod_right
  -- the pointwise bounds
  set F : Fin (k+1) → S × (Fin (k+1) → ℝ × R) → ℝ := fun i =>
    {ω | tau < (ω.2 i).1}.indicator (fun ω =>
      (k:ℝ) / (ω.2 i).1 * (G.play.q i ω * (v (ω.2 i).1 - G.play.p ω))) with hF
  set kB : S × (Fin (k+1) → ℝ × R) → ℝ := fun ω =>
    {ω | tau < JC.tmax (Ty ω)}.indicator (fun ω =>
      (k:ℝ) * (v (JC.tmax (Ty ω)) - B) / JC.tmax (Ty ω)) ω with hkB
  set er : S × (Fin (k+1) → ℝ × R) → ℝ := fun ω =>
    k/tau * {ω | G.play.p ω < c}.indicator (fun ω => c - G.play.p ω) ω with her
  have kBm : Measurable kB :=
    ((measurable_const.mul ((hv.meas.comp tmm).sub_const _)).div tmm).indicator
      (measurableSet_lt measurable_const tmm)
  have kBi : Integrable kB m := by
    refine Integrable.mono' (g := fun ω => k/tau * ((∑ i, |v (ω.2 i).1|) + B))
      (((vmax_int G σ ρ hv h).add (integrable_const B)).const_mul _) kBm.aestronglyMeasurable ?_
    filter_upwards [vmax_le G σ ρ hv h] with ω vm
    rw [Real.norm_eq_abs, hkB]
    have s0 : 0 ≤ (∑ i, |v (ω.2 i).1|) + B :=
      add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) B0
    by_cases c' : ω ∈ {ω | tau < JC.tmax (Ty ω)}
    swap
    · simp only [indicator_of_notMem c', abs_zero]; exact mul_nonneg kt s0
    simp only [indicator_of_mem c']
    have t0 : 0 < JC.tmax (Ty ω) := tm.1.trans c'
    rw [abs_div, abs_mul, abs_of_nonneg k0.le, abs_of_pos t0, div_mul_eq_mul_div]
    refine div_le_div₀ (mul_nonneg k0.le s0) (mul_le_mul_of_nonneg_left ?_ k0.le) tm.1 (le_of_lt c')
    exact (abs_sub _ _).trans (add_le_add vm (abs_of_nonneg B0).le)
  have eri : Integrable er m := by
    refine Integrable.const_mul ?_ _
    refine Integrable.of_bound ((measurable_const.sub pm).indicator
      (measurableSet_lt pm measurable_const)).aestronglyMeasurable c (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs]
    by_cases c' : ω ∈ {ω | G.play.p ω < c}
    · rw [indicator_of_mem c', abs_of_nonneg (sub_nonneg.2 (le_of_lt c'))]
      linarith [p_nonneg G.play ω]
    · rw [indicator_of_notMem c', abs_zero]; exact c0
  have qpv : ∀ i, Integrable (F i) m := by
    intro i
    have Fm : Measurable (F i) := (((measurable_const.div (Tm i))).mul ((G.play.hqm i).mul
      ((hv.meas.comp (Tm i)).sub pm))).indicator (measurableSet_lt measurable_const (Tm i))
    refine Integrable.mono' (g := fun ω => k/tau * |v (ω.2 i).1|)
      ((vT_int σ ρ hv i).abs.const_mul _) Fm.aestronglyMeasurable ?_
    filter_upwards [good_ae G σ ρ hv h] with ω g
    rw [Real.norm_eq_abs, hF]
    by_cases c' : ω ∈ {ω | tau < (ω.2 i).1}
    swap
    · simp only [indicator_of_notMem c', abs_zero]; exact mul_nonneg kt (abs_nonneg _)
    simp only [indicator_of_mem c']
    rw [abs_mul, abs_of_nonneg (div_nonneg k0.le (tm.1.trans c').le)]
    refine mul_le_mul (div_le_div_of_nonneg_left k0.le tm.1 (le_of_lt c')) ?_ (abs_nonneg _) kt
    by_cases z : G.play.q i ω = 0
    · rw [z, zero_mul, abs_zero]; exact abs_nonneg _
    have le : G.play.p ω ≤ v (ω.2 i).1 := (g.2.2 i z).2
    have v0 : 0 ≤ v (ω.2 i).1 := hv.a0.trans (hv.a_lt (g.1 i)).le
    have p0 := p_nonneg G.play ω
    rw [abs_mul, abs_of_nonneg (G.play.hq0 _ _), abs_of_nonneg v0, abs_of_nonneg (by linarith)]
    exact (mul_le_of_le_one_left (by linarith) (G.play.q_le_one _ _)).trans (by linarith)
  have point : ∀ᵐ ω ∂m, ∑ i, (F i ω - Dm G v a c i ω)
      ≤ kB ω + J ω - pen G v tau ω + er ω := by
    filter_upwards [good_ae G σ ρ hv h] with ω g
    set p := G.play.p ω with hp
    set q := max p c with hq
    set T := Ty ω with hT
    set tM := JC.tmax T with htM
    have Ti : ∀ i, T i ∈ Ioo (0:ℝ) 1 := g.1
    have tMI : tM ∈ Ioo (0:ℝ) 1 := tmax_mem Ti
    have cq : c ≤ q := le_max_right _ _
    have aq : a < q := ac.trans_le cq
    have p0 : 0 ≤ p := p_nonneg G.play ω
    set I1 : Fin (k+1) → ℝ := fun i => ∫ y in Ioo q B, Gam v k a (y, T i) with hI1
    set M1 : Fin (k+1) → ℝ := fun i => ∫ y in Ioo q B, Gam v k a (y, T i) / (v (T i) - y)
      with hM1
    have zeroT : ∀ i, T i ≤ tau → ∀ y ∈ Ioo q B, Gam v k a (y, T i) = 0 := fun i c' y hy =>
      (Gam_facts hv hk ac tm bt (cq.trans hy.1.le) (Ti i)).2.2 c'
    have zeroq : ∀ i, bet v k (T i) < q → ∀ y ∈ Ioo q B, Gam v k a (y, T i) = 0 := by
      intro i c' y hy
      rw [Gam_eq hv (aq.trans hy.1) (Ti i), if_neg (not_lt.2 (c'.trans hy.1).le)]
    have i1 : ∀ i, IntegrableOn (fun y => Gam v k a (y, T i)) (Ioo q B) := by
      intro i
      have mG : Measurable (fun y => Gam v k a (y, T i)) :=
        (Gam_meas hv hk).comp (measurable_id.prodMk measurable_const)
      refine Integrable.of_bound mG.aestronglyMeasurable (k/tau)
        ((ae_restrict_mem measurableSet_Ioo).mono fun y hy => ?_)
      have F' := Gam_facts hv hk ac tm bt (cq.trans hy.1.le) (Ti i)
      rw [Real.norm_eq_abs, abs_of_nonneg F'.1]; exact F'.2.1
    have i2 : ∀ i, IntegrableOn (fun y => Gam v k a (y, T i) / (v (T i) - y)) (Ioo q B) := by
      intro i
      have z : (∀ y ∈ Ioo q B, Gam v k a (y, T i) = 0) →
          IntegrableOn (fun y => Gam v k a (y, T i) / (v (T i) - y)) (Ioo q B) := fun z0 =>
        IntegrableOn.congr_fun integrableOn_zero (fun y hy => by rw [z0 y hy, zero_div])
          measurableSet_Ioo
      by_cases c1 : T i ≤ tau
      · exact z (zeroT i c1)
      by_cases c2 : q ≤ bet v k (T i)
      · exact (mass hv hk ac tm bt cq (Ti i) (not_le.1 c1) c2).1
      · exact z (zeroq i (not_le.1 c2))
    have De : ∀ i, Dm G v a c i ω = I1 i - G.play.q i ω * (v (T i) - p) * M1 i := by
      intro i
      have e1 : Dm G v a c i ω = ∫ y in Ioo q B, (Gam v k a (y, T i)
          - G.play.q i ω * (v (T i) - p) * (Gam v k a (y, T i) / (v (T i) - y))) := by
        have e0 : Dm G v a c i ω = ∫ y in Ioo c B, (Ioi p).indicator (fun y =>
            Gam v k a (y, T i) - G.play.q i ω * (v (T i) - p)
              * (Gam v k a (y, T i) / (v (T i) - y))) y := by
          refine setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
          have ay : a < y := ac.trans hy.1
          show Gam v k a (y, T i) / (v (T i) - y) * Phi G v y i ω = _
          rw [show Gam v k a (y, T i) / (v (T i) - y) * Phi G v y i ω = _ from
            Phi_weight G hv hk ay i ω (Ti i)]
          by_cases c' : p < y
          swap
          · rw [indicator_of_notMem (show ω ∉ {ω | G.play.p ω < y} from c'),
              indicator_of_notMem (show y ∉ Ioi p from c')]
          rw [indicator_of_mem (show ω ∈ {ω | G.play.p ω < y} from c'),
            indicator_of_mem (show y ∈ Ioi p from c')]
          show Gam v k a (y, T i) * (1 - G.play.q i ω) - Gam v k a (y, T i) / (v (T i) - y)
            * (G.play.q i ω * (y - p)) = _
          by_cases z : Gam v k a (y, T i) = 0
          · rw [z]; simp
          have yb : y < bet v k (T i) := by
            by_contra h'
            exact z (by rw [Gam_eq hv ay (Ti i), if_neg h'])
          have vy : v (T i) - y ≠ 0 := (sub_pos.2 (yb.trans (hv.bet_lt hk (Ti i)))).ne'
          field_simp
          ring
        have s : Ioo c B ∩ Ioi p = Ioo q B := by
          ext y
          simp only [mem_inter_iff, mem_Ioo, mem_Ioi, hq, max_lt_iff]
          tauto
        rw [e0, setIntegral_indicator measurableSet_Ioi, s]
      rw [e1, integral_sub (i1 i) ((i2 i).const_mul _), integral_const_mul]
    set Rv : ℝ := if tau < tM then k * JC.gz v q tM + k/tau * (q - p) else 0 with hRv
    have qp : 0 ≤ q - p := sub_nonneg.2 (le_max_left _ _)
    have qv : tau < tM → q ≤ v tM := by
      intro c'
      refine max_le g.2.1 ?_
      have h1 := hv.bet_lt hk tm
      have h2 := hv.mono tm tMI c'
      rw [bt] at h1
      linarith
    have Rv0 : 0 ≤ Rv := by
      rw [hRv]; split
      · rename_i c'
        have g0 : 0 ≤ JC.gz v q tM := by
          have := (hv.rs_spec aq tMI).2.2 tM ⟨tMI.1, le_rfl⟩
          exact le_trans (div_nonneg (sub_nonneg.2 (qv c')) tMI.1.le) this
        exact add_nonneg (mul_nonneg k0.le g0) (mul_nonneg kt qp)
      · exact le_rfl
    have each : ∀ i, F i ω - Dm G v a c i ω ≤ G.play.q i ω * Rv - I1 i := by
      intro i
      have key : F i ω + G.play.q i ω * (v (T i) - p) * M1 i ≤ G.play.q i ω * Rv := by
        by_cases z : G.play.q i ω = 0
        · have : F i ω = 0 := by
            simp only [hF]
            refine indicator_apply_eq_zero.2 fun _ => by rw [z]; ring
          rw [this, z]; simp
        have pv : p ≤ v (T i) := (g.2.2 i z).2
        have qi := G.play.hq0 i ω
        by_cases c1 : T i ≤ tau
        · have F0 : F i ω = 0 := indicator_of_notMem (show ω ∉ {ω | tau < (ω.2 i).1} from
            not_lt.2 c1) _
          have M0 : M1 i = 0 := by
            rw [hM1]; simp only
            rw [setIntegral_congr_fun measurableSet_Ioo (g := fun _ => (0:ℝ))
              (fun y hy => by rw [zeroT i c1 y hy, zero_div]), integral_zero]
          rw [F0, M0, mul_zero, add_zero]
          exact mul_nonneg qi Rv0
        push Not at c1
        have tt : tau < tM := c1.trans_le (le_tmax T i)
        have Fe : F i ω = k / T i * (G.play.q i ω * (v (T i) - p)) :=
          indicator_of_mem (show ω ∈ {ω | tau < (ω.2 i).1} from c1) _
        have e : F i ω + G.play.q i ω * (v (T i) - p) * M1 i
            = G.play.q i ω * ((v (T i) - p) * (k / T i + M1 i)) := by rw [Fe]; ring
        rw [e]
        refine mul_le_mul_of_nonneg_left ?_ qi
        rw [hRv, if_pos tt]
        have vp : 0 ≤ v (T i) - p := sub_nonneg.2 pv
        have T0 := (Ti i).1
        have cT : c < bet v k (T i) := bt ▸ hv.bet_mono hk tm (Ti i) c1
        have gm : JC.gz v q (T i) ≤ JC.gz v q tM := hv.gz_mono_t aq (Ti i) tMI (le_tmax T i)
        have gk := mul_le_mul_of_nonneg_left gm k0.le
        by_cases c2 : q < bet v k (T i)
        · obtain ⟨_, m2, m3⟩ := mass hv hk ac tm bt cq (Ti i) c1 c2.le
          have vq : 0 < v (T i) - q := sub_pos.2 (c2.trans (hv.bet_lt hk (Ti i)))
          have M1e : M1 i = k * (JC.gz v q (T i) / (v (T i) - q) - 1 / T i) := m2
          have e2 : (v (T i) - p) * (k / T i + M1 i)
              = k * JC.gz v q (T i) + (q - p) * (k * (JC.gz v q (T i) / (v (T i) - q))) := by
            have d := vq.ne'
            have d2 := T0.ne'
            rw [M1e]
            field_simp
            ring
          rw [e2]
          refine add_le_add gk ?_
          rw [mul_comm (k/tau)]
          refine mul_le_mul_of_nonneg_left ?_ qp
          exact (mul_le_mul_of_nonneg_left m3 k0.le).trans_eq (by ring)
        · push Not at c2
          have M0 : M1 i = 0 := by
            rw [hM1]; simp only
            have z : ∀ y ∈ Ioo q B, Gam v k a (y, T i) / (v (T i) - y) = 0 := fun y hy => by
              rw [Gam_eq hv (aq.trans hy.1) (Ti i), if_neg (not_lt.2 (c2.trans hy.1.le)), zero_div]
            rw [setIntegral_congr_fun measurableSet_Ioo z, integral_zero]
          have ge : JC.gz v q (T i) = (v (T i) - q) / T i := by
            have r := hv.rs_low hk aq (Ti i) c2
            have := (hv.rs_spec aq (Ti i)).2.1
            rw [r] at this
            exact this.symm
          have e2 : (v (T i) - p) * (k / T i + M1 i)
              = k * JC.gz v q (T i) + (q - p) * (k / T i) := by
            rw [M0, ge]; ring
          rw [e2]
          refine add_le_add gk ?_
          rw [mul_comm (k/tau)]
          exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left k0.le tm.1 c1.le) qp
      rw [De i]; linarith
    have sumq : ∑ i, G.play.q i ω = 1 := G.play.hq1 ω
    have total : ∑ i, (F i ω - Dm G v a c i ω) ≤ Rv - ∑ i, I1 i := by
      refine (Finset.sum_le_sum fun i _ => each i).trans_eq ?_
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sumq, one_mul]
    refine total.trans ?_
    have ere : er ω = k/tau * (q - p) := by
      show k/tau * {ω | G.play.p ω < c}.indicator (fun ω => c - G.play.p ω) ω = _
      congr 1
      by_cases c' : p < c
      · rw [indicator_of_mem (show ω ∈ {ω | G.play.p ω < c} from c'), hq, max_eq_right c'.le]
      · rw [indicator_of_notMem (show ω ∉ {ω | G.play.p ω < c} from c'), hq,
          max_eq_left (not_lt.1 c'), sub_self]
    have Je : J ω = ∫ y in Ioo q B, K y T := by
      have e0 : J ω = ∫ y in Ioo c B, (Ioi p).indicator (fun y => K y T) y := by
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        show W (y, ω) = (Ioi p).indicator (fun y => K y T) y
        rw [hW]
        by_cases c' : p < y
        · rw [indicator_of_mem (show (y, ω) ∈ {w : ℝ × (S × (Fin (k+1) → ℝ × R)) |
              G.play.p w.2 < w.1} from c'), indicator_of_mem (show y ∈ Ioi p from c')]
        · rw [indicator_of_notMem (show (y, ω) ∉ {w : ℝ × (S × (Fin (k+1) → ℝ × R)) |
              G.play.p w.2 < w.1} from c'), indicator_of_notMem (show y ∉ Ioi p from c')]
      have s : Ioo c B ∩ Ioi p = Ioo q B := by
        ext y
        simp only [mem_inter_iff, mem_Ioo, mem_Ioi, hq, max_lt_iff]
        tauto
      rw [e0, setIntegral_indicator measurableSet_Ioi, s]
    have pene : pen G v tau ω = if tau < tM then k * max (p - B) 0 / tM else 0 := by
      unfold pen
      by_cases c' : tau < tM
      · rw [if_pos c', indicator_of_mem (show ω ∈ {ω | tau < JC.tmax (Ty ω)} from c')]
      · rw [if_neg c', indicator_of_notMem (show ω ∉ {ω | tau < JC.tmax (Ty ω)} from c')]
    have kBe : kB ω = if tau < tM then k * (v tM - B) / tM else 0 := by
      by_cases c' : tau < tM
      · rw [if_pos c']
        exact indicator_of_mem (show ω ∈ {ω | tau < JC.tmax (Ty ω)} from c') _
      · rw [if_neg c']
        exact indicator_of_notMem (show ω ∉ {ω | tau < JC.tmax (Ty ω)} from c') _
    have main : (if tau < tM then k * JC.gz v q tM else 0) - ∑ i, I1 i
        = kB ω + J ω - pen G v tau ω := by
      have t0 := tMI.1
      have BtM : bet v k tM ≤ B := (hv.bet_lt_one hk tMI).le
      have aB : a < B := ac.trans cB
      have gB : JC.gz v B tM = (v tM - B) / tM := by
        have r := hv.rs_low hk aB tMI BtM
        have := (hv.rs_spec aB tMI).2.1
        rw [r] at this
        exact this.symm
      rw [kBe, Je, pene]
      by_cases c1 : q ≤ B
      · have pB : max (p - B) 0 = 0 := max_eq_right (by linarith [le_max_left p c])
        have ri : IntegrableOn (fun y => if tau < tM then (k:ℝ) * (1 / JC.rs v y tM) else 0)
            (Ioo q B) := by
          split
          · exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le c1).1
              (hv.rs_anti (p := q) (q := B) aq tMI |>.mono
                (uIcc_of_le c1).le).intervalIntegrable).const_mul _
          · exact integrableOn_zero
        have Ke : ∫ y in Ioo q B, K y T = (∫ y in Ioo q B,
            (if tau < tM then (k:ℝ) * (1 / JC.rs v y tM) else 0)) - ∑ i, I1 i := by
          rw [hI1]
          simp only
          rw [← integral_finsetSum _ fun i _ => i1 i,
            ← integral_sub ri (integrable_finsetSum _ fun i _ => i1 i)]
          refine setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
          have ay : a < y := aq.trans hy.1
          show (if tau < JC.tmax T then (k:ℝ) / JC.R2 v a (y, JC.tmax T) else 0)
            - ∑ i, Gam v k a (y, T i) = _
          rw [← htM, R2_eq ay tMI, mul_one_div]
        rw [Ke, pB]
        split
        · rename_i c'
          have gi := hv.gz_integral (p := q) (q := B) (t := tM) aq c1 tMI
          rw [intervalIntegral.integral_of_le c1, integral_Ioc_eq_integral_Ioo] at gi
          rw [integral_const_mul, ← gi, gB, mul_zero, zero_div]
          ring
        · rw [integral_zero]; ring
      · push Not at c1
        have e0 : Ioo q B = ∅ := Ioo_eq_empty (not_lt.2 c1.le)
        have I0 : ∑ i, I1 i = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          simp only [hI1, e0, setIntegral_empty]
        have pq : p = q := by
          rcases le_total c p with c' | c'
          · rw [hq, max_eq_left c']
          · rw [hq, max_eq_right c'] at c1
            exact absurd c1 (not_lt.2 cB.le)
        have gq : JC.gz v q tM = (v tM - q) / tM := by
          have r := hv.rs_low hk aq tMI (BtM.trans c1.le)
          have := (hv.rs_spec aq tMI).2.1
          rw [r] at this
          exact this.symm
        rw [I0, e0, setIntegral_empty, pq, max_eq_left (sub_nonneg.2 c1.le)]
        split
        · rw [gq]; field_simp; ring
        · ring
    rw [ere]
    have : Rv ≤ (if tau < tM then k * JC.gz v q tM else 0) + k/tau * (q - p) := by
      rw [hRv]; split
      · exact le_rfl
      · rw [zero_add]; exact mul_nonneg kt qp
    linarith
  -- integrate
  have Di : ∀ i, Integrable (Dm G v a c i) m ∧ ∫ ω, Dm G v a c i ω ∂m ≤ 0 := fun i =>
    Dm_le G σ ρ hk hv h ac cB tm bt i
  have FDi : ∀ i, Integrable (fun ω => F i ω - Dm G v a c i ω) m := fun i => (qpv i).sub (Di i).1
  have s1 : Integrable (fun ω => kB ω + J ω) m := kBi.add Ji
  have peni := pen_int G σ ρ hk hv h tm.1
  have s2 : Integrable (fun ω => kB ω + J ω - pen G v tau ω) m := s1.sub peni
  have integ : ∑ i, ∫ ω, F i ω ∂m
      ≤ ∫ ω, kB ω ∂m + ∫ ω, J ω ∂m - ∫ ω, pen G v tau ω ∂m + ∫ ω, er ω ∂m := by
    have h1 : ∑ i, ∫ ω, F i ω ∂m ≤ ∫ ω, ∑ i, (F i ω - Dm G v a c i ω) ∂m := by
      rw [integral_finsetSum _ fun i _ => FDi i]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [integral_sub (qpv i) (Di i).1]
      linarith [(Di i).2]
    have h2 := integral_mono_ae (integrable_finsetSum _ fun i _ => FDi i) (s2.add eri) point
    refine h1.trans (h2.trans_eq ?_)
    rw [show (∫ ω, ((fun ω => kB ω + J ω - pen G v tau ω) + er) ω ∂m)
        = ∫ ω, (kB ω + J ω - pen G v tau ω) + er ω ∂m from rfl,
      integral_add s2 eri, integral_sub s1 peni, integral_add kBi Ji]
  -- the lower bound
  have HmM : ∀ i, Monotone (Hm G σ ρ hk i) := fun i x y hxy =>
    measureReal_mono fun ω (hω : G.play.M hk i ω < x) => lt_of_lt_of_le hω hxy
  have Hi : ∀ i, IntegrableOn (Hm G σ ρ hk i) (Ioo c B) := fun i =>
    (intervalIntegrable_iff_integrableOn_Ioo_of_le cB.le).1 (HmM i).intervalIntegrable
  have HmY : ∀ y, ∑ i, Hm G σ ρ hk i y = ∫ s, Yf G ρ y s ∂σ := by
    intro y
    have each : ∀ i, Hm G σ ρ hk i y
        = ∫ s, (∏ j ∈ Finset.univ.erase i, mmf G ρ y s j) ∂σ := by
      intro i
      have d := decomp G σ ρ y (Finset.univ.erase i) (fun _ => (1:ℝ)) measurable_const 1
        (ae_of_all _ fun _ => by simp)
      have e1 : Hm G σ ρ hk i y = ∫ ω, {ω | ∀ j ∈ Finset.univ.erase i, G.play.b j ω < y}.indicator
          (fun _ => (1:ℝ)) ω ∂m := by
        have s : {ω | ∀ j ∈ Finset.univ.erase i, G.play.b j ω < y} = {ω | G.play.M hk i ω < y} := by
          ext ω
          show _ ↔ G.play.M hk i ω < y
          unfold Play.M
          rw [Finset.sup'_lt_iff]
          rfl
        rw [s, integral_indicator_const _ (show MeasurableSet {ω | G.play.M hk i ω < y} from
          measurableSet_lt (G.play.Mm hk i) measurable_const), smul_eq_mul, mul_one]
        rfl
      rw [e1, d]
      refine integral_congr_ae (ae_of_all _ fun s => ?_)
      simp only [mul_one]
      have f := integral_fintype_prod_eq_prod (μ := fun _ : Fin (k+1) => τ)
        (fun j t => if j ∈ Finset.univ.erase i then cf G ρ y s j t else 1)
      have l : ∀ t : Fin (k+1) → ℝ, ∏ j ∈ Finset.univ.erase i, cf G ρ y s j (t j)
          = ∏ j, (if j ∈ Finset.univ.erase i then cf G ρ y s j (t j) else 1) := fun t => by
        rw [Finset.prod_ite_mem, Finset.univ_inter]
      rw [integral_congr_ae (ae_of_all _ l), f, ← Finset.prod_subset
        (Finset.subset_univ (Finset.univ.erase i)) (fun j _ hj => by
          simp only [if_neg hj, integral_const, probReal_univ, smul_eq_mul, mul_one])]
      exact Finset.prod_congr rfl fun j hj => by simp only [if_pos hj, mmf_eq]
    have Pi' : ∀ i, Integrable (fun s => ∏ j ∈ Finset.univ.erase i, mmf G ρ y s j) σ := by
      intro i
      have mp : Measurable (fun s => ∏ j ∈ Finset.univ.erase i, mmf G ρ y s j) :=
        Finset.measurable_fun_prod _ fun j _ =>
          (mmf_meas G ρ j).comp (measurable_const.prodMk measurable_id)
      refine Integrable.of_bound mp.aestronglyMeasurable 1 (ae_of_all _ fun s => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun j _ => mmf_nonneg G ρ y s j)]
      exact Finset.prod_le_one₀ (fun j _ => mmf_nonneg G ρ y s j) fun j _ => mmf_le_one G ρ y s j
    rw [Finset.sum_congr rfl fun i _ => each i]
    exact (integral_finsetSum _ fun i _ => Pi' i).symm
  have lower : ∫ y in Ioo c B, ∫ s, Yf G ρ y s ∂σ ≤ ∑ i, ∫ ω, F i ω ∂m := by
    rw [setIntegral_congr_fun measurableSet_Ioo (fun y _ => (HmY y).symm),
      integral_finsetSum _ fun i _ => Hi i]
    refine Finset.sum_le_sum fun i _ => ?_
    have := lower_i G σ ρ hk hv h ac cB tm bt i
    rw [intervalIntegral.integral_of_le cB.le, integral_Ioc_eq_integral_Ioo] at this
    exact this
  have Yi : IntegrableOn (fun y => ∫ s, Yf G ρ y s ∂σ) (Ioo c B) :=
    (integrable_finsetSum _ fun i _ => Hi i).congr (ae_of_all _ fun y => HmY y)
  -- `∫ J` over the states
  have Jswap : ∫ ω, J ω ∂m = ∫ y, ∫ ω, W (y, ω) ∂m ∂l :=
    (integral_integral_swap (f := fun y ω => W (y, ω)) Wi).symm
  have Wy : IntegrableOn (fun y => ∫ ω, W (y, ω) ∂m) (Ioo c B) := Wi.integral_prod_left
  obtain ⟨X, Xm, Xe⟩ := Xf_meas G ρ hk hv
  have gap : ∀ y ∈ Ioo c B, Integrable (fun s => Yf G ρ y s - Xf G ρ v y s) σ ∧
      ∫ s, (Yf G ρ y s - Xf G ρ v y s) ∂σ ≤ (∫ s, Yf G ρ y s ∂σ) - ∫ ω, W (y, ω) ∂m := by
    intro y hy
    have ay : a < y := ac.trans hy.1
    have KyM : Measurable (K y) := Kj.comp ((measurable_const (a := y)).prodMk measurable_id)
    have d := decomp G σ ρ y Finset.univ (K y) KyM C (Ty_ae.mono fun t ht => Kb y hy t ht)
    set Z : S → ℝ := fun s => ∫ t, (∏ j, cf G ρ y s j (t j)) * K y t ∂P with hZ
    have Wd : ∫ ω, W (y, ω) ∂m = ∫ s, Z s ∂σ := by
      refine Eq.trans (integral_congr_ae (ae_of_all _ fun ω => ?_)) d
      have s : (y, ω) ∈ {w : ℝ × (S × (Fin (k+1) → ℝ × R)) | G.play.p w.2 < w.1}
          ↔ ω ∈ {ω | ∀ j ∈ Finset.univ, G.play.b j ω < y} := by
        show G.play.p ω < y ↔ ∀ j ∈ Finset.univ, G.play.b j ω < y
        unfold Play.p
        rw [Finset.sup'_lt_iff]
      show {w : ℝ × (S × (Fin (k+1) → ℝ × R)) | G.play.p w.2 < w.1}.indicator
          (fun w => K w.1 (Ty w.2)) (y, ω)
        = {ω | ∀ j ∈ Finset.univ, G.play.b j ω < y}.indicator (fun ω => K y (Ty ω)) ω
      by_cases c' : ω ∈ {ω | ∀ j ∈ Finset.univ, G.play.b j ω < y}
      · rw [indicator_of_mem c', indicator_of_mem (s.2 c')]
      · rw [indicator_of_notMem c', indicator_of_notMem (mt s.1 c')]
    have prodm : ∀ s, Measurable (fun t : Fin (k+1) → ℝ => ∏ j, cf G ρ y s j (t j)) := fun s =>
      Finset.measurable_fun_prod _ fun j _ => (cf_t G ρ y s j).comp (measurable_pi_apply j)
    have prod01 : ∀ s (t : Fin (k+1) → ℝ), 0 ≤ ∏ j, cf G ρ y s j (t j) ∧
        ∏ j, cf G ρ y s j (t j) ≤ 1 := fun s t =>
      ⟨Finset.prod_nonneg fun j _ => cf_nonneg G ρ y s j _,
        Finset.prod_le_one₀ (fun j _ => cf_nonneg G ρ y s j _) fun j _ => cf_le_one G ρ y s j _⟩
    have KI : ∀ s, Integrable (fun t => (∏ j, cf G ρ y s j (t j)) * K y t) P := by
      intro s
      refine Integrable.of_bound ((prodm s).mul KyM).aestronglyMeasurable C
        (Ty_ae.mono fun t ht => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (prod01 s t).1]
      exact (mul_le_mul (prod01 s t).2 (Kb y hy t ht) (abs_nonneg _) zero_le_one).trans_eq
        (one_mul _)
    have Zm : StronglyMeasurable Z := by
      have : Measurable (fun w : S × (Fin (k+1) → ℝ) =>
          (∏ j, cf G ρ y w.1 j (w.2 j)) * K y w.2) := by
        refine (Finset.measurable_fun_prod _ fun j _ => ?_).mul (KyM.comp measurable_snd)
        exact (cf_meas G ρ j).comp (((measurable_const (a := y)).prodMk measurable_fst).prodMk
          ((measurable_pi_apply j).comp measurable_snd))
      exact this.stronglyMeasurable.integral_prod_right' (ν := P)
    have Zi : Integrable Z σ := by
      refine Integrable.of_bound Zm.aestronglyMeasurable C (ae_of_all _ fun s => ?_)
      refine (norm_integral_le_of_norm_le_const (C := C) (Ty_ae.mono fun t ht => ?_)).trans_eq ?_
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (prod01 s t).1]
        exact (mul_le_mul (prod01 s t).2 (Kb y hy t ht) (abs_nonneg _) zero_le_one).trans_eq
          (one_mul _)
      · rw [probReal_univ, mul_one]
    have ZX : ∀ s, Z s ≤ Xf G ρ v y s := by
      intro s
      refine integral_mono_ae (KI s) (XY G ρ hk hv ay s).1 (Ty_ae.mono fun t ht => ?_)
      refine mul_le_mul_of_nonneg_left ?_ (prod01 s t).1
      rw [← K0_kap hv ay ht]
      unfold K0
      refine sub_le_sub_right ?_ _
      split
      · exact le_rfl
      · rw [R2_eq ay (tmax_mem ht)]
        exact div_nonneg k0.le (hv.rs_spec ay (tmax_mem ht)).1.1.le
    have Yi' : Integrable (fun s => Yf G ρ y s) σ := by
      have mY : Measurable (fun s => Yf G ρ y s) :=
        Finset.measurable_fun_sum _ fun _ _ => Finset.measurable_fun_prod _ fun j _ =>
          (mmf_meas G ρ j).comp ((measurable_const (a := y)).prodMk measurable_id)
      refine Integrable.of_bound mY.aestronglyMeasurable ((k:ℝ)+1) (ae_of_all _ fun s => ?_)
      have nn : 0 ≤ Yf G ρ y s := Finset.sum_nonneg fun i _ =>
        Finset.prod_nonneg fun j _ => mmf_nonneg G ρ y s j
      rw [Real.norm_eq_abs, abs_of_nonneg nn]
      refine (Finset.sum_le_sum fun i _ => Finset.prod_le_one₀ (fun j _ => mmf_nonneg G ρ y s j)
        fun j _ => mmf_le_one G ρ y s j).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      push_cast; ring
    have XYle : ∀ s, Xf G ρ v y s ≤ Yf G ρ y s := fun s => (XY G ρ hk hv ay s).2
    have gapm : AEStronglyMeasurable (fun s => Yf G ρ y s - Xf G ρ v y s) σ := by
      have e : (fun s => Yf G ρ y s - Xf G ρ v y s) = fun s => Yf G ρ y s - X (y, s) := by
        funext s; simp only [Xe y ay]
      rw [e]
      exact (((Yf_meas G ρ).sub Xm).comp
        ((measurable_const (a := y)).prodMk measurable_id)).aestronglyMeasurable
    have gi : Integrable (fun s => Yf G ρ y s - Xf G ρ v y s) σ := by
      refine Integrable.mono' (Yi'.sub Zi) gapm (ae_of_all _ fun s => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (XYle s))]
      exact sub_le_sub_left (ZX s) _
    refine ⟨gi, ?_⟩
    rw [Wd, ← integral_sub Yi' Zi]
    exact integral_mono gi (Yi'.sub Zi) fun s => sub_le_sub_left (ZX s) _
  have gapI : IntegrableOn (fun y => ∫ s, (Yf G ρ y s - Xf G ρ v y s) ∂σ) (Ioo c B) := by
    have mX : AEStronglyMeasurable (fun y => ∫ s, (Yf G ρ y s - Xf G ρ v y s) ∂σ) l := by
      have m1 : StronglyMeasurable (fun y => ∫ s, (Yf G ρ y s - X (y, s)) ∂σ) :=
        ((Yf_meas G ρ).sub Xm).stronglyMeasurable.integral_prod_right' (ν := σ)
      refine m1.aestronglyMeasurable.congr
        ((ae_restrict_mem measurableSet_Ioo).mono fun y hy => ?_)
      exact integral_congr_ae (ae_of_all _ fun s => by simp only [Xe y (ac.trans hy.1)])
    refine Integrable.mono' (Yi.sub Wy) mX
      ((ae_restrict_mem measurableSet_Ioo).mono fun y hy => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun s =>
      sub_nonneg.2 (XY G ρ hk hv (ac.trans hy.1) s).2)]
    exact (gap y hy).2
  refine ⟨gapI, fun y hy => (gap y hy).1, ?_⟩
  have gapint : ∫ y in Ioo c B, ∫ s, (Yf G ρ y s - Xf G ρ v y s) ∂σ
      ≤ (∫ y in Ioo c B, ∫ s, Yf G ρ y s ∂σ) - ∫ ω, J ω ∂m := by
    rw [Jswap, ← integral_sub Yi Wy]
    exact setIntegral_mono_on gapI (Yi.sub Wy) measurableSet_Ioo fun y hy => (gap y hy).2
  -- `E k(B)`
  have EkB : ∫ ω, kB ω ∂m ≤ ((k:ℝ)+1) * B * tau^k := by
    set f : ℝ → ℝ := (Ioi tau).indicator (fun s => (k:ℝ) * (v s - B) / s) with hf
    have fm : Measurable f := ((measurable_const.mul (hv.meas.sub_const B)).div
      measurable_id).indicator measurableSet_Ioi
    have e1 : ∫ ω, kB ω ∂m = ∫ t, f (JC.tmax t) ∂P := by
      have mp := Ty_pres σ ρ (k := k)
      have : ∫ t, f (JC.tmax t) ∂P = ∫ ω, f (JC.tmax (Ty ω)) ∂m := by
        rw [← hP] at mp
        rw [← mp.map_eq]
        exact integral_map mp.measurable.aemeasurable
          (fm.comp JC.tmax_meas).aestronglyMeasurable
      rw [this]
      rfl
    rw [e1, tmax_law k fm]
    have e2 : ∫ s, ((k:ℝ)+1) * s^k * f s ∂τ
        = ((k:ℝ)+1) * k * ∫ s in Ioo tau 1, s^(k-1) * (v s - B) := by
      have : ∀ s, ((k:ℝ)+1) * s^k * f s
          = (Ioi tau).indicator (fun s => ((k:ℝ)+1) * k * (s^(k-1) * (v s - B))) s := by
        intro s
        by_cases c' : s ∈ Ioi tau
        swap
        · rw [hf, indicator_of_notMem c', indicator_of_notMem c', mul_zero]
        rw [hf, indicator_of_mem c', indicator_of_mem c']
        have s0 : s ≠ 0 := (tm.1.trans c').ne'
        have p : s^k = s^(k-1) * s := by rw [← pow_succ, Nat.sub_add_cancel hk]
        rw [p]; field_simp
      have s' : Ioo 0 1 ∩ Ioi tau = Ioo tau 1 := by
        ext s
        simp only [mem_inter_iff, mem_Ioo, mem_Ioi]
        exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨tm.1.trans h.1, h.2⟩, h.1⟩⟩
      rw [integral_congr_ae (ae_of_all _ this)]
      unfold τ
      rw [setIntegral_indicator measurableSet_Ioi, s', integral_const_mul]
    rw [e2]
    have i0 : IntegrableOn (fun s => s^(k-1) * v s) (Ioo (0:ℝ) 1) := hv.intg ⟨one_pos, le_rfl⟩ _
    have i1 : IntegrableOn (fun s : ℝ => s^(k-1) * B) (Ioo 0 1) := (JC.ipow (k := k)).mul_const _
    have i01 : IntegrableOn (fun s => s^(k-1) * (v s - B)) (Ioo (0:ℝ) 1) :=
      IntegrableOn.congr_fun (i0.sub i1) (fun s _ => by simp only [Pi.sub_apply]; ring)
        measurableSet_Ioo
    have Be : B = k * ∫ r in Ioo (0:ℝ) 1, r^(k-1) * v r := by
      rw [hB]; unfold bet; rw [one_pow, div_one]
    have zero : ∫ s in Ioo (0:ℝ) 1, s^(k-1) * (v s - B) = 0 := by
      have e : ∫ s in Ioo (0:ℝ) 1, s^(k-1) * (v s - B)
          = (∫ s in Ioo (0:ℝ) 1, s^(k-1) * v s) - ∫ s in Ioo (0:ℝ) 1, s^(k-1) * B := by
        rw [← integral_sub i0 i1]
        refine setIntegral_congr_fun measurableSet_Ioo fun s _ => ?_
        ring
      rw [e, integral_mul_const, JC.int_pow hk zero_le_one, one_pow]
      have : (∫ r in Ioo (0:ℝ) 1, r^(k-1) * v r) = B / k := by
        rw [Be]; field_simp
      rw [this]; ring
    have split : (∫ s in Ioo tau 1, s^(k-1) * (v s - B))
        = - ∫ s in Ioc 0 tau, s^(k-1) * (v s - B) := by
      have u : Ioc 0 tau ∪ Ioo tau 1 = Ioo (0:ℝ) 1 := Ioc_union_Ioo_eq_Ioo tm.1.le tm.2
      have d : Disjoint (Ioc 0 tau) (Ioo tau 1) :=
        Set.disjoint_left.2 fun s h1 h2 => not_lt.2 h1.2 h2.1
      have := setIntegral_union (μ := volume) (f := fun s => s^(k-1) * (v s - B)) d
        measurableSet_Ioo (i01.mono_set (u ▸ subset_union_left))
        (i01.mono_set (u ▸ subset_union_right))
      rw [u, zero] at this
      linarith
    have low : -(B * tau^k / k) ≤ ∫ s in Ioc 0 tau, s^(k-1) * (v s - B) := by
      have sub : Ioc 0 tau ⊆ Ioo (0:ℝ) 1 := fun s hs => ⟨hs.1, hs.2.trans_lt tm.2⟩
      have ic : IntegrableOn (fun s : ℝ => s^(k-1) * (-B)) (Ioc 0 tau) :=
        ((continuous_pow (k-1)).mul continuous_const).integrableOn_Ioc
      have le : ∫ s in Ioc 0 tau, s^(k-1) * (-B) ≤ ∫ s in Ioc 0 tau, s^(k-1) * (v s - B) := by
        refine setIntegral_mono_on ic (i01.mono_set sub) measurableSet_Ioc fun s hs => ?_
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hs.1.le _)
        have := hv.a0.trans (hv.a_lt (sub hs)).le
        linarith
      refine le_trans (le_of_eq ?_) le
      rw [integral_mul_const, ← intervalIntegral.integral_of_le tm.1.le, integral_pow,
        Nat.sub_add_cancel hk, zero_pow (by omega), sub_zero]
      have : ((k-1 : ℕ):ℝ) + 1 = k := by rw [Nat.cast_sub hk]; push_cast; ring
      rw [this]; ring
    rw [split]
    have := mul_le_mul_of_nonneg_left (neg_le.1 low)
      (show 0 ≤ ((k:ℝ)+1) * k by positivity)
    exact this.trans_eq (by field_simp)
  have Eer : ∫ ω, er ω ∂m ≤ k * (((k:ℝ)+1) * Real.exp 6) * (c - a) := by
    have e1 : ∫ ω, er ω ∂m = k/tau * ∫ z in (0:ℝ)..c, Fp G σ ρ z := by
      rw [her, integral_const_mul, Ep_eq G σ ρ c0]
    have e2 : ∫ z in (0:ℝ)..c, Fp G σ ρ z ≤ (c - a) * (((k:ℝ)+1) * Real.exp 6 * tau) := by
      have i := int_Fp_a G σ ρ hk hv h (c - a)
      rw [show a + (c - a) = c by ring] at i
      rw [i]
      have ca : 0 ≤ c - a := sub_nonneg.2 ac.le
      have mono : Monotone (fun z => Fp G σ ρ (a+z)) := fun _ _ h =>
        Fp_mono G σ ρ (by linarith)
      refine (intervalIntegral.integral_mono_on ca mono.intervalIntegrable intervalIntegrable_const
        (g := fun _ => Fp G σ ρ c) (fun z hz => Fp_mono G σ ρ (by linarith [hz.2]))).trans ?_
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      refine mul_le_mul_of_nonneg_left ?_ ca
      have := price_bound G σ ρ hk hv h tm
      rwa [bt] at this
    rw [e1]
    refine (mul_le_mul_of_nonneg_left e2 kt).trans_eq ?_
    have := tm.1.ne'
    field_simp
  linarith

include hk hv h in
/-- **3.4**: the price is at most `B`, and (P) is an equality at almost every level and state. -/
theorem chain : (∀ᵐ ω ∂(μ σ ρ k), G.play.p ω ≤ bet v k 1) ∧
    (∀ᵐ y ∂(volume.restrict (Ioo a (bet v k 1))), ∀ᵐ s ∂σ, Xf G ρ v y s = Yf G ρ y s) := by
  set m := μ σ ρ k with hm
  set B := bet v k 1 with hB
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  have h2 : (1/2 : ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  have aB : a < B := lt_of_le_of_lt (hv.a_le_bet hk h2) (hv.bet_lt_one hk h2)
  have B0 : 0 ≤ B := hv.a0.trans aB.le
  have key : ∀ c0 tau0, a < c0 → c0 < B → tau0 ∈ Ioo (0:ℝ) 1 → bet v k tau0 = c0 →
      (∫ y in Ioo c0 B, ∫ s, (Yf G ρ y s - Xf G ρ v y s) ∂σ) = 0 ∧
      (∫ ω, pen G v tau0 ω ∂m) = 0 := by
    intro c0 tau0 ac0 c0B t0 b0
    set A := ∫ y in Ioo c0 B, ∫ s, (Yf G ρ y s - Xf G ρ v y s) ∂σ with hA
    set P := ∫ ω, pen G v tau0 ω ∂m with hP
    have gnn : ∀ y, a < y → 0 ≤ ∫ s, (Yf G ρ y s - Xf G ρ v y s) ∂σ := fun y ay =>
      integral_nonneg fun s => sub_nonneg.2 (XY G ρ hk hv ay s).2
    have A0 : 0 ≤ A := setIntegral_nonneg measurableSet_Ioo fun y hy => gnn y (ac0.trans hy.1)
    have P0 : 0 ≤ P := integral_nonneg fun ω => pen_nonneg G t0.1.le ω
    have small : ∀ e : ℝ, 0 < e → A + P ≤ e := by
      intro e e0
      set D1 : ℝ := ((k:ℝ)+1) * B with hD1
      set D2 : ℝ := k * (((k:ℝ)+1) * Real.exp 6) with hD2
      have D10 : 0 ≤ D1 := mul_nonneg (by positivity) B0
      have D20 : 0 < D2 := mul_pos k0 (mul_pos (by positivity) (Real.exp_pos _))
      -- a small type, then a level below its equilibrium bid
      set d : ℝ := min (min tau0 (1/2)) (e / (2 * (D1+1))) with hd
      have d0 : 0 < d := lt_min (lt_min t0.1 (by norm_num)) (div_pos e0 (by positivity))
      have dI : d ∈ Ioo (0:ℝ) 1 :=
        ⟨d0, lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (by norm_num)⟩
      have bd : a < bet v k d := by
        have h' : d/2 ∈ Ioo (0:ℝ) 1 := ⟨half_pos d0, (half_lt_self d0).trans dI.2⟩
        exact lt_of_le_of_lt (hv.a_le_bet hk h') (hv.bet_mono hk h' dI (half_lt_self d0))
      set c : ℝ := min (min ((a + bet v k d)/2) ((a+c0)/2)) (a + e/(2*D2)) with hc
      have ac : a < c := by
        refine lt_min (lt_min (by linarith) (by linarith)) ?_
        have : 0 < e/(2*D2) := div_pos e0 (by positivity)
        linarith
      have cd : c < bet v k d :=
        lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith)
      have cc0 : c < c0 :=
        lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (by linarith)
      have cB : c < B := cc0.trans c0B
      obtain ⟨tau, tm, bt⟩ := hv.bet_surj hk ac cB
      have td : tau < d := by
        by_contra h'
        have := (hv.bet_mono hk).monotoneOn dI tm (not_lt.1 h')
        rw [bt] at this
        exact absurd cd (not_lt.2 this)
      have tt0 : tau ≤ tau0 := td.le.trans ((min_le_left _ _).trans (min_le_left _ _))
      obtain ⟨gi, _, cbd⟩ := chain_bound G σ ρ hk hv h ac cB tm bt
      have mA : A ≤ ∫ y in Ioo c B, ∫ s, (Yf G ρ y s - Xf G ρ v y s) ∂σ := by
        refine setIntegral_mono_set gi ?_ (ae_of_all _ fun x hx => Ioo_subset_Ioo cc0.le le_rfl hx)
        exact (ae_restrict_mem measurableSet_Ioo).mono fun y hy => gnn y (ac.trans hy.1)
      have mP : P ≤ ∫ ω, pen G v tau ω ∂m := by
        refine integral_mono_ae (pen_int G σ ρ hk hv h t0.1) (pen_int G σ ρ hk hv h tm.1) ?_
        filter_upwards [good_ae G σ ρ hv h] with ω g
        have tM := (tmax_mem g.1).1.le
        have nn : 0 ≤ (k:ℝ) * max (G.play.p ω - bet v k 1) 0 / JC.tmax (Ty ω) :=
          div_nonneg (mul_nonneg k0.le (le_max_right _ _)) tM
        unfold pen
        by_cases c' : ω ∈ {ω | tau0 < JC.tmax (Ty ω)}
        · have c'' : ω ∈ {ω | tau < JC.tmax (Ty ω)} :=
            show tau < JC.tmax (Ty ω) from lt_of_le_of_lt tt0 c'
          rw [indicator_of_mem c', indicator_of_mem c'']
        · rw [indicator_of_notMem c']
          exact indicator_apply_nonneg fun _ => nn
      have t1 : D1 * tau^k ≤ e/2 := by
        have tk : tau^k ≤ tau := pow_le_of_le_one tm.1.le tm.2.le (by omega)
        have te : tau ≤ e / (2 * (D1+1)) := td.le.trans (min_le_right _ _)
        refine (mul_le_mul_of_nonneg_left (tk.trans te) D10).trans ?_
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        nlinarith
      have t2 : D2 * (c - a) ≤ e/2 := by
        have : c - a ≤ e/(2*D2) := by
          have := min_le_right (min ((a + bet v k d)/2) ((a+c0)/2)) (a + e/(2*D2))
          linarith
        refine (mul_le_mul_of_nonneg_left this D20.le).trans_eq ?_
        have := D20.ne'
        field_simp
      linarith
    have le : A + P ≤ 0 := le_of_forall_pos_le_add fun e e0 => by
      rw [zero_add]; exact small e e0
    exact ⟨by linarith, by linarith⟩
  -- a sequence of levels `c0 ↓ a`
  have seq : ∀ n : ℕ, ∃ c0 tau0, a < c0 ∧ c0 < B ∧ tau0 ∈ Ioo (0:ℝ) 1 ∧ bet v k tau0 = c0 ∧
      c0 ≤ a + 1/(n+1) ∧ tau0 ≤ 1/(n+2) := by
    intro n
    have n1 : (0:ℝ) < 1/(n+1) := by positivity
    set d : ℝ := 1/((n:ℝ)+2) with hd
    have d0 : 0 < d := by positivity
    have dI : d ∈ Ioo (0:ℝ) 1 := by
      refine ⟨d0, ?_⟩
      rw [hd, div_lt_one (by positivity)]
      have : (0:ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have bd : a < bet v k d := by
      have h' : d/2 ∈ Ioo (0:ℝ) 1 := ⟨half_pos d0, (half_lt_self d0).trans dI.2⟩
      exact lt_of_le_of_lt (hv.a_le_bet hk h') (hv.bet_mono hk h' dI (half_lt_self d0))
    set c0 : ℝ := min ((a + bet v k d)/2) (a + 1/((n:ℝ)+1)) with hc
    have ac : a < c0 := lt_min (by linarith) (by linarith)
    have cd : c0 < bet v k d := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have cB : c0 < B := cd.trans (hv.bet_lt_one hk dI)
    obtain ⟨t0, tm, bt⟩ := hv.bet_surj hk ac cB
    refine ⟨c0, t0, ac, cB, tm, bt, min_le_right _ _, ?_⟩
    by_contra h'
    have := (hv.bet_mono hk).monotoneOn dI tm (not_le.1 h').le
    rw [bt] at this
    exact absurd cd (not_lt.2 this)
  choose c0 t0 ac cB tm bt cle tle using seq
  constructor
  · have each : ∀ n, ∀ᵐ ω ∂m, t0 n < JC.tmax (Ty ω) → G.play.p ω ≤ B := by
      intro n
      have z := (integral_eq_zero_iff_of_nonneg (fun ω => pen_nonneg G (tm n).1.le ω)
        (pen_int G σ ρ hk hv h (tm n).1)).1 (key _ _ (ac n) (cB n) (tm n) (bt n)).2
      filter_upwards [z] with ω hω c'
      have e : pen G v (t0 n) ω = k * max (G.play.p ω - B) 0 / JC.tmax (Ty ω) :=
        indicator_of_mem (show ω ∈ {ω | t0 n < JC.tmax (Ty ω)} from c') _
      rw [e] at hω
      have t' : JC.tmax (Ty ω) ≠ 0 := ((tm n).1.trans c').ne'
      rcases div_eq_zero_iff.1 hω with h' | h'
      · rcases mul_eq_zero.1 h' with h'' | h''
        · exact absurd h'' k0.ne'
        · have := le_max_left (G.play.p ω - B) 0
          linarith
      · exact absurd h' t'
    filter_upwards [ae_all_iff.2 each, good_ae G σ ρ hv h] with ω e g
    have t' := (tmax_mem g.1).1
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt t'
    refine e n (lt_of_le_of_lt (tle n) (lt_of_le_of_lt ?_ hn))
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  · have each : ∀ n, ∀ᵐ y ∂(volume.restrict (Ioo (c0 n) B)), ∀ᵐ s ∂σ,
        Xf G ρ v y s = Yf G ρ y s := by
      intro n
      obtain ⟨gi, gs, _⟩ := chain_bound G σ ρ hk hv h (ac n) (cB n) (tm n) (bt n)
      have gnn : ∀ᵐ y ∂(volume.restrict (Ioo (c0 n) B)),
          0 ≤ ∫ s, (Yf G ρ y s - Xf G ρ v y s) ∂σ :=
        (ae_restrict_mem measurableSet_Ioo).mono fun y hy =>
          integral_nonneg fun s => sub_nonneg.2 (XY G ρ hk hv ((ac n).trans hy.1) s).2
      have z := (integral_eq_zero_iff_of_nonneg_ae gnn gi).1
        (key _ _ (ac n) (cB n) (tm n) (bt n)).1
      filter_upwards [z, ae_restrict_mem measurableSet_Ioo] with y hy yI
      have ay : a < y := (ac n).trans yI.1
      have nn : ∀ s, 0 ≤ Yf G ρ y s - Xf G ρ v y s := fun s =>
        sub_nonneg.2 (XY G ρ hk hv ay s).2
      have i := gs y yI
      have := (integral_eq_zero_iff_of_nonneg nn i).1 hy
      exact this.mono fun s hs => (sub_eq_zero.1 hs).symm
    have cover : Ioo a B = ⋃ n, Ioo (c0 n) B := by
      ext y
      simp only [mem_iUnion, mem_Ioo]
      constructor
      · rintro ⟨h1, h2'⟩
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 h1)
        exact ⟨n, lt_of_le_of_lt (cle n) (by linarith), h2'⟩
      · rintro ⟨n, h1, h2'⟩
        exact ⟨(ac n).trans h1, h2'⟩
    rw [cover, ae_restrict_iUnion_eq, eventually_iSup]
    exact each

end B77B
end
end ChainH

section ChainI
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace B77B
open B73 B77

variable {a : ℝ} {v : ℝ → ℝ} {k : ℕ}
variable {S R : Type*} [MeasurableSpace S] [MeasurableSpace R]
  (G : Rule k S R) (σ : Measure S) (ρ : Measure R)
  [IsProbabilityMeasure σ] [IsProbabilityMeasure ρ]

/-- 1.5: a highest bidder whose bid is below its value wins. -/
lemma tie_lemma (hk : 1 ≤ k) (hv : JC v a) (h : G.NSR σ ρ v) (i : Fin (k+1)) (r : ℚ) :
    ∀ᵐ t ∂τ, (r:ℝ) < v t → ∀ᵐ ω ∂(μ σ ρ k), G.play.b i (upd i t ω) < r →
      (∀ j, G.play.b j (upd i t ω) ≤ G.play.b i (upd i t ω)) → G.play.q i (upd i t ω) = 1 := by
  have all : ∀ n : ℕ, ∀ᵐ t ∂τ, ENNReal.ofReal (v t)
      * G.Wg σ ρ (fun x => if x < r then x + 1/((n:ℝ)+1) else x) i t + G.play.Pay σ ρ i t
      ≤ ENNReal.ofReal (v t) * G.play.W σ ρ i t
        + G.Pg σ ρ (fun x => if x < r then x + 1/((n:ℝ)+1) else x) i t := by
    intro n
    have gm : Measurable (fun x : ℝ => if x < r then x + 1/((n:ℝ)+1) else x) :=
      Measurable.ite measurableSet_Iio (measurable_id.add_const _) measurable_id
    refine h i _ gm fun x x0 => ?_
    split
    · have : (0:ℝ) < 1/((n:ℝ)+1) := by positivity
      linarith
    · exact x0
  filter_upwards [ae_all_iff.2 all, noRegretC G σ ρ hk hv h i, vpos hv, τ_ae_mem]
    with t ht h0 v0 tm
  intro rv
  set m := μ σ ρ k with hm
  set I : Set (S × (Fin (k+1) → ℝ × R)) := {ω | G.play.b i (upd i t ω) < r} with hI
  have um := upd_meas2 (R := R) i t (S := S)
  have bm : ∀ j, Measurable (fun ω => G.play.b j (upd i t ω)) := fun j => (G.play.bm j).comp um
  have Im : MeasurableSet I := measurableSet_lt (bm i) measurable_const
  set W : Set (S × (Fin (k+1) → ℝ × R)) :=
    {ω | ∀ j, G.play.b j (upd i t ω) ≤ G.play.b i (upd i t ω)} with hW
  have Wm : MeasurableSet W := by
    have : W = ⋂ j, {ω | G.play.b j (upd i t ω) ≤ G.play.b i (upd i t ω)} := by
      ext ω; simp [hW]
    rw [this]
    exact MeasurableSet.iInter fun j => measurableSet_le (bm j) (bm i)
  set f1 : S × (Fin (k+1) → ℝ × R) → ℝ := fun ω => G.play.q i (upd i t ω) with hf1
  set f2 : S × (Fin (k+1) → ℝ × R) → ℝ :=
    fun ω => G.play.q i (upd i t ω) * G.play.b i (upd i t ω) with hf2
  have f1m : Measurable f1 := (G.play.hqm i).comp um
  have f2m : Measurable f2 := f1m.mul (bm i)
  have f10 : ∀ ω, 0 ≤ f1 ω := fun ω => G.play.hq0 _ _
  have f11 : ∀ ω, f1 ω ≤ 1 := fun ω => G.play.q_le_one _ _
  have f20 : ∀ ω, 0 ≤ f2 ω := fun ω => mul_nonneg (f10 ω) (b_nonneg G.play _ _)
  have i1 : Integrable f1 m := Integrable.of_bound f1m.aestronglyMeasurable 1
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (f10 ω)]; exact f11 ω)
  have W1 := B77.W_le G.play σ ρ i t
  have b0 : 0 ≤ bet v k 1 := by
    have h2 : (1/2 : ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
    exact (hv.a0.trans (hv.a_le_bet hk h2)).trans (hv.bet_lt_one hk h2).le
  have Pfin : G.play.Pay σ ρ i t ≠ ∞ :=
    ne_top_of_le_ne_top (mul_fin (v t) W1) (le_add_self.trans (h0 0 le_rfl b0 v0))
  have i2 : Integrable f2 m :=
    (lintegral_ofReal_ne_top_iff_integrable f2m.aestronglyMeasurable (ae_of_all _ f20)).1 Pfin
  -- on `I ∩ W` the bid is below the value
  have gain : ∀ n : ℕ, 1/((n:ℝ)+1) < v t - r →
      ∫ ω, (I ∩ W).indicator (fun ω => v t - G.play.b i (upd i t ω) - 1/((n:ℝ)+1)) ω ∂m
        ≤ ∫ ω, I.indicator (fun ω => v t * f1 ω - f2 ω) ω ∂m := by
    intro n ne
    set e : ℝ := 1/((n:ℝ)+1) with he
    have e0 : 0 < e := by positivity
    set g : ℝ → ℝ := fun x => if x < r then x + e else x with hg
    set Q : S × (Fin (k+1) → ℝ × R) → ℝ := fun ω => G.Q i (upd i t ω)
      (Function.update (G.bids (upd i t ω)) i (G.play.b i (upd i t ω) + e)) with hQ
    have Qm : Measurable Q := by
      have bm' : Measurable (fun ω => Function.update (G.bids (upd i t ω)) i
          (G.play.b i (upd i t ω) + e)) := by
        refine measurable_pi_iff.2 fun j => ?_
        by_cases hj : j = i
        · subst hj; simp only [Function.update_self]; exact (bm j).add_const e
        · simp only [Function.update_of_ne hj]
          exact (measurable_pi_apply j).comp (G.bids_meas.comp um)
      exact (G.hQm i).comp (um.prodMk bm')
    have Q0 : ∀ ω, 0 ≤ Q ω := fun ω => G.hQ0 _ _ _
    have Q1 : ∀ ω, Q ω ≤ 1 := fun ω =>
      (Finset.single_le_sum (f := fun j => G.Q j (upd i t ω) _) (fun _ _ => G.hQ0 _ _ _)
        (Finset.mem_univ i)).trans_eq (G.hQ1 _ _)
    have same : ∀ ω ∈ Iᶜ, Function.update (G.bids (upd i t ω)) i
        (g (G.play.b i (upd i t ω))) = G.bids (upd i t ω) := by
      intro ω hω
      have : g (G.play.b i (upd i t ω)) = G.play.b i (upd i t ω) := by
        simp only [hg]; exact if_neg hω
      rw [this]; exact Function.update_eq_self i (G.bids (upd i t ω))
    have low : ∀ ω ∈ I, g (G.play.b i (upd i t ω)) = G.play.b i (upd i t ω) + e := fun ω hω => by
      simp only [hg]; exact if_pos hω
    set q : S × (Fin (k+1) → ℝ × R) → ℝ≥0∞ := fun ω => ENNReal.ofReal (f1 ω) with hq
    set qb : S × (Fin (k+1) → ℝ × R) → ℝ≥0∞ := fun ω => ENNReal.ofReal (f2 ω) with hqb
    set A := ∫⁻ ω in Iᶜ, q ω ∂m with hA
    set C := ∫⁻ ω in Iᶜ, qb ω ∂m with hC
    set Wl := ∫⁻ ω in I, q ω ∂m with hWl
    set Pl := ∫⁻ ω in I, qb ω ∂m with hPl
    set X := ∫⁻ ω in I, ENNReal.ofReal (Q ω) ∂m with hX
    set Y := ∫⁻ ω in I, ENNReal.ofReal (Q ω * (G.play.b i (upd i t ω) + e)) ∂m with hY
    have Wsplit : G.play.W σ ρ i t = Wl + A := (lintegral_add_compl q Im).symm
    have Psplit : G.play.Pay σ ρ i t = Pl + C := (lintegral_add_compl qb Im).symm
    have Wg : G.Wg σ ρ g i t = X + A := by
      unfold Rule.Wg
      rw [← lintegral_add_compl _ Im]
      congr 1
      · exact setLIntegral_congr_fun Im fun ω hω => by simp only [low ω hω, hQ]
      · exact setLIntegral_congr_fun Im.compl fun ω hω => by simp only [same ω hω]; rfl
    have Pg : G.Pg σ ρ g i t = Y + C := by
      unfold Rule.Pg
      rw [← lintegral_add_compl _ Im]
      congr 1
      · exact setLIntegral_congr_fun Im fun ω hω => by simp only [low ω hω, hQ]
      · refine setLIntegral_congr_fun Im.compl fun ω hω => ?_
        simp only [same ω hω, hqb, hf2]
        have : g (G.play.b i (upd i t ω)) = G.play.b i (upd i t ω) := by
          simp only [hg]; exact if_neg hω
        rw [this]; rfl
    have fin1 : ∀ (s : Set (S × (Fin (k+1) → ℝ × R))) (F : S × (Fin (k+1) → ℝ × R) → ℝ) (c : ℝ),
        MeasurableSet s → (∀ ω ∈ s, F ω ≤ c) → ∫⁻ ω in s, ENNReal.ofReal (F ω) ∂m ≠ ∞ := by
      intro s F c sm Fc
      have : ∫⁻ ω in s, ENNReal.ofReal (F ω) ∂m ≤ ENNReal.ofReal c := by
        refine (setLIntegral_mono' (g := fun _ => ENNReal.ofReal c) sm fun ω hω =>
          ENNReal.ofReal_le_ofReal (Fc ω hω)).trans ?_
        rw [setLIntegral_const]
        exact mul_le_of_le_one_right' prob_le_one
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top this
    have Xfin : X ≠ ∞ := fin1 I Q 1 Im fun ω _ => Q1 ω
    have Yfin : Y ≠ ∞ := fin1 I _ (r + e) Im fun ω hω => by
      have : G.play.b i (upd i t ω) < r := hω
      have p0 := b_nonneg G.play i (upd i t ω)
      exact (mul_le_of_le_one_left (by linarith) (Q1 ω)).trans (by linarith)
    have Wfin : Wl ≠ ∞ := fin1 I f1 1 Im fun ω _ => f11 ω
    have Afin : A ≠ ∞ := fin1 Iᶜ f1 1 Im.compl fun ω _ => f11 ω
    have Plfin : Pl ≠ ∞ := ne_top_of_le_ne_top Pfin (Psplit ▸ le_self_add)
    have Cfin : C ≠ ∞ := ne_top_of_le_ne_top Pfin (Psplit ▸ le_add_self)
    have vfin : ∀ {w : ℝ≥0∞}, w ≠ ∞ → ENNReal.ofReal (v t) * w ≠ ∞ :=
      fun hw => ENNReal.mul_ne_top ENNReal.ofReal_ne_top hw
    have H := ht n
    rw [← hg, Wg, Pg, Wsplit, Psplit, mul_add, mul_add] at H
    have H1 : ENNReal.ofReal (v t) * X + Pl ≤ ENNReal.ofReal (v t) * Wl + Y := by
      refine (ENNReal.add_le_add_iff_right (ENNReal.add_ne_top.2 ⟨vfin Afin, Cfin⟩)).1
        (le_of_eq_of_le ?_ (H.trans_eq ?_))
      · ring
      · ring
    have rr := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨vfin Wfin, Yfin⟩) H1
    rw [ENNReal.toReal_add (vfin Xfin) Plfin, ENNReal.toReal_add (vfin Wfin) Yfin,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal v0.le] at rr
    have toI : ∀ F : S × (Fin (k+1) → ℝ × R) → ℝ, Measurable F → (∀ ω, 0 ≤ F ω) →
        (∫⁻ ω in I, ENNReal.ofReal (F ω) ∂m).toReal = ∫ ω in I, F ω ∂m := fun F Fm F0 =>
      (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ F0) Fm.aestronglyMeasurable).symm
    have Ym : Measurable (fun ω => Q ω * (G.play.b i (upd i t ω) + e)) :=
      Qm.mul ((bm i).add_const e)
    have Y0 : ∀ ω, 0 ≤ Q ω * (G.play.b i (upd i t ω) + e) := fun ω =>
      mul_nonneg (Q0 ω) (add_nonneg (b_nonneg G.play _ _) e0.le)
    rw [show X.toReal = ∫ ω in I, Q ω ∂m from toI Q Qm Q0,
      show Y.toReal = ∫ ω in I, Q ω * (G.play.b i (upd i t ω) + e) ∂m from toI _ Ym Y0,
      show Wl.toReal = ∫ ω in I, f1 ω ∂m from toI f1 f1m f10,
      show Pl.toReal = ∫ ω in I, f2 ω ∂m from toI f2 f2m f20] at rr
    have iQ : IntegrableOn Q I m := Integrable.of_bound Qm.aestronglyMeasurable 1
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (Q0 ω)]; exact Q1 ω)
    have iY : IntegrableOn (fun ω => Q ω * (G.play.b i (upd i t ω) + e)) I m := by
      refine Integrable.of_bound Ym.aestronglyMeasurable (r + e)
        ((ae_restrict_mem Im).mono fun ω hω => ?_)
      have : G.play.b i (upd i t ω) < r := hω
      have p0 := b_nonneg G.play i (upd i t ω)
      rw [Real.norm_eq_abs, abs_of_nonneg (Y0 ω)]
      exact (mul_le_of_le_one_left (by linarith) (Q1 ω)).trans (by linarith)
    have iD : IntegrableOn (fun ω => v t * Q ω - Q ω * (G.play.b i (upd i t ω) + e)) I m :=
      (iQ.const_mul (v t)).sub iY
    have key : ∫ ω in I, (v t * Q ω - Q ω * (G.play.b i (upd i t ω) + e)) ∂m
        ≤ ∫ ω in I, (v t * f1 ω - f2 ω) ∂m := by
      rw [integral_sub (iQ.const_mul (v t)) iY, integral_sub (i1.integrableOn.const_mul (v t))
        i2.integrableOn, integral_const_mul, integral_const_mul]
      linarith
    rw [integral_indicator Im]
    refine le_trans ?_ key
    have iL : Integrable (fun ω => (I ∩ W).indicator
        (fun ω => v t - G.play.b i (upd i t ω) - e) ω) m := by
      refine Integrable.of_bound ((measurable_const.sub (bm i)).sub_const e
        |>.indicator (Im.inter Wm)).aestronglyMeasurable |v t + r + e| (ae_of_all _ fun ω => ?_)
      have p0 := b_nonneg G.play i (upd i t ω)
      rw [Real.norm_eq_abs]
      by_cases c : ω ∈ I ∩ W
      · have : G.play.b i (upd i t ω) < r := c.1
        rw [indicator_of_mem c]
        refine le_trans ?_ (le_abs_self _)
        rw [abs_le]
        constructor <;> linarith
      · rw [indicator_of_notMem c, abs_zero]; exact abs_nonneg _
    rw [← integral_indicator Im]
    refine integral_mono iL (iD.integrable_indicator Im) fun ω => ?_
    by_cases c : ω ∈ I
    swap
    · rw [indicator_of_notMem (fun (h : ω ∈ I ∩ W) => c h.1), indicator_of_notMem c]
    rw [indicator_of_mem c]
    have br : G.play.b i (upd i t ω) < r := c
    have pos : 0 ≤ v t - G.play.b i (upd i t ω) - e := by linarith
    have eq : v t * Q ω - Q ω * (G.play.b i (upd i t ω) + e)
        = Q ω * (v t - G.play.b i (upd i t ω) - e) := by ring
    by_cases cw : ω ∈ W
    · rw [indicator_of_mem (show ω ∈ I ∩ W from ⟨c, cw⟩), eq]
      have : Q ω = 1 := by
        refine G.win_alone i _ _ fun j hj => ?_
        rw [Function.update_self, Function.update_of_ne hj]
        exact lt_of_le_of_lt (cw j) (by linarith)
      rw [this, one_mul]
    · rw [indicator_of_notMem (fun (h : ω ∈ I ∩ W) => cw h.2), eq]
      exact mul_nonneg (Q0 ω) pos
  -- let the raise tend to `0`
  have lim : ∫ ω, (I ∩ W).indicator (fun ω => v t - G.play.b i (upd i t ω)) ω ∂m
      ≤ ∫ ω, I.indicator (fun ω => v t * f1 ω - f2 ω) ω ∂m := by
    have bnd : ∀ ω ∈ I, |v t - G.play.b i (upd i t ω)| ≤ v t + r := by
      intro ω hω
      have : G.play.b i (upd i t ω) < r := hω
      have p0 := b_nonneg G.play i (upd i t ω)
      rw [abs_le]; constructor <;> linarith
    have en : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have T : Tendsto (fun n : ℕ => ∫ ω, (I ∩ W).indicator
        (fun ω => v t - G.play.b i (upd i t ω) - 1/((n:ℝ)+1)) ω ∂m) atTop
        (𝓝 (∫ ω, (I ∩ W).indicator (fun ω => v t - G.play.b i (upd i t ω)) ω ∂m)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => |v t + r| + 1) (fun n =>
        (((measurable_const.sub (bm i)).sub_const _).indicator
          (Im.inter Wm)).aestronglyMeasurable) (integrable_const _)
        (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
      · rw [Real.norm_eq_abs]
        by_cases c : ω ∈ I ∩ W
        · rw [indicator_of_mem c]
          have n1 : (0:ℝ) < 1/((n:ℝ)+1) := by positivity
          have n2 : 1/((n:ℝ)+1) ≤ 1 := by
            rw [div_le_one (by positivity)]
            have : (0:ℝ) ≤ n := Nat.cast_nonneg n
            linarith
          refine (abs_sub _ _).trans (add_le_add ((bnd ω c.1).trans (le_abs_self _)) ?_)
          rw [abs_of_pos n1]; exact n2
        · rw [indicator_of_notMem c, abs_zero]
          exact add_nonneg (abs_nonneg _) zero_le_one
      · by_cases c : ω ∈ I ∩ W
        · simp only [indicator_of_mem c]
          simpa using tendsto_const_nhds.sub en
        · simp only [indicator_of_notMem c, tendsto_const_nhds]
    refine le_of_tendsto T ?_
    filter_upwards [en.eventually (gt_mem_nhds (sub_pos.2 rv))] with n hn
    exact gain n hn
  have iR : Integrable (fun ω => I.indicator (fun ω => v t * f1 ω - f2 ω) ω) m :=
    ((i1.const_mul (v t)).sub i2).indicator Im
  have iL : Integrable (fun ω => (I ∩ W).indicator (fun ω => v t - G.play.b i (upd i t ω)) ω) m := by
    refine Integrable.of_bound ((measurable_const.sub (bm i)).indicator
      (Im.inter Wm)).aestronglyMeasurable |v t + r| (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs]
    by_cases c : ω ∈ I ∩ W
    · have : G.play.b i (upd i t ω) < r := c.1
      have p0 := b_nonneg G.play i (upd i t ω)
      rw [indicator_of_mem c]
      refine le_trans ?_ (le_abs_self _)
      rw [abs_le]; constructor <;> linarith
    · rw [indicator_of_notMem c, abs_zero]; exact abs_nonneg _
  -- the winner is a highest bidder, so the difference is nonpositive
  have nn : ∀ ω, 0 ≤ (I ∩ W).indicator (fun ω => v t - G.play.b i (upd i t ω)) ω
      - I.indicator (fun ω => v t * f1 ω - f2 ω) ω := by
    intro ω
    by_cases c : ω ∈ I
    swap
    · rw [indicator_of_notMem (fun (h : ω ∈ I ∩ W) => c h.1), indicator_of_notMem c, sub_zero]
    have br : G.play.b i (upd i t ω) < r := c
    have pos : 0 ≤ v t - G.play.b i (upd i t ω) := by linarith
    rw [indicator_of_mem c]
    have e : v t * f1 ω - f2 ω = f1 ω * (v t - G.play.b i (upd i t ω)) := by
      simp only [hf1, hf2]; ring
    by_cases cw : ω ∈ W
    · rw [indicator_of_mem (show ω ∈ I ∩ W from ⟨c, cw⟩), e, sub_nonneg]
      exact mul_le_of_le_one_left pos (f11 ω)
    · have z : f1 ω = 0 := by
        by_contra hz
        exact cw fun j => G.play.hqw i (upd i t ω) hz j
      rw [indicator_of_notMem (fun (h : ω ∈ I ∩ W) => cw h.2), e, z, zero_mul, sub_zero]
  have zero : (fun ω => (I ∩ W).indicator (fun ω => v t - G.play.b i (upd i t ω)) ω
      - I.indicator (fun ω => v t * f1 ω - f2 ω) ω) =ᵐ[m] 0 := by
    refine (integral_eq_zero_iff_of_nonneg nn (iL.sub iR)).1
      (le_antisymm ?_ (integral_nonneg nn))
    rw [integral_sub iL iR]
    linarith
  filter_upwards [zero] with ω hω br cw
  have c : ω ∈ I := br
  have cW : ω ∈ W := cw
  have hω' : v t - G.play.b i (upd i t ω) - (v t * f1 ω - f2 ω) = 0 := by
    rw [indicator_of_mem (show ω ∈ I ∩ W from ⟨c, cW⟩), indicator_of_mem c] at hω
    exact hω
  have pos : 0 < v t - G.play.b i (upd i t ω) := by linarith
  have : (1 - f1 ω) * (v t - G.play.b i (upd i t ω)) = 0 := by
    have e : f2 ω = f1 ω * G.play.b i (upd i t ω) := rfl
    rw [e] at hω'
    linear_combination hω'
  rcases mul_eq_zero.1 this with h' | h'
  · show f1 ω = 1
    linarith
  · exact absurd h' pos.ne'

lemma tie_ae (hk : 1 ≤ k) (hv : JC v a) (h : G.NSR σ ρ v) :
    ∀ᵐ ω ∂(μ σ ρ k), ∀ i, (∀ j, G.play.b j ω ≤ G.play.b i ω) → G.play.b i ω < v (ω.2 i).1 →
      G.play.q i ω = 1 := by
  refine ae_all_iff.2 fun i => ?_
  have Tm : Measurable (fun ω : S × (Fin (k+1) → ℝ × R) => (ω.2 i).1) :=
    measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd)
  have r1 : ∀ r : ℚ, ∀ᵐ ω ∂(μ σ ρ k), (r:ℝ) < v (ω.2 i).1 → G.play.b i ω < r →
      (∀ j, G.play.b j ω ≤ G.play.b i ω) → G.play.q i ω = 1 := by
    intro r
    refine of_types σ ρ i ?_ ?_
    · have A : MeasurableSet {ω : S × (Fin (k+1) → ℝ × R) |
          ∀ j, G.play.b j ω ≤ G.play.b i ω} := by
        have : {ω : S × (Fin (k+1) → ℝ × R) | ∀ j, G.play.b j ω ≤ G.play.b i ω}
            = ⋂ j, {ω | G.play.b j ω ≤ G.play.b i ω} := by
          ext ω; simp
        rw [this]
        exact MeasurableSet.iInter fun j => measurableSet_le (G.play.bm j) (G.play.bm i)
      have e : {ω : S × (Fin (k+1) → ℝ × R) | (r:ℝ) < v (ω.2 i).1 → G.play.b i ω < r →
            (∀ j, G.play.b j ω ≤ G.play.b i ω) → G.play.q i ω = 1}
          = ({ω | (r:ℝ) < v (ω.2 i).1} ∩ ({ω | G.play.b i ω < r}
            ∩ {ω | ∀ j, G.play.b j ω ≤ G.play.b i ω}))ᶜ ∪ {ω | G.play.q i ω = 1} := by
        ext ω
        simp only [mem_setOf_eq, mem_union, mem_compl_iff, mem_inter_iff]
        constructor
        · intro h
          by_cases c : (r:ℝ) < v (ω.2 i).1 ∧ G.play.b i ω < r ∧ ∀ j, G.play.b j ω ≤ G.play.b i ω
          · exact Or.inr (h c.1 c.2.1 c.2.2)
          · exact Or.inl c
        · rintro (h | h) h1 h2 h3
          · exact absurd ⟨h1, h2, h3⟩ h
          · exact h
      rw [e]
      exact ((measurableSet_lt measurable_const (hv.meas.comp Tm)).inter
        ((measurableSet_lt (G.play.bm i) measurable_const).inter A)).compl.union
        (G.play.hqm i (measurableSet_singleton 1))
    · filter_upwards [tie_lemma G σ ρ hk hv h i r] with t ht
      by_cases hr : (r:ℝ) < v t
      · filter_upwards [ht hr] with ω hω _ h2 h3
        exact hω h2 h3
      · refine ae_of_all _ fun ω hv' => absurd ?_ hr
        rwa [T_upd] at hv'
  filter_upwards [ae_all_iff.2 r1] with ω hω hw hb
  obtain ⟨r, h1, h2⟩ := exists_rat_btwn hb
  exact hω r h2 h1 hw

end B77B
end
end ChainI

section ChainJ
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace B77B
open B73 B77

variable {a : ℝ} {v : ℝ → ℝ} {k : ℕ}
variable {S R : Type*} [MeasurableSpace S] [MeasurableSpace R]
  (G : Rule k S R) (σ : Measure S) (ρ : Measure R)
  [IsProbabilityMeasure σ] [IsProbabilityMeasure ρ]

lemma B_w (s : S) (j : Fin (k+1)) : Measurable (fun w : ℝ × R => G.B j (s, w)) :=
  (G.hBm j).comp (measurable_const.prodMk measurable_id)

lemma mmf_real (y : ℝ) (s : S) (j : Fin (k+1)) :
    mmf G ρ y s j = (ν ρ).real {w : ℝ × R | G.B j (s, w) < y} := by
  have m : MeasurableSet {w : ℝ × R | G.B j (s, w) < y} :=
    measurableSet_lt (B_w G s j) measurable_const
  have e : (ν ρ).real {w : ℝ × R | G.B j (s, w) < y}
      = ∫ w, {w : ℝ × R | G.B j (s, w) < y}.indicator (fun _ => (1:ℝ)) w ∂(τ.prod ρ) := by
    rw [integral_indicator_const _ m, smul_eq_mul, mul_one]; rfl
  rw [e, integral_prod _ ((integrable_const (1:ℝ)).indicator m)]
  rfl

lemma mem_of_pos {α : Type*} [MeasurableSpace α] {m : Measure α} {E : Set α} (hE : m E ≠ 0)
    {P : α → Prop} (hP : ∀ᵐ x ∂m, P x) : ∃ x ∈ E, P x := by
  by_contra c
  push Not at c
  exact hE (measure_mono_null (fun x hx => c x hx) (ae_iff.1 hP))

/-- Positive probability that every type lies in a chosen interval. -/
lemma box_pos (J : Fin (k+1) → Set ℝ) (u w : Fin (k+1) → ℝ) (hu : ∀ i, 0 ≤ u i)
    (uw : ∀ i, u i < w i) (w1 : ∀ i, w i ≤ 1) (hJ : ∀ i, J i = Ioo (u i) (w i)) :
    π ρ k (Set.pi univ fun i => {x : ℝ × R | x.1 ∈ J i}) ≠ 0 := by
  have e : ∀ i, ν ρ {x : ℝ × R | x.1 ∈ J i} = ENNReal.ofReal (w i - u i) := by
    intro i
    have s : {x : ℝ × R | x.1 ∈ J i} = J i ×ˢ univ := by ext x; simp
    have s' : Ioo (u i) (w i) ∩ Ioo (0:ℝ) 1 = Ioo (u i) (w i) :=
      inter_eq_left.2 (Ioo_subset_Ioo (hu i) (w1 i))
    rw [s, ν, Measure.prod_prod, measure_univ, mul_one, hJ, τ,
      Measure.restrict_apply measurableSet_Ioo, s', Real.volume_Ioo]
  unfold π
  rw [Measure.pi_pi]
  refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
  rw [e]
  exact (ENNReal.ofReal_pos.2 (sub_pos.2 (uw i))).ne'

set_option maxHeartbeats 2000000 in
/-- **3.5**: given `s`, all bidders use one strictly increasing strategy. -/
theorem strategies (hk : 1 ≤ k) (hv : JC v a) (h : G.NSR σ ρ v) :
    ∀ᵐ s ∂σ, ∃ f : ℝ → ℝ, Monotone f ∧ StrictMonoOn f (Ioo 0 1) ∧
      (∀ t, f t ≤ bet v k 1) ∧ (∀ t, a ≤ f t) ∧
      ∀ᵐ x ∂(π ρ k), ∀ i, G.B i (s, x i) = f (x i).1 := by
  set B := bet v k 1 with hB
  have h2 : (1/2 : ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  have aB : a < B := lt_of_le_of_lt (hv.a_le_bet hk h2) (hv.bet_lt_one hk h2)
  obtain ⟨c1, c2⟩ := chain G σ ρ hk hv h
  -- a countable dense set of good levels
  set G0 : Set ℝ := {y | y ∈ Ioo a B ∧ ∀ᵐ s ∂σ, Xf G ρ v y s = Yf G ρ y s} with hG0
  have dense0 : ∀ u w, a ≤ u → u < w → w ≤ B → ∃ y ∈ G0, y ∈ Ioo u w := by
    intro u w au uw wB
    have sub : Ioo u w ⊆ Ioo a B := Ioo_subset_Ioo au wB
    have ae' : ∀ᵐ y ∂(volume.restrict (Ioo u w)), y ∈ G0 := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset sub c2,
        ae_restrict_mem measurableSet_Ioo] with y hy yI
      exact ⟨sub yI, hy⟩
    have ne : (volume.restrict (Ioo u w)) univ ≠ 0 := by
      rw [Measure.restrict_apply_univ, Real.volume_Ioo]
      exact (ENNReal.ofReal_pos.2 (sub_pos.2 uw)).ne'
    have both : ∀ᵐ y ∂(volume.restrict (Ioo u w)), y ∈ G0 ∧ y ∈ Ioo u w := by
      filter_upwards [ae', ae_restrict_mem measurableSet_Ioo] with y h1 h2
      exact ⟨h1, h2⟩
    obtain ⟨y, _, hy⟩ := mem_of_pos ne both
    exact ⟨y, hy.1, hy.2⟩
  obtain ⟨Z, Zsub, Zc, Zd⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace G0).exists_countable_dense_subset
  have dense : ∀ u w, a ≤ u → u < w → w ≤ B → ∃ z ∈ Z, z ∈ Ioo u w := by
    intro u w au uw wB
    obtain ⟨y, hy, yI⟩ := dense0 u w au uw wB
    have := mem_closure_iff_nhds.1 (Zd hy) (Ioo u w) (Ioo_mem_nhds yI.1 yI.2)
    obtain ⟨z, zI, zZ⟩ := this
    exact ⟨z, zZ, zI⟩
  have ZI : ∀ z ∈ Z, z ∈ Ioo a B := fun z hz => (Zsub hz).1
  have H5 : ∀ᵐ s ∂σ, ∀ z ∈ Z, Xf G ρ v z s = Yf G ρ z s :=
    (ae_ball_iff Zc).2 fun z hz => (Zsub hz).2
  -- facts for almost every state
  have split : ∀ {P : S × (Fin (k+1) → ℝ × R) → Prop}, (∀ᵐ ω ∂(μ σ ρ k), P ω) →
      ∀ᵐ s ∂σ, ∀ᵐ x ∂(π ρ k), P (s, x) := fun hP => Measure.ae_ae_of_ae_prod hP
  filter_upwards [H5, split c1, split (no_overbid G σ ρ hv h), split (tie_ae G σ ρ hk hv h),
    split (p_gt G σ ρ hk hv h)] with s X1 H1 H2 H3 H4
  have marg : ∀ i, MeasurePreserving (fun x : Fin (k+1) → ℝ × R => x i) (π ρ k) (ν ρ) := by
    intro i; unfold π; exact measurePreserving_eval (fun _ : Fin (k+1) => ν ρ) i
  have down : ∀ i (P : ℝ × R → Prop), MeasurableSet {w | P w} →
      (∀ᵐ x ∂(π ρ k), P (x i)) → ∀ᵐ w ∂(ν ρ), P w := by
    intro i P Pm hP
    rw [← (marg i).map_eq]
    exact (ae_map_iff (marg i).measurable.aemeasurable Pm).2 hP
  have upB : ∀ i, ∀ᵐ w ∂(ν ρ), G.B i (s, w) ≤ B := fun i =>
    down i _ (measurableSet_le (B_w G s i) measurable_const) (H1.mono fun x hx =>
      (Finset.le_sup' (fun j => G.play.b j (s, x)) (Finset.mem_univ i)).trans hx)
  -- the equality case of (P) at the levels of `Z`
  have mm : ∀ (i : Fin (k+1)) (y y' : ℝ), y ≤ y' → mmf G ρ y s i ≤ mmf G ρ y' s i := by
    intro i y y' yy
    rw [mmf_real, mmf_real]
    exact measureReal_mono fun w (hw : G.B i (s, w) < y) => lt_of_lt_of_le hw yy
  have eqc : ∀ z ∈ Z, (∃ i j : Fin (k+1), i ≠ j ∧ mmf G ρ z s i = 0 ∧ mmf G ρ z s j = 0) ∨
      (∃ m0, ∀ i, mmf G ρ z s i = m0 ∧ ∀ᵐ t ∂τ, cf G ρ z s i t = if t < m0 then 1 else 0) := by
    intro z hz
    have az : a < z := (ZI z hz).1
    have I := hv.ineqP hk az (fun i => cf G ρ z s i) (fun i => cf_t G ρ z s i)
      (fun i t => cf_nonneg G ρ z s i t) (fun i t => cf_le_one G ρ z s i t)
      (fun i => mmf G ρ z s i) (fun i => rfl)
    exact I.2.2 (X1 z hz)
  -- the level below which some bidder never bids
  set N : Set ℝ := {z | z ∈ Z ∧ ∃ i : Fin (k+1), mmf G ρ z s i = 0} with hN
  set z0 := sSup (insert a N) with hz0
  have bdd : BddAbove (insert a N) := ⟨B, by
    rintro y (rfl | hy)
    · exact aB.le
    · exact (ZI y hy.1).2.le⟩
  have az0 : a ≤ z0 := le_csSup bdd (mem_insert _ _)
  have z0B : z0 ≤ B := csSup_le ⟨a, mem_insert _ _⟩ (by
    rintro y (rfl | hy)
    · exact aB.le
    · exact (ZI y hy.1).2.le)
  have i01 : (0 : Fin (k+1)) ≠ Fin.last k := by
    intro e
    have := congrArg Fin.val e
    simp only [Fin.val_zero, Fin.val_last] at this
    omega
  have two : ∀ z ∈ Z, z < z0 → ∃ j l : Fin (k+1), j ≠ l ∧ mmf G ρ z s j = 0 ∧
      mmf G ρ z s l = 0 := by
    intro z hz zz
    obtain ⟨y, hy, zy⟩ := exists_lt_of_lt_csSup ⟨a, mem_insert _ _⟩ zz
    rcases hy with rfl | ⟨_, i, hi⟩
    · exact absurd zy (not_lt.2 (ZI z hz).1.le)
    have zi : mmf G ρ z s i = 0 :=
      le_antisymm (hi ▸ mm i z y zy.le) (mmf_nonneg G ρ z s i)
    rcases eqc z hz with h' | ⟨m0, hm⟩
    · exact h'
    have m00 : m0 = 0 := (hm i).1.symm.trans zi
    exact ⟨0, Fin.last k, i01, (hm 0).1.trans m00, (hm _).1.trans m00⟩
  have pair : ∃ j l : Fin (k+1), j ≠ l ∧ ∀ z ∈ Z, z < z0 → mmf G ρ z s j = 0 ∧
      mmf G ρ z s l = 0 := by
    by_contra c
    push Not at c
    have c' : ∀ p : Fin (k+1) × Fin (k+1), ∃ z, z < z0 ∧ a ≤ z ∧ (p.1 ≠ p.2 → z ∈ Z ∧
        ¬ (mmf G ρ z s p.1 = 0 ∧ mmf G ρ z s p.2 = 0)) ∨ (z0 ≤ a) := by
      intro p
      rcases le_or_gt z0 a with h0 | h0
      · exact ⟨a, Or.inr h0⟩
      by_cases pp : p.1 = p.2
      · exact ⟨a, Or.inl ⟨h0, le_rfl, fun h => absurd pp h⟩⟩
      obtain ⟨z, hz, zz, hn⟩ := c p.1 p.2 pp
      exact ⟨z, Or.inl ⟨zz, (ZI z hz).1.le, fun _ => ⟨hz, fun h => hn h.1 h.2⟩⟩⟩
    rcases le_or_gt z0 a with h0 | h0
    · obtain ⟨z, hz, zz, _⟩ := c 0 (Fin.last k) i01
      exact absurd (zz.trans_le h0) (not_lt.2 (ZI z hz).1.le)
    choose w hw using c'
    have hw' : ∀ p, w p < z0 ∧ a ≤ w p ∧ (p.1 ≠ p.2 → w p ∈ Z ∧
        ¬ (mmf G ρ (w p) s p.1 = 0 ∧ mmf G ρ (w p) s p.2 = 0)) := fun p =>
      (hw p).resolve_right (not_le.2 h0)
    obtain ⟨pm, _, hpm⟩ := Finset.exists_max_image Finset.univ w Finset.univ_nonempty
    obtain ⟨z, hz, zI⟩ := dense (w pm) z0 (hw' pm).2.1 (hw' pm).1 z0B
    obtain ⟨j, l, jl, mj, ml⟩ := two z hz zI.2
    have le : w (j,l) ≤ z := (hpm (j,l) (Finset.mem_univ _)).trans zI.1.le
    refine ((hw' (j,l)).2.2 jl).2 ⟨?_, ?_⟩
    · exact le_antisymm (mj ▸ mm j _ _ le) (mmf_nonneg G ρ _ s j)
    · exact le_antisymm (ml ▸ mm l _ _ le) (mmf_nonneg G ρ _ s l)
  obtain ⟨j, l, jl, hpair⟩ := pair
  have above : a < z0 → ∀ i : Fin (k+1), i = j ∨ i = l → ∀ᵐ w ∂(ν ρ), z0 ≤ G.B i (s, w) := by
    intro az i hi
    have each : ∀ᵐ w ∂(ν ρ), ∀ z ∈ Z, z < z0 → z ≤ G.B i (s, w) := by
      refine (ae_ball_iff Zc).2 fun z hz => ?_
      by_cases zz : z < z0
      swap
      · exact ae_of_all _ fun _ h => absurd h zz
      have m0 : mmf G ρ z s i = 0 := by
        rcases hi with rfl | rfl
        · exact (hpair z hz zz).1
        · exact (hpair z hz zz).2
      rw [mmf_real] at m0
      have := (measureReal_eq_zero_iff (measure_ne_top _ _)).1 m0
      rw [measure_eq_zero_iff_ae_notMem] at this
      exact this.mono fun w hw _ => not_lt.1 hw
    filter_upwards [each] with w hw
    by_contra c
    obtain ⟨z, hz, zI⟩ := dense (max a (G.B i (s, w))) z0 (le_max_left _ _)
      (max_lt az (not_le.1 c)) z0B
    exact absurd (hw z hz zI.2) (not_le.2 ((le_max_right _ _).trans_lt zI.1))
  have thr : ∀ z ∈ Z, z0 < z → ∀ i, ∀ᵐ w ∂(ν ρ), G.B i (s, w) < z ↔ w.1 < mmf G ρ z s 0 := by
    intro z hz zz i
    have nz : ∀ i, mmf G ρ z s i ≠ 0 := fun i h0 =>
      absurd (le_csSup bdd (mem_insert_of_mem a (show z ∈ N from ⟨hz, i, h0⟩))) (not_le.2 zz)
    rcases eqc z hz with ⟨i', _, _, h', _⟩ | ⟨m0, hm⟩
    · exact absurd h' (nz i')
    have e0 : mmf G ρ z s 0 = m0 := (hm 0).1
    have Am : MeasurableSet {w : ℝ × R | G.B i (s, w) < z ↔ w.1 < mmf G ρ z s 0} := by
      have A : MeasurableSet {w : ℝ × R | G.B i (s, w) < z} :=
        measurableSet_lt (B_w G s i) measurable_const
      have B' : MeasurableSet {w : ℝ × R | w.1 < mmf G ρ z s 0} :=
        measurableSet_lt measurable_fst measurable_const
      have e : {w : ℝ × R | G.B i (s, w) < z ↔ w.1 < mmf G ρ z s 0}
          = ({w | G.B i (s, w) < z} ∩ {w | w.1 < mmf G ρ z s 0})
            ∪ ({w | G.B i (s, w) < z}ᶜ ∩ {w | w.1 < mmf G ρ z s 0}ᶜ) := by
        ext w
        simp only [mem_setOf_eq, mem_union, mem_inter_iff, mem_compl_iff]
        tauto
      rw [e]
      exact (A.inter B').union (A.compl.inter B'.compl)
    refine (Measure.ae_prod_iff_ae_ae (μ := τ) (ν := ρ) Am).2 ?_
    filter_upwards [(hm i).2] with t ht
    have m : MeasurableSet {r : R | G.B i (s, (t, r)) < z} :=
      measurableSet_lt ((B_w G s i).comp (measurable_const.prodMk measurable_id))
        measurable_const
    have cr : cf G ρ z s i t = ρ.real {r : R | G.B i (s, (t, r)) < z} := by
      unfold cf
      rw [integral_indicator_const _ m, smul_eq_mul, mul_one]
    rw [cr] at ht
    rw [e0]
    by_cases c : t < m0
    · rw [if_pos c] at ht
      have z' : ρ {r : R | G.B i (s, (t, r)) < z}ᶜ = 0 := by
        have : ρ.real {r : R | G.B i (s, (t, r)) < z}ᶜ = 0 := by
          rw [probReal_compl_eq_one_sub m, ht, sub_self]
        exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 this
      rw [measure_eq_zero_iff_ae_notMem] at z'
      exact z'.mono fun r hr => iff_of_true (not_not.1 hr) c
    · rw [if_neg c] at ht
      have z' := (measureReal_eq_zero_iff (measure_ne_top _ _)).1 ht
      rw [measure_eq_zero_iff_ae_notMem] at z'
      exact z'.mono fun r hr => iff_of_false hr c
  -- the common strategy
  set Sf : ℝ → Set ℝ := fun t => insert B {z | z ∈ Z ∧ z0 < z ∧ t < mmf G ρ z s 0} with hSf
  set f : ℝ → ℝ := fun t => sInf (Sf t) with hf
  have lbd : ∀ t, ∀ y ∈ Sf t, z0 ≤ y := by
    intro t y hy
    rcases hy with rfl | hy
    · exact z0B
    · exact hy.2.1.le
  have bb : ∀ t, BddBelow (Sf t) := fun t => ⟨z0, lbd t⟩
  have fB : ∀ t, f t ≤ B := fun t => csInf_le (bb t) (mem_insert _ _)
  have fz : ∀ t, z0 ≤ f t := fun t => le_csInf ⟨B, mem_insert _ _⟩ (lbd t)
  have fmono : Monotone f := by
    intro t t' tt
    refine csInf_le_csInf (bb t) ⟨B, mem_insert _ _⟩ ?_
    exact insert_subset_insert fun z hz => ⟨hz.1, hz.2.1, lt_of_le_of_lt tt hz.2.2⟩
  have common : ∀ i, ∀ᵐ w ∂(ν ρ), max (G.B i (s, w)) z0 = f w.1 := by
    intro i
    have each : ∀ᵐ w ∂(ν ρ), ∀ z ∈ Z, z0 < z →
        (G.B i (s, w) < z ↔ w.1 < mmf G ρ z s 0) := by
      refine (ae_ball_iff Zc).2 fun z hz => ?_
      by_cases zz : z0 < z
      · exact (thr z hz zz i).mono fun w hw _ => hw
      · exact ae_of_all _ fun _ h => absurd h zz
    filter_upwards [each, upB i] with w hw wB
    have mB : max (G.B i (s, w)) z0 ≤ B := max_le wB z0B
    refine le_antisymm ?_ ?_
    · refine le_csInf ⟨B, mem_insert _ _⟩ fun y hy => ?_
      rcases hy with rfl | ⟨hy, zy, ty⟩
      · exact mB
      exact max_le ((hw y hy zy).2 ty).le zy.le
    · by_contra c
      have c' := not_le.1 c
      have lB : max (G.B i (s, w)) z0 < B := c'.trans_le (fB _)
      obtain ⟨z, hz, zI⟩ := dense (max (G.B i (s, w)) z0) (f w.1)
        (az0.trans (le_max_right _ _)) c' (fB _)
      have zz : z0 < z := lt_of_le_of_lt (le_max_right _ _) zI.1
      have : f w.1 ≤ z := csInf_le (bb _) (mem_insert_of_mem _
        ⟨hz, zz, (hw z hz zz).1 (lt_of_le_of_lt (le_max_left _ _) zI.1)⟩)
      exact absurd zI.2 (not_lt.2 this)
  have commonx : ∀ᵐ x ∂(π ρ k), ∀ i, max (G.B i (s, x i)) z0 = f (x i).1 :=
    ae_all_iff.2 fun i => (marg i).quasiMeasurePreserving.ae (common i)
  have abovex : ∀ᵐ x ∂(π ρ k), a < z0 → z0 ≤ G.B j (s, x j) ∧ z0 ≤ G.B l (s, x l) := by
    by_cases az : a < z0
    swap
    · exact ae_of_all _ fun _ h => absurd h az
    filter_upwards [(marg j).quasiMeasurePreserving.ae (above az j (Or.inl rfl)),
      (marg l).quasiMeasurePreserving.ae (above az l (Or.inr rfl))] with x h1 h2
    exact fun _ => ⟨h1, h2⟩
  have good : ∀ᵐ x ∂(π ρ k), (∀ i, max (G.B i (s, x i)) z0 = f (x i).1) ∧
      (a < z0 → z0 ≤ G.B j (s, x j) ∧ z0 ≤ G.B l (s, x l)) ∧
      (∀ i, G.play.q i (s, x) ≠ 0 → G.play.b i (s, x) ≤ v (x i).1) ∧
      (∀ i, (∀ m, G.play.b m (s, x) ≤ G.play.b i (s, x)) → G.play.b i (s, x) < v (x i).1 →
        G.play.q i (s, x) = 1) ∧ a < G.play.p (s, x) := by
    filter_upwards [commonx, abovex, H2, H3, H4] with x h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  have qsum : ∀ x, ∑ i, G.play.q i (s, x) = 1 := fun x => G.play.hq1 (s, x)
  -- no flat piece
  have strict : StrictMonoOn f (Ioo 0 1) := by
    intro t1 h1 t2 h2' t12
    refine lt_of_le_of_ne (fmono t12.le) fun e => ?_
    set y := f t1 with hy
    have const : ∀ t, t1 ≤ t → t ≤ t2 → f t = y := fun t p q =>
      le_antisymm ((fmono q).trans e.symm.le) (fmono p)
    set tm := (t1+t2)/2 with htm
    have tmI : tm ∈ Ioo (0:ℝ) 1 := ⟨by have := h1.1; have := h2'.1; positivity,
      by have := h1.2; have := h2'.2; linarith⟩
    have piece : ∃ u w, t1 ≤ u ∧ u < w ∧ w ≤ t2 ∧
        ((∀ t ∈ Ioo u w, y < v t) ∨ (∀ t ∈ Ioo u w, v t < y)) := by
      by_cases c : y < v tm
      · refine ⟨tm, t2, by linarith, by linarith, le_rfl, Or.inl fun t ht => ?_⟩
        exact c.trans (hv.mono tmI ⟨tmI.1.trans ht.1, ht.2.trans h2'.2⟩ ht.1)
      · refine ⟨t1, tm, le_rfl, by linarith, by linarith, Or.inr fun t ht => ?_⟩
        exact (hv.mono ⟨h1.1.trans ht.1, ht.2.trans tmI.2⟩ tmI ht.2).trans_le (not_lt.1 c)
    obtain ⟨u, w, p, uw, q, side⟩ := piece
    have pos := box_pos ρ (k := k) (fun _ => Ioo u w) (fun _ => u) (fun _ => w)
      (fun _ => h1.1.le.trans p) (fun _ => uw) (fun _ => q.trans h2'.2.le) (fun _ => rfl)
    obtain ⟨x, xE, g1, g2, g3, g4, g5⟩ := mem_of_pos pos good
    have xI : ∀ i, (x i).1 ∈ Ioo u w := fun i => xE i (mem_univ i)
    have mx : ∀ i, max (G.B i (s, x i)) z0 = y := fun i => by
      rw [g1 i]; exact const _ (p.trans (xI i).1.le) ((xI i).2.le.trans q)
    have le : ∀ i, G.play.b i (s, x) ≤ y := fun i =>
      (le_max_left (G.B i (s, x i)) z0).trans (mx i).le
    by_cases ca : y = a
    · have : G.play.p (s, x) ≤ a := Finset.sup'_le _ _ fun i _ => ca ▸ le i
      exact absurd g5 (not_lt.2 this)
    have eqy : G.play.b j (s, x) = y ∧ G.play.b l (s, x) = y := by
      have zy : z0 ≤ y := (le_max_right (G.B 0 (s, x 0)) z0).trans (mx 0).le
      rcases zy.lt_or_eq with c | c
      · have : ∀ i, G.play.b i (s, x) = y := fun i => by
          have m := mx i
          rcases le_total (G.B i (s, x i)) z0 with h' | h'
          · rw [max_eq_right h'] at m; exact absurd m c.ne
          · rwa [max_eq_left h'] at m
        exact ⟨this j, this l⟩
      · have az : a < z0 := lt_of_le_of_ne az0 fun e' => ca (c.symm.trans e'.symm)
        obtain ⟨d1, d2⟩ := g2 az
        exact ⟨le_antisymm (le j) (c.symm.le.trans d1), le_antisymm (le l) (c.symm.le.trans d2)⟩
    rcases side with hi | lo
    · have q1 : ∀ i, G.play.b i (s, x) = y → G.play.q i (s, x) = 1 := fun i ei =>
        g4 i (fun m => ei.symm ▸ le m) (ei.symm ▸ hi _ (xI i))
      have two' : G.play.q j (s, x) + G.play.q l (s, x) ≤ 1 := by
        rw [← Finset.sum_pair (f := fun i => G.play.q i (s, x)) jl, ← qsum x]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun i _ _ => G.play.hq0 i _
      rw [q1 j eqy.1, q1 l eqy.2] at two'
      linarith
    · obtain ⟨m, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero
        (show ∑ i, G.play.q i (s, x) ≠ 0 by rw [qsum]; exact one_ne_zero)
      have top : G.play.b m (s, x) = y :=
        le_antisymm (le m) (eqy.1 ▸ G.play.hqw m (s, x) hm j)
      exact absurd (g3 m hm) (not_le.2 (top.symm ▸ lo _ (xI m)))
  have z0a : z0 = a := by
    refine le_antisymm (le_of_not_gt fun az => ?_) az0
    have small : ∀ᶠ t in 𝓝[>] (0:ℝ), v t < z0 := hv.lim.eventually (gt_mem_nhds az)
    obtain ⟨d, d1, dI⟩ := (small.and (Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num))).exists
    set J : Fin (k+1) → Set ℝ := fun i => Ioo (if i = j then d/2 else 0) (if i = j then d else d/2)
      with hJ
    have pos := box_pos ρ (k := k) J (fun i => if i = j then d/2 else 0)
      (fun i => if i = j then d else d/2)
      (fun i => by split <;> [exact (half_pos dI.1).le; exact le_rfl])
      (fun i => by split <;> [exact half_lt_self dI.1; exact half_pos dI.1])
      (fun i => by split <;> [exact dI.2.le; linarith [dI.1, dI.2]]) (fun _ => rfl)
    obtain ⟨x, xE, g1, g2, g3, _, _⟩ := mem_of_pos pos good
    have xJ : ∀ i, (x i).1 ∈ J i := fun i => xE i (mem_univ i)
    have tj : (x j).1 ∈ Ioo (d/2) d := by
      have := xJ j
      simp only [hJ, if_true] at this
      exact this
    have ti : ∀ i, i ≠ j → (x i).1 ∈ Ioo (0:ℝ) (d/2) := fun i ij => by
      have := xJ i
      simp only [hJ, if_neg ij] at this
      exact this
    have I01 : ∀ i, (x i).1 ∈ Ioo (0:ℝ) 1 := fun i => by
      by_cases ij : i = j
      · rw [ij]; exact ⟨lt_trans (half_pos dI.1) tj.1, tj.2.trans dI.2⟩
      · exact ⟨(ti i ij).1, (ti i ij).2.trans ((half_lt_self dI.1).trans dI.2)⟩
    have bj : G.play.b j (s, x) = f (x j).1 := by
      have m := g1 j
      rwa [max_eq_left (g2 az).1] at m
    have z0q : G.play.q j (s, x) = 1 := by
      have z : ∀ i, i ≠ j → G.play.q i (s, x) = 0 := by
        intro i ij
        by_contra hq
        have c := G.play.hqw i (s, x) hq j
        have l1 : G.play.b i (s, x) ≤ f (x i).1 :=
          (le_max_left (G.B i (s, x i)) z0).trans (g1 i).le
        have l2 : f (x i).1 < f (x j).1 := strict (I01 i) (I01 j) ((ti i ij).2.trans tj.1)
        exact absurd (lt_of_le_of_lt (c.trans l1) l2) (not_lt.2 bj.symm.le)
      have := qsum x
      rwa [Finset.sum_eq_single j (fun i _ ij => z i ij)
        (fun h => absurd (Finset.mem_univ j) h)] at this
    have le := g3 j (by rw [z0q]; exact one_ne_zero)
    have vj : v (x j).1 < z0 :=
      lt_trans (hv.mono (I01 j) dI tj.2) d1
    exact absurd (lt_of_le_of_lt le vj) (not_lt.2 (g2 az).1)
  refine ⟨f, fmono, strict, fB, fun t => az0.trans (fz t), ?_⟩
  have tI : ∀ᵐ x ∂(π ρ k), ∀ i : Fin (k+1), (x i).1 ∈ Ioo (0:ℝ) 1 := by
    refine ae_all_iff.2 fun i => (marg i).quasiMeasurePreserving.ae
      (p := fun w : ℝ × R => w.1 ∈ Ioo (0:ℝ) 1) ?_
    unfold ν
    exact Measure.quasiMeasurePreserving_fst.ae τ_ae_mem
  filter_upwards [commonx, tI] with x hx ht i
  have pos : a < f (x i).1 := by
    have t0 := (ht i).1
    have h' : (x i).1/2 ∈ Ioo (0:ℝ) 1 := ⟨half_pos t0, (half_lt_self t0).trans (ht i).2⟩
    exact lt_of_le_of_lt (az0.trans (fz _)) (strict h' (ht i) (half_lt_self t0))
  have m := hx i
  rw [z0a] at m
  rcases le_total (G.B i (s, x i)) a with h' | h'
  · rw [max_eq_right h'] at m; exact absurd m pos.ne
  · rwa [max_eq_left h'] at m

end B77B
end
end ChainJ

section ChainK
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace B77B
open B73 B77

variable {a : ℝ} {v : ℝ → ℝ} {k : ℕ}
variable {S R : Type*} [MeasurableSpace S] [MeasurableSpace R]
  (G : Rule k S R) (σ : Measure S) (ρ : Measure R)
  [IsProbabilityMeasure σ] [IsProbabilityMeasure ρ]

lemma pull (i : Fin (k+1)) {P : S × (Fin (k+1) → ℝ × R) → Prop} (h : ∀ᵐ ω ∂(μ σ ρ k), P ω) :
    ∀ᵐ t ∂τ, ∀ᵐ ω ∂(μ σ ρ k), P (upd i t ω) :=
  Measure.ae_ae_of_ae_prod ((upd_pres_μ σ ρ (k := k) i).quasiMeasurePreserving.ae h)

lemma T_ne (i j : Fin (k+1)) (ij : i ≠ j) : ∀ᵐ ω ∂(μ σ ρ k), (ω.2 i).1 ≠ (ω.2 j).1 := by
  have m : ∀ l : Fin (k+1), Measurable (fun ω : S × (Fin (k+1) → ℝ × R) => (ω.2 l).1) := fun l =>
    measurable_fst.comp ((measurable_pi_apply l).comp measurable_snd)
  refine of_types σ ρ i (measurableSet_eq_fun (m i) (m j)).compl (ae_of_all _ fun t => ?_)
  have : ∀ᵐ ω ∂(μ σ ρ k), t ≠ (ω.2 j).1 := by
    have : ∀ᵐ s ∂τ, t ≠ s := by
      have : ∀ᵐ s : ℝ, s ≠ t := by simp [ae_iff, measure_singleton]
      unfold τ
      exact (ae_restrict_of_ae this).mono fun s h => h.symm
    exact (T_pres σ ρ j).quasiMeasurePreserving.ae this
  refine this.mono fun ω h => ?_
  have e : ((upd i t ω).2 j).1 = (ω.2 j).1 := by
    simp only [upd, Function.update_of_ne ij.symm]
  show ((upd i t ω).2 i).1 ≠ ((upd i t ω).2 j).1
  rw [T_upd, e]; exact h

/-- `P(all of the k others are below t) = t^k`. -/
lemma others_below (i : Fin (k+1)) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    (μ σ ρ k) {ω | ∀ j ∈ Finset.univ.erase i, (ω.2 j).1 < t} = ENNReal.ofReal (t^k) := by
  set E : Set (Fin (k+1) → ℝ) := Set.pi univ fun j => if j = i then univ else Iio t with hE
  have Em : MeasurableSet E :=
    MeasurableSet.univ_pi fun j => by split <;> [exact MeasurableSet.univ; exact measurableSet_Iio]
  have e : {ω : S × (Fin (k+1) → ℝ × R) | ∀ j ∈ Finset.univ.erase i, (ω.2 j).1 < t}
      = Ty ⁻¹' E := by
    ext ω
    simp only [mem_setOf_eq, Finset.mem_erase, Finset.mem_univ, and_true, mem_preimage, hE,
      mem_univ_pi, Ty]
    constructor
    · intro h j
      split
      · exact mem_univ _
      · rename_i c; exact h j c
    · intro h j c
      have := h j
      rwa [if_neg c] at this
  have tI : τ (Iio t) = ENNReal.ofReal t := by
    have s : Iio t ∩ Ioo (0:ℝ) 1 = Ioo 0 t := by
      ext x
      simp only [mem_inter_iff, mem_Iio, mem_Ioo]
      exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans ht.2⟩⟩
    unfold τ
    rw [Measure.restrict_apply measurableSet_Iio, s, Real.volume_Ioo, sub_zero]
  rw [e, (Ty_pres σ ρ).measure_preimage Em.nullMeasurableSet, hE, Measure.pi_pi,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), if_pos rfl, measure_univ, one_mul,
    Finset.prod_congr rfl (g := fun _ => ENNReal.ofReal t) (fun j hj => by
      rw [if_neg (Finset.ne_of_mem_erase hj), tI]),
    Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin, ENNReal.ofReal_pow ht.1.le, Nat.add_sub_cancel]

/-- Law of the largest of `n` uniform types, `n ≥ 1`. -/
lemma max_others (hk : 1 ≤ k) {f : ℝ → ℝ} (fm : Monotone f) (y : ℝ) :
    (Measure.pi fun _ : Fin k => τ).real {x | ∀ j, f (x j) < y} = (τ.real {t | f t < y})^k := by
  have e : {x : Fin k → ℝ | ∀ j, f (x j) < y} = Set.pi univ fun _ => {t | f t < y} := by
    ext x; simp
  rw [measureReal_def, e, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.toReal_pow]
  rfl

set_option maxHeartbeats 4000000 in
/-- **Theorem C.** No swap regret forces the equilibrium bids. -/
theorem theorem_C (hk : 1 ≤ k) (hv : JC v a) (h : G.NSR σ ρ v) :
    ∀ i, ∀ᵐ ω ∂(μ σ ρ k), G.play.b i ω = bet v k (ω.2 i).1 := by
  set B := bet v k 1 with hB
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  have h2 : (1/2 : ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  have aB : a < B := lt_of_le_of_lt (hv.a_le_bet hk h2) (hv.bet_lt_one hk h2)
  have B0 : 0 ≤ B := hv.a0.trans aB.le
  have hF := strategies G σ ρ hk hv h
  set g : S → ℝ → ℝ := fun s t => ∫ r, G.B 0 (s, (t, r)) ∂ρ with hg
  have gm : Measurable (fun p : S × ℝ => g p.1 p.2) := by
    have : StronglyMeasurable (fun w : (S × ℝ) × R => G.B 0 (w.1.1, (w.1.2, w.2))) :=
      ((G.hBm 0).comp (measurable_fst.fst.prodMk
        (measurable_fst.snd.prodMk measurable_snd))).stronglyMeasurable
    exact (this.integral_prod_right' (ν := ρ)).measurable
  -- facts about one good state
  have good : ∀ᵐ s ∂σ, ∃ f : ℝ → ℝ, Monotone f ∧ StrictMonoOn f (Ioo 0 1) ∧
      (∀ t ∈ Ioo (0:ℝ) 1, a < f t ∧ f t < B) ∧ (∀ᵐ t ∂τ, g s t = f t) ∧
      ∀ᵐ x ∂(π ρ k), ∀ i, G.B i (s, x i) = f (x i).1 := by
    filter_upwards [hF] with s ⟨f, fm, fs, fB, af, fb⟩
    have open01 : ∀ t ∈ Ioo (0:ℝ) 1, a < f t ∧ f t < B := by
      intro t ht
      have h1 : t/2 ∈ Ioo (0:ℝ) 1 := ⟨half_pos ht.1, (half_lt_self ht.1).trans ht.2⟩
      have h3 : (t+1)/2 ∈ Ioo (0:ℝ) 1 := ⟨by have := ht.1; positivity, by linarith [ht.2]⟩
      exact ⟨lt_of_le_of_lt (af _) (fs h1 ht (half_lt_self ht.1)),
        lt_of_lt_of_le (fs ht h3 (by linarith [ht.2])) (fB _)⟩
    refine ⟨f, fm, fs, open01, ?_, fb⟩
    have marg : MeasurePreserving (fun x : Fin (k+1) → ℝ × R => x 0) (π ρ k) (ν ρ) := by
      unfold π; exact measurePreserving_eval (fun _ : Fin (k+1) => ν ρ) 0
    have m : MeasurableSet {w : ℝ × R | G.B 0 (s, w) = f w.1} :=
      measurableSet_eq_fun (B_w G s 0) (fm.measurable.comp measurable_fst)
    have w : ∀ᵐ w ∂(ν ρ), G.B 0 (s, w) = f w.1 := by
      rw [← marg.map_eq]
      exact (ae_map_iff marg.measurable.aemeasurable m).2 (fb.mono fun x hx => hx 0)
    have w' := (Measure.ae_prod_iff_ae_ae (μ := τ) (ν := ρ) m).1 w
    filter_upwards [w'] with t ht
    show ∫ r, G.B 0 (s, (t, r)) ∂ρ = f t
    rw [integral_congr_ae ht, integral_const, probReal_univ, one_smul]
  -- bounds for `g`
  have gb : ∀ᵐ s ∂σ, ∀ᵐ t ∂τ, a < g s t ∧ g s t < B := by
    filter_upwards [good] with s ⟨f, _, _, o, gf, _⟩
    filter_upwards [gf, τ_ae_mem] with t h1 h2'
    rw [h1]; exact o t h2'
  have gbp : ∀ᵐ p ∂(σ.prod τ), a < g p.1 p.2 ∧ g p.1 p.2 < B :=
    (Measure.ae_prod_iff_ae_ae ((measurableSet_lt measurable_const gm).inter
      (measurableSet_lt gm measurable_const))).2 gb
  set F : ℝ → ℝ := fun t => ∫ s, g s t ∂σ with hFd
  have Fm : Measurable F := (gm.stronglyMeasurable.integral_prod_left' (μ := σ)).measurable
  -- `q` and `b` in terms of types
  have qb : ∀ᵐ ω ∂(μ σ ρ k), ∀ i, G.play.b i ω = g ω.1 (ω.2 i).1 ∧
      ((∀ j ∈ Finset.univ.erase i, (ω.2 j).1 < (ω.2 i).1) → G.play.q i ω = 1) ∧
      (G.play.q i ω ≠ 0 → ∀ j ∈ Finset.univ.erase i, (ω.2 j).1 < (ω.2 i).1) := by
    have m : ∀ l : Fin (k+1), Measurable (fun ω : S × (Fin (k+1) → ℝ × R) => (ω.2 l).1) := fun l =>
      measurable_fst.comp ((measurable_pi_apply l).comp measurable_snd)
    have bg : ∀ᵐ ω ∂(μ σ ρ k), ∀ i, G.play.b i ω = g ω.1 (ω.2 i).1 := by
      refine ae_all_iff.2 fun i => ?_
      have Pm : MeasurableSet {ω : S × (Fin (k+1) → ℝ × R) | G.play.b i ω = g ω.1 (ω.2 i).1} :=
        measurableSet_eq_fun (G.play.bm i) (gm.comp (measurable_fst.prodMk (m i)))
      refine (Measure.ae_prod_iff_ae_ae (μ := σ) (ν := π ρ k) Pm).2 ?_
      filter_upwards [good] with s ⟨f, _, _, _, gf, fb⟩
      have marg : MeasurePreserving (fun x : Fin (k+1) → ℝ × R => x i) (π ρ k) (ν ρ) := by
        unfold π; exact measurePreserving_eval (fun _ : Fin (k+1) => ν ρ) i
      have gf' : ∀ᵐ x ∂(π ρ k), g s (x i).1 = f (x i).1 := by
        refine marg.quasiMeasurePreserving.ae (p := fun w : ℝ × R => g s w.1 = f w.1) ?_
        unfold ν
        exact Measure.quasiMeasurePreserving_fst.ae gf
      filter_upwards [fb, gf'] with x h1 h3
      show G.B i (s, x i) = g s (x i).1
      rw [h1 i, h3]
    have mono : ∀ᵐ ω ∂(μ σ ρ k), ∀ i j : Fin (k+1), (ω.2 i).1 < (ω.2 j).1 →
        G.play.b i ω < G.play.b j ω := by
      have Pm : MeasurableSet {ω : S × (Fin (k+1) → ℝ × R) | ∀ i j : Fin (k+1),
          (ω.2 i).1 < (ω.2 j).1 → G.play.b i ω < G.play.b j ω} := by
        have : {ω : S × (Fin (k+1) → ℝ × R) | ∀ i j : Fin (k+1),
            (ω.2 i).1 < (ω.2 j).1 → G.play.b i ω < G.play.b j ω}
            = ⋂ i, ⋂ j, ({ω | (ω.2 i).1 < (ω.2 j).1}ᶜ ∪ {ω | G.play.b i ω < G.play.b j ω}) := by
          ext ω
          simp only [mem_setOf_eq, mem_iInter, mem_union, mem_compl_iff]
          exact forall₂_congr fun i j => imp_iff_not_or
        rw [this]
        exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
          (measurableSet_lt (m i) (m j)).compl.union
            (measurableSet_lt (G.play.bm i) (G.play.bm j))
      refine (Measure.ae_prod_iff_ae_ae (μ := σ) (ν := π ρ k) Pm).2 ?_
      filter_upwards [good] with s ⟨f, _, fs, _, _, fb⟩
      have tI : ∀ᵐ x ∂(π ρ k), ∀ i : Fin (k+1), (x i).1 ∈ Ioo (0:ℝ) 1 := by
        refine ae_all_iff.2 fun i => ?_
        have marg : MeasurePreserving (fun x : Fin (k+1) → ℝ × R => x i) (π ρ k) (ν ρ) := by
          unfold π; exact measurePreserving_eval (fun _ : Fin (k+1) => ν ρ) i
        refine marg.quasiMeasurePreserving.ae (p := fun w : ℝ × R => w.1 ∈ Ioo (0:ℝ) 1) ?_
        unfold ν
        exact Measure.quasiMeasurePreserving_fst.ae τ_ae_mem
      filter_upwards [fb, tI] with x h1 h3 i j ij
      show G.B i (s, x i) < G.B j (s, x j)
      rw [h1 i, h1 j]
      exact fs (h3 i) (h3 j) ij
    have ne : ∀ᵐ ω ∂(μ σ ρ k), ∀ i j : Fin (k+1), i ≠ j → (ω.2 i).1 ≠ (ω.2 j).1 := by
      refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
      by_cases ij : i = j
      · exact ae_of_all _ fun _ h => absurd ij h
      exact (T_ne σ ρ i j ij).mono fun _ h _ => h
    filter_upwards [bg, mono, ne] with ω hb hm hn i
    have qs : ∑ j, G.play.q j ω = 1 := G.play.hq1 ω
    have zero : ∀ i j : Fin (k+1), (ω.2 i).1 < (ω.2 j).1 → G.play.q i ω = 0 := by
      intro i j ij
      by_contra hq
      exact absurd (G.play.hqw i ω hq j) (not_le.2 (hm i j ij))
    have one : ∀ i, (∀ j ∈ Finset.univ.erase i, (ω.2 j).1 < (ω.2 i).1) → G.play.q i ω = 1 := by
      intro i hi
      rwa [Finset.sum_eq_single i (fun j _ ji => zero j i
        (hi j (Finset.mem_erase.2 ⟨ji, Finset.mem_univ j⟩)))
        (fun h => absurd (Finset.mem_univ i) h)] at qs
    refine ⟨hb i, one i, fun hq j hj => ?_⟩
    have ji := Finset.ne_of_mem_erase hj
    rcases lt_or_gt_of_ne (hn j i ji) with c | c
    · exact c
    · exact absurd (zero i j c) hq
  -- the payoff of a type
  have Wt : ∀ i, ∀ᵐ t ∂τ, G.play.W σ ρ i t = ENNReal.ofReal (t^k) ∧
      G.play.Pay σ ρ i t = ENNReal.ofReal (t^k * F t) := by
    intro i
    have gbt : ∀ᵐ t ∂τ, ∀ᵐ s ∂σ, a < g s t ∧ g s t < B := by
      have : ∀ᵐ p ∂(τ.prod σ), a < g p.2 p.1 ∧ g p.2 p.1 < B :=
        Measure.measurePreserving_swap.quasiMeasurePreserving.ae gbp
      exact Measure.ae_ae_of_ae_prod this
    filter_upwards [pull σ ρ i qb, τ_ae_mem, gbt] with t ht tm gt
    set J : Set (S × (Fin (k+1) → ℝ × R)) :=
      {ω | ∀ j ∈ Finset.univ.erase i, (ω.2 j).1 < t} with hJ
    have JT : ∀ ω, (∀ j ∈ Finset.univ.erase i, ((upd i t ω).2 j).1 < ((upd i t ω).2 i).1)
        ↔ ω ∈ J := by
      intro ω
      refine forall₂_congr fun j hj => ?_
      have e : ((upd i t ω).2 j).1 = (ω.2 j).1 := by
        simp only [upd, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [T_upd, e]
    have qJ : ∀ᵐ ω ∂(μ σ ρ k), G.play.q i (upd i t ω) = J.indicator (fun _ => (1:ℝ)) ω ∧
        G.play.b i (upd i t ω) = g ω.1 t := by
      filter_upwards [ht] with ω hω
      obtain ⟨b, q1, q0⟩ := hω i
      refine ⟨?_, ?_⟩
      · by_cases c : ω ∈ J
        · rw [indicator_of_mem c]; exact q1 ((JT ω).2 c)
        · rw [indicator_of_notMem c]
          by_contra hq
          exact c ((JT ω).1 (q0 hq))
      · rw [b, T_upd]; rfl
    have Jm : MeasurableSet J := by
      have : J = ⋂ j ∈ Finset.univ.erase i, {ω | (ω.2 j).1 < t} := by
        ext ω; simp [hJ]
      rw [this]
      exact (Finset.univ.erase i).measurableSet_biInter fun j _ => measurableSet_lt
        (measurable_fst.comp ((measurable_pi_apply j).comp measurable_snd)) measurable_const
    have mJ : (μ σ ρ k) J = ENNReal.ofReal (t^k) := others_below σ ρ i tm
    constructor
    · unfold Play.W
      rw [← mJ, ← lintegral_indicator_one Jm]
      refine lintegral_congr_ae (qJ.mono fun ω hω => ?_)
      beta_reduce
      rw [hω.1]
      by_cases c : ω ∈ J
      · simp only [indicator_of_mem c, ENNReal.ofReal_one, Pi.one_apply]
      · simp only [indicator_of_notMem c, ENNReal.ofReal_zero]
    · unfold Play.Pay
      set e1 : S → ℝ≥0∞ := fun s => ENNReal.ofReal (g s t) with he1
      set e2 : (Fin (k+1) → ℝ × R) → ℝ≥0∞ :=
        {x | ∀ j ∈ Finset.univ.erase i, (x j).1 < t}.indicator 1 with he2
      have gsm : Measurable (fun s => g s t) := gm.comp (measurable_id.prodMk measurable_const)
      have m2 : MeasurableSet {x : Fin (k+1) → ℝ × R | ∀ j ∈ Finset.univ.erase i, (x j).1 < t} := by
        have : {x : Fin (k+1) → ℝ × R | ∀ j ∈ Finset.univ.erase i, (x j).1 < t}
            = ⋂ j ∈ Finset.univ.erase i, {x | (x j).1 < t} := by
          ext x; simp
        rw [this]
        exact (Finset.univ.erase i).measurableSet_biInter fun j _ => measurableSet_lt
          (measurable_fst.comp (measurable_pi_apply j)) measurable_const
      have E : ∫⁻ ω, ENNReal.ofReal (G.play.q i (upd i t ω) * G.play.b i (upd i t ω)) ∂(μ σ ρ k)
          = ∫⁻ ω, e1 ω.1 * e2 ω.2 ∂(σ.prod (π ρ k)) := by
        refine lintegral_congr_ae (qJ.mono fun ω hω => ?_)
        beta_reduce
        rw [hω.1, hω.2]
        by_cases c : ω ∈ J
        · have c' : ω.2 ∈ {x : Fin (k+1) → ℝ × R | ∀ j ∈ Finset.univ.erase i, (x j).1 < t} := c
          simp only [he1, he2, indicator_of_mem c, indicator_of_mem c', one_mul, Pi.one_apply,
            mul_one]
        · have c' : ω.2 ∉ {x : Fin (k+1) → ℝ × R | ∀ j ∈ Finset.univ.erase i, (x j).1 < t} := c
          simp only [he1, he2, indicator_of_notMem c, indicator_of_notMem c', zero_mul,
            ENNReal.ofReal_zero, mul_zero]
      rw [E, lintegral_prod_mul gsm.ennreal_ofReal.aemeasurable
        (measurable_one.indicator m2).aemeasurable]
      have p2 : ∫⁻ x, e2 x ∂(π ρ k) = ENNReal.ofReal (t^k) := by
        rw [he2, lintegral_indicator_one m2, ← mJ]
        have mp : MeasurePreserving (Prod.snd : S × (Fin (k+1) → ℝ × R) → _) (μ σ ρ k) (π ρ k) := by
          unfold μ; exact measurePreserving_snd
        rw [← mp.measure_preimage m2.nullMeasurableSet]
        rfl
      have g0 : ∀ᵐ s ∂σ, 0 ≤ g s t := gt.mono fun s hs => hv.a0.trans hs.1.le
      have gi : Integrable (fun s => g s t) σ :=
        Integrable.of_bound gsm.aestronglyMeasurable B (gt.mono fun s hs => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hv.a0.trans hs.1.le)]; exact hs.2.le)
      have p1 : ∫⁻ s, e1 s ∂σ = ENNReal.ofReal (F t) :=
        (ofReal_integral_eq_lintegral_ofReal gi g0).symm
      rw [p1, p2, mul_comm, ← ENNReal.ofReal_mul (pow_nonneg tm.1.le _)]
  -- `H`, and `G t = H(β t)`
  set Q : S → ℝ → ℝ := fun s y => τ.real {t | g s t < y} with hQ
  set H : ℝ → ℝ := fun y => ∫ s, (Q s y)^k ∂σ with hH
  have Qm : ∀ y, Measurable (fun s => Q s y) := by
    intro y
    have m : MeasurableSet {p : S × ℝ | g p.1 p.2 < y} := measurableSet_lt gm measurable_const
    exact (measurable_measure_prodMk_left (ν := τ) m).ennreal_toReal
  have Q0 : ∀ s y, 0 ≤ Q s y := fun _ _ => measureReal_nonneg
  have Q1 : ∀ s y, Q s y ≤ 1 := fun _ _ => measureReal_le_one
  have Qi : ∀ y, Integrable (fun s => (Q s y)^k) σ := fun y =>
    Integrable.of_bound ((Qm y).pow_const k).aestronglyMeasurable 1 (ae_of_all _ fun s => by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (Q0 s y) _)]
      exact pow_le_one₀ (Q0 s y) (Q1 s y))
  have Qf : ∀ (s : S) (f : ℝ → ℝ), (∀ᵐ t ∂τ, g s t = f t) → ∀ y, Q s y = τ.real {t | f t < y} := by
    intro s f gf y
    refine congrArg ENNReal.toReal (measure_congr (eventuallyEq_set.2 (gf.mono fun t ht => ?_)))
    simp only [mem_setOf_eq, ht]
  have HH : ∀ i y, G.play.H σ ρ hk i y = H y := by
    intro i y
    have Mm : MeasurableSet {ω | G.play.M hk i ω < y} :=
      measurableSet_lt (G.play.Mm hk i) measurable_const
    have each : ∀ᵐ s ∂σ, (π ρ k) (Prod.mk s ⁻¹' {ω | G.play.M hk i ω < y})
        = ENNReal.ofReal ((Q s y)^k) := by
      filter_upwards [good] with s ⟨f, fm, _, _, gf, fb⟩
      set D : Set (ℝ × R) := {w | f w.1 < y} with hD
      have e : (π ρ k) (Prod.mk s ⁻¹' {ω | G.play.M hk i ω < y})
          = (π ρ k) (Set.pi univ fun j => if j = i then univ else D) := by
        refine measure_congr (eventuallyEq_set.2 (fb.mono fun x hx => ?_))
        show G.play.M hk i (s, x) < y ↔ x ∈ Set.pi univ fun j => if j = i then univ else D
        unfold Play.M
        rw [Finset.sup'_lt_iff, mem_univ_pi]
        constructor
        · intro c j
          split
          · exact mem_univ _
          · rename_i ji
            have := c j (Finset.mem_erase.2 ⟨ji, Finset.mem_univ j⟩)
            change G.B j (s, x j) < y at this
            rw [hx j] at this; exact this
        · intro c j hj
          have := c j
          rw [if_neg (Finset.ne_of_mem_erase hj)] at this
          show G.B j (s, x j) < y
          rw [hx j]; exact this
      have nD : ν ρ D = τ {t | f t < y} := by
        have : D = {t | f t < y} ×ˢ univ := by ext w; simp [hD]
        rw [this, ν, Measure.prod_prod, measure_univ, mul_one]
      rw [e]
      unfold π
      rw [Measure.pi_pi, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), if_pos rfl,
        measure_univ, one_mul, Finset.prod_congr rfl (g := fun _ => τ {t | f t < y})
          (fun j hj => by rw [if_neg (Finset.ne_of_mem_erase hj), nD]),
        Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin, Nat.add_sub_cancel, ENNReal.ofReal_pow (Q0 s y), Qf s f gf y, ofReal_measureReal]
    unfold Play.H
    rw [measureReal_def]
    show ((σ.prod (π ρ k)) _).toReal = _
    rw [Measure.prod_apply Mm, lintegral_congr_ae each,
      ← ofReal_integral_eq_lintegral_ofReal (Qi y) (ae_of_all _ fun s => pow_nonneg (Q0 s y) _),
      ENNReal.toReal_ofReal (integral_nonneg fun s => pow_nonneg (Q0 s y) _)]
  have Hmono : Monotone H := fun y y' yy => integral_mono (Qi y) (Qi y') fun s =>
    pow_le_pow_left₀ (Q0 s y) (measureReal_mono fun t (ht : g s t < y) => lt_of_lt_of_le ht yy) _
  have Hcont : Continuous H := by
    refine continuous_iff_continuousAt.2 fun y => ?_
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
      (Eventually.of_forall fun z => ((Qm z).pow_const k).aestronglyMeasurable)
      (Eventually.of_forall fun z => ae_of_all _ fun s => by
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (Q0 s z) _)]
        exact pow_le_one₀ (Q0 s z) (Q1 s z)) (integrable_const _) ?_
    filter_upwards [good] with s ⟨f, fm, fs, _, gf, _⟩
    refine Tendsto.pow ?_ k
    have e : ∀ z, Q s z = ∫ t, {t | f t < z}.indicator (fun _ => (1:ℝ)) t ∂τ := by
      intro z
      rw [Qf s f gf z, integral_indicator_const _ (show MeasurableSet {t | f t < z} from
        measurableSet_lt fm.measurable measurable_const), smul_eq_mul, mul_one]
    rw [e y, funext e]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
      (Eventually.of_forall fun z => (measurable_const.indicator
        (measurableSet_lt fm.measurable measurable_const)).aestronglyMeasurable)
      (Eventually.of_forall fun z => ae_of_all _ fun t => by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨le_trans (by norm_num) (indicator_apply_nonneg fun _ => zero_le_one),
          indicator_apply_le' (fun _ => le_rfl) (fun _ => zero_le_one)⟩)
      (integrable_const _) ?_
    have ne : ∀ᵐ t ∂τ, f t ≠ y := by
      have c : {t | t ∈ Ioo (0:ℝ) 1 ∧ f t = y}.Subsingleton := fun t ht t' ht' =>
        fs.injOn ht.1 ht'.1 (ht.2.trans ht'.2.symm)
      have z : ∀ᵐ t : ℝ, t ∉ {t | t ∈ Ioo (0:ℝ) 1 ∧ f t = y} :=
        measure_eq_zero_iff_ae_notMem.1 (c.measure_zero _)
      have z' : ∀ᵐ t ∂τ, t ∉ {t | t ∈ Ioo (0:ℝ) 1 ∧ f t = y} := by
        unfold τ; exact ae_restrict_of_ae z
      filter_upwards [z', τ_ae_mem] with t h1 h3 h4
      exact h1 ⟨h3, h4⟩
    filter_upwards [ne] with t ht
    refine tendsto_const_nhds.congr' ?_
    rcases lt_or_gt_of_ne ht with c | c
    · filter_upwards [Ioi_mem_nhds c] with z hz
      rw [indicator_of_mem (show t ∈ {t | f t < y} from c),
        indicator_of_mem (show t ∈ {t | f t < z} from hz)]
    · filter_upwards [Iio_mem_nhds c] with z (hz : z < f t)
      rw [indicator_of_notMem (show t ∉ {t | f t < y} from not_lt.2 c.le),
        indicator_of_notMem (show t ∉ {t | f t < z} from not_lt.2 hz.le)]
  have H0 : ∀ y, 0 ≤ H y := fun y => integral_nonneg fun s => pow_nonneg (Q0 s y) _
  have H1 : ∀ y, H y ≤ 1 := fun y =>
    (integral_mono (Qi y) (integrable_const (1:ℝ)) fun s => pow_le_one₀ (Q0 s y) (Q1 s y)).trans_eq
      (by simp)
  have HB : H B = 1 := by
    have e : ∀ᵐ s ∂σ, (Q s B)^k = 1 := by
      filter_upwards [gb] with s hs
      have : Q s B = 1 := by
        show τ.real {t | g s t < B} = 1
        have c : ({t | g s t < B} : Set ℝ) =ᵐ[τ] (univ : Set ℝ) :=
          eventuallyEq_set.2 (hs.mono fun t ht => iff_of_true ht.2 (mem_univ t))
        rw [measureReal_def, measure_congr c, measure_univ, ENNReal.toReal_one]
      rw [this, one_pow]
    show ∫ s, (Q s B)^k ∂σ = 1
    rw [integral_congr_ae e, integral_const, probReal_univ, one_smul]
  -- no regret against `β s`
  have nsr : ∀ᵐ t ∂τ, ∀ d, 0 ≤ d → d ≤ B → d < v t → (v t - d) * H d ≤ t^k * (v t - F t) := by
    have NR := noRegretC G σ ρ hk hv h 0
    filter_upwards [NR, Wt 0, τ_ae_mem, vpos hv,
      (show ∀ᵐ t ∂τ, 0 ≤ F t from by
        have : ∀ᵐ p ∂(τ.prod σ), a < g p.2 p.1 ∧ g p.2 p.1 < B :=
          Measure.measurePreserving_swap.quasiMeasurePreserving.ae gbp
        filter_upwards [Measure.ae_ae_of_ae_prod this] with t ht
        exact integral_nonneg_of_ae (ht.mono fun s hs => hv.a0.trans hs.1.le))]
      with t ht w tm v0 F0 d d0 dB dv
    have NRt := ht d d0 dB dv
    rw [HH, w.1, w.2, ← ENNReal.ofReal_mul v0.le,
      ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.2 dv.le) (H0 d))
        (mul_nonneg (pow_nonneg tm.1.le _) F0),
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg v0.le (pow_nonneg tm.1.le _))] at NRt
    linear_combination NRt
  -- integrals
  have bmono : StrictMonoOn (bet v k) (Ioc 0 1) := by
    intro x hx y hy xy
    have xI : x ∈ Ioo (0:ℝ) 1 := ⟨hx.1, xy.trans_le hy.2⟩
    rcases hy.2.eq_or_lt with e | h'
    · rw [e]; exact hv.bet_lt_one hk xI
    · exact hv.bet_mono hk xI ⟨hy.1, h'⟩ xy
  have blim : Tendsto (bet v k) (𝓝[>] 0) (𝓝 a) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv.lim ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
      exact hv.a_le_bet hk ht
    · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
      exact (hv.bet_lt hk ht).le
  set bb : ℝ → ℝ := fun t => if t = 0 then a else bet v k t with hbb
  have bbc : ContinuousOn bb (Icc 0 1) := by
    intro t ht
    rcases ht.1.eq_or_lt with t0 | t0
    · subst t0
      have e : bb 0 = a := if_pos rfl
      have l : Tendsto bb (𝓝[>] 0) (𝓝 a) :=
        blim.congr' (eventually_nhdsWithin_of_forall fun x (hx : 0 < x) => (if_neg hx.ne').symm)
      have : ContinuousWithinAt bb (Ici 0) 0 := by
        rw [← continuousWithinAt_Ioi_iff_Ici]
        unfold ContinuousWithinAt
        rw [e]; exact l
      exact this.mono Icc_subset_Ici_self
    · have c : ContinuousWithinAt (bet v k) (Icc 0 1) t := by
        refine (hv.bet_cont_Ioc hk t ⟨t0, ht.2⟩).mono_of_mem_nhdsWithin ?_
        refine mem_nhdsWithin.2 ⟨Ioi 0, isOpen_Ioi, t0, fun x hx => ⟨hx.1, hx.2.2⟩⟩
      refine c.congr_of_eventuallyEq ?_ (if_neg t0.ne')
      exact mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds t0) |> fun m => by
        filter_upwards [m] with x (hx : 0 < x)
        exact if_neg hx.ne'
  have ggI : IntegrableOn (JC.gg' v k) (Ioo 0 1) := by
    have d : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivWithinAt bb (JC.gg' v k x) (Ioi x) x := by
      intro x hx
      refine (hv.bet_deriv_right hk hx).congr_of_eventuallyEq ?_ (if_neg hx.1.ne')
      filter_upwards [self_mem_nhdsWithin] with y (hy : x < y)
      exact if_neg (hx.1.trans hy).ne'
    have nn : ∀ x ∈ Ioo (0:ℝ) 1, 0 ≤ JC.gg' v k x := fun x hx =>
      mul_nonneg (div_nonneg k0.le hx.1.le) (sub_nonneg.2 (hv.bet_lt hk hx).le)
    have := intervalIntegral.integrableOn_deriv_right_of_nonneg bbc d nn
    exact this.mono_set Ioo_subset_Ioc_self
  have path : ∀ M ∈ Ioo a B, ∫ t in Ioo 0 1, {t | M < bet v k t}.indicator (JC.gg' v k) t
      = B - M := by
    intro M hM
    obtain ⟨s, sI, bs⟩ := hv.bet_surj hk hM.1 hM.2
    have e : ∫ t in Ioo 0 1, {t | M < bet v k t}.indicator (JC.gg' v k) t
        = ∫ t in Ioo 0 1, (Ioi s).indicator (JC.gg' v k) t := by
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
      have iff : M < bet v k t ↔ s < t := by
        rw [← bs]; exact bmono.lt_iff_lt ⟨sI.1, sI.2.le⟩ ⟨ht.1, ht.2.le⟩
      by_cases c : s < t
      · rw [indicator_of_mem (show t ∈ {t | M < bet v k t} from iff.2 c),
          indicator_of_mem (show t ∈ Ioi s from c)]
      · rw [indicator_of_notMem (show t ∉ {t | M < bet v k t} from mt iff.1 c),
          indicator_of_notMem (show t ∉ Ioi s from c)]
    have s' : Ioo 0 1 ∩ Ioi s = Ioo s 1 := by
      ext t
      simp only [mem_inter_iff, mem_Ioo, mem_Ioi]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨sI.1.trans h.1, h.2⟩, h.1⟩⟩
    rw [e, setIntegral_indicator measurableSet_Ioi, s', ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le sI.2.le, hv.bet_ftc hk sI.1 sI.2.le le_rfl, bs]
  obtain ⟨n, kn⟩ : ∃ n, k = n+1 := ⟨k-1, by omega⟩
  have bbm : Measurable ((Ioo (0:ℝ) 1).indicator (bet v k)) := hv.bet_meas_on hk
  -- `∫ β' H(β) = B - ∫ k t^(k-1) F`
  have lhs : ∀ᵐ s ∂σ, ∫ t in Ioo 0 1, JC.gg' v k t * (Q s (bet v k t))^k
      = B - ∫ t in Ioo 0 1, (k:ℝ) * t^(k-1) * g s t := by
    filter_upwards [good] with s ⟨f, fm, fs, o, gf, _⟩
    set P := Measure.pi fun _ : Fin (n+1) => τ with hP
    have tmI : ∀ᵐ x ∂P, JC.tmax x ∈ Ioo (0:ℝ) 1 :=
      (Ty_ae (k := n)).mono fun x hx => tmax_mem hx
    have Qk : ∀ y, (Q s y)^k = P.real {x | f (JC.tmax x) < y} := by
      intro y
      rw [Qf s f gf y, ← max_others hk fm y]
      subst kn
      congr 1
      ext x
      simp only [mem_setOf_eq]
      obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin (n+1))) x
      constructor
      · intro c; unfold JC.tmax; rw [hj]; exact c j
      · intro c i; exact lt_of_le_of_lt (fm (le_tmax x i)) c
    have fT : Measurable (fun x : Fin (n+1) → ℝ => f (JC.tmax x)) := fm.measurable.comp JC.tmax_meas
    have A : MeasurableSet {w : ℝ × (Fin (n+1) → ℝ) |
        f (JC.tmax w.2) < (Ioo (0:ℝ) 1).indicator (bet v k) w.1} :=
      measurableSet_lt (fT.comp measurable_snd) (bbm.comp measurable_fst)
    have I : Integrable (fun w : ℝ × (Fin (n+1) → ℝ) =>
        {w : ℝ × (Fin (n+1) → ℝ) | f (JC.tmax w.2) < (Ioo (0:ℝ) 1).indicator (bet v k) w.1}.indicator
          (fun w => JC.gg' v k w.1) w) ((volume.restrict (Ioo (0:ℝ) 1)).prod P) :=
      (ggI.comp_fst P).indicator A
    have I' : Integrable (Function.uncurry fun (t : ℝ) (x : Fin (n+1) → ℝ) =>
        {t | f (JC.tmax x) < bet v k t}.indicator (JC.gg' v k) t)
        ((volume.restrict (Ioo (0:ℝ) 1)).prod P) := by
      refine I.congr ?_
      have : ∀ᵐ w ∂((volume.restrict (Ioo (0:ℝ) 1)).prod P), w.1 ∈ Ioo (0:ℝ) 1 :=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
      filter_upwards [this] with w hw
      show _ = {t | f (JC.tmax w.2) < bet v k t}.indicator (JC.gg' v k) w.1
      simp only [indicator_apply, mem_setOf_eq, hw, if_true]
    have e1 : ∫ t in Ioo 0 1, JC.gg' v k t * (Q s (bet v k t))^k
        = ∫ x, (∫ t in Ioo 0 1, {t | f (JC.tmax x) < bet v k t}.indicator (JC.gg' v k) t) ∂P := by
      rw [← integral_integral_swap I']
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
      have m : MeasurableSet {x : Fin (n+1) → ℝ | f (JC.tmax x) < bet v k t} :=
        measurableSet_lt fT measurable_const
      have e : ∀ x : Fin (n+1) → ℝ,
          {t | f (JC.tmax x) < bet v k t}.indicator (JC.gg' v k) t
          = {x : Fin (n+1) → ℝ | f (JC.tmax x) < bet v k t}.indicator
            (fun _ => JC.gg' v k t) x := by
        intro x
        by_cases c : f (JC.tmax x) < bet v k t
        · rw [indicator_of_mem (show t ∈ {t | f (JC.tmax x) < bet v k t} from c),
            indicator_of_mem (show x ∈ {x : Fin (n+1) → ℝ | f (JC.tmax x) < bet v k t} from c)]
        · rw [indicator_of_notMem (show t ∉ {t | f (JC.tmax x) < bet v k t} from c),
            indicator_of_notMem
              (show x ∉ {x : Fin (n+1) → ℝ | f (JC.tmax x) < bet v k t} from c)]
      show JC.gg' v k t * (Q s (bet v k t))^k = _
      rw [integral_congr_ae (ae_of_all _ e), integral_indicator_const _ m, smul_eq_mul, mul_comm,
        Qk]
    have e2 : ∫ x, (∫ t in Ioo 0 1, {t | f (JC.tmax x) < bet v k t}.indicator (JC.gg' v k) t) ∂P
        = ∫ x, (B - f (JC.tmax x)) ∂P := by
      refine integral_congr_ae (tmI.mono fun x hx => ?_)
      exact path _ (o _ hx)
    have fi : Integrable (fun x => f (JC.tmax x)) P := by
      refine Integrable.of_bound fT.aestronglyMeasurable B (tmI.mono fun x hx => ?_)
      have := o _ hx
      rw [Real.norm_eq_abs, abs_of_nonneg (hv.a0.trans this.1.le)]; exact this.2.le
    rw [e1, e2, integral_sub (integrable_const _) fi, integral_const, probReal_univ, one_smul,
      tmax_law n fm.measurable]
    congr 1
    show ∫ t, ((n:ℝ)+1) * t^n * f t ∂τ = ∫ t in Ioo 0 1, (k:ℝ) * t^(k-1) * g s t
    refine integral_congr_ae ?_
    filter_upwards [gf] with t ht
    rw [ht, kn, Nat.add_sub_cancel]
    push_cast; ring
  set Gf : ℝ → ℝ := fun t => H (bet v k t) with hGf
  have vi : IntegrableOn (fun t => t^(k-1) * v t) (Ioo (0:ℝ) 1) := hv.intg ⟨one_pos, le_rfl⟩ _
  have tg : Integrable (fun p : ℝ × S => (k:ℝ) * p.1^(k-1) * g p.2 p.1)
      ((volume.restrict (Ioo (0:ℝ) 1)).prod σ) := by
    have m : Measurable (fun p : ℝ × S => (k:ℝ) * p.1^(k-1) * g p.2 p.1) :=
      (measurable_const.mul (measurable_fst.pow_const _)).mul (gm.comp measurable_swap)
    refine Integrable.of_bound m.aestronglyMeasurable (k * B) ?_
    have gb' : ∀ᵐ p ∂(τ.prod σ), a < g p.2 p.1 ∧ g p.2 p.1 < B :=
      Measure.measurePreserving_swap.quasiMeasurePreserving.ae gbp
    have t1 : ∀ᵐ p ∂(τ.prod σ), p.1 ∈ Ioo (0:ℝ) 1 :=
      Measure.quasiMeasurePreserving_fst.ae τ_ae_mem
    show ∀ᵐ p ∂(τ.prod σ), _
    filter_upwards [gb', t1] with p h1 h3
    have g0 : 0 ≤ g p.2 p.1 := hv.a0.trans h1.1.le
    have t0 := pow_nonneg h3.1.le (k-1)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg k0.le t0) g0)]
    exact mul_le_mul (mul_le_of_le_one_right k0.le (pow_le_one₀ h3.1.le h3.2.le)) h1.2.le g0 k0.le
  have Fint : IntegrableOn (fun t => (k:ℝ) * t^(k-1) * F t) (Ioo (0:ℝ) 1) := by
    refine (tg.integral_prod_left).congr (ae_of_all _ fun t => ?_)
    show ∫ s, (k:ℝ) * t^(k-1) * g s t ∂σ = (k:ℝ) * t^(k-1) * F t
    exact integral_const_mul _ _
  have GfI : IntegrableOn (fun t => JC.gg' v k t * Gf t) (Ioo (0:ℝ) 1) := by
    have m : AEStronglyMeasurable Gf (volume.restrict (Ioo (0:ℝ) 1)) := by
      refine (Hcont.measurable.comp bbm).aestronglyMeasurable.congr
        ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => ?_)
      show H ((Ioo (0:ℝ) 1).indicator (bet v k) t) = H (bet v k t)
      rw [indicator_of_mem ht]
    refine Integrable.mono' ggI (ggI.aestronglyMeasurable.mul m)
      ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => ?_)
    have g0 : 0 ≤ JC.gg' v k t :=
      mul_nonneg (div_nonneg k0.le ht.1.le) (sub_nonneg.2 (hv.bet_lt hk ht).le)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg g0 (H0 _))]
    exact mul_le_of_le_one_right g0 (H1 _)
  have Lint : ∫ t in Ioo 0 1, JC.gg' v k t * Gf t = B - ∫ t in Ioo 0 1, (k:ℝ) * t^(k-1) * F t := by
    have prodI : Integrable (fun p : ℝ × S => JC.gg' v k p.1 * (Q p.2 (bet v k p.1))^k)
        ((volume.restrict (Ioo (0:ℝ) 1)).prod σ) := by
      have mQ : Measurable (fun p : ℝ × S =>
          (Q p.2 ((Ioo (0:ℝ) 1).indicator (bet v k) p.1))^k) := by
        have m : MeasurableSet {w : (ℝ × S) × ℝ |
            g w.1.2 w.2 < (Ioo (0:ℝ) 1).indicator (bet v k) w.1.1} :=
          measurableSet_lt (gm.comp (measurable_fst.snd.prodMk measurable_snd))
            (bbm.comp measurable_fst.fst)
        exact ((measurable_measure_prodMk_left (ν := τ) m).ennreal_toReal).pow_const k
      refine Integrable.mono' (g := fun p => JC.gg' v k p.1) (ggI.comp_fst σ) ?_ ?_
      · refine (ggI.aestronglyMeasurable.comp_fst).mul (mQ.aestronglyMeasurable.congr ?_)
        have : ∀ᵐ p ∂((volume.restrict (Ioo (0:ℝ) 1)).prod σ), p.1 ∈ Ioo (0:ℝ) 1 :=
          Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
        filter_upwards [this] with p hp
        rw [indicator_of_mem hp]
      · have : ∀ᵐ p ∂((volume.restrict (Ioo (0:ℝ) 1)).prod σ), p.1 ∈ Ioo (0:ℝ) 1 :=
          Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
        filter_upwards [this] with p hp
        have g0 : 0 ≤ JC.gg' v k p.1 :=
          mul_nonneg (div_nonneg k0.le hp.1.le) (sub_nonneg.2 (hv.bet_lt hk hp).le)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg g0 (pow_nonneg (Q0 _ _) _))]
        exact mul_le_of_le_one_right g0 (pow_le_one₀ (Q0 _ _) (Q1 _ _))
    have e1 : ∫ t in Ioo 0 1, JC.gg' v k t * Gf t
        = ∫ t in Ioo 0 1, ∫ s, JC.gg' v k t * (Q s (bet v k t))^k ∂σ :=
      setIntegral_congr_fun measurableSet_Ioo fun t _ => (integral_const_mul _ _).symm
    have e3 : ∫ t in Ioo 0 1, (k:ℝ) * t^(k-1) * F t
        = ∫ s, (∫ t in Ioo 0 1, (k:ℝ) * t^(k-1) * g s t) ∂σ := by
      rw [← integral_integral_swap (f := fun t s => (k:ℝ) * t^(k-1) * g s t) tg]
      exact setIntegral_congr_fun measurableSet_Ioo fun t _ => (integral_const_mul _ _).symm
    rw [e1, integral_integral_swap (f := fun t s => JC.gg' v k t * (Q s (bet v k t))^k) prodI,
      integral_congr_ae lhs, e3, integral_sub (integrable_const _) tg.integral_prod_right,
      integral_const, probReal_univ, one_smul]
  -- the payoff equals its lower bound
  have key : ∀ᵐ t ∂τ, t^k * (v t - F t) = (v t - bet v k t) * Gf t := by
    have i1 : IntegrableOn (fun t => (k:ℝ) * (t^(k-1) * v t)) (Ioo (0:ℝ) 1) := vi.const_mul _
    have i2 : IntegrableOn (fun t => (k:ℝ) * (t^(k-1) * v t) - (k:ℝ) * t^(k-1) * F t)
        (Ioo (0:ℝ) 1) := i1.sub Fint
    set D : ℝ → ℝ := fun t => ((k:ℝ) * (t^(k-1) * v t) - (k:ℝ) * t^(k-1) * F t)
      - JC.gg' v k t * Gf t with hD
    have Di : IntegrableOn D (Ioo (0:ℝ) 1) := i2.sub GfI
    have Dz : ∫ t in Ioo 0 1, D t = 0 := by
      have Be : (k:ℝ) * ∫ t in Ioo (0:ℝ) 1, t^(k-1) * v t = B := by
        rw [hB]; unfold bet; rw [one_pow, div_one]
      rw [hD, integral_sub i2 GfI, integral_sub i1 Fint, integral_const_mul, Lint, Be]
      ring
    have De : ∀ t ∈ Ioo (0:ℝ) 1, D t = k/t * (t^k * (v t - F t) - (v t - bet v k t) * Gf t) := by
      intro t ht
      have p : t^k = t^(k-1) * t := by rw [← pow_succ, Nat.sub_add_cancel hk]
      have t0 := ht.1.ne'
      simp only [hD, JC.gg']
      rw [p]; field_simp
    have nn : ∀ᵐ t ∂(volume.restrict (Ioo (0:ℝ) 1)), 0 ≤ D t := by
      have nsr' : ∀ᵐ t ∂(volume.restrict (Ioo (0:ℝ) 1)), ∀ d, 0 ≤ d → d ≤ B → d < v t →
          (v t - d) * H d ≤ t^k * (v t - F t) := nsr
      filter_upwards [nsr', ae_restrict_mem measurableSet_Ioo] with t ht tm
      have b0 : 0 ≤ bet v k t := hv.a0.trans (hv.a_le_bet hk tm)
      have := ht (bet v k t) b0 (hv.bet_lt_one hk tm).le (hv.bet_lt hk tm)
      rw [De t tm]
      exact mul_nonneg (div_nonneg k0.le tm.1.le) (sub_nonneg.2 this)
    have z := (integral_eq_zero_iff_of_nonneg_ae nn Di).1 Dz
    show ∀ᵐ t ∂(volume.restrict (Ioo (0:ℝ) 1)), _
    filter_upwards [z, ae_restrict_mem measurableSet_Ioo] with t ht tm
    rw [De t tm] at ht
    rcases mul_eq_zero.1 ht with c | c
    · exact absurd c (div_pos k0 tm.1).ne'
    · exact sub_eq_zero.1 c
  -- `G t = t^k`
  have Gmono : MonotoneOn Gf (Ioc 0 1) := fun x hx y hy xy =>
    Hmono (bmono.monotoneOn hx hy xy)
  have Gc : ContinuousOn Gf (Ioc 0 1) := Hcont.comp_continuousOn (hv.bet_cont_Ioc hk)
  have dense : ∀ {P : ℝ → Prop}, (∀ᵐ t ∂τ, P t) → ∀ t ∈ Ioo (0:ℝ) 1, ∀ u, t < u →
      ∃ x ∈ Ioo t (min u 1), P x := by
    intro P hP t ht u tu
    have lt : t < min u 1 := lt_min tu ht.2
    have sub : Ioo t (min u 1) ⊆ Ioo (0:ℝ) 1 := Ioo_subset_Ioo ht.1.le (min_le_right _ _)
    have ne : (volume.restrict (Ioo t (min u 1))) univ ≠ 0 := by
      rw [Measure.restrict_apply_univ, Real.volume_Ioo]
      exact (ENNReal.ofReal_pos.2 (sub_pos.2 lt)).ne'
    have both : ∀ᵐ x ∂(volume.restrict (Ioo t (min u 1))), x ∈ Ioo t (min u 1) ∧ P x := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset sub hP,
        ae_restrict_mem measurableSet_Ioo] with x h1 h3
      exact ⟨h3, h1⟩
    obtain ⟨x, _, hx⟩ := mem_of_pos ne both
    exact ⟨x, hx.1, hx.2⟩
  have ineq : ∀ s ∈ Ioo (0:ℝ) 1, ∀ t ∈ Ioo (0:ℝ) 1,
      (v t - bet v k s) * Gf s ≤ (v t - bet v k t) * Gf t := by
    intro s hs t ht
    have ae' : ∀ᵐ x ∂τ, (v x - bet v k s) * Gf s ≤ (v x - bet v k x) * Gf x := by
      filter_upwards [nsr, key, τ_ae_mem] with x h1 h3 xm
      rw [← h3]
      by_cases c : bet v k s < v x
      · exact h1 _ (hv.a0.trans (hv.a_le_bet hk hs)) (hv.bet_lt_one hk hs).le c
      · have b0 : 0 ≤ bet v k x := hv.a0.trans (hv.a_le_bet hk xm)
        have l := h1 (bet v k x) b0 (hv.bet_lt_one hk xm).le (hv.bet_lt hk xm)
        refine (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (not_lt.1 c)) (H0 _)).trans ?_
        exact (mul_nonneg (sub_nonneg.2 (hv.bet_lt hk xm).le) (H0 _)).trans l
    have : ∀ n : ℕ, ∃ x ∈ Ioo t (min (t + 1/((n:ℝ)+1)) 1),
        (v x - bet v k s) * Gf s ≤ (v x - bet v k x) * Gf x := fun n =>
      dense ae' t ht _ (by
        have : (0:ℝ) < 1/((n:ℝ)+1) := by positivity
        linarith)
    choose x xI xP using this
    have xl : Tendsto x atTop (𝓝[Ioi t] t) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall fun n => (xI n).1)
      have l : Tendsto (fun n : ℕ => t + 1/((n:ℝ)+1)) atTop (𝓝 t) := by
        simpa using (tendsto_const_nhds (x := t)).add tendsto_one_div_add_atTop_nhds_zero_nat
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds l
        (fun n => (xI n).1.le) (fun n => (xI n).2.le.trans (min_le_left _ _))
    have vx : Tendsto (fun n => v (x n)) atTop (𝓝 (v t)) :=
      ((hv.rc t ht).mono Ioi_subset_Ici_self).tendsto.comp xl
    have xt : Tendsto x atTop (𝓝 t) := xl.mono_right nhdsWithin_le_nhds
    have nb : Ioc (0:ℝ) 1 ∈ 𝓝 t := mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Ioc_self
    have bx : Tendsto (fun n => bet v k (x n)) atTop (𝓝 (bet v k t)) :=
      ((hv.bet_cont_Ioc hk).continuousAt nb).tendsto.comp xt
    have Gx : Tendsto (fun n => Gf (x n)) atTop (𝓝 (Gf t)) := (Gc.continuousAt nb).tendsto.comp xt
    exact le_of_tendsto_of_tendsto' ((vx.sub_const _).mul_const _) ((vx.sub bx).mul Gx) xP
  have G0 : ∀ t, 0 ≤ Gf t := fun t => H0 _
  have G1 : ∀ t, Gf t ≤ 1 := fun t => H1 _
  have Gpow : ∀ t ∈ Ioo (0:ℝ) 1, Gf t = t^k := by
    have const : ∀ d x y : ℝ, 0 < d → d ≤ x → x ≤ y → y ≤ 1 - d →
        Gf y * (y^k)⁻¹ = Gf x * (x^k)⁻¹ := by
      intro d x y d0 dx xy yd
      have I01 : ∀ t ∈ Icc d (1-d), t ∈ Ioo (0:ℝ) 1 := fun t ht =>
        ⟨d0.trans_le ht.1, lt_of_le_of_lt ht.2 (by linarith)⟩
      have dI : d ∈ Ioo (0:ℝ) 1 := I01 d ⟨le_rfl, dx.trans (xy.trans yd)⟩
      have d1 : (1-d) ∈ Ioo (0:ℝ) 1 := I01 (1-d) ⟨dx.trans (xy.trans yd), le_rfl⟩
      set m0 : ℝ := d^k * (v d - bet v k d) with hm0
      have m00 : 0 < m0 := mul_pos (pow_pos d0 _) (sub_pos.2 (hv.bet_lt hk dI))
      -- `t^k (v - β)` is nondecreasing
      have R : ∀ s ∈ Ioo (0:ℝ) 1, ∀ t ∈ Ioo (0:ℝ) 1, s ≤ t →
          s^k * (v s - bet v k s) ≤ t^k * (v t - bet v k t) := by
        intro s hs t ht st
        have e : ∀ u ∈ Ioo (0:ℝ) 1, u^k * bet v k u = k * ∫ r in (0:ℝ)..u, r^(k-1) * v r := by
          intro u hu
          unfold bet
          rw [intervalIntegral.integral_of_le hu.1.le, integral_Ioc_eq_integral_Ioo]
          have := (pow_pos hu.1 k).ne'
          field_simp
        have ii : ∀ u ∈ Ioo (0:ℝ) 1, IntervalIntegrable (fun r => r^(k-1) * v r) volume 0 u :=
          fun u hu => (intervalIntegrable_iff_integrableOn_Ioo_of_le hu.1.le).2
            (hv.intg ⟨hu.1, hu.2.le⟩ _)
        have ist : IntervalIntegrable (fun r => r^(k-1) * v r) volume s t :=
          (ii s hs).symm.trans (ii t ht)
        have up : (∫ r in s..t, r^(k-1) * v r) ≤ ∫ r in s..t, r^(k-1) * v t := by
          refine intervalIntegral.integral_mono_on_of_le_Ioo st ist
            (((continuous_pow _).mul continuous_const).intervalIntegrable _ _) fun r hr => ?_
          exact mul_le_mul_of_nonneg_left (hv.mono.monotoneOn ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩ ht
            hr.2.le) (pow_nonneg (hs.1.trans hr.1).le _)
        have val : ∫ r in s..t, r^(k-1) * v t = (t^k - s^k)/k * v t := by
          rw [intervalIntegral.integral_mul_const, integral_pow, Nat.sub_add_cancel hk]
          have : ((k-1 : ℕ):ℝ) + 1 = k := by rw [Nat.cast_sub hk]; push_cast; ring
          rw [this]
        rw [val] at up
        have split := intervalIntegral.integral_add_adjacent_intervals (ii s hs) ist
        have up' := mul_le_mul_of_nonneg_left up k0.le
        have c : (k:ℝ) * ((t^k - s^k)/k * v t) = (t^k - s^k) * v t := by field_simp
        rw [c] at up'
        have E1 := e s hs
        have E2 := e t ht
        rw [← split, mul_add, ← E1] at E2
        have vv := mul_le_mul_of_nonneg_left (hv.mono.monotoneOn hs ht st) (pow_nonneg hs.1.le k)
        nlinarith
      have low : ∀ t ∈ Icc d (1-d), m0 ≤ v t - bet v k t := by
        intro t ht
        have tI := I01 t ht
        have := R d dI t tI ht.1
        refine this.trans (mul_le_of_le_one_left (sub_nonneg.2 (hv.bet_lt hk tI).le)
          (pow_le_one₀ tI.1.le tI.2.le))
      set C : ℝ := k / d * v (1-d) / m0 with hC
      have v0 : 0 ≤ v (1-d) := hv.a0.trans (hv.a_lt d1).le
      have C0 : 0 ≤ C := div_nonneg (mul_nonneg (div_nonneg k0.le d0.le) v0) m00.le
      have blip : ∀ s ∈ Icc d (1-d), ∀ t ∈ Icc d (1-d), s ≤ t →
          bet v k t - bet v k s ≤ k/d * v (1-d) * (t - s) := by
        intro s hs t ht st
        have sI := I01 s hs
        have tI := I01 t ht
        rw [← hv.bet_ftc hk sI.1 st tI.2.le]
        refine (intervalIntegral.integral_mono_on_of_le_Ioo st (hv.gg_ii hk sI.1 st tI.2.le)
          intervalIntegrable_const (g := fun _ => k/d * v (1-d)) fun u hu => ?_).trans_eq ?_
        · have uI : u ∈ Icc d (1-d) := ⟨hs.1.trans hu.1.le, hu.2.le.trans ht.2⟩
          have u01 := I01 u uI
          have g1 : v u - bet v k u ≤ v (1-d) := by
            have := hv.mono.monotoneOn u01 d1 uI.2
            have b0 : 0 ≤ bet v k u := hv.a0.trans (hv.a_le_bet hk u01)
            linarith
          exact mul_le_mul (div_le_div_of_nonneg_left k0.le d0 uI.1) g1
            (sub_nonneg.2 (hv.bet_lt hk u01).le) (div_nonneg k0.le d0.le)
        · rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      have lip : LipschitzOnWith (Real.toNNReal C) Gf (Icc d (1-d)) := by
        have one : ∀ s ∈ Icc d (1-d), ∀ t ∈ Icc d (1-d), s ≤ t →
            |Gf t - Gf s| ≤ C * (t - s) := by
          intro s hs t ht st
          have sI := I01 s hs
          have tI := I01 t ht
          have mono := Gmono ⟨sI.1, sI.2.le⟩ ⟨tI.1, tI.2.le⟩ st
          rw [abs_of_nonneg (sub_nonneg.2 mono)]
          have l := ineq t tI s sI
          have m1 := low s hs
          have bst := bmono.monotoneOn ⟨sI.1, sI.2.le⟩ ⟨tI.1, tI.2.le⟩ st
          have h1 : m0 * (Gf t - Gf s) ≤ bet v k t - bet v k s := by
            have h2 : (v s - bet v k s) * (Gf t - Gf s) ≤ (bet v k t - bet v k s) * Gf t := by
              nlinarith
            exact (mul_le_mul_of_nonneg_right m1 (sub_nonneg.2 mono)).trans
              (h2.trans (mul_le_of_le_one_right (sub_nonneg.2 bst) (G1 t)))
          rw [hC, div_mul_eq_mul_div, le_div_iff₀ m00, mul_comm]
          exact h1.trans (blip s hs t ht st)
        refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
        rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ C0]
        rcases le_total s t with c | c
        · rw [abs_sub_comm, abs_sub_comm s, abs_of_nonneg (sub_nonneg.2 c)]
          exact one s hs t ht c
        · rw [abs_of_nonneg (sub_nonneg.2 c)]
          exact one t ht s hs c
      have sub : uIcc x y ⊆ Icc d (1-d) := by
        rw [uIcc_of_le xy]; exact Icc_subset_Icc dx yd
      have lipG := lip.mono sub
      have lipP : LipschitzOnWith (Real.toNNReal (k / (d^k)^2)) (fun t : ℝ => (t^k)⁻¹)
          (uIcc x y) := by
        refine LipschitzOnWith.mono ?_ sub
        refine (convex_Icc d (1-d)).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
          (f' := fun t => -((k:ℝ) * t^(k-1)) / (t^k)^2) (fun t ht => ?_) (fun t ht => ?_)
        · exact ((hasDerivAt_pow k t).fun_inv (pow_ne_zero _ (I01 t ht).1.ne')).hasDerivWithinAt
        · have tI := I01 t ht
          rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ (by positivity),
            Real.norm_eq_abs, abs_div, abs_neg,
            abs_of_nonneg (mul_nonneg k0.le (pow_nonneg tI.1.le _)),
            abs_of_nonneg (sq_nonneg _)]
          have dt : d^k ≤ t^k := pow_le_pow_left₀ d0.le ht.1 _
          exact div_le_div₀ k0.le
            (mul_le_of_le_one_right k0.le (pow_le_one₀ tI.1.le tI.2.le))
            (pow_pos (pow_pos d0 _) 2) (pow_le_pow_left₀ (pow_nonneg d0.le _) dt 2)
      have ac : AbsolutelyContinuousOnInterval (fun t => Gf t * (t^k)⁻¹) x y :=
        lipG.absolutelyContinuousOnInterval.fun_mul lipP.absolutelyContinuousOnInterval
      have der : ∀ᵐ t, t ∈ uIoc x y → deriv (fun t => Gf t * (t^k)⁻¹) t = 0 := by
        have dG : ∀ᵐ t, t ∈ Icc d (1-d) → DifferentiableWithinAt ℝ Gf (Icc d (1-d)) t :=
          lip.ae_differentiableWithinAt_of_mem
        have ne : ∀ᵐ t : ℝ, t ≠ d ∧ t ≠ 1-d := by
          have h1 : ∀ᵐ t : ℝ, t ≠ d := by simp [ae_iff, measure_singleton]
          have h3 : ∀ᵐ t : ℝ, t ≠ 1-d := by simp [ae_iff, measure_singleton]
          filter_upwards [h1, h3] with t p q
          exact ⟨p, q⟩
        filter_upwards [dG, ne] with t ht tne tu
        rw [uIoc_of_le xy] at tu
        have tc : t ∈ Icc d (1-d) := ⟨dx.trans tu.1.le, tu.2.trans yd⟩
        have tin : t ∈ Ioo d (1-d) :=
          ⟨lt_of_le_of_ne tc.1 tne.1.symm, lt_of_le_of_ne tc.2 tne.2⟩
        have tI := I01 t tc
        have Gd : DifferentiableAt ℝ Gf t :=
          (ht tc).differentiableAt (Icc_mem_nhds tin.1 tin.2)
        set D := deriv Gf t with hD'
        have HD : HasDerivAt Gf D t := Gd.hasDerivAt
        -- right derivatives
        have bd := hv.bet_deriv_right hk tI
        have s1 : Tendsto (slope (bet v k) t) (𝓝[>] t) (𝓝 (k/t * (v t - bet v k t))) :=
          (hasDerivWithinAt_iff_tendsto_slope' (by simp)).1 bd
        have s2 : Tendsto (slope Gf t) (𝓝[>] t) (𝓝 D) :=
          (hasDerivWithinAt_iff_tendsto_slope' (by simp)).1 HD.hasDerivWithinAt
        have vc : Tendsto v (𝓝[>] t) (𝓝 (v t)) :=
          ((hv.rc t tI).mono Ioi_subset_Ici_self).tendsto
        have nb : Ioc (0:ℝ) 1 ∈ 𝓝 t := mem_of_superset (Ioo_mem_nhds tI.1 tI.2) Ioo_subset_Ioc_self
        have bc : Tendsto (bet v k) (𝓝[>] t) (𝓝 (bet v k t)) :=
          ((hv.bet_cont_Ioc hk).continuousAt nb).tendsto.mono_left nhdsWithin_le_nhds
        have Gcn : Tendsto Gf (𝓝[>] t) (𝓝 (Gf t)) :=
          (Gc.continuousAt nb).tendsto.mono_left nhdsWithin_le_nhds
        have near : ∀ᶠ u in 𝓝[>] t, u ∈ Ioo (0:ℝ) 1 ∧ t < u := by
          filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds tI.1 tI.2),
            self_mem_nhdsWithin] with u h1 h3
          exact ⟨h1, h3⟩
        have lo : Gf t * (k/t * (v t - bet v k t)) ≤ (v t - bet v k t) * D := by
          refine le_of_tendsto_of_tendsto (tendsto_const_nhds.mul s1) ((vc.sub bc).mul s2) ?_
          filter_upwards [near] with u hu
          have l := ineq t tI u hu.1
          have h' : Gf t * (bet v k u - bet v k t) ≤ (v u - bet v k u) * (Gf u - Gf t) := by
            nlinarith
          have p : 0 < u - t := sub_pos.2 hu.2
          rw [slope_def_field, slope_def_field, ← mul_div_assoc, ← mul_div_assoc]
          exact div_le_div_of_nonneg_right h' p.le
        have hi : (v t - bet v k t) * D ≤ Gf t * (k/t * (v t - bet v k t)) := by
          refine le_of_tendsto_of_tendsto ((tendsto_const_nhds.sub bc).mul s2)
            (tendsto_const_nhds.mul s1) ?_
          filter_upwards [near] with u hu
          have l := ineq u hu.1 t tI
          have h' : (v t - bet v k u) * (Gf u - Gf t) ≤ Gf t * (bet v k u - bet v k t) := by
            nlinarith
          have p : 0 < u - t := sub_pos.2 hu.2
          rw [slope_def_field, slope_def_field, ← mul_div_assoc, ← mul_div_assoc]
          exact div_le_div_of_nonneg_right h' p.le
        have vb : 0 < v t - bet v k t := sub_pos.2 (hv.bet_lt hk tI)
        have De : D = Gf t * (k/t) := by
          have e : (v t - bet v k t) * D = (v t - bet v k t) * (Gf t * (k/t)) := by
            have := le_antisymm hi lo
            rw [this]; ring
          exact mul_left_cancel₀ vb.ne' e
        have d2 := HD.fun_mul ((hasDerivAt_pow k t).fun_inv (pow_ne_zero _ tI.1.ne'))
        rw [d2.deriv, De]
        have p : t^k = t^(k-1) * t := by rw [← pow_succ, Nat.sub_add_cancel hk]
        have t0 := tI.1.ne'
        have t1 := (pow_pos tI.1 (k-1)).ne'
        rw [p]; field_simp; ring
      have F' := ac.integral_deriv_eq_sub
      have z : ∫ t in x..y, deriv (fun t => Gf t * (t^k)⁻¹) t = 0 :=
        intervalIntegral.integral_zero_ae der
      rw [z] at F'
      linarith
    intro t ht
    have eq : ∀ u ∈ Ioo t 1, Gf u * (u^k)⁻¹ = Gf t * (t^k)⁻¹ := by
      intro u hu
      have d0 : 0 < min t (1-u) := lt_min ht.1 (sub_pos.2 hu.2)
      exact const _ t u d0 (min_le_left _ _) hu.1.le (by
        have := min_le_right t (1-u); linarith)
    have G11 : Gf 1 = 1 := HB
    have lim : Tendsto (fun u => Gf u * (u^k)⁻¹) (𝓝[<] 1) (𝓝 1) := by
      have c : Tendsto Gf (𝓝[<] 1) (𝓝 (Gf 1)) := by
        have w := Gc 1 ⟨one_pos, le_rfl⟩
        have w' := w.mono (show Ioo (0:ℝ) 1 ⊆ Ioc 0 1 from Ioo_subset_Ioc_self)
        rwa [ContinuousWithinAt, nhdsWithin_Ioo_eq_nhdsLT one_pos] at w'
      have p : Tendsto (fun u : ℝ => (u^k)⁻¹) (𝓝[<] 1) (𝓝 (((1:ℝ)^k)⁻¹)) :=
        (((continuous_pow k).tendsto 1).inv₀ (by simp)).mono_left nhdsWithin_le_nhds
      have := c.mul p
      rwa [G11, one_pow, inv_one, mul_one] at this
    have lim' : Tendsto (fun u => Gf u * (u^k)⁻¹) (𝓝[<] 1) (𝓝 (Gf t * (t^k)⁻¹)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT ht.2] with u hu
      exact (eq u hu).symm
    have one := tendsto_nhds_unique lim' lim
    have tk := (pow_pos ht.1 k).ne'
    field_simp at one
    exact one
  have Fb : ∀ᵐ t ∂τ, F t = bet v k t := by
    filter_upwards [key, τ_ae_mem] with t ht tm
    rw [Gpow t tm] at ht
    have tk := pow_pos tm.1 k
    have : t^k * (v t - F t) = t^k * (v t - bet v k t) := by rw [ht]; ring
    have := mul_left_cancel₀ tk.ne' this
    linarith
  -- variance over `s` is zero
  have final : ∀ᵐ p ∂(σ.prod τ), g p.1 p.2 = bet v k p.2 := by
    set P := Measure.pi fun _ : Fin (n+1) => τ with hP
    set bm : ℝ → ℝ := (Ioo (0:ℝ) 1).indicator (bet v k) with hbm
    set X : S × (Fin (n+1) → ℝ) → ℝ := fun w => g w.1 (JC.tmax w.2) with hX
    set Y : (Fin (n+1) → ℝ) → ℝ := fun x => bm (JC.tmax x) with hY
    have Xm : Measurable X := gm.comp (measurable_fst.prodMk (JC.tmax_meas.comp measurable_snd))
    have Ym : Measurable Y := bbm.comp JC.tmax_meas
    have tmI : ∀ᵐ x ∂P, JC.tmax x ∈ Ioo (0:ℝ) 1 :=
      (Ty_ae (k := n)).mono fun x hx => tmax_mem hx
    have Ye : ∀ᵐ x ∂P, Y x = bet v k (JC.tmax x) := tmI.mono fun x hx => indicator_of_mem hx _
    have tmP : ∀ {Pr : ℝ → Prop}, (∀ᵐ t ∂τ, Pr t) → ∀ᵐ x ∂P, Pr (JC.tmax x) := by
      intro Pr h'
      have l : ∀ᵐ x ∂P, ∀ i, Pr (x i) := ae_all_iff.2 fun i =>
        (measurePreserving_eval (fun _ : Fin (n+1) => τ) i).quasiMeasurePreserving.ae h'
      filter_upwards [l] with x hx
      obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin (n+1))) x
      unfold JC.tmax; rw [hj]; exact hx j
    have Xb : ∀ᵐ w ∂(σ.prod P), a < X w ∧ X w < B := by
      refine (Measure.ae_prod_iff_ae_ae ((measurableSet_lt measurable_const Xm).inter
        (measurableSet_lt Xm measurable_const))).2 ?_
      filter_upwards [gb] with s hs
      exact tmP hs
    have lawY : ∀ t ∈ Ioo (0:ℝ) 1, P.real {x | Y x < bet v k t} = t^k := by
      intro t ht
      have e : P {x | Y x < bet v k t} = P {x | ∀ j, x j < t} := by
        refine measure_congr (eventuallyEq_set.2 ?_)
        filter_upwards [Ye, tmI] with x h1 h3
        show Y x < bet v k t ↔ ∀ j, x j < t
        rw [h1, bmono.lt_iff_lt ⟨h3.1, h3.2.le⟩ ⟨ht.1, ht.2.le⟩]
        unfold JC.tmax
        rw [Finset.sup'_lt_iff]
        exact ⟨fun c j => c j (Finset.mem_univ j), fun c j _ => c j⟩
      have s : {x : Fin (n+1) → ℝ | ∀ j, x j < t} = Set.pi univ fun _ => Iio t := by ext x; simp
      have tI : τ (Iio t) = ENNReal.ofReal t := by
        have s : Iio t ∩ Ioo (0:ℝ) 1 = Ioo 0 t := by
          ext x
          simp only [mem_inter_iff, mem_Iio, mem_Ioo]
          exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans ht.2⟩⟩
        unfold τ
        rw [Measure.restrict_apply measurableSet_Iio, s, Real.volume_Ioo, sub_zero]
      rw [measureReal_def, e, s, Measure.pi_pi, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, tI, ← kn, ENNReal.toReal_pow, ENNReal.toReal_ofReal ht.1.le]
    have lawX : ∀ t ∈ Ioo (0:ℝ) 1, (σ.prod P).real {w | X w < bet v k t} = t^k := by
      intro t ht
      have m : MeasurableSet {w | X w < bet v k t} := measurableSet_lt Xm measurable_const
      have each : ∀ᵐ s ∂σ, P (Prod.mk s ⁻¹' {w | X w < bet v k t})
          = ENNReal.ofReal ((Q s (bet v k t))^k) := by
        filter_upwards [good] with s ⟨f, fm, _, _, gf, _⟩
        have e : P (Prod.mk s ⁻¹' {w | X w < bet v k t})
            = P {x | ∀ j, f (x j) < bet v k t} := by
          refine measure_congr (eventuallyEq_set.2 ?_)
          have l : ∀ᵐ x ∂P, ∀ i, g s (x i) = f (x i) := ae_all_iff.2 fun i =>
            (measurePreserving_eval (fun _ : Fin (n+1) => τ) i).quasiMeasurePreserving.ae gf
          filter_upwards [l, tmP gf] with x h1 h3
          show g s (JC.tmax x) < bet v k t ↔ ∀ j, f (x j) < bet v k t
          rw [h3]
          obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin (n+1))) x
          constructor
          · intro c i; exact lt_of_le_of_lt (fm (le_tmax x i)) c
          · intro c; unfold JC.tmax; rw [hj]; exact c j
        have mo := max_others (k := n+1) (Nat.succ_le_succ (Nat.zero_le _)) fm (bet v k t)
        have p : (Q s (bet v k t))^k = P.real {x | ∀ j, f (x j) < bet v k t} := by
          rw [Qf s f gf, mo, ← kn]
        rw [e, p, ofReal_measureReal]
      rw [measureReal_def, Measure.prod_apply m, lintegral_congr_ae each,
        ← ofReal_integral_eq_lintegral_ofReal (Qi _) (ae_of_all _ fun s => pow_nonneg (Q0 s _) _),
        ENNReal.toReal_ofReal (integral_nonneg fun s => pow_nonneg (Q0 s _) _)]
      exact Gpow t ht
    have law : (σ.prod P).map X = P.map Y := by
      have p1 : IsProbabilityMeasure ((σ.prod P).map X) :=
        ⟨by rw [Measure.map_apply Xm MeasurableSet.univ, preimage_univ, measure_univ]⟩
      have p2 : IsProbabilityMeasure (P.map Y) :=
        ⟨by rw [Measure.map_apply Ym MeasurableSet.univ, preimage_univ, measure_univ]⟩
      have hIio : ∀ y, (σ.prod P).map X (Iio y) = P.map Y (Iio y) := ?_
      · refine Measure.ext_of_Iic _ _ fun y => ?_
        have u : Iic y = ⋂ n : ℕ, Iio (y + 1/((n:ℝ)+1)) := by
          ext z
          simp only [mem_Iic, mem_iInter, mem_Iio]
          refine ⟨fun h n => lt_of_le_of_lt h (lt_add_of_pos_right _ (by positivity)), fun h => ?_⟩
          have l : Tendsto (fun n : ℕ => y + 1/((n:ℝ)+1)) atTop (𝓝 y) := by
            simpa using (tendsto_const_nhds (x := y)).add tendsto_one_div_add_atTop_nhds_zero_nat
          exact ge_of_tendsto' l (fun n => (h n).le)
        have an : Antitone (fun n : ℕ => Iio (y + 1/((n:ℝ)+1))) := fun m n mn =>
          Iio_subset_Iio (add_le_add le_rfl (one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast Nat.add_le_add_right mn 1)))
        have c : ∀ (m : Measure ℝ) [IsFiniteMeasure m],
            Tendsto (fun n : ℕ => m (Iio (y + 1/((n:ℝ)+1)))) atTop (𝓝 (m (Iic y))) := by
          intro m _
          rw [u]
          exact tendsto_measure_iInter_atTop (fun _ => measurableSet_Iio.nullMeasurableSet) an
            ⟨0, measure_ne_top _ _⟩
        refine tendsto_nhds_unique (c _) ((c _).congr fun n => (hIio _).symm)
      intro y
      rw [Measure.map_apply Xm measurableSet_Iio, Measure.map_apply Ym measurableSet_Iio]
      rcases le_or_gt y a with ya | ay
      · have z1 : (σ.prod P) (X ⁻¹' Iio y) = 0 := by
          rw [measure_eq_zero_iff_ae_notMem]
          exact Xb.mono fun w hw (c : X w < y) => absurd (hw.1.trans (c.trans_le ya))
            (lt_irrefl a)
        have z2 : P (Y ⁻¹' Iio y) = 0 := by
          rw [measure_eq_zero_iff_ae_notMem]
          filter_upwards [Ye, tmI] with x h1 h3 (c : Y x < y)
          rw [h1] at c
          exact absurd ((hv.a_le_bet hk h3).trans_lt (c.trans_le ya)) (lt_irrefl a)
        rw [z1, z2]
      rcases lt_or_ge y B with yB | By
      · obtain ⟨t, ht, bt⟩ := hv.bet_surj hk ay yB
        have e1 := lawX t ht
        have e2 := lawY t ht
        rw [bt] at e1 e2
        exact (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).1
          (e1.trans e2.symm)
      · have z1 : (σ.prod P) (X ⁻¹' Iio y) = 1 := by
          have c : (X ⁻¹' Iio y) =ᵐ[σ.prod P] (univ : Set (S × (Fin (n+1) → ℝ))) :=
            eventuallyEq_set.2 (Xb.mono fun w hw =>
              iff_of_true (show X w < y from hw.2.trans_le By) (mem_univ w))
          rw [measure_congr c, measure_univ]
        have z2 : P (Y ⁻¹' Iio y) = 1 := by
          have : ∀ᵐ x ∂P, (x ∈ Y ⁻¹' Iio y ↔ x ∈ (univ : Set (Fin (n+1) → ℝ))) := by
            filter_upwards [Ye, tmI] with x h1 h3
            refine iff_of_true ?_ (mem_univ x)
            show Y x < y
            rw [h1]
            exact (hv.bet_lt_one hk h3).trans_le By
          rw [measure_congr (eventuallyEq_set.2 this), measure_univ]
        rw [z1, z2]
    have B0' : ∀ᵐ x ∂P, |Y x| ≤ B := by
      filter_upwards [Ye, tmI] with x h1 h3
      rw [h1, abs_of_nonneg (hv.a0.trans (hv.a_le_bet hk h3))]
      exact (hv.bet_lt_one hk h3).le
    have Xbb : ∀ᵐ w ∂(σ.prod P), |X w| ≤ B := Xb.mono fun w hw => by
      rw [abs_of_nonneg (hv.a0.trans hw.1.le)]; exact hw.2.le
    have sq : ∫ w, (X w)^2 ∂(σ.prod P) = ∫ x, (Y x)^2 ∂P := by
      have m : Measurable (fun z : ℝ => z^2) := measurable_id.pow_const 2
      rw [← integral_map Xm.aemeasurable m.aestronglyMeasurable, law,
        integral_map Ym.aemeasurable m.aestronglyMeasurable]
    have Y2 : Integrable (fun x => (Y x)^2) P :=
      Integrable.of_bound (Ym.pow_const 2).aestronglyMeasurable (B^2) (B0'.mono fun x hx => by
        rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2)
    have X2 : Integrable (fun w => (X w)^2) (σ.prod P) :=
      Integrable.of_bound (Xm.pow_const 2).aestronglyMeasurable (B^2) (Xbb.mono fun w hw => by
        rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hw 2)
    have XY' : Integrable (fun w => X w * Y w.2) (σ.prod P) := by
      refine Integrable.of_bound (Xm.mul (Ym.comp measurable_snd)).aestronglyMeasurable (B*B) ?_
      filter_upwards [Xbb, Measure.quasiMeasurePreserving_snd.ae B0'] with w h1 h3
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul h1 h3 (abs_nonneg _) B0
    have cross : ∫ w, X w * Y w.2 ∂(σ.prod P) = ∫ x, (Y x)^2 ∂P := by
      rw [integral_prod_symm _ XY']
      refine integral_congr_ae ?_
      filter_upwards [tmP Fb, Ye] with x h1 h3
      show ∫ s, g s (JC.tmax x) * Y x ∂σ = (Y x)^2
      rw [integral_mul_const]
      show F (JC.tmax x) * Y x = _
      rw [h1, ← h3, pow_two]
    have Y2' : Integrable (fun w : S × (Fin (n+1) → ℝ) => (Y w.2)^2) (σ.prod P) :=
      Y2.comp_snd σ
    have Z0 : ∫ w, (X w - Y w.2)^2 ∂(σ.prod P) = 0 := by
      have e : ∀ w : S × (Fin (n+1) → ℝ),
          (X w - Y w.2)^2 = ((X w)^2 - 2 * (X w * Y w.2)) + (Y w.2)^2 := fun w => by ring
      have i12 : Integrable (fun w => (X w)^2 - 2 * (X w * Y w.2)) (σ.prod P) :=
        X2.sub (XY'.const_mul 2)
      have s2 : ∫ w, (Y w.2)^2 ∂(σ.prod P) = ∫ x, (Y x)^2 ∂P := by
        rw [integral_prod_symm _ Y2']
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        show ∫ _, (Y x)^2 ∂σ = (Y x)^2
        rw [integral_const, probReal_univ, one_smul]
      rw [integral_congr_ae (ae_of_all _ e), integral_add i12 Y2',
        integral_sub X2 (XY'.const_mul 2), integral_const_mul, sq, cross, s2]
      ring
    have Zi : Integrable (fun w => (X w - Y w.2)^2) (σ.prod P) := by
      have e : (fun w : S × (Fin (n+1) → ℝ) => (X w - Y w.2)^2)
          = fun w => ((X w)^2 - 2 * (X w * Y w.2)) + (Y w.2)^2 := by
        funext w; ring
      rw [e]; exact (X2.sub (XY'.const_mul 2)).add Y2'
    have ae0 := (integral_eq_zero_iff_of_nonneg (fun w => sq_nonneg (X w - Y w.2)) Zi).1 Z0
    have XeY : ∀ᵐ w ∂(σ.prod P), g w.1 (JC.tmax w.2) = bm (JC.tmax w.2) := ae0.mono fun w hw =>
      sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hw)
    have PQ : MeasurableSet {w : S × (Fin (n+1) → ℝ) | g w.1 (JC.tmax w.2) = bm (JC.tmax w.2)} :=
      measurableSet_eq_fun Xm (bbm.comp (JC.tmax_meas.comp measurable_snd))
    have per : ∀ᵐ s ∂σ, ∀ᵐ t ∂τ, g s t = bm t := by
      filter_upwards [Measure.ae_ae_of_ae_prod XeY] with s hs
      set D : ℝ → ℝ := fun t => if g s t = bm t then 0 else 1 with hD
      have gsm : Measurable (g s) := gm.comp (measurable_const.prodMk measurable_id)
      have Dm' : Measurable D := Measurable.ite (measurableSet_eq_fun gsm bbm) measurable_const
        measurable_const
      have z : ∫ x, D (JC.tmax x) ∂P = 0 := by
        have : ∀ᵐ x ∂P, D (JC.tmax x) = 0 := hs.mono fun x hx => if_pos hx
        rw [integral_congr_ae this, integral_zero]
      rw [tmax_law n Dm'] at z
      have nn : ∀ᵐ t ∂τ, 0 ≤ ((n:ℝ)+1) * t^n * D t := τ_ae_mem.mono fun t ht => by
        refine mul_nonneg (mul_nonneg (by positivity) (pow_nonneg ht.1.le _)) ?_
        simp only [hD]; split <;> [exact le_rfl; exact zero_le_one]
      have Di : Integrable (fun t => ((n:ℝ)+1) * t^n * D t) τ := by
        refine Integrable.of_bound ((measurable_const.mul (measurable_id.pow_const _)).mul
          Dm').aestronglyMeasurable ((n:ℝ)+1) (τ_ae_mem.mono fun t ht => ?_)
        have d0 : 0 ≤ D t := by simp only [hD]; split <;> [exact le_rfl; exact zero_le_one]
        have d1 : D t ≤ 1 := by simp only [hD]; split <;> [exact zero_le_one; exact le_rfl]
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (by positivity)
          (pow_nonneg ht.1.le _)) d0)]
        exact (mul_le_of_le_one_right (mul_nonneg (by positivity) (pow_nonneg ht.1.le _)) d1).trans
          (mul_le_of_le_one_right (by positivity) (pow_le_one₀ ht.1.le ht.2.le))
      have w := (integral_eq_zero_iff_of_nonneg_ae nn Di).1 z
      filter_upwards [w, τ_ae_mem] with t ht tm
      by_contra c
      have d : D t = 1 := if_neg c
      have ht' : ((n:ℝ)+1) * t^n * D t = 0 := ht
      rw [d, mul_one] at ht'
      exact (mul_pos (show (0:ℝ) < (n:ℝ)+1 by positivity) (pow_pos tm.1 n)).ne' ht'
    have m : MeasurableSet {p : S × ℝ | g p.1 p.2 = bm p.2} :=
      measurableSet_eq_fun gm (bbm.comp measurable_snd)
    have pp := (Measure.ae_prod_iff_ae_ae m).2 per
    have t1 : ∀ᵐ p ∂(σ.prod τ), p.2 ∈ Ioo (0:ℝ) 1 :=
      Measure.quasiMeasurePreserving_snd.ae τ_ae_mem
    filter_upwards [pp, t1] with p h1 h3
    rw [h1]; exact indicator_of_mem h3 _
  intro i
  have Tm : Measurable (fun ω : S × (Fin (k+1) → ℝ × R) => (ω.1, (ω.2 i).1)) :=
    measurable_fst.prodMk (measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd))
  have mp : MeasurePreserving (fun ω : S × (Fin (k+1) → ℝ × R) => (ω.1, (ω.2 i).1))
      (μ σ ρ k) (σ.prod τ) := by
    have h2 : MeasurePreserving (fun x : Fin (k+1) → ℝ × R => (x i).1) (π ρ k) τ := by
      have e : MeasurePreserving (fun x : Fin (k+1) → ℝ × R => x i) (π ρ k) (ν ρ) := by
        unfold π; exact measurePreserving_eval (fun _ : Fin (k+1) => ν ρ) i
      have f' : MeasurePreserving (Prod.fst : ℝ × R → ℝ) (ν ρ) τ := by
        unfold ν; exact measurePreserving_fst
      exact f'.comp e
    unfold μ
    exact (MeasurePreserving.id σ).prod h2
  filter_upwards [qb, mp.quasiMeasurePreserving.ae final] with ω h1 h3
  rw [(h1 i).1]; exact h3

end B77B
end
end ChainK

section ChainCor
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace B77B
open B73 B77

/-- Theorem A's laws (`(v - a)/t` nondecreasing) satisfy (J) with `kap = v - a`. -/
lemma JC_of_ratio {a : ℝ} {v : ℝ → ℝ} (ha : 0 ≤ a) (hv : Value (fun t => v t - a))
    (rc : ∀ t ∈ Ioo (0:ℝ) 1, ContinuousWithinAt v (Ici t) t) : JC v a := by
  have ev : v = fun t => (v t - a) + a := by funext t; ring
  have mono : StrictMonoOn (fun t => v t - a) (Ioo 0 1) := by
    intro s hs t ht st
    have r := hv.ratio hs ht st.le
    have ps := hv.pos s hs
    have : (v s - a) * t ≤ (v t - a) * s := (div_le_div_iff₀ hs.1 ht.1).1 r
    have : (v s - a) * s < (v s - a) * t := mul_lt_mul_of_pos_left st ps
    exact lt_of_mul_lt_mul_right (by linarith) hs.1.le
  have half : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  have lim : Tendsto (fun t => v t - a) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ => (0:ℝ))
      (h := fun t => t * ((v (1/2) - a) / (1/2))) tendsto_const_nhds ?_ ?_ ?_
    · have : Tendsto (fun t : ℝ => t * ((v (1/2) - a) / (1/2))) (𝓝 0) (𝓝 0) := by
        simpa using (tendsto_id (x := 𝓝 (0:ℝ))).mul_const ((v (1/2) - a) / (1/2))
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1/2 by norm_num)] with t ht
      exact (hv.pos t ⟨ht.1, ht.2.trans half.2⟩).le
    · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1/2 by norm_num)] with t ht
      have r := hv.ratio ⟨ht.1, ht.2.trans half.2⟩ half ht.2.le
      have := (div_le_iff₀ ht.1).1 r
      dsimp only at this ⊢
      rw [mul_comm]; exact this
  refine
    { a0 := ha
      meas := by rw [ev]; exact hv.meas.add_const a
      rc := rc
      mono := fun s hs t ht st => by have := mono hs ht st; dsimp only at this; linarith
      lim := by
        rw [ev]; simpa using lim.add_const a
      int := by rw [ev]; exact hv.int.add (integrableOn_const (by simp))
      cond := ⟨fun t => v t - a, ?_⟩ }
  refine
    { mono := mono.monotoneOn
      nonneg := fun t ht => (hv.pos t ht).le
      le := fun t _ => le_rfl
      lower := fun s hs t ht st => ?_
      upper := fun s hs t ht st => ?_ }
  · have r := hv.ratio hs ht st
    have h1 : (v s - a) * t ≤ (v t - a) * s := (div_le_div_iff₀ hs.1 ht.1).1 r
    have l : Real.log t - Real.log s ≤ t/s - 1 := by
      rw [← Real.log_div ht.1.ne' hs.1.ne']
      exact Real.log_le_sub_one_of_pos (div_pos ht.1 hs.1)
    refine (mul_le_mul_of_nonneg_left l (hv.pos s hs).le).trans ?_
    have e : (v s - a) * (t/s - 1) = (v s - a) * t / s - (v s - a) := by
      have := hs.1.ne'; field_simp
    have : (v s - a) * t / s ≤ v t - a := (div_le_iff₀ hs.1).2 h1
    rw [e]; linarith
  · have L : 0 ≤ Real.log t - Real.log s := sub_nonneg.2 (Real.log_le_log hs.1 st)
    exact (le_max_right _ _).trans (le_add_of_nonneg_right (mul_nonneg (hv.pos t ht).le L))

/-- Log-concave laws: `log F(v)` concave, i.e. `v (exp x)` convex in `x < 0`. -/
lemma JC_of_logconcave {a : ℝ} {v : ℝ → ℝ} (ha : 0 ≤ a) (meas : Measurable v)
    (mono : StrictMonoOn v (Ioo 0 1)) (lim : Tendsto v (𝓝[>] 0) (𝓝 a))
    (int : IntegrableOn v (Ioo 0 1))
    (cv : ConvexOn ℝ (Iio 0) (fun x => v (Real.exp x))) : JC v a := by
  set w : ℝ → ℝ := fun x => v (Real.exp x) with hw
  have lI : ∀ t ∈ Ioo (0:ℝ) 1, Real.log t ∈ Iio (0:ℝ) := fun t ht => Real.log_neg ht.1 ht.2
  have wl : ∀ t ∈ Ioo (0:ℝ) 1, w (Real.log t) = v t := fun t ht => by
    simp only [hw, Real.exp_log ht.1]
  have int' : interior (Iio (0:ℝ)) = Iio 0 := interior_Iio
  set d : ℝ → ℝ := fun x => derivWithin w (Ioi x) x with hd
  have dm : MonotoneOn d (Iio 0) := by
    have := cv.monotoneOn_rightDeriv
    rwa [int'] at this
  have diffR : ∀ x ∈ Iio (0:ℝ), DifferentiableWithinAt ℝ w (Ioi x) x := fun x hx =>
    cv.differentiableWithinAt_Ioi_of_mem_interior (by rwa [int'])
  have am : ∀ t ∈ Ioo (0:ℝ) 1, a < v t := by
    intro t ht
    have h2 : t/2 ∈ Ioo (0:ℝ) 1 := ⟨half_pos ht.1, (half_lt_self ht.1).trans ht.2⟩
    have : a ≤ v (t/2) := by
      refine le_of_tendsto lim ?_
      filter_upwards [Ioo_mem_nhdsGT h2.1] with u hu
      exact (mono ⟨hu.1, hu.2.trans h2.2⟩ h2 hu.2).le
    exact this.trans_lt (mono h2 ht (half_lt_self ht.1))
  have low : ∀ x ∈ Iio (0:ℝ), ∀ y ∈ Iio (0:ℝ), x < y → d x * (y - x) ≤ w y - w x := by
    intro x hx y hy xy
    have := cv.rightDeriv_le_slope hx hy xy (diffR x hx)
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 xy)] at this
    exact this
  have up : ∀ x ∈ Iio (0:ℝ), ∀ y ∈ Iio (0:ℝ), x < y → w y - w x ≤ d y * (y - x) := by
    intro x hx y hy xy
    have h1 := cv.slope_le_leftDeriv_of_mem_interior hx (show y ∈ interior (Iio (0:ℝ)) by
      rwa [int']) xy
    have h2 := h1.trans (cv.leftDeriv_le_rightDeriv_of_mem_interior (by rwa [int']))
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 xy)] at h2
    exact h2
  have d0 : ∀ x ∈ Iio (0:ℝ), 0 ≤ d x := by
    intro x hx
    have hx' : x - 1 ∈ Iio (0:ℝ) := by simp only [mem_Iio] at hx ⊢; linarith
    have h1 := up (x-1) hx' x hx (by linarith)
    have h2 : w (x-1) ≤ w x := (mono ⟨Real.exp_pos _, Real.exp_lt_one_iff.2 hx'⟩
      ⟨Real.exp_pos _, Real.exp_lt_one_iff.2 hx⟩ (Real.exp_lt_exp.2 (sub_one_lt x))).le
    have e : x - (x-1) = 1 := by ring
    rw [e, mul_one] at h1; linarith
  have vm : MonotoneOn v (Ioo 0 1) := mono.monotoneOn
  refine
    { a0 := ha
      meas := meas
      rc := fun t ht => ?_
      mono := mono
      lim := lim
      int := int
      cond := ⟨fun t => min (d (Real.log t)) (v t - a), ?_⟩ }
  · have c : ContinuousOn w (Iio 0) := cv.continuousOn isOpen_Iio
    have cw : ContinuousAt w (Real.log t) := c.continuousAt (isOpen_Iio.mem_nhds (lI t ht))
    have cc : ContinuousAt (fun u => w (Real.log u)) t := cw.comp (Real.continuousAt_log ht.1.ne')
    refine (cc.congr ?_).continuousWithinAt
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    exact wl u hu
  refine
    { mono := fun s hs t ht st => ?_
      nonneg := fun t ht => le_min (d0 _ (lI t ht)) (sub_nonneg.2 (am t ht).le)
      le := fun t _ => min_le_right _ _
      lower := fun s hs t ht st => ?_
      upper := fun s hs t ht st => ?_ }
  · exact min_le_min (dm (lI s hs) (lI t ht) (Real.log_le_log hs.1 st))
      (sub_le_sub_right (vm hs ht st) a)
  · rcases st.eq_or_lt with rfl | st'
    · simp
    have L : Real.log s < Real.log t := Real.log_lt_log hs.1 st'
    have := low _ (lI s hs) _ (lI t ht) L
    rw [wl s hs, wl t ht] at this
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sub_nonneg.2 L.le)).trans this
  · have L0 : 0 ≤ Real.log t - Real.log s := sub_nonneg.2 (Real.log_le_log hs.1 st)
    have k0 : 0 ≤ min (d (Real.log t)) (v t - a) :=
      le_min (d0 _ (lI t ht)) (sub_nonneg.2 (am t ht).le)
    rcases le_total (v t - a) (d (Real.log t)) with c | c
    · rw [min_eq_right c] at k0 ⊢
      exact (le_max_right _ _).trans (le_add_of_nonneg_right (mul_nonneg k0 L0))
    rw [min_eq_left c] at k0 ⊢
    rcases st.eq_or_lt with rfl | st'
    · rw [sub_self, mul_zero, add_zero]; exact le_max_left _ _
    have L : Real.log s < Real.log t := Real.log_lt_log hs.1 st'
    have := up _ (lI s hs) _ (lI t ht) L
    rw [wl s hs, wl t ht] at this
    have m := le_max_left (v s - a) (d (Real.log t))
    linarith

/-- `F(x) = x^k` on `[0,1]` for every `k > 0`, i.e. `v t = t^c` with `c > 0`. -/
lemma JC_power {c : ℝ} (hc : 0 < c) : JC (fun t => t ^ c) 0 := by
  have cont : Continuous (fun t : ℝ => t ^ c) := Real.continuous_rpow_const hc.le
  refine JC_of_logconcave le_rfl cont.measurable ?_ ?_
    (cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self) ?_
  · exact fun s hs t _ st => Real.rpow_lt_rpow hs.1.le st hc
  · have := (cont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    rwa [Real.zero_rpow hc.ne'] at this
  · have e : (fun x : ℝ => (Real.exp x) ^ c) = fun x => Real.exp (c * x) := by
      funext x; rw [← Real.exp_mul, mul_comm]
    rw [e]
    have := (convexOn_exp.comp_linearMap (c • LinearMap.id : ℝ →ₗ[ℝ] ℝ))
    exact (this.subset (subset_univ _) (convex_Iio 0)).congr fun x _ => by simp

variable {k : ℕ} {S R : Type*} [MeasurableSpace S] [MeasurableSpace R]
  (G : Rule k S R) (σ : Measure S) (ρ : Measure R)
  [IsProbabilityMeasure σ] [IsProbabilityMeasure ρ]

theorem logconcave_nsr (hk : 1 ≤ k) {a : ℝ} {v : ℝ → ℝ} (ha : 0 ≤ a) (meas : Measurable v)
    (mono : StrictMonoOn v (Ioo 0 1)) (lim : Tendsto v (𝓝[>] 0) (𝓝 a))
    (int : IntegrableOn v (Ioo 0 1))
    (cv : ConvexOn ℝ (Iio 0) (fun x => v (Real.exp x))) (h : G.NSR σ ρ v) :
    ∀ i, ∀ᵐ ω ∂(μ σ ρ k), G.play.b i ω = bet v k (ω.2 i).1 :=
  theorem_C G σ ρ hk (JC_of_logconcave ha meas mono lim int cv) h

theorem power_nsr (hk : 1 ≤ k) {c : ℝ} (hc : 0 < c) (h : G.NSR σ ρ (fun t => t ^ c)) :
    ∀ i, ∀ᵐ ω ∂(μ σ ρ k), G.play.b i ω = bet (fun t => t ^ c) k (ω.2 i).1 :=
  theorem_C G σ ρ hk (JC_power hc) h

theorem ratio_nsr (hk : 1 ≤ k) {a : ℝ} {v : ℝ → ℝ} (ha : 0 ≤ a) (hv : Value (fun t => v t - a))
    (rc : ∀ t ∈ Ioo (0:ℝ) 1, ContinuousWithinAt v (Ici t) t) (h : G.NSR σ ρ v) :
    ∀ i, ∀ᵐ ω ∂(μ σ ρ k), G.play.b i ω = bet v k (ω.2 i).1 :=
  theorem_C G σ ρ hk (JC_of_ratio ha hv rc) h

end B77B
end
end ChainCor

section ChainNV
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace B77B
open B73 B77

variable {k : ℕ} {S R : Type*} [MeasurableSpace S] [MeasurableSpace R]

open Classical in
/-- Equal split among the highest bids. -/
def splitQ (i : Fin (k+1)) (b : Fin (k+1) → ℝ) : ℝ :=
  if (∀ j, b j ≤ b i) then (∑ l, if (∀ j, b j ≤ b l) then (1:ℝ) else 0)⁻¹ else 0

lemma splitQ_meas (i : Fin (k+1)) : Measurable (splitQ (k := k) i) := by
  have hm : ∀ i : Fin (k+1), MeasurableSet {b : Fin (k+1) → ℝ | ∀ j, b j ≤ b i} := by
    intro i
    simp only [setOf_forall]
    exact MeasurableSet.iInter fun j => measurableSet_le (measurable_pi_apply j)
      (measurable_pi_apply i)
  refine Measurable.ite (hm i) (measurable_inv.comp ?_) measurable_const
  exact Finset.measurable_fun_sum _ fun l _ => Measurable.ite (hm l) measurable_const
    measurable_const

lemma splitQ_nonneg (i : Fin (k+1)) (b) : 0 ≤ splitQ (k := k) i b := by
  unfold splitQ; split
  · exact inv_nonneg.2 (Finset.sum_nonneg fun l _ => by split <;> norm_num)
  · exact le_rfl

lemma splitQ_sum (b : Fin (k+1) → ℝ) : ∑ i, splitQ (k := k) i b = 1 := by
  classical
  unfold splitQ
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    Finset.sum_boole]
  refine mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ?_))
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ b Finset.univ_nonempty
  exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j => hi j (Finset.mem_univ _)⟩⟩

lemma splitQ_win (i : Fin (k+1)) (b : Fin (k+1) → ℝ) (h : ∀ j, j ≠ i → b j < b i) :
    splitQ i b = 1 := by
  classical
  have top : ∀ l, (∀ j, b j ≤ b l) ↔ l = i := by
    intro l
    constructor
    · intro c
      by_contra li
      exact absurd (c i) (not_le.2 (h l li))
    · rintro rfl j
      by_cases c : j = l
      · rw [c]
      · exact (h j c).le
  unfold splitQ
  rw [if_pos ((top i).2 rfl)]
  simp only [top, Finset.sum_ite_eq', Finset.mem_univ, if_true, inv_one]

lemma splitQ_lose (i j : Fin (k+1)) (b : Fin (k+1) → ℝ) (h : b i < b j) : splitQ i b = 0 :=
  if_neg fun c => absurd (c j) (not_le.2 h)

variable {a : ℝ} {v : ℝ → ℝ} (σ : Measure S) (ρ : Measure R)
  [IsProbabilityMeasure σ] [IsProbabilityMeasure ρ]

/-- `s^k (v t - β s) ≤ t^k (v t - β t)`: no bid `β s` beats `β t` for the type `t`. -/
lemma best (hv : JC v a) (hk : 1 ≤ k) {s t : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1) :
    s^k * (v t - bet v k s) ≤ t^k * (v t - bet v k t) := by
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  have e : ∀ u ∈ Ioo (0:ℝ) 1, u^k * bet v k u = k * ∫ r in (0:ℝ)..u, r^(k-1) * v r := by
    intro u hu
    unfold bet
    rw [intervalIntegral.integral_of_le hu.1.le, integral_Ioc_eq_integral_Ioo]
    have := (pow_pos hu.1 k).ne'
    field_simp
  have ii : ∀ u ∈ Ioo (0:ℝ) 1, IntervalIntegrable (fun r => r^(k-1) * v r) volume 0 u :=
    fun u hu => (intervalIntegrable_iff_integrableOn_Ioo_of_le hu.1.le).2
      (hv.intg ⟨hu.1, hu.2.le⟩ _)
  have val : ∀ x y : ℝ, ∫ r in x..y, r^(k-1) * v t = (y^k - x^k)/k * v t := by
    intro x y
    rw [intervalIntegral.integral_mul_const, integral_pow, Nat.sub_add_cancel hk]
    have : ((k-1 : ℕ):ℝ) + 1 = k := by rw [Nat.cast_sub hk]; push_cast; ring
    rw [this]
  have c : ∀ x y : ℝ, (k:ℝ) * ((y^k - x^k)/k * v t) = (y^k - x^k) * v t := fun x y => by
    field_simp
  have cont : ∀ x y : ℝ, IntervalIntegrable (fun r => r^(k-1) * v t) volume x y := fun x y =>
    ((continuous_pow _).mul continuous_const).intervalIntegrable _ _
  have E1 := e s hs
  have E2 := e t ht
  rcases le_total s t with st | ts
  · have ist : IntervalIntegrable (fun r => r^(k-1) * v r) volume s t := (ii s hs).symm.trans (ii t ht)
    have up : (∫ r in s..t, r^(k-1) * v r) ≤ ∫ r in s..t, r^(k-1) * v t := by
      refine intervalIntegral.integral_mono_on_of_le_Ioo st ist (cont _ _) fun r hr => ?_
      exact mul_le_mul_of_nonneg_left (hv.mono.monotoneOn ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩ ht
        hr.2.le) (pow_nonneg (hs.1.trans hr.1).le _)
    rw [val] at up
    have up' := mul_le_mul_of_nonneg_left up k0.le
    rw [c] at up'
    have split := intervalIntegral.integral_add_adjacent_intervals (ii s hs) ist
    rw [← split, mul_add, ← E1] at E2
    nlinarith
  · have its : IntervalIntegrable (fun r => r^(k-1) * v r) volume t s := (ii t ht).symm.trans (ii s hs)
    have dn : (∫ r in t..s, r^(k-1) * v t) ≤ ∫ r in t..s, r^(k-1) * v r := by
      refine intervalIntegral.integral_mono_on_of_le_Ioo ts (cont _ _) its fun r hr => ?_
      exact mul_le_mul_of_nonneg_left (hv.mono.monotoneOn ht ⟨ht.1.trans hr.1, hr.2.trans hs.2⟩
        hr.1.le) (pow_nonneg (ht.1.trans hr.1).le _)
    rw [val] at dn
    have dn' := mul_le_mul_of_nonneg_left dn k0.le
    rw [c] at dn'
    have split := intervalIntegral.integral_add_adjacent_intervals (ii t ht) its
    rw [← split, mul_add, ← E2] at E1
    nlinarith

set_option maxHeartbeats 1000000 in
/-- **Non-vacuity.** The usual equilibrium has no swap regret. -/
theorem usual_NSR (hv : JC v a) (hk : 1 ≤ k) :
    ∃ G : Rule k S R, (∀ i s (w : ℝ × R), w.1 ∈ Ioo (0:ℝ) 1 → G.B i (s, w) = bet v k w.1)
      ∧ G.NSR σ ρ v := by
  set bm : ℝ → ℝ := (Ioo (0:ℝ) 1).indicator (bet v k) with hbm
  have bmm : Measurable bm := hv.bet_meas_on hk
  have bm0 : ∀ t, 0 ≤ bm t := fun t => indicator_apply_nonneg fun ht =>
    hv.a0.trans (hv.a_le_bet hk ht)
  have bmI : ∀ t ∈ Ioo (0:ℝ) 1, bm t = bet v k t := fun t ht => indicator_of_mem ht _
  let G : Rule k S R :=
    { B := fun _ y => bm y.2.1
      hBm := fun _ => bmm.comp (measurable_fst.comp measurable_snd)
      hB0 := fun _ y => bm0 _
      Q := fun i _ b => splitQ i b
      hQm := fun i => (splitQ_meas i).comp measurable_snd
      hQ0 := fun i _ b => splitQ_nonneg i b
      hQ1 := fun _ b => splitQ_sum b
      hQw := fun i _ b h j => by
        by_contra c
        exact h (splitQ_lose i j b (not_le.1 c)) }
  refine ⟨G, fun i s w hw => bmI _ hw, fun i g hg g0 => ?_⟩
  filter_upwards [τ_ae_mem, vpos hv] with t ht v0
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  have aβ : ∀ u ∈ Ioo (0:ℝ) 1, a ≤ bet v k u := fun u hu => hv.a_le_bet hk hu
  have bmono : StrictMonoOn (bet v k) (Ioo 0 1) := fun x hx y hy xy => hv.bet_mono hk hx hy xy
  set d := g (bet v k t) with hd
  have d0 : 0 ≤ d := g0 _ (hv.a0.trans (aβ t ht))
  -- the win probability of the bid `d`
  obtain ⟨h, h0, hbest, hae⟩ : ∃ h : ℝ, 0 ≤ h ∧ (v t - d) * h ≤ t^k * (v t - bet v k t) ∧
      ∃ E : Set (S × (Fin (k+1) → ℝ × R)), MeasurableSet E ∧ (μ σ ρ k) E = ENNReal.ofReal h ∧
        ∀ᵐ ω ∂(μ σ ρ k), splitQ i (Function.update (fun j => bm ((upd i t ω).2 j).1) i d)
          = E.indicator (fun _ => (1:ℝ)) ω := by
    have gain : 0 ≤ t^k * (v t - bet v k t) :=
      mul_nonneg (pow_nonneg ht.1.le _) (sub_nonneg.2 (hv.bet_lt hk ht).le)
    have tys : ∀ᵐ ω ∂(μ σ ρ k), ∀ j : Fin (k+1), (ω.2 j).1 ∈ Ioo (0:ℝ) 1 :=
      ae_all_iff.2 fun j => (T_pres σ ρ j).quasiMeasurePreserving.ae τ_ae_mem
    have other : ∀ (ω : S × (Fin (k+1) → ℝ × R)) (j), j ≠ i →
        Function.update (fun j => bm ((upd i t ω).2 j).1) i d j = bm (ω.2 j).1 := by
      intro ω j ji
      rw [Function.update_of_ne ji]
      simp only [upd, Function.update_of_ne ji]
    have self : ∀ ω : S × (Fin (k+1) → ℝ × R),
        Function.update (fun j => bm ((upd i t ω).2 j).1) i d i = d := fun ω =>
      Function.update_self _ _ _
    -- the two extreme cases
    have lose : d ≤ a → ∀ᵐ ω ∂(μ σ ρ k),
        splitQ i (Function.update (fun j => bm ((upd i t ω).2 j).1) i d)
          = (∅ : Set (S × (Fin (k+1) → ℝ × R))).indicator (fun _ => (1:ℝ)) ω := by
      intro da
      filter_upwards [tys] with ω hω
      obtain ⟨j, ji⟩ : ∃ j : Fin (k+1), j ≠ i := by
        have : Nontrivial (Fin (k+1)) := Fin.nontrivial_iff_two_le.2 (by omega)
        exact exists_ne i
      rw [indicator_empty]
      refine splitQ_lose i j _ ?_
      rw [self, other ω j ji, bmI _ (hω j)]
      have h2 : (ω.2 j).1/2 ∈ Ioo (0:ℝ) 1 :=
        ⟨half_pos (hω j).1, (half_lt_self (hω j).1).trans (hω j).2⟩
      exact da.trans_lt ((aβ _ h2).trans_lt (bmono h2 (hω j) (half_lt_self (hω j).1)))
    have win : bet v k 1 ≤ d → ∀ᵐ ω ∂(μ σ ρ k),
        splitQ i (Function.update (fun j => bm ((upd i t ω).2 j).1) i d)
          = (univ : Set (S × (Fin (k+1) → ℝ × R))).indicator (fun _ => (1:ℝ)) ω := by
      intro Bd
      filter_upwards [tys] with ω hω
      rw [indicator_of_mem (mem_univ ω)]
      refine splitQ_win i _ fun j ji => ?_
      rw [self, other ω j ji, bmI _ (hω j)]
      exact (hv.bet_lt_one hk (hω j)).trans_le Bd
    rcases le_or_gt d a with da | ad
    · exact ⟨0, le_rfl, by rw [mul_zero]; exact gain, ∅, MeasurableSet.empty, by simp, lose da⟩
    rcases lt_or_ge d (bet v k 1) with dB | Bd
    · obtain ⟨s, hs, bs⟩ := hv.bet_surj hk ad dB
      set E : Set (S × (Fin (k+1) → ℝ × R)) :=
        {ω | ∀ j ∈ Finset.univ.erase i, (ω.2 j).1 < s} with hE
      have Em : MeasurableSet E := by
        have : E = ⋂ j ∈ Finset.univ.erase i, {ω | (ω.2 j).1 < s} := by
          ext ω; simp [hE]
        rw [this]
        exact (Finset.univ.erase i).measurableSet_biInter fun j _ => measurableSet_lt
          (measurable_fst.comp ((measurable_pi_apply j).comp measurable_snd)) measurable_const
      refine ⟨s^k, pow_nonneg hs.1.le _, ?_, E, Em, others_below σ ρ i hs, ?_⟩
      · rw [← bs, mul_comm]; exact best hv hk hs ht
      have ne : ∀ᵐ ω ∂(μ σ ρ k), ∀ j : Fin (k+1), (ω.2 j).1 ≠ s := by
        refine ae_all_iff.2 fun j => (T_pres σ ρ j).quasiMeasurePreserving.ae
          (p := fun x => x ≠ s) ?_
        unfold τ
        exact ae_restrict_of_ae (Measure.ae_ne volume s)
      filter_upwards [tys, ne] with ω hω hne
      by_cases c : ω ∈ E
      · rw [indicator_of_mem c]
        refine splitQ_win i _ fun j ji => ?_
        rw [self, other ω j ji, bmI _ (hω j), ← bs]
        exact bmono (hω j) hs (c j (Finset.mem_erase.2 ⟨ji, Finset.mem_univ j⟩))
      · rw [indicator_of_notMem c]
        simp only [hE, mem_setOf_eq, not_forall, not_lt] at c
        obtain ⟨j, hj, sj⟩ := c
        have ji := Finset.ne_of_mem_erase hj
        refine splitQ_lose i j _ ?_
        rw [self, other ω j ji, bmI _ (hω j), ← bs]
        exact bmono hs (hω j) (lt_of_le_of_ne sj (hne j).symm)
    · refine ⟨1, zero_le_one, ?_, univ, MeasurableSet.univ, by simp, win Bd⟩
      rw [mul_one]
      refine le_trans (sub_le_sub_left Bd _) ?_
      -- limit `s → 1` in `best`
      have l : Tendsto (fun s => s^k * (v t - bet v k s)) (𝓝[<] 1) (𝓝 (v t - bet v k 1)) := by
        have c : Tendsto (bet v k) (𝓝[<] 1) (𝓝 (bet v k 1)) := by
          have w := hv.bet_cont_Ioc hk 1 ⟨one_pos, le_rfl⟩
          have w' := w.mono (show Ioo (0:ℝ) 1 ⊆ Ioc 0 1 from Ioo_subset_Ioc_self)
          rwa [ContinuousWithinAt, nhdsWithin_Ioo_eq_nhdsLT one_pos] at w'
        have p : Tendsto (fun s : ℝ => s^k) (𝓝[<] 1) (𝓝 ((1:ℝ)^k)) :=
          ((continuous_pow k).tendsto 1).mono_left nhdsWithin_le_nhds
        have := p.mul (tendsto_const_nhds.sub c (a := v t))
        rwa [one_pow, one_mul] at this
      refine le_of_tendsto l ?_
      filter_upwards [Ioo_mem_nhdsLT one_pos] with s hs
      exact best hv hk hs ht
  obtain ⟨E, Em, μE, qE⟩ := hae
  have JE : ∀ᵐ ω ∂(μ σ ρ k), G.Q i (upd i t ω)
      (Function.update (G.bids (upd i t ω)) i (g (G.play.b i (upd i t ω))))
      = E.indicator (fun _ => (1:ℝ)) ω := by
    refine qE.mono fun ω hω => ?_
    have pb : G.play.b i (upd i t ω) = bet v k t := by
      show bm ((upd i t ω).2 i).1 = bet v k t
      rw [T_upd]; exact bmI t ht
    rw [pb, ← hd]; exact hω
  have Wg : G.Wg σ ρ g i t = ENNReal.ofReal h := by
    unfold Rule.Wg
    rw [← μE, ← lintegral_indicator_one Em]
    refine lintegral_congr_ae (JE.mono fun ω hω => ?_)
    beta_reduce
    rw [hω]
    by_cases c : ω ∈ E
    · simp only [indicator_of_mem c, ENNReal.ofReal_one, Pi.one_apply]
    · simp only [indicator_of_notMem c, ENNReal.ofReal_zero]
  have Pg : G.Pg σ ρ g i t = ENNReal.ofReal (h * d) := by
    unfold Rule.Pg
    have e : ∫⁻ ω, ENNReal.ofReal (G.Q i (upd i t ω)
          (Function.update (G.bids (upd i t ω)) i (g (G.play.b i (upd i t ω))))
          * g (G.play.b i (upd i t ω))) ∂(μ σ ρ k)
        = ∫⁻ ω, E.indicator (fun _ => ENNReal.ofReal d) ω ∂(μ σ ρ k) := by
      refine lintegral_congr_ae (JE.mono fun ω hω => ?_)
      have pb : G.play.b i (upd i t ω) = bet v k t := by
        show bm ((upd i t ω).2 i).1 = bet v k t
        rw [T_upd]; exact bmI t ht
      beta_reduce
      rw [hω, pb, ← hd]
      by_cases c : ω ∈ E
      · simp only [indicator_of_mem c, one_mul]
      · simp only [indicator_of_notMem c, zero_mul, ENNReal.ofReal_zero]
    rw [e, lintegral_indicator_const Em, μE, ← ENNReal.ofReal_mul d0, mul_comm]
  -- the equilibrium payoff
  set J : Set (S × (Fin (k+1) → ℝ × R)) :=
    {ω | ∀ j ∈ Finset.univ.erase i, (ω.2 j).1 < t} with hJ
  have Jm : MeasurableSet J := by
    have : J = ⋂ j ∈ Finset.univ.erase i, {ω | (ω.2 j).1 < t} := by
      ext ω; simp [hJ]
    rw [this]
    exact (Finset.univ.erase i).measurableSet_biInter fun j _ => measurableSet_lt
      (measurable_fst.comp ((measurable_pi_apply j).comp measurable_snd)) measurable_const
  have mJ : (μ σ ρ k) J = ENNReal.ofReal (t^k) := others_below σ ρ i ht
  have qJ : ∀ᵐ ω ∂(μ σ ρ k), G.play.q i (upd i t ω) = J.indicator (fun _ => (1:ℝ)) ω ∧
      G.play.b i (upd i t ω) = bet v k t := by
    have tys : ∀ᵐ ω ∂(μ σ ρ k), ∀ j : Fin (k+1), (ω.2 j).1 ∈ Ioo (0:ℝ) 1 :=
      ae_all_iff.2 fun j => (T_pres σ ρ j).quasiMeasurePreserving.ae τ_ae_mem
    have ne : ∀ᵐ ω ∂(μ σ ρ k), ∀ j : Fin (k+1), (ω.2 j).1 ≠ t := by
      refine ae_all_iff.2 fun j => (T_pres σ ρ j).quasiMeasurePreserving.ae
        (p := fun x => x ≠ t) ?_
      unfold τ
      exact ae_restrict_of_ae (Measure.ae_ne volume t)
    filter_upwards [tys, ne] with ω hω hne
    have self : G.bids (upd i t ω) i = bet v k t := by
      show bm ((upd i t ω).2 i).1 = bet v k t
      rw [T_upd]; exact bmI t ht
    have other : ∀ j, j ≠ i → G.bids (upd i t ω) j = bet v k (ω.2 j).1 := by
      intro j ji
      show bm ((upd i t ω).2 j).1 = _
      simp only [upd, Function.update_of_ne ji]
      exact bmI _ (hω j)
    refine ⟨?_, self⟩
    show splitQ i (G.bids (upd i t ω)) = _
    by_cases c : ω ∈ J
    · rw [indicator_of_mem c]
      refine splitQ_win i _ fun j ji => ?_
      rw [self, other j ji]
      exact bmono (hω j) ht (c j (Finset.mem_erase.2 ⟨ji, Finset.mem_univ j⟩))
    · rw [indicator_of_notMem c]
      simp only [hJ, mem_setOf_eq, not_forall, not_lt] at c
      obtain ⟨j, hj, sj⟩ := c
      have ji := Finset.ne_of_mem_erase hj
      refine splitQ_lose i j _ ?_
      rw [self, other j ji]
      exact bmono ht (hω j) (lt_of_le_of_ne sj (hne j).symm)
  have W : G.play.W σ ρ i t = ENNReal.ofReal (t^k) := by
    unfold Play.W
    rw [← mJ, ← lintegral_indicator_one Jm]
    refine lintegral_congr_ae (qJ.mono fun ω hω => ?_)
    beta_reduce
    rw [hω.1]
    by_cases c : ω ∈ J
    · simp only [indicator_of_mem c, ENNReal.ofReal_one, Pi.one_apply]
    · simp only [indicator_of_notMem c, ENNReal.ofReal_zero]
  have Pay : G.play.Pay σ ρ i t = ENNReal.ofReal (t^k * bet v k t) := by
    have b0 : 0 ≤ bet v k t := hv.a0.trans (aβ t ht)
    unfold Play.Pay
    have e : ∫⁻ ω, ENNReal.ofReal (G.play.q i (upd i t ω) * G.play.b i (upd i t ω)) ∂(μ σ ρ k)
        = ∫⁻ ω, J.indicator (fun _ => ENNReal.ofReal (bet v k t)) ω ∂(μ σ ρ k) := by
      refine lintegral_congr_ae (qJ.mono fun ω hω => ?_)
      beta_reduce
      rw [hω.1, hω.2]
      by_cases c : ω ∈ J
      · simp only [indicator_of_mem c, one_mul]
      · simp only [indicator_of_notMem c, zero_mul, ENNReal.ofReal_zero]
    rw [e, lintegral_indicator_const Jm, mJ, ← ENNReal.ofReal_mul b0, mul_comm]
  have tk := pow_nonneg ht.1.le k
  rw [Wg, Pg, W, Pay, ← ENNReal.ofReal_mul v0.le, ← ENNReal.ofReal_mul v0.le,
    ← ENNReal.ofReal_add (mul_nonneg v0.le h0) (mul_nonneg tk (hv.a0.trans (aβ t ht))),
    ← ENNReal.ofReal_add (mul_nonneg v0.le tk) (mul_nonneg h0 d0)]
  refine ENNReal.ofReal_le_ofReal ?_
  nlinarith

end B77B
end
end ChainNV

#print axioms B77B.theorem_C
#print axioms B77B.logconcave_nsr
#print axioms B77B.power_nsr
#print axioms B77B.ratio_nsr
#print axioms B77B.usual_NSR
#print axioms B77.theorem_A_nsr
