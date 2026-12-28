import Mathlib

/-!
# No-regret common-signal play in a first-price auction is the usual equilibrium

`k+1` bidders (`k ≥ 1`).  Outcome `ω = (s, x)`: `s` the common signal, `x i = (type, own randomness)`
of bidder `i`; types uniform on (0,1), everything independent: `μ = σ ⊗ ⊗ᵢ (τ ⊗ ρ)`.
-/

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

/-- The two inequalities for a pair `s < t`. -/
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

/-- Hypotheses of the second half: values, no regret, and conclusions (a) to (c) of the chain. -/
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

/-- The equality case of (K) at signal `s` and level `z`: what `E1_facts` gives from
`k * E1 (A s z) = esum (c s z)`.  `c i` is the probability that `i` bids below `z`. -/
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

/-- **B73.**  Common-signal play with no regret value by value in a first-price auction with
`k+1 ≥ 2` bidders: every bidder bids the usual equilibrium bid of their type almost surely. -/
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


/-! ## The usual equilibrium as a play -/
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

/-! # Theorem L: the limit theorem for learners -/

section LimitSection
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace B73L
open B73 ProbabilityTheory

variable {k : ℕ} {B : ℝ}

/-- (type, bid). -/
abbrev X (B : ℝ) := Icc (0:ℝ) 1 × Icc (0:ℝ) B

/-- Laws of (type, bid) with the weak topology and its Borel sets. -/
def PX (B : ℝ) := ProbabilityMeasure (X B)

instance : TopologicalSpace (PX B) := inferInstanceAs (TopologicalSpace (ProbabilityMeasure (X B)))
instance : CompactSpace (PX B) := inferInstanceAs (CompactSpace (ProbabilityMeasure (X B)))
instance : TopologicalSpace.MetrizableSpace (PX B) :=
  inferInstanceAs (TopologicalSpace.MetrizableSpace (ProbabilityMeasure (X B)))
instance : SecondCountableTopology (PX B) := by
  letI := TopologicalSpace.metrizableSpaceMetric (PX B)
  infer_instance
instance : MeasurableSpace (PX B) := borel _
instance : BorelSpace (PX B) := ⟨rfl⟩

def PX.law (m : PX B) : ProbabilityMeasure (X B) := m
def PX.of (m : ProbabilityMeasure (X B)) : PX B := m

lemma cont_law : Continuous (PX.law (B := B)) := continuous_id

/-- The Borel sets of the weak topology make `m ↦ m` measurable as a measure. -/
lemma meas_toMeasure : Measurable (fun m : PX B => (m.law : Measure (X B))) := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (S := {U : Set (X B) | IsOpen U}) ?_ isPiSystem_isOpen (fun U hU => ?_)
  · exact BorelSpace.measurable_eq (α := X B)
  · refine LowerSemicontinuous.measurable ?_
    intro m y hy
    have h : (m.law : Measure (X B)) U ≤ liminf (fun m' : PX B => (m'.law : Measure (X B)) U) (𝓝 m) :=
      ProbabilityMeasure.le_liminf_measure_open_of_tendsto (cont_law.tendsto m) hU
    exact eventually_lt_of_lt_liminf (lt_of_lt_of_le hy h)

/-- A measurable family of probability measures is measurable into `PX`. -/
lemma meas_of {α : Type*} [MeasurableSpace α] (f : α → ProbabilityMeasure (X B))
    (hf : Measurable (fun a => (f a : Measure (X B)))) : Measurable (fun a => PX.of (f a)) := by
  obtain ⟨g, hg⟩ := TopologicalSpace.exists_dense_seq C(X B, ℝ)
  set E : PX B → (ℕ → ℝ) := fun m n => ∫ x, g n x ∂(m.law : Measure (X B)) with hE
  have Ec : Continuous E := by
    refine continuous_pi fun n => ?_
    exact (ProbabilityMeasure.continuous_integral_boundedContinuousFunction
      (BoundedContinuousFunction.mkOfCompact (g n))).comp cont_law
  have Einj : Function.Injective E := by
    intro m m' h
    have all : ∀ f : C(X B, ℝ), ∫ x, f x ∂(m.law : Measure (X B))
        = ∫ x, f x ∂(m'.law : Measure (X B)) := by
      intro f
      have cl : ∀ μ : Measure (X B), IsProbabilityMeasure μ →
          Continuous (fun f : C(X B, ℝ) => ∫ x, f x ∂μ) := by
        intro μ _
        have L : LipschitzWith 1 (fun f : C(X B, ℝ) => ∫ x, f x ∂μ) := by
          refine LipschitzWith.of_dist_le_mul fun a b => ?_
          have ia : Integrable (fun x => a x) μ :=
            (BoundedContinuousFunction.mkOfCompact a).integrable μ
          have ib : Integrable (fun x => b x) μ :=
            (BoundedContinuousFunction.mkOfCompact b).integrable μ
          rw [NNReal.coe_one, one_mul, dist_eq_norm, ← integral_sub ia ib]
          refine (norm_integral_le_of_norm_le_const (C := dist a b)
            (ae_of_all _ fun x => ?_)).trans_eq (by simp)
          rw [← dist_eq_norm]; exact ContinuousMap.dist_apply_le_dist x
        exact L.continuous
      refine congrFun (hg.equalizer (cl _ inferInstance) (cl _ inferInstance) ?_) f
      funext n; exact congrFun h n
    have : (m.law : Measure (X B)) = (m'.law : Measure (X B)) :=
      ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => all f.toContinuousMap
    exact Subtype.ext this
  have emb : MeasurableEmbedding E := (Ec.isClosedEmbedding Einj).measurableEmbedding
  refine emb.measurable_comp_iff.1 (measurable_pi_iff.2 fun n => ?_)
  have : StronglyMeasurable (fun a => ∫ x, g n x ∂(f a : Measure (X B))) := by
    let κ : Kernel α (X B) := ⟨fun a => (f a : Measure (X B)), hf⟩
    exact StronglyMeasurable.integral_kernel (κ := κ) (g n).continuous.stronglyMeasurable
  exact this.measurable

/-! ## The space of outcomes -/

abbrev Sig (k : ℕ) (B : ℝ) := Fin (k+1) → PX B
abbrev Z (k : ℕ) (B : ℝ) := Sig k B × (Fin (k+1) → X B)
abbrev Om (k : ℕ) (B : ℝ) := Z k B × Fin (k+1)

def pim (m : Sig k B) : Measure (Fin (k+1) → X B) := Measure.pi fun j => ((m j).law : Measure (X B))
instance (m : Sig k B) : IsProbabilityMeasure (pim m) := by unfold pim; infer_instance

/-- `m ↦ ∫ F(m, y) d(⊗ m)(y)`. -/
def Psi (F : C(Z k B, ℝ)) (m : Sig k B) : ℝ := ∫ y, F (m, y) ∂(pim m)

lemma Psi_cont (F : C(Z k B, ℝ)) : Continuous (Psi F) := by
  set c : C(Sig k B, C(Fin (k+1) → X B, ℝ)) := F.curry
  have pc : Continuous (fun m : Sig k B => ProbabilityMeasure.pi fun j => (m j).law) :=
    ProbabilityMeasure.continuous_pi.comp
      (continuous_pi fun j => cont_law.comp (continuous_apply j))
  refine continuous_iff_continuousAt.2 fun m0 => ?_
  have i : ∀ (m m' : Sig k B), Integrable (fun y => c m y) (pim m') := fun m m' =>
    (BoundedContinuousFunction.mkOfCompact (c m)).integrable _
  have t1 : Tendsto (fun m => ∫ y, c m y ∂(pim m) - ∫ y, c m0 y ∂(pim m)) (𝓝 m0) (𝓝 0) := by
    have d : Tendsto (fun m => dist (c m) (c m0)) (𝓝 m0) (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.1 (c.continuous.tendsto m0)
    refine squeeze_zero_norm (fun m => ?_) d
    rw [← integral_sub (i m m) (i m0 m)]
    refine (norm_integral_le_of_norm_le_const (C := dist (c m) (c m0))
      (ae_of_all _ fun y => ?_)).trans_eq (by simp)
    rw [← dist_eq_norm]; exact ContinuousMap.dist_apply_le_dist y
  have t2 : Tendsto (fun m => ∫ y, c m0 y ∂(pim m)) (𝓝 m0) (𝓝 (∫ y, c m0 y ∂(pim m0))) :=
    ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction
      (BoundedContinuousFunction.mkOfCompact (c m0))).comp pc).tendsto m0
  have := t1.add t2
  rw [zero_add] at this
  exact this.congr fun m => by
    show (∫ y, c m y ∂(pim m) - ∫ y, c m0 y ∂(pim m)) + ∫ y, c m0 y ∂(pim m) = Psi F m
    rw [sub_add_cancel]; rfl

/-! ## One play: its image in the outcome space -/

variable (hB : 0 ≤ B)

def cT (t : ℝ) : Icc (0:ℝ) 1 := projIcc (0:ℝ) 1 (zero_le_one' ℝ) t
def cB (hB : 0 ≤ B) (b : ℝ) : Icc (0:ℝ) B := projIcc 0 B hB b

lemma cT_meas : Measurable cT := (continuous_projIcc (h := zero_le_one' ℝ)).measurable
lemma cB_meas : Measurable (cB hB) := (continuous_projIcc (h := hB)).measurable
lemma cT_val {t : ℝ} (h : t ∈ Ioo (0:ℝ) 1) : (cT t : ℝ) = t := by
  rw [cT, projIcc_of_mem (zero_le_one' ℝ) (Ioo_subset_Icc_self h)]

section Stage
variable {S R : Type*} [MeasurableSpace S] [MeasurableSpace R] (G : Play k S R) (σ : Measure S)
  (ρ : Measure R) [IsProbabilityMeasure σ] [IsProbabilityMeasure ρ]

def pt (s : S) (j : Fin (k+1)) (y : ℝ × R) : X B := (cT y.1, cB hB (G.B j (s, y)))

lemma pt_meas (j : Fin (k+1)) : Measurable (fun a : S × (ℝ × R) => pt hB G a.1 j a.2) :=
  (cT_meas.comp measurable_snd.fst).prodMk ((cB_meas hB).comp (G.hBm j))

lemma pt_meas' (s : S) (j : Fin (k+1)) : Measurable (pt hB G s j) :=
  (pt_meas hB G j).comp measurable_prodMk_left

/-- Law of (type, bid) of bidder `j` given the signal. -/
def mlaw (s : S) (j : Fin (k+1)) : ProbabilityMeasure (X B) :=
  ⟨(ν ρ).map (pt hB G s j),
    (Measure.isProbabilityMeasure_map_iff (pt_meas' hB G s j).aemeasurable).2 inferInstance⟩

def msig (s : S) : Sig k B := fun j => PX.of (mlaw hB G ρ s j)

lemma msig_meas : Measurable (msig hB G ρ) := by
  refine measurable_pi_iff.2 fun j => meas_of _ ?_
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  have : (fun s => ((mlaw hB G ρ s j : ProbabilityMeasure (X B)) : Measure (X B)) A)
      = fun s => ν ρ (Prod.mk s ⁻¹' ((fun a : S × (ℝ × R) => pt hB G a.1 j a.2) ⁻¹' A)) := by
    funext s
    show (ν ρ).map (pt hB G s j) A = _
    rw [Measure.map_apply (pt_meas' hB G s j) hA]; rfl
  rw [this]
  exact measurable_measure_prodMk_left (pt_meas hB G j hA)

def Phi (ω : S × (Fin (k+1) → ℝ × R)) : Z k B :=
  (msig hB G ρ ω.1, fun j => pt hB G ω.1 j (ω.2 j))

lemma Phi_meas : Measurable (Phi hB G ρ) := by
  refine ((msig_meas hB G ρ).comp measurable_fst).prodMk (measurable_pi_iff.2 fun j => ?_)
  exact (pt_meas hB G j).comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))

/-- Given the signal, the pairs are independent with the laws `msig`. -/
lemma indep_int (F : C(Z k B, ℝ)) :
    ∫ ω, F (Phi hB G ρ ω) ∂(μ σ ρ k) = ∫ s, Psi F (msig hB G ρ s) ∂σ := by
  have i : Integrable (fun ω => F (Phi hB G ρ ω)) (μ σ ρ k) := by
    refine Integrable.of_bound
      (F.continuous.measurable.comp (Phi_meas hB G ρ)).aestronglyMeasurable
      ‖BoundedContinuousFunction.mkOfCompact F‖ (ae_of_all _ fun ω => ?_)
    exact (BoundedContinuousFunction.mkOfCompact F).norm_coe_le_norm _
  unfold μ at i ⊢
  rw [integral_prod _ i]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  have mp : (π ρ k).map (fun x j => pt hB G s j (x j)) = pim (msig hB G ρ s) := by
    unfold π pim
    have : ∀ j, IsProbabilityMeasure ((ν ρ).map (pt hB G s j)) := fun j =>
      (Measure.isProbabilityMeasure_map_iff (pt_meas' hB G s j).aemeasurable).2 inferInstance
    exact Measure.pi_map_pi fun j => (pt_meas' hB G s j).aemeasurable
  have m : Measurable (fun (x : Fin (k+1) → ℝ × R) j => pt hB G s j (x j)) :=
    measurable_pi_iff.2 fun j => (pt_meas' hB G s j).comp (measurable_pi_apply j)
  show ∫ x, F (msig hB G ρ s, fun j => pt hB G s j (x j)) ∂(π ρ k) = _
  unfold Psi
  beta_reduce
  rw [← mp, integral_map m.aemeasurable]
  exact (F.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable

/-- The law of (signal profile, types and bids, winner). -/
def lam : Measure (Om k B) :=
  ∑ w, ((μ σ ρ k).withDensity (fun ω => ENNReal.ofReal (G.q w ω))).map
    (fun ω => (Phi hB G ρ ω, w))

lemma lam_apply {A : Set (Om k B)} (hA : MeasurableSet A) :
    lam hB G σ ρ A = ∑ w, ∫⁻ ω, {ω | (Phi hB G ρ ω, w) ∈ A}.indicator
      (fun ω => ENNReal.ofReal (G.q w ω)) ω ∂(μ σ ρ k) := by
  unfold lam
  rw [Measure.finsetSum_apply]
  refine Finset.sum_congr rfl fun w _ => ?_
  have m : Measurable (fun ω => (Phi hB G ρ ω, w)) := (Phi_meas hB G ρ).prodMk measurable_const
  have pre : MeasurableSet {ω | (Phi hB G ρ ω, w) ∈ A} := m hA
  rw [Measure.map_apply m hA, show (fun ω => (Phi hB G ρ ω, w)) ⁻¹' A
    = {ω | (Phi hB G ρ ω, w) ∈ A} from rfl, withDensity_apply _ pre, lintegral_indicator pre]

lemma sum_q (ω : S × (Fin (k+1) → ℝ × R)) : ∑ w, ENNReal.ofReal (G.q w ω) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => G.hq0 i ω), G.hq1, ENNReal.ofReal_one]

lemma lam_full {A : Set (Om k B)} (hA : MeasurableSet A)
    (h : ∀ᵐ ω ∂(μ σ ρ k), ∀ w, G.q w ω ≠ 0 → (Phi hB G ρ ω, w) ∈ A) :
    lam hB G σ ρ A = 1 := by
  rw [lam_apply hB G σ ρ hA, ← lintegral_finsetSum]
  · rw [← show ∫⁻ _ : S × (Fin (k+1) → ℝ × R), (1:ℝ≥0∞) ∂(μ σ ρ k) = 1 by simp]
    refine lintegral_congr_ae (h.mono fun ω hω => ?_)
    show _ = 1
    rw [← sum_q G ω]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hq : G.q w ω = 0
    · simp [hq, indicator_apply]
    · rw [indicator_of_mem (show ω ∈ {ω | (Phi hB G ρ ω, w) ∈ A} from hω w hq)]
  · intro w _
    have m : Measurable (fun ω => (Phi hB G ρ ω, w)) := (Phi_meas hB G ρ).prodMk measurable_const
    exact (G.hqm w).ennreal_ofReal.indicator (m hA)

instance lam_prob : IsProbabilityMeasure (lam hB G σ ρ) :=
  ⟨lam_full hB G σ ρ MeasurableSet.univ (ae_of_all _ fun _ _ _ => mem_univ _)⟩

lemma lam_int {F : Om k B → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ x, |F x| ≤ C) :
    ∫ x, F x ∂(lam hB G σ ρ) = ∑ w, ∫ ω, G.q w ω * F (Phi hB G ρ ω, w) ∂(μ σ ρ k) := by
  have i : Integrable F (lam hB G σ ρ) :=
    Integrable.of_bound hF.aestronglyMeasurable C (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact hC x)
  unfold lam at i ⊢
  rw [integral_finsetSum_measure fun w _ => (integrable_finsetSum_measure.1 i) w (Finset.mem_univ w)]
  refine Finset.sum_congr rfl fun w _ => ?_
  have m : Measurable (fun ω => (Phi hB G ρ ω, w)) := (Phi_meas hB G ρ).prodMk measurable_const
  rw [integral_map m.aemeasurable hF.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (G.hqm w).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (G.hq0 w ω)]

/-- Forgetting the winner gives back the law of `Phi`. -/
lemma lam_int_fst {F : Z k B → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ x, |F x| ≤ C) :
    ∫ x, F x.1 ∂(lam hB G σ ρ) = ∫ ω, F (Phi hB G ρ ω) ∂(μ σ ρ k) := by
  rw [lam_int hB G σ ρ (F := fun x => F x.1) (hF.comp measurable_fst) (fun x => hC x.1),
    ← integral_finsetSum]
  · refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only
    rw [← Finset.sum_mul, G.hq1, one_mul]
  · intro w _
    refine Integrable.of_bound ((G.hqm w).mul
      (hF.comp (Phi_meas hB G ρ))).aestronglyMeasurable C (ae_of_all _ fun ω => ?_)
    rw [norm_mul, Real.norm_of_nonneg (G.hq0 w ω), Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (abs_nonneg _) (G.q_le_one w ω)).trans (hC _)

end Stage

end B73L
end
end LimitSection

section LimitSection2
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace B73L
open B73 ProbabilityTheory

variable {k : ℕ} {B : ℝ} (hB : 0 ≤ B)

/-! ## Payoff of a type -/

section Tower
variable {S R : Type*} [MeasurableSpace S] [MeasurableSpace R] (G : Play k S R) (σ : Measure S)
  (ρ : Measure R) [IsProbabilityMeasure σ] [IsProbabilityMeasure ρ]

def uval (V : ℝ → ℝ) (i : Fin (k+1)) (t : ℝ) : ℝ :=
  V t * (G.W σ ρ i t).toReal - (G.Pay σ ρ i t).toReal

lemma coord_pres (i : Fin (k+1)) :
    MeasurePreserving (fun ω : S × (Fin (k+1) → ℝ × R) => (ω.2 i).1) (μ σ ρ k) τ := by
  have h1 : MeasurePreserving (Prod.fst : ℝ × R → ℝ) (ν ρ) τ := by
    unfold ν; exact measurePreserving_fst
  have h2 := measurePreserving_eval (fun _ : Fin (k+1) => ν ρ) i
  have h3 : MeasurePreserving Prod.snd (μ σ ρ k) (π ρ k) := by
    unfold μ; exact measurePreserving_snd
  exact h1.comp (h2.comp h3)

lemma types_ae (i : Fin (k+1)) : ∀ᵐ ω ∂(μ σ ρ k), (ω.2 i).1 ∈ Ioo (0:ℝ) 1 :=
  (coord_pres σ ρ i).quasiMeasurePreserving.ae
    (ae_restrict_mem measurableSet_Ioo : ∀ᵐ t ∂τ, t ∈ Ioo (0:ℝ) 1)

variable (hBd : ∀ i y, G.B i y ≤ B)
include hBd

/-- `∫ f(t) u(t) dt = E[q_i f(t_i) (V(t_i) - b_i)]` -/
lemma tower {V f : ℝ → ℝ} (hVm : Measurable V) (hV : Integrable V τ) (hf : Measurable f) {M : ℝ}
    (hM : ∀ t, |f t| ≤ M) (i : Fin (k+1)) :
    Integrable (fun t => f t * uval G σ ρ V i t) τ ∧
    ∫ t, f t * uval G σ ρ V i t ∂τ
      = ∫ ω, G.q i ω * (f (ω.2 i).1 * (V (ω.2 i).1 - G.b i ω)) ∂(μ σ ρ k) := by
  set F : S × (Fin (k+1) → ℝ × R) → ℝ :=
    fun ω => G.q i ω * (f (ω.2 i).1 * (V (ω.2 i).1 - G.b i ω)) with hF
  have tm : Measurable (fun ω : S × (Fin (k+1) → ℝ × R) => (ω.2 i).1) :=
    ((measurable_pi_apply i).comp measurable_snd).fst
  have Fm : Measurable F := (G.hqm i).mul ((hf.comp tm).mul ((hVm.comp tm).sub (G.bm i)))
  have b0 : ∀ ω, 0 ≤ G.b i ω := fun ω => G.hB0 _ _
  have bB : ∀ ω, G.b i ω ≤ B := fun ω => hBd _ _
  have M0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have Fi : Integrable F (μ σ ρ k) := by
    have d : Integrable (fun ω : S × (Fin (k+1) → ℝ × R) => M * (|V (ω.2 i).1| + B)) (μ σ ρ k) :=
      (((coord_pres σ ρ i).integrable_comp_of_integrable hV).abs.add
        (integrable_const B)).const_mul M
    refine d.mono' Fm.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, hF]
    simp only
    rw [abs_mul, abs_mul, abs_of_nonneg (G.hq0 i ω)]
    have h1 : |V (ω.2 i).1 - G.b i ω| ≤ |V (ω.2 i).1| + B :=
      (abs_sub _ _).trans (by rw [abs_of_nonneg (b0 ω)]; linarith [bB ω])
    refine (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (G.q_le_one i ω)).trans ?_
    exact mul_le_mul (hM _) h1 (abs_nonneg _) M0
  have U := upd_pres_μ σ ρ i
  have Gi : Integrable (fun z : ℝ × (S × (Fin (k+1) → ℝ × R)) => F (upd i z.1 z.2))
      (τ.prod (μ σ ρ k)) := U.integrable_comp_of_integrable Fi
  have e : ∀ t : ℝ, f t * uval G σ ρ V i t = ∫ ω, F (upd i t ω) ∂(μ σ ρ k) := by
    intro t
    have um : Measurable (fun ω : S × (Fin (k+1) → ℝ × R) => upd i t ω) := by
      refine measurable_fst.prodMk (measurable_pi_iff.2 fun j => ?_)
      by_cases hj : j = i
      · subst hj
        simp only [upd, Function.update_self]
        exact measurable_const.prodMk (((measurable_pi_apply j).comp measurable_snd).snd)
      · simp only [upd, Function.update_of_ne hj]
        exact (measurable_pi_apply j).comp measurable_snd
    have qm : Measurable (fun ω => G.q i (upd i t ω)) := (G.hqm i).comp um
    have pm : Measurable (fun ω => G.q i (upd i t ω) * G.b i (upd i t ω)) :=
      qm.mul ((G.bm i).comp um)
    have qi : Integrable (fun ω => G.q i (upd i t ω)) (μ σ ρ k) :=
      Integrable.of_bound qm.aestronglyMeasurable 1 (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (G.hq0 _ _)]; exact G.q_le_one _ _)
    have pi : Integrable (fun ω => G.q i (upd i t ω) * G.b i (upd i t ω)) (μ σ ρ k) :=
      Integrable.of_bound pm.aestronglyMeasurable B (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (mul_nonneg (G.hq0 i (upd i t ω))
          (show 0 ≤ G.b i (upd i t ω) from G.hB0 _ _))]
        exact (mul_le_of_le_one_left (G.hB0 _ _) (G.q_le_one _ _)).trans (hBd _ _))
    have eW : (G.W σ ρ i t).toReal = ∫ ω, G.q i (upd i t ω) ∂(μ σ ρ k) := by
      rw [integral_eq_lintegral_of_nonneg_ae (f := fun ω => G.q i (upd i t ω))
        (ae_of_all _ fun ω => G.hq0 _ _) qm.aestronglyMeasurable]
      rfl
    have eP : (G.Pay σ ρ i t).toReal
        = ∫ ω, G.q i (upd i t ω) * G.b i (upd i t ω) ∂(μ σ ρ k) := by
      rw [integral_eq_lintegral_of_nonneg_ae
        (f := fun ω => G.q i (upd i t ω) * G.b i (upd i t ω))
        (ae_of_all _ fun ω => mul_nonneg (G.hq0 _ _) (G.hB0 _ _)) pm.aestronglyMeasurable]
      rfl
    have eF : (fun ω => F (upd i t ω)) = fun ω => f t * (V t * G.q i (upd i t ω)
        - G.q i (upd i t ω) * G.b i (upd i t ω)) := by
      funext ω
      have : ((upd i t ω).2 i).1 = t := by simp [upd]
      simp only [hF, this]; ring
    unfold uval
    rw [eW, eP, eF, integral_const_mul, integral_sub (qi.const_mul _) pi, integral_const_mul]
  constructor
  · exact Gi.integral_prod_left.congr (ae_of_all _ fun t => (e t).symm)
  rw [integral_congr_ae (ae_of_all _ e), ← integral_prod _ Gi]
  have := integral_map (μ := τ.prod (μ σ ρ k)) U.measurable.aemeasurable
    (f := F) Fm.aestronglyMeasurable
  rw [U.map_eq] at this
  exact this.symm

end Tower

/-! ## A nonnegativity test -/

lemma ae_nonneg_of_cont {h : ℝ → ℝ} (hi : Integrable h τ)
    (H : ∀ f : BoundedContinuousFunction ℝ ℝ, (∀ t, 0 ≤ f t) → (∀ t, f t ≤ 1) →
      0 ≤ ∫ t, f t * h t ∂τ) : ∀ᵐ t ∂τ, 0 ≤ h t := by
  set h' := hi.aestronglyMeasurable.mk h with hh'
  have eh : h =ᵐ[τ] h' := hi.aestronglyMeasurable.ae_eq_mk
  have hm : Measurable h' := hi.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hi' : Integrable h' τ := hi.congr eh
  set A : Set ℝ := {t | h' t < 0} with hA
  have Am : MeasurableSet A := measurableSet_lt hm measurable_const
  set I : ℝ → ℝ := A.indicator (fun _ => 1) with hI
  have Ii : Integrable I τ := (integrable_const (1:ℝ)).indicator Am
  have pick : ∀ n : ℕ, ∃ g : BoundedContinuousFunction ℝ ℝ,
      ∫ t, ‖I t - g t‖ ∂τ ≤ (1/2:ℝ)^n ∧ Integrable g τ := fun n =>
    Ii.exists_boundedContinuous_integral_sub_le (by positivity)
  choose g hg gi using pick
  let c : ℕ → BoundedContinuousFunction ℝ ℝ := fun n =>
    BoundedContinuousFunction.mkOfBound
      ⟨fun t => max 0 (min 1 (g n t)), by
        exact continuous_const.max (continuous_const.min (g n).continuous)⟩ 1
      (fun a b => by
        rw [Real.dist_eq, abs_sub_le_iff]
        constructor <;> simp only [ContinuousMap.coe_mk] <;>
          linarith [le_max_left (0:ℝ) (min 1 (g n a)), le_max_left (0:ℝ) (min 1 (g n b)),
            max_le (zero_le_one' ℝ) (min_le_left 1 (g n a)),
            max_le (zero_le_one' ℝ) (min_le_left 1 (g n b))])
  have cv : ∀ n t, c n t = max 0 (min 1 (g n t)) := fun n t => rfl
  have c0 : ∀ n t, 0 ≤ c n t := fun n t => le_max_left _ _
  have c1 : ∀ n t, c n t ≤ 1 := fun n t => by
    rw [cv]; exact max_le zero_le_one (min_le_left _ _)
  have close : ∀ n t, |c n t - I t| ≤ ‖I t - g n t‖ := by
    intro n t
    have I01 : I t = 0 ∨ I t = 1 := by
      by_cases h : t ∈ A
      · right; simp [hI, h]
      · left; simp [hI, h]
    rw [cv, Real.norm_eq_abs, abs_sub_comm (I t)]
    rcases I01 with h | h <;> rw [h]
    · rw [sub_zero, sub_zero, abs_of_nonneg (le_max_left _ _)]
      exact max_le (abs_nonneg _) ((min_le_right _ _).trans (le_abs_self _))
    · have a : max 0 (min 1 (g n t)) - 1 ≤ 0 := sub_nonpos.2 (max_le zero_le_one (min_le_left _ _))
      rw [abs_of_nonpos a]
      have b : min 1 (g n t) ≤ max 0 (min 1 (g n t)) := le_max_right _ _
      rcases le_total 1 (g n t) with h1 | h1
      · rw [min_eq_left h1] at b ⊢
        linarith [abs_nonneg (g n t - 1)]
      · rw [min_eq_right h1] at b ⊢
        rw [abs_of_nonpos (sub_nonpos.2 h1)]
        linarith
  have ae0 : ∀ᵐ t ∂τ, Tendsto (fun n => c n t) atTop (𝓝 (I t)) := by
    have meas : ∀ n, Measurable (fun t => ENNReal.ofReal |c n t - I t|) := fun n =>
      (((c n).continuous.measurable.sub (measurable_const.indicator Am)).abs).ennreal_ofReal
    have le : ∀ n, ∫⁻ t, ENNReal.ofReal |c n t - I t| ∂τ ≤ ENNReal.ofReal ((1/2:ℝ)^n) := by
      intro n
      have i1 : Integrable (fun t => ‖I t - g n t‖) τ := (Ii.sub (gi n)).norm
      refine (lintegral_mono fun t => ENNReal.ofReal_le_ofReal (close n t)).trans ?_
      rw [← ofReal_integral_eq_lintegral_ofReal i1 (ae_of_all _ fun t => norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hg n)
    have fin : ∫⁻ t, ∑' n, ENNReal.ofReal |c n t - I t| ∂τ ≠ ∞ := by
      rw [lintegral_tsum fun n => (meas n).aemeasurable]
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum le)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) summable_geometric_two]
      exact ENNReal.ofReal_ne_top
    filter_upwards [ae_lt_top (Measurable.tsum meas) fin] with t ht
    have z := ENNReal.tendsto_atTop_zero_of_tsum_ne_top ht.ne
    have z' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp z
    rw [ENNReal.toReal_zero] at z'
    have : Tendsto (fun n => |c n t - I t|) atTop (𝓝 0) :=
      z'.congr fun n => ENNReal.toReal_ofReal (abs_nonneg _)
    exact tendsto_iff_dist_tendsto_zero.2 (by simpa only [Real.dist_eq] using this)
  have lim : Tendsto (fun n => ∫ t, c n t * h' t ∂τ) atTop (𝓝 (∫ t, I t * h' t ∂τ)) := by
    refine tendsto_integral_of_dominated_convergence (fun t => ‖h' t‖)
      (fun n => ((c n).continuous.measurable.mul hm).aestronglyMeasurable) hi'.norm
      (fun n => ae_of_all _ fun t => ?_) (ae0.mono fun t ht => ht.mul_const _)
    rw [norm_mul, Real.norm_of_nonneg (c0 n t)]
    exact mul_le_of_le_one_left (norm_nonneg _) (c1 n t)
  have ge : 0 ≤ ∫ t, I t * h' t ∂τ := by
    refine ge_of_tendsto' lim fun n => ?_
    refine (H (c n) (c0 n) (c1 n)).trans_eq (integral_congr_ae (eh.mono fun t ht => ?_))
    show c n t * h t = c n t * h' t
    rw [ht]
  have np : ∀ t, I t * h' t ≤ 0 := by
    intro t
    by_cases h : t ∈ A
    · simp only [hI, indicator_of_mem h, one_mul]; exact le_of_lt h
    · simp [hI, indicator_of_notMem h]
  have Ih : Integrable (fun t => I t * h' t) τ := by
    refine (hi'.indicator Am).congr (ae_of_all _ fun t => ?_)
    by_cases h : t ∈ A
    · simp [hI, indicator_of_mem h]
    · simp [hI, indicator_of_notMem h]
  have zero : ∫ t, -(I t * h' t) ∂τ = 0 := by
    rw [integral_neg]
    have := integral_nonpos (μ := τ) (f := fun t => I t * h' t) np
    linarith
  have := (integral_eq_zero_iff_of_nonneg (f := fun t => -(I t * h' t))
    (fun t => neg_nonneg.2 (np t)) Ih.neg).1 zero
  filter_upwards [this, eh] with t ht he
  rw [he]
  by_contra hneg
  have hmem : t ∈ A := lt_of_not_ge hneg
  simp only [Pi.zero_apply, hI, indicator_of_mem hmem, one_mul, neg_eq_zero] at ht
  exact hneg ht.ge

end B73L
end
end LimitSection2

section LimitSection3
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace B73L
open B73 ProbabilityTheory

variable {k : ℕ} {B : ℝ}

/-- Stage games, their values, grids, errors and the no-regret condition. -/
structure Learn (hk : 1 ≤ k) (B : ℝ) (v : ℝ → ℝ) {S R : ℕ → Type*}
    [∀ n, MeasurableSpace (S n)] [∀ n, MeasurableSpace (R n)]
    (G : ∀ n, Play k (S n) (R n)) (σ : ∀ n, Measure (S n)) (ρ : ∀ n, Measure (R n))
    (V : ℕ → ℝ → ℝ) (Bn : ℕ → Set ℝ) (e : ℕ → Fin (k+1) → ℝ → ℝ) : Prop where
  value : Value v
  V_meas : ∀ n, Measurable (V n)
  V_int : ∀ n, Integrable (V n) τ
  V_nonneg : ∀ n, ∀ᵐ t ∂τ, 0 ≤ V n t
  V_lim : Tendsto (fun n => ∫ t, |V n t - v t| ∂τ) atTop (𝓝 0)
  grid_sub : ∀ n, Bn n ⊆ Icc 0 B
  grid_zero : ∀ n, (0:ℝ) ∈ Bn n
  grid_dense : ∀ d ∈ Icc (0:ℝ) (beta v k 1), ∃ dn : ℕ → ℝ,
    (∀ n, dn n ∈ Bn n ∧ d ≤ dn n) ∧ Tendsto dn atTop (𝓝 d)
  bids : ∀ n i y, (G n).B i y ∈ Bn n
  e_int : ∀ n i, Integrable (e n i) τ
  e_nonneg : ∀ n i, ∀ᵐ t ∂τ, 0 ≤ e n i t
  e_lim : ∀ i, Tendsto (fun n => ∫ t, e n i t ∂τ) atTop (𝓝 0)
  regret : ∀ n i, ∀ᵐ t ∂τ, ∀ d ∈ Bn n, d ≤ V n t →
    (V n t - d) * (G n).H (σ n) (ρ n) hk i d ≤ uval (G n) (σ n) (ρ n) (V n) i t + e n i t

/-- The bid as a continuous function on the outcome space. -/
def bidZ (j : Fin (k+1)) (z : Z k B) : ℝ := (z.2 j).2
def typZ (j : Fin (k+1)) (z : Z k B) : ℝ := (z.2 j).1
lemma bidZ_cont (j : Fin (k+1)) : Continuous (bidZ (B := B) j) :=
  continuous_subtype_val.comp (continuous_snd.comp ((continuous_apply j).comp continuous_snd))
lemma typZ_cont (j : Fin (k+1)) : Continuous (typZ (B := B) j) :=
  continuous_subtype_val.comp (continuous_fst.comp ((continuous_apply j).comp continuous_snd))

/-- All rivals of `i` bid below `d`. -/
def Obid (i : Fin (k+1)) (d : ℝ) : Set (Om k B) := {x | ∀ j, j ≠ i → bidZ j x.1 < d}

lemma Obid_open (i : Fin (k+1)) (d : ℝ) : IsOpen (Obid (B := B) i d) := by
  have : Obid (B := B) i d = ⋂ j, ⋂ (_ : j ≠ i), {x : Om k B | bidZ j x.1 < d} := by
    ext; simp [Obid]
  rw [this]
  exact isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
    isOpen_lt ((bidZ_cont j).comp continuous_fst) continuous_const

/-- The test function of the payoffs: `f(t_i) (g(t_i) - b_i)` on `{winner = i}`. -/
def hpay (f g : ℝ → ℝ) (i : Fin (k+1)) (x : Om k B) : ℝ :=
  if x.2 = i then f (typZ i x.1) * (g (typZ i x.1) - bidZ i x.1) else 0

lemma hpay_cont {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (i : Fin (k+1)) :
    Continuous (hpay (B := B) f g i) := by
  unfold hpay
  refine Continuous.if (fun x hx => ?_) ?_ continuous_const
  · have : IsClopen {x : Om k B | x.2 = i} :=
      (isClopen_discrete ({i} : Set (Fin (k+1)))).preimage continuous_snd
    rw [this.frontier_eq] at hx
    exact hx.elim
  · have t := (typZ_cont (B := B) i).comp (continuous_fst (Y := Fin (k+1)))
    have b := (bidZ_cont (B := B) i).comp (continuous_fst (Y := Fin (k+1)))
    exact (hf.comp t).mul ((hg.comp t).sub b)

variable (hB : 0 ≤ B)

section Stage
variable {S R : Type*} [MeasurableSpace S] [MeasurableSpace R] (G : Play k S R) (σ : Measure S)
  (ρ : Measure R) [IsProbabilityMeasure σ] [IsProbabilityMeasure ρ]
  (hBd : ∀ i y, G.B i y ∈ Icc 0 B)
include hBd

lemma cB_bid (s : S) (j : Fin (k+1)) (y : ℝ × R) : (cB hB (G.B j (s, y)) : ℝ) = G.B j (s, y) := by
  rw [cB, projIcc_of_mem hB (hBd _ _)]

lemma Phi_types : ∀ᵐ ω ∂(μ σ ρ k), ∀ j, typZ j (Phi hB G ρ ω) = (ω.2 j).1 := by
  refine ae_all_iff.2 fun j => (types_ae σ ρ j).mono fun ω h => ?_
  exact cT_val h

lemma Phi_bid (ω : S × (Fin (k+1) → ℝ × R)) (j : Fin (k+1)) :
    bidZ j (Phi hB G ρ ω) = G.b j ω := cB_bid hB G hBd _ _ _

lemma stage_H (hk : 1 ≤ k) (i : Fin (k+1)) (d : ℝ) :
    G.H σ ρ hk i d = (lam hB G σ ρ).real (Obid i d) := by
  have m : MeasurableSet (Obid (B := B) i d) := (Obid_open i d).measurableSet
  have e : ∀ (w : Fin (k+1)) (ω : S × (Fin (k+1) → ℝ × R)),
      (Phi hB G ρ ω, w) ∈ Obid i d ↔ G.M hk i ω < d := by
    intro w ω
    simp only [Obid, mem_setOf_eq, Phi_bid hB G ρ hBd, Play.M, Finset.sup'_lt_iff,
      Finset.mem_erase, Finset.mem_univ, and_true]
  have Mm : MeasurableSet {ω | G.M hk i ω < d} := measurableSet_lt (G.Mm hk i) measurable_const
  unfold Play.H Measure.real
  congr 1
  simp only [lam_apply hB G σ ρ m, e]
  rw [← lintegral_finsetSum]
  · rw [← lintegral_indicator_one Mm]
    refine lintegral_congr fun ω => ?_
    by_cases h : G.M hk i ω < d
    · simp only [indicator_apply, mem_setOf_eq, h, if_true, Pi.one_apply]
      exact (sum_q G ω).symm
    · simp [indicator_apply, h]
  · exact fun w _ => (G.hqm w).ennreal_ofReal.indicator Mm

/-- `E[q_i f(t_i) (g(t_i) - b_i)]` is the integral of `hpay` under `lam`. -/
lemma stage_pay {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {Mf Mg : ℝ}
    (hfM : ∀ t, |f t| ≤ Mf) (hgM : ∀ t, |g t| ≤ Mg) (i : Fin (k+1)) :
    ∫ x, hpay f g i x ∂(lam hB G σ ρ)
      = ∫ ω, G.q i ω * (f (ω.2 i).1 * (g (ω.2 i).1 - G.b i ω)) ∂(μ σ ρ k) := by
  have bound : ∀ x : Om k B, |hpay f g i x| ≤ Mf * (Mg + B) := by
    intro x
    have Mf0 : 0 ≤ Mf := (abs_nonneg _).trans (hfM 0)
    have Mg0 : 0 ≤ Mg := (abs_nonneg _).trans (hgM 0)
    unfold hpay
    split
    · rw [abs_mul]
      refine mul_le_mul (hfM _) ((abs_sub _ _).trans (add_le_add (hgM _) ?_)) (abs_nonneg _) Mf0
      have := (x.1.2 i).2.2
      rw [bidZ, abs_of_nonneg this.1]; exact this.2
    · rw [abs_zero]; exact mul_nonneg Mf0 (add_nonneg Mg0 hB)
  rw [lam_int hB G σ ρ (hpay_cont hf hg i).measurable bound, Finset.sum_eq_single i]
  · refine integral_congr_ae ((Phi_types hB G σ ρ hBd).mono fun ω h => ?_)
    simp only [hpay, if_true, h, Phi_bid hB G ρ hBd]
  · intro w _ hw
    simp [hpay, hw]
  · exact fun h => absurd (Finset.mem_univ i) h

/-- Replacing the value `V` by `g` costs at most `sup |f|` times the distance. -/
lemma value_swap {f V g : ℝ → ℝ} (hf : Measurable f) {Mf : ℝ} (hfM : ∀ t, |f t| ≤ Mf)
    (hVm : Measurable V) (hV : Integrable V τ) (hgm : Measurable g) (hg : Integrable g τ)
    (i : Fin (k+1)) :
    |∫ ω, G.q i ω * (f (ω.2 i).1 * (V (ω.2 i).1 - G.b i ω)) ∂(μ σ ρ k)
      - ∫ ω, G.q i ω * (f (ω.2 i).1 * (g (ω.2 i).1 - G.b i ω)) ∂(μ σ ρ k)|
      ≤ Mf * ∫ t, |V t - g t| ∂τ := by
  have Mf0 : 0 ≤ Mf := (abs_nonneg _).trans (hfM 0)
  have hBd' : ∀ i y, G.B i y ≤ B := fun i y => (hBd i y).2
  have tm : Measurable (fun ω : S × (Fin (k+1) → ℝ × R) => (ω.2 i).1) :=
    ((measurable_pi_apply i).comp measurable_snd).fst
  have int : ∀ W : ℝ → ℝ, Measurable W → Integrable W τ →
      Integrable (fun ω => G.q i ω * (f (ω.2 i).1 * (W (ω.2 i).1 - G.b i ω))) (μ σ ρ k) := by
    intro W Wm Wi
    have d : Integrable (fun ω : S × (Fin (k+1) → ℝ × R) => Mf * (|W (ω.2 i).1| + B)) (μ σ ρ k) :=
      (((coord_pres σ ρ i).integrable_comp_of_integrable Wi).abs.add
        (integrable_const B)).const_mul Mf
    refine d.mono' ((G.hqm i).mul ((hf.comp tm).mul
      ((Wm.comp tm).sub (G.bm i)))).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (G.hq0 i ω)]
    have h1 : |W (ω.2 i).1 - G.b i ω| ≤ |W (ω.2 i).1| + B := by
      refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
      rw [abs_of_nonneg (show 0 ≤ G.b i ω from G.hB0 _ _)]; exact hBd' _ _
    refine (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (G.q_le_one i ω)).trans ?_
    exact mul_le_mul (hfM _) h1 (abs_nonneg _) Mf0
  have dm : Measurable (fun t => |V t - g t|) := (hVm.sub hgm).abs
  have di : Integrable (fun t => |V t - g t|) τ := (hV.sub hg).abs
  have mp := coord_pres σ ρ i
  have tr : ∫ ω, |V (ω.2 i).1 - g (ω.2 i).1| ∂(μ σ ρ k) = ∫ t, |V t - g t| ∂τ := by
    have := integral_map (μ := μ σ ρ k) mp.measurable.aemeasurable
      (f := fun t => |V t - g t|) dm.aestronglyMeasurable
    rw [mp.map_eq] at this
    exact this.symm
  rw [← integral_sub (int V hVm hV) (int g hgm hg), ← tr, ← integral_const_mul,
    ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((mp.integrable_comp_of_integrable di).const_mul Mf)
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, show G.q i ω * (f (ω.2 i).1 * (V (ω.2 i).1 - G.b i ω))
      - G.q i ω * (f (ω.2 i).1 * (g (ω.2 i).1 - G.b i ω))
      = G.q i ω * (f (ω.2 i).1 * (V (ω.2 i).1 - g (ω.2 i).1)) by ring,
    abs_mul, abs_mul, abs_of_nonneg (G.hq0 i ω)]
  refine (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (G.q_le_one i ω)).trans ?_
  exact mul_le_mul_of_nonneg_right (hfM _) (abs_nonneg _)

end Stage

end B73L
end
end LimitSection3

section LimitSection4
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace B73L
open B73 ProbabilityTheory

variable {k : ℕ} {B : ℝ}

def coe2 (x : X B) : ℝ × ℝ := ((x.1 : ℝ), (x.2 : ℝ))
lemma coe2_meas : Measurable (coe2 (B := B)) :=
  measurable_fst.subtype_val.prodMk measurable_snd.subtype_val

/-- Law of a clamped uniform type. -/
def τX : Measure (Icc (0:ℝ) 1) := τ.map cT
instance : IsProbabilityMeasure τX :=
  (Measure.isProbabilityMeasure_map_iff cT_meas.aemeasurable).2 inferInstance

lemma τX_val : τX.map (fun t : Icc (0:ℝ) 1 => (t:ℝ)) = τ := by
  unfold τX
  rw [Measure.map_map measurable_subtype_coe cT_meas]
  refine (Measure.map_congr ?_).trans Measure.map_id
  exact (ae_restrict_mem measurableSet_Ioo : ∀ᵐ t ∂τ, t ∈ Ioo (0:ℝ) 1).mono fun t ht => cT_val ht

/-- `lam` as a point of the compact space of probability measures. -/
def lamP (hB : 0 ≤ B) {S R : Type*} [MeasurableSpace S] [MeasurableSpace R] (G : Play k S R)
    (σ : Measure S) (ρ : Measure R) [IsProbabilityMeasure σ] [IsProbabilityMeasure ρ] :
    ProbabilityMeasure (Om k B) := ⟨lam hB G σ ρ, inferInstance⟩

/-- **The limit.**  Stage games whose outcome laws converge. -/
theorem limit_core (hk : 1 ≤ k) (hB : 0 ≤ B) {v : ℝ → ℝ} {S R : ℕ → Type*}
    [∀ n, MeasurableSpace (S n)] [∀ n, MeasurableSpace (R n)]
    {G : ∀ n, Play k (S n) (R n)} {σ : ∀ n, Measure (S n)} {ρ : ∀ n, Measure (R n)}
    [∀ n, IsProbabilityMeasure (σ n)] [∀ n, IsProbabilityMeasure (ρ n)]
    {V : ℕ → ℝ → ℝ} {Bn : ℕ → Set ℝ} {e : ℕ → Fin (k+1) → ℝ → ℝ}
    (h : Learn hk B v G σ ρ V Bn e) (Λ : ProbabilityMeasure (Om k B))
    (hΛ : Tendsto (fun n => lamP hB (G n) (σ n) (ρ n)) atTop (𝓝 Λ)) :
    ∀ i, Tendsto (fun n => ∫ ω, |(G n).b i ω - beta v k (ω.2 i).1| ∂(μ (σ n) (ρ n) k))
      atTop (𝓝 0) := by
  have hv := h.value
  have hBd : ∀ n i y, (G n).B i y ∈ Icc 0 B := fun n i y => h.grid_sub n (h.bids n i y)
  set L : Measure (Om k B) := (Λ : Measure (Om k B)) with hL
  -- (A) weak convergence
  have weak : ∀ F : Om k B → ℝ, Continuous F →
      Tendsto (fun n => ∫ x, F x ∂(lam hB (G n) (σ n) (ρ n))) atTop (𝓝 (∫ x, F x ∂L)) := by
    intro F hF
    exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hΛ)
      (BoundedContinuousFunction.mkOfCompact ⟨F, hF⟩)
  -- (B) independence passes to the limit
  have indep : ∀ F : C(Z k B, ℝ), ∫ x, F x.1 ∂L = ∫ x, Psi F x.1.1 ∂L := by
    intro F
    have PF : Continuous (fun x : Om k B => Psi F x.1.1) :=
      (Psi_cont F).comp (continuous_fst.comp continuous_fst)
    have t1 := weak (fun x => F x.1) (F.continuous.comp continuous_fst)
    have t2 := weak (fun x => Psi F x.1.1) PF
    refine tendsto_nhds_unique t1 (t2.congr fun n => ?_)
    have bF : ∀ z, |F z| ≤ ‖BoundedContinuousFunction.mkOfCompact F‖ := fun z =>
      (BoundedContinuousFunction.mkOfCompact F).norm_coe_le_norm z
    have PFm : Measurable (fun z : Z k B => Psi F z.1) := ((Psi_cont F).comp continuous_fst).measurable
    have bP : ∀ z : Z k B, |Psi F z.1| ≤ ‖BoundedContinuousFunction.mkOfCompact F‖ := by
      intro z
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le_const (ae_of_all _ fun y => ?_)).trans_eq
        (show _ * (pim z.1).real univ = _ by rw [probReal_univ, mul_one])
      rw [Real.norm_eq_abs]; exact bF _
    rw [lam_int_fst hB (G n) (σ n) (ρ n) (F := fun z => Psi F z.1) PFm bP,
      lam_int_fst hB (G n) (σ n) (ρ n) (F := F) F.continuous.measurable bF, indep_int]
    show ∫ ω, Psi F (msig hB (G n) (ρ n) ω.1) ∂(μ (σ n) (ρ n) k) = _
    have mp : MeasurePreserving Prod.fst (μ (σ n) (ρ n) k) (σ n) := by
      unfold μ; exact measurePreserving_fst
    have m : Measurable (fun s => Psi F (msig hB (G n) (ρ n) s)) :=
      (Psi_cont F).measurable.comp (msig_meas hB (G n) (ρ n))
    have := integral_map (μ := μ (σ n) (ρ n) k) mp.measurable.aemeasurable
      (f := fun s => Psi F (msig hB (G n) (ρ n) s)) m.aestronglyMeasurable
    rw [mp.map_eq] at this
    exact this.symm
  -- (C) types are uniform given the signal
  set U : Set (Sig k B) := {m | ∀ j, ((m j).law).map Prod.fst
    = (⟨τX, inferInstance⟩ : ProbabilityMeasure (Icc (0:ℝ) 1))} with hU
  have Uc : IsClosed U := by
    have : U = ⋂ j, {m : Sig k B | ((m j).law).map Prod.fst
        = (⟨τX, inferInstance⟩ : ProbabilityMeasure (Icc (0:ℝ) 1))} := by
      ext; simp [hU]
    rw [this]
    refine isClosed_iInter fun j => isClosed_eq ?_ continuous_const
    exact (ProbabilityMeasure.continuous_map continuous_fst).comp
      (cont_law.comp (continuous_apply j))
  have stageU : ∀ n s, msig hB (G n) (ρ n) s ∈ U := by
    intro n s j
    refine Subtype.ext ?_
    show ((ν (ρ n)).map (pt hB (G n) s j)).map Prod.fst = τX
    rw [Measure.map_map measurable_fst (pt_meas' hB (G n) s j)]
    have : Prod.fst ∘ pt hB (G n) s j = cT ∘ Prod.fst := rfl
    rw [this, ← Measure.map_map cT_meas measurable_fst]
    unfold τX ν
    rw [show (τ.prod (ρ n)).map Prod.fst = τ from (measurePreserving_fst).map_eq]
  have closed_full : ∀ C : Set (Om k B), IsClosed C →
      (∀ n, lam hB (G n) (σ n) (ρ n) C = 1) → ∀ᵐ x ∂L, x ∈ C := by
    intro C Cc h1
    have := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hΛ Cc
    have e : (fun n => (lamP hB (G n) (σ n) (ρ n) : Measure (Om k B)) C) = fun _ => 1 := funext h1
    rw [e, limsup_const] at this
    rw [ae_iff]
    exact (prob_compl_eq_zero_iff Cc.measurableSet).2 (le_antisymm prob_le_one this)
  have LU : ∀ᵐ x ∂L, x.1.1 ∈ U := by
    have Cc : IsClosed ((fun x : Om k B => x.1.1) ⁻¹' U) :=
      Uc.preimage (continuous_fst.comp continuous_fst)
    exact closed_full _ Cc fun n => lam_full hB (G n) (σ n) (ρ n) Cc.measurableSet
      (ae_of_all _ fun ω _ _ => stageU n ω.1)
  -- (D) a highest bidder wins
  set Cw : Set (Om k B) := {x | ∀ j, bidZ j x.1 ≤ bidZ x.2 x.1} with hCw
  have Cwc : IsClosed Cw := by
    have : Cw = ⋃ w : Fin (k+1), {x : Om k B | x.2 = w} ∩ ⋂ j, {x | bidZ j x.1 ≤ bidZ w x.1} := by
      ext x
      simp only [hCw, mem_setOf_eq, mem_iUnion, mem_inter_iff, mem_iInter]
      exact ⟨fun h => ⟨x.2, rfl, h⟩, fun ⟨w, e, h⟩ => e ▸ h⟩
    rw [this]
    refine isClosed_iUnion_of_finite fun w => IsClosed.inter ?_ (isClosed_iInter fun j => ?_)
    · exact isClosed_eq continuous_snd continuous_const
    · exact isClosed_le ((bidZ_cont j).comp continuous_fst) ((bidZ_cont w).comp continuous_fst)
  have LC : ∀ᵐ x ∂L, x ∈ Cw := by
    refine closed_full _ Cwc fun n => lam_full hB (G n) (σ n) (ρ n) Cwc.measurableSet
      (ae_of_all _ fun ω w hw j => ?_)
    show bidZ j (Phi hB (G n) (ρ n) ω) ≤ bidZ w (Phi hB (G n) (ρ n) ω)
    rw [Phi_bid hB (G n) (ρ n) (hBd n), Phi_bid hB (G n) (ρ n) (hBd n)]
    exact (G n).hqw w ω hw j
  -- the winner as a density
  set Lz : Measure (Z k B) := L.map Prod.fst with hLz
  have : IsProbabilityMeasure Lz :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  have Sw : ∀ w : Fin (k+1), MeasurableSet {x : Om k B | x.2 = w} := fun w =>
    measurable_snd (measurableSet_singleton w)
  set Lw : Fin (k+1) → Measure (Z k B) := fun w => (L.restrict {x | x.2 = w}).map Prod.fst with hLw
  have Lwle : ∀ w, Lw w ≤ Lz := fun w => Measure.map_mono Measure.restrict_le_self measurable_fst
  have Lwfin : ∀ w, IsFiniteMeasure (Lw w) := fun w => isFiniteMeasure_of_le Lz (Lwle w)
  set g : Fin (k+1) → Z k B → ℝ≥0∞ := fun w => (Lw w).rnDeriv Lz with hg
  have gm : ∀ w, Measurable (g w) := fun w => Measure.measurable_rnDeriv _ _
  have gd : ∀ w, Lz.withDensity (g w) = Lw w := fun w =>
    Measure.withDensity_rnDeriv_eq _ _ (Measure.absolutelyContinuous_of_le (Lwle w))
  have Lwsum : ∑ w, Lw w = Lz := by
    refine Measure.ext fun A hA => ?_
    rw [Measure.finsetSum_apply, hLz, Measure.map_apply measurable_fst hA]
    have : ∀ w, Lw w A = L (Prod.fst ⁻¹' A ∩ {x | x.2 = w}) := fun w => by
      rw [hLw]; simp only
      rw [Measure.map_apply measurable_fst hA, Measure.restrict_apply (measurable_fst hA)]
    simp only [this]
    rw [← tsum_fintype (L := SummationFilter.unconditional _), ← measure_iUnion]
    · congr 1; ext x; simp
    · intro a b hab
      refine Set.disjoint_left.2 fun x hx hy => hab ?_
      exact hx.2.symm.trans hy.2
    · exact fun w => (measurable_fst hA).inter (Sw w)
  have gsum : ∀ᵐ z ∂Lz, ∑ w, g w z = 1 := by
    have m : Measurable (fun z => ∑ w, g w z) := Finset.measurable_sum _ fun w _ => gm w
    have e : Lz.withDensity (fun z => ∑ w, g w z) = Lz.withDensity 1 := by
      rw [withDensity_one]
      refine Measure.ext fun A hA => ?_
      rw [withDensity_apply _ hA, lintegral_finsetSum _ fun w _ => gm w]
      conv_rhs => rw [← Lwsum, Measure.finsetSum_apply]
      exact Finset.sum_congr rfl fun w _ => by rw [← gd w, withDensity_apply _ hA]
    exact (withDensity_eq_iff m.aemeasurable aemeasurable_const (by
      rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, e, withDensity_one]
      exact measure_ne_top _ _)).1 e
  have gwin : ∀ w, ∀ᵐ z ∂Lz, g w z ≠ 0 → ∀ j, bidZ j z ≤ bidZ w z := by
    intro w
    set N : Set (Z k B) := {z | ¬ ∀ j, bidZ j z ≤ bidZ w z} with hN
    have Nm : MeasurableSet N := by
      have : N = (⋂ j, {z | bidZ j z ≤ bidZ w z})ᶜ := by ext; simp [hN]
      rw [this]
      exact (MeasurableSet.iInter fun j => measurableSet_le (bidZ_cont j).measurable
        (bidZ_cont w).measurable).compl
    have z0 : Lw w N = 0 := by
      rw [hLw]; simp only
      rw [Measure.map_apply measurable_fst Nm, Measure.restrict_apply (measurable_fst Nm)]
      refine measure_mono_null (fun x hx => ?_) (ae_iff.1 LC)
      intro hc
      exact hx.1 fun j => by
        have := hc j
        rwa [hx.2] at this
    rw [← gd w, withDensity_apply _ Nm, setLIntegral_eq_zero_iff Nm (gm w)] at z0
    filter_upwards [z0] with z hz hg0
    by_contra hcon
    exact hg0 (hz hcon)
  -- (E) representation of the bids by a uniform variable
  have κex : ∀ i : Fin (k+1), ∃ f : Sig k B × ℝ → unitInterval → ℝ,
      Measurable (Function.uncurry f) ∧ ∀ m ∈ U,
        (τ.prod (volume : Measure unitInterval)).map (fun y => (y.1, f (m, y.1) y.2))
          = ((m i).law : Measure (X B)).map coe2 := by
    intro i
    have km : Measurable (fun m : Sig k B => ((m i).law : Measure (X B)).map coe2) :=
      (Measure.measurable_map _ coe2_meas).comp (meas_toMeasure.comp (measurable_pi_apply i))
    set κ : Kernel (Sig k B) (ℝ × ℝ) := ⟨fun m => ((m i).law : Measure (X B)).map coe2, km⟩ with hκ
    have : IsMarkovKernel κ := ⟨fun m =>
      (Measure.isProbabilityMeasure_map_iff coe2_meas.aemeasurable).2 inferInstance⟩
    obtain ⟨f, fm, fmap⟩ := Kernel.exists_measurable_map_eq_unitInterval κ.condKernel
    refine ⟨f, fm, fun m hm => ?_⟩
    have fst : κ.fst m = τ := by
      rw [Kernel.fst_apply]
      show (((m i).law : Measure (X B)).map coe2).map Prod.fst = τ
      rw [Measure.map_map measurable_fst coe2_meas]
      have : Prod.fst ∘ coe2 (B := B) = (fun t : Icc (0:ℝ) 1 => (t:ℝ)) ∘ Prod.fst := rfl
      rw [this, ← Measure.map_map measurable_subtype_coe measurable_fst]
      have e := congrArg (fun p : ProbabilityMeasure (Icc (0:ℝ) 1) => (p : Measure (Icc (0:ℝ) 1)))
        (hm i)
      change ((m i).law : Measure (X B)).map Prod.fst = τX at e
      rw [e, τX_val]
    have mm : Measurable (fun y : ℝ × unitInterval => (y.1, f (m, y.1) y.2)) :=
      measurable_fst.prodMk (fm.comp ((measurable_const.prodMk measurable_fst).prodMk
        measurable_snd))
    refine Measure.ext fun A hA => ?_
    rw [Measure.map_apply mm hA, Measure.prod_apply (mm hA)]
    have d : κ.fst ⊗ₖ κ.condKernel = κ := κ.disintegrate κ.condKernel
    show _ = κ m A
    conv_rhs => rw [← d]
    rw [Kernel.compProd_apply hA, fst]
    refine lintegral_congr fun t => ?_
    rw [← fmap (m, t), Measure.map_apply (show Measurable (f (m, t)) from
      fm.comp (measurable_const.prodMk measurable_id)) (measurable_prodMk_left hA)]
    rfl
  choose f fm fmap using κex
  -- the limit play
  set Bst : Fin (k+1) → Sig k B × (ℝ × unitInterval) → ℝ :=
    fun i a => (cB hB (f i (a.1, a.2.1) a.2.2) : ℝ) with hBst
  have Bm : ∀ i, Measurable (Bst i) := fun i =>
    measurable_subtype_coe.comp ((cB_meas hB).comp
      ((fm i).comp ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)))
  have B01 : ∀ i a, Bst i a ∈ Icc 0 B := fun i a => (cB hB _).2
  set Phi' : Sig k B × (Fin (k+1) → ℝ × unitInterval) → Z k B :=
    fun ω => (ω.1, fun j => (cT (ω.2 j).1, cB hB (Bst j (ω.1, ω.2 j)))) with hPhi'
  have Phim : Measurable Phi' := by
    refine measurable_fst.prodMk (measurable_pi_iff.2 fun j => ?_)
    have m2 : Measurable (fun ω : Sig k B × (Fin (k+1) → ℝ × unitInterval) => ω.2 j) :=
      (measurable_pi_apply j).comp measurable_snd
    exact (cT_meas.comp m2.fst).prodMk
      ((cB_meas hB).comp ((Bm j).comp (measurable_fst.prodMk m2)))
  have bid' : ∀ ω j, bidZ j (Phi' ω) = Bst j (ω.1, ω.2 j) := fun ω j => by
    show (cB hB (Bst j (ω.1, ω.2 j)) : ℝ) = _
    rw [cB, projIcc_of_mem hB (B01 _ _)]
  -- its winner
  set Good : Set (Z k B) := {z | ∑ w, g w z = 1 ∧ ∀ w, g w z ≠ 0 → ∀ j, bidZ j z ≤ bidZ w z}
    with hGood
  set Top : Fin (k+1) → Set (Z k B) := fun w => {z | ∀ j, bidZ j z ≤ bidZ w z} with hTop
  set Arg : Fin (k+1) → Set (Z k B) := fun w => Top w ∩ {z | ∀ i < w, z ∉ Top i} with hArg
  have Topm : ∀ w, MeasurableSet (Top w) := fun w => by
    have : Top w = ⋂ j, {z | bidZ j z ≤ bidZ w z} := by ext; simp [hTop]
    rw [this]
    exact MeasurableSet.iInter fun j => measurableSet_le (bidZ_cont j).measurable
      (bidZ_cont w).measurable
  have Argm : ∀ w, MeasurableSet (Arg w) := fun w => by
    have : {z : Z k B | ∀ i < w, z ∉ Top i} = ⋂ i, ⋂ (_ : i < w), (Top i)ᶜ := by ext; simp
    rw [hArg]; simp only; rw [this]
    exact (Topm w).inter (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => (Topm i).compl)
  have Goodm : MeasurableSet Good := by
    have : Good = {z | ∑ w, g w z = 1} ∩ ⋂ w, ({z | g w z = 0} ∪ Top w) := by
      ext z
      simp only [hGood, hTop, mem_setOf_eq, mem_inter_iff, mem_iInter, mem_union]
      refine and_congr_right fun _ => forall_congr' fun w => ?_
      exact or_iff_not_imp_left.symm
    rw [this]
    exact (measurableSet_eq_fun (Finset.measurable_sum _ fun w _ => gm w) measurable_const).inter
      (MeasurableSet.iInter fun w => (gm w (measurableSet_singleton 0)).union (Topm w))
  have argsum : ∀ z, ∑ w, (Arg w).indicator (fun _ => (1:ℝ)) z = 1 := by
    intro z
    classical
    set T : Finset (Fin (k+1)) := Finset.univ.filter (fun w => z ∈ Top w) with hT
    have Tne : T.Nonempty := by
      obtain ⟨w, _, hw⟩ := Finset.exists_max_image Finset.univ (fun j => bidZ j z)
        Finset.univ_nonempty
      exact ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j => hw j (Finset.mem_univ _)⟩⟩
    set w0 := T.min' Tne with hw0
    have m0 : z ∈ Arg w0 := by
      refine ⟨(Finset.mem_filter.1 (T.min'_mem Tne)).2, fun i hi hm => ?_⟩
      exact absurd (T.min'_le i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hm⟩)) (not_le.2 hi)
    rw [Finset.sum_eq_single w0]
    · rw [indicator_of_mem m0]
    · intro w _ hw
      refine indicator_of_notMem (fun hm => hw ?_) _
      rcases lt_trichotomy w w0 with h | h | h
      · exact absurd hm.1 (m0.2 w h)
      · exact h
      · exact absurd m0.1 (hm.2 w0 h)
    · exact fun h => absurd (Finset.mem_univ _) h
  classical
  set qf : Fin (k+1) → Z k B → ℝ := fun w z =>
    if z ∈ Good then (g w z).toReal else (Arg w).indicator (fun _ => (1:ℝ)) z with hqf
  have qfm : ∀ w, Measurable (qf w) := fun w =>
    Measurable.ite Goodm (gm w).ennreal_toReal (measurable_const.indicator (Argm w))
  have qf0 : ∀ w z, 0 ≤ qf w z := fun w z => by
    simp only [hqf]; split
    · exact ENNReal.toReal_nonneg
    · exact indicator_nonneg (fun _ _ => zero_le_one) _
  have qf1 : ∀ z, ∑ w, qf w z = 1 := fun z => by
    by_cases hz : z ∈ Good
    · simp only [hqf, if_pos hz]
      rw [← ENNReal.toReal_sum, hz.1, ENNReal.toReal_one]
      intro w _
      exact ne_top_of_le_ne_top ENNReal.one_ne_top
        (hz.1 ▸ Finset.single_le_sum (f := fun w => g w z) (fun _ _ => zero_le) (Finset.mem_univ w))
    · simp only [hqf, if_neg hz]; exact argsum z
  have qfw : ∀ w z, qf w z ≠ 0 → ∀ j, bidZ j z ≤ bidZ w z := fun w z hq j => by
    by_cases hz : z ∈ Good
    · simp only [hqf, if_pos hz] at hq
      exact hz.2 w (fun h0 => hq (by rw [h0, ENNReal.toReal_zero])) j
    · simp only [hqf, if_neg hz] at hq
      exact (mem_of_indicator_ne_zero hq).1 j
  set Gs : Play k (Sig k B) unitInterval :=
    { B := Bst
      hBm := Bm
      hB0 := fun i a => (B01 i a).1
      q := fun w ω => qf w (Phi' ω)
      hqm := fun w => (qfm w).comp Phim
      hq0 := fun w ω => qf0 w _
      hq1 := fun ω => qf1 _
      hqw := fun w ω hq j => by
        have := qfw w (Phi' ω) hq j
        rwa [bid', bid'] at this } with hGs
  set σs : Measure (Sig k B) := L.map (fun x => x.1.1) with hσs
  have : IsProbabilityMeasure σs :=
    (Measure.isProbabilityMeasure_map_iff (measurable_fst.comp measurable_fst).aemeasurable).2
      inferInstance
  set ρs : Measure unitInterval := volume with hρs
  have : IsProbabilityMeasure ρs := by rw [hρs]; infer_instance
  have σU : ∀ᵐ s ∂σs, s ∈ U :=
    (ae_map_iff (measurable_fst.comp measurable_fst).aemeasurable Uc.measurableSet).2 LU
  have Bsm : ∀ i, ∀ y, Gs.B i y ∈ Icc 0 B := fun i y => B01 i y
  -- given a uniform signal value, the limit play has that profile
  have msig_s : ∀ s ∈ U, msig hB Gs ρs s = s := by
    intro s hs
    funext j
    refine Subtype.ext ?_
    show (ν ρs).map (pt hB Gs s j) = ((s j).law : Measure (X B))
    set cl : ℝ × ℝ → X B := fun p => (cT p.1, cB hB p.2) with hcl
    have clm : Measurable cl := (cT_meas.comp measurable_fst).prodMk ((cB_meas hB).comp measurable_snd)
    have rep : Measurable (fun y : ℝ × unitInterval => (y.1, f j (s, y.1) y.2)) :=
      measurable_fst.prodMk ((fm j).comp ((measurable_const.prodMk measurable_fst).prodMk
        measurable_snd))
    have e : pt hB Gs s j = cl ∘ (fun y : ℝ × unitInterval => (y.1, f j (s, y.1) y.2)) := by
      funext y
      refine Prod.ext rfl ?_
      show cB hB (Bst j (s, y)) = cB hB (f j (s, y.1) y.2)
      exact projIcc_val hB _
    rw [e, ← Measure.map_map clm rep]
    show ((τ.prod (volume : Measure unitInterval)).map _).map cl = _
    rw [fmap j s hs, Measure.map_map clm coe2_meas]
    have : cl ∘ coe2 = id := by
      funext x
      refine Prod.ext ?_ ?_
      · exact projIcc_val (zero_le_one' ℝ) x.1
      · exact projIcc_val hB x.2
    rw [this, Measure.map_id]
  have Phi_eq : ∀ᵐ ω ∂(μ σs ρs k), Phi hB Gs ρs ω = Phi' ω := by
    have mp : MeasurePreserving Prod.fst (μ σs ρs k) σs := by
      unfold μ; exact measurePreserving_fst
    exact (mp.quasiMeasurePreserving.ae σU).mono fun ω hω => by
      unfold Phi
      rw [msig_s _ hω]
      rfl
  -- the law of the limit play is the limit law
  have lawz : (μ σs ρs k).map Phi' = Lz := by
    have : IsProbabilityMeasure ((μ σs ρs k).map Phi') :=
      (Measure.isProbabilityMeasure_map_iff Phim.aemeasurable).2 inferInstance
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun F => ?_
    set F' : C(Z k B, ℝ) := F.toContinuousMap with hF'
    have Fc : Continuous F' := F'.continuous
    show ∫ z, F' z ∂((μ σs ρs k).map Phi') = ∫ z, F' z ∂Lz
    rw [integral_map Phim.aemeasurable Fc.aestronglyMeasurable,
      integral_map measurable_fst.aemeasurable Fc.aestronglyMeasurable, indep F']
    rw [show ∫ ω, F' (Phi' ω) ∂(μ σs ρs k) = ∫ ω, F' (Phi hB Gs ρs ω) ∂(μ σs ρs k) from
      integral_congr_ae (Phi_eq.mono fun ω h => by simp only [h]), indep_int,
      show ∫ s, Psi F' (msig hB Gs ρs s) ∂σs = ∫ s, Psi F' s ∂σs from
      integral_congr_ae (σU.mono fun s hs => by simp only [msig_s s hs])]
    rw [hσs]
    exact integral_map (measurable_fst.comp measurable_fst).aemeasurable
      (Psi_cont F').aestronglyMeasurable
  have push : ∀ᵐ ω ∂(μ σs ρs k), Phi' ω ∈ Good := by
    have : ∀ᵐ z ∂Lz, z ∈ Good := by
      filter_upwards [gsum, ae_all_iff.2 gwin] with z h1 h2 using ⟨h1, h2⟩
    rw [← lawz] at this
    exact (ae_map_iff Phim.aemeasurable Goodm).1 this
  -- expectations with the winner weight
  have winint : ∀ (F : Z k B → ℝ), Continuous F → ∀ i,
      ∫ ω, Gs.q i ω * F (Phi' ω) ∂(μ σs ρs k) = ∫ x, {x : Om k B | x.2 = i}.indicator
        (fun x => F x.1) x ∂L := by
    intro F Fc i
    have e1 : ∫ ω, Gs.q i ω * F (Phi' ω) ∂(μ σs ρs k)
        = ∫ ω, (g i (Phi' ω)).toReal * F (Phi' ω) ∂(μ σs ρs k) := by
      refine integral_congr_ae (push.mono fun ω h => ?_)
      show qf i (Phi' ω) * _ = _
      simp only [hqf, if_pos h]
    have m : Measurable (fun z => (g i z).toReal * F z) := (gm i).ennreal_toReal.mul Fc.measurable
    have e2 := integral_map (μ := μ σs ρs k) Phim.aemeasurable
      (f := fun z => (g i z).toReal * F z) m.aestronglyMeasurable
    rw [lawz] at e2
    have e3 : ∫ z, F z ∂(Lw i) = ∫ z, (g i z).toReal * F z ∂Lz := by
      rw [← gd i, integral_withDensity_eq_integral_toReal_smul (gm i)
        (Measure.rnDeriv_lt_top _ _)]
      rfl
    rw [e1, ← e2, ← e3]
    have e4 := integral_map (μ := L.restrict {x | x.2 = i}) measurable_fst.aemeasurable
      (f := F) Fc.aestronglyMeasurable
    rw [integral_indicator (Sw i)]
    exact e4
  have limpay : ∀ (f0 g0 : ℝ → ℝ), Continuous f0 → Continuous g0 → ∀ i,
      ∫ x, hpay f0 g0 i x ∂L
        = ∫ ω, Gs.q i ω * (f0 (ω.2 i).1 * (g0 (ω.2 i).1 - Gs.b i ω)) ∂(μ σs ρs k) := by
    intro f0 g0 fc gc i
    set F : Z k B → ℝ := fun z => f0 (typZ i z) * (g0 (typZ i z) - bidZ i z) with hF
    have Fc : Continuous F := (fc.comp (typZ_cont i)).mul ((gc.comp (typZ_cont i)).sub (bidZ_cont i))
    have e : (hpay f0 g0 i : Om k B → ℝ) = {x : Om k B | x.2 = i}.indicator (fun x => F x.1) := by
      funext x
      by_cases h : x.2 = i
      · rw [indicator_of_mem (show x ∈ {x : Om k B | x.2 = i} from h)]; simp [hpay, h, hF]
      · rw [indicator_of_notMem (show x ∉ {x : Om k B | x.2 = i} from h)]; simp [hpay, h]
    rw [e, ← winint F Fc i]
    refine integral_congr_ae ((types_ae σs ρs i).mono fun ω h => ?_)
    have t : typZ i (Phi' ω) = (ω.2 i).1 := cT_val h
    simp only [hF, t, bid']
    rfl
  -- (F) payoffs converge
  have vint : Integrable v τ := hv.int
  have pay : ∀ (f0 : BoundedContinuousFunction ℝ ℝ) (Mf : ℝ), (∀ t, |f0 t| ≤ Mf) → ∀ i,
      Tendsto (fun n => ∫ t, f0 t * uval (G n) (σ n) (ρ n) (V n) i t ∂τ) atTop
        (𝓝 (∫ t, f0 t * uval Gs σs ρs v i t ∂τ)) := by
    intro f0 Mf hM i
    have Mf0 : 0 ≤ Mf := (abs_nonneg _).trans (hM 0)
    refine Metric.tendsto_atTop.2 fun ε hε => ?_
    set δ := ε / (4 * (Mf + 1)) with hδ
    have δ0 : 0 < δ := div_pos hε (by linarith)
    have Mδ : Mf * δ ≤ ε / 4 := by
      have : (Mf + 1) * δ = ε / 4 := by rw [hδ]; field_simp
      nlinarith
    obtain ⟨g0, g0c, g0i⟩ := vint.exists_boundedContinuous_integral_sub_le δ0
    have g0M : ∀ t, |g0 t| ≤ ‖g0‖ := fun t => g0.norm_coe_le_norm t
    have w := weak (hpay f0 g0 i) (hpay_cont f0.continuous g0.continuous i)
    obtain ⟨n1, h1⟩ := Metric.tendsto_atTop.1 w (ε/4) (by linarith)
    obtain ⟨n2, h2⟩ := Metric.tendsto_atTop.1 h.V_lim δ δ0
    refine ⟨max n1 n2, fun n hn => ?_⟩
    have a1 := h1 n (le_of_max_le_left hn)
    have a2 := h2 n (le_of_max_le_right hn)
    rw [Real.dist_eq] at a1 ⊢
    rw [Real.dist_0_eq_abs] at a2
    -- stage side
    have S1 := (tower (G n) (σ n) (ρ n) (fun i y => (hBd n i y).2) (h.V_meas n) (h.V_int n)
      f0.continuous.measurable hM i).2
    have S2 := value_swap (G n) (σ n) (ρ n) (hBd n) f0.continuous.measurable hM (h.V_meas n)
      (h.V_int n) g0.continuous.measurable g0i i
    have S3 := stage_pay hB (G n) (σ n) (ρ n) (hBd n) f0.continuous g0.continuous hM g0M i
    have T1 := (tower Gs σs ρs (fun i y => (Bsm i y).2) hv.meas vint
      f0.continuous.measurable hM i).2
    have T2 := value_swap Gs σs ρs Bsm f0.continuous.measurable hM hv.meas vint
      g0.continuous.measurable g0i i
    have T3 := limpay f0 g0 f0.continuous g0.continuous i
    rw [← S1, ← S3] at S2
    rw [← T1, ← T3] at T2
    have tri : ∫ t, |V n t - g0 t| ∂τ ≤ (∫ t, |V n t - v t| ∂τ) + ∫ t, ‖v t - g0 t‖ ∂τ := by
      have i1 : Integrable (fun t => |V n t - v t|) τ := ((h.V_int n).sub vint).abs
      have i2 : Integrable (fun t => ‖v t - g0 t‖) τ := (vint.sub g0i).norm
      rw [← integral_add i1 i2]
      refine integral_mono ((h.V_int n).sub g0i).abs (i1.add i2) fun t => ?_
      rw [Real.norm_eq_abs]; exact abs_sub_le _ _ _
    have b1 : Mf * ∫ t, |V n t - g0 t| ∂τ ≤ ε/2 := by
      have : ∫ t, |V n t - g0 t| ∂τ ≤ 2 * δ := by
        have := (le_abs_self _).trans a2.le
        linarith
      have := mul_le_mul_of_nonneg_left this Mf0
      linarith
    have b2 : Mf * ∫ t, |v t - g0 t| ∂τ ≤ ε/4 := by
      have : ∫ t, |v t - g0 t| ∂τ ≤ δ := by simpa only [Real.norm_eq_abs] using g0c
      exact (mul_le_mul_of_nonneg_left this Mf0).trans Mδ
    have c1 := abs_le.1 (S2.trans b1)
    have c2 := abs_le.1 (T2.trans b2)
    have c3 := abs_lt.1 a1
    rw [abs_lt]
    constructor <;> linarith [c1.1, c1.2, c2.1, c2.2, c3.1, c3.2]
  -- (G) regret in the limit, one deviation
  have betaval : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ beta v k t := fun t ht => hv.beta_nonneg hk ht.1 ht.2
  have dev : ∀ i, ∀ d ∈ Icc (0:ℝ) (beta v k 1), ∀ᵐ t ∂τ,
      Gs.H σs ρs hk i d * max (v t - d) 0 ≤ uval Gs σs ρs v i t := by
    intro i d hd
    set H := Gs.H σs ρs hk i d with hH
    have H0 : 0 ≤ H := measureReal_nonneg
    have HL : H = L.real (Obid i d) := by
      have m : MeasurableSet (Obid (B := B) i d) := (Obid_open i d).measurableSet
      have m' : MeasurableSet {z : Z k B | ∀ j, j ≠ i → bidZ j z < d} := by
        have : {z : Z k B | ∀ j, j ≠ i → bidZ j z < d}
            = ⋂ j, ⋂ (_ : j ≠ i), {z | bidZ j z < d} := by ext; simp
        rw [this]
        exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
          measurableSet_lt (bidZ_cont j).measurable measurable_const
      have e : {ω | Gs.M hk i ω < d} = Phi' ⁻¹' {z | ∀ j, j ≠ i → bidZ j z < d} := by
        ext ω
        simp only [mem_setOf_eq, mem_preimage, bid', Play.M, Finset.sup'_lt_iff, Finset.mem_erase,
          Finset.mem_univ, and_true]
        rfl
      rw [hH]
      unfold Play.H Measure.real
      rw [e, ← Measure.map_apply Phim m', lawz, hLz, Measure.map_apply measurable_fst m']
      rfl
    have ud : Integrable (fun t => uval Gs σs ρs v i t) τ := by
      have := (tower Gs σs ρs (fun i y => (Bsm i y).2) hv.meas vint (f := fun _ => (1:ℝ))
        measurable_const (M := 1) (fun _ => by simp) i).1
      simpa using this
    have md : Integrable (fun t => max (v t - d) 0) τ := (vint.sub (integrable_const d)).pos_part
    have hi : Integrable (fun t => uval Gs σs ρs v i t - H * max (v t - d) 0) τ :=
      ud.sub (md.const_mul H)
    have key := ae_nonneg_of_cont hi fun f0 f00 f01 => by
      have fM : ∀ t, |f0 t| ≤ 1 := fun t => by rw [abs_of_nonneg (f00 t)]; exact f01 t
      obtain ⟨dn, hdn, dlim⟩ := h.grid_dense d hd
      have bmul : ∀ (w : ℝ → ℝ), Integrable w τ → Integrable (fun t => f0 t * w t) τ :=
        fun w wi => wi.bdd_mul (c := 1) f0.continuous.aestronglyMeasurable
          (ae_of_all _ fun t => by rw [Real.norm_eq_abs]; exact fM t)
      have e0 : ∫ t, f0 t * (uval Gs σs ρs v i t - H * max (v t - d) 0) ∂τ
          = (∫ t, f0 t * uval Gs σs ρs v i t ∂τ) - H * ∫ t, f0 t * max (v t - d) 0 ∂τ := by
        rw [← integral_const_mul, ← integral_sub (bmul _ ud) ((bmul _ md).const_mul H)]
        refine integral_congr_ae (ae_of_all _ fun t => ?_)
        ring
      rw [e0, sub_nonneg]
      -- the limit of `∫ f max(V_n - d_n, 0)`
      have mn : ∀ n, Integrable (fun t => max (V n t - dn n) 0) τ := fun n =>
        ((h.V_int n).sub (integrable_const (dn n))).pos_part
      have l2 : Tendsto (fun n => ∫ t, f0 t * max (V n t - dn n) 0 ∂τ) atTop
          (𝓝 (∫ t, f0 t * max (v t - d) 0 ∂τ)) := by
        have bd : ∀ n, ‖(∫ t, f0 t * max (V n t - dn n) 0 ∂τ) - ∫ t, f0 t * max (v t - d) 0 ∂τ‖
            ≤ (∫ t, |V n t - v t| ∂τ) + |dn n - d| := by
          intro n
          rw [← integral_sub (bmul _ (mn n)) (bmul _ md)]
          have i1 : Integrable (fun t => |V n t - v t|) τ := ((h.V_int n).sub vint).abs
          have i2 : (∫ t, (|V n t - v t| + |dn n - d|) ∂τ)
              = (∫ t, |V n t - v t| ∂τ) + |dn n - d| := by
            rw [integral_add i1 (integrable_const _), integral_const, probReal_univ, one_smul]
          rw [← i2]
          refine norm_integral_le_of_norm_le (i1.add (integrable_const _))
            (ae_of_all _ fun t => ?_)
          rw [← mul_sub, norm_mul]
          refine (mul_le_of_le_one_left (norm_nonneg _)
            (by rw [Real.norm_eq_abs]; exact fM t)).trans ?_
          rw [Real.norm_eq_abs]
          refine (abs_max_sub_max_le_abs _ _ _).trans ?_
          rw [show V n t - dn n - (v t - d) = (V n t - v t) - (dn n - d) by ring]
          exact abs_sub _ _
        have z : Tendsto (fun n => (∫ t, |V n t - v t| ∂τ) + |dn n - d|) atTop (𝓝 0) := by
          have := h.V_lim.add ((dlim.sub_const d).abs)
          rwa [sub_self, abs_zero, add_zero] at this
        exact tendsto_iff_norm_sub_tendsto_zero.2
          (squeeze_zero (fun n => norm_nonneg _) bd z)
      have l3 : Tendsto (fun n => ∫ t, f0 t * e n i t ∂τ) atTop (𝓝 0) := by
        refine squeeze_zero_norm (fun n => ?_) (h.e_lim i)
        refine norm_integral_le_of_norm_le (h.e_int n i) ((h.e_nonneg n i).mono fun t ht => ?_)
        rw [norm_mul, Real.norm_of_nonneg ht]
        exact mul_le_of_le_one_left ht (by rw [Real.norm_eq_abs]; exact fM t)
      have l1 := pay f0 1 fM i
      -- for every `ε`, eventually `P_n(M_i < d) ≥ H - ε`
      have J0 : 0 ≤ ∫ t, f0 t * max (v t - d) 0 ∂τ :=
        integral_nonneg fun t => mul_nonneg (f00 t) (le_max_right _ _)
      have step : ∀ ε > 0, (H - ε) * (∫ t, f0 t * max (v t - d) 0 ∂τ)
          ≤ ∫ t, f0 t * uval Gs σs ρs v i t ∂τ := by
        intro ε hε
        have op := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hΛ (Obid_open (B := B) i d)
        have lt : ENNReal.ofReal (H - ε) < L (Obid i d) ∨ H - ε < 0 := by
          by_cases hc : H - ε < 0
          · exact Or.inr hc
          refine Or.inl ?_
          rw [← ofReal_measureReal (measure_ne_top L _), ← HL]
          exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [not_lt.1 hc])).2 (by linarith)
        have ev : ∀ᶠ n in atTop, H - ε ≤ (G n).H (σ n) (ρ n) hk i d := by
          rcases lt with lt | neg
          · refine (eventually_lt_of_lt_liminf (lt.trans_le op)).mono fun n hn => ?_
            rw [stage_H hB (G n) (σ n) (ρ n) (hBd n) hk]
            exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 hn.le
          · exact Eventually.of_forall fun n => neg.le.trans measureReal_nonneg
        have lhs : Tendsto (fun n => (H - ε) * (∫ t, f0 t * max (V n t - dn n) 0 ∂τ)
            - ∫ t, f0 t * e n i t ∂τ) atTop
            (𝓝 ((H - ε) * (∫ t, f0 t * max (v t - d) 0 ∂τ) - 0)) := (l2.const_mul _).sub l3
        rw [sub_zero] at lhs
        refine le_of_tendsto_of_tendsto lhs l1 (ev.mono fun n hn => ?_)
        have un : Integrable (fun t => uval (G n) (σ n) (ρ n) (V n) i t) τ := by
          have := (tower (G n) (σ n) (ρ n) (fun i y => (hBd n i y).2) (h.V_meas n) (h.V_int n)
            (f := fun _ => (1:ℝ)) measurable_const (M := 1) (fun _ => by simp) i).1
          simpa using this
        dsimp only
        rw [← integral_const_mul, ← integral_sub ((bmul _ (mn n)).const_mul _)
          (bmul _ (h.e_int n i))]
        refine integral_mono_ae (((bmul _ (mn n)).const_mul _).sub (bmul _ (h.e_int n i)))
          (bmul _ un) ?_
        filter_upwards [h.regret n i, h.V_nonneg n] with t hr hV0
        have main : (H - ε) * max (V n t - dn n) 0 - e n i t
            ≤ uval (G n) (σ n) (ρ n) (V n) i t := by
          by_cases hc : dn n ≤ V n t
          · have r := hr (dn n) (hdn n).1 hc
            rw [max_eq_left (sub_nonneg.2 hc)]
            have mono : (G n).H (σ n) (ρ n) hk i d ≤ (G n).H (σ n) (ρ n) hk i (dn n) :=
              measureReal_mono fun ω (hω : (G n).M hk i ω < d) =>
                show (G n).M hk i ω < dn n from hω.trans_le (hdn n).2
            have := mul_le_mul_of_nonneg_left (hn.trans mono) (sub_nonneg.2 hc)
            linarith
          · have r := hr 0 (h.grid_zero n) hV0
            have H00 : (G n).H (σ n) (ρ n) hk i 0 = 0 := by
              have : {ω : S n × (Fin (k+1) → ℝ × R n) | (G n).M hk i ω < 0} = ∅ := by
                ext ω; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_lt]
                exact (G n).M0 hk i ω
              rw [Play.H, this, measureReal_empty]
            rw [H00, mul_zero] at r
            rw [max_eq_right (sub_nonpos.2 (not_le.1 hc).le), mul_zero]
            linarith
        have := mul_le_mul_of_nonneg_left main (f00 t)
        linarith
      have lim : Tendsto (fun ε : ℝ => (H - ε) * (∫ t, f0 t * max (v t - d) 0 ∂τ)) (𝓝[>] 0)
          (𝓝 (H * ∫ t, f0 t * max (v t - d) 0 ∂τ)) := by
        have : Tendsto (fun ε : ℝ => (H - ε) * (∫ t, f0 t * max (v t - d) 0 ∂τ)) (𝓝 0)
            (𝓝 ((H - 0) * ∫ t, f0 t * max (v t - d) 0 ∂τ)) :=
          ((tendsto_const_nhds.sub tendsto_id).mul_const _)
        rw [sub_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      exact le_of_tendsto lim (eventually_mem_nhdsWithin.mono fun ε hε => step ε hε)
    exact key.mono fun t ht => sub_nonneg.1 ht
  -- (H) all deviations at once
  have noreg : Gs.NoRegret σs ρs hk v := by
    intro i
    have b1 : beta v k 1 ∈ Icc (0:ℝ) (beta v k 1) := ⟨betaval 1 ⟨zero_le_one, le_rfl⟩, le_rfl⟩
    have rat : ∀ᵐ t ∂τ, ∀ q : ℚ, (q:ℝ) ∈ Icc (0:ℝ) (beta v k 1) →
        Gs.H σs ρs hk i q * max (v t - q) 0 ≤ uval Gs σs ρs v i t := by
      refine ae_all_iff.2 fun q => ?_
      by_cases hq : (q:ℝ) ∈ Icc (0:ℝ) (beta v k 1)
      · exact (dev i q hq).mono fun t ht _ => ht
      · exact ae_of_all _ fun t h => absurd h hq
    filter_upwards [rat] with t ht d hd0 hd1 hdv
    have hW : Gs.W σs ρs i t ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (Gs.W_le_one σs ρs i t)
    have hP : Gs.Pay σs ρs i t ≠ ∞ := by
      refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := B)) ?_
      refine (lintegral_mono (g := fun _ => ENNReal.ofReal B) fun ω => ?_).trans_eq (by simp)
      exact ENNReal.ofReal_le_ofReal ((mul_le_of_le_one_left (Gs.hB0 _ _) (Gs.q_le_one _ _)).trans
        (Bsm _ _).2)
    have u0 : 0 ≤ uval Gs σs ρs v i t := by
      have q := ht 0 ⟨by simp, by simpa using b1.1⟩
      refine le_trans ?_ q
      exact mul_nonneg measureReal_nonneg (le_max_right _ _)
    have main : (v t - d) * Gs.H σs ρs hk i d ≤ uval Gs σs ρs v i t := by
      rcases hd0.eq_or_lt with h0 | h0
      · have H00 : Gs.H σs ρs hk i 0 = 0 := by
          have : {ω : Sig k B × (Fin (k+1) → ℝ × unitInterval) | Gs.M hk i ω < 0} = ∅ := by
            ext ω; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_lt]
            exact Gs.M0 hk i ω
          rw [Play.H, this, measureReal_empty]
        rw [← h0, H00, mul_zero]; exact u0
      refine le_of_forall_lt_imp_le_of_dense fun a ha => ?_
      have vd : 0 < v t - d := sub_pos.2 hdv
      by_cases ha0 : a ≤ 0
      · exact ha0.trans u0
      have : a / (v t - d) < Gs.H σs ρs hk i d := by
        rw [div_lt_iff₀ vd, mul_comm]; exact ha
      obtain ⟨d', hd', had⟩ := H_left Gs σs ρs hk i this
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt hd' h0)
      have q0 : (0:ℝ) ≤ q := (le_max_right _ _).trans hq1.le
      have r := ht q ⟨q0, hq2.le.trans hd1⟩
      have m : Gs.H σs ρs hk i d' ≤ Gs.H σs ρs hk i q :=
        H_mono Gs σs ρs hk i ((le_max_left _ _).trans hq1.le)
      have le1 : a / (v t - d) ≤ Gs.H σs ρs hk i q := had.le.trans m
      rw [div_le_iff₀ vd] at le1
      refine le1.trans (le_trans ?_ r)
      refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
      exact (sub_le_sub_left hq2.le _).trans (le_max_left _ _)
    have vt : 0 ≤ v t := hd0.trans hdv.le
    have x0 : 0 ≤ (v t - d) * Gs.H σs ρs hk i d :=
      mul_nonneg (sub_nonneg.2 hdv.le) measureReal_nonneg
    rw [← ENNReal.toReal_le_toReal (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, hP⟩)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hW), ENNReal.toReal_add ENNReal.ofReal_ne_top hP,
      ENNReal.toReal_ofReal x0, ENNReal.toReal_mul, ENNReal.toReal_ofReal vt]
    unfold uval at main
    linarith
  -- (I) Theorem U, and (J) the conclusion
  intro i
  have U1 := bids_eq_beta Gs σs ρs hk hv noreg i
  set βc : Icc (0:ℝ) 1 → ℝ := fun t => beta v k t with hβc
  have βcc : Continuous βc := (hv.beta_cont hk).domRestrict
  set h0 : Om k B → ℝ := fun x => |bidZ i x.1 - βc (x.1.2 i).1| with hh0
  have h0c : Continuous h0 :=
    (((bidZ_cont i).comp continuous_fst).sub (βcc.comp (continuous_fst.comp
      ((continuous_apply i).comp (continuous_snd.comp continuous_fst))))).abs
  set F0 : Z k B → ℝ := fun z => |bidZ i z - βc (z.2 i).1| with hF0
  have F0c : Continuous F0 := ((bidZ_cont i).sub (βcc.comp (continuous_fst.comp
    ((continuous_apply i).comp continuous_snd)))).abs
  have limit0 : ∫ x, h0 x ∂L = 0 := by
    have e1 := integral_map (μ := L) measurable_fst.aemeasurable (f := F0)
      F0c.aestronglyMeasurable
    have e2 := integral_map (μ := μ σs ρs k) Phim.aemeasurable (f := F0)
      F0c.aestronglyMeasurable
    rw [lawz] at e2
    show ∫ x, F0 x.1 ∂L = 0
    rw [← e1, ← hLz, e2]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [U1, types_ae σs ρs i] with ω hω t01
    have t : βc (cT (ω.2 i).1) = beta v k (ω.2 i).1 := by
      simp only [hβc, cT_val t01]
    show |bidZ i (Phi' ω) - βc (cT (ω.2 i).1)| = 0
    rw [t, bid']
    exact abs_eq_zero.2 (sub_eq_zero.2 hω)
  have w := weak h0 h0c
  rw [limit0] at w
  refine w.congr fun n => ?_
  have βb : ∃ M, ∀ t, |βc t| ≤ M :=
    ⟨‖BoundedContinuousFunction.mkOfCompact ⟨βc, βcc⟩‖, fun t =>
      (BoundedContinuousFunction.mkOfCompact ⟨βc, βcc⟩).norm_coe_le_norm t⟩
  obtain ⟨M, hM⟩ := βb
  have bF : ∀ z, |F0 z| ≤ B + M := fun z => by
    simp only [hF0, abs_abs]
    refine (abs_sub _ _).trans (add_le_add ?_ (hM _))
    have := (z.2 i).2.2
    rw [bidZ, abs_of_nonneg this.1]; exact this.2
  rw [show ∫ x, h0 x ∂(lam hB (G n) (σ n) (ρ n)) = ∫ x, F0 x.1 ∂(lam hB (G n) (σ n) (ρ n)) from rfl,
    lam_int_fst hB (G n) (σ n) (ρ n) F0c.measurable bF]
  refine integral_congr_ae ((types_ae (σ n) (ρ n) i).mono fun ω t01 => ?_)
  have t : βc (cT (ω.2 i).1) = beta v k (ω.2 i).1 := by simp only [hβc, cT_val t01]
  show |bidZ i (Phi hB (G n) (ρ n) ω) - βc (cT (ω.2 i).1)| = _
  rw [t, Phi_bid hB (G n) (ρ n) (hBd n)]

end B73L
end
end LimitSection4

section LimitSection5
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace B73L
open B73 ProbabilityTheory

variable {k : ℕ} {B : ℝ}

lemma Learn.comp {hk : 1 ≤ k} {v : ℝ → ℝ} {S R : ℕ → Type*}
    [∀ n, MeasurableSpace (S n)] [∀ n, MeasurableSpace (R n)]
    {G : ∀ n, Play k (S n) (R n)} {σ : ∀ n, Measure (S n)} {ρ : ∀ n, Measure (R n)}
    {V : ℕ → ℝ → ℝ} {Bn : ℕ → Set ℝ} {e : ℕ → Fin (k+1) → ℝ → ℝ}
    (h : Learn hk B v G σ ρ V Bn e) {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop) :
    Learn hk B v (fun n => G (ψ n)) (fun n => σ (ψ n)) (fun n => ρ (ψ n)) (fun n => V (ψ n))
      (fun n => Bn (ψ n)) (fun n => e (ψ n)) where
  value := h.value
  V_meas n := h.V_meas _
  V_int n := h.V_int _
  V_nonneg n := h.V_nonneg _
  V_lim := h.V_lim.comp hψ
  grid_sub n := h.grid_sub _
  grid_zero n := h.grid_zero _
  grid_dense d hd := by
    obtain ⟨dn, h1, h2⟩ := h.grid_dense d hd
    exact ⟨fun n => dn (ψ n), fun n => h1 _, h2.comp hψ⟩
  bids n := h.bids _
  e_int n := h.e_int _
  e_nonneg n := h.e_nonneg _
  e_lim i := (h.e_lim i).comp hψ
  regret n := h.regret _

/-- **Theorem L.**  Stage games with `∫|V_n - v| → 0`, grids dense from above on `[0, β(1)]`,
a signal given which bidders are independent, a highest bidder winning by any rule, and regret at
most `e^n_i(t)` with `∫ e^n_i → 0`: every bidder's bid tends to `β(type)` in mean. -/
theorem theorem_L (hk : 1 ≤ k) {v : ℝ → ℝ} {S R : ℕ → Type*}
    [∀ n, MeasurableSpace (S n)] [∀ n, MeasurableSpace (R n)]
    {G : ∀ n, Play k (S n) (R n)} {σ : ∀ n, Measure (S n)} {ρ : ∀ n, Measure (R n)}
    [∀ n, IsProbabilityMeasure (σ n)] [∀ n, IsProbabilityMeasure (ρ n)]
    {V : ℕ → ℝ → ℝ} {Bn : ℕ → Set ℝ} {e : ℕ → Fin (k+1) → ℝ → ℝ}
    (h : Learn hk B v G σ ρ V Bn e) :
    ∀ i, Tendsto (fun n => ∫ ω, |(G n).b i ω - beta v k (ω.2 i).1| ∂(μ (σ n) (ρ n) k))
      atTop (𝓝 0) := by
  intro i
  have hB : 0 ≤ B := (h.grid_sub 0 (h.grid_zero 0)).2
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨Λ, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq
    (fun m => lamP hB (G (ns m)) (σ (ns m)) (ρ (ns m)))
  exact ⟨φ, limit_core hk hB (h.comp (hns.comp hφ.tendsto_atTop)) Λ hlim i⟩

/-! ## The uniform form -/

universe u

/-- One stage game within `η` of the limit assumptions. -/
structure Game (hk : 1 ≤ k) (B : ℝ) (v : ℝ → ℝ) (η : ℝ) where
  S : Type u
  R : Type u
  [mS : MeasurableSpace S]
  [mR : MeasurableSpace R]
  G : Play k S R
  σ : Measure S
  ρ : Measure R
  [pσ : IsProbabilityMeasure σ]
  [pρ : IsProbabilityMeasure ρ]
  V : ℝ → ℝ
  Bn : Set ℝ
  e : Fin (k+1) → ℝ → ℝ
  V_meas : Measurable V
  V_int : Integrable V τ
  V_nonneg : ∀ᵐ t ∂τ, 0 ≤ V t
  V_close : ∫ t, |V t - v t| ∂τ < η
  grid_sub : Bn ⊆ Icc 0 B
  grid_zero : (0:ℝ) ∈ Bn
  grid_fine : ∀ d ∈ Icc (0:ℝ) (beta v k 1), ∃ d' ∈ Bn, d ≤ d' ∧ d' ≤ d + η
  bids : ∀ i y, G.B i y ∈ Bn
  e_int : ∀ i, Integrable (e i) τ
  e_nonneg : ∀ i, ∀ᵐ t ∂τ, 0 ≤ e i t
  e_small : ∀ i, ∫ t, e i t ∂τ < η
  regret : ∀ i, ∀ᵐ t ∂τ, ∀ d ∈ Bn, d ≤ V t →
    (V t - d) * G.H σ ρ hk i d ≤ uval G σ ρ V i t + e i t

attribute [instance] Game.mS Game.mR Game.pσ Game.pρ

/-- **Theorem L, uniform form.**  `η` depends only on `v`, the number of bidders, `B` and `ε`. -/
theorem theorem_L_uniform (hk : 1 ≤ k) {v : ℝ → ℝ} (hv : Value v) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ g : Game.{u} hk B v η, ∀ i,
      ∫ ω, |g.G.b i ω - beta v k (ω.2 i).1| ∂(μ g.σ g.ρ k) < ε := by
  by_contra hcon
  push Not at hcon
  have pick : ∀ n : ℕ, ∃ g : Game.{u} hk B v (1/((n:ℝ)+1)), ∃ i,
      ε ≤ ∫ ω, |g.G.b i ω - beta v k (ω.2 i).1| ∂(μ g.σ g.ρ k) := fun n =>
    hcon _ Nat.one_div_pos_of_nat
  choose g i hi using pick
  have z := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have dn : ∀ d ∈ Icc (0:ℝ) (beta v k 1), ∃ dn : ℕ → ℝ,
      (∀ n, dn n ∈ (g n).Bn ∧ d ≤ dn n) ∧ Tendsto dn atTop (𝓝 d) := by
    intro d hd
    have := fun n => (g n).grid_fine d hd
    choose d' hm hle hub using this
    refine ⟨d', fun n => ⟨hm n, hle n⟩, ?_⟩
    have u : Tendsto (fun n : ℕ => d + 1/((n:ℝ)+1)) atTop (𝓝 d) := by
      simpa using z.const_add d
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds u hle hub
  have L : Learn hk B v (fun n => (g n).G) (fun n => (g n).σ) (fun n => (g n).ρ)
      (fun n => (g n).V) (fun n => (g n).Bn) (fun n => (g n).e) :=
    { value := hv
      V_meas := fun n => (g n).V_meas
      V_int := fun n => (g n).V_int
      V_nonneg := fun n => (g n).V_nonneg
      V_lim := squeeze_zero (fun n => integral_nonneg fun t => abs_nonneg _)
        (fun n => (g n).V_close.le) z
      grid_sub := fun n => (g n).grid_sub
      grid_zero := fun n => (g n).grid_zero
      grid_dense := dn
      bids := fun n => (g n).bids
      e_int := fun n => (g n).e_int
      e_nonneg := fun n => (g n).e_nonneg
      e_lim := fun j => squeeze_zero (fun n => integral_nonneg_of_ae ((g n).e_nonneg j))
        (fun n => ((g n).e_small j).le) z
      regret := fun n => (g n).regret }
  have all := tendsto_finsetSum Finset.univ fun j _ => theorem_L hk L j
  rw [Finset.sum_const_zero] at all
  obtain ⟨n, hn⟩ := (all.eventually_lt_const hε).exists
  refine absurd hn (not_lt.2 ((hi n).trans ?_))
  exact Finset.single_le_sum (f := fun j => ∫ ω, |(g n).G.b j ω - beta v k (ω.2 j).1|
    ∂(μ (g n).σ (g n).ρ k)) (fun j _ => integral_nonneg fun _ => abs_nonneg _)
    (Finset.mem_univ (i n))

/-! ## The finite statement for learners -/

section Learners
variable {S R : Type*} [MeasurableSpace S] [MeasurableSpace R] {T : ℕ} [NeZero T]
  (G : Fin T → Play k S R) (σ : Measure S) (ρ : Measure R)
  [IsProbabilityMeasure σ] [IsProbabilityMeasure ρ]

/-- A uniformly drawn round. -/
def round (T : ℕ) : Measure (Fin T) := (T:ℝ≥0∞)⁻¹ • Measure.count

instance : IsProbabilityMeasure (round T) := by
  constructor
  rw [round, Measure.smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card,
    Fintype.card_fin, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast NeZero.ne T) (ENNReal.natCast_ne_top T)

/-- The stage game of the average over rounds: the signal is (round, past). -/
def avg : Play k (Fin T × S) R where
  B i a := (G a.1.1).B i (a.1.2, a.2)
  hBm i := by
    have : Measurable (fun p : Fin T × (S × (ℝ × R)) => (G p.1).B i p.2) :=
      measurable_from_prod_countable_right fun r => (G r).hBm i
    exact this.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  hB0 i a := (G a.1.1).hB0 _ _
  q i ω := (G ω.1.1).q i (ω.1.2, ω.2)
  hqm i := by
    have : Measurable (fun p : Fin T × (S × (Fin (k+1) → ℝ × R)) => (G p.1).q i p.2) :=
      measurable_from_prod_countable_right fun r => (G r).hqm i
    exact this.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  hq0 i ω := (G ω.1.1).hq0 _ _
  hq1 ω := (G ω.1.1).hq1 _
  hqw i ω h j := (G ω.1.1).hqw i (ω.1.2, ω.2) h j

lemma avg_lint (F : (Fin T × S) × (Fin (k+1) → ℝ × R) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ ω, F ω ∂(μ ((round T).prod σ) ρ k)
      = (T:ℝ≥0∞)⁻¹ * ∑ r, ∫⁻ ω, F ((r, ω.1), ω.2) ∂(μ σ ρ k) := by
  have m : ∀ r : Fin T, Measurable (fun ω : S × (Fin (k+1) → ℝ × R) => F ((r, ω.1), ω.2)) :=
    fun r => hF.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  unfold μ
  rw [lintegral_prod _ hF.aemeasurable,
    lintegral_prod _ hF.lintegral_prod_right'.aemeasurable]
  unfold round
  rw [lintegral_smul_measure, lintegral_count, tsum_fintype, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun r _ => (lintegral_prod _ (m r).aemeasurable).symm

lemma avg_real (F : (Fin T × S) × (Fin (k+1) → ℝ × R) → ℝ≥0∞) (hF : Measurable F)
    (fin : ∀ r : Fin T, ∫⁻ ω, F ((r, ω.1), ω.2) ∂(μ σ ρ k) ≠ ∞) :
    (∫⁻ ω, F ω ∂(μ ((round T).prod σ) ρ k)).toReal
      = (∑ r, (∫⁻ ω, F ((r, ω.1), ω.2) ∂(μ σ ρ k)).toReal) / T := by
  rw [avg_lint σ ρ F hF, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum fun r _ => fin r, inv_mul_eq_div]

lemma upd_meas2 (i : Fin (k+1)) (t : ℝ) {S : Type*} [MeasurableSpace S] :
    Measurable (fun ω : S × (Fin (k+1) → ℝ × R) => upd i t ω) := by
  refine measurable_fst.prodMk (measurable_pi_iff.2 fun j => ?_)
  by_cases hj : j = i
  · subst hj
    simp only [upd, Function.update_self]
    exact measurable_const.prodMk (((measurable_pi_apply j).comp measurable_snd).snd)
  · simp only [upd, Function.update_of_ne hj]
    exact (measurable_pi_apply j).comp measurable_snd

lemma avg_H (hk : 1 ≤ k) (i : Fin (k+1)) (d : ℝ) :
    (avg G).H ((round T).prod σ) ρ hk i d = (∑ r, (G r).H σ ρ hk i d) / T := by
  have m : MeasurableSet {ω | (avg G).M hk i ω < d} :=
    measurableSet_lt ((avg G).Mm hk i) measurable_const
  have mr : ∀ r, MeasurableSet {ω | (G r).M hk i ω < d} := fun r =>
    measurableSet_lt ((G r).Mm hk i) measurable_const
  have e : ∀ r, ∫⁻ ω, {ω | (avg G).M hk i ω < d}.indicator 1 ((r, ω.1), ω.2) ∂(μ σ ρ k)
      = (μ σ ρ k) {ω | (G r).M hk i ω < d} := by
    intro r
    rw [← lintegral_indicator_one (mr r)]
    rfl
  unfold Play.H Measure.real
  rw [← lintegral_indicator_one m, avg_real σ ρ _ (measurable_one.indicator m)]
  · simp only [e]
  · intro r; rw [e]; exact measure_ne_top _ _

lemma avg_uval (hBd : ∃ C : ℝ, ∀ r i y, (G r).B i y ≤ C) (V : ℝ → ℝ) (i : Fin (k+1)) (t : ℝ) :
    uval (avg G) ((round T).prod σ) ρ V i t = (∑ r, uval (G r) σ ρ V i t) / T := by
  obtain ⟨C, hC⟩ := hBd
  have um := upd_meas2 (R := R) i t (S := Fin T × S)
  have um' := upd_meas2 (R := R) i t (S := S)
  have W : ((avg G).W ((round T).prod σ) ρ i t).toReal
      = (∑ r, ((G r).W σ ρ i t).toReal) / T := by
    refine (avg_real σ ρ (fun ω => ENNReal.ofReal ((avg G).q i (upd i t ω)))
      (((avg G).hqm i).comp um).ennreal_ofReal fun r => ?_).trans rfl
    exact ne_top_of_le_ne_top ENNReal.one_ne_top ((G r).W_le_one σ ρ i t)
  have finP : ∀ r, (G r).Pay σ ρ i t ≠ ∞ := by
    intro r
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C)) ?_
    refine (lintegral_mono (g := fun _ => ENNReal.ofReal C) fun ω => ?_).trans_eq (by simp)
    exact ENNReal.ofReal_le_ofReal
      ((mul_le_of_le_one_left ((G r).hB0 _ _) ((G r).q_le_one _ _)).trans (hC _ _ _))
  have P : ((avg G).Pay ((round T).prod σ) ρ i t).toReal
      = (∑ r, ((G r).Pay σ ρ i t).toReal) / T := by
    refine (avg_real σ ρ (fun ω => ENNReal.ofReal ((avg G).q i (upd i t ω)
      * (avg G).b i (upd i t ω))) (((((avg G).hqm i).comp um).mul
      (((avg G).bm i).comp um))).ennreal_ofReal fun r => finP r).trans rfl
  unfold uval
  rw [W, P, mul_div_assoc', Finset.mul_sum, ← sub_div, ← Finset.sum_sub_distrib]

/-- **The finite statement.**  `K` value cells, a finite grid `D` containing 0, `T` rounds.  Let
`ur r i c` be the payoff of a type in cell `c` in round `r`, `w r i c d` the probability that bid `d`
wins for it (at least `P(M_i < d)`), and `Rg i c` the largest expected regret of cell `c` against a
fixed grid bid.  Then in the average over rounds every grid bid `d ≤ V(t)` gains at most
`e_i(t) = max(Rg, 0)/(T q_c)`, and `∫ e_i = ∑_c max(Rg, 0)/T`. -/
theorem learners (hk : 1 ≤ k) {K : ℕ} {cell : ℝ → Fin K} (hcell : Measurable cell)
    (hq : ∀ c, 0 < τ.real (cell ⁻¹' {c})) (val : Fin K → ℝ) {D : Finset ℝ} (D0 : (0:ℝ) ∈ D)
    (hBd : ∃ C : ℝ, ∀ r i y, (G r).B i y ≤ C)
    (ur : Fin T → Fin (k+1) → Fin K → ℝ) (w : Fin T → Fin (k+1) → Fin K → ℝ → ℝ)
    (hu : ∀ r i, ∀ᵐ t ∂τ, uval (G r) σ ρ (fun t => val (cell t)) i t = ur r i (cell t))
    (hw : ∀ r i c d, d ∈ D → (G r).H σ ρ hk i d ≤ w r i c d) :
    let Rg : Fin (k+1) → Fin K → ℝ := fun i c => D.sup' ⟨0, D0⟩ fun d =>
      τ.real (cell ⁻¹' {c}) * ∑ r, ((val c - d) * w r i c d - ur r i c)
    let ei : Fin (k+1) → ℝ → ℝ := fun i t =>
      max (Rg i (cell t)) 0 / (T * τ.real (cell ⁻¹' {cell t}))
    (∀ i, ∀ᵐ t ∂τ, ∀ d ∈ D, d ≤ val (cell t) →
        (val (cell t) - d) * (avg G).H ((round T).prod σ) ρ hk i d
          ≤ uval (avg G) ((round T).prod σ) ρ (fun t => val (cell t)) i t + ei i t) ∧
    (∀ i, Integrable (ei i) τ ∧ (∀ t, 0 ≤ ei i t) ∧
        ∫ t, ei i t ∂τ = ∑ c, max (Rg i c) 0 / T) := by
  intro Rg ei
  have T0 : (0:ℝ) < T := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne T)
  constructor
  · intro i
    filter_upwards [ae_all_iff.2 fun r => hu r i] with t ht d hd hdv
    set c := cell t with hc
    have le : τ.real (cell ⁻¹' {c}) * ∑ r, ((val c - d) * w r i c d - ur r i c) ≤ Rg i c :=
      Finset.le_sup' (fun d => τ.real (cell ⁻¹' {c}) * ∑ r, ((val c - d) * w r i c d - ur r i c)) hd
    have le' : ∑ r, ((val c - d) * w r i c d - ur r i c)
        ≤ max (Rg i c) 0 / τ.real (cell ⁻¹' {c}) := by
      rw [le_div_iff₀ (hq c), mul_comm]
      exact le.trans (le_max_left _ _)
    have H : (val c - d) * ∑ r, (G r).H σ ρ hk i d ≤ ∑ r, (val c - d) * w r i c d := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun r _ =>
        mul_le_mul_of_nonneg_left (hw r i c d hd) (sub_nonneg.2 hdv)
    rw [avg_H, avg_uval G σ ρ hBd]
    have eu : ∑ r, uval (G r) σ ρ (fun t => val (cell t)) i t = ∑ r, ur r i c :=
      Finset.sum_congr rfl fun r _ => ht r
    have ee : ei i t = (max (Rg i c) 0 / τ.real (cell ⁻¹' {c})) / T := by
      simp only [ei, ← hc]
      rw [div_div, mul_comm]
    rw [eu, ee, mul_div_assoc', ← add_div]
    refine div_le_div_of_nonneg_right ?_ T0.le
    rw [Finset.sum_sub_distrib] at le'
    linarith
  · intro i
    set a : Fin K → ℝ := fun c => max (Rg i c) 0 / (T * τ.real (cell ⁻¹' {c})) with ha
    have e : ei i = fun t => ∑ c, (cell ⁻¹' {c}).indicator (fun _ => a c) t := by
      funext t
      rw [Finset.sum_eq_single (cell t)]
      · rw [indicator_of_mem (show t ∈ cell ⁻¹' {cell t} from rfl)]
      · intro c _ hc
        exact indicator_of_notMem (show t ∉ cell ⁻¹' {c} from fun h => hc (mem_singleton_iff.1 h).symm) _
      · exact fun h => absurd (Finset.mem_univ _) h
    have m : ∀ c, MeasurableSet (cell ⁻¹' {c}) := fun c => hcell (measurableSet_singleton c)
    have I : ∀ c ∈ Finset.univ, Integrable ((cell ⁻¹' {c}).indicator (fun _ => a c)) τ :=
      fun c _ => (integrable_const (a c)).indicator (m c)
    refine ⟨by rw [e]; exact integrable_finsetSum _ I, fun t => ?_, ?_⟩
    · exact div_nonneg (le_max_right _ _) (mul_nonneg T0.le measureReal_nonneg)
    · rw [e, integral_finsetSum _ I]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [integral_indicator_const _ (m c), smul_eq_mul, ha]
      have := (hq c).ne'
      field_simp

/-- The distance to `β` in the averaged game is the average over rounds. -/
theorem avg_dist (hk : 1 ≤ k) {v : ℝ → ℝ} (hv : Value v) (hBd : ∃ C : ℝ, ∀ r i y, (G r).B i y ≤ C)
    (i : Fin (k+1)) :
    ∫ ω, |(avg G).b i ω - beta v k (ω.2 i).1| ∂(μ ((round T).prod σ) ρ k)
      = (∑ r, ∫ ω, |(G r).b i ω - beta v k (ω.2 i).1| ∂(μ σ ρ k)) / T := by
  obtain ⟨C, hC⟩ := hBd
  have βc : Continuous (fun t : ℝ => beta v k (cT t)) :=
    (hv.beta_cont hk).comp_continuous (continuous_subtype_val.comp (continuous_projIcc (h := zero_le_one' ℝ)))
      (fun t => (cT t).2)
  have key : ∀ (S' : Type _) [MeasurableSpace S'] (G' : Play k S' R) (σ' : Measure S')
      [IsProbabilityMeasure σ'], (∀ i y, G'.B i y ≤ C) →
      Measurable (fun ω : S' × (Fin (k+1) → ℝ × R) =>
        ENNReal.ofReal |G'.b i ω - beta v k (cT (ω.2 i).1)|) ∧
      ∫ ω, |G'.b i ω - beta v k (ω.2 i).1| ∂(μ σ' ρ k)
        = (∫⁻ ω, ENNReal.ofReal |G'.b i ω - beta v k (cT (ω.2 i).1)| ∂(μ σ' ρ k)).toReal ∧
      ∫⁻ ω, ENNReal.ofReal |G'.b i ω - beta v k (cT (ω.2 i).1)| ∂(μ σ' ρ k) ≠ ∞ := by
    intro S' _ G' σ' _ hC'
    have m : Measurable (fun ω : S' × (Fin (k+1) → ℝ × R) =>
        |G'.b i ω - beta v k (cT (ω.2 i).1)|) :=
      ((G'.bm i).sub (βc.measurable.comp ((measurable_pi_apply i).comp measurable_snd).fst)).abs
    have ae : (fun ω => |G'.b i ω - beta v k (ω.2 i).1|)
        =ᵐ[μ σ' ρ k] fun ω => |G'.b i ω - beta v k (cT (ω.2 i).1)| :=
      (types_ae σ' ρ i).mono fun ω h => congrArg (fun t => |G'.b i ω - beta v k t|) (cT_val h).symm
    obtain ⟨M, hM⟩ : ∃ M, ∀ t : ℝ, |beta v k (cT t)| ≤ M := by
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hv.beta_cont hk)
      exact ⟨M, fun t => by simpa only [Real.norm_eq_abs] using hM _ (cT t).2⟩
    have le : ∀ ω : S' × (Fin (k+1) → ℝ × R),
        |G'.b i ω - beta v k (cT (ω.2 i).1)| ≤ C + M := by
      intro ω
      refine (abs_sub _ _).trans (add_le_add ?_ (hM _))
      rw [abs_of_nonneg (show 0 ≤ G'.b i ω from G'.hB0 _ _)]; exact hC' _ _
    refine ⟨m.ennreal_ofReal, ?_, ?_⟩
    · rw [integral_congr_ae ae, integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun _ => abs_nonneg _) m.aestronglyMeasurable]
    · refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C + M)) ?_
      refine (lintegral_mono (g := fun _ => ENNReal.ofReal (C + M)) fun ω =>
        ENNReal.ofReal_le_ofReal (le ω)).trans_eq (by simp)
  obtain ⟨m, e, _⟩ := key (Fin T × S) (avg G) ((round T).prod σ) (fun i y => hC _ _ _)
  rw [e, avg_real σ ρ _ m fun r => ?_]
  · congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    exact ((key S (G r) σ (fun i y => hC r i y)).2.1).symm
  · exact (key S (G r) σ (fun i y => hC r i y)).2.2

end Learners
end B73L
end
end LimitSection5

/-! ## The hypotheses of Theorem L can be met -/

section LimitSection6
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace B73L
open B73 ProbabilityTheory

theorem learn_nonvacuous :
    ∃ G : Play 1 Unit Unit, Learn (le_refl 1) 1 (fun t => t) (fun _ => G) (fun _ => Measure.dirac ())
      (fun _ => Measure.dirac ()) (fun _ t => t) (fun _ => Icc 0 (B73.beta (fun t => t) 1 1))
      (fun _ _ _ => 0) := by
  have hv : Value (fun t : ℝ => t) :=
    { meas := measurable_id
      pos := fun t ht => ht.1
      ratio := fun a ha b hb _ => by simp only; rw [div_self ha.1.ne', div_self hb.1.ne']
      int := (continuous_id.integrableOn_Icc (a := (0:ℝ)) (b := 1)).mono_set Ioo_subset_Icc_self }
  obtain ⟨G, hG, hR⟩ := Play.usual_noRegret (S := Unit) (R := Unit) (Measure.dirac ())
    (Measure.dirac ()) (le_refl 1) hv
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have b10 : 0 ≤ B73.beta (fun t : ℝ => t) 1 1 := hv.beta_nonneg le_rfl zero_le_one le_rfl
  have b11 : B73.beta (fun t : ℝ => t) 1 1 ≤ 1 := by
    have e : B73.beta (fun t : ℝ => t) 1 1 = ∫ r in (0:ℝ)..1, r := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      simp [B73.beta]
    rw [e, integral_id]; norm_num
  have vi : Integrable (fun t : ℝ => t) τ := hv.int
  refine ⟨G, ?_⟩
  refine
    { value := hv
      V_meas := fun _ => measurable_id
      V_int := fun _ => vi
      V_nonneg := fun _ => (ae_restrict_mem measurableSet_Ioo).mono fun t ht => ht.1.le
      V_lim := by simp
      grid_sub := fun _ => Icc_subset_Icc le_rfl b11
      grid_zero := fun _ => ⟨le_rfl, b10⟩
      grid_dense := fun d hd => ⟨fun _ => d, fun _ => ⟨hd, le_rfl⟩, tendsto_const_nhds⟩
      bids := fun _ i y => ?_
      e_int := fun _ _ => integrable_zero _ _ _
      e_nonneg := fun _ _ => ae_of_all _ fun _ => le_rfl
      e_lim := fun _ => by simp
      regret := fun _ i => ?_ }
  · rw [hG]
    have m : max 0 (min y.2.1 1) ∈ Icc (0:ℝ) 1 :=
      ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
    exact ⟨hv.beta_nonneg le_rfl m.1 m.2, (hv.beta_strict le_rfl).monotoneOn m h1 m.2⟩
  · filter_upwards [hR i, (ae_restrict_mem measurableSet_Ioo : ∀ᵐ t ∂τ, t ∈ Ioo (0:ℝ) 1)]
      with t ht t01 d hd hdt
    have hW : G.W (Measure.dirac ()) (Measure.dirac ()) i t ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (G.W_le_one _ _ i t)
    have real : ∀ d, 0 ≤ d → d ≤ B73.beta (fun t : ℝ => t) 1 1 → d < t →
        (t - d) * G.H (Measure.dirac ()) (Measure.dirac ()) (le_refl 1) i d
          ≤ uval G (Measure.dirac ()) (Measure.dirac ()) (fun t => t) i t := by
      intro d hd0 hd1 hdt
      have r := ht d hd0 hd1 hdt
      have hR' : ENNReal.ofReal t * G.W (Measure.dirac ()) (Measure.dirac ()) i t ≠ ∞ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hW
      have hP : G.Pay (Measure.dirac ()) (Measure.dirac ()) i t ≠ ∞ :=
        ne_top_of_le_ne_top hR' (le_add_self.trans r)
      have x0 : 0 ≤ (t - d) * G.H (Measure.dirac ()) (Measure.dirac ()) (le_refl 1) i d :=
        mul_nonneg (sub_nonneg.2 hdt.le) measureReal_nonneg
      have := ENNReal.toReal_mono hR' r
      rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hP, ENNReal.toReal_ofReal x0,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal t01.1.le] at this
      unfold uval
      linarith
    rw [add_zero]
    rcases hdt.eq_or_lt with h | h
    · have u0 := real 0 le_rfl b10 t01.1
      rw [h, sub_self, zero_mul]
      exact (mul_nonneg (sub_nonneg.2 t01.1.le) measureReal_nonneg).trans u0
    · exact real d hd.1 hd.2 h

end B73L
end
end LimitSection6


/-! # The repeated auction and the corollary for learners -/

section Rounds
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace B73R
open B73 B73L ProbabilityTheory

variable {k K : ℕ}

/-- What happens in a round: the types, the bids and the winner. -/
abbrev Out (k : ℕ) := (Fin (k+1) → ℝ) × (Fin (k+1) → ℝ) × Fin (k+1)
/-- The past before round `n`. -/
abbrev Hist (k n : ℕ) := Fin n → Out k

/-- The repeated first-price auction.  In round `n` bidder `i` sees the past and the own value
cell `c`, and draws a bid in the grid `D` from `strat n i (past, c)`.  The winner is drawn with
probabilities `tie n i (past, cells, bids)`, positive only for highest bidders. -/
structure Model (k K : ℕ) (D : Finset ℝ) where
  cell : ℝ → Fin K
  cell_meas : Measurable cell
  cell_pos : ∀ c, 0 < τ.real (cell ⁻¹' {c})
  val : Fin K → ℝ
  val0 : ∀ c, 0 ≤ val c
  zero_mem : (0:ℝ) ∈ D
  grid0 : ∀ d ∈ D, (0:ℝ) ≤ d
  strat : ∀ n, Fin (k+1) → Kernel (Hist k n × Fin K) ℝ
  strat_markov : ∀ n i, IsMarkovKernel (strat n i)
  strat_grid : ∀ n i a, strat n i a (↑D : Set ℝ)ᶜ = 0
  tie : ∀ n, Fin (k+1) → Hist k n × (Fin (k+1) → Fin K) × (Fin (k+1) → ℝ) → ℝ
  tie_meas : ∀ n i, Measurable (tie n i)
  tie0 : ∀ n i a, 0 ≤ tie n i a
  tie1 : ∀ n a, ∑ i, tie n i a = 1
  tie_win : ∀ n i h c b, tie n i (h, c, b) ≠ 0 → ∀ j, b j ≤ b i

attribute [instance] Model.strat_markov

variable {D : Finset ℝ} (Md : Model k K D)

/-- A bid as a function of the past, the cell and a uniform variable. -/
def rep (n : ℕ) (i : Fin (k+1)) : Hist k n × Fin K → unitInterval → ℝ :=
  Classical.choose (Kernel.exists_measurable_map_eq_unitInterval (Md.strat n i))

lemma rep_meas (n : ℕ) (i : Fin (k+1)) : Measurable (Function.uncurry (rep Md n i)) :=
  (Classical.choose_spec (Kernel.exists_measurable_map_eq_unitInterval (Md.strat n i))).1

lemma rep_law (n : ℕ) (i : Fin (k+1)) (a : Hist k n × Fin K) :
    (volume : Measure unitInterval).map (rep Md n i a) = Md.strat n i a :=
  (Classical.choose_spec (Kernel.exists_measurable_map_eq_unitInterval (Md.strat n i))).2 a

/-- `rep`, moved to `0` on the null set where it leaves the grid. -/
def bidc (n : ℕ) (i : Fin (k+1)) (h : Hist k n) (c : Fin K) (u : unitInterval) : ℝ :=
  if rep Md n i (h, c) u ∈ D then rep Md n i (h, c) u else 0

lemma bidc_mem (n i h c u) : bidc Md n i h c u ∈ D := by
  unfold bidc; split
  · assumption
  · exact Md.zero_mem

lemma bidc_meas (n : ℕ) (i : Fin (k+1)) :
    Measurable (fun p : (Hist k n × Fin K) × unitInterval => bidc Md n i p.1.1 p.1.2 p.2) := by
  have r : Measurable (fun p : (Hist k n × Fin K) × unitInterval => rep Md n i p.1 p.2) :=
    rep_meas Md n i
  exact Measurable.ite (r D.measurableSet) r measurable_const

lemma bidc_law (n : ℕ) (i : Fin (k+1)) (h : Hist k n) (c : Fin K) :
    (volume : Measure unitInterval).map (bidc Md n i h c) = Md.strat n i (h, c) := by
  rw [← rep_law Md n i (h, c)]
  refine Measure.map_congr ?_
  have m : Measurable (rep Md n i (h, c)) :=
    (rep_meas Md n i).comp (measurable_const.prodMk measurable_id)
  have : ∀ᵐ u ∂(volume : Measure unitInterval), rep Md n i (h, c) u ∈ D := by
    rw [ae_iff]
    have := Md.strat_grid n i (h, c)
    rw [← rep_law Md n i (h, c), Measure.map_apply m D.measurableSet.compl] at this
    exact this
  exact this.mono fun u hu => if_pos hu

/-! ## One round -/

abbrev Draw (k : ℕ) := Fin (k+1) → ℝ × unitInterval
abbrev unif : Measure unitInterval := volume

def cells (x : Draw k) : Fin (k+1) → Fin K := fun j => Md.cell (x j).1
def bids (n : ℕ) (h : Hist k n) (x : Draw k) : Fin (k+1) → ℝ :=
  fun j => bidc Md n j h (Md.cell (x j).1) (x j).2
def outc (n : ℕ) (h : Hist k n) (x : Draw k) (w : Fin (k+1)) : Out k :=
  (fun j => (x j).1, bids Md n h x, w)

lemma cells_meas : Measurable (cells Md (k := k)) :=
  measurable_pi_iff.2 fun j => Md.cell_meas.comp (measurable_pi_apply j).fst

lemma bids_meas (n : ℕ) : Measurable (fun p : Hist k n × Draw k => bids Md n p.1 p.2) := by
  refine measurable_pi_iff.2 fun j => ?_
  have m : Measurable (fun p : Hist k n × Draw k => p.2 j) :=
    (measurable_pi_apply j).comp measurable_snd
  exact (bidc_meas Md n j).comp
    ((measurable_fst.prodMk (Md.cell_meas.comp m.fst)).prodMk m.snd)

lemma arg_meas (n : ℕ) : Measurable (fun p : Hist k n × Draw k =>
    (p.1, cells Md p.2, bids Md n p.1 p.2)) :=
  measurable_fst.prodMk (((cells_meas Md).comp measurable_snd).prodMk (bids_meas Md n))

lemma outc_meas (n : ℕ) (w : Fin (k+1)) :
    Measurable (fun p : Hist k n × Draw k => outc Md n p.1 p.2 w) :=
  (measurable_pi_iff.2 fun j => ((measurable_pi_apply j).comp measurable_snd).fst).prodMk
    ((bids_meas Md n).prodMk measurable_const)

/-- The winning probability in a round, as a function of the past and the draws. -/
def qr (n : ℕ) (w : Fin (k+1)) (p : Hist k n × Draw k) : ℝ :=
  Md.tie n w (p.1, cells Md p.2, bids Md n p.1 p.2)

lemma qr_meas (n : ℕ) (w : Fin (k+1)) : Measurable (qr Md n w) :=
  (Md.tie_meas n w).comp (arg_meas Md n)

/-- The law of round `n` given the past. -/
def stepM (n : ℕ) (h : Hist k n) : Measure (Out k) :=
  ∑ w, ((π unif k).withDensity (fun x => ENNReal.ofReal (qr Md n w (h, x)))).map
    (fun x => outc Md n h x w)

lemma stepM_lint (n : ℕ) (h : Hist k n) {F : Out k → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ o, F o ∂(stepM Md n h)
      = ∫⁻ x, ∑ w, ENNReal.ofReal (qr Md n w (h, x)) * F (outc Md n h x w) ∂(π unif k) := by
  have mo : ∀ w, Measurable (fun x => outc Md n h x w) := fun w =>
    (outc_meas Md n w).comp measurable_prodMk_left
  have mq : ∀ w, Measurable (fun x => ENNReal.ofReal (qr Md n w (h, x))) := fun w =>
    ((qr_meas Md n w).comp measurable_prodMk_left).ennreal_ofReal
  unfold stepM
  rw [lintegral_finsetSum_measure, lintegral_finsetSum]
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [lintegral_map hF (mo w), lintegral_withDensity_eq_lintegral_mul _ (mq w)
      (show Measurable (fun x => F (outc Md n h x w)) from hF.comp (mo w))]
    rfl
  · exact fun w _ => (mq w).mul (hF.comp (mo w))

lemma sum_tie (n : ℕ) (p : Hist k n × Draw k) : ∑ w, ENNReal.ofReal (qr Md n w p) = 1 := by
  unfold qr
  rw [← ENNReal.ofReal_sum_of_nonneg (fun w _ => Md.tie0 _ _ _), Md.tie1, ENNReal.ofReal_one]

instance stepM_prob (n : ℕ) (h : Hist k n) : IsProbabilityMeasure (stepM Md n h) := by
  constructor
  rw [← lintegral_one, stepM_lint Md n h measurable_const]
  simp only [mul_one, sum_tie, lintegral_one, measure_univ]

lemma stepM_meas (n : ℕ) : Measurable (stepM Md n) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  have m1 : Measurable (A.indicator (1 : Out k → ℝ≥0∞)) := measurable_one.indicator hA
  have e : (fun h => stepM Md n h A) = fun h => ∫⁻ x, ∑ w, ENNReal.ofReal (qr Md n w (h, x))
      * A.indicator 1 (outc Md n h x w) ∂(π unif k) := by
    funext h
    rw [← lintegral_indicator_one hA, stepM_lint Md n h m1]
  rw [e]
  refine Measurable.lintegral_prod_right' (f := fun p : Hist k n × Draw k =>
    ∑ w, ENNReal.ofReal (qr Md n w p) * A.indicator 1 (outc Md n p.1 p.2 w)) ?_
  exact Finset.measurable_sum _ fun w _ =>
    (qr_meas Md n w).ennreal_ofReal.mul (m1.comp (outc_meas Md n w))

def stepK (n : ℕ) : Kernel (Hist k n) (Out k) := ⟨stepM Md n, stepM_meas Md n⟩
instance (n : ℕ) : IsMarkovKernel (stepK Md n) := ⟨fun h => stepM_prob Md n h⟩

/-- **The round law is the model.**  Types are fresh, independent and uniform; given the past
and the types the bids are independent, bidder `j` drawing from `strat n j (past, cell of t_j)`;
the winner is then drawn by the tie rule. -/
theorem round_law (n : ℕ) (h : Hist k n) {F : Out k → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ o, F o ∂(stepK Md n h)
      = ∫⁻ t, ∫⁻ b, ∑ w, ENNReal.ofReal (Md.tie n w (h, fun j => Md.cell (t j), b)) * F (t, b, w)
          ∂(Measure.pi fun j => Md.strat n j (h, Md.cell (t j)))
        ∂(Measure.pi fun _ : Fin (k+1) => τ) := by
  set G : (Fin (k+1) → ℝ) × (Fin (k+1) → ℝ) → ℝ≥0∞ := fun p =>
    ∑ w, ENNReal.ofReal (Md.tie n w (h, fun j => Md.cell (p.1 j), p.2)) * F (p.1, p.2, w) with hG
  have cm : Measurable (fun p : (Fin (k+1) → ℝ) × (Fin (k+1) → ℝ) =>
      (fun j => Md.cell (p.1 j))) :=
    measurable_pi_iff.2 fun j => Md.cell_meas.comp ((measurable_pi_apply j).comp measurable_fst)
  have Gm : Measurable G := by
    refine Finset.measurable_sum _ fun w _ => ?_
    refine ((Md.tie_meas n w).comp (measurable_const.prodMk
      (cm.prodMk measurable_snd))).ennreal_ofReal.mul (hF.comp ?_)
    exact measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
  set Φ : (Fin (k+1) → ℝ) × (Fin (k+1) → unitInterval) → ℝ≥0∞ := fun p =>
    G (p.1, fun j => bidc Md n j h (Md.cell (p.1 j)) (p.2 j)) with hΦ
  have bm : Measurable (fun p : (Fin (k+1) → ℝ) × (Fin (k+1) → unitInterval) =>
      (fun j => bidc Md n j h (Md.cell (p.1 j)) (p.2 j))) := by
    refine measurable_pi_iff.2 fun j => ?_
    exact (bidc_meas Md n j).comp ((measurable_const.prodMk (Md.cell_meas.comp
      ((measurable_pi_apply j).comp measurable_fst))).prodMk
      ((measurable_pi_apply j).comp measurable_snd))
  have Φm : Measurable Φ := Gm.comp (measurable_fst.prodMk bm)
  have split := measurePreserving_arrowProdEquivProdArrow ℝ unitInterval (Fin (k+1))
    (fun _ => τ) (fun _ => unif)
  show ∫⁻ o, F o ∂(stepM Md n h) = _
  rw [stepM_lint Md n h hF]
  have e : ∫⁻ x, ∑ w, ENNReal.ofReal (qr Md n w (h, x)) * F (outc Md n h x w) ∂(π unif k)
      = ∫⁻ p, Φ p ∂((Measure.pi fun _ : Fin (k+1) => τ).prod
          (Measure.pi fun _ : Fin (k+1) => unif)) := by
    rw [← split.map_eq, lintegral_map Φm split.measurable]
    rfl
  rw [e, lintegral_prod _ Φm.aemeasurable]
  refine lintegral_congr fun t => ?_
  have mj : ∀ j, Measurable (bidc Md n j h (Md.cell (t j))) := fun j =>
    (bidc_meas Md n j).comp ((measurable_const (a := (h, Md.cell (t j)))).prodMk measurable_id)
  have pm : (Measure.pi fun _ : Fin (k+1) => unif).map
        (fun u j => bidc Md n j h (Md.cell (t j)) (u j))
      = Measure.pi fun j => Md.strat n j (h, Md.cell (t j)) := by
    have : ∀ j, IsProbabilityMeasure (unif.map (bidc Md n j h (Md.cell (t j)))) := fun j =>
      (Measure.isProbabilityMeasure_map_iff (mj j).aemeasurable).2 inferInstance
    rw [Measure.pi_map_pi fun j => (mj j).aemeasurable]
    congr 1; funext j; exact bidc_law Md n j h _
  have mm : Measurable (fun u : Fin (k+1) → unitInterval =>
      (fun j => bidc Md n j h (Md.cell (t j)) (u j))) :=
    measurable_pi_iff.2 fun j => (mj j).comp (measurable_pi_apply j)
  rw [← pm]
  exact (lintegral_map (show Measurable fun b => G (t, b) from Gm.comp measurable_prodMk_left) mm).symm

/-! ## All rounds -/

/-- The law of the first `n` rounds. -/
def Pn : (n : ℕ) → Measure (Hist k n)
  | 0 => Measure.dirac Fin.elim0
  | n+1 => ((Pn n) ⊗ₘ (stepK Md n)).map (fun p => (Fin.snoc p.1 p.2 : Hist k (n+1)))

lemma snoc_meas (n : ℕ) : Measurable (fun p : Hist k n × Out k =>
    (Fin.snoc p.1 p.2 : Hist k (n+1))) := by
  refine measurable_pi_iff.2 fun j => ?_
  induction j using Fin.lastCases with
  | last => simp only [Fin.snoc_last]; exact measurable_snd
  | cast j => simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply j).comp measurable_fst

instance Pn_prob (n : ℕ) : IsProbabilityMeasure (Pn Md n) := by
  induction n with
  | zero => unfold Pn; infer_instance
  | succ n ih =>
    unfold Pn
    exact (Measure.isProbabilityMeasure_map_iff (snoc_meas n).aemeasurable).2 inferInstance

/-- The first `r` rounds of a longer history. -/
def res {r T : ℕ} (hr : r ≤ T) (h : Hist k T) : Hist k r := fun j => h (Fin.castLE hr j)

lemma res_meas {r T : ℕ} (hr : r ≤ T) : Measurable (res (k := k) hr) :=
  measurable_pi_iff.2 fun _ => measurable_pi_apply _

lemma Pn_res_succ (n : ℕ) : (Pn Md (n+1)).map (res (Nat.le_succ n)) = Pn Md n := by
  show (((Pn Md n) ⊗ₘ (stepK Md n)).map _).map _ = _
  rw [Measure.map_map (res_meas _) (snoc_meas n)]
  have : res (Nat.le_succ n) ∘ (fun p : Hist k n × Out k => (Fin.snoc p.1 p.2 : Hist k (n+1)))
      = Prod.fst := by
    funext p j
    show (Fin.snoc p.1 p.2 : Hist k (n+1)) (Fin.castLE (Nat.le_succ n) j) = p.1 j
    exact Fin.snoc_castSucc (α := fun _ => Out k) p.2 p.1 j
  rw [this]
  exact Measure.fst_compProd _ _

lemma Pn_res {r T : ℕ} (hr : r ≤ T) : (Pn Md T).map (res hr) = Pn Md r := by
  induction T, hr using Nat.le_induction with
  | base => exact Measure.map_id
  | succ n hn ih =>
    have : res (k := k) (hn.trans (Nat.le_succ n)) = res hn ∘ res (Nat.le_succ n) := rfl
    rw [this, ← Measure.map_map (res_meas _) (res_meas _), Pn_res_succ, ih]

/-- Past and outcome of round `r` under the law of `T` rounds. -/
lemma Pn_round {r T : ℕ} (hr : r < T) :
    (Pn Md T).map (fun h => (res hr.le h, h ⟨r, hr⟩)) = (Pn Md r) ⊗ₘ (stepK Md r) := by
  have e : (fun h : Hist k T => (res hr.le h, h ⟨r, hr⟩))
      = (fun h' : Hist k (r+1) => (res (Nat.le_succ r) h', h' (Fin.last r))) ∘ res hr := rfl
  have m : Measurable (fun h' : Hist k (r+1) => (res (Nat.le_succ r) h', h' (Fin.last r))) :=
    (res_meas _).prodMk (measurable_pi_apply _)
  rw [e, ← Measure.map_map m (res_meas _), Pn_res]
  show (((Pn Md r) ⊗ₘ (stepK Md r)).map _).map _ = _
  rw [Measure.map_map m (snoc_meas r)]
  refine (Measure.map_congr (ae_of_all _ fun p => ?_)).trans Measure.map_id
  refine Prod.ext ?_ ?_
  · funext j
    exact Fin.snoc_castSucc (α := fun _ => Out k) p.2 p.1 j
  · exact Fin.snoc_last (α := fun _ => Out k) p.2 p.1

/-- Expectation of a function of the past and the outcome of round `r`. -/
lemma round_int {r T : ℕ} (hr : r < T) {F : Hist k r × Out k → ℝ} (hF : Measurable F) {C : ℝ}
    (hC : ∀ p, |F p| ≤ C) :
    ∫ h, F (res hr.le h, h ⟨r, hr⟩) ∂(Pn Md T)
      = ∫ h, ∫ x, ∑ w, qr Md r w (h, x) * F (h, outc Md r h x w) ∂(π unif k) ∂(Pn Md r) := by
  have m : Measurable (fun h : Hist k T => (res hr.le h, h ⟨r, hr⟩)) :=
    (res_meas _).prodMk (measurable_pi_apply _)
  have := integral_map (μ := Pn Md T) m.aemeasurable (f := F) hF.aestronglyMeasurable
  rw [Pn_round] at this
  rw [← this]
  have i : Integrable F ((Pn Md r) ⊗ₘ (stepK Md r)) :=
    Integrable.of_bound hF.aestronglyMeasurable C (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs]; exact hC p)
  rw [Measure.integral_compProd i]
  refine integral_congr_ae (ae_of_all _ fun h => ?_)
  show ∫ o, F (h, o) ∂(stepM Md r h) = _
  have mo : ∀ w, Measurable (fun x => outc Md r h x w) := fun w =>
    (outc_meas Md r w).comp measurable_prodMk_left
  have mq : ∀ w, Measurable (fun x => qr Md r w (h, x)) := fun w =>
    (qr_meas Md r w).comp measurable_prodMk_left
  have Fm : Measurable (fun o => F (h, o)) := hF.comp measurable_prodMk_left
  have iF : Integrable (fun o => F (h, o)) (stepM Md r h) :=
    Integrable.of_bound Fm.aestronglyMeasurable C (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs]; exact hC _)
  unfold stepM at iF ⊢
  rw [integral_finsetSum_measure fun w _ => (integrable_finsetSum_measure.1 iF) w
    (Finset.mem_univ w)]
  beta_reduce
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [integral_map (mo w).aemeasurable Fm.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul (mq w).ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have : 0 ≤ qr Md r w (h, x) := Md.tie0 _ _ _
    simp only [smul_eq_mul, ENNReal.toReal_ofReal this]
  · intro w _
    refine Integrable.of_bound ((mq w).mul (Fm.comp (mo w))).aestronglyMeasurable C
      (ae_of_all _ fun x => ?_)
    have q0 : 0 ≤ qr Md r w (h, x) := Md.tie0 _ _ _
    have q1 : qr Md r w (h, x) ≤ 1 :=
      (Md.tie1 r _) ▸ Finset.single_le_sum (f := fun w => Md.tie r w (h, cells Md x, bids Md r h x))
        (fun _ _ => Md.tie0 _ _ _) (Finset.mem_univ w)
    show ‖qr Md r w (h, x) * F (h, outc Md r h x w)‖ ≤ C
    rw [norm_mul, Real.norm_of_nonneg q0, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (abs_nonneg _) q1).trans (hC _)

end B73R
end
end Rounds

/-! ## From the repeated auction to the stage games -/

section Rounds2
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace B73R
open B73 B73L ProbabilityTheory

variable {k K : ℕ} {D : Finset ℝ} (Md : Model k K D)

/-- The stage game of round `r` of `T`: the signal is the history, read up to round `r`. -/
def game (T : ℕ) (r : Fin T) : Play k (Hist k T) unitInterval where
  B i a := bidc Md r i (res r.2.le a.1) (Md.cell a.2.1) a.2.2
  hBm i := by
    have m : Measurable (fun a : Hist k T × (ℝ × unitInterval) =>
        ((res r.2.le a.1, Md.cell a.2.1), a.2.2)) :=
      (((res_meas _).comp measurable_fst).prodMk (Md.cell_meas.comp measurable_snd.fst)).prodMk
        measurable_snd.snd
    exact (bidc_meas Md r i).comp m
  hB0 i a := Md.grid0 _ (bidc_mem Md _ _ _ _ _)
  q i ω := qr Md r i (res r.2.le ω.1, ω.2)
  hqm i := (qr_meas Md r i).comp (((res_meas _).comp measurable_fst).prodMk measurable_snd)
  hq0 i ω := Md.tie0 _ _ _
  hq1 ω := Md.tie1 _ _
  hqw i ω h j := Md.tie_win _ _ _ _ _ h j

lemma tie_le_one (n : ℕ) (i : Fin (k+1)) (a) : Md.tie n i a ≤ 1 :=
  (Md.tie1 n a) ▸ Finset.single_le_sum (f := fun w => Md.tie n w a)
    (fun _ _ => Md.tie0 _ _ _) (Finset.mem_univ i)

/-- A round read from the law of `T` rounds. -/
lemma red {r T : ℕ} (hr : r < T) {Φ : Hist k r × Draw k → ℝ} (hΦ : Measurable Φ) {C : ℝ}
    (hC : ∀ p, |Φ p| ≤ C) :
    ∫ ω, Φ (res hr.le ω.1, ω.2) ∂(μ (Pn Md T) unif k)
      = ∫ h, ∫ x, Φ (h, x) ∂(π unif k) ∂(Pn Md r) := by
  have i : Integrable (fun ω => Φ (res hr.le ω.1, ω.2)) (μ (Pn Md T) unif k) :=
    Integrable.of_bound (hΦ.comp (((res_meas _).comp measurable_fst).prodMk
      measurable_snd)).aestronglyMeasurable C (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs]; exact hC _)
  unfold μ at i ⊢
  rw [integral_prod _ i]
  have m : StronglyMeasurable (fun h => ∫ x, Φ (h, x) ∂(π unif k)) :=
    hΦ.stronglyMeasurable.integral_prod_right'
  have := integral_map (μ := Pn Md T) (res_meas (k := k) hr.le).aemeasurable
    (f := fun h => ∫ x, Φ (h, x) ∂(π unif k)) m.aestronglyMeasurable
  rw [Pn_res] at this
  exact this.symm

/-- Under the law of the rounds every bid is on the grid. -/
lemma ae_grid {r T : ℕ} (hr : r < T) :
    ∀ᵐ h ∂(Pn Md T), ∀ j, (h ⟨r, hr⟩).2.1 j ∈ D := by
  refine ae_all_iff.2 fun j => ?_
  have A : MeasurableSet {p : Hist k r × Out k | p.2.2.1 j ∈ D} :=
    ((measurable_pi_apply j).comp measurable_snd.snd.fst) D.measurableSet
  have : ∀ᵐ p ∂((Pn Md r) ⊗ₘ (stepK Md r)), p.2.2.1 j ∈ D := by
    refine (Measure.ae_compProd_iff A).2 (ae_of_all _ fun h => ?_)
    have mm : Measurable (fun o : Out k => o.2.1 j) := (measurable_pi_apply j).comp measurable_snd.fst
    have B' : MeasurableSet {o : Out k | o.2.1 j ∉ D} := (mm D.measurableSet).compl
    rw [ae_iff]
    show stepM Md r h {o | o.2.1 j ∉ D} = 0
    rw [← lintegral_indicator_one B', stepM_lint Md r h (measurable_one.indicator B')]
    refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun x => ?_)
    refine Finset.sum_eq_zero fun w _ => ?_
    rw [indicator_of_notMem, mul_zero]
    exact fun h' => h' (bidc_mem Md _ _ _ _ _)
  rw [← Pn_round Md hr] at this
  exact ae_of_ae_map ((res_meas _).prodMk (measurable_pi_apply _)).aemeasurable this

lemma ae_types {r T : ℕ} (hr : r < T) (i : Fin (k+1)) :
    ∀ᵐ h ∂(Pn Md T), (h ⟨r, hr⟩).1 i ∈ Ioo (0:ℝ) 1 := by
  have A : MeasurableSet {p : Hist k r × Out k | p.2.1 i ∈ Ioo (0:ℝ) 1} :=
    ((measurable_pi_apply i).comp measurable_snd.fst) measurableSet_Ioo
  have : ∀ᵐ p ∂((Pn Md r) ⊗ₘ (stepK Md r)), p.2.1 i ∈ Ioo (0:ℝ) 1 := by
    refine (Measure.ae_compProd_iff A).2 (ae_of_all _ fun h => ?_)
    have mm : Measurable (fun o : Out k => o.1 i) := (measurable_pi_apply i).comp measurable_fst
    have B' : MeasurableSet {o : Out k | o.1 i ∉ Ioo (0:ℝ) 1} := (mm measurableSet_Ioo).compl
    rw [ae_iff]
    show stepM Md r h {o | o.1 i ∉ Ioo (0:ℝ) 1} = 0
    rw [← lintegral_indicator_one B', stepM_lint Md r h (measurable_one.indicator B')]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [π_types unif (k := k)] with x hx
    refine Finset.sum_eq_zero fun w _ => ?_
    rw [indicator_of_notMem, mul_zero]
    exact fun h' => h' (hx i)
  rw [← Pn_round Md hr] at this
  exact ae_of_ae_map ((res_meas _).prodMk (measurable_pi_apply _)).aemeasurable this

/-! ### The quantities of the paper -/

/-- Expected gain of the fixed bid `d` over the actual bid of `i` in round `r`, counted on the
event that `i` has the cell `c`; the bids of the others are kept and ties use the tie rule.  The
value is the cell value `val c`. -/
def reg (T : ℕ) (r : Fin T) (i : Fin (k+1)) (c : Fin K) (d : ℝ) : ℝ :=
  ∫ h, (if Md.cell ((h r).1 i) = c then
      (Md.val c - d) * Md.tie r i (res r.2.le h, fun j => Md.cell ((h r).1 j),
          Function.update (h r).2.1 i d)
        - (if (h r).2.2 = i then Md.val c - (h r).2.1 i else 0)
    else 0) ∂(Pn Md T)

/-- `R_{i,c}(T)`: the largest expected regret of cell `c` against a fixed grid bid. -/
def Reg (T : ℕ) (i : Fin (k+1)) (c : Fin K) : ℝ :=
  D.sup' ⟨0, Md.zero_mem⟩ fun d => ∑ r : Fin T, reg Md T r i c d

/-- `E |b_i(r) - β(t_i(r))|`. -/
def dist (v : ℝ → ℝ) (T : ℕ) (r : Fin T) (i : Fin (k+1)) : ℝ :=
  ∫ h, |(h r).2.1 i - beta v k ((h r).1 i)| ∂(Pn Md T)

/-! ### The same quantities in the stage game -/

def cu (i : Fin (k+1)) (c : Fin K) (x : Draw k) : Fin (k+1) → Fin K :=
  Function.update (cells Md x) i c
def bu (n : ℕ) (i : Fin (k+1)) (h : Hist k n) (x : Draw k) (b : ℝ) : Fin (k+1) → ℝ :=
  Function.update (bids Md n h x) i b
/-- Probability that `i`, in cell `c` and bidding `b`, wins. -/
def qd (n : ℕ) (i : Fin (k+1)) (c : Fin K) (h : Hist k n) (x : Draw k) (b : ℝ) : ℝ :=
  Md.tie n i (h, cu Md i c x, bu Md n i h x b)
def ownb (n : ℕ) (i : Fin (k+1)) (c : Fin K) (h : Hist k n) (x : Draw k) : ℝ :=
  bidc Md n i h c (x i).2

lemma cu_meas (i : Fin (k+1)) (c : Fin K) : Measurable (cu Md i c) := by
  refine measurable_pi_iff.2 fun j => ?_
  by_cases hj : j = i
  · subst hj; simp only [cu, Function.update_self]; exact measurable_const
  · simp only [cu, Function.update_of_ne hj]
    exact (measurable_pi_apply j).comp (cells_meas Md)

lemma qd_meas (n : ℕ) (i : Fin (k+1)) (c : Fin K) {α : Type*} [MeasurableSpace α]
    {h : α → Hist k n} {x : α → Draw k} {b : α → ℝ} (hh : Measurable h) (hx : Measurable x)
    (hb : Measurable b) : Measurable (fun a => qd Md n i c (h a) (x a) (b a)) := by
  refine (Md.tie_meas n i).comp (hh.prodMk (((cu_meas Md i c).comp hx).prodMk
    (measurable_pi_iff.2 fun j => ?_)))
  by_cases hj : j = i
  · subst hj; simp only [bu, Function.update_self]; exact hb
  · simp only [bu, Function.update_of_ne hj]
    exact (measurable_pi_apply j).comp ((bids_meas Md n).comp (hh.prodMk hx))

lemma ownb_meas (n : ℕ) (i : Fin (k+1)) (c : Fin K) {α : Type*} [MeasurableSpace α]
    {h : α → Hist k n} {x : α → Draw k} (hh : Measurable h) (hx : Measurable x) :
    Measurable (fun a => ownb Md n i c (h a) (x a)) := by
  have m : Measurable (fun a => ((h a, c), (x a i).2)) :=
    (hh.prodMk measurable_const).prodMk ((measurable_pi_apply i).comp hx).snd
  exact (bidc_meas Md n i).comp m

/-- A bound for the cell values. -/
def vmax : ℝ := ∑ c, Md.val c
lemma val_le (c : Fin K) : Md.val c ≤ vmax Md :=
  Finset.single_le_sum (fun c _ => Md.val0 c) (Finset.mem_univ c)

def urd (n : ℕ) (i : Fin (k+1)) (c : Fin K) (p : Hist k n × Draw k) : ℝ :=
  qd Md n i c p.1 p.2 (ownb Md n i c p.1 p.2) * (Md.val c - ownb Md n i c p.1 p.2)
def wrd (n : ℕ) (i : Fin (k+1)) (c : Fin K) (d : ℝ) (p : Hist k n × Draw k) : ℝ :=
  qd Md n i c p.1 p.2 d

def ur (T : ℕ) (r : Fin T) (i : Fin (k+1)) (c : Fin K) : ℝ :=
  ∫ h, ∫ x, urd Md r i c (h, x) ∂(π unif k) ∂(Pn Md r)
def wr (T : ℕ) (r : Fin T) (i : Fin (k+1)) (c : Fin K) (d : ℝ) : ℝ :=
  ∫ h, ∫ x, wrd Md r i c d (h, x) ∂(π unif k) ∂(Pn Md r)

lemma urd_meas (n : ℕ) (i : Fin (k+1)) (c : Fin K) : Measurable (urd Md n i c) := by
  have o := ownb_meas Md n i c (measurable_fst (α := Hist k n) (β := Draw k)) measurable_snd
  exact (qd_meas Md n i c measurable_fst measurable_snd o).mul (measurable_const.sub o)

lemma wrd_meas (n : ℕ) (i : Fin (k+1)) (c : Fin K) (d : ℝ) : Measurable (wrd Md n i c d) :=
  qd_meas Md n i c measurable_fst measurable_snd measurable_const

lemma qd01 (n i c) (h : Hist k n) (x b) : |qd Md n i c h x b| ≤ 1 := by
  rw [qd, abs_of_nonneg (Md.tie0 _ _ _)]; exact tie_le_one Md _ _ _

lemma val_bid {Bm : ℝ} (hD : ∀ d ∈ D, d ≤ Bm) (c : Fin K) {b : ℝ} (hb : b ∈ D) :
    |Md.val c - b| ≤ vmax Md + Bm := by
  have h1 := Md.val0 c
  have h2 := Md.grid0 b hb
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_of_nonneg h1]; exact val_le Md c
  · rw [abs_of_nonneg h2]; exact hD b hb

lemma grid_bdd (Md : Model k K D) : ∃ Bm : ℝ, ∀ d ∈ D, d ≤ Bm :=
  ⟨D.sup' ⟨0, Md.zero_mem⟩ id, fun d hd => Finset.le_sup' id hd⟩

lemma urd_bdd {Bm : ℝ} (hD : ∀ d ∈ D, d ≤ Bm) (n i c) (p : Hist k n × Draw k) :
    |urd Md n i c p| ≤ vmax Md + Bm := by
  unfold urd
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (qd01 Md _ _ _ _ _ _)).trans
    (val_bid Md hD c (bidc_mem Md _ _ _ _ _))

/-- Averaging over the type of `i` on its cell: the cell has its own probability. -/
lemma cell_split {n : ℕ} (i : Fin (k+1)) (c : Fin K) (h : Hist k n) {Φ : Draw k → ℝ}
    (hm : Measurable Φ) {C : ℝ} (hC : ∀ x, |Φ x| ≤ C)
    (inv : ∀ t x, Φ (Function.update x i (t, (x i).2)) = Φ x) :
    ∫ x, (if Md.cell (x i).1 = c then Φ x else 0) ∂(π unif k)
      = τ.real (Md.cell ⁻¹' {c}) * ∫ x, Φ x ∂(π unif k) := by
  set F : Draw k → ℝ := fun x => if Md.cell (x i).1 = c then Φ x else 0 with hF
  have Em : MeasurableSet (Md.cell ⁻¹' {c}) := Md.cell_meas (measurableSet_singleton c)
  have Fm : Measurable F := Measurable.ite
    ((Md.cell_meas.comp (measurable_pi_apply i).fst) (measurableSet_singleton c)) hm
    measurable_const
  have U := upd_pres unif (k := k) i
  have Fi : Integrable F (π unif k) :=
    Integrable.of_bound Fm.aestronglyMeasurable C (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, hF]; simp only; split
      · exact hC x
      · rw [abs_zero]; exact (abs_nonneg _).trans (hC x))
  have Gi : Integrable (fun q : ℝ × Draw k => F (Function.update q.2 i (q.1, (q.2 i).2)))
      (τ.prod (π unif k)) := U.integrable_comp_of_integrable Fi
  have e : ∫ x, F x ∂(π unif k)
      = ∫ t, ∫ x, F (Function.update x i (t, (x i).2)) ∂(π unif k) ∂τ := by
    rw [← integral_prod _ Gi]
    have := integral_map (μ := τ.prod (π unif k)) U.measurable.aemeasurable (f := F)
      Fm.aestronglyMeasurable
    rw [U.map_eq] at this
    exact this
  have e2 : ∀ t, ∫ x, F (Function.update x i (t, (x i).2)) ∂(π unif k)
      = (Md.cell ⁻¹' {c}).indicator (fun _ => ∫ x, Φ x ∂(π unif k)) t := by
    intro t
    by_cases ht : Md.cell t = c
    · rw [indicator_of_mem (show t ∈ Md.cell ⁻¹' {c} from ht)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [hF, Function.update_self, if_pos ht, inv]
    · rw [indicator_of_notMem (show t ∉ Md.cell ⁻¹' {c} from ht)]
      refine integral_eq_zero_of_ae (ae_of_all _ fun x => ?_)
      simp only [hF, Function.update_self, if_neg ht, Pi.zero_apply]
  rw [e, integral_congr_ae (ae_of_all _ e2), integral_indicator_const _ Em, smul_eq_mul]

lemma cu_upd (i : Fin (k+1)) (c : Fin K) (x : Draw k) (y : ℝ × unitInterval) :
    cu Md i c (Function.update x i y) = cu Md i c x := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [cu]
  · simp [cu, cells, Function.update_of_ne hj]

lemma bu_upd (n : ℕ) (i : Fin (k+1)) (h : Hist k n) (x : Draw k) (y : ℝ × unitInterval) (b : ℝ) :
    bu Md n i h (Function.update x i y) b = bu Md n i h x b := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [bu]
  · simp [bu, bids, Function.update_of_ne hj]

lemma qd_upd (n : ℕ) (i : Fin (k+1)) (c : Fin K) (h : Hist k n) (x : Draw k)
    (y : ℝ × unitInterval) (b : ℝ) :
    qd Md n i c h (Function.update x i y) b = qd Md n i c h x b := by
  unfold qd; rw [cu_upd, bu_upd]

lemma cu_self (i : Fin (k+1)) (c : Fin K) (x : Draw k) (hx : Md.cell (x i).1 = c) :
    cu Md i c x = cells Md x := by
  unfold cu; rw [← hx]; exact Function.update_eq_self i (cells Md x)

lemma bu_self (n : ℕ) (i : Fin (k+1)) (c : Fin K) (h : Hist k n) (x : Draw k)
    (hx : Md.cell (x i).1 = c) : bu Md n i h x (ownb Md n i c h x) = bids Md n h x := by
  unfold bu ownb; rw [← hx]; exact Function.update_eq_self i (bids Md n h x)

lemma int_bdd {α : Type*} [MeasurableSpace α] {m : Measure α} [IsFiniteMeasure m] {f : α → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) : Integrable f m :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]; exact hC x)

/-- A bounded function of a history of rounds, integrated over the draws, is integrable. -/
lemma int_inner {n : ℕ} {Φ : Hist k n × Draw k → ℝ} (hΦ : Measurable Φ) {C : ℝ}
    (hC : ∀ p, |Φ p| ≤ C) : Integrable (fun h => ∫ x, Φ (h, x) ∂(π unif k)) (Pn Md n) := by
  refine Integrable.of_bound hΦ.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable C
    (ae_of_all _ fun h => ?_)
  refine (norm_integral_le_of_norm_le_const (C := C) (ae_of_all _ fun x => ?_)).trans_eq
    (by rw [probReal_univ, mul_one])
  rw [Real.norm_eq_abs]; exact hC _

/-- **The paper's regret in the stage game.**  Since types are fresh, the expected regret of cell
`c` in round `r` is `q_c` times the regret of a type of that cell. -/
lemma reg_eq (T : ℕ) (r : Fin T) (i : Fin (k+1)) (c : Fin K) {d : ℝ} (hd : d ∈ D) :
    reg Md T r i c d
      = τ.real (Md.cell ⁻¹' {c}) * ((Md.val c - d) * wr Md T r i c d - ur Md T r i c) := by
  obtain ⟨Bm, hD⟩ := grid_bdd Md
  set C := vmax Md + Bm with hC
  have C0 : 0 ≤ C := (abs_nonneg _).trans (val_bid Md hD c Md.zero_mem)
  -- a bounded version of the integrand
  set F : Hist k r × Out k → ℝ := fun p =>
    if Md.cell (p.2.1 i) = c then
      (Md.val c - d) * Md.tie r i (p.1, fun j => Md.cell (p.2.1 j), Function.update p.2.2.1 i d)
        - (if p.2.2.2 = i then (if p.2.2.1 i ∈ D then Md.val c - p.2.2.1 i else 0) else 0)
    else 0 with hF
  have cm : ∀ j, Measurable (fun p : Hist k r × Out k => Md.cell (p.2.1 j)) := fun j =>
    Md.cell_meas.comp ((measurable_pi_apply j).comp measurable_snd.fst)
  have bm : Measurable (fun p : Hist k r × Out k => p.2.2.1 i) :=
    (measurable_pi_apply i).comp measurable_snd.snd.fst
  have Fm : Measurable F := by
    refine Measurable.ite (cm i (measurableSet_singleton c)) (Measurable.sub ?_ ?_)
      measurable_const
    · refine measurable_const.mul ((Md.tie_meas r i).comp (measurable_fst.prodMk
        ((measurable_pi_iff.2 cm).prodMk (measurable_pi_iff.2 fun j => ?_))))
      by_cases hj : j = i
      · subst hj; simp only [Function.update_self]; exact measurable_const
      · simp only [Function.update_of_ne hj]
        exact (measurable_pi_apply j).comp measurable_snd.snd.fst
    · exact Measurable.ite (measurable_snd.snd.snd (measurableSet_singleton i))
        (Measurable.ite (bm D.measurableSet) (measurable_const.sub bm) measurable_const)
        measurable_const
  have Fb : ∀ p, |F p| ≤ C + C := by
    intro p
    simp only [hF]
    split
    · refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg (Md.tie0 _ _ _)]
        exact (mul_le_of_le_one_right (abs_nonneg _) (tie_le_one Md _ _ _)).trans
          (val_bid Md hD c hd)
      · split
        · split
          · exact val_bid Md hD c ‹_›
          · rwa [abs_zero]
        · rwa [abs_zero]
    · rw [abs_zero]; linarith
  have e1 : reg Md T r i c d = ∫ h, F (res r.2.le h, h ⟨r, r.2⟩) ∂(Pn Md T) := by
    refine integral_congr_ae ((ae_grid Md r.2).mono fun h hh => ?_)
    have h' : (h r).2.1 i ∈ D := hh i
    simp only [hF, Fin.eta, if_pos h']
  have dm : Measurable (fun p : Hist k r × Draw k => wrd Md r i c d p) := wrd_meas Md r i c d
  set Ψ : Hist k r × Draw k → ℝ := fun p =>
    (Md.val c - d) * wrd Md r i c d p - urd Md r i c p with hΨ
  have Ψm : Measurable Ψ := (measurable_const.mul dm).sub (urd_meas Md r i c)
  have Ψb : ∀ p, |Ψ p| ≤ C + C := by
    intro p
    refine (abs_sub _ _).trans (add_le_add ?_ (urd_bdd Md hD _ _ _ _))
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (qd01 Md _ _ _ _ _ _)).trans
      (val_bid Md hD c hd)
  have e2 : ∀ h : Hist k r, ∫ x, ∑ w, qr Md r w (h, x) * F (h, outc Md r h x w) ∂(π unif k)
      = τ.real (Md.cell ⁻¹' {c}) * ∫ x, Ψ (h, x) ∂(π unif k) := by
    intro h
    have pt : ∀ x : Draw k, ∑ w, qr Md r w (h, x) * F (h, outc Md r h x w)
        = if Md.cell (x i).1 = c then Ψ (h, x) else 0 := by
      intro x
      by_cases hx : Md.cell (x i).1 = c
      · rw [if_pos hx]
        have e : ∀ w, F (h, outc Md r h x w) = (Md.val c - d) * wrd Md r i c d (h, x)
            - (if w = i then Md.val c - ownb Md r i c h x else 0) := by
          intro w
          have b : bids Md r h x i = ownb Md r i c h x := by unfold bids ownb; rw [hx]
          have bD : bids Md r h x i ∈ D := bidc_mem Md _ _ _ _ _
          have q : Md.tie r i (h, fun j => Md.cell (x j).1, Function.update (bids Md r h x) i d)
              = wrd Md r i c d (h, x) := by
            unfold wrd qd; rw [cu_self Md i c x hx]; rfl
          simp only [hF, outc, hx, if_true, if_pos bD, q]
          rw [b]
        have q2 : qr Md r i (h, x) = qd Md r i c h x (ownb Md r i c h x) := by
          unfold qd qr; rw [cu_self Md i c x hx, bu_self Md r i c h x hx]
        simp only [e, mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib, ← Finset.sum_mul,
          Finset.sum_ite_eq', Finset.mem_univ, if_true]
        have s1 : ∑ w, qr Md r w (h, x) = 1 := Md.tie1 _ _
        rw [s1, one_mul, q2]
        simp only [hΨ, urd]
        ring
      · rw [if_neg hx]
        refine Finset.sum_eq_zero fun w _ => ?_
        have : F (h, outc Md r h x w) = 0 := by
          simp only [hF, outc, hx, if_false]
        rw [this, mul_zero]
    rw [integral_congr_ae (ae_of_all _ pt)]
    refine cell_split Md i c h (Φ := fun x => Ψ (h, x)) (Ψm.comp measurable_prodMk_left)
      (fun x => Ψb _) fun t x => ?_
    have o : ownb Md r i c h (Function.update x i (t, (x i).2)) = ownb Md r i c h x := by
      unfold ownb; rw [Function.update_self]
    simp only [hΨ, urd, wrd, o, qd_upd]
  have w1 : Integrable (fun h => ∫ x, wrd Md r i c d (h, x) ∂(π unif k)) (Pn Md r) :=
    int_inner Md (wrd_meas Md r i c d) (C := 1) fun p => qd01 Md _ _ _ _ _ _
  have u1 : Integrable (fun h => ∫ x, urd Md r i c (h, x) ∂(π unif k)) (Pn Md r) :=
    int_inner Md (urd_meas Md r i c) fun p => urd_bdd Md hD _ _ _ _
  rw [e1, round_int Md r.2 Fm Fb, integral_congr_ae (ae_of_all _ e2), integral_const_mul]
  congr 1
  unfold wr ur
  rw [← integral_const_mul, ← integral_sub (w1.const_mul _) u1]
  refine integral_congr_ae (ae_of_all _ fun h => ?_)
  have wi : Integrable (fun x => wrd Md r i c d (h, x)) (π unif k) :=
    int_bdd ((wrd_meas Md r i c d).comp measurable_prodMk_left) (C := 1) fun x => qd01 Md _ _ _ _ _ _
  have ui : Integrable (fun x => urd Md r i c (h, x)) (π unif k) :=
    int_bdd ((urd_meas Md r i c).comp measurable_prodMk_left) fun x => urd_bdd Md hD _ _ _ _
  show ∫ x, (Md.val c - d) * wrd Md r i c d (h, x) - urd Md r i c (h, x) ∂(π unif k) = _
  rw [integral_sub (wi.const_mul _) ui, integral_const_mul]

/-- The payoff of a type of the stage game depends only on its cell. -/
lemma uval_game (T : ℕ) (r : Fin T) (i : Fin (k+1)) (t : ℝ) :
    uval (game Md T r) (Pn Md T) unif (fun t => Md.val (Md.cell t)) i t
      = ur Md T r i (Md.cell t) := by
  obtain ⟨Bm, hD⟩ := grid_bdd Md
  set c := Md.cell t with hc
  set G := game Md T r with hG
  have um := upd_meas2 (R := unitInterval) i t (S := Hist k T)
  have qm : Measurable (fun ω => G.q i (upd i t ω)) := (G.hqm i).comp um
  have bm : Measurable (fun ω => G.b i (upd i t ω)) := (G.bm i).comp um
  have pm : Measurable (fun ω => G.q i (upd i t ω) * G.b i (upd i t ω)) := qm.mul bm
  have bB : ∀ ω, G.b i ω ≤ Bm := fun ω => hD _ (bidc_mem Md _ _ _ _ _)
  have qi : Integrable (fun ω => G.q i (upd i t ω)) (μ (Pn Md T) unif k) :=
    int_bdd qm (C := 1) fun ω => by
      rw [abs_of_nonneg (G.hq0 _ _)]; exact G.q_le_one _ _
  have pi : Integrable (fun ω => G.q i (upd i t ω) * G.b i (upd i t ω)) (μ (Pn Md T) unif k) :=
    int_bdd pm (C := Bm) fun ω => by
      rw [abs_of_nonneg (mul_nonneg (G.hq0 _ _) (show 0 ≤ G.b i (upd i t ω) from G.hB0 _ _))]
      exact (mul_le_of_le_one_left (G.hB0 _ _) (G.q_le_one _ _)).trans (bB _)
  have eW : (G.W (Pn Md T) unif i t).toReal = ∫ ω, G.q i (upd i t ω) ∂(μ (Pn Md T) unif k) := by
    rw [integral_eq_lintegral_of_nonneg_ae (f := fun ω => G.q i (upd i t ω))
      (ae_of_all _ fun ω => G.hq0 _ _) qm.aestronglyMeasurable]
    rfl
  have eP : (G.Pay (Pn Md T) unif i t).toReal
      = ∫ ω, G.q i (upd i t ω) * G.b i (upd i t ω) ∂(μ (Pn Md T) unif k) := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (f := fun ω => G.q i (upd i t ω) * G.b i (upd i t ω))
      (ae_of_all _ fun ω => mul_nonneg (G.hq0 _ _) (G.hB0 _ _)) pm.aestronglyMeasurable]
    rfl
  have e : ∀ ω : Hist k T × Draw k,
      Md.val c * G.q i (upd i t ω) - G.q i (upd i t ω) * G.b i (upd i t ω)
        = urd Md r i c (res r.2.le ω.1, ω.2) := by
    intro ω
    set x' := Function.update ω.2 i (t, (ω.2 i).2) with hx'
    have cx : Md.cell (x' i).1 = c := by rw [hx', Function.update_self]
    have o : ownb Md r i c (res r.2.le ω.1) x' = ownb Md r i c (res r.2.le ω.1) ω.2 := by
      unfold ownb; rw [hx', Function.update_self]
    have bb : G.b i (upd i t ω) = ownb Md r i c (res r.2.le ω.1) ω.2 := by
      rw [← o]; show bids Md r (res r.2.le ω.1) x' i = _
      unfold bids ownb; rw [cx]
    have qq : G.q i (upd i t ω)
        = qd Md r i c (res r.2.le ω.1) ω.2 (ownb Md r i c (res r.2.le ω.1) ω.2) := by
      show qr Md r i (res r.2.le ω.1, x') = _
      rw [← qd_upd Md r i c (res r.2.le ω.1) ω.2 (t, (ω.2 i).2), ← hx', ← o]
      unfold qd qr; rw [cu_self Md i c x' cx, bu_self Md r i c _ x' cx]
    rw [bb, qq]; unfold urd; ring
  unfold uval
  rw [eW, eP]
  change Md.val c * ∫ ω, G.q i (upd i t ω) ∂(μ (Pn Md T) unif k)
    - ∫ ω, G.q i (upd i t ω) * G.b i (upd i t ω) ∂(μ (Pn Md T) unif k) = ur Md T r i c
  rw [← integral_const_mul, ← integral_sub (qi.const_mul _) pi,
    integral_congr_ae (ae_of_all _ e)]
  exact red Md r.2 (urd_meas Md r i c) fun p => urd_bdd Md hD _ _ _ _

/-- A grid bid wins at least when all rival bids are below it. -/
lemma H_game (hk : 1 ≤ k) (T : ℕ) (r : Fin T) (i : Fin (k+1)) (c : Fin K) (d : ℝ) :
    (game Md T r).H (Pn Md T) unif hk i d ≤ wr Md T r i c d := by
  set G := game Md T r with hG
  have m : MeasurableSet {ω | G.M hk i ω < d} := measurableSet_lt (G.Mm hk i) measurable_const
  have e : wr Md T r i c d = ∫ ω, wrd Md r i c d (res r.2.le ω.1, ω.2) ∂(μ (Pn Md T) unif k) :=
    (red Md r.2 (wrd_meas Md r i c d) (C := 1) fun p => qd01 Md _ _ _ _ _ _).symm
  have wi : Integrable (fun ω : Hist k T × Draw k => wrd Md r i c d (res r.2.le ω.1, ω.2))
      (μ (Pn Md T) unif k) :=
    int_bdd ((wrd_meas Md r i c d).comp (((res_meas _).comp measurable_fst).prodMk
      measurable_snd)) (C := 1) fun p => qd01 Md _ _ _ _ _ _
  rw [e]
  show (μ (Pn Md T) unif k).real {ω | G.M hk i ω < d} ≤ _
  rw [← integral_indicator_one m]
  refine integral_mono ((integrable_const (1:ℝ)).indicator m) wi fun ω => ?_
  by_cases h : G.M hk i ω < d
  · rw [indicator_of_mem (show ω ∈ {ω | G.M hk i ω < d} from h)]
    set h' := res r.2.le ω.1
    have z : ∀ j, j ≠ i → Md.tie r j (h', cu Md i c ω.2, bu Md r i h' ω.2 d) = 0 := by
      intro j hj
      by_contra hq
      have := Md.tie_win _ _ _ _ _ hq i
      simp only [bu, Function.update_self, Function.update_of_ne hj] at this
      have le : G.b j ω ≤ G.M hk i ω :=
        Finset.le_sup' (fun j => G.b j ω) (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)
      exact absurd h (not_lt.2 (this.trans le))
    have one := Md.tie1 r (h', cu Md i c ω.2, bu Md r i h' ω.2 d)
    rw [Finset.sum_eq_single i (fun j _ hj => z j hj)
      (fun h => absurd (Finset.mem_univ i) h)] at one
    exact one.ge
  · rw [indicator_of_notMem (show ω ∉ {ω | G.M hk i ω < d} from h)]
    exact Md.tie0 _ _ _

/-- The distance to `β` in the stage game is the one in the repeated auction. -/
lemma dist_game (hk : 1 ≤ k) {v : ℝ → ℝ} (hv : Value v) (T : ℕ) (r : Fin T) (i : Fin (k+1)) :
    ∫ ω, |(game Md T r).b i ω - beta v k (ω.2 i).1| ∂(μ (Pn Md T) unif k) = dist Md v T r i := by
  obtain ⟨Bm, hD⟩ := grid_bdd Md
  have βc : Continuous (fun t : ℝ => beta v k (cT t)) :=
    (hv.beta_cont hk).comp_continuous
      (continuous_subtype_val.comp (continuous_projIcc (h := zero_le_one' ℝ))) (fun t => (cT t).2)
  obtain ⟨M, hM⟩ : ∃ M, ∀ t : ℝ, |beta v k (cT t)| ≤ M := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hv.beta_cont hk)
    exact ⟨M, fun t => by simpa only [Real.norm_eq_abs] using hM _ (cT t).2⟩
  have B0 : 0 ≤ Bm := hD 0 Md.zero_mem
  set Φ : Hist k r × Draw k → ℝ := fun p =>
    |bids Md r p.1 p.2 i - beta v k (cT (p.2 i).1)| with hΦ
  have Φm : Measurable Φ :=
    (((measurable_pi_apply i).comp (bids_meas Md r)).sub
      (βc.measurable.comp ((measurable_pi_apply i).comp measurable_snd).fst)).abs
  have bb : ∀ b ∈ D, |b| ≤ Bm := fun b hb => by
    rw [abs_of_nonneg (Md.grid0 b hb)]; exact hD b hb
  have Φb : ∀ p, |Φ p| ≤ Bm + M := fun p => by
    simp only [hΦ, abs_abs]
    exact (abs_sub _ _).trans (add_le_add (bb _ (bidc_mem Md _ _ _ _ _)) (hM _))
  set F : Hist k r × Out k → ℝ := fun p =>
    |(if p.2.2.1 i ∈ D then p.2.2.1 i else 0) - beta v k (cT (p.2.1 i))| with hF
  have bm : Measurable (fun p : Hist k r × Out k => p.2.2.1 i) :=
    (measurable_pi_apply i).comp measurable_snd.snd.fst
  have Fm : Measurable F :=
    ((Measurable.ite (bm D.measurableSet) bm measurable_const).sub
      (βc.measurable.comp ((measurable_pi_apply i).comp measurable_snd.fst))).abs
  have Fb : ∀ p, |F p| ≤ Bm + M := fun p => by
    simp only [hF, abs_abs]
    refine (abs_sub _ _).trans (add_le_add ?_ (hM _))
    split
    · exact bb _ ‹_›
    · rwa [abs_zero]
  have e1 : dist Md v T r i = ∫ h, F (res r.2.le h, h ⟨r, r.2⟩) ∂(Pn Md T) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_grid Md r.2, ae_types Md r.2 i] with h h1 h2
    have h1' : (h r).2.1 i ∈ D := h1 i
    have h2' : (cT ((h r).1 i) : ℝ) = (h r).1 i := cT_val h2
    simp only [hF, Fin.eta, if_pos h1', h2']
  have e2 : ∫ ω, |(game Md T r).b i ω - beta v k (ω.2 i).1| ∂(μ (Pn Md T) unif k)
      = ∫ ω, Φ (res r.2.le ω.1, ω.2) ∂(μ (Pn Md T) unif k) := by
    refine integral_congr_ae ((types_ae (Pn Md T) unif i).mono fun ω h => ?_)
    have h' : (cT (ω.2 i).1 : ℝ) = (ω.2 i).1 := cT_val h
    simp only [hΦ, h']
    rfl
  rw [e2, e1, red Md r.2 Φm Φb, round_int Md r.2 Fm Fb]
  refine integral_congr_ae (ae_of_all _ fun h => integral_congr_ae (ae_of_all _ fun x => ?_))
  have bD : bids Md r h x i ∈ D := bidc_mem Md _ _ _ _ _
  have e : ∀ w, F (h, outc Md r h x w) = Φ (h, x) := fun w => by
    simp only [hF, hΦ, outc, if_pos bD]
  have s1 : ∑ w, qr Md r w (h, x) = 1 := Md.tie1 _ _
  simp only [e]
  rw [← Finset.sum_mul, s1, one_mul]

/-! ## The corollary for learners -/

/-- The cell values and the grid are within `η` of the value law and of `[0, β(1)]`. -/
structure Fine (Md : Model k K D) (v : ℝ → ℝ) (Bm η : ℝ) : Prop where
  values : ∫ t, |Md.val (Md.cell t) - v t| ∂τ < η
  bound : ∀ d ∈ D, d ≤ Bm
  grid : ∀ d ∈ Icc (0:ℝ) (beta v k 1), ∃ d' ∈ D, d ≤ d' ∧ d' ≤ d + η

/-- **The corollary for learners, in the uniform form.**  `η` depends only on `v`, the
number of bidders, the bid bound and `ε`. -/
theorem learning (hk : 1 ≤ k) {v : ℝ → ℝ} (hv : Value v) (Bm : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ (K : ℕ) (D : Finset ℝ) (Md : Model k K D), Fine Md v Bm η →
      ∀ (T : ℕ) [NeZero T], (∀ i, ∑ c, max (Reg Md T i c) 0 / T < η) →
        ∀ i, (∑ r : Fin T, dist Md v T r i) / T < ε := by
  obtain ⟨η, η0, hL⟩ := theorem_L_uniform.{0} (B := Bm) hk hv hε
  refine ⟨η, η0, fun K D Md hf T _ hR i => ?_⟩
  obtain ⟨Bm', hD⟩ := grid_bdd Md
  have hBd : ∃ C : ℝ, ∀ r j y, (game Md T r).B j y ≤ C :=
    ⟨Bm', fun r j y => hD _ (bidc_mem Md _ _ _ _ _)⟩
  set V : ℝ → ℝ := fun t => Md.val (Md.cell t) with hV
  have Vm : Measurable V := (measurable_of_countable Md.val).comp Md.cell_meas
  have Vi : Integrable V τ := int_bdd Vm (C := vmax Md) fun t => by
    rw [abs_of_nonneg (Md.val0 _)]; exact val_le Md _
  have L := learners (game Md T) (Pn Md T) unif hk (cell := Md.cell) Md.cell_meas Md.cell_pos
    Md.val (D := D) Md.zero_mem hBd (fun r j c => ur Md T r j c) (fun r j c d => wr Md T r j c d)
    (fun r j => ae_of_all _ fun t => uval_game Md T r j t)
    (fun r j c d _ => H_game Md hk T r j c d)
  obtain ⟨L1, L2⟩ := L
  have Rg : ∀ (j : Fin (k+1)) (c : Fin K), (D.sup' ⟨0, Md.zero_mem⟩ fun d =>
      τ.real (Md.cell ⁻¹' {c}) * ∑ r, ((Md.val c - d) * wr Md T r j c d - ur Md T r j c))
        = Reg Md T j c := by
    intro j c
    refine Finset.sup'_congr _ rfl fun d hd => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => (reg_eq Md T r j c hd).symm
  simp only [Rg] at L1 L2
  set g : Game.{0} hk Bm v η :=
    { S := Fin T × Hist k T
      R := unitInterval
      G := avg (game Md T)
      σ := (round T).prod (Pn Md T)
      ρ := unif
      V := V
      Bn := ↑D
      e := fun j t => max (Reg Md T j (Md.cell t)) 0
        / (T * τ.real (Md.cell ⁻¹' {Md.cell t}))
      V_meas := Vm
      V_int := Vi
      V_nonneg := ae_of_all _ fun t => Md.val0 _
      V_close := hf.values
      grid_sub := fun d hd => ⟨Md.grid0 d hd, hf.bound d hd⟩
      grid_zero := Md.zero_mem
      grid_fine := hf.grid
      bids := fun j y => bidc_mem Md _ _ _ _ _
      e_int := fun j => (L2 j).1
      e_nonneg := fun j => ae_of_all _ (L2 j).2.1
      e_small := fun j => (L2 j).2.2.trans_lt (hR j)
      regret := fun j => L1 j } with hg
  have := hL g i
  have e := avg_dist (game Md T) (Pn Md T) unif hk hv hBd i
  change ∫ ω, |(avg (game Md T)).b i ω - beta v k (ω.2 i).1|
    ∂(μ ((round T).prod (Pn Md T)) unif k) < ε at this
  rw [e] at this
  simpa only [dist_game Md hk hv] using this

/-- The same with a regret level per cell, `η / (K+1)`. -/
theorem learning_level (hk : 1 ≤ k) {v : ℝ → ℝ} (hv : Value v) (Bm : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ (K : ℕ) (D : Finset ℝ) (Md : Model k K D), Fine Md v Bm η →
      ∀ (T : ℕ) [NeZero T], (∀ i c, Reg Md T i c / T < η / (K+1)) →
        ∀ i, (∑ r : Fin T, dist Md v T r i) / T < ε := by
  obtain ⟨η, η0, h⟩ := learning hk hv Bm hε
  refine ⟨η, η0, fun K D Md hf T _ hR => h K D Md hf T fun i => ?_⟩
  have T0 : (0:ℝ) < T := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne T)
  have K0 : (0:ℝ) < K + 1 := by positivity
  have each : ∀ c : Fin K, max (Reg Md T i c) 0 / T ≤ η / (K+1) := fun c => by
    rw [div_le_iff₀ T0]
    refine max_le ?_ (mul_nonneg (div_nonneg η0.le K0.le) T0.le)
    exact ((div_lt_iff₀ T0).1 (hR i c)).le
  refine (Finset.sum_le_sum fun c _ => each c).trans_lt ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_assoc',
    div_lt_iff₀ K0]
  nlinarith

/-- The same as in the paper: sublinear regret in every cell gives
`limsup_T (1/T) Σ_r E |b_i(r) - β(t_i(r))| < ε` for fine enough cells and grid. -/
theorem learning_limsup (hk : 1 ≤ k) {v : ℝ → ℝ} (hv : Value v) (Bm : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ (K : ℕ) (D : Finset ℝ) (Md : Model k K D), Fine Md v Bm η →
      (∀ i c, ∀ δ > 0, ∀ᶠ T : ℕ in atTop, Reg Md T i c / T < δ) →
        ∀ i, ∀ᶠ T : ℕ in atTop, (∑ r : Fin T, dist Md v T r i) / T < ε := by
  obtain ⟨η, η0, h⟩ := learning_level hk hv Bm hε
  refine ⟨η, η0, fun K D Md hf hR i => ?_⟩
  have δ0 : 0 < η / (K+1) := div_pos η0 (by positivity)
  have all : ∀ᶠ T : ℕ in atTop, ∀ j c, Reg Md T j c / T < η / (K+1) :=
    eventually_all.2 fun j => eventually_all.2 fun c => hR j c _ δ0
  filter_upwards [all, eventually_gt_atTop 0] with T hT T0
  have : NeZero T := ⟨T0.ne'⟩
  exact h K D Md hf T hT i

end B73R
end
end Rounds2

/-! ## A concrete algorithm: exponential weights on the grid, one instance per cell

Every bidder, after each round, computes for every grid bid `d` what `d` would have paid off
against the bids of the others (full information: the other bids and the tie rule are used), and
bids in cell `c` with weights `exp (γ · cumulative payoff of d in cell c)`. -/

section Hedging
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace B73R
open B73 B73L ProbabilityTheory

/-- The regret bound of exponential weights with full information, path by path. -/
lemma hedge_bound (E : Finset ℝ) (hE : E.Nonempty) (g : ℕ → ℝ → ℝ) {M γ : ℝ} (γ0 : 0 < γ)
    (hγ : γ * M ≤ 1) (hg : ∀ n, ∀ d ∈ E, |g n d| ≤ M) (T : ℕ) {d : ℝ} (hd : d ∈ E) :
    ∑ n ∈ Finset.range T, (g n d - ∑ x ∈ E,
        (Real.exp (γ * ∑ m ∈ Finset.range n, g m x)
          / ∑ y ∈ E, Real.exp (γ * ∑ m ∈ Finset.range n, g m y)) * g n x)
      ≤ Real.log E.card / γ + γ * T * M^2 := by
  set Z : ℕ → ℝ := fun n => ∑ y ∈ E, Real.exp (γ * ∑ m ∈ Finset.range n, g m y) with hZ
  set L : ℕ → ℝ := fun n => ∑ x ∈ E,
    (Real.exp (γ * ∑ m ∈ Finset.range n, g m x) / Z n) * g n x with hL
  have Zpos : ∀ n, 0 < Z n := fun n => Finset.sum_pos (fun _ _ => Real.exp_pos _) hE
  have M0 : 0 ≤ M := (abs_nonneg _).trans (hg 0 d hd)
  have step : ∀ n, Z (n+1) ≤ Z n * Real.exp (γ * L n + (γ * M)^2) := by
    intro n
    set p : ℝ → ℝ := fun x => Real.exp (γ * ∑ m ∈ Finset.range n, g m x) / Z n with hp
    have p0 : ∀ x, 0 ≤ p x := fun x => div_nonneg (Real.exp_pos _).le (Zpos n).le
    have p1 : ∑ x ∈ E, p x = 1 := by
      simp only [hp]; rw [← Finset.sum_div]; exact div_self (Zpos n).ne'
    have e : Z (n+1) = Z n * ∑ x ∈ E, p x * Real.exp (γ * g n x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_range_succ, mul_add, Real.exp_add]
      simp only [hp]
      rw [← mul_assoc, mul_div_cancel₀ _ (Zpos n).ne']
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (Zpos n).le
    have b : ∀ x ∈ E, p x * Real.exp (γ * g n x) ≤ p x * (1 + γ * g n x + (γ * M)^2) := by
      intro x hx
      refine mul_le_mul_of_nonneg_left ?_ (p0 x)
      have a : |γ * g n x| ≤ γ * M := by
        rw [abs_mul, abs_of_pos γ0]; exact mul_le_mul_of_nonneg_left (hg n x hx) γ0.le
      have := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le (a.trans hγ))
      have sq : (γ * g n x)^2 ≤ (γ * M)^2 :=
        sq_le_sq' (abs_le.1 a).1 (abs_le.1 a).2
      linarith
    refine (Finset.sum_le_sum b).trans ?_
    have : ∑ x ∈ E, p x * (1 + γ * g n x + (γ * M)^2)
        = 1 + γ * L n + (γ * M)^2 := by
      have e1 : ∀ x, p x * (1 + γ * g n x + (γ * M)^2)
          = p x * (1 + (γ * M)^2) + γ * (p x * g n x) := fun x => by ring
      simp only [e1, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, p1]
      simp only [hL, hp]
      ring
    rw [this]
    have := Real.add_one_le_exp (γ * L n + (γ * M)^2)
    linarith
  have all : ∀ n, Z n ≤ E.card * Real.exp (γ * ∑ m ∈ Finset.range n, L m + n * (γ * M)^2) := by
    intro n
    induction n with
    | zero => simp [hZ]
    | succ n ih =>
      refine (step n).trans ((mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le).trans_eq ?_)
      rw [mul_assoc, ← Real.exp_add, Finset.sum_range_succ]
      congr 2; push_cast; ring
  have low : Real.exp (γ * ∑ m ∈ Finset.range T, g m d) ≤ Z T :=
    Finset.single_le_sum (f := fun y => Real.exp (γ * ∑ m ∈ Finset.range T, g m y))
      (fun _ _ => (Real.exp_pos _).le) hd
  have c0 : (0:ℝ) < E.card := by exact_mod_cast hE.card_pos
  have := low.trans (all T)
  rw [← Real.exp_log c0, ← Real.exp_add, Real.exp_le_exp] at this
  change ∑ n ∈ Finset.range T, (g n d - L n) ≤ _
  rw [Finset.sum_sub_distrib]
  have e : Real.log E.card / γ + γ * T * M^2
      = (Real.log E.card + T * (γ * M)^2) / γ := by field_simp
  rw [e, le_div_iff₀ γ0]
  nlinarith

variable {k K : ℕ} {D : Finset ℝ} (Md : Model k K D)

/-- What the bid `d` pays off to `i` in cell `c` against the bids of the others in one round. -/
def gain (n : ℕ) (i : Fin (k+1)) (c : Fin K) (d : ℝ) (p : Hist k n × Out k) : ℝ :=
  if Md.cell (p.2.1 i) = c then
    (Md.val c - d) * Md.tie n i (p.1, fun j => Md.cell (p.2.1 j), Function.update p.2.2.1 i d)
  else 0

lemma gain_meas (n : ℕ) (i : Fin (k+1)) (c : Fin K) (d : ℝ) : Measurable (gain Md n i c d) := by
  have cm : ∀ j, Measurable (fun p : Hist k n × Out k => Md.cell (p.2.1 j)) := fun j =>
    Md.cell_meas.comp ((measurable_pi_apply j).comp measurable_snd.fst)
  refine Measurable.ite (cm i (measurableSet_singleton c)) ?_ measurable_const
  refine measurable_const.mul ((Md.tie_meas n i).comp (measurable_fst.prodMk
    ((measurable_pi_iff.2 cm).prodMk (measurable_pi_iff.2 fun j => ?_))))
  by_cases hj : j = i
  · subst hj; simp only [Function.update_self]; exact measurable_const
  · simp only [Function.update_of_ne hj]
    exact (measurable_pi_apply j).comp measurable_snd.snd.fst

lemma gain_bdd {Bm : ℝ} (hD : ∀ d ∈ D, d ≤ Bm) (n : ℕ) (i : Fin (k+1)) (c : Fin K) {d : ℝ}
    (hd : d ∈ D) (p : Hist k n × Out k) : |gain Md n i c d p| ≤ vmax Md + Bm := by
  unfold gain; split
  · rw [abs_mul, abs_of_nonneg (Md.tie0 _ _ _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (tie_le_one Md _ _ _)).trans
      (val_bid Md hD c hd)
  · rw [abs_zero]; exact (abs_nonneg _).trans (val_bid Md hD c hd)

/-- Cumulative gain of `d` over the past rounds. -/
def cum (n : ℕ) (i : Fin (k+1)) (c : Fin K) (d : ℝ) (h : Hist k n) : ℝ :=
  ∑ s : Fin n, gain Md s i c d (res s.2.le h, h s)

/-- The exponential weight of `d`. -/
def weight (γ : ℝ) (n : ℕ) (i : Fin (k+1)) (c : Fin K) (h : Hist k n) (d : ℝ) : ℝ :=
  Real.exp (γ * cum Md n i c d h) / ∑ y ∈ D, Real.exp (γ * cum Md n i c y h)

lemma weight0 (γ n i c h d) : 0 ≤ weight Md γ n i c h d :=
  div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)

lemma weight1 (γ n i c) (h : Hist k n) : ∑ d ∈ D, weight Md γ n i c h d = 1 := by
  unfold weight
  rw [← Finset.sum_div]
  exact div_self (Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨0, Md.zero_mem⟩).ne'

lemma weight_meas (γ : ℝ) (n : ℕ) (i : Fin (k+1)) (c : Fin K) (d : ℝ) :
    Measurable (fun h => weight Md γ n i c h d) := by
  have m : ∀ y, Measurable (fun h : Hist k n => Real.exp (γ * cum Md n i c y h)) := fun y => by
    unfold cum
    refine Real.measurable_exp.comp (measurable_const.mul
      (Finset.measurable_sum Finset.univ fun (s : Fin n) _ => ?_))
    exact (gain_meas Md s i c y).comp ((res_meas _).prodMk (measurable_pi_apply s))
  exact (m d).div (Finset.measurable_sum _ fun y _ => m y)

def mix (γ : ℝ) (n : ℕ) (i : Fin (k+1)) (a : Hist k n × Fin K) : Measure ℝ :=
  ∑ d ∈ D, ENNReal.ofReal (weight Md γ n i a.2 a.1 d) • Measure.dirac d

lemma mix_apply (γ n i a) (s : Set ℝ) (hs : MeasurableSet s) :
    mix Md γ n i a s
      = ∑ d ∈ D, ENNReal.ofReal (weight Md γ n i a.2 a.1 d) * s.indicator 1 d := by
  simp only [mix, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ hs]

lemma mix_meas (γ n i) : Measurable (mix Md γ n i) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp only [mix_apply Md γ n i _ s hs]
  refine Finset.measurable_sum _ fun d _ => Measurable.mul_const ?_ _
  exact ENNReal.measurable_ofReal.comp
    (measurable_from_prod_countable_left fun c => weight_meas Md γ n i c d)

/-- The same auction, every bidder running exponential weights with rate `γ` in every cell. -/
def hedge (γ : ℝ) : Model k K D :=
  { Md with
    strat := fun n i => ⟨mix Md γ n i, mix_meas Md γ n i⟩
    strat_markov := fun n i => ⟨fun a => ⟨by
      show mix Md γ n i a univ = 1
      rw [mix_apply Md γ n i a _ MeasurableSet.univ]
      simp only [indicator_univ, Pi.one_apply, mul_one]
      rw [← ENNReal.ofReal_sum_of_nonneg fun d _ => weight0 Md _ _ _ _ _ _, weight1,
        ENNReal.ofReal_one]⟩⟩
    strat_grid := fun n i a => by
      show mix Md γ n i a (↑D)ᶜ = 0
      rw [mix_apply Md γ n i a _ D.measurableSet.compl]
      refine Finset.sum_eq_zero fun d hd => ?_
      rw [indicator_of_notMem (show d ∉ (↑D : Set ℝ)ᶜ from fun h => h hd), mul_zero] }

/-- Resampling the whole draw of `i`. -/
lemma upd_full (i : Fin (k+1)) :
    MeasurePreserving (fun q : (ℝ × unitInterval) × Draw k => Function.update q.2 i q.1)
      ((ν unif).prod (π unif k)) (π unif k) := by
  have hm : Measurable (fun q : (ℝ × unitInterval) × Draw k => Function.update q.2 i q.1) := by
    refine measurable_pi_iff.2 fun j => ?_
    by_cases h : j = i
    · subst h
      simp only [Function.update_self]; exact measurable_fst
    · simp only [Function.update_of_ne h]
      exact (measurable_pi_apply j).comp measurable_snd
  refine ⟨hm, ?_⟩
  refine (Measure.pi_eq (μ := fun _ : Fin (k+1) => ν unif) fun A hA => ?_).symm
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hA)]
  have e : (fun q : (ℝ × unitInterval) × Draw k => Function.update q.2 i q.1) ⁻¹' univ.pi A
      = (A i) ×ˢ univ.pi (Function.update A i univ) := by
    ext q
    simp only [mem_preimage, mem_univ_pi, mem_prod]
    constructor
    · intro h
      refine ⟨by simpa using h i, fun j => ?_⟩
      by_cases hj : j = i
      · subst hj; simp
      · simpa [Function.update_of_ne hj] using h j
    · rintro ⟨h1, h2⟩ j
      by_cases hj : j = i
      · subst hj; simpa using h1
      · simpa [Function.update_of_ne hj] using h2 j
  rw [e, Measure.prod_prod]
  unfold π
  rw [Measure.pi_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => ν unif (A j)) (Finset.mem_univ i)]
  rw [Function.update_self, measure_univ, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- Winning probability of the bid `b` in cell `c`, over the draws of one round. -/
def win (n : ℕ) (i : Fin (k+1)) (c : Fin K) (h : Hist k n) (b : ℝ) : ℝ :=
  ∫ x, qd Md n i c h x b ∂(π unif k)

lemma win_meas_h (n i c b) : Measurable (fun h => win Md n i c h b) :=
  (qd_meas Md n i c measurable_fst measurable_snd
    (measurable_const (a := b))).stronglyMeasurable.integral_prod_right'.measurable

/-- The expected gain of `d` in a round, given the past. -/
lemma gain_round (n : ℕ) (i : Fin (k+1)) (c : Fin K) {d : ℝ} (hd : d ∈ D) (h : Hist k n) :
    ∫ x, ∑ w, qr Md n w (h, x) * gain Md n i c d (h, outc Md n h x w) ∂(π unif k)
      = τ.real (Md.cell ⁻¹' {c}) * ((Md.val c - d) * win Md n i c h d) := by
  obtain ⟨Bm, hD⟩ := grid_bdd Md
  have pt : ∀ x : Draw k, ∑ w, qr Md n w (h, x) * gain Md n i c d (h, outc Md n h x w)
      = if Md.cell (x i).1 = c then (Md.val c - d) * qd Md n i c h x d else 0 := by
    intro x
    have e : ∀ w, gain Md n i c d (h, outc Md n h x w)
        = if Md.cell (x i).1 = c then (Md.val c - d) * qd Md n i c h x d else 0 := by
      intro w
      by_cases hx : Md.cell (x i).1 = c
      · simp only [gain, outc, qd, bu, cu_self Md i c x hx]; rfl
      · simp only [gain, outc, hx, if_false]
    have s1 : ∑ w, qr Md n w (h, x) = 1 := Md.tie1 _ _
    simp only [e]
    rw [← Finset.sum_mul, s1, one_mul]
  rw [integral_congr_ae (ae_of_all _ pt)]
  have m : Measurable (fun x => (Md.val c - d) * qd Md n i c h x d) :=
    measurable_const.mul (qd_meas Md n i c measurable_const measurable_id measurable_const)
  rw [cell_split Md i c h m (C := vmax Md + Bm) (fun x => by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (qd01 Md _ _ _ _ _ _)).trans
      (val_bid Md hD c hd)) (fun t x => by simp only [qd_upd]), integral_const_mul]
  rfl

/-- The expected payoff of a type of cell `c` under exponential weights, given the past. -/
lemma urd_hedge (γ : ℝ) (n : ℕ) (i : Fin (k+1)) (c : Fin K) (h : Hist k n) :
    ∫ x, urd (hedge Md γ) n i c (h, x) ∂(π unif k)
      = ∑ d ∈ D, weight Md γ n i c h d * ((Md.val c - d) * win (hedge Md γ) n i c h d) := by
  set M := hedge Md γ with hM
  obtain ⟨Bm, hD⟩ := grid_bdd M
  have U := upd_full (k := k) i
  have um : Measurable (fun x => urd M n i c (h, x)) :=
    (urd_meas M n i c).comp measurable_prodMk_left
  have Fi : Integrable (fun x => urd M n i c (h, x)) (π unif k) :=
    int_bdd um fun x => urd_bdd M hD _ _ _ _
  have Gi : Integrable (fun q : (ℝ × unitInterval) × Draw k =>
      urd M n i c (h, Function.update q.2 i q.1)) ((ν unif).prod (π unif k)) :=
    U.integrable_comp_of_integrable Fi
  have e : ∫ x, urd M n i c (h, x) ∂(π unif k)
      = ∫ y, ∫ x, urd M n i c (h, Function.update x i y) ∂(π unif k) ∂(ν unif) := by
    rw [← integral_prod _ Gi]
    have := integral_map (μ := (ν unif).prod (π unif k)) U.measurable.aemeasurable
      (f := fun x => urd M n i c (h, x)) um.aestronglyMeasurable
    rw [U.map_eq] at this
    exact this
  set f : ℝ → ℝ := fun b => (M.val c - b) * win M n i c h b with hf
  have e2 : ∀ y : ℝ × unitInterval, ∫ x, urd M n i c (h, Function.update x i y) ∂(π unif k)
      = f (bidc M n i h c y.2) := by
    intro y
    have o : ∀ x, ownb M n i c h (Function.update x i y) = bidc M n i h c y.2 := fun x => by
      unfold ownb; rw [Function.update_self]
    have : ∀ x, urd M n i c (h, Function.update x i y)
        = (M.val c - bidc M n i h c y.2) * qd M n i c h x (bidc M n i h c y.2) := fun x => by
      unfold urd; simp only [o, qd_upd]; ring
    rw [integral_congr_ae (ae_of_all _ this), integral_const_mul]
    rfl
  have fm : Measurable f := by
    refine (measurable_const.sub measurable_id).mul ?_
    exact (qd_meas M n i c (α := ℝ × Draw k) measurable_const measurable_snd
      measurable_fst).stronglyMeasurable.integral_prod_right'.measurable
  have bm : Measurable (bidc M n i h c) := by
    have m : Measurable (fun u : unitInterval => ((h, c), u)) :=
      measurable_const.prodMk measurable_id
    exact (bidc_meas M n i).comp m
  rw [e, integral_congr_ae (ae_of_all _ e2)]
  unfold ν
  rw [integral_fun_snd (fun u => f (bidc M n i h c u)), probReal_univ, one_smul,
    ← integral_map bm.aemeasurable fm.aestronglyMeasurable, bidc_law]
  show ∫ b, f b ∂(mix Md γ n i (h, c)) = _
  unfold mix
  rw [integral_finsetSum_measure fun d _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (weight0 Md _ _ _ _ _ _),
    smul_eq_mul]
  rfl

set_option maxHeartbeats 1000000 in
/-- **Exponential weights have small regret**, against each other on the whole history:
`R_{i,c}(T) ≤ log |D| / γ + γ T M²` with `M` a bound for `|value - bid|`. -/
theorem Reg_hedge {Bm : ℝ} (hD : ∀ d ∈ D, d ≤ Bm) {γ : ℝ} (γ0 : 0 < γ)
    (hγ : γ * (vmax Md + Bm) ≤ 1) (T : ℕ) (i : Fin (k+1)) (c : Fin K) :
    Reg (hedge Md γ) T i c ≤ Real.log D.card / γ + γ * T * (vmax Md + Bm)^2 := by
  set N := hedge Md γ with hN
  set M := vmax Md + Bm with hM
  refine Finset.sup'_le _ _ fun d hd => ?_
  have C0 : 0 ≤ M := (abs_nonneg _).trans (val_bid Md hD c Md.zero_mem)
  set q := τ.real (Md.cell ⁻¹' {c}) with hq
  -- the gain of `d` and of the own weights in round `r`, read from the whole history
  set G : Fin T → Hist k T → ℝ := fun r h => gain Md r i c d (res r.2.le h, h r) with hG
  set F : (n : ℕ) → Hist k n × Out k → ℝ :=
    fun n p => ∑ x ∈ D, weight Md γ n i c p.1 x * gain Md n i c x p with hF
  set P : Fin T → Hist k T → ℝ := fun r h => F r (res r.2.le h, h r) with hP
  have Fm : ∀ n, Measurable (F n) := fun n => Finset.measurable_sum _ fun x _ =>
    ((weight_meas Md γ n i c x).comp measurable_fst).mul (gain_meas Md n i c x)
  have Fb : ∀ n p, |F n p| ≤ M := by
    intro n p
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun x => weight Md γ n i c p.1 x * M) fun x hx => ?_).trans_eq
      (by rw [← Finset.sum_mul, weight1, one_mul])
    rw [abs_mul, abs_of_nonneg (weight0 Md _ _ _ _ _ _)]
    exact mul_le_mul_of_nonneg_left (gain_bdd Md hD _ _ _ hx _) (weight0 Md _ _ _ _ _ _)
  have rm : ∀ r : Fin T, Measurable (fun h : Hist k T => (res (k := k) r.2.le h, h r)) :=
    fun r => (res_meas _).prodMk (measurable_pi_apply r)
  have Gi : ∀ r, Integrable (G r) (Pn N T) := fun r =>
    int_bdd ((gain_meas Md r i c d).comp (rm r)) fun h => gain_bdd Md hD _ _ _ hd _
  have Pi' : ∀ r, Integrable (P r) (Pn N T) := fun r =>
    int_bdd ((Fm r).comp (rm r)) fun h => Fb _ _
  have EG : ∀ r : Fin T, ∫ h, G r h ∂(Pn N T) = q * ((Md.val c - d) * wr N T r i c d) := by
    intro r
    have := round_int N r.2 (gain_meas Md r i c d) (C := M) (fun p => gain_bdd Md hD _ _ _ hd p)
    refine this.trans ?_
    have gr : ∀ h : Hist k r, ∫ x, ∑ w, qr N r w (h, x) * gain Md r i c d (h, outc N r h x w)
        ∂(π unif k) = q * ((Md.val c - d) * win N r i c h d) := fun h => gain_round N r i c hd h
    rw [integral_congr_ae (ae_of_all _ gr), integral_const_mul, integral_const_mul]
    rfl
  have EP : ∀ r : Fin T, ∫ h, P r h ∂(Pn N T) = q * ur N T r i c := by
    intro r
    have := round_int N r.2 (Fm r) (C := M) (Fb r)
    refine this.trans ?_
    unfold ur
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun h => ?_)
    dsimp only
    rw [urd_hedge Md γ r i c h]
    have gi : ∀ x ∈ D, Integrable (fun y : Draw k => ∑ w, qr N r w (h, y)
        * gain Md r i c x (h, outc N r h y w)) (π unif k) := by
      intro x hx
      refine integrable_finsetSum _ fun w _ => ?_
      have om : Measurable (fun y : Draw k => (h, outc N r h y w)) := by
        have m : Measurable (fun y : Draw k => (h, y)) := measurable_prodMk_left
        exact measurable_const.prodMk ((outc_meas N r w).comp m)
      refine int_bdd (((qr_meas N r w).comp measurable_prodMk_left).mul
        ((gain_meas Md r i c x).comp om)) (C := M) fun y => ?_
      show |N.tie _ _ _ * _| ≤ M
      rw [abs_mul, abs_of_nonneg (N.tie0 _ _ _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (tie_le_one N _ _ _)).trans
        (gain_bdd Md hD _ _ _ hx _)
    have e : ∀ y : Draw k, ∑ w, qr N r w (h, y) * F r (h, outc N r h y w)
        = ∑ x ∈ D, weight Md γ r i c h x
          * ∑ w, qr N r w (h, y) * gain Md r i c x (h, outc N r h y w) := by
      intro y
      simp only [hF, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun w _ => by ring
    rw [integral_congr_ae (ae_of_all _ e), integral_finsetSum _ fun x hx =>
      (gi x hx).const_mul _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    have := gain_round N r i c hx h
    change ∫ y, ∑ w, qr N r w (h, y) * gain Md r i c x (h, outc N r h y w) ∂(π unif k)
      = q * ((Md.val c - x) * win N r i c h x) at this
    rw [integral_const_mul, this]
    ring
  have path : ∀ h : Hist k T, ∑ r, (G r h - P r h)
      ≤ Real.log D.card / γ + γ * T * M^2 := by
    intro h
    set g : ℕ → ℝ → ℝ := fun n x =>
      if hn : n < T then gain Md n i c x (res hn.le h, h ⟨n, hn⟩) else 0 with hg
    have gb : ∀ n, ∀ x ∈ D, |g n x| ≤ M := by
      intro n x hx
      simp only [hg]; split
      · exact gain_bdd Md hD _ _ _ hx _
      · rwa [abs_zero]
    have B' := hedge_bound D ⟨0, Md.zero_mem⟩ g γ0 hγ gb T hd
    refine le_of_eq_of_le ?_ B'
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun r _ => ?_
    have gr : ∀ x, g r x = gain Md r i c x (res r.2.le h, h r) := fun x => by
      simp only [hg, dif_pos r.2, Fin.eta]
    have cm : ∀ x, ∑ m ∈ Finset.range r, g m x = cum Md r i c x (res r.2.le h) := by
      intro x
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hs : (s:ℕ) < T := s.2.trans r.2
      simp only [hg, dif_pos hs]
      rfl
    have e1 : G r h = gain Md r i c d (res r.2.le h, h r) := rfl
    have e2 : P r h = ∑ x ∈ D, weight Md γ r i c (res r.2.le h) x
        * gain Md r i c x (res r.2.le h, h r) := rfl
    rw [e1, e2, gr d]
    simp only [cm, gr, weight]
  have e : ∑ r : Fin T, reg N T r i c d = ∫ h, ∑ r, (G r h - P r h) ∂(Pn N T) := by
    rw [integral_finsetSum _ (f := fun (r : Fin T) (h : Hist k T) => G r h - P r h)
      fun r _ => (Gi r).sub (Pi' r)]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [integral_sub (Gi r) (Pi' r), EG, EP, reg_eq N T r i c hd]
    change q * ((Md.val c - d) * _ - _) = _
    ring
  rw [e]
  refine (integral_mono (integrable_finsetSum _ fun r _ => (Gi r).sub (Pi' r))
    (integrable_const _) path).trans_eq ?_
  rw [integral_const, probReal_univ, one_smul]

/-- **Learning, with no regret hypothesis.**  For cells and a grid that are fine enough there is a
rate `γ` such that, when every bidder runs exponential weights with that rate in every cell, the
average distance to `β` is below `ε` for all long enough horizons. -/
theorem learning_hedge (hk : 1 ≤ k) {v : ℝ → ℝ} (hv : Value v) (Bm : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ (K : ℕ) (D : Finset ℝ) (Md : Model k K D), Fine Md v Bm η →
      ∃ γ > 0, ∀ᶠ T : ℕ in atTop, ∀ i,
        (∑ r : Fin T, dist (hedge Md γ) v T r i) / T < ε := by
  obtain ⟨η, η0, h⟩ := learning_level hk hv Bm hε
  refine ⟨η, η0, fun K D Md hf => ?_⟩
  set M := vmax Md + Bm with hM
  have C0 : 0 ≤ M := by
    have h0 : (0:ℝ) ≤ Bm := hf.bound 0 Md.zero_mem
    exact add_nonneg (Finset.sum_nonneg fun c _ => Md.val0 c) h0
  set δ := η / (K+1) with hδ
  have δ0 : 0 < δ := div_pos η0 (by positivity)
  set γ := min (1 / (M+1)) (δ / (2 * (M^2+1))) with hγ
  have γ0 : 0 < γ := lt_min (by positivity) (by positivity)
  have g1 : γ * M ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right (min_le_left _ _) C0).trans ?_
    rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]; linarith
  have g2 : γ * M^2 ≤ δ / 2 := by
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg M)).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  refine ⟨γ, γ0, ?_⟩
  have big : ∀ᶠ T : ℕ in atTop, 2 * (Real.log D.card / γ) / δ < (T:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_gt_atTop _
  filter_upwards [big, eventually_gt_atTop 0] with T hT T0
  have : NeZero T := ⟨T0.ne'⟩
  have T0' : (0:ℝ) < T := by exact_mod_cast T0
  refine h K D (hedge Md γ) ⟨hf.values, hf.bound, hf.grid⟩ T fun i c => ?_
  rw [div_lt_iff₀ T0']
  refine (Reg_hedge Md hf.bound γ0 g1 T i c).trans_lt ?_
  have a : Real.log D.card / γ < δ / 2 * T := by
    rw [div_lt_iff₀ δ0] at hT; linarith
  have b : γ * T * M^2 ≤ δ / 2 * T := by
    rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right g2 T0'.le
  linarith

end B73R
end
end Hedging

/-! ## Non-vacuity: a fine model exists, so the hypotheses can be met -/

section Example
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace B73R
open B73 B73L ProbabilityTheory

lemma value_id : Value (fun t : ℝ => t) where
  meas := measurable_id
  pos _ h := h.1
  ratio s hs t ht _ := by
    show s / s ≤ t / t
    rw [div_self hs.1.ne', div_self ht.1.ne']
  int := (continuous_id.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioo_subset_Icc_self

/-- Uniform tie breaking among the highest bids. -/
def top {k : ℕ} (b : Fin (k+1) → ℝ) (j : Fin (k+1)) : ℝ :=
  if Finset.univ.sup' Finset.univ_nonempty b ≤ b j then 1 else 0

lemma top_sum {k : ℕ} (b : Fin (k+1) → ℝ) : 0 < ∑ j, top b j := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty b
  refine Finset.sum_pos' (fun j _ => ?_) ⟨j, Finset.mem_univ _, ?_⟩
  · unfold top; split <;> norm_num
  · unfold top; rw [if_pos hj.le]; norm_num

lemma top_meas {k : ℕ} (j : Fin (k+1)) : Measurable (fun b : Fin (k+1) → ℝ => top b j) := by
  have m : Measurable (fun b : Fin (k+1) → ℝ => Finset.univ.sup' Finset.univ_nonempty b) := by
    have := Finset.measurable_sup' (s := (Finset.univ : Finset (Fin (k+1))))
      Finset.univ_nonempty (f := fun j (b : Fin (k+1) → ℝ) => b j)
      (fun j _ => measurable_pi_apply j)
    convert this using 1
    funext b
    rw [Finset.sup'_apply]
  exact Measurable.ite (measurableSet_le m (measurable_pi_apply j)) measurable_const
    measurable_const

def exGrid (N : ℕ) : Finset ℝ := (Finset.range (N+2)).image fun j : ℕ => (j:ℝ) / (N+1)
def exCell (N : ℕ) (t : ℝ) : Fin (N+1) :=
  ⟨min ⌊(N+1) * t⌋₊ N, Nat.lt_succ_of_le (min_le_right _ _)⟩

lemma exCell_meas (N : ℕ) : Measurable (exCell N) := by
  have m : Measurable (fun t : ℝ => min ⌊(N+1) * t⌋₊ N) :=
    (Nat.measurable_floor.comp (measurable_const.mul measurable_id)).min measurable_const
  refine measurable_to_countable' fun c => ?_
  have : exCell N ⁻¹' {c} = (fun t : ℝ => min ⌊(N+1) * t⌋₊ N) ⁻¹' {(c:ℕ)} := by
    ext t; simp [exCell, Fin.ext_iff]
  rw [this]; exact m (measurableSet_singleton _)

lemma exCell_pos (N : ℕ) (c : Fin (N+1)) : 0 < τ.real (exCell N ⁻¹' {c}) := by
  have N0 : (0:ℝ) < N+1 := by positivity
  have cN : ((c:ℕ):ℝ) + 1 ≤ N+1 := by exact_mod_cast c.2
  set I := Ioo (((c:ℕ):ℝ) / (N+1)) ((((c:ℕ):ℝ)+1) / (N+1)) with hI
  have s1 : I ⊆ Ioo (0:ℝ) 1 := by
    refine Ioo_subset_Ioo (by positivity) ?_
    rw [div_le_one N0]; exact cN
  have s2 : I ⊆ exCell N ⁻¹' {c} := by
    intro t ht
    have t0 : 0 < t := (s1 ht).1
    have f : ⌊(N+1) * t⌋₊ = (c:ℕ) := by
      rw [Nat.floor_eq_iff (by positivity)]
      obtain ⟨h1, h2⟩ := ht
      rw [div_lt_iff₀ N0] at h1
      rw [lt_div_iff₀ N0] at h2
      constructor <;> linarith
    show exCell N t = c
    refine Fin.ext ?_
    show min ⌊(N+1) * t⌋₊ N = (c:ℕ)
    rw [f]; exact min_eq_left (Nat.lt_succ_iff.1 c.2)
  have v : τ.real I = 1 / (N+1) := by
    unfold τ
    rw [measureReal_restrict_apply (show MeasurableSet I from measurableSet_Ioo),
      inter_eq_left.2 s1, hI, Real.volume_real_Ioo_of_le]
    · ring
    · gcongr; linarith
  have : (0:ℝ) < 1 / (N+1) := by positivity
  exact (v ▸ this).trans_le (measureReal_mono s2)

def exModel (k N : ℕ) : Model k (N+1) (exGrid N) where
  cell := exCell N
  cell_meas := exCell_meas N
  cell_pos := exCell_pos N
  val c := ((c:ℕ):ℝ) / (N+1)
  val0 c := by positivity
  zero_mem := Finset.mem_image.2 ⟨0, Finset.mem_range.2 (by omega), by simp⟩
  grid0 d hd := by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hd
    positivity
  strat _ _ := Kernel.const _ (Measure.dirac 0)
  strat_markov _ _ := by infer_instance
  strat_grid n i a := by
    have h0 : (0:ℝ) ∈ exGrid N := Finset.mem_image.2 ⟨0, Finset.mem_range.2 (by omega), by simp⟩
    rw [Kernel.const_apply, Measure.dirac_apply' _ (exGrid N).measurableSet.compl,
      indicator_of_notMem (show (0:ℝ) ∉ (↑(exGrid N) : Set ℝ)ᶜ from fun h => h h0)]
  tie _ i a := top a.2.2 i / ∑ j, top a.2.2 j
  tie_meas n i := by
    have m : ∀ j, Measurable (fun a : Hist k n × (Fin (k+1) → Fin (N+1)) × (Fin (k+1) → ℝ) =>
        top a.2.2 j) := fun j => (top_meas j).comp measurable_snd.snd
    exact (m i).div (Finset.measurable_sum Finset.univ fun j _ => m j)
  tie0 _ i a := by
    refine div_nonneg ?_ (top_sum _).le
    unfold top; split <;> norm_num
  tie1 _ a := by
    rw [← Finset.sum_div]; exact div_self (top_sum _).ne'
  tie_win _ i h c b hne j := by
    have : Finset.univ.sup' Finset.univ_nonempty b ≤ b i := by
      by_contra hc
      refine hne ?_
      show top b i / _ = 0
      rw [top, if_neg hc, zero_div]
    exact (Finset.le_sup' b (Finset.mem_univ j)).trans this

lemma beta_id_one {k : ℕ} (hk : 1 ≤ k) : B73.beta (fun t => t) k 1 ≤ 1 := by
  unfold B73.beta
  have e : ∀ r : ℝ, r^(k-1) * r = r^k := fun r => by
    rw [← pow_succ, Nat.sub_add_cancel hk]
  simp only [e, one_pow, div_one]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    integral_pow, one_pow, zero_pow (Nat.succ_ne_zero k), sub_zero, mul_one_div,
    div_le_one (by positivity)]
  linarith

/-- The hypotheses `Fine` can be met for every `η`, here with the value `v t = t`. -/
theorem fine_exists {k : ℕ} (hk : 1 ≤ k) {η : ℝ} (hη : 0 < η) :
    ∃ (K : ℕ) (D : Finset ℝ) (Md : Model k K D), Fine Md (fun t => t) 1 η := by
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hη)
  have N0 : (0:ℝ) < N+1 := by positivity
  refine ⟨N+1, exGrid N, exModel k N, ⟨?_, ?_, ?_⟩⟩
  · have b : ∀ᵐ t ∂τ, ‖|(exModel k N).val ((exModel k N).cell t) - t|‖ ≤ 1 / (N+1) := by
      refine (ae_restrict_mem measurableSet_Ioo).mono fun t ht => ?_
      rw [Real.norm_eq_abs, abs_abs]
      show |((min ⌊(N+1) * t⌋₊ N : ℕ):ℝ) / (N+1) - t| ≤ 1 / (N+1)
      have t0 : 0 ≤ (N+1) * t := mul_nonneg N0.le ht.1.le
      have lt : ⌊(N+1) * t⌋₊ < N+1 := by
        rw [Nat.floor_lt t0]; push_cast
        exact mul_lt_of_lt_one_right N0 ht.2
      rw [min_eq_left (Nat.lt_succ_iff.1 lt)]
      have h1 := Nat.floor_le t0
      have h2 := Nat.lt_floor_add_one ((N+1) * t)
      have e : (⌊(N+1) * t⌋₊:ℝ) / (N+1) - t = ((⌊(N+1) * t⌋₊:ℝ) - (N+1) * t) / (N+1) := by
        field_simp
      rw [e, abs_div, abs_of_pos N0]
      gcongr
      rw [abs_le]; constructor <;> linarith
    have := norm_integral_le_of_norm_le_const b
    rw [probReal_univ, mul_one] at this
    exact ((Real.le_norm_self _).trans this).trans_lt (hN.trans (by linarith))
  · intro d hd
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hd
    rw [div_le_one N0]
    exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  · intro d hd
    have d1 : d ≤ 1 := hd.2.trans (beta_id_one hk)
    have t0 : 0 ≤ d * (N+1) := mul_nonneg hd.1 N0.le
    refine ⟨(⌈d * (N+1)⌉₊:ℝ) / (N+1), Finset.mem_image.2 ⟨_, ?_, rfl⟩, ?_, ?_⟩
    · have : ⌈d * (N+1)⌉₊ ≤ N+1 := by
        rw [Nat.ceil_le]; push_cast; exact mul_le_of_le_one_left N0.le d1
      exact Finset.mem_range.2 (by omega)
    · rw [le_div_iff₀ N0]; exact Nat.le_ceil _
    · have h := Nat.ceil_lt_add_one t0
      have s : (1:ℝ) / (N+1) < η := hN.trans (by linarith)
      have : (⌈d * (N+1)⌉₊:ℝ) / (N+1) ≤ d + 1 / (N+1) := by
        rw [div_le_iff₀ N0, add_mul, one_div_mul_cancel N0.ne']; exact h.le
      linarith

/-- With `v t = t` there are, for every `ε`, an auction on finitely many cells and bids and a
learning rate with which exponential-weights bidders are within `ε` of `β` on average. -/
theorem hedge_nonvacuous {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : ℕ) (D : Finset ℝ) (Md : Model k K D), ∃ γ > 0, ∀ᶠ T : ℕ in atTop, ∀ i,
      (∑ r : Fin T, dist (hedge Md γ) (fun t => t) T r i) / T < ε := by
  obtain ⟨η, η0, h⟩ := learning_hedge hk value_id 1 hε
  obtain ⟨K, D, Md, hf⟩ := fine_exists hk η0
  exact ⟨K, D, Md, h K D Md hf⟩

end B73R
end
end Example

#print axioms B73R.round_law
#print axioms B73R.reg_eq
#print axioms B73R.learning
#print axioms B73R.learning_level
#print axioms B73R.learning_limsup
#print axioms B73R.Reg_hedge
#print axioms B73R.learning_hedge
#print axioms B73R.fine_exists
#print axioms B73R.hedge_nonvacuous
