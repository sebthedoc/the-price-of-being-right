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
  ∀ i, ∀ᵐ t ∂τ, ∀ d : ℝ, 0 ≤ d → d < v t →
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
      ∀ d : ℝ, 0 ≤ d → d < v t → (v t - d) * G.H σ ρ hk i d
        ≤ v t * (G.W σ ρ i t).toReal - (G.Pay σ ρ i t).toReal := by
  filter_upwards [hR i, τ_ae_mem] with t ht hI
  have hvt := hv.pos t hI
  have hW : G.W σ ρ i t ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (G.W_le_one σ ρ i t)
  have hvW : ENNReal.ofReal (v t) * G.W σ ρ i t ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hW
  have key : ∀ d : ℝ, 0 ≤ d → d < v t → (v t - d) * G.H σ ρ hk i d + (G.Pay σ ρ i t).toReal
      ≤ v t * (G.W σ ρ i t).toReal := by
    intro d hd hdv
    have h := ht d hd hdv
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
  have h0 := key 0 le_rfl hvt
  rw [H0, mul_zero, zero_add] at h0
  refine ⟨hI, h0, fun d hd hdv => ?_⟩
  have := key d hd hdv
  linarith

lemma Pay_fin {v : ℝ → ℝ} {i : Fin (k+1)} {t : ℝ}
    (h : ENNReal.ofReal ((v t - 0) * G.H σ ρ hk i 0) + G.Pay σ ρ i t
      ≤ ENNReal.ofReal (v t) * G.W σ ρ i t) : G.Pay σ ρ i t ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ne_top_of_le_ne_top ENNReal.one_ne_top (G.W_le_one σ ρ i t))) (le_trans le_add_self h)

include hv hR in
lemma Pay_ae_fin (i : Fin (k+1)) : ∀ᵐ t ∂τ, G.Pay σ ρ i t ≠ ∞ := by
  filter_upwards [hR i, τ_ae_mem] with t ht hI
  exact G.Pay_fin σ ρ hk (ht 0 le_rfl (hv.pos t hI))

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
    have h := ht.2.2 _ hβ0 (hv.beta_lt hk hI)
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
/-! ## 7. Non-vacuity and the regret condition -/

namespace Play

/-- The usual regret condition, quantified as "for every deviation `d`, for almost every type",
with the deviation payoff bounded below by `(v - d) P(M < d)`, implies `NoRegret`
("for almost every type, for every `d`"). -/
lemma noRegret_of_forall_ae {v : ℝ → ℝ}
    (h : ∀ i, ∀ d : ℝ, 0 ≤ d → ∀ᵐ t ∂τ, d < v t →
      ENNReal.ofReal ((v t - d) * G.H σ ρ hk i d) + G.Pay σ ρ i t
        ≤ ENNReal.ofReal (v t) * G.W σ ρ i t) : G.NoRegret σ ρ hk v := by
  intro i
  have hq : ∀ᵐ t ∂τ, ∀ r : ℚ, (0:ℝ) ≤ r → (r:ℝ) < v t →
      ENNReal.ofReal ((v t - r) * G.H σ ρ hk i r) + G.Pay σ ρ i t
        ≤ ENNReal.ofReal (v t) * G.W σ ρ i t := by
    rw [ae_all_iff]; intro r
    by_cases hr : (0:ℝ) ≤ r
    · filter_upwards [h i r hr] with t ht _ using ht
    · exact Eventually.of_forall (fun _ h' => absurd h' hr)
  filter_upwards [hq, h i 0 le_rfl] with t ht h0 d hd hdv
  rcases eq_or_lt_of_le hd with hd0 | hd0
  · rw [← hd0] at hdv ⊢; exact h0 hdv
  obtain ⟨r, hrm, hr0, hrlim⟩ := exists_seq_strictMono_tendsto' hd0
  -- rationals just below d
  have hex : ∀ n, ∃ q : ℚ, r n < q ∧ (q:ℝ) < d := fun n => exists_rat_btwn (hr0 n).2
  choose s hs1 hs2 using hex
  have hslim : Tendsto (fun n => (s n : ℝ)) atTop (𝓝 d) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hrlim tendsto_const_nhds
      (fun n => (hs1 n).le) (fun n => (hs2 n).le)
  have hH : Tendsto (fun n => G.H σ ρ hk i (s n)) atTop (𝓝 (G.H σ ρ hk i d)) := by
    have hmono : ∀ a b : ℝ, a ≤ b → G.H σ ρ hk i a ≤ G.H σ ρ hk i b := fun a b hab =>
      measureReal_mono (fun ω (h : G.M hk i ω < a) => lt_of_lt_of_le h hab)
    have hr : Tendsto (fun n => G.H σ ρ hk i (r n)) atTop (𝓝 (G.H σ ρ hk i d)) := by
      have hU : (⋃ n, {ω : S × (Fin (k+1) → ℝ × R) | G.M hk i ω < r n})
          = {ω | G.M hk i ω < d} := by
        ext ω; simp only [mem_iUnion, mem_setOf_eq]
        constructor
        · rintro ⟨n, hn⟩; exact hn.trans (hr0 n).2
        · intro hω; exact ((tendsto_order.1 hrlim).1 _ hω).exists
      have := tendsto_measure_iUnion_atTop (μ := μ σ ρ k)
        (s := fun n => {ω : S × (Fin (k+1) → ℝ × R) | G.M hk i ω < r n})
        (fun a b hab ω (h : G.M hk i ω < r a) => lt_of_lt_of_le h (hrm.monotone hab))
      rw [hU] at this
      exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hr tendsto_const_nhds
      (fun n => hmono _ _ (hs1 n).le) (fun n => hmono _ _ (hs2 n).le)
  have hL : Tendsto (fun n => ENNReal.ofReal ((v t - s n) * G.H σ ρ hk i (s n)) + G.Pay σ ρ i t)
      atTop (𝓝 (ENNReal.ofReal ((v t - d) * G.H σ ρ hk i d) + G.Pay σ ρ i t)) :=
    (ENNReal.tendsto_ofReal ((tendsto_const_nhds.sub hslim).mul hH)).add tendsto_const_nhds
  refine le_of_tendsto' hL (fun n => ?_)
  refine ht (s n) ?_ ((hs2 n).trans hdv)
  exact (hr0 n).1.le.trans (hs1 n).le

/-- A deviation: `G'` is the same play except that bidder `i` always bids `d` (with its own tie rule
`G'.q`).  It wins at least when all others bid below `d`, and pays `d` when it wins, so its payoff is
at least `(v - d) P(M < d)` for `d ≤ v`. -/
lemma dev_bound (G' : Play k S R) (i : Fin (k+1)) (d : ℝ) (hd : ∀ y, G'.B i y = d)
    (ho : ∀ j, j ≠ i → G'.B j = G.B j) (t : ℝ) :
    ENNReal.ofReal (G.H σ ρ hk i d) ≤ G'.W σ ρ i t ∧
    G'.Pay σ ρ i t = ENNReal.ofReal d * G'.W σ ρ i t := by
  constructor
  · have hs : MeasurableSet {ω : S × (Fin (k+1) → ℝ × R) | G.M hk i ω < d} :=
      measurableSet_lt (G.Mm hk i) measurable_const
    rw [H, ofReal_measureReal, W, ← lintegral_indicator_one hs]
    refine lintegral_mono (fun ω => ?_)
    by_cases h : G.M hk i ω < d
    swap
    · rw [indicator_of_notMem (show ω ∉ {ω | G.M hk i ω < d} from h)]; exact zero_le
    rw [indicator_of_mem (show ω ∈ {ω | G.M hk i ω < d} from h), Pi.one_apply]
    have hq : G'.q i (upd i t ω) = 1 := by
      have hz : ∀ j, j ≠ i → G'.q j (upd i t ω) = 0 := by
        intro j hj
        by_contra hne
        have := G'.hqw j _ hne i
        have e1 : (upd i t ω).2 j = ω.2 j := by simp [upd, Function.update_of_ne hj]
        rw [hd, ho j hj, e1] at this
        have h2 : G.b j ω ≤ G.M hk i ω :=
          Finset.le_sup' (fun j => G.b j ω) (Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩)
        exact absurd (this.trans h2) (not_le.2 h)
      rw [← G'.hq1 (upd i t ω)]
      exact (Finset.sum_eq_single i (fun j _ hj => hz j hj)
        (fun h => absurd (Finset.mem_univ i) h)).symm
    rw [hq, ENNReal.ofReal_one]
  · have hd0 : 0 ≤ d := hd (Classical.choice (nonempty_of_isProbabilityMeasure σ), (0, Classical.choice
      (nonempty_of_isProbabilityMeasure ρ))) ▸ G'.hB0 i _
    rw [Pay, W, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr (fun ω => ?_)
    have : G'.b i (upd i t ω) = d := hd _
    rw [this, mul_comm, ENNReal.ofReal_mul hd0]

end Play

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
  filter_upwards [τ_ae_mem] with t ht d hd hdv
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

/-- The uniform law is admissible. -/
lemma value_uniform : Value (fun t : ℝ => t) where
  meas := measurable_id
  pos t ht := ht.1
  ratio a ha b hb _ := by simp only; rw [div_self ha.1.ne', div_self hb.1.ne']
  int := (continuous_id.integrableOn_Icc (a := (0:ℝ)) (b := 1)).mono_set Ioo_subset_Icc_self

/-! ## 8. Control: the condition on `v(t)/t` cannot be dropped -/

/-- A common known value `v = 1` (all hypotheses except the monotonicity of `v(t)/t`), three bidders:
two bid 1, the third bids 0.  Nobody regrets, and the third bidder does not bid `β = 1`. -/
theorem control_common_value :
    ∃ G : Play 2 Unit Unit,
      G.NoRegret (Measure.dirac ()) (Measure.dirac ()) one_le_two (fun _ => 1) ∧
      ¬ ∀ᵐ ω ∂(μ (Measure.dirac ()) (Measure.dirac ()) 2),
        G.b 2 ω = beta (fun _ => 1) 2 (ω.2 2).1 := by
  set B : Fin (2+1) → Unit × (ℝ × Unit) → ℝ := fun i _ => if i = 2 then 0 else 1 with hB
  set G : Play 2 Unit Unit := mkPlay B (fun _ => measurable_const)
    (fun i _ => by simp only [hB]; split <;> norm_num) with hG
  have hM : ∀ i ω, G.M one_le_two i ω = 1 := by
    intro i ω
    refine le_antisymm (Finset.sup'_le _ _ (fun j _ => ?_)) ?_
    · show (if j = 2 then (0:ℝ) else 1) ≤ 1
      split <;> norm_num
    · have : ∃ j : Fin 3, j ≠ i ∧ j ≠ 2 := by revert i; decide
      obtain ⟨j, hj, hj2⟩ := this
      refine le_trans ?_ (Finset.le_sup' (fun j => G.b j ω)
        (Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩))
      show (1:ℝ) ≤ if j = 2 then (0:ℝ) else 1
      rw [if_neg hj2]
  refine ⟨G, fun i => ?_, fun h => ?_⟩
  · refine Eventually.of_forall (fun t d hd hd1 => ?_)
    have hH : G.H (Measure.dirac ()) (Measure.dirac ()) one_le_two i d = 0 := by
      have : {ω : Unit × (Fin (2+1) → ℝ × Unit) | G.M one_le_two i ω < d} = ∅ := by
        ext ω; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_lt, hM]
        exact hd1.le
      rw [Play.H, this, measureReal_empty]
    rw [hH, mul_zero, ENNReal.ofReal_zero, zero_add, ENNReal.ofReal_one, one_mul]
    refine lintegral_mono (fun ω => ?_)
    refine ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (G.hq0 i _) ?_)
    show (if i = 2 then (0:ℝ) else 1) ≤ 1
    split <;> norm_num
  · have hbeta : ∀ t ∈ Ioo (0:ℝ) 1, beta (fun _ => (1:ℝ)) 2 t = 1 := by
      intro t ht
      have e := integral_Ioo_pow (k := 2) one_le_two ht.1.le
      rw [zero_pow two_ne_zero, sub_zero, integral_const_mul] at e
      unfold beta
      simp only [mul_one]
      rw [div_mul_eq_mul_div, e, div_self (pow_ne_zero _ ht.1.ne')]
    have : ∀ᵐ ω ∂(μ (Measure.dirac ()) (Measure.dirac ()) 2), False := by
      filter_upwards [h, types_ae_μ (k := 2) (Measure.dirac ()) (Measure.dirac ())] with ω hω ht
      rw [hbeta _ (ht 2)] at hω
      have : G.b 2 ω = 0 := by
        show (if (2 : Fin 3) = 2 then (0:ℝ) else 1) = 0
        exact if_pos rfl
      rw [this] at hω
      exact zero_ne_one hω
    exact Filter.eventually_false_iff_eq_bot.1 this |> (ae_neBot.2
      (IsProbabilityMeasure.ne_zero _)).ne

#print axioms usual_noRegret
#print axioms Play.noRegret_of_forall_ae
#print axioms Play.dev_bound
#print axioms control_common_value

end B73

/-! # Second half -/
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
  noRegret : ∀ i, ∀ᵐ t ∂τ, ∀ d, 0 ≤ d → d < v t →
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
        (∀ d, 0 ≤ d → d < v t →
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
    have dev : ∀ x, x ∈ Ioo (0:ℝ) 1 → (∀ d, 0 ≤ d → d < v x →
          ENNReal.ofReal ((v x - d) * G.H σ ρ hk i d) + Pay G σ ρ i x
            ≤ ENNReal.ofReal (v x) * W G σ ρ i x) →
        v x * (W G σ ρ i x).toReal - (Pay G σ ρ i x).toReal
          = (v x - beta v k x) * G.H σ ρ hk i (beta v k x) →
        ∀ d, 0 ≤ d → d < v x → (v x - d) * G.H σ ρ hk i d
          ≤ (v x - beta v k x) * G.H σ ρ hk i (beta v k x) := by
      intro x hx nr a d hd0 hd
      have hW : W G σ ρ i x ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (W_le G σ ρ i x)
      have hR : ENNReal.ofReal (v x) * W G σ ρ i x ≠ ∞ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hW
      have hN := nr d hd0 hd
      have hP : Pay G σ ρ i x ≠ ∞ := ne_top_of_le_ne_top hR (le_add_self.trans hN)
      have h0 : 0 ≤ (v x - d) * G.H σ ρ hk i d :=
        mul_nonneg (sub_nonneg.2 hd.le) measureReal_nonneg
      have := ENNReal.toReal_mono hR hN
      rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hP, ENNReal.toReal_ofReal h0,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (h.values.pos x hx).le] at this
      linarith
    have hst := hm hs ht hlt
    have d1 := dev _ ht nrt at' (beta v k q.1) (hb _ hs).1.le (hst.trans (hb _ ht).2)
    unfold B73b.Pair
    rw [← beta_eq h0.le, ← beta_eq (h0.trans hlt).le]
    constructor
    · linear_combination d1
    · have key : (v q.1 - beta v k q.2) * G.H σ ρ hk i (beta v k q.2)
          ≤ (v q.1 - beta v k q.1) * G.H σ ρ hk i (beta v k q.1) := by
        by_cases hc : beta v k q.2 < v q.1
        · exact dev _ hs nrs as _ (hb _ ht).1.le hc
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

#print axioms B73b.sub_beta
#print axioms B73b.beta_strict
#print axioms B73b.beta_lip
#print axioms B73b.beta_zero
#print axioms B73b.G_power
#print axioms B73b.constant_one
#print axioms B73.law
#print axioms B73.strategies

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
      noRegret := hR
      payoff_a := ha
      bound_b := hb
      winner_c := hc }
  refine strategies G σ ρ hk h ?_
  filter_upwards [hd] with s hs
  have hs' := (ae_restrict_iff' measurableSet_Ioi).1 hs
  filter_upwards [hs'] with z hz hz0
  exact (E1_facts ρ hk (G.A s z) (G.Am s z)).2.2 (hz hz0)

/-- The same with the usual regret condition: for every bidder `i` and every fixed bid `d ≥ 0`
there is the play `G'` in which `i` always bids `d` (the others unchanged, `G'.q` its tie rule), and
for almost every type deviating does not pay: `v W' - Pay' ≤ v W - Pay`. -/
theorem bids_eq_beta_of_deviations (hk : 1 ≤ k) {v : ℝ → ℝ} (hv : Value v)
    (hR : ∀ i, ∀ d : ℝ, 0 ≤ d → ∃ G' : Play k S R, (∀ y, G'.B i y = d) ∧
      (∀ j, j ≠ i → G'.B j = G.B j) ∧ ∀ᵐ t ∂τ,
        ENNReal.ofReal (v t) * G'.W σ ρ i t + G.Pay σ ρ i t
          ≤ ENNReal.ofReal (v t) * G.W σ ρ i t + G'.Pay σ ρ i t) :
    ∀ i, ∀ᵐ ω ∂(μ σ ρ k), G.b i ω = beta v k (ω.2 i).1 := by
  refine bids_eq_beta G σ ρ hk hv (G.noRegret_of_forall_ae σ ρ hk (fun i d hd => ?_))
  obtain ⟨G', hG1, hG2, h⟩ := hR i d hd
  filter_upwards [h] with t ht hdv
  have hb := G.dev_bound σ ρ hk G' i d hG1 hG2 t
  have hW : G'.W σ ρ i t ≠ ∞ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    refine (lintegral_mono (g := fun _ => 1) (fun ω => ?_)).trans (by simp)
    exact ENNReal.ofReal_le_one.2 (G'.q_le_one i _)
  have hP : G'.Pay σ ρ i t ≠ ∞ := hb.2 ▸ ENNReal.mul_ne_top ENNReal.ofReal_ne_top hW
  have e : ENNReal.ofReal (v t) * G'.W σ ρ i t
      = ENNReal.ofReal (v t - d) * G'.W σ ρ i t + G'.Pay σ ρ i t := by
    rw [hb.2, ← add_mul, ← ENNReal.ofReal_add (sub_nonneg.2 hdv.le) hd, sub_add_cancel]
  rw [e, add_right_comm] at ht
  have h1 := (ENNReal.add_le_add_iff_right hP).1 ht
  refine le_trans (add_le_add ?_ le_rfl) h1
  rw [ENNReal.ofReal_mul (sub_nonneg.2 hdv.le)]
  exact mul_le_mul_right hb.1 _

/-- **Non-vacuity, uniform law** `v t = t`: a play satisfying all hypotheses exists, and in it (as in
every other) each bidder bids `β(type) = k/(k+1) · type`. -/
theorem uniform_nonvacuous (hk : 1 ≤ k) :
    ∃ G : Play k S R, G.NoRegret σ ρ hk (fun t => t) ∧
      (∀ i, ∀ᵐ ω ∂(μ σ ρ k), G.b i ω = (k:ℝ)/(k+1) * (ω.2 i).1) := by
  obtain ⟨G, -, hG⟩ := usual_noRegret (S := S) (R := R) σ ρ hk value_uniform
  refine ⟨G, hG, fun i => ?_⟩
  filter_upwards [bids_eq_beta G σ ρ hk value_uniform hG i, types_ae_μ (k := k) σ ρ] with ω h ht
  rw [h]
  have h0 : (0:ℝ) < (ω.2 i).1 := (ht i).1
  have e := integral_Ioo_pow (k := k+1) (by omega) h0.le
  rw [zero_pow (Nat.succ_ne_zero k), sub_zero, integral_const_mul, Nat.add_sub_cancel] at e
  have e2 : ∫ r in Ioo 0 (ω.2 i).1, r^(k-1) * r = ∫ r in Ioo 0 (ω.2 i).1, r^k :=
    setIntegral_congr_fun measurableSet_Ioo (fun r _ => by
      rw [← pow_succ, Nat.sub_add_cancel hk])
  have e3 : ∫ r in Ioo 0 (ω.2 i).1, r^k = (ω.2 i).1^(k+1) / (k+1) := by
    rw [eq_div_iff (by positivity), mul_comm]; exact_mod_cast e
  unfold beta
  rw [e2, e3, pow_succ]
  have := h0.ne'
  field_simp

#print axioms bids_eq_beta
#print axioms bids_eq_beta_of_deviations
#print axioms uniform_nonvacuous
#print axioms usual_noRegret
#print axioms control_common_value

end B73
/-! # The condition on the law is sharp

Theorem: `v` continuous and strictly increasing on [0,1], `v 0 ≥ 0`, and
`v - beta ≤ (1/(k+1) - h) v` for some `h > 0`.  Then, with equal tie splitting, there is a no-regret
common-signal play (two signals) which is not the usual equilibrium. -/
namespace B73
open MeasureTheory Filter Set

structure Gap (k : ℕ) (v : ℝ → ℝ) : Prop where
  cont : ContinuousOn v (Icc 0 1)
  mono : StrictMonoOn v (Icc 0 1)
  v0 : 0 ≤ v 0
  gap : ∃ h > 0, ∀ t ∈ Ioc (0:ℝ) 1, v t - beta v k t ≤ (1/((k:ℝ)+1) - h) * v t

namespace Sharp

def cl (t : ℝ) : ℝ := max 0 (min t 1)
lemma cl_cont : Continuous cl := by unfold cl; fun_prop
lemma cl_mem (t : ℝ) : cl t ∈ Icc (0:ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
lemma cl_eq {t : ℝ} (h : t ∈ Icc (0:ℝ) 1) : cl t = t := by
  unfold cl; rw [min_eq_left h.2, max_eq_right h.1]
lemma cl_mono : Monotone cl := fun a b h => max_le_max le_rfl (min_le_min h le_rfl)

/-- `F a s = ∫_0^s w d(r+a)^k`. -/
noncomputable def F (k : ℕ) (w : ℝ → ℝ) (a s : ℝ) : ℝ := ∫ r in (0:ℝ)..s, k * (r+a)^(k-1) * w r

/-- The usual bid, written so as to be continuous at 0. -/
noncomputable def B (k : ℕ) (w : ℝ → ℝ) (s : ℝ) : ℝ := ∫ u in (0:ℝ)..1, k * u^(k-1) * w (s*u)

/-- The best reply in the pooled round: `bl = F / (s+a)^k`. -/
noncomputable def bl (k : ℕ) (w : ℝ → ℝ) (a s : ℝ) : ℝ := F k w a s / (s+a)^k

variable {k : ℕ} (hk : 1 ≤ k) {w : ℝ → ℝ} (wc : Continuous w) (wm : StrictMonoOn w (Icc 0 1))
  (w0 : 0 ≤ w 0)

lemma integral_pow' (hk : 1 ≤ k) (a x y : ℝ) :
    ∫ r in x..y, (k:ℝ) * (r+a)^(k-1) = (y+a)^k - (x+a)^k := by
  have h : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have e : ((k - 1 : ℕ):ℝ) + 1 = (k:ℝ) := by exact_mod_cast h
  have hk0 : (k:ℝ) ≠ 0 := by
    have : (0:ℝ) < k := by exact_mod_cast hk
    exact this.ne'
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_add_right (fun r : ℝ => r^(k-1)), integral_pow, h, e,
    mul_div_cancel₀ _ hk0]

include wc in
lemma F_cont (a : ℝ) : Continuous (F k w a) := by
  have : Continuous (fun r : ℝ => (k:ℝ) * (r+a)^(k-1) * w r) := by fun_prop
  exact intervalIntegral.continuous_primitive (fun x y => this.intervalIntegrable x y) 0

include wc in
lemma F_sub (a x y : ℝ) : F k w a y - F k w a x = ∫ r in x..y, k * (r+a)^(k-1) * w r := by
  have hc : Continuous (fun r : ℝ => (k:ℝ) * (r+a)^(k-1) * w r) := by fun_prop
  exact intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)

include hk wc wm in
/-- Bidding as type `t` is strictly better than as any other type `s`. -/
lemma best_lt {a s t : ℝ} (ha : 0 ≤ a) (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) (h : s ≠ t) :
    w t * (s+a)^k - F k w a s < w t * (t+a)^k - F k w a t := by
  have hc : Continuous (fun r : ℝ => (k:ℝ) * (r+a)^(k-1) * w r) := by fun_prop
  have hd : ∀ x y : ℝ, (∫ r in x..y, k * (r+a)^(k-1) * (w r - w t))
      = (F k w a y - F k w a x) - w t * ((y+a)^k - (x+a)^k) := by
    intro x y
    have h2 : Continuous (fun r : ℝ => (k:ℝ) * (r+a)^(k-1) * w t) := by fun_prop
    simp only [mul_sub]
    rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
      F_sub wc, intervalIntegral.integral_mul_const, integral_pow' hk]
    ring
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hpos : ∀ r : ℝ, 0 < r → 0 < (k:ℝ) * (r+a)^(k-1) := fun r hr =>
    mul_pos hk0 (pow_pos (by linarith) _)
  rcases lt_or_gt_of_ne h with h | h
  · have hp := intervalIntegral.intervalIntegral_pos_of_pos_on (a := s) (b := t)
      (f := fun r => k * (r+a)^(k-1) * (w t - w r))
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (fun r hr => mul_pos (hpos r (lt_of_le_of_lt hs.1 hr.1))
        (sub_pos.2 (wm ⟨hs.1.trans hr.1.le, hr.2.le.trans ht.2⟩ ht hr.2))) h
    have e : (∫ r in s..t, k * (r+a)^(k-1) * (w t - w r))
        = - ∫ r in s..t, k * (r+a)^(k-1) * (w r - w t) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr (fun r _ => by ring)
    rw [e, hd] at hp
    linarith
  · have hp := intervalIntegral.intervalIntegral_pos_of_pos_on (a := t) (b := s)
      (f := fun r => k * (r+a)^(k-1) * (w r - w t))
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (fun r hr => mul_pos (hpos r (lt_of_le_of_lt ht.1 hr.1))
        (sub_pos.2 (wm ht ⟨ht.1.trans hr.1.le, hr.2.le.trans hs.2⟩ hr.1))) h
    rw [hd] at hp
    linarith

include hk wc wm in
lemma best_le {a s t : ℝ} (ha : 0 ≤ a) (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    w t * (s+a)^k - F k w a s ≤ w t * (t+a)^k - F k w a t := by
  rcases eq_or_ne s t with h | h
  · rw [h]
  · exact (best_lt hk wc wm ha hs ht h).le

lemma F_zero (a : ℝ) : F k w a 0 = 0 := intervalIntegral.integral_same

include hk wc wm w0 in
lemma w_nonneg {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : 0 ≤ w t :=
  w0.trans (wm.monotoneOn ⟨le_rfl, zero_le_one⟩ ht ht.1)

include hk wc wm in
/-- `F a t ≤ w t ((t+a)^k - a^k)`. -/
lemma F_le {a t : ℝ} (ha : 0 ≤ a) (ht : t ∈ Icc (0:ℝ) 1) :
    F k w a t ≤ w t * ((t+a)^k - a^k) := by
  have := best_le hk wc wm ha (s := 0) ⟨le_rfl, zero_le_one⟩ ht
  rw [F_zero, zero_add] at this
  linarith

include hk in
lemma B_mul (s : ℝ) : s^k * B k w s = F k w 0 s := by
  have e : s^k * B k w s = s * ∫ u in (0:ℝ)..1, (fun r => k * r^(k-1) * w r) (s*u) := by
    unfold B
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun u _ => ?_)
    have : s^k = s * s^(k-1) := by rw [← pow_succ', Nat.sub_add_cancel hk]
    simp only [mul_pow]
    rw [this]; ring
  have h := intervalIntegral.mul_integral_comp_mul_left (a := (0:ℝ)) (b := 1)
    (f := fun r => (k:ℝ) * r^(k-1) * w r) (c := s)
  rw [e, h, mul_zero, mul_one]
  simp only [F, add_zero]

include wc in
lemma B_cont : Continuous (B k w) := by
  have : Continuous (Function.uncurry fun (s u : ℝ) => (k:ℝ) * u^(k-1) * w (s*u)) := by
    unfold Function.uncurry; fun_prop
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' this 0 1

include hk in
lemma B_zero : B k w 0 = w 0 := by
  unfold B
  simp only [zero_mul]
  have := integral_pow' hk 0 0 1
  simp only [add_zero] at this
  rw [intervalIntegral.integral_mul_const, this, one_pow, zero_pow (by omega), sub_zero, one_mul]

include hk wc wm in
lemma B_strict : StrictMonoOn (B k w) (Icc 0 1) := by
  intro x hx y hy hxy
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hc : ∀ s : ℝ, Continuous (fun u : ℝ => (k:ℝ) * u^(k-1) * w (s*u)) := fun s => by fun_prop
  have hp := intervalIntegral.intervalIntegral_pos_of_pos_on (a := 0) (b := 1)
    (f := fun u => k * u^(k-1) * w (y*u) - k * u^(k-1) * w (x*u))
    (((hc y).sub (hc x)).intervalIntegrable _ _) (fun u hu => by
      have h1 : x*u ∈ Icc (0:ℝ) 1 :=
        ⟨mul_nonneg hx.1 hu.1.le, mul_le_one₀ hx.2 hu.1.le hu.2.le⟩
      have h2 : y*u ∈ Icc (0:ℝ) 1 :=
        ⟨mul_nonneg hy.1 hu.1.le, mul_le_one₀ hy.2 hu.1.le hu.2.le⟩
      have := wm h1 h2 (mul_lt_mul_of_pos_right hxy hu.1)
      rw [← mul_sub]
      exact mul_pos (mul_pos hk0 (pow_pos hu.1 _)) (sub_pos.2 this)) one_pos
  rw [intervalIntegral.integral_sub ((hc y).intervalIntegrable _ _)
    ((hc x).intervalIntegrable _ _)] at hp
  unfold B; linarith

include hk wc wm w0 in
lemma B_nonneg {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : 0 ≤ B k w s := by
  have := (B_strict hk wc wm).monotoneOn ⟨le_rfl, zero_le_one⟩ hs hs.1
  rw [B_zero hk] at this
  exact w0.trans this

lemma bl_mul {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s) : bl k w a s * (s+a)^k = F k w a s :=
  div_mul_cancel₀ _ (pow_ne_zero _ (by linarith : s + a ≠ 0))

include wc in
lemma bl_cont {a : ℝ} (ha : 0 < a) : ContinuousOn (bl k w a) (Icc 0 1) := by
  refine ContinuousOn.div (F_cont wc a).continuousOn
    ((continuous_id.add continuous_const).pow k).continuousOn (fun s hs => ?_)
  exact pow_ne_zero _ (by have := hs.1; linarith : s + a ≠ 0)

include hk wc wm w0 in
lemma bl_le {a s : ℝ} (ha : 0 < a) (hs : s ∈ Icc (0:ℝ) 1) : bl k w a s ≤ w s := by
  have h1 := F_le hk wc wm ha.le hs
  have h2 : 0 < (s+a)^k := pow_pos (by have := hs.1; linarith) _
  unfold bl
  rw [div_le_iff₀ h2]
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (w_nonneg hk wc wm w0 hs))
  have := pow_nonneg ha.le k; linarith

include hk wc wm w0 in
lemma bl_strict {a : ℝ} (ha : 0 < a) : StrictMonoOn (bl k w a) (Icc 0 1) := by
  intro x hx y hy hxy
  have h1 := best_lt hk wc wm ha.le (s := y) (t := x) hy hx hxy.ne'
  have hx0 : 0 < (x+a)^k := pow_pos (by have := hx.1; linarith) _
  have hy0 : 0 < (y+a)^k := pow_pos (by have := hy.1; linarith) _
  have hle := bl_le hk wc wm w0 ha hx
  have hA : (x+a)^k ≤ (y+a)^k :=
    pow_le_pow_left₀ (by have := hx.1; linarith) (by linarith) _
  have e := bl_mul (k := k) (w := w) ha hx.1
  have h2 : bl k w a x * (y+a)^k < F k w a y := by
    have := mul_le_mul_of_nonneg_right hle (sub_nonneg.2 hA)
    nlinarith
  unfold bl at h2 ⊢
  exact (lt_div_iff₀ hy0).2 h2

lemma bl_zero (a : ℝ) : bl k w a 0 = 0 := by unfold bl; rw [F_zero, zero_div]

include hk wc wm w0 in
lemma bl_pos {a s : ℝ} (ha : 0 < a) (hs : s ∈ Ioc (0:ℝ) 1) : 0 < bl k w a s := by
  have := bl_strict hk wc wm w0 ha ⟨le_rfl, zero_le_one⟩ ⟨hs.1.le, hs.2⟩ hs.1
  rwa [bl_zero] at this

attribute [local irreducible] F B bl

/-! ### The choice of `δ` and `ε` -/

include hk wc wm in
/-- Where the pooled round could pay, the usual round loses at least `η`. -/
lemma loss_bound {δ m : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hm : ∀ t ∈ Icc δ 1, F k w 0 t > (1-m) * w t * t^k) :
    ∃ η > 0, ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc δ 1, F k w 0 s ≤ (1-m) * w t * s^k →
      η ≤ (w t * t^k - F k w 0 t) - (w t * s^k - F k w 0 s) := by
  have hFc := F_cont (k := k) wc 0
  set K : Set (ℝ × ℝ) := (Icc 0 1 ×ˢ Icc δ 1) ∩ {p | F k w 0 p.1 ≤ (1-m) * w p.2 * p.1^k} with hK
  have Kc : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le (hFc.comp continuous_fst)
      ((continuous_const.mul (wc.comp continuous_snd)).mul (continuous_fst.pow k)))
  have Kne : K.Nonempty := ⟨(0, 1), ⟨⟨le_rfl, zero_le_one⟩, ⟨hδ1, le_rfl⟩⟩, by
    show F k w 0 0 ≤ (1-m) * w 1 * (0:ℝ)^k
    rw [F_zero, zero_pow (by omega), mul_zero]⟩
  have Lc : Continuous (fun p : ℝ × ℝ =>
      (w p.2 * p.2^k - F k w 0 p.2) - (w p.2 * p.1^k - F k w 0 p.1)) :=
    (((wc.comp continuous_snd).mul (continuous_snd.pow k)).sub (hFc.comp continuous_snd)).sub
      (((wc.comp continuous_snd).mul (continuous_fst.pow k)).sub (hFc.comp continuous_fst))
  obtain ⟨p, hp, hmin⟩ := Kc.exists_isMinOn Kne Lc.continuousOn
  obtain ⟨⟨hs, ht⟩, hc⟩ := hp
  have hne : p.1 ≠ p.2 := by
    intro e
    have h1 := hm p.2 ht
    change F k w 0 p.1 ≤ (1-m) * w p.2 * p.1^k at hc
    rw [e] at hc
    exact absurd (lt_of_lt_of_le h1 hc) (lt_irrefl _)
  have ht' : p.2 ∈ Icc (0:ℝ) 1 := ⟨hδ0.le.trans ht.1, ht.2⟩
  have hlt := best_lt hk wc wm (a := 0) le_rfl hs ht' hne
  simp only [add_zero] at hlt
  refine ⟨_, sub_pos.2 hlt, fun s hs' t ht'' hc' => ?_⟩
  exact hmin (show (s, t) ∈ K from ⟨⟨hs', ht''⟩, hc'⟩)

/-- Expected utility of type `t` from following. -/
noncomputable def od (k : ℕ) (w : ℝ → ℝ) (δ t : ℝ) : ℝ :=
  if t < δ then w t * (t+(1-δ))^k - F k w (1-δ) t else w t * ((1-δ)^k/(k+1))

noncomputable def U (k : ℕ) (w : ℝ → ℝ) (δ ε t : ℝ) : ℝ :=
  (1-ε) * (w t * t^k - F k w 0 t) + ε * od k w δ t

include hk wc wm w0 in
lemma od_ge {δ t : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (ht : t ∈ Icc (0:ℝ) 1) :
    w t * ((1-δ)^k/(k+1)) ≤ od k w δ t := by
  unfold od
  split
  · have h1 := best_le hk wc wm (a := 1-δ) (by linarith) (s := 0) ⟨le_rfl, zero_le_one⟩ ht
    rw [F_zero, zero_add, sub_zero] at h1
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (w_nonneg hk wc wm w0 ht)) h1
    refine div_le_self (pow_nonneg (by linarith) _) ?_
    have : (0:ℝ) ≤ k := Nat.cast_nonneg _
    linarith
  · exact le_rfl

include hk wc wm w0 in
/-- The deviation inequality.  `pu`, `po`: chances to win with bid `d` in the two rounds. -/
lemma dev_ineq {δ ε η : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1/2)
    (hη : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc δ 1, F k w 0 s ≤ (1-(1-δ)^k/(k+1)) * w t * s^k →
      η ≤ (w t * t^k - F k w 0 t) - (w t * s^k - F k w 0 s))
    (hεη : ε * w 1 ≤ η/2) {t d pu po : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hd : 0 ≤ d) (hdt : d < w t)
    (pu0 : 0 ≤ pu) (po0 : 0 ≤ po) (po1 : po ≤ 1)
    (hu : (d < w 0 ∧ pu = 0) ∨ ∃ s ∈ Icc (0:ℝ) 1, B k w s ≤ d ∧ pu ≤ s^k)
    (ho : ∃ τ' ∈ Icc (0:ℝ) δ, bl k w (1-δ) τ' ≤ d ∧ po ≤ (τ'+(1-δ))^k) :
    (w t - d) * ((1-ε) * pu + ε * po) ≤ U k w δ ε t := by
  have hε' : 0 ≤ 1 - ε := by linarith
  have tI : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  have hdw : 0 ≤ w t - d := by linarith
  have hwt := w_nonneg hk wc wm w0 tI
  have ha : (0:ℝ) < 1-δ := by linarith
  -- a cut-off s for the usual round
  obtain ⟨s, hs, hpu, hsd⟩ : ∃ s ∈ Icc (0:ℝ) 1,
      (w t - d) * pu ≤ w t * s^k - F k w 0 s ∧ (s = 0 ∨ B k w s ≤ d) := by
    rcases hu with ⟨_, h⟩ | ⟨s, hs, hb, hp⟩
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_, Or.inl rfl⟩
      rw [h, F_zero, zero_pow (by omega), mul_zero, mul_zero, sub_zero]
    · refine ⟨s, hs, ?_, Or.inr hb⟩
      rw [← B_mul hk s]
      have := mul_le_mul (sub_le_sub_left hb (w t)) hp pu0 (by linarith : 0 ≤ w t - B k w s)
      linarith [this]
  have hbest := best_le hk wc wm (a := 0) le_rfl hs tI
  simp only [add_zero] at hbest
  have hod := od_ge hk wc wm w0 hδ0 hδ1 tI
  have hod0 : 0 ≤ od k w δ t :=
    (mul_nonneg hwt (div_nonneg (pow_nonneg ha.le _) (by positivity))).trans hod
  have split : (w t - d) * ((1-ε) * pu + ε * po)
      = (1-ε) * ((w t - d) * pu) + ε * ((w t - d) * po) := by ring
  rw [split]
  unfold U
  rcases lt_or_ge t δ with htd | htd
  · refine add_le_add (mul_le_mul_of_nonneg_left (hpu.trans hbest) hε')
      (mul_le_mul_of_nonneg_left ?_ hε0.le)
    obtain ⟨τ', hτ, hb, hp⟩ := ho
    have hτ1 : τ' ∈ Icc (0:ℝ) 1 := ⟨hτ.1, hτ.2.trans hδ1.le⟩
    have h1 := mul_le_mul (sub_le_sub_left hb (w t)) hp po0
      (by linarith : 0 ≤ w t - bl k w (1-δ) τ')
    have h2 := best_le hk wc wm ha.le hτ1 tI
    have h3 := bl_mul (k := k) (w := w) ha hτ.1
    have h4 : od k w δ t = w t * (t+(1-δ))^k - F k w (1-δ) t := if_pos htd
    rw [h4]
    nlinarith
  · have h4 : od k w δ t = w t * ((1-δ)^k/(k+1)) := if_neg (not_lt.2 htd)
    have h5 : (w t - d) * po ≤ w t - d := mul_le_of_le_one_right hdw po1
    by_cases hK : F k w 0 s ≤ (1-(1-δ)^k/(k+1)) * w t * s^k
    · have hl := hη s hs t ⟨htd, ht.2.le⟩ hK
      have h6 : ε * ((w t - d) * po) ≤ η/2 := by
        refine le_trans (mul_le_mul_of_nonneg_left (h5.trans ?_) hε0.le) hεη
        have := wm.monotoneOn tI ⟨zero_le_one, le_rfl⟩ ht.2.le
        linarith
      have hηpos : 0 ≤ η := by
        have := mul_nonneg hε0.le (w_nonneg hk wc wm w0 (t := 1) ⟨zero_le_one, le_rfl⟩)
        linarith
      have h7 : η/2 ≤ (1-ε) * η := by nlinarith
      have h8 := mul_le_mul_of_nonneg_left hl hε'
      have h9 := mul_le_mul_of_nonneg_left hpu hε'
      have := mul_nonneg hε0.le hod0
      nlinarith
    · push Not at hK
      have hsd' : B k w s ≤ d := by
        rcases hsd with h | h
        · rw [h, F_zero, zero_pow (by omega), mul_zero] at hK
          exact absurd hK (lt_irrefl _)
        · exact h
      have hs0 : 0 < s^k := by
        refine lt_of_le_of_ne (pow_nonneg hs.1 _) (fun e => ?_)
        have h := B_mul (w := w) hk s
        rw [← e, zero_mul] at h
        rw [← h, ← e, mul_zero] at hK
        exact lt_irrefl _ hK
      have hBs : (1-(1-δ)^k/(k+1)) * w t < B k w s := by
        rw [← B_mul hk s, mul_comm (s^k)] at hK
        exact lt_of_mul_lt_mul_right hK hs0.le
      have h6 : (w t - d) * po ≤ od k w δ t := by
        rw [h4]; refine h5.trans ?_; linarith
      exact add_le_add (mul_le_mul_of_nonneg_left (hpu.trans hbest) hε')
        (mul_le_mul_of_nonneg_left h6 hε0.le)

/-! ## The play -/

/-- Signal `true`: the pooled round. -/
noncomputable def bid (k : ℕ) (w : ℝ → ℝ) (δ : ℝ) (y : Bool × (ℝ × Unit)) : ℝ :=
  if y.1 = true then (if cl y.2.1 < δ then bl k w (1-δ) (cl y.2.1) else 0) else B k w (cl y.2.1)

include wc in
lemma bid_meas {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) : Measurable (bid k w δ) := by
  have h1 : Measurable (fun y : Bool × (ℝ × Unit) => cl y.2.1) :=
    cl_cont.measurable.comp (measurable_fst.comp measurable_snd)
  have h2 : Continuous (fun t => bl k w (1-δ) (cl t)) :=
    (bl_cont wc (by linarith : (0:ℝ) < 1-δ)).comp_continuous cl_cont cl_mem
  unfold bid
  refine Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const) ?_
    ((B_cont wc).measurable.comp h1)
  exact Measurable.ite (measurableSet_lt h1 measurable_const)
    (h2.measurable.comp (measurable_fst.comp measurable_snd)) measurable_const

include hk wc wm w0 in
lemma bid_nonneg {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (y) : 0 ≤ bid k w δ y := by
  have ha : (0:ℝ) < 1-δ := by linarith
  unfold bid
  split
  · split
    · have := (bl_strict hk wc wm w0 ha).monotoneOn ⟨le_rfl, zero_le_one⟩ (cl_mem y.2.1)
        (cl_mem y.2.1).1
      rwa [bl_zero] at this
    · exact le_rfl
  · exact B_nonneg hk wc wm w0 (cl_mem _)

lemma even_one (b : Fin (k+1) → Bool × (ℝ × Unit) → ℝ) (i : Fin (k+1))
    (ω : Bool × (Fin (k+1) → ℝ × Unit)) (h : ∀ j, j ≠ i → b j (ω.1, ω.2 j) < b i (ω.1, ω.2 i)) :
    evenTie b i ω = 1 := by
  classical
  have e : Finset.univ.filter (fun i => ∀ j, b j (ω.1, ω.2 j) ≤ b i (ω.1, ω.2 i)) = {i} := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hl
      by_contra hne
      exact absurd (hl i) (not_le.2 (h l hne))
    · rintro rfl j
      rcases eq_or_ne j l with rfl | hj
      · exact le_rfl
      · exact (h j hj).le
  unfold evenTie; dsimp only
  rw [e, if_pos (Finset.mem_singleton_self i), Finset.card_singleton, Nat.cast_one, inv_one]

lemma even_zero (b : Fin (k+1) → Bool × (ℝ × Unit) → ℝ) (i : Fin (k+1))
    (ω : Bool × (Fin (k+1) → ℝ × Unit)) (h : ∃ j, b i (ω.1, ω.2 i) < b j (ω.1, ω.2 j)) :
    evenTie b i ω = 0 := by
  classical
  obtain ⟨j, hj⟩ := h
  unfold evenTie; dsimp only
  rw [if_neg]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_le]
  exact ⟨j, hj⟩

lemma even_all (b : Fin (k+1) → Bool × (ℝ × Unit) → ℝ) (i : Fin (k+1))
    (ω : Bool × (Fin (k+1) → ℝ × Unit)) (h : ∀ j, b j (ω.1, ω.2 j) = b i (ω.1, ω.2 i)) :
    evenTie b i ω = ((k:ℝ)+1)⁻¹ := by
  classical
  have e : Finset.univ.filter (fun i => ∀ j, b j (ω.1, ω.2 j) ≤ b i (ω.1, ω.2 i))
      = Finset.univ := by
    refine Finset.filter_true_of_mem (fun l _ j => ?_)
    rw [h j, h l]
  unfold evenTie; dsimp only
  rw [e, if_pos (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  push_cast; rfl

/-! ## Measures -/

noncomputable def σ2 (ε : ℝ) : Measure Bool :=
  ENNReal.ofReal ε • Measure.dirac true + ENNReal.ofReal (1-ε) • Measure.dirac false

lemma σ2_prob {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) : IsProbabilityMeasure (σ2 ε) := by
  constructor
  simp only [σ2, Measure.add_apply, _root_.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add h0 (by linarith), add_sub_cancel, ENNReal.ofReal_one]

lemma lint_two (ε : ℝ) (m : Measure (Fin (k+1) → ℝ × Unit)) [SFinite m]
    (f : Bool × (Fin (k+1) → ℝ × Unit) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ ω, f ω ∂((σ2 ε).prod m)
      = ENNReal.ofReal ε * ∫⁻ x, f (true, x) ∂m
        + ENNReal.ofReal (1-ε) * ∫⁻ x, f (false, x) ∂m := by
  have : SFinite (σ2 ε) := by unfold σ2; infer_instance
  rw [lintegral_prod _ hf.aemeasurable, σ2, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, lintegral_dirac, lintegral_dirac]
  rfl

noncomputable abbrev ρ1 : Measure Unit := Measure.dirac ()

lemma τ_Ici {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) : τ (Ici δ) = ENNReal.ofReal (1-δ) := by
  unfold τ
  rw [Measure.restrict_apply measurableSet_Ici]
  have : Ici δ ∩ Ioo (0:ℝ) 1 = Ico δ 1 := by
    ext a; simp only [mem_inter_iff, mem_Ici, mem_Ioo, mem_Ico]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, lt_of_lt_of_le h0 h.1, h.2⟩⟩
  rw [this, Real.volume_Ico]

lemma π_box (i : Fin (k+1)) {A : Set ℝ} (hA : MeasurableSet A) :
    ∫⁻ x, ({x : Fin (k+1) → ℝ × Unit | ∀ j, j ≠ i → (x j).1 ∈ A}).indicator 1 x ∂(π ρ1 k)
      = τ A ^ k := by
  have hm : MeasurableSet {x : Fin (k+1) → ℝ × Unit | ∀ j, j ≠ i → (x j).1 ∈ A} := by
    simp only [setOf_forall]
    exact MeasurableSet.iInter (fun j => MeasurableSet.iInter (fun _ =>
      (measurable_fst.comp (measurable_pi_apply j)) hA))
  rw [lintegral_indicator_one hm, π_others ρ1 i hA]

lemma ae_types (t : ℝ) : ∀ᵐ x ∂(π ρ1 k), ∀ j : Fin (k+1), (x j).1 ∈ Ioo (0:ℝ) 1 ∧ (x j).1 ≠ t := by
  rw [ae_all_iff]; intro j
  refine π_ae_coord ρ1 j (P := fun y => y.1 ∈ Ioo (0:ℝ) 1 ∧ y.1 ≠ t)
    (ν_ae_fst ρ1 (P := fun x => x ∈ Ioo (0:ℝ) 1 ∧ x ≠ t) ?_)
  have h2 : ∀ᵐ x ∂τ, x ≠ t := by unfold τ; exact ae_restrict_of_ae (Measure.ae_ne volume t)
  exact τ_ae_mem.and h2

/-- A τ-null set for one coordinate. -/
lemma ae_not_sub (j : Fin (k+1)) {A : Set ℝ} (hA : (A ∩ Ioo 0 1).Subsingleton) :
    ∀ᵐ x ∂(π ρ1 k), (x j).1 ∉ A := by
  refine π_ae_coord ρ1 j (P := fun y => y.1 ∉ A) (ν_ae_fst ρ1 (P := fun x => x ∉ A) ?_)
  have h0 : τ A = 0 := by
    unfold τ
    rw [Measure.restrict_apply' measurableSet_Ioo]
    exact hA.measure_zero volume
  exact measure_eq_zero_iff_ae_notMem.1 h0

end Sharp

/-! ## The theorem -/

open Sharp in
/-- **B73d.**  Under `Gap k v` there is a no-regret common-signal play with equal tie splitting, with a
two-point signal, in which every bidder differs from `β` with positive probability. -/
theorem second_equilibrium {k : ℕ} (hk : 1 ≤ k) {v : ℝ → ℝ} (hv : Gap k v) :
    ∃ (σ : Measure Bool) (_ : IsProbabilityMeasure σ) (G : Play k Bool Unit),
      (∀ i ω, G.q i ω = evenTie G.B i ω) ∧
      G.NoRegret σ ρ1 hk v ∧
      (∀ i, ∀ d : ℝ, 0 ≤ d → ∃ G' : Play k Bool Unit, (∀ i ω, G'.q i ω = evenTie G'.B i ω) ∧
        (∀ y, G'.B i y = d) ∧ (∀ j, j ≠ i → G'.B j = G.B j) ∧ ∀ᵐ t ∂τ,
          ENNReal.ofReal (v t) * G'.W σ ρ1 i t + G.Pay σ ρ1 i t
            ≤ ENNReal.ofReal (v t) * G.W σ ρ1 i t + G'.Pay σ ρ1 i t) ∧
      (∀ i, 0 < μ σ ρ1 k {ω | G.b i ω ≠ beta v k (ω.2 i).1}) := by
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  obtain ⟨h, hh, hgap⟩ := hv.gap
  -- w: v extended by constants
  set w : ℝ → ℝ := fun t => v (cl t) with hw
  have wc : Continuous w := hv.cont.comp_continuous cl_cont cl_mem
  have wv : ∀ t ∈ Icc (0:ℝ) 1, w t = v t := fun t ht => by simp only [hw, cl_eq ht]
  have wm : StrictMonoOn w (Icc 0 1) := fun a ha b hb hab => by
    rw [wv a ha, wv b hb]; exact hv.mono ha hb hab
  have w0 : 0 ≤ w 0 := by rw [wv 0 ⟨le_rfl, zero_le_one⟩]; exact hv.v0
  have wpos : ∀ t ∈ Ioc (0:ℝ) 1, 0 < w t := fun t ht =>
    lt_of_le_of_lt w0 (wm ⟨le_rfl, zero_le_one⟩ ⟨ht.1.le, ht.2⟩ ht.1)
  have betaB : ∀ t ∈ Ioc (0:ℝ) 1, beta v k t = B k w t := by
    intro t ht
    have htk : (0:ℝ) < t^k := pow_pos ht.1 _
    have e : F k w 0 t = (k:ℝ) * ∫ r in Ioo 0 t, r^(k-1) * v r := by
      unfold F
      rw [intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo,
        ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo (fun r hr => ?_)
      simp only [add_zero]
      rw [wv r ⟨hr.1.le, hr.2.le.trans ht.2⟩, mul_assoc]
    have h2 := B_mul (w := w) hk t
    rw [e] at h2
    unfold beta
    rw [div_mul_eq_mul_div, ← h2, mul_div_cancel_left₀ _ htk.ne']
  -- δ
  set δ : ℝ := min (1/2) (h/2) with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have ha : (0:ℝ) < 1-δ := by linarith
  set m : ℝ := (1-δ)^k/(k+1) with hm
  have hm' : 1/((k:ℝ)+1) - h < m := by
    have bern := one_add_mul_le_pow (a := -δ) (by linarith) k
    rw [← sub_eq_add_neg] at bern
    have hk1 : (0:ℝ) < (k:ℝ)+1 := by positivity
    have hdh : δ ≤ h/2 := min_le_right _ _
    rw [hm, lt_div_iff₀ hk1, sub_mul, one_div_mul_cancel hk1.ne']
    have : (k:ℝ) * δ < h * ((k:ℝ)+1) := by nlinarith
    nlinarith
  have hFm : ∀ t ∈ Icc δ 1, F k w 0 t > (1-m) * w t * t^k := by
    intro t ht
    have tI : t ∈ Ioc (0:ℝ) 1 := ⟨hδ0.trans_le ht.1, ht.2⟩
    have h1 := hgap t tI
    rw [betaB t tI, ← wv t ⟨tI.1.le, tI.2⟩] at h1
    have h2 : (1/((k:ℝ)+1) - h) * w t < m * w t := mul_lt_mul_of_pos_right hm' (wpos t tI)
    have h3 : (1-m) * w t < B k w t := by linarith
    have h4 := mul_lt_mul_of_pos_right h3 (pow_pos tI.1 k)
    rw [← B_mul hk t, mul_comm (t^k)]
    exact h4
  obtain ⟨η, hη0, hη⟩ := loss_bound hk wc wm hδ0 hδ1.le hFm
  -- ε
  have w1 : 0 < w 1 := wpos 1 ⟨one_pos, le_rfl⟩
  set ε : ℝ := min (1/2) (η/(2 * w 1)) with hε
  have hε0 : 0 < ε := lt_min (by norm_num) (div_pos hη0 (by linarith))
  have hε1 : ε ≤ 1/2 := min_le_left _ _
  have hεη : ε * w 1 ≤ η/2 := by
    have : ε ≤ η/(2 * w 1) := min_le_right _ _
    rw [le_div_iff₀ (by linarith)] at this
    linarith
  have σp : IsProbabilityMeasure (σ2 ε) := σ2_prob hε0.le (by linarith)
  have hBm := bid_meas (k := k) wc hδ0 hδ1
  have hB0 := bid_nonneg hk wc wm w0 hδ0 hδ1
  set G : Play k Bool Unit := mkPlay (fun _ => bid k w δ) (fun _ => hBm) (fun _ => hB0) with hG
  -- the bids for types in (0,1)
  have bidF : ∀ x ∈ Ioo (0:ℝ) 1, bid k w δ (false, (x, ())) = B k w x := fun x hx => by
    simp only [bid, Bool.false_eq_true, if_false, cl_eq ⟨hx.1.le, hx.2.le⟩]
  have bidT : ∀ x ∈ Ioo (0:ℝ) 1,
      bid k w δ (true, (x, ())) = if x < δ then bl k w (1-δ) x else 0 := fun x hx => by
    simp only [bid, if_true, cl_eq ⟨hx.1.le, hx.2.le⟩]
  have bidF' : ∀ y : ℝ × Unit, y.1 ∈ Ioo (0:ℝ) 1 → bid k w δ (false, y) = B k w y.1 :=
    fun y hy => bidF y.1 hy
  have bidT' : ∀ y : ℝ × Unit, y.1 ∈ Ioo (0:ℝ) 1 →
      bid k w δ (true, y) = if y.1 < δ then bl k w (1-δ) y.1 else 0 := fun y hy => bidT y.1 hy
  -- win share and payment of type t
  have qm : ∀ (H : Play k Bool Unit) (i : Fin (k+1)) (t : ℝ) (s : Bool),
      Measurable (fun x => ENNReal.ofReal (H.q i (upd i t (s, x)))) := fun H i t s =>
    ((H.hqm i).comp ((upd_meas i).comp
      (measurable_const.prodMk (measurable_prodMk_left (x := s))))).ennreal_ofReal
  have WT : ∀ (H : Play k Bool Unit) (i : Fin (k+1)) (t : ℝ), H.W (σ2 ε) ρ1 i t
      = ENNReal.ofReal ε * ∫⁻ x, ENNReal.ofReal (H.q i (upd i t (true, x))) ∂(π ρ1 k)
        + ENNReal.ofReal (1-ε) * ∫⁻ x, ENNReal.ofReal (H.q i (upd i t (false, x))) ∂(π ρ1 k) := by
    intro H i t
    exact lint_two ε (π ρ1 k) _ (((H.hqm i).comp ((upd_meas i).comp
      (measurable_prodMk_left (x := t)))).ennreal_ofReal)
  have PT : ∀ (H : Play k Bool Unit) (i : Fin (k+1)) (t : ℝ), H.Pay (σ2 ε) ρ1 i t
      = ENNReal.ofReal ε * ∫⁻ x, ENNReal.ofReal
          (H.q i (upd i t (true, x)) * H.b i (upd i t (true, x))) ∂(π ρ1 k)
        + ENNReal.ofReal (1-ε) * ∫⁻ x, ENNReal.ofReal
          (H.q i (upd i t (false, x)) * H.b i (upd i t (false, x))) ∂(π ρ1 k) := by
    intro H i t
    exact lint_two ε (π ρ1 k) _ ((((H.hqm i).mul (H.bm i)).comp ((upd_meas i).comp
      (measurable_prodMk_left (x := t)))).ennreal_ofReal)
  have follow : ∀ (i : Fin (k+1)), ∀ t ∈ Ioo (0:ℝ) 1, ∃ W P : ℝ, 0 ≤ W ∧ 0 ≤ P ∧
      G.W (σ2 ε) ρ1 i t = ENNReal.ofReal W ∧ G.Pay (σ2 ε) ρ1 i t = ENNReal.ofReal P ∧
      v t * W - P = U k w δ ε t := by
    intro i t ht
    have tI : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    have hself : ∀ (s : Bool) (x : Fin (k+1) → ℝ × Unit),
        G.b i (upd i t (s, x)) = bid k w δ (s, (t, ())) := fun s x => by
      show bid k w δ (s, Function.update x i (t, (x i).2) i) = _
      rw [Function.update_self]
    have hoth : ∀ (s : Bool) (x : Fin (k+1) → ℝ × Unit) j, j ≠ i →
        (upd i t (s, x)).2 j = x j := fun s x j hj => by
      simp [upd, Function.update_of_ne hj]
    have hBt := B_nonneg hk wc wm w0 tI
    -- usual round
    have qF : ∀ᵐ x ∂(π ρ1 k), G.q i (upd i t (false, x))
        = ({x : Fin (k+1) → ℝ × Unit | ∀ j, j ≠ i → (x j).1 ∈ Iic t}).indicator 1 x := by
      filter_upwards [ae_types t] with x hx
      have bj : ∀ j, j ≠ i → bid k w δ (false, (upd i t (false, x)).2 j) = B k w (x j).1 :=
        fun j hj => by rw [hoth false x j hj, bidF' _ (hx j).1]
      have bi : bid k w δ (false, (upd i t (false, x)).2 i) = B k w t := by
        show bid k w δ (false, Function.update x i (t, (x i).2) i) = _
        rw [Function.update_self, bidF' _ (show (t, (x i).2).1 ∈ Ioo (0:ℝ) 1 from ht)]
      have hjI : ∀ j, (x j).1 ∈ Icc (0:ℝ) 1 := fun j => ⟨(hx j).1.1.le, (hx j).1.2.le⟩
      by_cases hc : ∀ j, j ≠ i → (x j).1 ∈ Iic t
      · rw [indicator_of_mem (show x ∈ {x : Fin (k+1) → ℝ × Unit |
          ∀ j, j ≠ i → (x j).1 ∈ Iic t} from hc), Pi.one_apply]
        refine even_one _ i _ (fun j hj => ?_)
        show bid k w δ (false, (upd i t (false, x)).2 j)
          < bid k w δ (false, (upd i t (false, x)).2 i)
        rw [bj j hj, bi]
        exact B_strict hk wc wm (hjI j) tI (lt_of_le_of_ne (hc j hj) (hx j).2)
      · rw [indicator_of_notMem (show x ∉ {x : Fin (k+1) → ℝ × Unit |
          ∀ j, j ≠ i → (x j).1 ∈ Iic t} from hc)]
        push Not at hc
        obtain ⟨j, hj, hjt⟩ := hc
        refine even_zero _ i _ ⟨j, ?_⟩
        show bid k w δ (false, (upd i t (false, x)).2 i)
          < bid k w δ (false, (upd i t (false, x)).2 j)
        rw [bj j hj, bi]
        exact B_strict hk wc wm tI (hjI j) (not_le.1 hjt)
    have IF : ∫⁻ x, ENNReal.ofReal (G.q i (upd i t (false, x))) ∂(π ρ1 k)
        = ENNReal.ofReal (t^k) := by
      have : ∀ᵐ x ∂(π ρ1 k), ENNReal.ofReal (G.q i (upd i t (false, x)))
          = ({x : Fin (k+1) → ℝ × Unit | ∀ j, j ≠ i → (x j).1 ∈ Iic t}).indicator 1 x := by
        filter_upwards [qF] with x hx
        rw [hx]
        by_cases hc : x ∈ {x : Fin (k+1) → ℝ × Unit | ∀ j, j ≠ i → (x j).1 ∈ Iic t}
        · rw [indicator_of_mem hc, indicator_of_mem hc]; simp
        · rw [indicator_of_notMem hc, indicator_of_notMem hc]; simp
      rw [lintegral_congr_ae this, π_box i measurableSet_Iic, τ_Iic2 ht.1.le ht.2.le,
        ENNReal.ofReal_pow ht.1.le]
    have PF : ∫⁻ x, ENNReal.ofReal
          (G.q i (upd i t (false, x)) * G.b i (upd i t (false, x))) ∂(π ρ1 k)
        = ENNReal.ofReal (t^k * B k w t) := by
      simp only [hself, bidF t ht]
      simp only [mul_comm _ (B k w t), ENNReal.ofReal_mul hBt]
      rw [lintegral_const_mul _ (qm G i t false), IF]
    -- pooled round
    obtain ⟨Wo, hWo0, IT, hWo⟩ : ∃ Wo : ℝ, 0 ≤ Wo ∧
        ∫⁻ x, ENNReal.ofReal (G.q i (upd i t (true, x))) ∂(π ρ1 k) = ENNReal.ofReal Wo ∧
        v t * Wo - Wo * bid k w δ (true, (t, ())) = od k w δ t := by
      have bi : ∀ x : Fin (k+1) → ℝ × Unit, bid k w δ (true, (upd i t (true, x)).2 i)
          = if t < δ then bl k w (1-δ) t else 0 := fun x => by
        show bid k w δ (true, Function.update x i (t, (x i).2) i) = _
        rw [Function.update_self, bidT' _ (show (t, (x i).2).1 ∈ Ioo (0:ℝ) 1 from ht)]
      have bj : ∀ (x : Fin (k+1) → ℝ × Unit) j, j ≠ i → (x j).1 ∈ Ioo (0:ℝ) 1 →
          bid k w δ (true, (upd i t (true, x)).2 j)
          = if (x j).1 < δ then bl k w (1-δ) (x j).1 else 0 :=
        fun x j hj hx => by rw [hoth true x j hj, bidT' _ hx]
      have blpos : ∀ y ∈ Ioo (0:ℝ) 1, 0 < bl k w (1-δ) y := fun y hy =>
        bl_pos hk wc wm w0 ha ⟨hy.1, hy.2.le⟩
      by_cases htd : t < δ
      · have hA : MeasurableSet (Iic t ∪ Ici δ) := measurableSet_Iic.union measurableSet_Ici
        have q1 : ∀ᵐ x ∂(π ρ1 k), ENNReal.ofReal (G.q i (upd i t (true, x)))
            = ({x : Fin (k+1) → ℝ × Unit | ∀ j, j ≠ i → (x j).1 ∈ Iic t ∪ Ici δ}).indicator
                1 x := by
          filter_upwards [ae_types t] with x hx
          by_cases hc : ∀ j, j ≠ i → (x j).1 ∈ Iic t ∪ Ici δ
          · rw [indicator_of_mem (show x ∈ {x : Fin (k+1) → ℝ × Unit |
              ∀ j, j ≠ i → (x j).1 ∈ Iic t ∪ Ici δ} from hc), Pi.one_apply]
            have : G.q i (upd i t (true, x)) = 1 := by
              refine even_one _ i _ (fun j hj => ?_)
              show bid k w δ (true, (upd i t (true, x)).2 j)
                < bid k w δ (true, (upd i t (true, x)).2 i)
              rw [bj x j hj (hx j).1, bi, if_pos htd]
              rcases hc j hj with h1 | h1
              · have h2 : (x j).1 < t := lt_of_le_of_ne h1 (hx j).2
                rw [if_pos (h2.trans htd)]
                exact bl_strict hk wc wm w0 ha ⟨(hx j).1.1.le, (hx j).1.2.le⟩ tI h2
              · rw [if_neg (not_lt.2 h1)]; exact blpos t ht
            rw [this, ENNReal.ofReal_one]
          · rw [indicator_of_notMem (show x ∉ {x : Fin (k+1) → ℝ × Unit |
              ∀ j, j ≠ i → (x j).1 ∈ Iic t ∪ Ici δ} from hc)]
            push Not at hc
            obtain ⟨j, hj, hjt⟩ := hc
            simp only [mem_union, mem_Iic, mem_Ici, not_or, not_le] at hjt
            have : G.q i (upd i t (true, x)) = 0 := by
              refine even_zero _ i _ ⟨j, ?_⟩
              show bid k w δ (true, (upd i t (true, x)).2 i)
                < bid k w δ (true, (upd i t (true, x)).2 j)
              rw [bj x j hj (hx j).1, bi, if_pos htd, if_pos hjt.2]
              exact bl_strict hk wc wm w0 ha tI ⟨(hx j).1.1.le, (hx j).1.2.le⟩ hjt.1
            rw [this, ENNReal.ofReal_zero]
        refine ⟨(t+(1-δ))^k, pow_nonneg (by linarith [ht.1]) _, ?_, ?_⟩
        · have hd : Disjoint (Iic t) (Ici δ) := Set.disjoint_left.2 (fun a h1 h2 =>
            absurd (lt_of_le_of_lt h1 htd) (not_lt.2 h2))
          rw [lintegral_congr_ae q1, π_box i hA, measure_union hd measurableSet_Ici,
            τ_Iic2 ht.1.le ht.2.le, τ_Ici hδ0 hδ1.le, ← ENNReal.ofReal_add ht.1.le ha.le,
            ENNReal.ofReal_pow (by linarith [ht.1])]
        · rw [bidT t ht, if_pos htd, od, if_pos htd, ← wv t tI,
            ← bl_mul (k := k) (w := w) ha ht.1.le]
          ring
      · have hk1 : (0:ℝ) < (k:ℝ)+1 := by positivity
        have q1 : ∀ᵐ x ∂(π ρ1 k), ENNReal.ofReal (G.q i (upd i t (true, x)))
            = ENNReal.ofReal (((k:ℝ)+1)⁻¹) *
              ({x : Fin (k+1) → ℝ × Unit | ∀ j, j ≠ i → (x j).1 ∈ Ici δ}).indicator 1 x := by
          filter_upwards [ae_types t] with x hx
          by_cases hc : ∀ j, j ≠ i → (x j).1 ∈ Ici δ
          · rw [indicator_of_mem (show x ∈ {x : Fin (k+1) → ℝ × Unit |
              ∀ j, j ≠ i → (x j).1 ∈ Ici δ} from hc), Pi.one_apply, mul_one]
            have : G.q i (upd i t (true, x)) = ((k:ℝ)+1)⁻¹ := by
              refine even_all _ i _ (fun j => ?_)
              rcases eq_or_ne j i with rfl | hj
              · rfl
              show bid k w δ (true, (upd i t (true, x)).2 j)
                = bid k w δ (true, (upd i t (true, x)).2 i)
              rw [bj x j hj (hx j).1, bi, if_neg htd, if_neg (not_lt.2 (hc j hj))]
            rw [this]
          · rw [indicator_of_notMem (show x ∉ {x : Fin (k+1) → ℝ × Unit |
              ∀ j, j ≠ i → (x j).1 ∈ Ici δ} from hc), mul_zero]
            push Not at hc
            obtain ⟨j, hj, hjt⟩ := hc
            have hjt' : (x j).1 < δ := not_le.1 hjt
            have : G.q i (upd i t (true, x)) = 0 := by
              refine even_zero _ i _ ⟨j, ?_⟩
              show bid k w δ (true, (upd i t (true, x)).2 i)
                < bid k w δ (true, (upd i t (true, x)).2 j)
              rw [bj x j hj (hx j).1, bi, if_neg htd, if_pos hjt']
              exact blpos _ (hx j).1
            rw [this, ENNReal.ofReal_zero]
        refine ⟨(1-δ)^k/(k+1), div_nonneg (pow_nonneg ha.le _) hk1.le, ?_, ?_⟩
        · have hm1 : Measurable (fun x => ({x : Fin (k+1) → ℝ × Unit |
              ∀ j, j ≠ i → (x j).1 ∈ Ici δ}).indicator (1 : (Fin (k+1) → ℝ × Unit) → ℝ≥0∞) x) := by
            refine measurable_one.indicator ?_
            simp only [setOf_forall]
            exact MeasurableSet.iInter (fun j => MeasurableSet.iInter (fun _ =>
              (measurable_fst.comp (measurable_pi_apply j)) measurableSet_Ici))
          rw [lintegral_congr_ae q1, lintegral_const_mul _ hm1, π_box i measurableSet_Ici,
            τ_Ici hδ0 hδ1.le, ← ENNReal.ofReal_pow ha.le,
            ← ENNReal.ofReal_mul (inv_nonneg.2 hk1.le), inv_mul_eq_div]
        · rw [bidT t ht, if_neg htd, od, if_neg htd, ← wv t tI]
          ring
    have hbT : 0 ≤ bid k w δ (true, (t, ())) := hB0 _
    have PTr : ∫⁻ x, ENNReal.ofReal
          (G.q i (upd i t (true, x)) * G.b i (upd i t (true, x))) ∂(π ρ1 k)
        = ENNReal.ofReal (Wo * bid k w δ (true, (t, ()))) := by
      simp only [hself]
      simp only [mul_comm _ (bid k w δ (true, (t, ()))), ENNReal.ofReal_mul hbT]
      rw [lintegral_const_mul _ (qm G i t true), IT]
    have hε' : 0 ≤ 1-ε := by linarith
    have htk : 0 ≤ t^k := pow_nonneg ht.1.le _
    refine ⟨ε * Wo + (1-ε) * t^k, ε * (Wo * bid k w δ (true, (t, ()))) + (1-ε) * (t^k * B k w t),
      add_nonneg (mul_nonneg hε0.le hWo0) (mul_nonneg hε' htk),
      add_nonneg (mul_nonneg hε0.le (mul_nonneg hWo0 hbT)) (mul_nonneg hε' (mul_nonneg htk hBt)),
      ?_, ?_, ?_⟩
    · rw [WT G, IT, IF, ← ENNReal.ofReal_mul hε0.le, ← ENNReal.ofReal_mul hε',
        ← ENNReal.ofReal_add (mul_nonneg hε0.le hWo0) (mul_nonneg hε' htk)]
    · rw [PT G, PTr, PF, ← ENNReal.ofReal_mul hε0.le, ← ENNReal.ofReal_mul hε',
        ← ENNReal.ofReal_add (mul_nonneg hε0.le (mul_nonneg hWo0 hbT))
          (mul_nonneg hε' (mul_nonneg htk hBt))]
    · unfold U
      rw [← hWo, ← B_mul hk t, wv t tI]
      ring
  -- chance that all others bid below d
  have Hsplit : ∀ (i : Fin (k+1)) (d : ℝ), ∃ pu po : ℝ, 0 ≤ pu ∧ 0 ≤ po ∧ po ≤ 1 ∧
      G.H (σ2 ε) ρ1 hk i d = (1-ε) * pu + ε * po ∧
      ((d < w 0 ∧ pu = 0) ∨ ∃ s ∈ Icc (0:ℝ) 1, B k w s ≤ d ∧ pu ≤ s^k) ∧
      (0 ≤ d → ∃ τ' ∈ Icc (0:ℝ) δ, bl k w (1-δ) τ' ≤ d ∧ po ≤ (τ'+(1-δ))^k) := by
    intro i d
    set E : Bool → Set (Fin (k+1) → ℝ × Unit) := fun s => {x | G.M hk i (s, x) < d} with hE
    have Em : ∀ s, MeasurableSet (E s) := fun s =>
      measurableSet_lt ((G.Mm hk i).comp measurable_prodMk_left) measurable_const
    have eH : G.H (σ2 ε) ρ1 hk i d
        = (1-ε) * (π ρ1 k).real (E false) + ε * (π ρ1 k).real (E true) := by
      have hs : MeasurableSet {ω : Bool × (Fin (k+1) → ℝ × Unit) | G.M hk i ω < d} :=
        measurableSet_lt (G.Mm hk i) measurable_const
      have h1 : μ (σ2 ε) ρ1 k {ω | G.M hk i ω < d}
          = ENNReal.ofReal ε * π ρ1 k (E true) + ENNReal.ofReal (1-ε) * π ρ1 k (E false) := by
        rw [← lintegral_indicator_one hs, μ, lint_two ε (π ρ1 k) _ (measurable_one.indicator hs),
          ← lintegral_indicator_one (Em true), ← lintegral_indicator_one (Em false)]
        rfl
      unfold Play.H
      rw [Measure.real, h1, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (measure_ne_top _ _)) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hε0.le,
        ENNReal.toReal_ofReal (by linarith : 0 ≤ 1-ε), add_comm]
      rfl
    have others : ∀ (s : Bool) (x : Fin (k+1) → ℝ × Unit), x ∈ E s → ∀ j, j ≠ i →
        bid k w δ (s, x j) < d := fun s x hx j hj =>
      lt_of_le_of_lt (Finset.le_sup' (fun j => G.b j (s, x))
        (Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩)) hx
    have bound : ∀ (s : Bool) (A : Set ℝ) (y : ℝ), MeasurableSet A → τ A = ENNReal.ofReal y →
        0 ≤ y → (∀ᵐ x ∂(π ρ1 k), x ∈ E s → ∀ j, j ≠ i → (x j).1 ∈ A) →
        (π ρ1 k).real (E s) ≤ y^k := by
      intro s A y hA hτ hy h
      have h1 : π ρ1 k (E s) ≤ π ρ1 k {x | ∀ j, j ≠ i → (x j).1 ∈ A} :=
        measure_mono_ae h
      rw [π_others ρ1 i hA, hτ, ← ENNReal.ofReal_pow hy] at h1
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
      rwa [ENNReal.toReal_ofReal (pow_nonneg hy _)] at this
    refine ⟨(π ρ1 k).real (E false), (π ρ1 k).real (E true), measureReal_nonneg,
      measureReal_nonneg, measureReal_le_one, eH, ?_, fun hd => ?_⟩
    · by_cases h0 : d < w 0
      · refine Or.inl ⟨h0, ?_⟩
        have : π ρ1 k (E false) = 0 := by
          refine measure_eq_zero_iff_ae_notMem.2 ?_
          filter_upwards [ae_types 0] with x hx hc
          obtain ⟨j, hj⟩ := Play.others_nonempty hk i
          have h1 := others false x hc j (Finset.mem_erase.1 hj).1
          rw [bidF' _ (hx j).1] at h1
          have := B_strict hk wc wm ⟨le_rfl, zero_le_one⟩ ⟨(hx j).1.1.le, (hx j).1.2.le⟩
            (hx j).1.1
          rw [B_zero hk] at this
          linarith
        rw [Measure.real, this, ENNReal.toReal_zero]
      refine Or.inr ?_
      rcases lt_or_ge d (B k w 1) with h1 | h1
      swap
      · exact ⟨1, ⟨zero_le_one, le_rfl⟩, h1, by rw [one_pow]; exact measureReal_le_one⟩
      have hiv : d ∈ Icc (B k w 0) (B k w 1) := by
        rw [B_zero hk]; exact ⟨not_lt.1 h0, h1.le⟩
      obtain ⟨s, hs, hsd⟩ := intermediate_value_Icc zero_le_one (B_cont wc).continuousOn hiv
      refine ⟨s, hs, hsd.le, bound false (Iic s) s measurableSet_Iic (τ_Iic2 hs.1 hs.2) hs.1 ?_⟩
      filter_upwards [ae_types 0] with x hx hc j hj
      have h2 := others false x hc j hj
      rw [bidF' _ (hx j).1, ← hsd] at h2
      exact ((B_strict hk wc wm).lt_iff_lt ⟨(hx j).1.1.le, (hx j).1.2.le⟩ hs).1 h2 |>.le
    · rcases lt_or_ge d (bl k w (1-δ) δ) with h1 | h1
      swap
      · refine ⟨δ, ⟨hδ0.le, le_rfl⟩, h1, ?_⟩
        rw [add_sub_cancel, one_pow]; exact measureReal_le_one
      have hiv : d ∈ Icc (bl k w (1-δ) 0) (bl k w (1-δ) δ) := by
        rw [bl_zero]; exact ⟨hd, h1.le⟩
      obtain ⟨s, hs, hsd⟩ := intermediate_value_Icc hδ0.le
        ((bl_cont wc ha).mono (Icc_subset_Icc le_rfl hδ1.le)) hiv
      have hs1 : s ∈ Icc (0:ℝ) 1 := ⟨hs.1, hs.2.trans hδ1.le⟩
      have hy : 0 ≤ s + (1-δ) := by linarith [hs.1]
      have hdj : Disjoint (Iic s) (Ioi δ) := Set.disjoint_left.2 (fun a h1 h2 =>
        absurd (lt_of_lt_of_le h2 (le_trans h1 hs.2)) (lt_irrefl _))
      have hτ : τ (Iic s ∪ Ici δ) ≤ ENNReal.ofReal (s + (1-δ)) := by
        refine (measure_union_le _ _).trans ?_
        rw [τ_Iic2 hs1.1 hs1.2, τ_Ici hδ0 hδ1.le, ← ENNReal.ofReal_add hs.1 ha.le]
      refine ⟨s, hs, hsd.le, ?_⟩
      have hA : MeasurableSet (Iic s ∪ Ici δ) := measurableSet_Iic.union measurableSet_Ici
      have h2 : π ρ1 k (E true) ≤ π ρ1 k {x | ∀ j, j ≠ i → (x j).1 ∈ Iic s ∪ Ici δ} := by
        refine measure_mono_ae ?_
        filter_upwards [ae_types 0] with x hx
        intro hc j hj
        have h3 := others true x hc j hj
        rw [bidT' _ (hx j).1] at h3
        by_cases hjd : (x j).1 < δ
        · rw [if_pos hjd, ← hsd] at h3
          exact Or.inl (((bl_strict hk wc wm w0 ha).lt_iff_lt
            ⟨(hx j).1.1.le, (hx j).1.2.le⟩ hs1).1 h3).le
        · exact Or.inr (not_lt.1 hjd)
      rw [π_others ρ1 i hA] at h2
      have h4 := h2.trans (pow_le_pow_left' hτ k)
      rw [← ENNReal.ofReal_pow hy] at h4
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h4
      rwa [ENNReal.toReal_ofReal (pow_nonneg hy _)] at this
  have U0 : ∀ t ∈ Ioo (0:ℝ) 1, ε * (w t * m) ≤ U k w δ ε t := by
    intro t ht
    have tI : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    have h1 := od_ge hk wc wm w0 hδ0 hδ1 tI
    have h2 := best_le hk wc wm (a := 0) le_rfl (s := 0) ⟨le_rfl, zero_le_one⟩ tI
    rw [F_zero] at h2
    simp only [add_zero, zero_pow (by omega : k ≠ 0), mul_zero, sub_zero] at h2
    have h3 := mul_le_mul_of_nonneg_left h1 hε0.le
    have h4 := mul_nonneg (by linarith : 0 ≤ 1-ε) h2
    unfold U; rw [hm]; linarith
  -- no regret
  have NR : G.NoRegret (σ2 ε) ρ1 hk v := by
    intro i
    filter_upwards [τ_ae_mem] with t ht d hd hdv
    have tI : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    obtain ⟨W, P, hW0, hP0, eW, eP, eU⟩ := follow i t ht
    obtain ⟨pu, po, pu0, po0, po1, eH, hu, ho⟩ := Hsplit i d
    have hdw : d < w t := by rwa [wv t tI]
    have key := dev_ineq hk wc wm w0 hδ0 hδ1 hε0 hε1 (hm ▸ hη) hεη ht hd hdw pu0 po0 po1 hu (ho hd)
    rw [← eH, wv t tI, ← eU] at key
    have h0 : 0 ≤ (v t - d) * G.H (σ2 ε) ρ1 hk i d :=
      mul_nonneg (by linarith) measureReal_nonneg
    have hvt : 0 ≤ v t := by linarith
    rw [eW, eP, ← ENNReal.ofReal_add h0 hP0, ← ENNReal.ofReal_mul hvt]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  refine ⟨σ2 ε, σp, G, fun _ _ => rfl, NR, fun i d hd => ?_, fun i => ?_⟩
  · -- the deviation play
    set B' : Fin (k+1) → Bool × (ℝ × Unit) → ℝ :=
      Function.update (fun _ => bid k w δ) i (fun _ => d) with hB'
    have B'i : B' i = fun _ => d := Function.update_self _ _ _
    have B'j : ∀ j, j ≠ i → B' j = bid k w δ := fun j hj => Function.update_of_ne hj _ _
    have B'm : ∀ j, Measurable (B' j) := fun j => by
      rcases eq_or_ne j i with rfl | hj
      · rw [B'i]; exact measurable_const
      · rw [B'j j hj]; exact hBm
    have B'0 : ∀ j y, 0 ≤ B' j y := fun j y => by
      rcases eq_or_ne j i with rfl | hj
      · rw [B'i]; exact hd
      · rw [B'j j hj]; exact hB0 y
    set G' : Play k Bool Unit := mkPlay B' B'm B'0 with hG'
    have G'i : ∀ y, G'.B i y = d := fun y => congrFun B'i y
    refine ⟨G', fun _ _ => rfl, G'i, fun j hj => B'j j hj, ?_⟩
    filter_upwards [τ_ae_mem] with t ht
    have tI : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    obtain ⟨W, P, hW0, hP0, eW, eP, eU⟩ := follow i t ht
    have hvt : 0 < v t := wv t tI ▸ wpos t ⟨ht.1, ht.2.le⟩
    have P' : G'.Pay (σ2 ε) ρ1 i t = ENNReal.ofReal d * G'.W (σ2 ε) ρ1 i t :=
      (G.dev_bound (σ2 ε) ρ1 hk G' i d G'i (fun j hj => B'j j hj) t).2
    have W'fin : G'.W (σ2 ε) ρ1 i t ≠ ∞ := by
      refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
      refine (lintegral_mono (g := fun _ => 1) (fun ω => ?_)).trans (by simp)
      exact ENNReal.ofReal_le_one.2 (G'.q_le_one i _)
    set W' : ℝ := (G'.W (σ2 ε) ρ1 i t).toReal with hW'
    have eW' : G'.W (σ2 ε) ρ1 i t = ENNReal.ofReal W' := (ENNReal.ofReal_toReal W'fin).symm
    have W'0 : 0 ≤ W' := ENNReal.toReal_nonneg
    have main : (v t - d) * W' ≤ U k w δ ε t := by
      rw [← eU]
      have UW : 0 ≤ v t * W - P := by
        rw [eU]
        refine le_trans (mul_nonneg hε0.le (mul_nonneg ?_ ?_)) (U0 t ht)
        · rw [wv t tI]; exact hvt.le
        · exact div_nonneg (pow_nonneg ha.le _) (by positivity)
      rcases le_or_gt (v t) d with hdv | hdv
      · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) W'0).trans UW
      rcases eq_or_lt_of_le hd with hd0 | hd0
      · -- bid 0: wins only a full tie in the pooled round
        have qF : ∀ᵐ x ∂(π ρ1 k), ENNReal.ofReal (G'.q i (upd i t (false, x))) = 0 := by
          filter_upwards [ae_types 0] with x hx
          obtain ⟨j, hj⟩ := Play.others_nonempty hk i
          have hji := (Finset.mem_erase.1 hj).1
          have : G'.q i (upd i t (false, x)) = 0 := by
            refine even_zero _ i _ ⟨j, ?_⟩
            have e : (upd i t (false, x)).2 j = x j := by simp [upd, Function.update_of_ne hji]
            show B' i (false, (upd i t (false, x)).2 i) < B' j (false, (upd i t (false, x)).2 j)
            rw [B'i, B'j j hji, e, bidF' _ (hx j).1, ← hd0]
            have := B_strict hk wc wm ⟨le_rfl, zero_le_one⟩ ⟨(hx j).1.1.le, (hx j).1.2.le⟩
              (hx j).1.1
            rw [B_zero hk] at this
            exact lt_of_le_of_lt w0 this
          rw [this, ENNReal.ofReal_zero]
        have qT : ∀ᵐ x ∂(π ρ1 k), ENNReal.ofReal (G'.q i (upd i t (true, x)))
            ≤ ENNReal.ofReal (((k:ℝ)+1)⁻¹) *
              ({x : Fin (k+1) → ℝ × Unit | ∀ j, j ≠ i → (x j).1 ∈ Ici δ}).indicator 1 x := by
          filter_upwards [ae_types 0] with x hx
          have e : ∀ j, j ≠ i → B' j (true, (upd i t (true, x)).2 j)
              = if (x j).1 < δ then bl k w (1-δ) (x j).1 else 0 := fun j hj => by
            have e : (upd i t (true, x)).2 j = x j := by simp [upd, Function.update_of_ne hj]
            rw [B'j j hj, e, bidT' _ (hx j).1]
          have ei : B' i (true, (upd i t (true, x)).2 i) = 0 := by rw [B'i]; exact hd0.symm
          by_cases hc : ∀ j, j ≠ i → (x j).1 ∈ Ici δ
          · rw [indicator_of_mem (show x ∈ {x : Fin (k+1) → ℝ × Unit |
              ∀ j, j ≠ i → (x j).1 ∈ Ici δ} from hc), Pi.one_apply, mul_one]
            have : G'.q i (upd i t (true, x)) = ((k:ℝ)+1)⁻¹ := by
              refine even_all _ i _ (fun j => ?_)
              rcases eq_or_ne j i with rfl | hj
              · rfl
              show B' j (true, (upd i t (true, x)).2 j) = B' i (true, (upd i t (true, x)).2 i)
              rw [e j hj, ei, if_neg (not_lt.2 (hc j hj))]
            rw [this]
          · push Not at hc
            obtain ⟨j, hj, hjt⟩ := hc
            have hjt' : (x j).1 < δ := not_le.1 hjt
            have : G'.q i (upd i t (true, x)) = 0 := by
              refine even_zero _ i _ ⟨j, ?_⟩
              show B' i (true, (upd i t (true, x)).2 i) < B' j (true, (upd i t (true, x)).2 j)
              rw [e j hj, ei, if_pos hjt']
              exact bl_pos hk wc wm w0 ha ⟨(hx j).1.1, (hx j).1.2.le⟩
            rw [this, ENNReal.ofReal_zero]; exact zero_le
        have hm1 : Measurable (fun x => ({x : Fin (k+1) → ℝ × Unit |
            ∀ j, j ≠ i → (x j).1 ∈ Ici δ}).indicator (1 : (Fin (k+1) → ℝ × Unit) → ℝ≥0∞) x) := by
          refine measurable_one.indicator ?_
          simp only [setOf_forall]
          exact MeasurableSet.iInter (fun j => MeasurableSet.iInter (fun _ =>
            (measurable_fst.comp (measurable_pi_apply j)) measurableSet_Ici))
        have hk1 : (0:ℝ) < (k:ℝ)+1 := by positivity
        have h1 : G'.W (σ2 ε) ρ1 i t ≤ ENNReal.ofReal (ε * m) := by
          rw [WT G', lintegral_congr_ae qF, lintegral_zero, mul_zero, add_zero,
            ENNReal.ofReal_mul hε0.le]
          refine mul_le_mul_right ((lintegral_mono_ae qT).trans_eq ?_) _
          rw [lintegral_const_mul _ hm1, π_box i measurableSet_Ici, τ_Ici hδ0 hδ1.le,
            ← ENNReal.ofReal_pow ha.le, ← ENNReal.ofReal_mul (inv_nonneg.2 hk1.le), inv_mul_eq_div]
        have m0 : 0 ≤ m := div_nonneg (pow_nonneg ha.le _) hk1.le
        have h2 : W' ≤ ε * m := by
          have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
          rwa [ENNReal.toReal_ofReal (mul_nonneg hε0.le m0)] at this
        rw [eU, ← hd0, sub_zero]
        refine (mul_le_mul_of_nonneg_left h2 hvt.le).trans ?_
        have := U0 t ht
        rw [wv t tI] at this
        linarith
      · -- positive bid: ties have probability zero
        have h1 : G'.W (σ2 ε) ρ1 i t ≤ ENNReal.ofReal (G.H (σ2 ε) ρ1 hk i d) := by
          have hs : MeasurableSet {ω : Bool × (Fin (k+1) → ℝ × Unit) | G.M hk i ω < d} :=
            measurableSet_lt (G.Mm hk i) measurable_const
          have hle : ∀ s : Bool, ∀ᵐ x ∂(π ρ1 k), ENNReal.ofReal (G'.q i (upd i t (s, x)))
              ≤ ({ω : Bool × (Fin (k+1) → ℝ × Unit) | G.M hk i ω < d}).indicator 1 (s, x) := by
            intro s
            have hne : ∀ᵐ x ∂(π ρ1 k), ∀ j : Fin (k+1), bid k w δ (s, x j) ≠ d := by
              rw [ae_all_iff]; intro j
              have hsub : ({y : ℝ | bid k w δ (s, (y, ())) = d} ∩ Ioo 0 1).Subsingleton := by
                rintro a ⟨ha1, haI⟩ b ⟨hb1, hbI⟩
                have aI : a ∈ Icc (0:ℝ) 1 := ⟨haI.1.le, haI.2.le⟩
                have bI : b ∈ Icc (0:ℝ) 1 := ⟨hbI.1.le, hbI.2.le⟩
                change bid k w δ (s, (a, ())) = d at ha1
                change bid k w δ (s, (b, ())) = d at hb1
                cases s
                · rw [bidF a haI] at ha1
                  rw [bidF b hbI, ← ha1] at hb1
                  exact ((B_strict hk wc wm).injOn bI aI hb1).symm
                · rw [bidT a haI] at ha1
                  rw [bidT b hbI] at hb1
                  have had : a < δ := by
                    by_contra h; rw [if_neg h] at ha1; linarith
                  have hbd : b < δ := by
                    by_contra h; rw [if_neg h] at hb1; linarith
                  rw [if_pos had] at ha1
                  rw [if_pos hbd, ← ha1] at hb1
                  exact ((bl_strict hk wc wm w0 ha).injOn bI aI hb1).symm
              filter_upwards [ae_not_sub j hsub] with x hx using hx
            filter_upwards [hne] with x hx
            by_cases hc : G.M hk i (s, x) < d
            · rw [indicator_of_mem (show (s, x) ∈ {ω : Bool × (Fin (k+1) → ℝ × Unit) |
                G.M hk i ω < d} from hc), Pi.one_apply]
              exact ENNReal.ofReal_le_one.2 (G'.q_le_one i _)
            have : G'.q i (upd i t (s, x)) = 0 := by
              obtain ⟨j, hj, hjm⟩ := Finset.exists_mem_eq_sup' (Play.others_nonempty hk i)
                (fun j => G.b j (s, x))
              have hji := (Finset.mem_erase.1 hj).1
              have h1 : d ≤ bid k w δ (s, x j) := by
                have := not_lt.1 hc
                unfold Play.M at this
                rwa [hjm] at this
              refine even_zero _ i _ ⟨j, ?_⟩
              have e : (upd i t (s, x)).2 j = x j := by simp [upd, Function.update_of_ne hji]
              show B' i (s, (upd i t (s, x)).2 i) < B' j (s, (upd i t (s, x)).2 j)
              rw [B'i, B'j j hji, e]
              exact lt_of_le_of_ne h1 (hx j).symm
            rw [this, ENNReal.ofReal_zero]; exact zero_le
          unfold Play.H
          rw [ofReal_measureReal, ← lintegral_indicator_one hs, μ,
            lint_two ε (π ρ1 k) _ (measurable_one.indicator hs), WT G']
          exact add_le_add (mul_le_mul_right (lintegral_mono_ae (hle true)) _)
            (mul_le_mul_right (lintegral_mono_ae (hle false)) _)
        have h2 : W' ≤ G.H (σ2 ε) ρ1 hk i d := by
          have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
          have h0 : 0 ≤ G.H (σ2 ε) ρ1 hk i d := measureReal_nonneg
          rwa [ENNReal.toReal_ofReal h0] at this
        obtain ⟨pu, po, pu0, po0, po1, eH, hu, ho⟩ := Hsplit i d
        have hdw : d < w t := by rwa [wv t tI]
        have key := dev_ineq hk wc wm w0 hδ0 hδ1 hε0 hε1 (hm ▸ hη) hεη ht hd hdw pu0 po0 po1 hu
          (ho hd)
        rw [← eH, wv t tI, ← eU] at key
        exact (mul_le_mul_of_nonneg_left h2 (by linarith)).trans key
    rw [P', eW', eW, eP, ← ENNReal.ofReal_mul hvt.le, ← ENNReal.ofReal_mul hd,
      ← ENNReal.ofReal_mul hvt.le, ← ENNReal.ofReal_add (mul_nonneg hvt.le W'0) hP0,
      ← ENNReal.ofReal_add (mul_nonneg hvt.le hW0) (mul_nonneg hd W'0)]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith
  · -- not beta
    have hs : {ω : Bool × (Fin (k+1) → ℝ × Unit) | ω.1 = true ∧ (ω.2 i).1 ∈ Ioo δ 1}
        ⊆ {ω | G.b i ω ≠ beta v k (ω.2 i).1} := by
      rintro ⟨s, x⟩ ⟨hs, hx⟩
      simp only at hs hx
      have hxI : (x i).1 ∈ Ioo (0:ℝ) 1 := ⟨hδ0.trans hx.1, hx.2⟩
      show bid k w δ (s, x i) ≠ beta v k (x i).1
      rw [hs, bidT' _ hxI, if_neg (not_lt.2 hx.1.le), betaB _ ⟨hxI.1, hxI.2.le⟩]
      have := B_strict hk wc wm ⟨le_rfl, zero_le_one⟩ ⟨hxI.1.le, hxI.2.le⟩ hxI.1
      rw [B_zero hk] at this
      exact (lt_of_le_of_lt w0 this).ne
    refine lt_of_lt_of_le ?_ (measure_mono hs)
    have e : {ω : Bool × (Fin (k+1) → ℝ × Unit) | ω.1 = true ∧ (ω.2 i).1 ∈ Ioo δ 1}
        = {true} ×ˢ (Function.eval i ⁻¹' (Ioo δ 1 ×ˢ univ)) := by
      ext ω
      simp only [mem_setOf_eq, mem_prod, mem_singleton_iff, mem_preimage, Function.eval, mem_univ,
        and_true]
    have h1 : σ2 ε {true} = ENNReal.ofReal ε := by
      simp [σ2, Measure.add_apply]
    have h2 : τ (Ioo δ 1) = ENNReal.ofReal (1-δ) := by
      unfold τ
      rw [Measure.restrict_apply measurableSet_Ioo,
        inter_eq_left.2 (Ioo_subset_Ioo hδ0.le le_rfl), Real.volume_Ioo]
    have h3 : π ρ1 k (Function.eval i ⁻¹' (Ioo δ 1 ×ˢ univ)) = ENNReal.ofReal (1-δ) := by
      rw [π, (measurePreserving_eval (fun _ : Fin (k+1) => ν ρ1) i).measure_preimage
        (measurableSet_Ioo.prod MeasurableSet.univ).nullMeasurableSet, ν, Measure.prod_prod,
        measure_univ, mul_one, h2]
    rw [e, μ, Measure.prod_prod, h1, h3]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 hε0).ne' (ENNReal.ofReal_pos.2 ha).ne'

/-! ## Power laws -/

lemma beta_pow {k : ℕ} (hk : 1 ≤ k) {c : ℝ} (hc : 0 < c) {t : ℝ} (ht : 0 < t) :
    beta (fun r => r^c) k t = (k:ℝ)/(k+c) * t^c := by
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hkc : (0:ℝ) < k + c := by linarith
  have e1 : ∫ r in Ioo 0 t, r^(k-1) * r^c = t^((k:ℝ)+c) / ((k:ℝ)+c) := by
    have e : ∀ r ∈ Ioo (0:ℝ) t, r^(k-1) * r^c = r^(((k-1 : ℕ):ℝ) + c) := fun r hr => by
      rw [Real.rpow_add hr.1, Real.rpow_natCast]
    have h2 : ((k-1 : ℕ):ℝ) + c + 1 = k + c := by
      have : ((k-1 : ℕ):ℝ) + 1 = k := by exact_mod_cast Nat.sub_add_cancel hk
      linarith
    have h3 : (-1:ℝ) < ((k-1 : ℕ):ℝ) + c := by
      have : (0:ℝ) ≤ ((k-1 : ℕ):ℝ) := Nat.cast_nonneg _
      linarith
    rw [setIntegral_congr_fun measurableSet_Ioo e, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le ht.le, integral_rpow (Or.inl h3), h2,
      Real.zero_rpow hkc.ne', sub_zero]
  unfold beta
  rw [e1, Real.rpow_add ht, Real.rpow_natCast]
  have := pow_ne_zero k ht.ne'
  field_simp

/-- `v t = t^c`, `0 < c < 1` (that is `F x = x^(1/c)`), satisfies `Gap`. -/
lemma gap_pow {k : ℕ} (hk : 1 ≤ k) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    Gap k (fun t => t^c) := by
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  refine ⟨(Real.continuous_rpow_const hc0.le).continuousOn,
    fun a ha b _ hab => Real.rpow_lt_rpow ha.1 hab hc0, by rw [Real.zero_rpow hc0.ne'],
    1/((k:ℝ)+1) - c/(k+c), ?_, fun t ht => ?_⟩
  · have h1 : (0:ℝ) < k+c := by linarith
    have h2 : (0:ℝ) < (k:ℝ)+1 := by linarith
    rw [gt_iff_lt, sub_pos, div_lt_div_iff₀ h1 h2]
    nlinarith
  · rw [beta_pow hk hc0 ht.1]
    have h1 : (k:ℝ)+c ≠ 0 := by have : (0:ℝ) < k+c := by linarith
                                exact this.ne'
    refine le_of_eq ?_
    field_simp
    ring

/-- For `c = 1` (the uniform law) there is no such gap. -/
theorem not_gap_uniform {k : ℕ} (hk : 1 ≤ k) : ¬ Gap k (fun t => t^(1:ℝ)) := by
  rintro ⟨-, -, -, h, hh, H⟩
  have h1 := H 1 ⟨one_pos, le_rfl⟩
  rw [beta_pow hk one_pos one_pos] at h1
  simp only [Real.one_rpow, mul_one] at h1
  have hk2 : (0:ℝ) < (k:ℝ)+1 := by positivity
  have e : 1 - (k:ℝ)/(k+1) = 1/((k:ℝ)+1) := by field_simp; ring
  linarith

/-- `F x = x^a` with `a > 0`, that is `v t = t^(1/a)`: admissible for `bids_eq_beta` if `a ≤ 1`. -/
lemma value_pow {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) : Value (fun t => t^(1/a)) := by
  have hc : 1 ≤ 1/a := (one_le_div ha).2 ha1
  have hc0 : (0:ℝ) ≤ 1/a := by positivity
  have cont := Real.continuous_rpow_const hc0
  refine ⟨cont.measurable, fun t ht => Real.rpow_pos_of_pos ht.1 _, fun x hx y hy hxy => ?_,
    (cont.integrableOn_Icc (a := (0:ℝ)) (b := 1)).mono_set Ioo_subset_Icc_self⟩
  have e : ∀ z : ℝ, 0 < z → z^(1/a) / z = z^(1/a - 1) := fun z hz => by
    rw [Real.rpow_sub hz, Real.rpow_one]
  simp only [e x hx.1, e y hy.1]
  exact Real.rpow_le_rpow hx.1.le hxy (by linarith)

open Sharp in
/-- **Corollary.**  `F x = x^a` on [0,1], `N = k+1 ≥ 2`: every no-regret common-signal play with equal
tie splitting is the usual equilibrium if and only if `a ≤ 1`. -/
theorem unique_iff_le_one {k : ℕ} (hk : 1 ≤ k) {a : ℝ} (ha : 0 < a) :
    (∀ (S R : Type) [MeasurableSpace S] [MeasurableSpace R] (σ : Measure S) (ρ : Measure R)
        [IsProbabilityMeasure σ] [IsProbabilityMeasure ρ] (G : Play k S R),
        (∀ i ω, G.q i ω = evenTie G.B i ω) → G.NoRegret σ ρ hk (fun t => t^(1/a)) →
        ∀ i, ∀ᵐ ω ∂(μ σ ρ k), G.b i ω = beta (fun t => t^(1/a)) k (ω.2 i).1) ↔ a ≤ 1 := by
  constructor
  · intro h
    by_contra hc
    have hc0 : 0 < 1/a := by positivity
    have hc1 : 1/a < 1 := (div_lt_one ha).2 (not_le.1 hc)
    obtain ⟨σ, hσ, G, hq, hR, -, hne⟩ := second_equilibrium hk (gap_pow hk hc0 hc1)
    have h1 := h Bool Unit σ ρ1 G hq hR 0
    rw [ae_iff] at h1
    exact (hne 0).ne' h1
  · intro ha1 S R _ _ σ ρ _ _ G _ hR
    exact bids_eq_beta G σ ρ hk (value_pow ha ha1) hR

open Sharp in
/-- The same with the usual regret condition against every fixed bid with its own equal tie split. -/
theorem unique_iff_le_one_usual {k : ℕ} (hk : 1 ≤ k) {a : ℝ} (ha : 0 < a) :
    (∀ (S R : Type) [MeasurableSpace S] [MeasurableSpace R] (σ : Measure S) (ρ : Measure R)
        [IsProbabilityMeasure σ] [IsProbabilityMeasure ρ] (G : Play k S R),
        (∀ i ω, G.q i ω = evenTie G.B i ω) →
        (∀ i, ∀ d : ℝ, 0 ≤ d → ∃ G' : Play k S R, (∀ i ω, G'.q i ω = evenTie G'.B i ω) ∧
          (∀ y, G'.B i y = d) ∧ (∀ j, j ≠ i → G'.B j = G.B j) ∧ ∀ᵐ t ∂τ,
            ENNReal.ofReal (t^(1/a)) * G'.W σ ρ i t + G.Pay σ ρ i t
              ≤ ENNReal.ofReal (t^(1/a)) * G.W σ ρ i t + G'.Pay σ ρ i t) →
        ∀ i, ∀ᵐ ω ∂(μ σ ρ k), G.b i ω = beta (fun t => t^(1/a)) k (ω.2 i).1) ↔ a ≤ 1 := by
  constructor
  · intro h
    by_contra hc
    have hc0 : 0 < 1/a := by positivity
    have hc1 : 1/a < 1 := (div_lt_one ha).2 (not_le.1 hc)
    obtain ⟨σ, hσ, G, hq, -, hdev, hne⟩ := second_equilibrium hk (gap_pow hk hc0 hc1)
    have h1 := h Bool Unit σ ρ1 G hq hdev 0
    rw [ae_iff] at h1
    exact (hne 0).ne' h1
  · intro ha1 S R _ _ σ ρ _ _ G _ hdev
    refine bids_eq_beta_of_deviations G σ ρ hk (value_pow ha ha1) (fun i d hd => ?_)
    obtain ⟨G', -, h1, h2, h3⟩ := hdev i d hd
    exact ⟨G', h1, h2, h3⟩

#print axioms second_equilibrium
#print axioms gap_pow
#print axioms not_gap_uniform
#print axioms unique_iff_le_one
#print axioms unique_iff_le_one_usual

end B73

/-! # Support above zero breaks uniqueness

`v` continuous and strictly increasing on [0,1], `v 0 > 0`, and condition (C):
`v t - β t ≤ (v t - v 0)/(k+1)`.  With a small probability the signal tells all to bid one common
public number below `v 0`; otherwise everybody bids `β`. -/
namespace B73
open MeasureTheory Filter Set Sharp

structure Floor (k : ℕ) (v : ℝ → ℝ) : Prop where
  cont : ContinuousOn v (Icc 0 1)
  mono : StrictMonoOn v (Icc 0 1)
  pos : 0 < v 0
  C : ∀ t ∈ Ioc (0:ℝ) 1, v t - beta v k t ≤ (v t - v 0) / ((k:ℝ)+1)

namespace Low

/-! ## Condition (C) is the integral condition of the paper -/

/-- Distribution function of the value. -/
noncomputable def Fv (v : ℝ → ℝ) (x : ℝ) : ℝ := τ.real {r | v r ≤ x}

lemma Fv_at {v : ℝ → ℝ} (hm : StrictMonoOn v (Icc 0 1)) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    Fv v (v t) = t := by
  have h : ∀ᵐ r ∂τ, r ∈ {r | v r ≤ v t} ↔ r ∈ Iic t := by
    filter_upwards [τ_ae_mem] with r hr
    exact hm.le_iff_le ⟨hr.1.le, hr.2.le⟩ ht
  unfold Fv
  rw [measureReal_congr (Filter.eventuallyEq_set.2 h), Measure.real,
    τ_Iic2 ht.1 ht.2, ENNReal.toReal_ofReal ht.1]

/-- `∫_{v 0}^{v t} F^k = t^k (v t - β t)`. -/
lemma int_Fv {k : ℕ} (hk : 1 ≤ k) {v : ℝ → ℝ} (vc : ContinuousOn v (Icc 0 1))
    (vm : StrictMonoOn v (Icc 0 1)) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    ∫ x in (v 0)..(v t), Fv v x ^ k = t^k * (v t - beta v k t) := by
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have tI : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le, ht.2⟩
  have z : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hv0t : v 0 ≤ v t := vm.monotoneOn z tI ht.1.le
  set w : ℝ → ℝ := fun r => v (cl r) with hw
  have wc : Continuous w := vc.comp_continuous cl_cont cl_mem
  have wv : ∀ r ∈ Icc (0:ℝ) 1, w r = v r := fun r hr => by simp only [hw, cl_eq hr]
  have sub : ∀ r ∈ Ioo (0:ℝ) t, r ∈ Icc (0:ℝ) 1 := fun r hr => ⟨hr.1.le, hr.2.le.trans ht.2⟩
  -- the value of `F` inside
  have inner : ∀ x ∈ Ioc (v 0) (v t), ∫⁻ r in Ioo 0 t,
      (Iio x).indicator (fun _ => ENNReal.ofReal ((k:ℝ) * r^(k-1))) (w r)
        = ENNReal.ofReal (Fv v x ^ k) := by
    intro x hx
    obtain ⟨s, hs, hsx⟩ := intermediate_value_Icc ht.1.le (vc.mono (Icc_subset_Icc le_rfl ht.2))
      (Ioc_subset_Icc_self hx)
    have sI : s ∈ Icc (0:ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
    have e : ∀ r ∈ Ioo (0:ℝ) t,
        (Iio x).indicator (fun _ => ENNReal.ofReal ((k:ℝ) * r^(k-1))) (w r)
          = (Iio s).indicator (fun r => ENNReal.ofReal ((k:ℝ) * r^(k-1))) r := by
      intro r hr
      have hiff : w r < x ↔ r < s := by
        rw [wv r (sub r hr), ← hsx]; exact vm.lt_iff_lt (sub r hr) sI
      by_cases h : r < s
      · rw [indicator_of_mem (show w r ∈ Iio x from hiff.2 h),
          indicator_of_mem (show r ∈ Iio s from h)]
      · rw [indicator_of_notMem (show w r ∉ Iio x from fun y => h (hiff.1 y)),
          indicator_of_notMem (show r ∉ Iio s from h)]
    have hi : IntegrableOn (fun r : ℝ => (k:ℝ) * r^(k-1)) (Ioo 0 s) := by
      have : Continuous (fun r : ℝ => (k:ℝ) * r^(k-1)) := by fun_prop
      exact this.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    rw [setLIntegral_congr_fun measurableSet_Ioo e, setLIntegral_indicator measurableSet_Iio,
      inter_comm, Ioo_inter_Iio, min_eq_right hs.2,
      ← ofReal_integral_eq_lintegral_ofReal hi ((ae_restrict_iff' measurableSet_Ioo).2
        (Eventually.of_forall (fun r hr => mul_nonneg hk0.le (pow_nonneg hr.1.le _)))),
      integral_Ioo_pow hk hs.1, zero_pow (by omega : k ≠ 0), sub_zero, ← hsx, Fv_at vm sI]
  have mK : Measurable (Function.uncurry fun (x r : ℝ) =>
      (Iio x).indicator (fun _ => ENNReal.ofReal ((k:ℝ) * r^(k-1))) (w r)) := by
    have e : (Function.uncurry fun (x r : ℝ) =>
        (Iio x).indicator (fun _ => ENNReal.ofReal ((k:ℝ) * r^(k-1))) (w r))
        = ({p : ℝ × ℝ | w p.2 < p.1}).indicator
            (fun p => ENNReal.ofReal ((k:ℝ) * p.2^(k-1))) := by
      funext p; rfl
    rw [e]
    exact ((measurable_snd.pow_const _).const_mul _).ennreal_ofReal.indicator
      (measurableSet_lt (wc.measurable.comp measurable_snd) measurable_fst)
  have outer : ∀ r ∈ Ioo (0:ℝ) t, ∫⁻ x in Ioc (v 0) (v t),
      (Iio x).indicator (fun _ => ENNReal.ofReal ((k:ℝ) * r^(k-1))) (w r)
        = ENNReal.ofReal ((k:ℝ) * r^(k-1) * (v t - w r)) := by
    intro r hr
    have e : ∀ x : ℝ, (Iio x).indicator (fun _ => ENNReal.ofReal ((k:ℝ) * r^(k-1))) (w r)
        = (Ioi (w r)).indicator (fun _ => ENNReal.ofReal ((k:ℝ) * r^(k-1))) x := by
      intro x
      by_cases h : w r < x
      · rw [indicator_of_mem (show w r ∈ Iio x from h),
          indicator_of_mem (show x ∈ Ioi (w r) from h)]
      · rw [indicator_of_notMem (show w r ∉ Iio x from h),
          indicator_of_notMem (show x ∉ Ioi (w r) from h)]
    have h0 : v 0 ≤ w r := by
      rw [wv r (sub r hr)]; exact vm.monotoneOn z (sub r hr) hr.1.le
    have e2 : Ioi (w r) ∩ Ioc (v 0) (v t) = Ioc (w r) (v t) := by
      rw [inter_comm, Ioc_inter_Ioi, max_eq_right h0]
    simp only [e]
    rw [lintegral_indicator_const measurableSet_Ioi, Measure.restrict_apply measurableSet_Ioi, e2,
      Real.volume_Ioc, ← ENNReal.ofReal_mul (mul_nonneg hk0.le (pow_nonneg hr.1.le _))]
  have nn : ∀ r ∈ Ioo (0:ℝ) t, 0 ≤ (k:ℝ) * r^(k-1) * (v t - w r) := fun r hr => by
    refine mul_nonneg (mul_nonneg hk0.le (pow_nonneg hr.1.le _)) (sub_nonneg.2 ?_)
    rw [wv r (sub r hr)]
    exact vm.monotoneOn (sub r hr) tI hr.2.le
  have hc : Continuous (fun r : ℝ => (k:ℝ) * r^(k-1) * (v t - w r)) := by fun_prop
  have hFm : Monotone (Fv v) := fun x y h => measureReal_mono (fun r (hr : v r ≤ x) => le_trans hr h)
  have L : ∫⁻ x in Ioc (v 0) (v t), ENNReal.ofReal (Fv v x ^ k)
      = ENNReal.ofReal (∫ r in Ioo 0 t, (k:ℝ) * r^(k-1) * (v t - w r)) := by
    rw [← setLIntegral_congr_fun measurableSet_Ioc inner,
      lintegral_lintegral_swap mK.aemeasurable,
      setLIntegral_congr_fun measurableSet_Ioo outer,
      ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall nn))]
  have Fm : Measurable (fun x => Fv v x ^ k) := hFm.measurable.pow_const k
  have R : ∫ x in (v 0)..(v t), Fv v x ^ k = ∫ r in Ioo 0 t, (k:ℝ) * r^(k-1) * (v t - w r) := by
    rw [intervalIntegral.integral_of_le hv0t, integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall (fun x => show 0 ≤ Fv v x ^ k from pow_nonneg measureReal_nonneg _))
      Fm.aestronglyMeasurable, L,
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo nn)]
  have htk : (0:ℝ) < t^k := pow_pos ht.1 _
  have i1 : IntegrableOn (fun r : ℝ => (k:ℝ) * r^(k-1) * v t) (Ioo 0 t) := by
    have : Continuous (fun r : ℝ => (k:ℝ) * r^(k-1) * v t) := by fun_prop
    exact this.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have i2 : IntegrableOn (fun r : ℝ => (k:ℝ) * r^(k-1) * w r) (Ioo 0 t) := by
    have : Continuous (fun r : ℝ => (k:ℝ) * r^(k-1) * w r) := by fun_prop
    exact this.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have e3 : ∫ r in Ioo 0 t, (k:ℝ) * r^(k-1) * w r = t^k * beta v k t := by
    have : ∫ r in Ioo 0 t, (k:ℝ) * r^(k-1) * w r
        = (k:ℝ) * ∫ r in Ioo 0 t, r^(k-1) * v r := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo (fun r hr => ?_)
      simp only [wv r (sub r hr), mul_assoc]
    rw [this]
    unfold beta
    field_simp
  rw [R]
  simp only [mul_sub]
  rw [integral_sub i1 i2, integral_mul_const, integral_Ioo_pow hk ht.1.le,
    zero_pow (by omega : k ≠ 0), sub_zero, e3]

/-- (C) in the quantile form and in the paper's integral form. -/
lemma C_iff {k : ℕ} (hk : 1 ≤ k) {v : ℝ → ℝ} (vc : ContinuousOn v (Icc 0 1))
    (vm : StrictMonoOn v (Icc 0 1)) :
    (∀ t ∈ Ioc (0:ℝ) 1, v t - beta v k t ≤ (v t - v 0) / ((k:ℝ)+1)) ↔
    (∀ x ∈ Ioc (v 0) (v 1), ∫ y in (v 0)..x, Fv v y ^ k ≤ Fv v x ^ k * (x - v 0) / ((k:ℝ)+1)) := by
  have z : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have key : ∀ t ∈ Ioc (0:ℝ) 1,
      (v t - beta v k t ≤ (v t - v 0) / ((k:ℝ)+1)) ↔
      (∫ y in (v 0)..(v t), Fv v y ^ k ≤ Fv v (v t) ^ k * (v t - v 0) / ((k:ℝ)+1)) := by
    intro t ht
    rw [int_Fv hk vc vm ht, Fv_at vm ⟨ht.1.le, ht.2⟩, mul_div_assoc,
      mul_le_mul_iff_right₀ (pow_pos ht.1 k)]
  constructor
  · intro h x hx
    obtain ⟨t, ht, htx⟩ := intermediate_value_Icc zero_le_one vc (Ioc_subset_Icc_self hx)
    have t0 : 0 < t := by
      refine lt_of_le_of_ne ht.1 (fun e => ?_)
      rw [← e] at htx; exact hx.1.ne htx
    rw [← htx]
    exact (key t ⟨t0, ht.2⟩).1 (h t ⟨t0, ht.2⟩)
  · intro h t ht
    have tI : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le, ht.2⟩
    exact (key t ht).2 (h (v t) ⟨vm z tI ht.1, vm.monotoneOn tI ⟨zero_le_one, le_rfl⟩ ht.2⟩)

/-! ## The public price -/

/-- The common public bid as a function of the signal `u`: `P(D ≤ x) = c/(a - x)`. -/
noncomputable def D (a c u : ℝ) : ℝ := max 0 (a - c/u)

lemma D_meas (a c : ℝ) : Measurable (D a c) :=
  measurable_const.max (measurable_const.sub (measurable_const.div measurable_id))

lemma D_nonneg (a c u : ℝ) : 0 ≤ D a c u := le_max_left _ _

lemma D_le {a c u : ℝ} (hc : 0 < c) (hca : c < a) (hu : u ∈ Ioo (0:ℝ) 1) : D a c u ≤ a - c := by
  refine max_le (by linarith) (sub_le_sub_left ?_ a)
  rw [le_div_iff₀ hu.1]
  have := mul_le_mul_of_nonneg_left hu.2.le hc.le
  linarith

lemma D_lt_iff {a c u d : ℝ} (hd : 0 < d) (hda : d < a) (hu : 0 < u) :
    D a c u < d ↔ u < c/(a-d) := by
  have h : 0 < a - d := by linarith
  unfold D
  rw [max_lt_iff, lt_div_iff₀ h]
  constructor
  · rintro ⟨-, h1⟩
    have h2 : a - d < c/u := by linarith
    rw [lt_div_iff₀ hu] at h2
    linarith
  · intro h1
    have h2 : a - d < c/u := by rw [lt_div_iff₀ hu]; linarith
    exact ⟨hd, by linarith⟩

lemma D_zero_iff {a c u : ℝ} (ha : 0 < a) (hu : 0 < u) : D a c u = 0 ↔ u ≤ c/a := by
  unfold D
  rw [max_eq_left_iff, sub_nonpos, le_div_iff₀ hu, le_div_iff₀ ha, mul_comm]

lemma D_fiber (a c : ℝ) (hc : 0 < c) {d : ℝ} (hd : 0 < d) :
    ({u | D a c u = d} ∩ Ioo 0 1).Subsingleton := by
  have inv : ∀ u : ℝ, D a c u = d → c/u = a - d := by
    intro u h
    unfold D at h
    rcases le_or_gt (a - c/u) 0 with h' | h'
    · rw [max_eq_left h'] at h; linarith
    · rw [max_eq_right h'.le] at h; linarith
  rintro x ⟨hx1, hxI⟩ y ⟨hy1, hyI⟩
  have h1 := inv x hx1
  rw [← inv y hy1, div_eq_div_iff hxI.1.ne' hyI.1.ne'] at h1
  exact (mul_left_cancel₀ hc.ne' h1).symm

/-- `(v - d) P(D < d) ≤ c + (v - a)` for every bid `d < a`. -/
lemma D_gain {a c d x : ℝ} (hc : 0 < c) (hca : c < a) (hd : 0 ≤ d) (hda : d < a) (hx : a ≤ x) :
    (x - d) * τ.real {u | D a c u < d} ≤ c + (x - a) := by
  have hxd : 0 ≤ x - d := by linarith
  rcases eq_or_lt_of_le hd with h0 | h0
  · have : {u | D a c u < d} = ∅ := by
      ext u; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_lt, ← h0]
      exact D_nonneg _ _ _
    rw [this, measureReal_empty, mul_zero]
    linarith
  rcases le_or_gt d (a-c) with h | h
  swap
  · have := mul_le_of_le_one_right hxd (measureReal_le_one (μ := τ) (s := {u | D a c u < d}))
    linarith
  have had : 0 < a - d := by linarith
  have hq : c/(a-d) ≤ 1 := (div_le_one had).2 (by linarith)
  have hq0 : 0 ≤ c/(a-d) := (div_pos hc had).le
  have hP : τ.real {u | D a c u < d} ≤ c/(a-d) := by
    have h1 : τ {u | D a c u < d} ≤ τ (Iic (c/(a-d))) := by
      refine measure_mono_ae ?_
      filter_upwards [τ_ae_mem] with u hu
      intro (hD : D a c u < d)
      exact ((D_lt_iff h0 hda hu.1).1 hD).le
    rw [τ_Iic2 hq0 hq] at h1
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rwa [ENNReal.toReal_ofReal hq0] at this
  have h2 := mul_le_mul_of_nonneg_left hP hxd
  have e : (x - d) * (c/(a-d)) = c + (x - a) * (c/(a-d)) := by
    field_simp
    ring
  have := mul_le_of_le_one_right (by linarith : 0 ≤ x - a) hq
  linarith

lemma D_mean {a c : ℝ} (hc : 0 < c) (hca : c < a) :
    Integrable (D a c) τ ∧ ∫ u, D a c u ∂τ = a - c * (1 + Real.log (a/c)) := by
  have ha : 0 < a := hc.trans hca
  have hca1 : c/a < 1 := (div_lt_one ha).2 hca
  have hca0 : 0 < c/a := div_pos hc ha
  have hi : Integrable (D a c) τ := by
    refine Integrable.of_bound (D_meas a c).aestronglyMeasurable a ?_
    filter_upwards [τ_ae_mem] with u hu
    rw [Real.norm_of_nonneg (D_nonneg _ _ _)]
    exact (D_le hc hca hu).trans (by linarith)
  refine ⟨hi, ?_⟩
  have hI : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 → IntervalIntegrable (D a c) volume x y := by
    intro x y hx hxy hy
    have h1 : IntegrableOn (D a c) (Ioo 0 1) := hi
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hxy).2 (h1.mono_set (Ioo_subset_Ioo hx hy))
  unfold τ
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals (hI 0 (c/a) le_rfl hca0.le hca1.le)
      (hI (c/a) 1 hca0.le hca1.le le_rfl)]
  have z1 : ∫ u in (0:ℝ)..(c/a), D a c u = 0 := by
    rw [intervalIntegral.integral_of_le hca0.le]
    refine setIntegral_eq_zero_of_forall_eq_zero (fun u hu => ?_)
    exact (D_zero_iff ha hu.1).2 hu.2
  have z2 : ∫ u in (c/a)..1, D a c u = ∫ u in (c/a)..1, (a - c * u⁻¹) := by
    refine intervalIntegral.integral_congr (fun u hu => ?_)
    rw [uIcc_of_le hca1.le] at hu
    have hu0 : 0 < u := lt_of_lt_of_le hca0 hu.1
    have : c/u ≤ a := by
      rw [div_le_iff₀ hu0]
      have := hu.1
      rw [div_le_iff₀ ha] at this
      linarith
    unfold D
    rw [max_eq_right (by linarith), div_eq_mul_inv]
  have hinv : IntervalIntegrable (fun u : ℝ => c * u⁻¹) volume (c/a) 1 := by
    refine ContinuousOn.intervalIntegrable (continuousOn_const.mul
      (continuousOn_id.inv₀ (fun u hu => ?_)))
    rw [uIcc_of_le hca1.le] at hu
    exact (lt_of_lt_of_le hca0 hu.1).ne'
  rw [z1, z2, zero_add, intervalIntegral.integral_sub intervalIntegrable_const hinv,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_inv_of_pos hca0 one_pos, one_div_div, smul_eq_mul]
  field_simp
  ring

/-! ## Signals and ties -/

/-- Signal in (0,1): the public price `D u`, with total probability `ε`.  Signal 2: compete. -/
noncomputable def σm (ε : ℝ) : Measure ℝ :=
  ENNReal.ofReal ε • τ + ENNReal.ofReal (1-ε) • Measure.dirac 2

lemma σm_prob {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) : IsProbabilityMeasure (σm ε) := by
  constructor
  simp only [σm, Measure.add_apply, _root_.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add h0 (by linarith), add_sub_cancel, ENNReal.ofReal_one]

variable {k : ℕ}

lemma lint_mix (ε : ℝ) (m : Measure (Fin (k+1) → ℝ × Unit)) [SFinite m]
    (f : ℝ × (Fin (k+1) → ℝ × Unit) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ ω, f ω ∂((σm ε).prod m)
      = ENNReal.ofReal ε * ∫⁻ u, (∫⁻ x, f (u, x) ∂m) ∂τ
        + ENNReal.ofReal (1-ε) * ∫⁻ x, f (2, x) ∂m := by
  have : SFinite (σm ε) := by unfold σm; infer_instance
  rw [lintegral_prod _ hf.aemeasurable, σm, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, lintegral_dirac]
  rfl

variable {S : Type*} [MeasurableSpace S] (b : Fin (k+1) → S × (ℝ × Unit) → ℝ) (i : Fin (k+1))
  (ω : S × (Fin (k+1) → ℝ × Unit))

lemma tie_one (h : ∀ j, j ≠ i → b j (ω.1, ω.2 j) < b i (ω.1, ω.2 i)) : evenTie b i ω = 1 := by
  classical
  have e : Finset.univ.filter (fun i => ∀ j, b j (ω.1, ω.2 j) ≤ b i (ω.1, ω.2 i)) = {i} := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hl
      by_contra hne
      exact absurd (hl i) (not_le.2 (h l hne))
    · rintro rfl j
      rcases eq_or_ne j l with rfl | hj
      · exact le_rfl
      · exact (h j hj).le
  unfold evenTie; dsimp only
  rw [e, if_pos (Finset.mem_singleton_self i), Finset.card_singleton, Nat.cast_one, inv_one]

lemma tie_zero (h : ∃ j, b i (ω.1, ω.2 i) < b j (ω.1, ω.2 j)) : evenTie b i ω = 0 := by
  classical
  obtain ⟨j, hj⟩ := h
  unfold evenTie; dsimp only
  rw [if_neg]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_le]
  exact ⟨j, hj⟩

lemma tie_all (h : ∀ j, b j (ω.1, ω.2 j) = b i (ω.1, ω.2 i)) : evenTie b i ω = ((k:ℝ)+1)⁻¹ := by
  classical
  have e : Finset.univ.filter (fun i => ∀ j, b j (ω.1, ω.2 j) ≤ b i (ω.1, ω.2 i))
      = Finset.univ := by
    refine Finset.filter_true_of_mem (fun l _ j => ?_)
    rw [h j, h l]
  unfold evenTie; dsimp only
  rw [e, if_pos (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  push_cast; rfl

noncomputable def lbid (k : ℕ) (w : ℝ → ℝ) (a c : ℝ) (y : ℝ × (ℝ × Unit)) : ℝ :=
  if y.1 < 1 then D a c y.1 else B k w (cl y.2.1)

end Low

/-! ## The theorem -/

set_option maxHeartbeats 1000000 in
open Low in
/-- **B73e.**  Under `Floor k v` there is a no-regret common-signal play with equal tie splitting
which is not the usual equilibrium, and whose expected revenue is strictly smaller. -/
theorem low_price_equilibrium {k : ℕ} (hk : 1 ≤ k) {v : ℝ → ℝ} (hv : Floor k v) :
    ∃ (σ : Measure ℝ) (_ : IsProbabilityMeasure σ) (G : Play k ℝ Unit),
      (∀ i ω, G.q i ω = evenTie G.B i ω) ∧
      G.NoRegret σ ρ1 hk v ∧
      (∀ i, ∀ d : ℝ, 0 ≤ d → ∃ G' : Play k ℝ Unit, (∀ i ω, G'.q i ω = evenTie G'.B i ω) ∧
        (∀ y, G'.B i y = d) ∧ (∀ j, j ≠ i → G'.B j = G.B j) ∧ ∀ᵐ t ∂τ,
          ENNReal.ofReal (v t) * G'.W σ ρ1 i t + G.Pay σ ρ1 i t
            ≤ ENNReal.ofReal (v t) * G.W σ ρ1 i t + G'.Pay σ ρ1 i t) ∧
      (∀ i, 0 < μ σ ρ1 k {ω | G.b i ω ≠ beta v k (ω.2 i).1}) ∧
      (∫ ω, G.p ω ∂(μ σ ρ1 k)
        < ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun i => beta v k (ω.2 i).1)
            ∂(μ σ ρ1 k)) := by
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hk1 : (0:ℝ) < (k:ℝ)+1 := by positivity
  have z0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have z1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  set w : ℝ → ℝ := fun t => v (cl t) with hw
  have wc : Continuous w := hv.cont.comp_continuous cl_cont cl_mem
  have wv : ∀ t ∈ Icc (0:ℝ) 1, w t = v t := fun t ht => by simp only [hw, cl_eq ht]
  have wm : StrictMonoOn w (Icc 0 1) := fun x hx y hy hxy => by
    rw [wv x hx, wv y hy]; exact hv.mono hx hy hxy
  set a : ℝ := v 0 with haa
  have ha : 0 < a := hv.pos
  have wa : w 0 = a := wv 0 z0
  have w0 : 0 ≤ w 0 := by rw [wa]; exact ha.le
  have wge : ∀ t ∈ Icc (0:ℝ) 1, a ≤ w t := fun t ht => wa ▸ wm.monotoneOn z0 ht ht.1
  have w1 : 0 < w 1 := lt_of_lt_of_le ha (wge 1 z1)
  have betaB : ∀ t ∈ Ioc (0:ℝ) 1, beta v k t = B k w t := by
    intro t ht
    have htk : (0:ℝ) < t^k := pow_pos ht.1 _
    have e : F k w 0 t = (k:ℝ) * ∫ r in Ioo 0 t, r^(k-1) * v r := by
      unfold F
      rw [intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo,
        ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo (fun r hr => ?_)
      simp only [add_zero]
      rw [wv r ⟨hr.1.le, hr.2.le.trans ht.2⟩, mul_assoc]
    have h2 := B_mul (w := w) hk t
    rw [e] at h2
    unfold beta
    rw [div_mul_eq_mul_div, ← h2, mul_div_cancel_left₀ _ htk.ne']
  -- the constant c, then the mean m and the slack
  set c : ℝ := a * Real.exp (-(k:ℝ)) / 2 with hcdef
  have hc : 0 < c := by positivity
  have hca : c < a := by
    have : Real.exp (-(k:ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have := mul_le_mul_of_nonneg_left this ha.le
    rw [hcdef]; linarith
  have hlog : (k:ℝ) < Real.log (a/c) := by
    have e : a/c = 2 * Real.exp (k:ℝ) := by
      rw [hcdef, Real.exp_neg]
      have := ha.ne'
      have := (Real.exp_pos (k:ℝ)).ne'
      field_simp
    rw [e, Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp]
    have := Real.log_pos (one_lt_two : (1:ℝ) < 2)
    linarith
  set m : ℝ := a - c * (1 + Real.log (a/c)) with hm
  have hcm : c ≤ a - m := by
    have h2 := mul_nonneg hc.le (by linarith : 0 ≤ Real.log (a/c))
    rw [hm]; linarith
  have hma : m < a := by linarith
  set δ : ℝ := (a-m)/((k:ℝ)+1) - c with hδ
  have hδ0 : 0 < δ := by
    rw [hδ, sub_pos, lt_div_iff₀ hk1, hm]
    have := mul_lt_mul_of_pos_left hlog hc
    linarith
  obtain ⟨Di, Dm⟩ := D_mean hc hca
  rw [← hm] at Dm
  have m0 : 0 ≤ m := Dm ▸ integral_nonneg (fun u => D_nonneg a c u)
  -- losses of the competitive round
  have hFc := F_cont (k := k) wc 0
  set ut : ℝ → ℝ := fun t => w t * t^k - F k w 0 t with hut
  have utc : Continuous ut := (wc.mul (continuous_id.pow k)).sub hFc
  have best : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, w t * s^k - F k w 0 s ≤ ut t := by
    intro s hs t ht
    have h := best_le hk wc wm (a := 0) le_rfl hs ht
    simpa only [add_zero] using h
  have ut0 : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ ut t := fun t ht => by
    have h := best 0 z0 t ht
    rwa [F_zero, zero_pow (by omega : k ≠ 0), mul_zero, sub_zero] at h
  have L1 : ∃ η > 0, ∀ t ∈ Icc (0:ℝ) 1, δ*((k:ℝ)+1)/k ≤ w t - a → η ≤ ut t := by
    have Kc : IsCompact (Icc (0:ℝ) 1 ∩ {t | δ*((k:ℝ)+1)/k ≤ w t - a}) :=
      isCompact_Icc.inter_right (isClosed_le continuous_const (wc.sub continuous_const))
    obtain ⟨η, h0, h⟩ := Kc.exists_forall_le' (a := (0:ℝ)) utc.continuousOn (fun t ht => by
      obtain ⟨tI, hte⟩ := ht
      have hpos : 0 < δ*((k:ℝ)+1)/k := div_pos (mul_pos hδ0 hk1) hk0
      have t0 : (0:ℝ) ≠ t := by
        intro e
        change δ*((k:ℝ)+1)/k ≤ w t - a at hte
        rw [← e, wa] at hte
        linarith
      have h := best_lt hk wc wm (a := 0) le_rfl z0 tI t0
      simp only [add_zero] at h
      rw [F_zero, zero_pow (by omega : k ≠ 0), mul_zero, sub_zero] at h
      exact h)
    exact ⟨η, h0, fun t ht h' => h t ⟨ht, h'⟩⟩
  have diag : ∀ t ∈ Icc (0:ℝ) 1, w t - B k w t < (w t - m)/((k:ℝ)+1) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h, B_zero hk, sub_self, wa]
      exact div_pos (by linarith) hk1
    have h1 := hv.C t ⟨h, ht.2⟩
    rw [betaB t ⟨h, ht.2⟩, ← wv t ht] at h1
    refine lt_of_le_of_lt h1 ?_
    exact div_lt_div_of_pos_right (by linarith) hk1
  have L2 : ∃ η > 0, ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      (w t - m)/((k:ℝ)+1) ≤ w t - B k w s → η ≤ ut t - (w t * s^k - F k w 0 s) := by
    have Kc : IsCompact ((Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) ∩
        {p : ℝ × ℝ | (w p.2 - m)/((k:ℝ)+1) ≤ w p.2 - B k w p.1}) :=
      (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le
        (((wc.comp continuous_snd).sub continuous_const).div_const _)
        ((wc.comp continuous_snd).sub ((B_cont wc).comp continuous_fst)))
    have Lc : Continuous (fun p : ℝ × ℝ =>
        ut p.2 - (w p.2 * p.1^k - F k w 0 p.1)) :=
      (utc.comp continuous_snd).sub
        (((wc.comp continuous_snd).mul (continuous_fst.pow k)).sub (hFc.comp continuous_fst))
    obtain ⟨η, h0, h⟩ := Kc.exists_forall_le' (a := (0:ℝ)) Lc.continuousOn (fun p hp => by
      obtain ⟨⟨hs, ht⟩, he⟩ := hp
      have hne : p.1 ≠ p.2 := by
        intro e
        change (w p.2 - m)/((k:ℝ)+1) ≤ w p.2 - B k w p.1 at he
        rw [e] at he
        exact absurd (lt_of_le_of_lt he (diag p.2 ht)) (lt_irrefl _)
      have h := best_lt hk wc wm (a := 0) le_rfl hs ht hne
      simp only [add_zero] at h
      exact sub_pos.2 h)
    exact ⟨η, h0, fun s hs t ht h' => h (s, t) ⟨⟨hs, ht⟩, h'⟩⟩
  obtain ⟨η1, hη1, H1⟩ := L1
  obtain ⟨η2, hη2, H2⟩ := L2
  -- ε
  set ε : ℝ := min (1/2) (min (η1/(2 * w 1)) (η2/(2 * w 1))) with hε
  have h2w : (0:ℝ) < 2 * w 1 := by linarith
  have hε0 : 0 < ε := lt_min (by norm_num) (lt_min (div_pos hη1 h2w) (div_pos hη2 h2w))
  have hε1 : ε ≤ 1/2 := min_le_left _ _
  have hε' : 0 ≤ 1-ε := by linarith
  have small : ∀ η : ℝ, ε ≤ η/(2 * w 1) → ∀ x ≤ w 1, ∀ L, η ≤ L → 0 ≤ η → ε * x ≤ (1-ε) * L := by
    intro η h x hx L hL h0
    rw [le_div_iff₀ h2w] at h
    have h1 := mul_le_mul_of_nonneg_left hx hε0.le
    have h2 : η/2 ≤ (1-ε) * η := by
      have := mul_le_mul_of_nonneg_right (by linarith : (1:ℝ)/2 ≤ 1-ε) h0
      linarith
    have h3 := mul_le_mul_of_nonneg_left hL hε'
    linarith
  have e1 : ε ≤ η1/(2 * w 1) := le_trans (min_le_right _ _) (min_le_left _ _)
  have e2 : ε ≤ η2/(2 * w 1) := le_trans (min_le_right _ _) (min_le_right _ _)
  set U : ℝ → ℝ := fun t => (1-ε) * ut t + ε * ((w t - m)/((k:ℝ)+1)) with hU
  -- the deviation inequality
  have dev : ∀ t ∈ Ioo (0:ℝ) 1, ∀ d pu : ℝ, 0 ≤ d → d < w t → 0 ≤ pu →
      ((d < a ∧ pu = 0) ∨ (a ≤ d ∧ ∃ s ∈ Icc (0:ℝ) 1, B k w s ≤ d ∧ pu ≤ s^k)) →
      (w t - d) * ((1-ε) * pu + ε * τ.real {u | D a c u < d}) ≤ U t := by
    intro t ht d pu hd hdt pu0 hu
    have tI : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    have hwt := wge t tI
    have hwt1 : w t ≤ w 1 := wm.monotoneOn tI z1 ht.2.le
    set po := τ.real {u | D a c u < d} with hpo
    have po1 : po ≤ 1 := measureReal_le_one
    have hdw : 0 ≤ w t - d := by linarith
    have split : (w t - d) * ((1-ε) * pu + ε * po)
        = (1-ε) * ((w t - d) * pu) + ε * ((w t - d) * po) := by ring
    have hwm : 0 ≤ (w t - m)/((k:ℝ)+1) := div_nonneg (by linarith) hk1.le
    rw [split]
    simp only [hU]
    rcases hu with ⟨hda, hpu⟩ | ⟨had, s, hs, hb, hp⟩
    · have hg : (w t - d) * po ≤ c + (w t - a) := D_gain hc hca hd hda hwt
      rw [hpu, mul_zero, mul_zero, zero_add]
      have key : ε * ((w t - d) * po - (w t - m)/((k:ℝ)+1)) ≤ (1-ε) * ut t := by
        by_cases hK : δ*((k:ℝ)+1)/k ≤ w t - a
        · refine small η1 e1 _ ?_ _ (H1 t tI hK) hη1.le
          have := mul_le_of_le_one_right hdw po1
          linarith
        · push Not at hK
          refine (mul_nonpos_of_nonneg_of_nonpos hε0.le ?_).trans (mul_nonneg hε' (ut0 t tI))
          have h1 : (w t - a) * k < δ*((k:ℝ)+1) := (lt_div_iff₀ hk0).1 hK
          have h2 : c + (w t - a) ≤ (w t - m)/((k:ℝ)+1) := by
            rw [le_div_iff₀ hk1]
            have h3 : δ*((k:ℝ)+1) = (a-m) - c*((k:ℝ)+1) := by
              rw [hδ, sub_mul, div_mul_cancel₀ _ hk1.ne']
            nlinarith
          linarith
      linarith [key]
    · have h1 : (w t - d) * pu ≤ w t * s^k - F k w 0 s := by
        rw [← B_mul hk s]
        have := mul_le_mul (sub_le_sub_left hb (w t)) hp pu0 (by linarith : 0 ≤ w t - B k w s)
        linarith [this]
      have h2 : (w t - d) * po ≤ w t - d := mul_le_of_le_one_right hdw po1
      by_cases hK : (w t - m)/((k:ℝ)+1) ≤ w t - B k w s
      · have h3 := H2 s hs t tI hK
        have h4 : ε * ((w t - d) * po - (w t - m)/((k:ℝ)+1))
            ≤ (1-ε) * (ut t - (w t * s^k - F k w 0 s)) :=
          small η2 e2 _ (by linarith) _ h3 hη2.le
        have h5 := mul_le_mul_of_nonneg_left h1 hε'
        linarith
      · push Not at hK
        have h3 := mul_le_mul_of_nonneg_left (h1.trans (best s hs t tI)) hε'
        have h4 : ε * ((w t - d) * po) ≤ ε * ((w t - m)/((k:ℝ)+1)) :=
          mul_le_mul_of_nonneg_left (by linarith) hε0.le
        linarith
  -- the play
  have σp : IsProbabilityMeasure (σm ε) := σm_prob hε0.le (by linarith)
  have Bm : Measurable (lbid k w a c) := by
    unfold lbid
    exact Measurable.ite (measurableSet_lt measurable_fst measurable_const)
      ((D_meas a c).comp measurable_fst)
      ((B_cont wc).measurable.comp (cl_cont.measurable.comp (measurable_fst.comp measurable_snd)))
  have Bnn : ∀ y, 0 ≤ lbid k w a c y := fun y => by
    unfold lbid; split
    · exact D_nonneg _ _ _
    · exact B_nonneg hk wc wm w0 (cl_mem _)
  set G : Play k ℝ Unit := mkPlay (fun _ => lbid k w a c) (fun _ => Bm) (fun _ => Bnn) with hG
  have bidD : ∀ u ∈ Ioo (0:ℝ) 1, ∀ y, lbid k w a c (u, y) = D a c u := fun u hu y => by
    simp only [lbid, if_pos hu.2]
  have bidB : ∀ y : ℝ × Unit, y.1 ∈ Ioo (0:ℝ) 1 → lbid k w a c (2, y) = B k w y.1 := fun y hy => by
    simp only [lbid, show ¬ (2:ℝ) < 1 by norm_num, if_false, cl_eq ⟨hy.1.le, hy.2.le⟩]
  have Bge : ∀ x ∈ Ioo (0:ℝ) 1, a < B k w x := fun x hx => by
    have := B_strict hk wc wm z0 ⟨hx.1.le, hx.2.le⟩ hx.1
    rwa [B_zero hk, wa] at this
  have qm : ∀ (H : Play k ℝ Unit) (i : Fin (k+1)) (t : ℝ),
      Measurable (fun ω => ENNReal.ofReal (H.q i (upd i t ω))) := fun H i t =>
    ((H.hqm i).comp ((upd_meas i).comp (measurable_prodMk_left (x := t)))).ennreal_ofReal
  have WT : ∀ (H : Play k ℝ Unit) (i : Fin (k+1)) (t : ℝ), H.W (σm ε) ρ1 i t
      = ENNReal.ofReal ε * ∫⁻ u, (∫⁻ x, ENNReal.ofReal (H.q i (upd i t (u, x))) ∂(π ρ1 k)) ∂τ
        + ENNReal.ofReal (1-ε) * ∫⁻ x, ENNReal.ofReal (H.q i (upd i t (2, x))) ∂(π ρ1 k) :=
    fun H i t => lint_mix ε (π ρ1 k) _ (qm H i t)
  have PT : ∀ (H : Play k ℝ Unit) (i : Fin (k+1)) (t : ℝ), H.Pay (σm ε) ρ1 i t
      = ENNReal.ofReal ε * ∫⁻ u, (∫⁻ x, ENNReal.ofReal
          (H.q i (upd i t (u, x)) * H.b i (upd i t (u, x))) ∂(π ρ1 k)) ∂τ
        + ENNReal.ofReal (1-ε) * ∫⁻ x, ENNReal.ofReal
          (H.q i (upd i t (2, x)) * H.b i (upd i t (2, x))) ∂(π ρ1 k) :=
    fun H i t => lint_mix ε (π ρ1 k) _ ((((H.hqm i).mul (H.bm i)).comp ((upd_meas i).comp
      (measurable_prodMk_left (x := t)))).ennreal_ofReal)
  have follow : ∀ (i : Fin (k+1)), ∀ t ∈ Ioo (0:ℝ) 1, ∃ W P : ℝ, 0 ≤ W ∧ 0 ≤ P ∧
      G.W (σm ε) ρ1 i t = ENNReal.ofReal W ∧ G.Pay (σm ε) ρ1 i t = ENNReal.ofReal P ∧
      v t * W - P = U t := by
    intro i t ht
    have tI : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    have hBt := B_nonneg hk wc wm w0 tI
    have hself : ∀ (s : ℝ) (x : Fin (k+1) → ℝ × Unit),
        G.b i (upd i t (s, x)) = lbid k w a c (s, (t, ())) := fun s x => by
      show lbid k w a c (s, Function.update x i (t, (x i).2) i) = _
      rw [Function.update_self]
    have hoth : ∀ (s : ℝ) (x : Fin (k+1) → ℝ × Unit) j, j ≠ i →
        (upd i t (s, x)).2 j = x j := fun s x j hj => by
      simp [upd, Function.update_of_ne hj]
    -- public price
    have qD : ∀ u ∈ Ioo (0:ℝ) 1, ∀ x, G.q i (upd i t (u, x)) = ((k:ℝ)+1)⁻¹ := by
      intro u hu x
      refine tie_all _ i _ (fun j => ?_)
      show lbid k w a c (u, _) = lbid k w a c (u, _)
      rw [bidD u hu, bidD u hu]
    have ID : ∀ᵐ u ∂τ, ∫⁻ x, ENNReal.ofReal (G.q i (upd i t (u, x))) ∂(π ρ1 k)
        = ENNReal.ofReal (((k:ℝ)+1)⁻¹) := by
      filter_upwards [τ_ae_mem] with u hu
      simp only [qD u hu, lintegral_const, measure_univ, mul_one]
    have PD : ∀ᵐ u ∂τ, ∫⁻ x, ENNReal.ofReal
          (G.q i (upd i t (u, x)) * G.b i (upd i t (u, x))) ∂(π ρ1 k)
        = ENNReal.ofReal (((k:ℝ)+1)⁻¹ * D a c u) := by
      filter_upwards [τ_ae_mem] with u hu
      simp only [qD u hu, hself, bidD u hu, lintegral_const, measure_univ, mul_one]
    have ID' : ∫⁻ u, (∫⁻ x, ENNReal.ofReal (G.q i (upd i t (u, x))) ∂(π ρ1 k)) ∂τ
        = ENNReal.ofReal (((k:ℝ)+1)⁻¹) := by
      rw [lintegral_congr_ae ID, lintegral_const, measure_univ, mul_one]
    have PD' : ∫⁻ u, (∫⁻ x, ENNReal.ofReal
          (G.q i (upd i t (u, x)) * G.b i (upd i t (u, x))) ∂(π ρ1 k)) ∂τ
        = ENNReal.ofReal (((k:ℝ)+1)⁻¹ * m) := by
      rw [lintegral_congr_ae PD, ← ofReal_integral_eq_lintegral_ofReal (Di.const_mul _)
        (Eventually.of_forall (fun u => mul_nonneg (inv_nonneg.2 hk1.le) (D_nonneg _ _ _))),
        integral_const_mul, Dm]
    -- competitive round
    have qF : ∀ᵐ x ∂(π ρ1 k), G.q i (upd i t (2, x))
        = ({x : Fin (k+1) → ℝ × Unit | ∀ j, j ≠ i → (x j).1 ∈ Iic t}).indicator 1 x := by
      filter_upwards [ae_types t] with x hx
      have bj : ∀ j, j ≠ i → lbid k w a c (2, (upd i t (2, x)).2 j) = B k w (x j).1 :=
        fun j hj => by exact (congrArg (fun y => lbid k w a c (2, y)) (hoth 2 x j hj)).trans (bidB _ (hx j).1)
      have bi : lbid k w a c (2, (upd i t (2, x)).2 i) = B k w t := by
        show lbid k w a c (2, Function.update x i (t, (x i).2) i) = _
        rw [Function.update_self, bidB _ (show (t, (x i).2).1 ∈ Ioo (0:ℝ) 1 from ht)]
      have hjI : ∀ j, (x j).1 ∈ Icc (0:ℝ) 1 := fun j => ⟨(hx j).1.1.le, (hx j).1.2.le⟩
      by_cases hc' : ∀ j, j ≠ i → (x j).1 ∈ Iic t
      · rw [indicator_of_mem (show x ∈ {x : Fin (k+1) → ℝ × Unit |
          ∀ j, j ≠ i → (x j).1 ∈ Iic t} from hc'), Pi.one_apply]
        refine tie_one _ i _ (fun j hj => ?_)
        refine (bj j hj).trans_lt (lt_of_lt_of_eq ?_ bi.symm)
        exact B_strict hk wc wm (hjI j) tI (lt_of_le_of_ne (hc' j hj) (hx j).2)
      · rw [indicator_of_notMem (show x ∉ {x : Fin (k+1) → ℝ × Unit |
          ∀ j, j ≠ i → (x j).1 ∈ Iic t} from hc')]
        push Not at hc'
        obtain ⟨j, hj, hjt⟩ := hc'
        refine tie_zero _ i _ ⟨j, ?_⟩
        refine bi.trans_lt (lt_of_lt_of_eq ?_ (bj j hj).symm)
        exact B_strict hk wc wm tI (hjI j) (not_le.1 hjt)
    have IF : ∫⁻ x, ENNReal.ofReal (G.q i (upd i t (2, x))) ∂(π ρ1 k)
        = ENNReal.ofReal (t^k) := by
      have : ∀ᵐ x ∂(π ρ1 k), ENNReal.ofReal (G.q i (upd i t (2, x)))
          = ({x : Fin (k+1) → ℝ × Unit | ∀ j, j ≠ i → (x j).1 ∈ Iic t}).indicator 1 x := by
        filter_upwards [qF] with x hx
        rw [hx]
        by_cases hc' : x ∈ {x : Fin (k+1) → ℝ × Unit | ∀ j, j ≠ i → (x j).1 ∈ Iic t}
        · rw [indicator_of_mem hc', indicator_of_mem hc']; simp
        · rw [indicator_of_notMem hc', indicator_of_notMem hc']; simp
      rw [lintegral_congr_ae this, π_box i measurableSet_Iic, τ_Iic2 ht.1.le ht.2.le,
        ENNReal.ofReal_pow ht.1.le]
    have PF : ∫⁻ x, ENNReal.ofReal
          (G.q i (upd i t (2, x)) * G.b i (upd i t (2, x))) ∂(π ρ1 k)
        = ENNReal.ofReal (t^k * B k w t) := by
      simp only [hself, bidB (t, ()) ht]
      simp only [mul_comm _ (B k w t), ENNReal.ofReal_mul hBt]
      have hm2 : Measurable (fun x : Fin (k+1) → ℝ × Unit =>
          ENNReal.ofReal (G.q i (upd i t (2, x)))) :=
        (qm G i t).comp (measurable_prodMk_left (x := (2:ℝ)))
      rw [lintegral_const_mul _ hm2, IF]
    have htk : 0 ≤ t^k := pow_nonneg ht.1.le _
    have hki : 0 ≤ ((k:ℝ)+1)⁻¹ := inv_nonneg.2 hk1.le
    refine ⟨ε * ((k:ℝ)+1)⁻¹ + (1-ε) * t^k,
      ε * (((k:ℝ)+1)⁻¹ * m) + (1-ε) * (t^k * B k w t),
      add_nonneg (mul_nonneg hε0.le hki) (mul_nonneg hε' htk),
      add_nonneg (mul_nonneg hε0.le (mul_nonneg hki m0)) (mul_nonneg hε' (mul_nonneg htk hBt)),
      ?_, ?_, ?_⟩
    · rw [WT G, ID', IF, ← ENNReal.ofReal_mul hε0.le, ← ENNReal.ofReal_mul hε',
        ← ENNReal.ofReal_add (mul_nonneg hε0.le hki) (mul_nonneg hε' htk)]
    · rw [PT G, PD', PF, ← ENNReal.ofReal_mul hε0.le, ← ENNReal.ofReal_mul hε',
        ← ENNReal.ofReal_add (mul_nonneg hε0.le (mul_nonneg hki m0))
          (mul_nonneg hε' (mul_nonneg htk hBt))]
    · simp only [hU, hut]
      rw [← B_mul hk t, wv t tI]
      field_simp
      ring
  -- chance that all others bid below d
  have Hsplit : ∀ (i : Fin (k+1)) (d : ℝ), ∃ pu : ℝ, 0 ≤ pu ∧
      G.H (σm ε) ρ1 hk i d = (1-ε) * pu + ε * τ.real {u | D a c u < d} ∧
      ((d < a ∧ pu = 0) ∨ (a ≤ d ∧ ∃ s ∈ Icc (0:ℝ) 1, B k w s ≤ d ∧ pu ≤ s^k)) := by
    intro i d
    set E : ℝ → Set (Fin (k+1) → ℝ × Unit) := fun s => {x | G.M hk i (s, x) < d} with hE
    have Em : ∀ s, MeasurableSet (E s) := fun s =>
      measurableSet_lt ((G.Mm hk i).comp measurable_prodMk_left) measurable_const
    have ED : ∀ u ∈ Ioo (0:ℝ) 1, ∀ x, G.M hk i (u, x) = D a c u := by
      intro u hu x
      unfold Play.M
      have : ∀ j, G.b j (u, x) = D a c u := fun j => by
        show lbid k w a c (u, x j) = _
        exact bidD u hu _
      simp only [this]
      exact Finset.sup'_const _ _
    have eH : G.H (σm ε) ρ1 hk i d
        = (1-ε) * (π ρ1 k).real (E 2) + ε * τ.real {u | D a c u < d} := by
      have hs : MeasurableSet {ω : ℝ × (Fin (k+1) → ℝ × Unit) | G.M hk i ω < d} :=
        measurableSet_lt (G.Mm hk i) measurable_const
      have hDs : MeasurableSet {u | D a c u < d} :=
        measurableSet_lt (D_meas a c) measurable_const
      have h1 : μ (σm ε) ρ1 k {ω | G.M hk i ω < d}
          = ENNReal.ofReal ε * τ {u | D a c u < d} + ENNReal.ofReal (1-ε) * π ρ1 k (E 2) := by
        rw [← lintegral_indicator_one hs, μ, lint_mix ε (π ρ1 k) _ (measurable_one.indicator hs),
          ← lintegral_indicator_one hDs, ← lintegral_indicator_one (Em 2)]
        congr 1
        congr 1
        refine lintegral_congr_ae ?_
        filter_upwards [τ_ae_mem] with u hu
        by_cases h : D a c u < d
        · have : ∀ x, (u, x) ∈ {ω : ℝ × (Fin (k+1) → ℝ × Unit) | G.M hk i ω < d} := fun x => by
            show G.M hk i (u, x) < d
            rwa [ED u hu]
          rw [indicator_of_mem (show u ∈ {u | D a c u < d} from h)]
          simp only [indicator_of_mem (this _), Pi.one_apply, lintegral_const, measure_univ, mul_one]
        · have : ∀ x, (u, x) ∉ {ω : ℝ × (Fin (k+1) → ℝ × Unit) | G.M hk i ω < d} := fun x hx =>
            h (ED u hu x ▸ hx)
          rw [indicator_of_notMem (show u ∉ {u | D a c u < d} from h)]
          simp only [indicator_of_notMem (this _), lintegral_zero]
      unfold Play.H
      rw [Measure.real, h1, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (measure_ne_top _ _)) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hε0.le,
        ENNReal.toReal_ofReal hε', add_comm]
      rfl
    have others : ∀ (x : Fin (k+1) → ℝ × Unit), x ∈ E 2 → ∀ j, j ≠ i →
        lbid k w a c (2, x j) < d := fun x hx j hj =>
      lt_of_le_of_lt (Finset.le_sup' (fun j => G.b j (2, x))
        (Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩)) hx
    refine ⟨(π ρ1 k).real (E 2), measureReal_nonneg, eH, ?_⟩
    by_cases h0 : d < a
    · refine Or.inl ⟨h0, ?_⟩
      have : π ρ1 k (E 2) = 0 := by
        refine measure_eq_zero_iff_ae_notMem.2 ?_
        filter_upwards [ae_types 0] with x hx hc'
        obtain ⟨j, hj⟩ := Play.others_nonempty hk i
        have h1 := others x hc' j (Finset.mem_erase.1 hj).1
        rw [bidB _ (hx j).1] at h1
        linarith [Bge _ (hx j).1]
      rw [Measure.real, this, ENNReal.toReal_zero]
    refine Or.inr ⟨not_lt.1 h0, ?_⟩
    rcases lt_or_ge d (B k w 1) with h1 | h1
    swap
    · exact ⟨1, z1, h1, by rw [one_pow]; exact measureReal_le_one⟩
    have hiv : d ∈ Icc (B k w 0) (B k w 1) := by
      rw [B_zero hk, wa]; exact ⟨not_lt.1 h0, h1.le⟩
    obtain ⟨s, hs, hsd⟩ := intermediate_value_Icc zero_le_one (B_cont wc).continuousOn hiv
    refine ⟨s, hs, hsd.le, ?_⟩
    have h2 : π ρ1 k (E 2) ≤ π ρ1 k {x | ∀ j, j ≠ i → (x j).1 ∈ Iic s} := by
      refine measure_mono_ae ?_
      filter_upwards [ae_types 0] with x hx
      intro hc' j hj
      have h3 := others x hc' j hj
      rw [bidB _ (hx j).1, ← hsd] at h3
      exact ((B_strict hk wc wm).lt_iff_lt ⟨(hx j).1.1.le, (hx j).1.2.le⟩ hs).1 h3 |>.le
    rw [π_others ρ1 i measurableSet_Iic, τ_Iic2 hs.1 hs.2, ← ENNReal.ofReal_pow hs.1] at h2
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h2
    rwa [ENNReal.toReal_ofReal (pow_nonneg hs.1 _)] at this
  -- following is at least the public-price share
  have U0 : ∀ t ∈ Ioo (0:ℝ) 1, ε * ((w t - m)/((k:ℝ)+1)) ≤ U t := by
    intro t ht
    have := mul_nonneg hε' (ut0 t ⟨ht.1.le, ht.2.le⟩)
    simp only [hU]; linarith
  -- no regret
  have NR : G.NoRegret (σm ε) ρ1 hk v := by
    intro i
    filter_upwards [τ_ae_mem] with t ht d hd hdv
    have tI : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    obtain ⟨W, P, hW0, hP0, eW, eP, eU⟩ := follow i t ht
    obtain ⟨pu, pu0, eH, hu⟩ := Hsplit i d
    have hdw : d < w t := by rwa [wv t tI]
    have key := dev t ht d pu hd hdw pu0 hu
    rw [← eH, wv t tI, ← eU] at key
    have h0 : 0 ≤ (v t - d) * G.H (σm ε) ρ1 hk i d :=
      mul_nonneg (by linarith) measureReal_nonneg
    have hvt : 0 ≤ v t := by linarith
    rw [eW, eP, ← ENNReal.ofReal_add h0 hP0, ← ENNReal.ofReal_mul hvt]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  refine ⟨σm ε, σp, G, fun _ _ => rfl, NR, fun i d hd => ?_, fun i => ?_, ?_⟩
  · -- the deviation play
    set B' : Fin (k+1) → ℝ × (ℝ × Unit) → ℝ :=
      Function.update (fun _ => lbid k w a c) i (fun _ => d) with hB'
    have B'i : B' i = fun _ => d := Function.update_self _ _ _
    have B'j : ∀ j, j ≠ i → B' j = lbid k w a c := fun j hj => Function.update_of_ne hj _ _
    have B'm : ∀ j, Measurable (B' j) := fun j => by
      rcases eq_or_ne j i with rfl | hj
      · rw [B'i]; exact measurable_const
      · rw [B'j j hj]; exact Bm
    have B'0 : ∀ j y, 0 ≤ B' j y := fun j y => by
      rcases eq_or_ne j i with rfl | hj
      · rw [B'i]; exact hd
      · rw [B'j j hj]; exact Bnn y
    set G' : Play k ℝ Unit := mkPlay B' B'm B'0 with hG'
    have G'i : ∀ y, G'.B i y = d := fun y => congrFun B'i y
    refine ⟨G', fun _ _ => rfl, G'i, fun j hj => B'j j hj, ?_⟩
    filter_upwards [τ_ae_mem] with t ht
    have tI : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    obtain ⟨W, P, hW0, hP0, eW, eP, eU⟩ := follow i t ht
    have hvt : 0 < v t := wv t tI ▸ lt_of_lt_of_le ha (wge t tI)
    have P' : G'.Pay (σm ε) ρ1 i t = ENNReal.ofReal d * G'.W (σm ε) ρ1 i t :=
      (G.dev_bound (σm ε) ρ1 hk G' i d G'i (fun j hj => B'j j hj) t).2
    have W'fin : G'.W (σm ε) ρ1 i t ≠ ∞ := by
      refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
      refine (lintegral_mono (g := fun _ => 1) (fun ω => ?_)).trans (by simp)
      exact ENNReal.ofReal_le_one.2 (G'.q_le_one i _)
    set W' : ℝ := (G'.W (σm ε) ρ1 i t).toReal with hW'
    have eW' : G'.W (σm ε) ρ1 i t = ENNReal.ofReal W' := (ENNReal.ofReal_toReal W'fin).symm
    have W'0 : 0 ≤ W' := ENNReal.toReal_nonneg
    have main : (v t - d) * W' ≤ U t := by
      have UW : 0 ≤ U t := by
        refine le_trans (mul_nonneg hε0.le (div_nonneg ?_ hk1.le)) (U0 t ht)
        linarith [wge t tI]
      rcases le_or_gt (v t) d with hdv | hdv
      · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) W'0).trans UW
      have hoth : ∀ (s : ℝ) (x : Fin (k+1) → ℝ × Unit) j, j ≠ i →
          (upd i t (s, x)).2 j = x j := fun s x j hj => by
        simp [upd, Function.update_of_ne hj]
      rcases eq_or_lt_of_le hd with hd0 | hd0
      · -- bid 0: wins only a full tie at a public price 0
        have qF : ∀ᵐ x ∂(π ρ1 k), ENNReal.ofReal (G'.q i (upd i t (2, x))) = 0 := by
          filter_upwards [ae_types 0] with x hx
          obtain ⟨j, hj⟩ := Play.others_nonempty hk i
          have hji := (Finset.mem_erase.1 hj).1
          have : G'.q i (upd i t (2, x)) = 0 := by
            refine tie_zero _ i _ ⟨j, ?_⟩
            show B' i (2, (upd i t (2, x)).2 i) < B' j (2, (upd i t (2, x)).2 j)
            rw [B'i, B'j j hji, hoth 2 x j hji, bidB _ (hx j).1, ← hd0]
            exact ha.trans (Bge _ (hx j).1)
          rw [this, ENNReal.ofReal_zero]
        have hca0 : 0 < c/a := div_pos hc ha
        have hca1 : c/a ≤ 1 := (div_le_one ha).2 hca.le
        have qT : ∀ᵐ u ∂τ, ∫⁻ x, ENNReal.ofReal (G'.q i (upd i t (u, x))) ∂(π ρ1 k)
            ≤ (Iic (c/a)).indicator (fun _ => ENNReal.ofReal (((k:ℝ)+1)⁻¹)) u := by
          filter_upwards [τ_ae_mem] with u hu
          have e : ∀ x : Fin (k+1) → ℝ × Unit, ∀ j, j ≠ i →
              B' j (u, (upd i t (u, x)).2 j) = D a c u := fun x j hj => by
            rw [B'j j hj, bidD u hu]
          have ei : ∀ x : Fin (k+1) → ℝ × Unit, B' i (u, (upd i t (u, x)).2 i) = 0 := fun x => by
            rw [B'i]; exact hd0.symm
          by_cases h : u ≤ c/a
          · have hD : D a c u = 0 := (D_zero_iff ha hu.1).2 h
            have : ∀ x, G'.q i (upd i t (u, x)) = ((k:ℝ)+1)⁻¹ := fun x => by
              refine tie_all _ i _ (fun j => ?_)
              rcases eq_or_ne j i with rfl | hj
              · rfl
              show B' j (u, (upd i t (u, x)).2 j) = B' i (u, (upd i t (u, x)).2 i)
              rw [e x j hj, ei, hD]
            rw [indicator_of_mem (show u ∈ Iic (c/a) from h)]
            simp only [this, lintegral_const, measure_univ, mul_one, le_refl]
          · have hD : 0 < D a c u := lt_of_le_of_ne (D_nonneg _ _ _)
              (fun e0 => h ((D_zero_iff ha hu.1).1 e0.symm))
            have : ∀ x, G'.q i (upd i t (u, x)) = 0 := fun x => by
              obtain ⟨j, hj⟩ := Play.others_nonempty hk i
              have hji := (Finset.mem_erase.1 hj).1
              refine tie_zero _ i _ ⟨j, ?_⟩
              show B' i (u, (upd i t (u, x)).2 i) < B' j (u, (upd i t (u, x)).2 j)
              rw [e x j hji, ei]; exact hD
            simp only [this, ENNReal.ofReal_zero, lintegral_zero]
            exact zero_le
        have h1 : G'.W (σm ε) ρ1 i t ≤ ENNReal.ofReal (ε * (((k:ℝ)+1)⁻¹ * (c/a))) := by
          rw [WT G', lintegral_congr_ae qF, lintegral_zero, mul_zero, add_zero,
            ENNReal.ofReal_mul hε0.le]
          refine mul_le_mul_right ((lintegral_mono_ae qT).trans_eq ?_) _
          rw [lintegral_indicator_const measurableSet_Iic, τ_Iic2 hca0.le hca1,
            ← ENNReal.ofReal_mul (inv_nonneg.2 hk1.le)]
        have h2 : W' ≤ ε * (((k:ℝ)+1)⁻¹ * (c/a)) := by
          have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
          rwa [ENNReal.toReal_ofReal (mul_nonneg hε0.le
            (mul_nonneg (inv_nonneg.2 hk1.le) hca0.le))] at this
        rw [← hd0, sub_zero]
        refine (mul_le_mul_of_nonneg_left h2 hvt.le).trans (le_trans ?_ (U0 t ht))
        have h3 : v t * (c/a) ≤ w t - m := by
          rw [wv t tI]
          have hva : a ≤ v t := wv t tI ▸ wge t tI
          have h4 := mul_le_of_le_one_right (by linarith : 0 ≤ v t - a) hca1
          have h5 : a * (c/a) = c := by field_simp
          nlinarith
        have e : v t * (ε * (((k:ℝ)+1)⁻¹ * (c/a))) = ε * ((v t * (c/a)) / ((k:ℝ)+1)) := by ring
        rw [e]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h3 hk1.le) hε0.le
      · -- positive bid: ties have probability zero
        have h1 : G'.W (σm ε) ρ1 i t ≤ ENNReal.ofReal (G.H (σm ε) ρ1 hk i d) := by
          have hs : MeasurableSet {ω : ℝ × (Fin (k+1) → ℝ × Unit) | G.M hk i ω < d} :=
            measurableSet_lt (G.Mm hk i) measurable_const
          have lose : ∀ (s : ℝ) (x : Fin (k+1) → ℝ × Unit), (∀ j : Fin (k+1),
              lbid k w a c (s, x j) ≠ d) → ENNReal.ofReal (G'.q i (upd i t (s, x)))
                ≤ ({ω : ℝ × (Fin (k+1) → ℝ × Unit) | G.M hk i ω < d}).indicator 1 (s, x) := by
            intro s x hx
            by_cases hc' : G.M hk i (s, x) < d
            · rw [indicator_of_mem (show (s, x) ∈ {ω : ℝ × (Fin (k+1) → ℝ × Unit) |
                G.M hk i ω < d} from hc'), Pi.one_apply]
              exact ENNReal.ofReal_le_one.2 (G'.q_le_one i _)
            have : G'.q i (upd i t (s, x)) = 0 := by
              obtain ⟨j, hj, hjm⟩ := Finset.exists_mem_eq_sup' (Play.others_nonempty hk i)
                (fun j => G.b j (s, x))
              have hji := (Finset.mem_erase.1 hj).1
              have h1 : d ≤ lbid k w a c (s, x j) := by
                have := not_lt.1 hc'
                unfold Play.M at this
                rwa [hjm] at this
              refine tie_zero _ i _ ⟨j, ?_⟩
              show B' i (s, (upd i t (s, x)).2 i) < B' j (s, (upd i t (s, x)).2 j)
              rw [B'i, B'j j hji, hoth s x j hji]
              exact lt_of_le_of_ne h1 (hx j).symm
            rw [this, ENNReal.ofReal_zero]; exact zero_le
          have neF : ∀ᵐ x ∂(π ρ1 k), ∀ j : Fin (k+1), lbid k w a c (2, x j) ≠ d := by
            rw [ae_all_iff]; intro j
            have hsub : ({y : ℝ | lbid k w a c (2, (y, ())) = d} ∩ Ioo 0 1).Subsingleton := by
              rintro x ⟨hx1, hxI⟩ y ⟨hy1, hyI⟩
              change lbid k w a c (2, (x, ())) = d at hx1
              change lbid k w a c (2, (y, ())) = d at hy1
              rw [bidB (x, ()) hxI] at hx1
              rw [bidB (y, ()) hyI, ← hx1] at hy1
              exact ((B_strict hk wc wm).injOn ⟨hyI.1.le, hyI.2.le⟩ ⟨hxI.1.le, hxI.2.le⟩ hy1).symm
            filter_upwards [ae_not_sub j hsub] with x hx using hx
          have neD : ∀ᵐ u ∂τ, D a c u ≠ d := by
            have hsub := D_fiber a c hc hd0
            have h0 : τ {u | D a c u = d} = 0 := by
              unfold τ
              rw [Measure.restrict_apply' measurableSet_Ioo]
              exact hsub.measure_zero volume
            exact measure_eq_zero_iff_ae_notMem.1 h0
          have qT : ∀ᵐ u ∂τ, ∫⁻ x, ENNReal.ofReal (G'.q i (upd i t (u, x))) ∂(π ρ1 k)
              ≤ ∫⁻ x, ({ω : ℝ × (Fin (k+1) → ℝ × Unit) | G.M hk i ω < d}).indicator 1 (u, x)
                  ∂(π ρ1 k) := by
            filter_upwards [τ_ae_mem, neD] with u hu hne
            exact lintegral_mono (fun x => lose u x (fun j => by rw [bidD u hu]; exact hne))
          have qF : ∀ᵐ x ∂(π ρ1 k), ENNReal.ofReal (G'.q i (upd i t (2, x)))
              ≤ ({ω : ℝ × (Fin (k+1) → ℝ × Unit) | G.M hk i ω < d}).indicator 1 (2, x) := by
            filter_upwards [neF] with x hx using lose 2 x hx
          unfold Play.H
          rw [ofReal_measureReal, ← lintegral_indicator_one hs, μ,
            lint_mix ε (π ρ1 k) _ (measurable_one.indicator hs), WT G']
          exact add_le_add (mul_le_mul_right (lintegral_mono_ae qT) _)
            (mul_le_mul_right (lintegral_mono_ae qF) _)
        have h2 : W' ≤ G.H (σm ε) ρ1 hk i d := by
          have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
          have h0 : 0 ≤ G.H (σm ε) ρ1 hk i d := measureReal_nonneg
          rwa [ENNReal.toReal_ofReal h0] at this
        obtain ⟨pu, pu0, eH, hu⟩ := Hsplit i d
        have hdw : d < w t := by rwa [wv t tI]
        have key := dev t ht d pu hd hdw pu0 hu
        rw [← eH, wv t tI] at key
        exact (mul_le_mul_of_nonneg_left h2 (by linarith)).trans key
    rw [P', eW', eW, eP, ← ENNReal.ofReal_mul hvt.le, ← ENNReal.ofReal_mul hd,
      ← ENNReal.ofReal_mul hvt.le, ← ENNReal.ofReal_add (mul_nonneg hvt.le W'0) hP0,
      ← ENNReal.ofReal_add (mul_nonneg hvt.le hW0) (mul_nonneg hd W'0)]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith
  · -- not beta: at a public price everybody bids below `v 0`
    have hs : Ioo (0:ℝ) 1 ×ˢ (Function.eval i ⁻¹' (Ioo (0:ℝ) 1 ×ˢ (univ : Set Unit)))
        ⊆ {ω : ℝ × (Fin (k+1) → ℝ × Unit) | G.b i ω ≠ beta v k (ω.2 i).1} := by
      rintro ⟨u, x⟩ ⟨hu, hx⟩
      have hxI : (x i).1 ∈ Ioo (0:ℝ) 1 := hx.1
      show lbid k w a c (u, x i) ≠ beta v k (x i).1
      rw [bidD u hu, betaB _ ⟨hxI.1, hxI.2.le⟩]
      have h1 := D_le hc hca hu
      have h2 := Bge _ hxI
      exact ne_of_lt (by linarith)
    refine lt_of_lt_of_le ?_ (measure_mono hs)
    have h1 : σm ε (Ioo 0 1) ≠ 0 := by
      have : τ (Ioo (0:ℝ) 1) = 1 := by
        unfold τ
        rw [Measure.restrict_apply_self, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]
      have h2 : ENNReal.ofReal ε ≤ σm ε (Ioo 0 1) := by
        unfold σm
        rw [Measure.add_apply, _root_.smul_apply, this, smul_eq_mul, mul_one]
        exact le_self_add
      exact (lt_of_lt_of_le (ENNReal.ofReal_pos.2 hε0) h2).ne'
    have h3 : π ρ1 k (Function.eval i ⁻¹' (Ioo (0:ℝ) 1 ×ˢ (univ : Set Unit))) = 1 := by
      rw [π, (measurePreserving_eval (fun _ : Fin (k+1) => ν ρ1) i).measure_preimage
        (measurableSet_Ioo.prod MeasurableSet.univ).nullMeasurableSet, ν, Measure.prod_prod,
        measure_univ, mul_one]
      unfold τ
      rw [Measure.restrict_apply_self, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]
    rw [μ, Measure.prod_prod, h3, mul_one]
    exact pos_iff_ne_zero.2 h1
  · -- revenue
    set R : (Fin (k+1) → ℝ × Unit) → ℝ := fun x =>
      Finset.univ.sup' Finset.univ_nonempty (fun i => B k w (cl (x i).1)) with hR
    have Rm : Measurable R := by
      have := Finset.measurable_sup' (s := Finset.univ) Finset.univ_nonempty
        (f := fun (i : Fin (k+1)) (x : Fin (k+1) → ℝ × Unit) => B k w (cl (x i).1))
        (fun i _ => (B_cont wc).measurable.comp (cl_cont.measurable.comp
          (measurable_fst.comp (measurable_pi_apply i))))
      simp only [hR]; convert this using 1; funext x; rw [Finset.sup'_apply]
    have R0 : ∀ x, 0 ≤ R x := fun x =>
      (B_nonneg hk wc wm w0 (cl_mem (x 0).1)).trans
        (Finset.le_sup' (fun i => B k w (cl (x i).1)) (Finset.mem_univ 0))
    have R1 : ∀ x, R x ≤ B k w 1 := fun x => Finset.sup'_le _ _ (fun i _ =>
      (B_strict hk wc wm).monotoneOn (cl_mem _) z1 (cl_mem _).2)
    have Ri : Integrable R (π ρ1 k) := by
      refine Integrable.of_bound Rm.aestronglyMeasurable (B k w 1)
        (Eventually.of_forall (fun x => ?_))
      rw [Real.norm_of_nonneg (R0 x)]; exact R1 x
    have Ra : a ≤ ∫ x, R x ∂(π ρ1 k) := by
      have h : ∀ᵐ x ∂(π ρ1 k), a ≤ R x := by
        filter_upwards [ae_types 0] with x hx
        refine le_trans ?_ (Finset.le_sup' (fun i => B k w (cl (x i).1)) (Finset.mem_univ 0))
        rw [cl_eq ⟨(hx 0).1.1.le, (hx 0).1.2.le⟩]
        exact (Bge _ (hx 0).1).le
      have := integral_mono_ae (integrable_const a) Ri h
      simpa using this
    set ξ := ∫ x, R x ∂(π ρ1 k) with hξ
    have toL : ∀ f : ℝ × (Fin (k+1) → ℝ × Unit) → ℝ, Measurable f → (∀ ω, 0 ≤ f ω) →
        ∀ x : ℝ, 0 ≤ x → ∫⁻ ω, ENNReal.ofReal (f ω) ∂(μ (σm ε) ρ1 k) = ENNReal.ofReal x →
        ∫ ω, f ω ∂(μ (σm ε) ρ1 k) = x := by
      intro f hf h0 x hx h
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall h0) hf.aestronglyMeasurable, h,
        ENNReal.toReal_ofReal hx]
    have IR : ∫⁻ x, ENNReal.ofReal (R x) ∂(π ρ1 k) = ENNReal.ofReal ξ :=
      (ofReal_integral_eq_lintegral_ofReal Ri (Eventually.of_forall R0)).symm
    have ξ0 : 0 ≤ ξ := ha.le.trans Ra
    have E1' : ∫ ω, G.p ω ∂(μ (σm ε) ρ1 k) = ε * m + (1-ε) * ξ := by
      refine toL _ G.pm G.p0 _ (add_nonneg (mul_nonneg hε0.le m0) (mul_nonneg hε' ξ0)) ?_
      rw [μ, lint_mix ε (π ρ1 k) _ G.pm.ennreal_ofReal]
      have h1 : ∀ᵐ u ∂τ, ∫⁻ x, ENNReal.ofReal (G.p (u, x)) ∂(π ρ1 k)
          = ENNReal.ofReal (D a c u) := by
        filter_upwards [τ_ae_mem] with u hu
        have : ∀ x, G.p (u, x) = D a c u := fun x => by
          unfold Play.p
          have : ∀ j, G.b j (u, x) = D a c u := fun j => by
            show lbid k w a c (u, x j) = _
            exact bidD u hu _
          simp only [this]
          exact Finset.sup'_const _ _
        simp only [this, lintegral_const, measure_univ, mul_one]
      have h2 : ∀ᵐ x ∂(π ρ1 k), ENNReal.ofReal (G.p (2, x)) = ENNReal.ofReal (R x) := by
        filter_upwards [ae_types 0] with x hx
        congr 1
        unfold Play.p
        refine Finset.sup'_congr _ rfl (fun j _ => ?_)
        show lbid k w a c (2, x j) = B k w (cl (x j).1)
        rw [bidB _ (hx j).1, cl_eq ⟨(hx j).1.1.le, (hx j).1.2.le⟩]
      rw [lintegral_congr_ae h1, ← ofReal_integral_eq_lintegral_ofReal Di
        (Eventually.of_forall (fun u => D_nonneg a c u)), Dm, lintegral_congr_ae h2, IR,
        ← ENNReal.ofReal_mul hε0.le, ← ENNReal.ofReal_mul hε',
        ← ENNReal.ofReal_add (mul_nonneg hε0.le m0) (mul_nonneg hε' ξ0)]
    have E2 : ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun i => beta v k (ω.2 i).1)
        ∂(μ (σm ε) ρ1 k) = ξ := by
      have hae : ∀ᵐ ω ∂(μ (σm ε) ρ1 k),
          Finset.univ.sup' Finset.univ_nonempty (fun i => beta v k (ω.2 i).1) = R ω.2 := by
        filter_upwards [types_ae_μ (k := k) (σm ε) ρ1] with ω h
        refine Finset.sup'_congr _ rfl (fun j _ => ?_)
        rw [betaB _ ⟨(h j).1, (h j).2.le⟩, cl_eq ⟨(h j).1.le, (h j).2.le⟩]
      rw [integral_congr_ae hae]
      refine toL (fun ω => R ω.2) (Rm.comp measurable_snd) (fun ω => R0 _) _ ξ0 ?_
      have Rm' : Measurable (fun ω : ℝ × (Fin (k+1) → ℝ × Unit) => ENNReal.ofReal (R ω.2)) :=
        (Rm.comp measurable_snd).ennreal_ofReal
      rw [μ, lint_mix ε (π ρ1 k) _ Rm']
      simp only [IR, lintegral_const, measure_univ, mul_one]
      rw [← add_mul, ← ENNReal.ofReal_add hε0.le hε', add_sub_cancel, ENNReal.ofReal_one, one_mul]
    rw [E1', E2]
    have := mul_lt_mul_of_pos_left (lt_of_lt_of_le hma Ra) hε0
    linarith

/-! ## Uniform values -/

/-- Uniform values on [a,b] with `0 < a < b` satisfy `Floor` (with equality in (C)). -/
lemma floor_uniform {k : ℕ} (hk : 1 ≤ k) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Floor k (fun t => a + (b-a) * t) := by
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hk1 : (0:ℝ) < (k:ℝ)+1 := by positivity
  refine ⟨(by fun_prop : Continuous fun t : ℝ => a + (b-a) * t).continuousOn,
    fun x _ y _ h => by
      have := mul_lt_mul_of_pos_left h (sub_pos.2 hab)
      linarith,
    by simpa using ha, fun t ht => le_of_eq ?_⟩
  have htk := pow_ne_zero k ht.1.ne'
  have e : ∫ r in Ioo 0 t, r^(k-1) * (a + (b-a) * r)
      = a * (t^k / k) + (b-a) * (t^(k+1) / (k+1)) := by
    have e1 : ∀ r : ℝ, r^(k-1) * (a + (b-a) * r) = a * r^(k-1) + (b-a) * r^k := by
      intro r
      have : r^k = r^(k-1) * r := by rw [← pow_succ, Nat.sub_add_cancel hk]
      rw [this]; ring
    simp only [e1]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1.le,
      intervalIntegral.integral_add ((by fun_prop : Continuous fun r : ℝ => a * r^(k-1)).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun r : ℝ => (b-a) * r^k).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow,
      integral_pow, Nat.sub_add_cancel hk, zero_pow (by omega : k ≠ 0),
      zero_pow (Nat.succ_ne_zero k), sub_zero, sub_zero]
    have : ((k - 1 : ℕ):ℝ) + 1 = k := by exact_mod_cast Nat.sub_add_cancel hk
    rw [this]
  unfold beta
  rw [e, pow_succ]
  have := hk0.ne'
  have := hk1.ne'
  have := ht.1.ne'
  field_simp
  ring

/-- Uniform values on [0,b]: admissible for `bids_eq_beta`. -/
lemma value_uniform0 {b : ℝ} (hb : 0 < b) : Value (fun t => b * t) := by
  have c : Continuous (fun t : ℝ => b * t) := by fun_prop
  refine ⟨c.measurable, fun t ht => mul_pos hb ht.1, fun x hx y hy _ => ?_,
    (c.integrableOn_Icc (a := (0:ℝ)) (b := 1)).mono_set Ioo_subset_Icc_self⟩
  simp only [mul_div_assoc, div_self hx.1.ne', div_self hy.1.ne', le_refl]

open Sharp in
/-- **Corollary.**  Values uniform on [a,b], `0 ≤ a < b`, `N = k+1 ≥ 2`: every no-regret
common-signal play with equal tie splitting is the usual equilibrium if and only if `a = 0`. -/
theorem uniform_unique_iff {k : ℕ} (hk : 1 ≤ k) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    (∀ (S R : Type) [MeasurableSpace S] [MeasurableSpace R] (σ : Measure S) (ρ : Measure R)
        [IsProbabilityMeasure σ] [IsProbabilityMeasure ρ] (G : Play k S R),
        (∀ i ω, G.q i ω = evenTie G.B i ω) → G.NoRegret σ ρ hk (fun t => a + (b-a) * t) →
        ∀ i, ∀ᵐ ω ∂(μ σ ρ k), G.b i ω = beta (fun t => a + (b-a) * t) k (ω.2 i).1) ↔ a = 0 := by
  constructor
  · intro h
    by_contra hc
    have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm hc)
    obtain ⟨σ, hσ, G, hq, hR, -, hne, -⟩ := low_price_equilibrium hk (floor_uniform hk ha' hab)
    have h1 := h ℝ Unit σ ρ1 G hq hR 0
    rw [ae_iff] at h1
    exact (hne 0).ne' h1
  · rintro rfl S R _ _ σ ρ _ _ G _ hR
    have e : (fun t : ℝ => 0 + (b-0) * t) = fun t => b * t := by
      funext t; rw [zero_add, sub_zero]
    rw [e] at hR ⊢
    exact bids_eq_beta G σ ρ hk (value_uniform0 hab) hR

open Sharp in
/-- The same with the usual regret condition against every fixed bid with its own equal tie split. -/
theorem uniform_unique_iff_usual {k : ℕ} (hk : 1 ≤ k) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    (∀ (S R : Type) [MeasurableSpace S] [MeasurableSpace R] (σ : Measure S) (ρ : Measure R)
        [IsProbabilityMeasure σ] [IsProbabilityMeasure ρ] (G : Play k S R),
        (∀ i ω, G.q i ω = evenTie G.B i ω) →
        (∀ i, ∀ d : ℝ, 0 ≤ d → ∃ G' : Play k S R, (∀ i ω, G'.q i ω = evenTie G'.B i ω) ∧
          (∀ y, G'.B i y = d) ∧ (∀ j, j ≠ i → G'.B j = G.B j) ∧ ∀ᵐ t ∂τ,
            ENNReal.ofReal (a + (b-a) * t) * G'.W σ ρ i t + G.Pay σ ρ i t
              ≤ ENNReal.ofReal (a + (b-a) * t) * G.W σ ρ i t + G'.Pay σ ρ i t) →
        ∀ i, ∀ᵐ ω ∂(μ σ ρ k), G.b i ω = beta (fun t => a + (b-a) * t) k (ω.2 i).1) ↔ a = 0 := by
  constructor
  · intro h
    by_contra hc
    have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm hc)
    obtain ⟨σ, hσ, G, hq, -, hdev, hne, -⟩ := low_price_equilibrium hk (floor_uniform hk ha' hab)
    have h1 := h ℝ Unit σ ρ1 G hq hdev 0
    rw [ae_iff] at h1
    exact (hne 0).ne' h1
  · rintro rfl S R _ _ σ ρ _ _ G _ hdev
    have e : (fun t : ℝ => 0 + (b-0) * t) = fun t => b * t := by
      funext t; rw [zero_add, sub_zero]
    have e' : ∀ t : ℝ, 0 + (b-0) * t = b * t := fun t => congrFun e t
    simp only [e'] at hdev
    rw [e]
    refine bids_eq_beta_of_deviations G σ ρ hk (value_uniform0 hab) (fun i d hd => ?_)
    obtain ⟨G', -, h1, h2, h3⟩ := hdev i d hd
    exact ⟨G', h1, h2, h3⟩

#print axioms low_price_equilibrium
#print axioms Low.C_iff
#print axioms floor_uniform
#print axioms uniform_unique_iff
#print axioms uniform_unique_iff_usual

end B73
