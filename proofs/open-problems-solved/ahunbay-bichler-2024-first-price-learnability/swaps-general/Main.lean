import Mathlib

/-!
# no-regret common-signal play in a first-price auction is the usual equilibrium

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

/-- The two inequalities, for a pair `s < t`. -/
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

/-- The equality case of (K) at signal `s` and level `z`: what `E1_facts` of the uniqueness file gives from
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

/-- Common-signal play with no regret value by value in a first-price auction with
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


/-! ## The usual equilibrium as a play  -/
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


/-! # no swap regret, `(v t - a) / t` nondecreasing -/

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

/-- The weakest form of "no swap regret" used here: fixed bids, and the upward swaps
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

/-! ### The price floor  -/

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

/-- `(v t - a)/t` nondecreasing with `v > a ≥ 0` on `(0,1)`: a play with no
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
  · -- the fixed-bid condition of `B73`, for all `d` at once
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

/-- For no swap regret. -/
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

/-! ## log-concave values and the weights  -/

section Weights
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace B77D

/-- Equilibrium bid with `k` rivals (the same formula as `B73.beta`). -/
def bet (v : ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ := k / t^k * ∫ r in Ioo 0 t, r^(k-1) * v r

/-- Values: `v` the (right continuous) quantile function of an atomless law with finite mean,
`a = v(0+)`, strictly increasing. -/
structure JC (v : ℝ → ℝ) (a : ℝ) : Prop where
  a0 : 0 ≤ a
  meas : Measurable v
  rc : ∀ t ∈ Ioo (0:ℝ) 1, ContinuousWithinAt v (Ici t) t
  mono : StrictMonoOn v (Ioo 0 1)
  lim : Tendsto v (𝓝[>] 0) (𝓝 a)
  int : IntegrableOn v (Ioo 0 1)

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

end JC
end B77D
end
end Weights


section AnalyticD
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace B77D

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
lemma bet_le_low (hz : a < z) : ∃ u ∈ Ioo (0:ℝ) 1, bet v k u ≤ z := by
  have e1 : ∀ᶠ s in 𝓝[>] (0:ℝ), v s < z := hv.lim.eventually (gt_mem_nhds hz)
  have e2 : ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhdsGT one_pos
  obtain ⟨u, h1, h2⟩ := (e1.and e2).exists
  exact ⟨u, h2, (hv.bet_lt hk h2).le.trans h1.le⟩

variable {t : ℝ}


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

end JC
end B77D
end
end AnalyticD


/-! ## condition (K) and the weights `G_z(t) = (v t - z)/min(t, tau_z)` -/
section WeightsD
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace B77D

/-- **Condition (K)**: `v - beta/k` is nondecreasing, `k = N - 1`. -/
def CondK (v : ℝ → ℝ) (k : ℕ) : Prop := MonotoneOn (fun t => v t - bet v k t / k) (Ioo 0 1)

namespace JC
variable {v : ℝ → ℝ} {a : ℝ} (hv : JC v a) {k : ℕ} (hk : 1 ≤ k)

/-- `tau_z = beta^{-1}(z)`, equal to `1` above `beta 1`. -/
def tau (v : ℝ → ℝ) (k : ℕ) (z : ℝ) : ℝ := sSup {s | s ∈ Ioc (0:ℝ) 1 ∧ bet v k s ≤ z}
def rs (v : ℝ → ℝ) (k : ℕ) (z t : ℝ) : ℝ := min t (tau v k z)
def gz (v : ℝ → ℝ) (k : ℕ) (z t : ℝ) : ℝ := (v t - z) / rs v k z t
def gam (v : ℝ → ℝ) (k : ℕ) (z t : ℝ) : ℝ :=
  if z < bet v k t then (v t - z) / ((v (rs v k z t) - z) * rs v k z t) else 0
def rho (v : ℝ → ℝ) (k : ℕ) (z t : ℝ) : ℝ := k / rs v k z t + gam v k z t

include hv hk

lemma bet_smono : StrictMonoOn (bet v k) (Ioc 0 1) := by
  intro x hx y hy xy
  have xI : x ∈ Ioo (0:ℝ) 1 := ⟨hx.1, xy.trans_le hy.2⟩
  rcases hy.2.eq_or_lt with e | h'
  · rw [e]; exact hv.bet_lt_one hk xI
  · exact hv.bet_mono hk xI ⟨hy.1, h'⟩ xy

lemma a_lt_B : a < bet v k 1 := by
  have h2 : (1/2 : ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  exact (hv.a_le_bet hk h2).trans_lt (hv.bet_lt_one hk h2)

lemma bet_a {s : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) : a < bet v k s := by
  have h2 : s/2 ∈ Ioo (0:ℝ) 1 := ⟨half_pos hs.1, by have := hs.2; have := hs.1; linarith⟩
  exact (hv.a_le_bet hk h2).trans_lt
    (hv.bet_smono hk ⟨h2.1, h2.2.le⟩ hs (half_lt_self hs.1))

lemma tau_spec {z : ℝ} (az : a < z) :
    tau v k z ∈ Ioc (0:ℝ) 1 ∧ (∀ s ∈ Ioc (0:ℝ) 1, (s ≤ tau v k z ↔ bet v k s ≤ z)) := by
  by_cases Bz : bet v k 1 ≤ z
  · have e : tau v k z = 1 := by
      refine le_antisymm (Real.sSup_le (fun s hs => hs.1.2) zero_le_one) ?_
      exact le_csSup ⟨1, fun s hs => hs.1.2⟩ ⟨⟨one_pos, le_rfl⟩, Bz⟩
    rw [e]
    refine ⟨⟨one_pos, le_rfl⟩, fun s hs => iff_of_true hs.2 ?_⟩
    exact ((hv.bet_smono hk).monotoneOn hs ⟨one_pos, le_rfl⟩ hs.2).trans Bz
  · push Not at Bz
    obtain ⟨u, hu, bu⟩ := hv.bet_surj hk az Bz
    have uI : u ∈ Ioc (0:ℝ) 1 := ⟨hu.1, hu.2.le⟩
    have iff : ∀ s ∈ Ioc (0:ℝ) 1, (s ≤ u ↔ bet v k s ≤ z) := fun s hs => by
      rw [← bu]; exact ((hv.bet_smono hk).le_iff_le hs uI).symm
    have e : tau v k z = u := by
      refine le_antisymm (Real.sSup_le (fun s hs => (iff s hs.1).2 hs.2) hu.1.le) ?_
      exact le_csSup ⟨1, fun s hs => hs.1.2⟩ ⟨uI, bu.le⟩
    rw [e]; exact ⟨uI, iff⟩

lemma tau_one {z : ℝ} (az : a < z) (Bz : bet v k 1 ≤ z) : tau v k z = 1 := by
  have T := hv.tau_spec hk az
  exact le_antisymm T.1.2 ((T.2 1 ⟨one_pos, le_rfl⟩).2 Bz)

lemma tau_inv {z : ℝ} (az : a < z) (zB : z < bet v k 1) :
    tau v k z ∈ Ioo (0:ℝ) 1 ∧ bet v k (tau v k z) = z := by
  obtain ⟨u, hu, bu⟩ := hv.bet_surj hk az zB
  have uI : u ∈ Ioc (0:ℝ) 1 := ⟨hu.1, hu.2.le⟩
  have T := hv.tau_spec hk az
  have e : tau v k z = u := by
    refine le_antisymm ?_ ((T.2 u uI).2 bu.le)
    have := (T.2 _ T.1).1 le_rfl
    exact ((hv.bet_smono hk).le_iff_le T.1 uI).1 (this.trans bu.ge)
  rw [e]; exact ⟨hu, bu⟩

lemma rs_pos {z t : ℝ} (az : a < z) (ht : t ∈ Ioo (0:ℝ) 1) : rs v k z t ∈ Ioc 0 t :=
  ⟨lt_min ht.1 (hv.tau_spec hk az).1.1, min_le_left _ _⟩

lemma rs_mono_z {z z' t : ℝ} (az : a < z) (zz : z ≤ z') : rs v k z t ≤ rs v k z' t := by
  refine min_le_min le_rfl ?_
  have T := hv.tau_spec hk az
  have T' := hv.tau_spec hk (az.trans_le zz)
  exact (T'.2 _ T.1).2 (((T.2 _ T.1).1 le_rfl).trans zz)

omit hv hk in
lemma rs_mono_t {z t t' : ℝ} (h : t ≤ t') : rs v k z t ≤ rs v k z t' := min_le_min h le_rfl

lemma rs_low {z t : ℝ} (az : a < z) (ht : t ∈ Ioo (0:ℝ) 1) (h : bet v k t ≤ z) :
    rs v k z t = t :=
  min_eq_left (((hv.tau_spec hk az).2 t ⟨ht.1, ht.2.le⟩).2 h)

lemma le_rs_of_bet {z t u : ℝ} (az : a < z) (hu : u ∈ Ioo (0:ℝ) 1) (ut : u ≤ t)
    (h : bet v k u ≤ z) : u ≤ rs v k z t :=
  le_min ut (((hv.tau_spec hk az).2 u ⟨hu.1, hu.2.le⟩).2 h)

/-- Above the equilibrium bid of `t`: `rs = tau_z < t` and `beta(rs) = z`. -/
lemma rs_lt {z t : ℝ} (az : a < z) (ht : t ∈ Ioo (0:ℝ) 1) (h : z < bet v k t) :
    rs v k z t = tau v k z ∧ rs v k z t ∈ Ioo (0:ℝ) 1 ∧ rs v k z t < t ∧
      bet v k (rs v k z t) = z := by
  have zB : z < bet v k 1 := h.trans (hv.bet_lt_one hk ht)
  have I := hv.tau_inv hk az zB
  have lt : tau v k z < t := by
    have c : bet v k (tau v k z) < bet v k t := I.2.le.trans_lt h
    exact ((hv.bet_smono hk).lt_iff_lt ⟨I.1.1, I.1.2.le⟩ ⟨ht.1, ht.2.le⟩).1 c
  have e : rs v k z t = tau v k z := min_eq_right lt.le
  rw [e]; exact ⟨rfl, I.1, lt, I.2⟩

lemma gam_nonneg {z t : ℝ} (az : a < z) (ht : t ∈ Ioo (0:ℝ) 1) : 0 ≤ gam v k z t := by
  unfold gam
  split
  · rename_i h
    obtain ⟨_, I, _, b⟩ := hv.rs_lt hk az ht h
    have p : 0 < v (rs v k z t) - z := by
      have := hv.bet_lt hk I; rw [b] at this; linarith
    have vt : 0 < v t - z := sub_pos.2 (h.trans (hv.bet_lt hk ht))
    exact div_nonneg vt.le (mul_nonneg p.le I.1.le)
  · exact le_rfl

/-- `t^k (v t - beta t)` is nondecreasing. -/
lemma gap_mono {s t : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1) (st : s ≤ t) :
    s^k * (v s - bet v k s) ≤ t^k * (v t - bet v k t) := by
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
  have ist : IntervalIntegrable (fun r => r^(k-1) * v r) volume s t := (ii s hs).symm.trans (ii t ht)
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

/-- A lower bound for `v - beta` above a type. -/
def gapm (v : ℝ → ℝ) (k : ℕ) (s : ℝ) : ℝ := s^k * (v s - bet v k s)

lemma gapm_pos {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) : 0 < gapm v k s :=
  mul_pos (pow_pos hs.1 _) (sub_pos.2 (hv.bet_lt hk hs))

lemma gapm_le {s u : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (hu : u ∈ Ioo (0:ℝ) 1) (su : s ≤ u) :
    gapm v k s ≤ v u - bet v k u :=
  (hv.gap_mono hk hs hu su).trans (mul_le_of_le_one_left
    (sub_nonneg.2 (hv.bet_lt hk hu).le) (pow_le_one₀ hu.1.le hu.2.le))

lemma tau_lip {p : ℝ} (ap : a < p) : ∃ L, 0 ≤ L ∧ ∀ x ∈ Ici p, ∀ y ∈ Ici p,
    |tau v k y - tau v k x| ≤ L * |y - x| := by
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  by_cases Bp : bet v k 1 ≤ p
  · refine ⟨0, le_rfl, fun x hx y hy => ?_⟩
    rw [hv.tau_one hk (ap.trans_le hx) (Bp.trans hx), hv.tau_one hk (ap.trans_le hy)
      (Bp.trans hy), sub_self, abs_zero, zero_mul]
  push Not at Bp
  have I := hv.tau_inv hk ap Bp
  set s0 := tau v k p with hs0
  have m0 := hv.gapm_pos hk I.1
  set m := gapm v k s0 with hm
  refine ⟨1/(k*m), by positivity, fun x hx y hy => ?_⟩
  have key : ∀ x ∈ Ici p, ∀ y ∈ Ici p, x ≤ y →
      |tau v k y - tau v k x| ≤ 1/(k*m) * |y - x| := by
    intro x hx y hy xy
    have ax : a < x := ap.trans_le hx
    have ay : a < y := ap.trans_le hy
    have mx : tau v k x ≤ tau v k y := by
      have := hv.rs_mono_z hk (t := 1) ax xy
      unfold rs at this
      rwa [min_eq_right (hv.tau_spec hk ax).1.2, min_eq_right (hv.tau_spec hk ay).1.2] at this
    have px : s0 ≤ tau v k x := by
      have := hv.rs_mono_z hk (t := 1) ap (show p ≤ x from hx)
      unfold rs at this
      rwa [min_eq_right (hv.tau_spec hk ap).1.2, min_eq_right (hv.tau_spec hk ax).1.2] at this
    rw [abs_of_nonneg (sub_nonneg.2 mx), abs_of_nonneg (sub_nonneg.2 xy)]
    by_cases Bx : bet v k 1 ≤ x
    · rw [hv.tau_one hk ax Bx, hv.tau_one hk ay (Bx.trans xy), sub_self]
      exact mul_nonneg (by positivity) (sub_nonneg.2 xy)
    push Not at Bx
    have Ix := hv.tau_inv hk ax Bx
    have Ty := (hv.tau_spec hk ay).1
    have by' : bet v k (tau v k y) ≤ y := ((hv.tau_spec hk ay).2 _ Ty).1 le_rfl
    have F := hv.bet_ftc hk Ix.1.1 mx Ty.2
    have low : ∫ _ in tau v k x..tau v k y, (k:ℝ) * m ≤ ∫ u in tau v k x..tau v k y, gg' v k u := by
      refine intervalIntegral.integral_mono_on_of_le_Ioo mx intervalIntegrable_const
        (hv.gg_ii hk Ix.1.1 mx Ty.2) fun u hu => ?_
      have uI : u ∈ Ioo (0:ℝ) 1 := ⟨Ix.1.1.trans hu.1, hu.2.trans_le Ty.2⟩
      have g := hv.gapm_le hk I.1 uI (px.trans hu.1.le)
      have d : (k:ℝ) ≤ k/u := by
        rw [le_div_iff₀ uI.1]; exact mul_le_of_le_one_right k0.le uI.2.le
      exact mul_le_mul d g m0.le (div_nonneg k0.le uI.1.le)
    rw [intervalIntegral.integral_const, smul_eq_mul, F, Ix.2] at low
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (mul_pos k0 m0)]
    linarith
  rcases le_total x y with c | c
  · exact key x hx y hy c
  · rw [abs_sub_comm, abs_sub_comm y]; exact key y hy x hx c

lemma tau_cont {z : ℝ} (az : a < z) : ContinuousAt (tau v k) z := by
  obtain ⟨p, ap, pz⟩ := exists_between az
  obtain ⟨L, L0, h⟩ := hv.tau_lip hk ap
  have l : LipschitzOnWith (Real.toNNReal L) (tau v k) (Ici p) :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ L0]
      exact h y hy x hx
  exact l.continuousOn.continuousAt (Ici_mem_nhds pz)

/-- The points where `d tau / dz` may fail are countable. -/
lemma bad_countable : {z | a < z ∧ z < bet v k 1 ∧ ¬ ContinuousAt v (tau v k z)}.Countable := by
  have D : {x ∈ Ioo (0:ℝ) 1 | ¬ ContinuousWithinAt v (Ioo 0 1) x}.Countable :=
    hv.mono.monotoneOn.countable_not_continuousWithinAt
  refine MapsTo.countable_of_injOn (f := tau v k) (t := {x ∈ Ioo (0:ℝ) 1 |
    ¬ ContinuousWithinAt v (Ioo 0 1) x}) (fun z hz => ?_) (fun x hx y hy e => ?_) D
  · have I := hv.tau_inv hk hz.1 hz.2.1
    refine ⟨I.1, fun c => hz.2.2 (c.continuousAt (Ioo_mem_nhds I.1.1 I.1.2))⟩
  · rw [← (hv.tau_inv hk hx.1 hx.2.1).2, ← (hv.tau_inv hk hy.1 hy.2.1).2, e]

/-- `d/dz (1/rs) = - gam / (k (v t - z))` for almost every `z`. -/
lemma inv_deriv {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    ∀ᵐ z, a < z → z ≠ v t →
      HasDerivAt (fun w => 1 / rs v k w t) (-(gam v k z t / (k * (v t - z)))) z := by
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  have n1 : ∀ᵐ z : ℝ, z ≠ bet v k t := by simp [ae_iff, measure_singleton]
  have n2 : ∀ᵐ z : ℝ, z ≠ bet v k 1 := by simp [ae_iff, measure_singleton]
  have n3 : ∀ᵐ z : ℝ, z ∉ {z | a < z ∧ z < bet v k 1 ∧ ¬ ContinuousAt v (tau v k z)} :=
    measure_eq_zero_iff_ae_notMem.1 ((hv.bad_countable hk).measure_zero _)
  filter_upwards [n1, n2, n3] with z zt z1 zc az zv
  rcases lt_or_gt_of_ne zt with h | h
  swap
  · -- above the bid of `t`: locally constant
    have e : (fun w => 1 / rs v k w t) =ᶠ[𝓝 z] fun _ => 1/t := by
      filter_upwards [Ioi_mem_nhds h] with w (hw : bet v k t < w)
      have aw : a < w := (hv.bet_a hk ⟨ht.1, ht.2.le⟩).trans hw
      rw [hv.rs_low hk aw ht hw.le]
    have g0 : gam v k z t = 0 := if_neg (not_lt.2 h.le)
    rw [g0, zero_div, neg_zero]
    exact (hasDerivAt_const z (1/t)).congr_of_eventuallyEq e
  have zB : z < bet v k 1 := h.trans (hv.bet_lt_one hk ht)
  have I := hv.tau_inv hk az zB
  have vc : ContinuousAt v (tau v k z) := by
    by_contra c
    exact zc ⟨az, zB, c⟩
  set s := tau v k z with hs
  have gp : 0 < v s - z := by
    have := hv.bet_lt hk I.1; rw [I.2] at this; linarith
  have bd := hv.bet_deriv hk I.1 vc
  rw [I.2] at bd
  have dne : (k:ℝ) * (v s - z) / s ≠ 0 := (div_pos (mul_pos k0 gp) I.1.1).ne'
  have dt : HasDerivAt (tau v k) ((k:ℝ) * (v s - z) / s)⁻¹ z := by
    refine bd.of_local_left_inverse (hv.tau_cont hk az) dne ?_
    filter_upwards [Ioo_mem_nhds az zB] with w hw
    exact (hv.tau_inv hk hw.1 hw.2).2
  have e : (fun w => 1 / rs v k w t) =ᶠ[𝓝 z] fun w => (tau v k w)⁻¹ := by
    have az' : a < z := az
    filter_upwards [Ioo_mem_nhds az' h] with w hw
    rw [(hv.rs_lt hk hw.1 ht hw.2).1, one_div]
  refine ((dt.fun_inv I.1.1.ne').congr_of_eventuallyEq e).congr_deriv ?_
  have g : gam v k z t = (v t - z) / ((v s - z) * s) := by
    unfold gam
    rw [if_pos h, (hv.rs_lt hk az ht h).1]
  rw [g]
  have s0 := I.1.1.ne'
  have g0 := gp.ne'
  have v0 : v t - z ≠ 0 := sub_ne_zero.2 zv.symm
  have k0' := k0.ne'
  field_simp
  simp only [← hs, div_self (pow_ne_zero 2 s0)]

lemma inv_ac {t p q : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (ap : a < p) (pq : p ≤ q) :
    AbsolutelyContinuousOnInterval (fun w => 1 / rs v k w t) p q := by
  obtain ⟨L, L0, h⟩ := hv.tau_lip hk ap
  set r0 := rs v k p t with hr
  have r00 : 0 < r0 := (hv.rs_pos hk ap ht).1
  have l : LipschitzOnWith (Real.toNNReal (L / r0^2)) (fun w => 1 / rs v k w t) (uIcc p q) := by
    rw [uIcc_of_le pq]
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (div_nonneg L0 (sq_nonneg _))]
    have rx : r0 ≤ rs v k x t := hv.rs_mono_z hk ap hx.1
    have ry : r0 ≤ rs v k y t := hv.rs_mono_z hk ap hy.1
    have x0 := r00.trans_le rx
    have y0 := r00.trans_le ry
    have d : |rs v k y t - rs v k x t| ≤ L * |x - y| := by
      refine le_trans ?_ (h y hy.1 x hx.1)
      rw [abs_sub_comm (tau v k x)]
      unfold rs
      have := abs_min_sub_min_le_max t (tau v k y) t (tau v k x)
      rwa [sub_self, abs_zero, max_eq_right (abs_nonneg _)] at this
    have e : 1 / rs v k x t - 1 / rs v k y t
        = (rs v k y t - rs v k x t) / (rs v k x t * rs v k y t) := by
      field_simp
    rw [e, abs_div, abs_of_pos (mul_pos x0 y0), div_mul_eq_mul_div]
    refine div_le_div₀ (mul_nonneg L0 (abs_nonneg _)) d (pow_pos r00 2) ?_
    rw [sq]; exact mul_le_mul rx ry r00.le x0.le
  exact l.absolutelyContinuousOnInterval

/-- The total mass of the weights between two levels. -/
lemma gam_mass {t p q : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (ap : a < p) (pq : p ≤ q)
    (qv : q ≤ bet v k t) :
    IntervalIntegrable (fun z => gam v k z t / (v t - z)) volume p q ∧
    ∫ z in p..q, gam v k z t / (v t - z) = k * (1 / rs v k p t - 1 / rs v k q t) := by
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  have acF := hv.inv_ac hk ht ap pq
  have der : ∀ᵐ z, z ∈ uIoc p q → deriv (fun w => 1 / rs v k w t) z
      = (-(1/(k:ℝ))) * (gam v k z t / (v t - z)) := by
    filter_upwards [hv.inv_deriv hk ht] with z h hz
    rw [uIoc_of_le pq] at hz
    have zv : z ≠ v t := (lt_of_le_of_lt (hz.2.trans qv) (hv.bet_lt hk ht)).ne
    rw [(h (ap.trans hz.1) zv).deriv]
    simp only [div_eq_mul_inv, mul_inv, one_mul]; ring
  have ae : (fun z => deriv (fun w => 1 / rs v k w t) z) =ᵐ[volume.restrict (uIoc p q)]
      fun z => (-(1/(k:ℝ))) * (gam v k z t / (v t - z)) :=
    (ae_restrict_iff' measurableSet_uIoc).2 der
  have I' := acF.intervalIntegrable_deriv.congr_ae ae
  have F := acF.integral_deriv_eq_sub
  have e : (fun z => gam v k z t / (v t - z))
      = fun z => (-(k:ℝ)) * ((-(1/(k:ℝ))) * (gam v k z t / (v t - z))) := by
    funext z; have := k0.ne'; field_simp
  refine ⟨?_, ?_⟩
  · rw [e]; exact I'.const_mul _
  rw [e, intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).1 ae), F]
  ring

/-- The identity behind the chain. -/
lemma m_identity {t q : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (aq : a < q) (qb : q ≤ bet v k t) :
    IntervalIntegrable (fun z => gam v k z t / (v t - z)) volume q (bet v k t) ∧
    ∫ z in q..(bet v k t), gam v k z t / (v t - z)
      = k * (gz v k q t / (v t - q) - 1 / t) := by
  have M := hv.gam_mass hk ht aq qb le_rfl
  refine ⟨M.1, ?_⟩
  have rB : rs v k (bet v k t) t = t := hv.rs_low hk (aq.trans_le qb) ht le_rfl
  have vq : v t - q ≠ 0 := (sub_pos.2 (qb.trans_lt (hv.bet_lt hk ht))).ne'
  have e : gz v k q t / (v t - q) = 1 / rs v k q t := by
    unfold gz; rw [div_right_comm, div_self vq]
  rw [M.2, rB, e]

/-- `d gz / dz = - rho / k`, integrated. -/
lemma gz_integral {t p q : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (ap : a < p) (pq : p ≤ q) :
    IntervalIntegrable (fun z => rho v k z t / k) volume p q ∧
    gz v k p t - gz v k q t = ∫ z in p..q, rho v k z t / k := by
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  have acF := hv.inv_ac hk ht ap pq
  have ac1 : AbsolutelyContinuousOnInterval (fun w => v t - w) p q := by
    have l : LipschitzOnWith 1 (fun w : ℝ => v t - w) (uIcc p q) :=
      LipschitzOnWith.of_dist_le_mul fun x _ y _ => by
        rw [NNReal.coe_one, one_mul, dist_sub_left]
    exact l.absolutelyContinuousOnInterval
  have ac := ac1.fun_mul acF
  have der : ∀ᵐ z, z ∈ uIoc p q → deriv (fun w => (v t - w) * (1 / rs v k w t)) z
      = -(rho v k z t / k) := by
    have nv : ∀ᵐ z : ℝ, z ≠ v t := by simp [ae_iff, measure_singleton]
    filter_upwards [hv.inv_deriv hk ht, nv] with z h zv hz
    rw [uIoc_of_le pq] at hz
    have d1 : HasDerivAt (fun w => v t - w) (-1) z := (hasDerivAt_id z).const_sub (v t)
    refine (d1.fun_mul (h (ap.trans hz.1) zv)).deriv.trans ?_
    have v0 : v t - z ≠ 0 := sub_ne_zero.2 zv.symm
    have k0' := k0.ne'
    unfold rho
    field_simp
    ring
  have ae : (fun z => deriv (fun w => (v t - w) * (1 / rs v k w t)) z)
      =ᵐ[volume.restrict (uIoc p q)] fun z => -(rho v k z t / k) :=
    (ae_restrict_iff' measurableSet_uIoc).2 der
  have I' := ac.intervalIntegrable_deriv.congr_ae ae
  have F := ac.integral_deriv_eq_sub
  refine ⟨I'.neg.congr (fun z _ => by simp only [Pi.neg_apply, neg_neg]), ?_⟩
  rw [intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).1 ae),
    intervalIntegral.integral_neg] at F
  have e : ∀ w, gz v k w t = (v t - w) * (1 / rs v k w t) := fun w => by
    unfold gz; rw [mul_one_div]
  rw [e, e]; linarith

/-- the only use of (K): `G_z` is nondecreasing in the type. -/
lemma gz_mono_t (K : CondK v k) {z s t : ℝ} (az : a < z) (hs : s ∈ Ioo (0:ℝ) 1)
    (ht : t ∈ Ioo (0:ℝ) 1) (st : s ≤ t) : gz v k z s ≤ gz v k z t := by
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  have T := hv.tau_spec hk az
  set c := tau v k z with hc
  -- below `tau`
  have low : ∀ s t : ℝ, s ∈ Ioo (0:ℝ) 1 → t ∈ Ioo (0:ℝ) 1 → s ≤ t → t ≤ c →
      (v s - z) / s ≤ (v t - z) / t := by
    intro s t hs ht st tc
    set M := v s - bet v k s / k with hM
    set h : ℝ → ℝ := fun u => (bet v k u / k + M - z) / u with hh
    have d : ∀ u ∈ Ico s t, HasDerivWithinAt h
        ((v u - bet v k u - bet v k u / k - M + z) / u^2) (Ici u) u := by
      intro u hu
      have uI : u ∈ Ioo (0:ℝ) 1 := ⟨hs.1.trans_le hu.1, hu.2.trans ht.2⟩
      have bd := (hv.bet_deriv_right hk uI).Ici_of_Ioi
      have d := ((bd.div_const (k:ℝ)).add_const M |>.sub_const z).div (hasDerivWithinAt_id u _)
        uI.1.ne'
      refine d.congr_deriv ?_
      have u0 := uI.1.ne'
      have k0' := k0.ne'
      simp only [id]
      field_simp
      ring
    have hm : h s ≤ h t := by
      have cont : ContinuousOn h (Icc s t) := by
        have sub : Icc s t ⊆ Ioc 0 1 := fun u hu => ⟨hs.1.trans_le hu.1, hu.2.trans ht.2.le⟩
        exact ((((hv.bet_cont_Ioc hk).mono sub).div_const _ |>.add continuousOn_const).sub
          continuousOn_const).div continuousOn_id fun u hu => (sub hu).1.ne'
      have nn : ∀ u ∈ Ico s t, 0 ≤ (v u - bet v k u - bet v k u / k - M + z) / u^2 := by
        intro u hu
        have uI : u ∈ Ioo (0:ℝ) 1 := ⟨hs.1.trans_le hu.1, hu.2.trans ht.2⟩
        have Ku := K hs uI hu.1
        have bz : bet v k u ≤ z := (T.2 u ⟨uI.1, uI.2.le⟩).1 (hu.2.le.trans tc)
        refine div_nonneg ?_ (sq_nonneg _)
        have : M ≤ v u - bet v k u / k := Ku
        linarith
      have := image_le_of_deriv_right_le_deriv_boundary (f := fun _ => h s) (a := s) (b := t)
        (f' := fun _ => 0) continuousOn_const (fun u _ => hasDerivWithinAt_const u _ _) le_rfl
        (B := h) (B' := fun u => (v u - bet v k u - bet v k u / k - M + z) / u^2) cont d nn
      exact this ⟨st, le_rfl⟩
    have Kt : M ≤ v t - bet v k t / k := K hs ht st
    have s0 := hs.1
    have t0 := ht.1
    have e1 : (v s - z) / s = h s := by
      simp only [hh, hM]; ring
    have e2 : (v t - z) / t = (v t - bet v k t / k - M) / t + h t := by
      simp only [hh]; ring
    rw [e1, e2]
    have : 0 ≤ (v t - bet v k t / k - M) / t := div_nonneg (by linarith) t0.le
    linarith
  unfold gz rs
  rw [← hc]
  rcases le_total t c with tc | ct
  · rw [min_eq_left (st.trans tc), min_eq_left tc]
    exact low s t hs ht st tc
  rw [min_eq_right ct]
  rcases le_total s c with sc | cs
  swap
  · rw [min_eq_right cs]
    exact div_le_div_of_nonneg_right (sub_le_sub_right (hv.mono.monotoneOn hs ht st) z) T.1.1.le
  rw [min_eq_left sc]
  rcases ct.eq_or_lt with e | ct'
  · rw [e]; exact low s t hs ht st e.ge
  have cI : c ∈ Ioo (0:ℝ) 1 := ⟨T.1.1, ct'.trans ht.2⟩
  exact (low s c hs cI sc le_rfl).trans (div_le_div_of_nonneg_right
    (sub_le_sub_right (hv.mono.monotoneOn cI ht ct) z) T.1.1.le)

omit hk in
lemma tau_monotone (v : ℝ → ℝ) (k : ℕ) : Monotone (tau v k) := by
  intro x y xy
  unfold tau
  rcases Set.eq_empty_or_nonempty {s | s ∈ Ioc (0:ℝ) 1 ∧ bet v k s ≤ x} with e | ne
  · rw [e, Real.sSup_empty]
    exact Real.sSup_nonneg fun s hs => hs.1.1.le
  · exact csSup_le_csSup ⟨1, fun s hs => hs.1.2⟩ ne fun s hs => ⟨hs.1, hs.2.trans xy⟩

end JC
end B77D
end
end WeightsD


/-! ## the one-state inequality (P) -/
section IneqD
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace B77D

local notation "𝕌" => (volume.restrict (Set.Ioo (0:ℝ) 1))

instance : IsProbabilityMeasure 𝕌 := ⟨by simp⟩

/-- The largest type. -/
def tmax {k : ℕ} (t : Fin (k+1) → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty t

lemma tmax_meas {k : ℕ} : Measurable (tmax (k := k)) := by
  have := Finset.measurable_sup' (s := (Finset.univ : Finset (Fin (k+1)))) Finset.univ_nonempty
    (f := fun j (t : Fin (k+1) → ℝ) => t j) (fun j _ => measurable_pi_apply j)
  convert this using 1
  funext t; rw [Finset.sup'_apply]; rfl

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

/-- `int (prod c) f(tmax) = int f dE`, with `E = prod C_j` and `C_j(t) = int_0^t c_j`. -/
lemma max_law {k : ℕ} (c : Fin (k+1) → ℝ → ℝ) (cm : ∀ i, Measurable (c i))
    (c0 : ∀ i t, 0 ≤ c i t) (c1 : ∀ i t, c i t ≤ 1) (f : ℝ → ℝ) (fm : Measurable f) :
    ∫ t, (∏ i, c i (t i)) * f (tmax t) ∂(Measure.pi fun _ : Fin (k+1) => 𝕌)
      = ∫ s in Ioo (0:ℝ) 1, (∑ i, c i s * ∏ j ∈ Finset.univ.erase i, ∫ u in (0:ℝ)..s, c j u) * f s := by
  set C : Fin (k+1) → ℝ → ℝ := fun j s => ∫ u in (0:ℝ)..s, c j u with hC
  have ii : ∀ j x y, IntervalIntegrable (c j) volume x y := fun j x y =>
    (intervalIntegrable_const (c := (1:ℝ))).mono_fun' (cm j).aestronglyMeasurable
      (ae_of_all _ fun t => by
        show ‖c j t‖ ≤ 1
        rw [Real.norm_eq_abs, abs_of_nonneg (c0 j t)]; exact c1 j t)
  have Cc : ∀ j, Continuous (C j) := fun j => intervalIntegral.continuous_primitive (ii j) 0
  have C0 : ∀ j s, 0 ≤ s → 0 ≤ C j s := fun j s s0 =>
    intervalIntegral.integral_nonneg s0 fun u _ => c0 j u
  set D : ℝ → ℝ := fun s => ∑ i, c i s * ∏ j ∈ Finset.univ.erase i, C j s with hD
  have Dm : Measurable D := Finset.measurable_fun_sum _ fun i _ =>
    (cm i).mul (Finset.measurable_fun_prod _ fun j _ => (Cc j).measurable)
  have D0 : ∀ s, 0 ≤ s → 0 ≤ D s := fun s s0 => Finset.sum_nonneg fun i _ =>
    mul_nonneg (c0 i s) (Finset.prod_nonneg fun j _ => C0 j s s0)
  have Dint : ∀ x y, IntervalIntegrable D volume x y := by
    intro x y
    have e : D = ∑ i, fun s => c i s * ∏ j ∈ Finset.univ.erase i, C j s := by
      funext s; rw [Finset.sum_apply]
    rw [e]
    exact IntervalIntegrable.sum _ fun i _ => (ii i x y).mul_continuousOn
      (continuous_finsetProd _ fun j _ => Cc j).continuousOn
  have E : ∀ x, 0 ≤ x → ∫ s in (0:ℝ)..x, D s = ∏ j, C j x := by
    intro x x0
    have acC : ∀ j, AbsolutelyContinuousOnInterval (C j) 0 x := fun j =>
      (ii j 0 x).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
    have acP : ∀ s : Finset (Fin (k+1)),
        AbsolutelyContinuousOnInterval (fun t => ∏ j ∈ s, C j t) 0 x := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        have l : LipschitzOnWith 0 (fun _ : ℝ => (1:ℝ)) (uIcc 0 x) :=
          (LipschitzWith.const (1:ℝ)).lipschitzOnWith
        simpa using l.absolutelyContinuousOnInterval
      | insert j s js ih =>
        simp only [Finset.prod_insert js]
        exact (acC j).fun_mul ih
    have der : ∀ᵐ t, t ∈ uIoc 0 x → deriv (fun t => ∏ j, C j t) t = D t := by
      have d : ∀ j, ∀ᵐ t, t ∈ uIcc 0 x → HasDerivAt (C j) (c j t) t := by
        intro j
        filter_upwards [(ii j 0 x).ae_hasDerivAt_integral] with t ht htm
        exact ht htm 0 left_mem_uIcc
      have d' := ae_all_iff.2 d
      filter_upwards [d'] with t ht htm
      have h := HasDerivAt.fun_finsetProd (u := Finset.univ) (f := C) (f' := fun j => c j t)
        (x := t) fun j _ => ht j (uIoc_subset_uIcc htm)
      rw [h.deriv]
      exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]
    have F := (acP Finset.univ).integral_deriv_eq_sub
    rw [intervalIntegral.integral_congr_ae der] at F
    have z : ∏ j, C j 0 = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ 0) intervalIntegral.integral_same
    rw [F, z, sub_zero]
  set P := Measure.pi fun _ : Fin (k+1) => 𝕌 with hP
  set w : Fin (k+1) → ℝ → ℝ≥0∞ := fun i s => ENNReal.ofReal (c i s) with hw
  have wm : ∀ i, Measurable (w i) := fun i => (cm i).ennreal_ofReal
  have fin : ∀ i, IsFiniteMeasure ((𝕌).withDensity (w i)) := fun i =>
    isFiniteMeasure_withDensity (ne_top_of_le_ne_top (b := 1) ENNReal.one_ne_top
      ((lintegral_mono fun s => ENNReal.ofReal_le_one.2 (c1 i s)).trans (by simp)))
  set W : (Fin (k+1) → ℝ) → ℝ≥0∞ := fun t => ∏ i, w i (t i) with hW
  have Wm : Measurable W := Finset.measurable_fun_prod _ fun i _ => (wm i).comp (measurable_pi_apply i)
  have We : ∀ t, (W t).toReal = ∏ i, c i (t i) := fun t => by
    rw [hW, ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun i _ => ENNReal.toReal_ofReal (c0 i _)
  have Wfin : ∀ t, W t < ∞ := fun t => ENNReal.prod_lt_top fun i _ => ENNReal.ofReal_lt_top
  set dD : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (D s) with hdD
  have dm : Measurable dD := Dm.ennreal_ofReal
  have Iic_val : ∀ x : ℝ, ((𝕌).withDensity dD) (Iic x)
      = (P.withDensity W) (tmax ⁻¹' Iic x) := by
    intro x
    set m := min (max x 0) 1 with hm
    have m0 : 0 ≤ m := le_min (le_max_right _ _) zero_le_one
    have set_eq : Iic x ∩ Ioo (0:ℝ) 1 =ᵐ[volume] Ioc 0 m := by
      have : ∀ᵐ y : ℝ, y ≠ 1 := by simp [ae_iff, measure_singleton]
      refine eventuallyEq_set.2 (this.mono fun y y1 => ?_)
      simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_Ioc, hm, le_min_iff, le_max_iff]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h2, Or.inl h1, h3.le⟩
      · rintro ⟨h2, h1, h3⟩
        refine ⟨?_, h2, lt_of_le_of_ne h3 y1⟩
        rcases h1 with h | h
        · exact h
        · exact absurd h (not_le.2 h2)
    have res : (𝕌).restrict (Iic x) = volume.restrict (Ioc 0 m) := by
      rw [Measure.restrict_restrict measurableSet_Iic, Measure.restrict_congr_set set_eq]
    have L : ((𝕌).withDensity dD) (Iic x) = ENNReal.ofReal (∏ j, C j m) := by
      rw [withDensity_apply _ measurableSet_Iic, res, hdD,
        ← ofReal_integral_eq_lintegral_ofReal (Dint 0 m).1 ((ae_restrict_mem measurableSet_Ioc).mono
          fun s hs => D0 s hs.1.le), ← intervalIntegral.integral_of_le m0, E m m0]
    have e : tmax ⁻¹' Iic x = Set.pi univ (fun _ : Fin (k+1) => Iic x) := by
      ext t
      simp only [mem_preimage, mem_Iic, tmax, Finset.sup'_le_iff, Finset.mem_univ, true_implies,
        mem_univ_pi]
    have each : ∀ i, ((𝕌).withDensity (w i)) (Iic x) = ENNReal.ofReal (C i m) := by
      intro i
      rw [withDensity_apply _ measurableSet_Iic, res, hw,
        ← ofReal_integral_eq_lintegral_ofReal (ii i 0 m).1 (ae_of_all _ fun s => c0 i s),
        ← intervalIntegral.integral_of_le m0]
    rw [L, e, hW, pi_dens wm, Measure.pi_pi, ENNReal.ofReal_prod_of_nonneg fun j _ => C0 j m m0]
    exact Finset.prod_congr rfl fun i _ => (each i).symm
  have law : (P.withDensity W).map tmax = (𝕌).withDensity dD := by
    have fW : IsFiniteMeasure (P.withDensity W) := by rw [hW, pi_dens wm]; infer_instance
    refine Measure.ext_of_Iic _ _ fun x => ?_
    rw [Measure.map_apply tmax_meas measurableSet_Iic, Iic_val]
  have L : ∫ t, (∏ i, c i (t i)) * f (tmax t) ∂P = ∫ t, f (tmax t) ∂(P.withDensity W) := by
    rw [integral_withDensity_eq_integral_toReal_smul Wm (ae_of_all _ Wfin)]
    exact integral_congr_ae (ae_of_all _ fun t => by simp only [smul_eq_mul, We])
  rw [L, ← integral_map (μ := P.withDensity W) tmax_meas.aemeasurable fm.aestronglyMeasurable, law,
    integral_withDensity_eq_integral_toReal_smul dm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
  show (dD s).toReal • f s = D s * f s
  rw [hdD, smul_eq_mul, ENNReal.toReal_ofReal (D0 s hs.1.le)]

/-- `k int_0^tau dE/t <= sum_i prod_{j != i} C_j(tau)`. -/
lemma first_term {k : ℕ} (hk : 1 ≤ k) (c : Fin (k+1) → ℝ → ℝ) (cm : ∀ i, Measurable (c i))
    (c0 : ∀ i t, 0 ≤ c i t) (c1 : ∀ i t, c i t ≤ 1) {tau : ℝ} (t0 : 0 < tau) :
    IntervalIntegrable (fun s => (∑ i, c i s * ∏ j ∈ Finset.univ.erase i, ∫ u in (0:ℝ)..s, c j u)
      * (k/s)) volume 0 tau ∧
    ∫ s in (0:ℝ)..tau, (∑ i, c i s * ∏ j ∈ Finset.univ.erase i, ∫ u in (0:ℝ)..s, c j u) * (k/s)
      ≤ ∑ i, ∏ j ∈ Finset.univ.erase i, ∫ u in (0:ℝ)..tau, c j u := by
  have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
  set C : Fin (k+1) → ℝ → ℝ := fun j s => ∫ u in (0:ℝ)..s, c j u with hC
  have ii : ∀ j x y, IntervalIntegrable (c j) volume x y := fun j x y =>
    (intervalIntegrable_const (c := (1:ℝ))).mono_fun' (cm j).aestronglyMeasurable
      (ae_of_all _ fun t => by
        show ‖c j t‖ ≤ 1
        rw [Real.norm_eq_abs, abs_of_nonneg (c0 j t)]; exact c1 j t)
  have Cc : ∀ j, Continuous (C j) := fun j => intervalIntegral.continuous_primitive (ii j) 0
  have C0 : ∀ j s, 0 ≤ s → 0 ≤ C j s := fun j s s0 =>
    intervalIntegral.integral_nonneg s0 fun u _ => c0 j u
  have Cle : ∀ j s, 0 ≤ s → C j s ≤ s := by
    intro j s s0
    refine (intervalIntegral.integral_mono_on s0 (ii j 0 s) intervalIntegrable_const
      (g := fun _ => (1:ℝ)) fun u _ => c1 j u).trans_eq ?_
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  set D : ℝ → ℝ := fun s => ∑ i, c i s * ∏ j ∈ Finset.univ.erase i, C j s with hD
  have Dm : Measurable D := Finset.measurable_fun_sum _ fun i _ =>
    (cm i).mul (Finset.measurable_fun_prod _ fun j _ => (Cc j).measurable)
  have card : ∀ i : Fin (k+1), (Finset.univ.erase i).card = k := fun i => by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.add_sub_cancel]
  have pC : ∀ i s, 0 ≤ s → ∏ j ∈ Finset.univ.erase i, C j s ≤ s^k := by
    intro i s s0
    refine (Finset.prod_le_prod₀ (fun j _ => C0 j s s0) fun j _ => Cle j s s0).trans_eq ?_
    rw [Finset.prod_const, card]
  have D0 : ∀ s, 0 ≤ s → 0 ≤ D s := fun s s0 => Finset.sum_nonneg fun i _ =>
    mul_nonneg (c0 i s) (Finset.prod_nonneg fun j _ => C0 j s s0)
  have Dle : ∀ s, 0 ≤ s → D s ≤ ((k:ℝ)+1) * s^k := by
    intro s s0
    refine (Finset.sum_le_sum (g := fun _ : Fin (k+1) => s^k) fun i _ => ?_).trans_eq ?_
    · exact (mul_le_of_le_one_left (Finset.prod_nonneg fun j _ => C0 j s s0) (c1 i s)).trans
        (pC i s s0)
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  -- `E`, `E/t` and `E/t^2`
  set E : ℝ → ℝ := fun s => ∏ j, C j s with hE
  have E0 : ∀ s, 0 ≤ s → 0 ≤ E s := fun s s0 => Finset.prod_nonneg fun j _ => C0 j s s0
  have Ele : ∀ s, 0 ≤ s → E s ≤ s^(k+1) := by
    intro s s0
    refine (Finset.prod_le_prod₀ (fun j _ => C0 j s s0) fun j _ => Cle j s s0).trans_eq ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have bnd : ∀ g : ℝ → ℝ, Measurable g → (∀ s, 0 < s → s ≤ tau → 0 ≤ g s) → ∀ M : ℝ,
      (∀ s, 0 < s → s ≤ tau → g s ≤ M) → IntervalIntegrable g volume 0 tau := by
    intro g gm g0 M gM
    refine (intervalIntegrable_const (c := M)).mono_fun' gm.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_uIoc).2 (ae_of_all _ fun s hs => ?_)
    rw [uIoc_of_le t0.le] at hs
    show ‖g s‖ ≤ M
    rw [Real.norm_eq_abs, abs_of_nonneg (g0 s hs.1 hs.2)]; exact gM s hs.1 hs.2
  have pk : ∀ s, 0 < s → s ≤ tau → s^(k-1) ≤ tau^(k-1) := fun s s0 st =>
    pow_le_pow_left₀ s0.le st _
  have pw : ∀ s : ℝ, s^k = s^(k-1) * s := fun s => by rw [← pow_succ, Nat.sub_add_cancel hk]
  have Em : Measurable E := Finset.measurable_fun_prod _ fun j _ => (Cc j).measurable
  have I1 : IntervalIntegrable (fun s => D s * (k/s)) volume 0 tau := by
    refine bnd _ (Dm.mul (measurable_const.div measurable_id))
      (fun s s0 _ => mul_nonneg (D0 s s0.le) (div_nonneg k0 s0.le))
      (((k:ℝ)+1) * tau^(k-1) * k) fun s s0 st => ?_
    have h1 := Dle s s0.le
    calc D s * (k/s) ≤ (((k:ℝ)+1) * s^k) * (k/s) :=
          mul_le_mul_of_nonneg_right h1 (div_nonneg k0 s0.le)
      _ = ((k:ℝ)+1) * s^(k-1) * k := by rw [pw s]; have := s0.ne'; field_simp
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pk s s0 st) ?_) k0
          positivity
  have I2 : IntervalIntegrable (fun s => k * E s / s^2) volume 0 tau := by
    refine bnd _ ((measurable_const.mul Em).div (measurable_id.pow_const _))
      (fun s s0 _ => div_nonneg (mul_nonneg k0 (E0 s s0.le)) (sq_nonneg _))
      (k * tau^(k-1)) fun s s0 st => ?_
    have h1 := Ele s s0.le
    calc k * E s / s^2 ≤ k * s^(k+1) / s^2 := by
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 k0) (sq_nonneg _)
      _ = k * s^(k-1) := by
          rw [pow_succ, pw s]; have := s0.ne'; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (pk s s0 st) k0
  set SP : ℝ → ℝ := fun s => ∑ i, ∏ j ∈ Finset.univ.erase i, C j s with hSP
  have key : ∀ e ∈ Ioc 0 tau, (∫ s in e..tau, (D s * (k/s) - k * E s / s^2)) + k * E e / e
      - k * E tau / tau = 0 ∧ ∫ s in e..tau, k * E s / s^2 ≤ SP tau - SP e - (k * E tau / tau - k * E e / e) := by
    intro e he
    have e0 := he.1
    have acC : ∀ j, AbsolutelyContinuousOnInterval (C j) e tau := by
      intro j
      refine (ii j (0:ℝ) tau).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc |>.mono ?_
      rw [uIcc_of_le t0.le, uIcc_of_le he.2]
      exact Icc_subset_Icc e0.le le_rfl
    have acP : ∀ s : Finset (Fin (k+1)),
        AbsolutelyContinuousOnInterval (fun t => ∏ j ∈ s, C j t) e tau := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        have l : LipschitzOnWith 0 (fun _ : ℝ => (1:ℝ)) (uIcc e tau) :=
          (LipschitzWith.const (1:ℝ)).lipschitzOnWith
        simpa using l.absolutelyContinuousOnInterval
      | insert j s js ih =>
        simp only [Finset.prod_insert js]
        exact (acC j).fun_mul ih
    have acS : ∀ s : Finset (Fin (k+1)),
        AbsolutelyContinuousOnInterval (fun t => ∑ i ∈ s, ∏ j ∈ Finset.univ.erase i, C j t) e tau := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        have l : LipschitzOnWith 0 (fun _ : ℝ => (0:ℝ)) (uIcc e tau) :=
          (LipschitzWith.const (0:ℝ)).lipschitzOnWith
        simpa using l.absolutelyContinuousOnInterval
      | insert i s is ih =>
        simp only [Finset.sum_insert is]
        exact (acP _).fun_add ih
    have acI : AbsolutelyContinuousOnInterval (fun t : ℝ => t⁻¹) e tau := by
      have l : LipschitzOnWith (Real.toNNReal (1/e^2)) (fun t : ℝ => t⁻¹) (uIcc e tau) := by
        rw [uIcc_of_le he.2]
        refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
        have x0 := e0.trans_le hx.1
        have y0 := e0.trans_le hy.1
        have q : x⁻¹ - y⁻¹ = (y - x) / (x * y) := by
          have := x0.ne'; have := y0.ne'; field_simp
        rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity), q, abs_div,
          abs_of_pos (mul_pos x0 y0), abs_sub_comm, one_div_mul_eq_div]
        refine div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos e0 2) ?_
        rw [sq]; exact mul_le_mul hx.1 hy.1 e0.le x0.le
      exact l.absolutelyContinuousOnInterval
    have acQ : AbsolutelyContinuousOnInterval (fun t => (∏ j, C j t) * t⁻¹) e tau :=
      (acP _).fun_mul acI
    have d : ∀ᵐ t, t ∈ uIcc e tau → ∀ j, HasDerivAt (C j) (c j t) t := by
      have d : ∀ j, ∀ᵐ t, t ∈ uIcc (0:ℝ) tau → HasDerivAt (C j) (c j t) t := by
        intro j
        filter_upwards [(ii j 0 tau).ae_hasDerivAt_integral] with t ht htm
        exact ht htm 0 left_mem_uIcc
      filter_upwards [ae_all_iff.2 d] with t ht htm j
      refine ht j ?_
      rw [uIcc_of_le he.2] at htm
      rw [uIcc_of_le t0.le]; exact ⟨e0.le.trans htm.1, htm.2⟩
    -- derivatives
    have dE : ∀ t, (∀ j, HasDerivAt (C j) (c j t) t) → HasDerivAt (fun t => ∏ j, C j t) (D t) t := by
      intro t ht
      have h := HasDerivAt.fun_finsetProd (u := Finset.univ) (f := C) (f' := fun j => c j t)
        (x := t) fun j _ => ht j
      exact h.congr_deriv (Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm])
    have dQ : ∀ t, 0 < t → (∀ j, HasDerivAt (C j) (c j t) t) →
        HasDerivAt (fun t => (∏ j, C j t) * t⁻¹) (D t / t - E t / t^2) t := by
      intro t tp ht
      refine ((dE t ht).fun_mul (hasDerivAt_inv tp.ne')).congr_deriv ?_
      show D t * t⁻¹ + E t * -(t^2)⁻¹ = D t / t - E t / t^2
      ring
    have qd : ∀ᵐ t, t ∈ uIoc e tau → deriv (fun t => (∏ j, C j t) * t⁻¹) t = D t / t - E t / t^2 := by
      filter_upwards [d] with t ht htm
      have tp : 0 < t := by rw [uIoc_of_le he.2] at htm; exact e0.trans htm.1
      exact (dQ t tp (ht (uIoc_subset_uIcc htm))).deriv
    have F1 := acQ.integral_deriv_eq_sub
    rw [intervalIntegral.integral_congr_ae qd] at F1
    have sub : uIcc e tau ⊆ uIcc 0 tau := by
      rw [uIcc_of_le he.2, uIcc_of_le t0.le]; exact Icc_subset_Icc e0.le le_rfl
    have J1 := I1.mono_set sub
    have J2 := I2.mono_set sub
    refine ⟨?_, ?_⟩
    · have q : ∫ s in e..tau, (D s * (k/s) - k * E s / s^2)
          = (k:ℝ) * ∫ s in e..tau, (D s / s - E s / s^2) := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun s _ => by ring
      rw [q, F1]; show k * (E tau * tau⁻¹ - E e * e⁻¹) + k * E e / e - k * E tau / tau = 0; ring
    · have F2 := (acS Finset.univ).integral_deriv_eq_sub
      have acS' := (acS Finset.univ).intervalIntegrable_deriv
      have F2' : ∫ s in e..tau, deriv (fun t => SP t - k * ((∏ j, C j t) * t⁻¹)) s
          = (SP tau - k * (E tau * tau⁻¹)) - (SP e - k * (E e * e⁻¹)) := by
        have m : LipschitzOnWith 1 (fun w : ℝ => w) (univ : Set ℝ) := LipschitzWith.id.lipschitzOnWith
        have ac := (acS Finset.univ).fun_sub (acQ.const_mul (k:ℝ))
        exact ac.integral_deriv_eq_sub
      have acD : IntervalIntegrable (deriv (fun t => SP t - k * ((∏ j, C j t) * t⁻¹))) volume e tau :=
        ((acS Finset.univ).fun_sub (acQ.const_mul (k:ℝ))).intervalIntegrable_deriv
      have le : ∫ s in e..tau, k * E s / s^2
          ≤ ∫ s in e..tau, deriv (fun t => SP t - k * ((∏ j, C j t) * t⁻¹)) s := by
        refine intervalIntegral.integral_mono_ae_restrict he.2 J2 acD ?_
        refine (ae_restrict_iff' measurableSet_Icc).2 ?_
        have ne : ∀ᵐ s : ℝ, s ≠ e := by simp [ae_iff, measure_singleton]
        filter_upwards [d, ne] with s hs _ sm
        have sp : 0 < s := e0.trans_le sm.1
        have h := hs (by rw [uIcc_of_le he.2]; exact sm)
        have dS : HasDerivAt (fun t => SP t)
            (∑ i, ∑ m ∈ Finset.univ.erase i, (∏ j ∈ (Finset.univ.erase i).erase m, C j s) * c m s) s := by
          have : ∀ i ∈ Finset.univ, HasDerivAt (fun t => ∏ j ∈ Finset.univ.erase i, C j t)
              (∑ m ∈ Finset.univ.erase i, (∏ j ∈ (Finset.univ.erase i).erase m, C j s) * c m s) s := by
            intro i _
            have h' := HasDerivAt.fun_finsetProd (u := Finset.univ.erase i) (f := C)
              (f' := fun j => c j s) (x := s) fun j _ => h j
            exact h'.congr_deriv (Finset.sum_congr rfl fun m _ => by rw [smul_eq_mul])
          exact HasDerivAt.fun_sum this
        have dd := dS.fun_sub ((dQ s sp h).const_mul (k:ℝ))
        rw [dd.deriv]
        -- swap the two sums
        have sw : (∑ i, ∑ m ∈ Finset.univ.erase i, (∏ j ∈ (Finset.univ.erase i).erase m, C j s) * c m s)
            = ∑ m, c m s * ∑ i ∈ Finset.univ.erase m, ∏ j ∈ (Finset.univ.erase i).erase m, C j s := by
          rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun m => Finset.univ.erase m)]
          · exact Finset.sum_congr rfl fun m _ => by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
          · intro i m
            simp only [Finset.mem_univ, Finset.mem_erase, true_and, and_true]
            exact ne_comm
        have low : ∑ m, c m s * ((k:ℝ) * ((∏ j ∈ Finset.univ.erase m, C j s) / s))
            ≤ ∑ m, c m s * ∑ i ∈ Finset.univ.erase m, ∏ j ∈ (Finset.univ.erase i).erase m, C j s := by
          refine Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left ?_ (c0 m s)
          have each : ∀ i ∈ Finset.univ.erase m, (∏ j ∈ Finset.univ.erase m, C j s) / s
              ≤ ∏ j ∈ (Finset.univ.erase i).erase m, C j s := by
            intro i hi
            have e2 : (Finset.univ.erase i).erase m = (Finset.univ.erase m).erase i := by
              rw [Finset.erase_right_comm]
            rw [e2, ← Finset.mul_prod_erase (Finset.univ.erase m) (fun j => C j s) hi, div_le_iff₀ sp,
              mul_comm (C i s)]
            exact mul_le_mul_of_nonneg_left (Cle i s sp.le)
              (Finset.prod_nonneg fun j _ => C0 j s sp.le)
          have := Finset.sum_le_sum each
          rwa [Finset.sum_const, card, nsmul_eq_mul] at this
        have De : (k:ℝ) * (D s / s) = ∑ m, c m s * ((k:ℝ) * ((∏ j ∈ Finset.univ.erase m, C j s) / s)) := by
          rw [hD]; simp only
          rw [Finset.sum_div, Finset.mul_sum]
          exact Finset.sum_congr rfl fun m _ => by ring
        rw [sw, mul_sub, De]
        have : k * E s / s^2 = (k:ℝ) * (E s / s^2) := by ring
        linarith
      rw [F2'] at le
      refine le.trans_eq ?_
      ring
  -- `e → 0`
  have bound : ∀ e ∈ Ioc 0 tau, ∫ s in e..tau, D s * (k/s) ≤ SP tau := by
    intro e he
    obtain ⟨h1, h2⟩ := key e he
    have sub : uIcc e tau ⊆ uIcc 0 tau := by
      rw [uIcc_of_le he.2, uIcc_of_le t0.le]; exact Icc_subset_Icc he.1.le le_rfl
    rw [intervalIntegral.integral_sub (I1.mono_set sub) (I2.mono_set sub)] at h1
    have S0 : 0 ≤ SP e := Finset.sum_nonneg fun i _ => Finset.prod_nonneg fun j _ => C0 j e he.1.le
    linarith
  refine ⟨I1, ?_⟩
  have c1' : ContinuousOn (fun e => ∫ s in e..tau, D s * (k/s)) (uIcc 0 tau) := by
    have := intervalIntegral.continuousOn_primitive_interval_left (a := 0) (b := tau)
      (f := fun s => D s * (k/s)) (μ := volume) (by
        first
          | exact (intervalIntegrable_iff' (by finiteness)).1 I1
          | rw [uIcc_comm]; exact (intervalIntegrable_iff' (by finiteness)).1 I1)
    first
      | exact this
      | rwa [uIcc_comm] at this
  have lim : Tendsto (fun e => ∫ s in e..tau, D s * (k/s)) (𝓝[Ioc 0 tau] 0)
      (𝓝 (∫ s in (0:ℝ)..tau, D s * (k/s))) :=
    (c1' 0 left_mem_uIcc).mono_left (nhdsWithin_mono _ (by
      rw [uIcc_of_le t0.le]; exact Ioc_subset_Icc_self))
  have ne : (𝓝[Ioc 0 tau] (0:ℝ)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioc t0.ne]
    exact ⟨le_rfl, t0.le⟩
  exact le_of_tendsto lim (eventually_nhdsWithin_of_forall bound)

end B77D
end
end IneqD


section IneqD2
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace B77D

local notation "𝕌" => (volume.restrict (Set.Ioo (0:ℝ) 1))

/-- `kappa`. -/
def kap (v : ℝ → ℝ) (k : ℕ) (z : ℝ) (t : Fin (k+1) → ℝ) : ℝ :=
  JC.rho v k z (tmax t) - ∑ i, JC.gam v k z (t i)

namespace JC
variable {v : ℝ → ℝ} {a : ℝ} (hv : JC v a) {k : ℕ} (hk : 1 ≤ k) {z : ℝ}
include hv hk

lemma meas_on {f : ℝ → ℝ} (hf : MonotoneOn f (Ioo 0 1)) :
    Measurable ((Ioo (0:ℝ) 1).indicator f) := by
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

lemma bet_meas_on : Measurable ((Ioo (0:ℝ) 1).indicator (bet v k)) :=
  hv.meas_on hk (hv.bet_mono hk).monotoneOn

/-- `gam` is jointly measurable on the types in `(0,1)`. -/
lemma gam_meas2 : Measurable (fun w : ℝ × ℝ => (Ioo (0:ℝ) 1).indicator (gam v k w.1) w.2) := by
  have rm : Measurable (fun w : ℝ × ℝ => min w.2 (tau v k w.1)) :=
    measurable_snd.min ((hv.tau_monotone v k).measurable.comp measurable_fst)
  have bm : Measurable (fun w : ℝ × ℝ => (Ioo (0:ℝ) 1).indicator (bet v k) w.2) :=
    (hv.bet_meas_on hk).comp measurable_snd
  have e : (fun w : ℝ × ℝ => (Ioo (0:ℝ) 1).indicator (gam v k w.1) w.2)
      = (Prod.snd ⁻¹' Ioo (0:ℝ) 1).indicator (fun w : ℝ × ℝ =>
        if w.1 < (Ioo (0:ℝ) 1).indicator (bet v k) w.2
        then (v w.2 - w.1) / ((v (min w.2 (tau v k w.1)) - w.1) * min w.2 (tau v k w.1))
        else 0) := by
    funext w
    by_cases h : w.2 ∈ Ioo (0:ℝ) 1
    · rw [indicator_of_mem h, indicator_of_mem (show w ∈ Prod.snd ⁻¹' Ioo (0:ℝ) 1 from h),
        indicator_of_mem h]
      rfl
    · rw [indicator_of_notMem h, indicator_of_notMem (show w ∉ Prod.snd ⁻¹' Ioo (0:ℝ) 1 from h)]
  rw [e]
  refine Measurable.indicator ?_ (measurableSet_Ioo.preimage measurable_snd)
  refine Measurable.ite (measurableSet_lt measurable_fst bm) ?_ measurable_const
  exact ((hv.meas.comp measurable_snd).sub measurable_fst).div
    (((hv.meas.comp rm).sub measurable_fst).mul rm)

lemma gam_meas (z : ℝ) : Measurable ((Ioo (0:ℝ) 1).indicator (gam v k z)) :=
  (hv.gam_meas2 hk).comp (measurable_const.prodMk measurable_id)

/-- `gam` in terms of `tau`. -/
lemma gam_tau (az : a < z) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    (t ≤ tau v k z → gam v k z t = 0) ∧
    (tau v k z < t → gam v k z t
      = (v t - z) / (v (tau v k z) - z) / tau v k z ∧ 0 < v (tau v k z) - z ∧
        v (tau v k z) - z < v t - z) := by
  have T := hv.tau_spec hk az
  have iff : t ≤ tau v k z ↔ bet v k t ≤ z := T.2 t ⟨ht.1, ht.2.le⟩
  refine ⟨fun h => if_neg (not_lt.2 (iff.1 h)), fun h => ?_⟩
  have zb : z < bet v k t := lt_of_not_ge fun c => absurd (iff.2 c) (not_le.2 h)
  obtain ⟨e, I, _, b⟩ := hv.rs_lt hk az ht zb
  rw [e] at I b
  have p : 0 < v (tau v k z) - z := by
    have := hv.bet_lt hk I; rw [b] at this; linarith
  refine ⟨?_, p, sub_lt_sub_right (hv.mono I ht h) z⟩
  unfold gam
  rw [if_pos zb, e, div_div]

lemma gam_int (az : a < z) : Integrable ((Ioo (0:ℝ) 1).indicator (gam v k z)) 𝕌 := by
  have T := hv.tau_spec hk az
  set c := tau v k z with hc
  set M := max (1 / ((v c - z) * c)) 0 with hM
  refine Integrable.mono' (g := fun t => M * (|v t| + |z|))
    (((Integrable.abs hv.int).add (integrable_const |z|)).const_mul M)
    (hv.gam_meas hk z).aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => ?_)
  rw [indicator_of_mem ht, Real.norm_eq_abs, abs_of_nonneg (hv.gam_nonneg hk az ht)]
  have nn : 0 ≤ M * (|v t| + |z|) := mul_nonneg (le_max_right _ _) (by positivity)
  rcases le_or_gt t c with h | h
  · rw [(hv.gam_tau hk az ht).1 h]; exact nn
  obtain ⟨e, p, q⟩ := (hv.gam_tau hk az ht).2 h
  rw [e, div_div]
  have vt : v t - z ≤ |v t| + |z| := by
    have := le_abs_self (v t); have := neg_abs_le z; linarith
  calc (v t - z) / ((v c - z) * c) = (1 / ((v c - z) * c)) * (v t - z) := by ring
    _ ≤ M * (|v t| + |z|) :=
        mul_le_mul (le_max_left _ _) vt (p.trans q).le (le_max_right _ _)

/-- **(P)**, with what equality forces. -/
theorem ineqP (az : a < z) (c : Fin (k+1) → ℝ → ℝ) (cm : ∀ i, Measurable (c i))
    (c0 : ∀ i t, 0 ≤ c i t) (c1 : ∀ i t, c i t ≤ 1) (m : Fin (k+1) → ℝ)
    (hm : ∀ i, m i = ∫ t, c i t ∂𝕌) :
    Integrable (fun t => (∏ i, c i (t i)) * kap v k z t) (Measure.pi fun _ => 𝕌) ∧
      ∫ t, (∏ i, c i (t i)) * kap v k z t ∂(Measure.pi fun _ => 𝕌)
        ≤ ∑ i, ∏ j ∈ Finset.univ.erase i, m j ∧
      (∫ t, (∏ i, c i (t i)) * kap v k z t ∂(Measure.pi fun _ => 𝕌)
          = ∑ i, ∏ j ∈ Finset.univ.erase i, m j →
        ∀ i, 0 < m i - ∫ t in (0:ℝ)..(tau v k z), c i t →
          (∏ j ∈ Finset.univ.erase i, m j) = 0 ∨
          (∏ j ∈ Finset.univ.erase i, m j) = (tau v k z)^k) := by
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  have T := hv.tau_spec hk az
  set σ := tau v k z with hσ
  have s0 : 0 < σ := T.1.1
  have s1 : σ ≤ 1 := T.1.2
  set P := Measure.pi fun _ : Fin (k+1) => 𝕌 with hP
  set W : (Fin (k+1) → ℝ) → ℝ := fun t => ∏ i, c i (t i) with hW
  have Wm : Measurable W := Finset.measurable_fun_prod _ fun i _ => (cm i).comp (measurable_pi_apply i)
  have W0 : ∀ t, 0 ≤ W t := fun t => Finset.prod_nonneg fun i _ => c0 i _
  have W1 : ∀ t, W t ≤ 1 := fun t => Finset.prod_le_one₀ (fun i _ => c0 i _) fun i _ => c1 i _
  have types : ∀ᵐ t ∂P, ∀ i, t i ∈ Ioo (0:ℝ) 1 := ae_all_iff.2 fun i =>
    (measurePreserving_eval (fun _ : Fin (k+1) => 𝕌) i).quasiMeasurePreserving.ae
      (ae_restrict_mem measurableSet_Ioo)
  -- the pieces
  set g := (Ioo (0:ℝ) 1).indicator (gam v k z) with hg
  have gm := hv.gam_meas hk z
  have gi : ∀ i : Fin (k+1), Integrable (fun t => g (t i)) P := fun i =>
    (measurePreserving_eval (fun _ : Fin (k+1) => 𝕌) i).integrable_comp_of_integrable
      (hv.gam_int hk az)
  have g0 : ∀ s, 0 ≤ g s := fun s => indicator_apply_nonneg fun h => hv.gam_nonneg hk az h
  set f1 : ℝ → ℝ := (Iic σ).indicator (fun s => k/s) with hf1
  have f1m : Measurable f1 := (measurable_const.div measurable_id).indicator measurableSet_Iic
  have tmI : ∀ t : Fin (k+1) → ℝ, (∀ i, t i ∈ Ioo (0:ℝ) 1) → tmax t ∈ Ioo (0:ℝ) 1 := by
    intro t ht
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin (k+1))) t
    unfold tmax; rw [hj]; exact ht j
  have le_tm : ∀ (t : Fin (k+1) → ℝ) i, t i ≤ tmax t := fun t i =>
    Finset.le_sup' t (Finset.mem_univ i)
  have i01 : (0 : Fin (k+1)) ≠ Fin.last k := by
    intro e
    have := congrArg Fin.val e
    simp at this; omega
  -- integrability of `W * f1(tmax)`
  have f1i : Integrable (fun t => W t * f1 (tmax t)) P := by
    set h : ℝ → ℝ := fun s => s ^ (-(1/2 : ℝ)) with hh
    have hi : Integrable h 𝕌 := by
      have := intervalIntegral.intervalIntegrable_rpow' (a := (0:ℝ)) (b := 1)
        (r := -(1/2 : ℝ)) (by norm_num)
      exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 this
    set F : Fin (k+1) → ℝ → ℝ := fun i => if i = 0 ∨ i = Fin.last k then h else fun _ => 1 with hF
    have Fi : Integrable (fun t : Fin (k+1) → ℝ => ∏ i, F i (t i)) P := by
      refine Integrable.fintype_prod (f := F) fun i => ?_
      simp only [hF]; split
      · exact hi
      · exact integrable_const 1
    refine Integrable.mono' (Fi.const_mul (k:ℝ)) (Wm.mul (f1m.comp tmax_meas)).aestronglyMeasurable ?_
    filter_upwards [types] with t ht
    have tm := tmI t ht
    have pr : ∏ i, F i (t i) = h (t 0) * h (t (Fin.last k)) := by
      rw [← Finset.prod_subset (Finset.subset_univ {0, Fin.last k}), Finset.prod_pair i01]
      · simp only [hF, true_or, or_true, if_true]
      · intro i _ hi'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi'
        simp only [hF, if_neg hi']
    have f10 : 0 ≤ f1 (tmax t) :=
      indicator_apply_nonneg fun _ => div_nonneg k0.le tm.1.le
    have le : f1 (tmax t) ≤ k * (h (t 0) * h (t (Fin.last k))) := by
      refine indicator_apply_le' (fun _ => ?_) (fun _ => ?_)
      swap
      · exact mul_nonneg k0.le (mul_nonneg (Real.rpow_nonneg (ht _).1.le _)
          (Real.rpow_nonneg (ht _).1.le _))
      rw [div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ k0.le
      have e : (tmax t)⁻¹ = (tmax t) ^ (-(1/2:ℝ)) * (tmax t) ^ (-(1/2:ℝ)) := by
        rw [← Real.rpow_add tm.1, ← Real.rpow_neg_one]; norm_num
      rw [e]
      exact mul_le_mul
        (Real.rpow_le_rpow_of_nonpos (ht _).1 (le_tm t 0) (by norm_num))
        (Real.rpow_le_rpow_of_nonpos (ht _).1 (le_tm t _) (by norm_num))
        (Real.rpow_nonneg tm.1.le _) (Real.rpow_nonneg (ht _).1.le _)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (W0 t) f10), pr]
    exact (mul_le_of_le_one_left f10 (W1 t)).trans le
  -- `R ≥ 0`
  set n : (Fin (k+1) → ℝ) → ℕ := fun t => (Finset.univ.filter fun i => σ < t i).card with hn
  set R : (Fin (k+1) → ℝ) → ℝ := fun t =>
    σ * (∑ i, g (t i) - g (tmax t)) - ((n t : ℝ) - (Ioi σ).indicator (fun _ => 1) (tmax t)) with hR
  have Rkey : ∀ t : Fin (k+1) → ℝ, (∀ i, t i ∈ Ioo (0:ℝ) 1) → 0 ≤ R t ∧
      ∀ i j : Fin (k+1), i ≠ j → σ < t i → σ < t j → 0 < R t := by
    intro t ht
    obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin (k+1))) t
    have tp : tmax t = t p := hp
    set U : Fin (k+1) → ℝ := fun i => if σ < t i then σ * g (t i) - 1 else 0 with hU
    have Upos : ∀ i, σ < t i → 0 < U i := by
      intro i hi
      obtain ⟨e, q, r⟩ := (hv.gam_tau hk az (ht i)).2 hi
      have : 1 < (v (t i) - z) / (v σ - z) := (one_lt_div q).2 r
      simp only [hU, if_pos hi, hg, indicator_of_mem (ht i), e]
      rw [mul_div_cancel₀ _ s0.ne']; linarith
    have U0 : ∀ i, 0 ≤ U i := fun i => by
      by_cases h : σ < t i
      · exact (Upos i h).le
      · simp only [hU, if_neg h, le_refl]
    have sum : ∀ i, σ * g (t i) = U i + (if σ < t i then 1 else 0) := by
      intro i
      by_cases h : σ < t i
      · simp only [hU, if_pos h]; ring
      · simp only [hU, if_neg h, add_zero, hg, indicator_of_mem (ht i),
          (hv.gam_tau hk az (ht i)).1 (not_lt.1 h), mul_zero]
    have Re : R t = ∑ i ∈ Finset.univ.erase p, U i := by
      have S : σ * ∑ i, g (t i) = ∑ i, U i + (n t : ℝ) := by
        rw [Finset.mul_sum]
        simp only [sum, Finset.sum_add_distrib, Finset.sum_boole, hn]
      have i1 : (Ioi σ).indicator (fun _ => (1:ℝ)) (t p) = if σ < t p then 1 else 0 := by
        simp only [indicator_apply, mem_Ioi]
      have tg : σ * g (tmax t) = U p + (if σ < t p then 1 else 0) := by rw [tp]; exact sum p
      have E := Finset.add_sum_erase Finset.univ U (Finset.mem_univ p)
      simp only [hR]
      rw [mul_sub, S, tg, tp, i1, ← E]; ring
    rw [Re]
    refine ⟨Finset.sum_nonneg fun i _ => U0 i, fun i j ij hi hj => ?_⟩
    obtain ⟨q, qp, hq⟩ : ∃ q, q ≠ p ∧ σ < t q := by
      by_cases c : i = p
      · exact ⟨j, fun e => ij (c.trans e.symm), hj⟩
      · exact ⟨i, c, hi⟩
    exact (Upos q hq).trans_le (Finset.single_le_sum (fun i _ => U0 i)
      (Finset.mem_erase.2 ⟨qp, Finset.mem_univ _⟩))
  -- marginals
  set aa : Fin (k+1) → ℝ := fun i => ∫ t in (0:ℝ)..σ, c i t with haa
  have ci : ∀ i, Integrable (c i) 𝕌 := fun i =>
    Integrable.of_bound (cm i).aestronglyMeasurable 1 (ae_of_all _ fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (c0 i t)]; exact c1 i t)
  have m0 : ∀ i, 0 ≤ m i := fun i => (hm i) ▸ integral_nonneg fun t => c0 i t
  have cut : ∀ i, ∫ t, (Iic σ).indicator (c i) t ∂𝕌 = aa i := by
    intro i
    have e : Iic σ ∩ Ioo (0:ℝ) 1 =ᵐ[volume] Ioc 0 σ := by
      have : ∀ᵐ x : ℝ, x ≠ 1 := by simp [ae_iff, measure_singleton]
      refine eventuallyEq_set.2 (this.mono fun x x1 => ?_)
      simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_Ioc]
      exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, lt_of_le_of_ne (h.2.trans s1) x1⟩⟩
    rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      Measure.restrict_congr_set e, ← intervalIntegral.integral_of_le s0.le]
  have a0 : ∀ i, 0 ≤ aa i := fun i =>
    intervalIntegral.integral_nonneg s0.le fun t _ => c0 i t
  have am : ∀ i, aa i ≤ m i := by
    intro i
    rw [← cut, hm]
    exact integral_mono ((ci i).indicator measurableSet_Iic) (ci i) fun t =>
      indicator_apply_le' (fun _ => le_rfl) (fun _ => c0 i t)
  have aσ : ∀ i, aa i ≤ σ := by
    intro i
    have ii : IntervalIntegrable (c i) volume 0 σ :=
      (intervalIntegrable_const (c := (1:ℝ))).mono_fun' (cm i).aestronglyMeasurable
        (ae_of_all _ fun t => by
          show ‖c i t‖ ≤ 1
          rw [Real.norm_eq_abs, abs_of_nonneg (c0 i t)]; exact c1 i t)
    refine (intervalIntegral.integral_mono_on s0.le ii intervalIntegrable_const
      (g := fun _ => (1:ℝ)) fun u _ => c1 i u).trans_eq ?_
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  set M : Fin (k+1) → ℝ := fun i => ∏ j ∈ Finset.univ.erase i, m j with hMM
  set A : Fin (k+1) → ℝ := fun i => ∏ j ∈ Finset.univ.erase i, aa j with hAA
  have AM : ∀ i, A i ≤ M i := fun i => Finset.prod_le_prod₀ (fun j _ => a0 j) fun j _ => am j
  -- the integrals of `W 1{t_i ≤ σ}` and `W 1{tmax ≤ σ}`
  set cutc : Fin (k+1) → ℝ → ℝ := fun i => (Iic σ).indicator (c i) with hcc
  set Wi : Fin (k+1) → (Fin (k+1) → ℝ) → ℝ := fun i t =>
    ∏ j, (Function.update c i (cutc i)) j (t j) with hWi
  have prod_int : ∀ f : Fin (k+1) → ℝ → ℝ, ∫ t, ∏ j, f j (t j) ∂P = ∏ j, ∫ s, f j s ∂𝕌 :=
    fun f => integral_fintype_prod_eq_prod (𝕜 := ℝ) f
  have Ii : ∀ i, ∫ t, Wi i t ∂P = aa i * M i := by
    intro i
    simp only [hWi]
    rw [prod_int, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    · rw [Function.update_self]; exact cut i
    · exact Finset.prod_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj), hm]
  set Wa : (Fin (k+1) → ℝ) → ℝ := fun t => ∏ j, cutc j (t j) with hWa
  have Ia : ∫ t, Wa t ∂P = ∏ j, aa j := by
    simp only [hWa]; rw [prod_int]
    exact Finset.prod_congr rfl fun j _ => cut j
  have bdd : ∀ f : (Fin (k+1) → ℝ) → ℝ, Measurable f → (∀ t, 0 ≤ f t) → (∀ t, f t ≤ 1) →
      Integrable f P := fun f fm f0 f1' =>
    Integrable.of_bound fm.aestronglyMeasurable 1 (ae_of_all _ fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (f0 t)]; exact f1' t)
  have cc0 : ∀ j s, 0 ≤ cutc j s := fun j s => indicator_apply_nonneg fun _ => c0 j s
  have cc1 : ∀ j s, cutc j s ≤ 1 := fun j s =>
    indicator_apply_le' (fun _ => c1 j s) (fun _ => zero_le_one)
  have ccm : ∀ j, Measurable (cutc j) := fun j => (cm j).indicator measurableSet_Iic
  have upd : ∀ i j, (∀ s, 0 ≤ Function.update c i (cutc i) j s) ∧
      (∀ s, Function.update c i (cutc i) j s ≤ 1) ∧ Measurable (Function.update c i (cutc i) j) := by
    intro i j
    by_cases h : j = i
    · subst h; rw [Function.update_self]; exact ⟨cc0 _, cc1 _, ccm _⟩
    · rw [Function.update_of_ne h]; exact ⟨c0 j, c1 j, cm j⟩
  have Wii : ∀ i, Integrable (Wi i) P := fun i => bdd _
    (Finset.measurable_fun_prod _ fun j _ => (upd i j).2.2.comp (measurable_pi_apply j))
    (fun t => Finset.prod_nonneg fun j _ => (upd i j).1 _)
    (fun t => Finset.prod_le_one₀ (fun j _ => (upd i j).1 _) fun j _ => (upd i j).2.1 _)
  have Wai : Integrable Wa P := bdd _
    (Finset.measurable_fun_prod _ fun j _ => (ccm j).comp (measurable_pi_apply j))
    (fun t => Finset.prod_nonneg fun j _ => cc0 j _)
    (fun t => Finset.prod_le_one₀ (fun j _ => cc0 j _) fun j _ => cc1 j _)
  -- the pointwise identity
  have gtm : ∀ t : Fin (k+1) → ℝ, (∀ i, t i ∈ Ioo (0:ℝ) 1) → g (tmax t) ≤ ∑ i, g (t i) := by
    intro t _
    obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin (k+1))) t
    unfold tmax; rw [hp]
    exact Finset.single_le_sum (f := fun i => g (t i)) (fun i _ => g0 _) (Finset.mem_univ p)
  have point : ∀ᵐ t ∂P, W t * kap v k z t
      = (W t * f1 (tmax t) + (1/σ) * ∑ i, (Wi i t - Wa t)) - (1/σ) * (W t * R t) := by
    filter_upwards [types] with t ht
    have tm := tmI t ht
    have kp : kap v k z t = k / min (tmax t) σ + g (tmax t) - ∑ i, g (t i) := by
      unfold kap rho rs
      rw [← hσ, hg, indicator_of_mem tm]
      congr 1
      exact Finset.sum_congr rfl fun i _ => (indicator_of_mem (ht i) _).symm
    have WiE : ∀ i, Wi i t = if t i ≤ σ then W t else 0 := by
      intro i
      simp only [hWi, hW]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ (fun j => c j (t j)) (Finset.mem_univ i),
        Function.update_self, Finset.prod_congr rfl (g := fun j => c j (t j)) fun j hj => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]
      by_cases h : t i ≤ σ
      · rw [if_pos h, hcc]; simp only [indicator_of_mem (show t i ∈ Iic σ from h)]
      · rw [if_neg h, hcc]; simp only [indicator_of_notMem (show t i ∉ Iic σ from h), zero_mul]
    have WaE : Wa t = if tmax t ≤ σ then W t else 0 := by
      by_cases h : tmax t ≤ σ
      · rw [if_pos h]
        exact Finset.prod_congr rfl fun j _ =>
          indicator_of_mem (show t j ∈ Iic σ from (le_tm t j).trans h) _
      · rw [if_neg h]
        obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin (k+1))) t
        have tp : tmax t = t p := hp
        exact Finset.prod_eq_zero (Finset.mem_univ p)
          (indicator_of_notMem (show t p ∉ Iic σ from tp ▸ h) _)
    have cnt : (∑ i, (Wi i t - Wa t))
        = W t * (((k:ℝ)+1 - n t) - ((k:ℝ)+1) * (if tmax t ≤ σ then 1 else 0)) := by
      have e : (∑ i, Wi i t) = W t * ((k:ℝ)+1 - n t) := by
        simp only [WiE]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          mul_comm]
        congr 1
        have := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => σ < t i)
        have c2 : (Finset.univ.filter fun i => ¬ σ < t i) = Finset.univ.filter fun i => t i ≤ σ :=
          Finset.filter_congr fun i _ => not_lt
        rw [c2, Finset.card_univ, Fintype.card_fin] at this
        have := congrArg (fun x : ℕ => (x:ℝ)) this
        push_cast at this
        simp only [hn]; linarith
      rw [Finset.sum_sub_distrib, e, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, WaE]
      split <;> push_cast <;> ring
    rw [kp, cnt]
    simp only [hR, hf1]
    rcases le_or_gt (tmax t) σ with h | h
    · have n0 : n t = 0 := Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun i _ =>
        not_lt.2 ((le_tm t i).trans h))
      rw [min_eq_left h, indicator_of_mem (show tmax t ∈ Iic σ from h),
        indicator_of_notMem (show tmax t ∉ Ioi σ from not_lt.2 h), if_pos h, n0]
      have := tm.1.ne'
      have := s0.ne'
      push_cast
      field_simp
      ring
    · rw [min_eq_right h.le, indicator_of_notMem (show tmax t ∉ Iic σ from not_le.2 h),
        indicator_of_mem (show tmax t ∈ Ioi σ from h), if_neg (not_le.2 h)]
      have := s0.ne'
      field_simp
      ring
  -- integrability
  have kapm : Measurable (fun t => W t * (k / min (tmax t) σ + g (tmax t) - ∑ i, g (t i))) :=
    Wm.mul (((measurable_const.div (tmax_meas.min measurable_const)).add
      (gm.comp tmax_meas)).sub (Finset.measurable_fun_sum _ fun i _ =>
        gm.comp (measurable_pi_apply i)))
  have gtmi : Integrable (fun t => g (tmax t)) P := by
    refine Integrable.mono' (g := fun t => ∑ i, g (t i)) (integrable_finsetSum _ fun i _ => gi i)
      (gm.comp tmax_meas).aestronglyMeasurable (types.mono fun t ht => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (g0 _)]; exact gtm t ht
  have WR : Integrable (fun t => W t * R t) P := by
    have nm : Measurable (fun t => (n t : ℝ)) := by
      have e : (fun t => (n t : ℝ)) = fun t => ∑ i, if σ < t i then (1:ℝ) else 0 := by
        funext t; simp only [hn, Finset.sum_boole]
      rw [e]
      exact Finset.measurable_fun_sum _ fun i _ => Measurable.ite
        (measurableSet_lt measurable_const (measurable_pi_apply i)) measurable_const
        measurable_const
    have Rm : Measurable R := (measurable_const.mul ((Finset.measurable_fun_sum _ fun i _ =>
      gm.comp (measurable_pi_apply i)).sub (gm.comp tmax_meas))).sub
      (nm.sub ((measurable_const.indicator measurableSet_Ioi).comp tmax_meas))
    refine Integrable.mono' (g := fun t => σ * ∑ i, g (t i) + 1)
      (((integrable_finsetSum _ fun i _ => gi i).const_mul σ).add (integrable_const 1))
      (Wm.mul Rm).aestronglyMeasurable (types.mono fun t ht => ?_)
    have R0 := (Rkey t ht).1
    have le : R t ≤ σ * ∑ i, g (t i) + 1 := by
      have a1 : (Ioi σ).indicator (fun _ => (1:ℝ)) (tmax t) ≤ 1 :=
        indicator_apply_le' (fun _ => le_rfl) (fun _ => zero_le_one)
      have a2 := mul_nonneg s0.le (g0 (tmax t))
      have a3 : (0:ℝ) ≤ n t := Nat.cast_nonneg _
      simp only [hR]; rw [mul_sub]; linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (W0 t) R0)]
    exact (mul_le_of_le_one_left R0 (W1 t)).trans le
  have sumi : Integrable (fun t => (1/σ) * ∑ i, (Wi i t - Wa t)) P :=
    (integrable_finsetSum _ fun i _ => (Wii i).sub Wai).const_mul _
  have integ : Integrable (fun t => W t * kap v k z t) P :=
    ((f1i.add sumi).sub (WR.const_mul (1/σ))).congr (point.mono fun t h => h.symm)
  -- the first term
  have F1 := first_term hk c cm c0 c1 s0
  have I1 : ∫ t, W t * f1 (tmax t) ∂P ≤ ∑ i, A i := by
    rw [max_law c cm c0 c1 f1 f1m]
    have e : ∫ s in Ioo (0:ℝ) 1, (∑ i, c i s * ∏ j ∈ Finset.univ.erase i,
          ∫ u in (0:ℝ)..s, c j u) * f1 s
        = ∫ s in (0:ℝ)..σ, (∑ i, c i s * ∏ j ∈ Finset.univ.erase i,
          ∫ u in (0:ℝ)..s, c j u) * (k/s) := by
      have q : ∀ s, (∑ i, c i s * ∏ j ∈ Finset.univ.erase i, ∫ u in (0:ℝ)..s, c j u) * f1 s
          = (Iic σ).indicator (fun s => (∑ i, c i s * ∏ j ∈ Finset.univ.erase i,
            ∫ u in (0:ℝ)..s, c j u) * (k/s)) s := by
        intro s
        by_cases h : s ∈ Iic σ
        · rw [indicator_of_mem h, hf1, indicator_of_mem h]
        · rw [indicator_of_notMem h, hf1, indicator_of_notMem h, mul_zero]
      have e : Iic σ ∩ Ioo (0:ℝ) 1 =ᵐ[volume] Ioc 0 σ := by
        have : ∀ᵐ x : ℝ, x ≠ 1 := by simp [ae_iff, measure_singleton]
        refine eventuallyEq_set.2 (this.mono fun x x1 => ?_)
        simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_Ioc]
        exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, lt_of_le_of_ne (h.2.trans s1) x1⟩⟩
      simp only [q]
      rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
        Measure.restrict_congr_set e, ← intervalIntegral.integral_of_le s0.le]
    rw [e]; exact F1.2
  have I2 : ∫ t, (1/σ) * ∑ i, (Wi i t - Wa t) ∂P = ∑ i, aa i * (M i - A i) / σ := by
    rw [integral_const_mul, integral_finsetSum _ fun i _ => by exact (Wii i).sub Wai,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : ∏ j, aa j = aa i * A i :=
      (Finset.mul_prod_erase Finset.univ aa (Finset.mem_univ i)).symm
    rw [integral_sub (Wii i) Wai, Ii, Ia, e]; ring
  have each : ∀ i, aa i * (M i - A i) / σ ≤ M i - A i := by
    intro i
    rw [div_le_iff₀ s0, mul_comm (M i - A i)]
    exact mul_le_mul_of_nonneg_right (aσ i) (sub_nonneg.2 (AM i))
  have I3 : 0 ≤ ∫ t, W t * R t ∂P :=
    integral_nonneg_of_ae (types.mono fun t ht => mul_nonneg (W0 t) (Rkey t ht).1)
  have val : ∫ t, W t * kap v k z t ∂P
      = (∫ t, W t * f1 (tmax t) ∂P) + (∑ i, aa i * (M i - A i) / σ)
        - (1/σ) * ∫ t, W t * R t ∂P := by
    rw [integral_congr_ae point, integral_sub (by exact f1i.add sumi) (WR.const_mul _),
      integral_add f1i sumi, I2, integral_const_mul]
  have sumM : ∑ i, M i = ∑ i, A i + ∑ i, (M i - A i) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  have le2 : ∑ i, aa i * (M i - A i) / σ ≤ ∑ i, (M i - A i) := Finset.sum_le_sum fun i _ => each i
  have R' : 0 ≤ (1/σ) * ∫ t, W t * R t ∂P := mul_nonneg (one_div_nonneg.2 s0.le) I3
  refine ⟨integ, ?_, fun eq i di => ?_⟩
  · show ∫ t, W t * kap v k z t ∂P ≤ ∑ i, M i
    rw [val, sumM]; linarith
  change ∫ t, W t * kap v k z t ∂P = ∑ i, M i at eq
  rw [val, sumM] at eq
  have R0' : ∫ t, W t * R t ∂P = 0 := by
    have : (1/σ) * ∫ t, W t * R t ∂P = 0 := le_antisymm (by linarith) R'
    exact (mul_eq_zero.1 this).resolve_left (one_div_pos.2 s0).ne'
  have eqi : ∀ i, aa i * (M i - A i) / σ = M i - A i := by
    have s : ∑ i, aa i * (M i - A i) / σ = ∑ i, (M i - A i) := by linarith
    exact fun i => (Finset.sum_eq_sum_iff_of_le fun i _ => each i).1 s i (Finset.mem_univ i)
  change M i = 0 ∨ M i = σ^k
  by_cases Mz : M i = 0
  · exact Or.inl Mz
  right
  have di' : 0 < m i - aa i := di
  have mpos : ∀ l, 0 < m l := by
    intro l
    refine lt_of_le_of_ne (m0 l) (Ne.symm fun h => ?_)
    by_cases c' : l = i
    · rw [← c', h] at di'; have := a0 l; linarith
    · exact Mz (Finset.prod_eq_zero (Finset.mem_erase.2 ⟨c', Finset.mem_univ _⟩) h)
  -- `R = 0` forces `d_j = 0`
  have dj : ∀ j, j ≠ i → aa j = m j := by
    intro j ji
    refine le_antisymm (am j) (not_lt.1 fun dlt => ?_)
    set f : Fin (k+1) → ℝ → ℝ := fun l =>
      if l = i ∨ l = j then (Ioi σ).indicator (c l) else c l with hf
    have fpos : ∀ l s, 0 ≤ f l s := fun l s => by
      simp only [hf]; split
      · exact indicator_apply_nonneg fun _ => c0 l s
      · exact c0 l s
    have intf : ∀ l, 0 < ∫ s, f l s ∂𝕌 := by
      intro l
      have high : ∀ l, ∫ s, (Ioi σ).indicator (c l) s ∂𝕌 = m l - aa l := by
        intro l
        have e : (Ioi σ).indicator (c l) = fun s => c l s - (Iic σ).indicator (c l) s := by
          funext s
          by_cases h : σ < s
          · rw [indicator_of_mem (show s ∈ Ioi σ from h),
              indicator_of_notMem (show s ∉ Iic σ from not_le.2 h), sub_zero]
          · rw [indicator_of_notMem (show s ∉ Ioi σ from h),
              indicator_of_mem (show s ∈ Iic σ from not_lt.1 h), sub_self]
        rw [e, integral_sub (ci l) ((ci l).indicator measurableSet_Iic), cut, hm]
      simp only [hf]; split
      · rename_i h
        rw [high]
        rcases h with rfl | rfl
        · exact di'
        · linarith
      · rw [← hm]; exact mpos l
    have prodpos : 0 < ∫ t, ∏ l, f l (t l) ∂P := by
      rw [prod_int]; exact Finset.prod_pos fun l _ => intf l
    have z0 : ∀ᵐ t ∂P, W t * R t = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (types.mono fun t ht => mul_nonneg (W0 t) (Rkey t ht).1)
        WR).1 R0'
    have : ∫ t, ∏ l, f l (t l) ∂P = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [z0, types] with t h ht
      show ∏ l, f l (t l) = 0
      by_contra nz
      have each : ∀ l, f l (t l) ≠ 0 := fun l h0 => nz (Finset.prod_eq_zero (Finset.mem_univ l) h0)
      have cnz : ∀ l, c l (t l) ≠ 0 := by
        intro l h0
        refine each l ?_
        simp only [hf]; split
        · exact indicator_apply_eq_zero.2 fun _ => h0
        · exact h0
      have big : ∀ l, l = i ∨ l = j → σ < t l := by
        intro l hl
        by_contra c'
        refine each l ?_
        simp only [hf, if_pos hl]
        exact indicator_of_notMem (show t l ∉ Ioi σ from c') _
      have Rp := (Rkey t ht).2 i j ji.symm (big i (Or.inl rfl)) (big j (Or.inr rfl))
      have Wp : W t ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => cnz l
      exact (mul_ne_zero Wp Rp.ne') h
    exact prodpos.ne' this
  have aj : ∀ j, j ≠ i → m j = σ := by
    intro j ji
    have e1 : M j = (∏ l ∈ (Finset.univ.erase j).erase i, m l) * m i := by
      rw [hMM, mul_comm]
      exact (Finset.mul_prod_erase _ m (Finset.mem_erase.2 ⟨ji.symm, Finset.mem_univ _⟩)).symm
    have e2 : A j = (∏ l ∈ (Finset.univ.erase j).erase i, m l) * aa i := by
      rw [mul_comm]
      have E := (Finset.mul_prod_erase (Finset.univ.erase j) aa
        (Finset.mem_erase.2 ⟨ji.symm, Finset.mem_univ i⟩)).symm
      simp only [hAA]; rw [E]
      congr 1
      exact Finset.prod_congr rfl fun l hl => dj l (Finset.ne_of_mem_erase hl)
    have pos : 0 < M j - A j := by
      rw [e1, e2, ← mul_sub]
      exact mul_pos (Finset.prod_pos fun l _ => mpos l) di'
    have E := eqi j
    rw [div_eq_iff s0.ne', mul_comm (M j - A j)] at E
    have := mul_right_cancel₀ pos.ne' E
    rw [← dj j ji]; exact this
  show ∏ j ∈ Finset.univ.erase i, m j = σ^k
  rw [Finset.prod_congr rfl (g := fun _ => σ) fun j hj => aj j (Finset.ne_of_mem_erase hj),
    Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin, Nat.add_sub_cancel]

end JC
end B77D
end
end IneqD2

section LawD
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace B77D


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

end B77D
end
end LawD



section PlayC
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace B77D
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

/-- a winner does not bid above its value. -/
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

/-- fixed bids. -/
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

/-- the price is above `a`. -/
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

/-- `p > a` almost surely. -/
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



end B77D
end
end PlayC


section PriceB
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace B77D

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

end B77D
end
end PriceB


section PriceC
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace B77D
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

/-- the inequality for `mu`. -/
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

end B77D
end
end PriceC


/-! ## the price bound along a sequence of scales -/
section PriceD
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace B77D
open B73 B77

variable {k : ℕ} {S R : Type*} [MeasurableSpace S] [MeasurableSpace R]
  (G : Rule k S R) (σ : Measure S) (ρ : Measure R)
  [IsProbabilityMeasure σ] [IsProbabilityMeasure ρ]
variable {a : ℝ} {v : ℝ → ℝ}

/-- `X(m) = E v(m Y) - a`, `Y = U^{(k+1)/k}`. -/
def Xs (v : ℝ → ℝ) (a : ℝ) (k : ℕ) (m : ℝ) : ℝ :=
  ∫ y in Ioo (0:ℝ) 1, (v (m * y ^ (((k:ℝ)+1)/k)) - a)

lemma Xs_eq (hk : 1 ≤ k) {s : ℝ} (s0 : 0 < s) :
    Xs v a k s = (k:ℝ) / ((k:ℝ)+1) * s ^ (-((k:ℝ) / ((k:ℝ)+1)))
      * ∫ r in (0:ℝ)..s, (v r - a) * r ^ (-(1 / ((k:ℝ)+1))) := by
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  have N0 : (0:ℝ) < (k:ℝ)+1 := by positivity
  set p : ℝ := ((k:ℝ)+1)/k with hp
  have p0 : 0 < p := div_pos N0 k0
  set c : ℝ := s ^ ((k:ℝ) / ((k:ℝ)+1)) with hc
  have c0 : 0 < c := Real.rpow_pos_of_pos s0 _
  have cp : c ^ p = s := by
    rw [hc, ← Real.rpow_mul s0.le, hp]
    have : (k:ℝ) / ((k:ℝ)+1) * (((k:ℝ)+1)/k) = 1 := by
      have := k0.ne'; have := N0.ne'; field_simp
    rw [this, Real.rpow_one]
  set W : ℝ → ℝ := fun r => (v r - a) * r ^ (-(1 / ((k:ℝ)+1))) with hW
  have sub := integral_comp_rpow_Ioi (E := ℝ) ((Iio s).indicator W) p0.ne'
  have R : ∫ r in Ioi (0:ℝ), (Iio s).indicator W r = ∫ r in (0:ℝ)..s, W r := by
    rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le s0.le]
  have L : ∫ x in Ioi (0:ℝ), (|p| * x ^ (p - 1)) • (Iio s).indicator W (x ^ p)
      = p * ∫ x in (0:ℝ)..c, (v (x ^ p) - a) := by
    have e : ∀ x ∈ Ioi (0:ℝ), (|p| * x ^ (p - 1)) • (Iio s).indicator W (x ^ p)
        = (Iio c).indicator (fun x => p * (v (x ^ p) - a)) x := by
      intro x (hx : 0 < x)
      have iff : x ^ p < s ↔ x < c := by
        rw [← cp]; exact Real.rpow_lt_rpow_iff hx.le c0.le p0
      by_cases h : x < c
      · rw [indicator_of_mem (show x ^ p ∈ Iio s from iff.2 h),
          indicator_of_mem (show x ∈ Iio c from h), smul_eq_mul, abs_of_pos p0, hW]
        simp only
        have e1 : (x ^ p) ^ (-(1 / ((k:ℝ)+1))) = (x ^ (p-1))⁻¹ := by
          rw [← Real.rpow_mul hx.le, ← Real.rpow_neg hx.le]
          congr 1
          have := k0.ne'; have := N0.ne'
          rw [hp]; field_simp; ring
        rw [e1]
        have := (Real.rpow_pos_of_pos hx (p-1)).ne'
        field_simp
      · rw [indicator_of_notMem (show x ^ p ∉ Iio s from mt iff.1 h),
          indicator_of_notMem (show x ∉ Iio c from h), smul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi e, setIntegral_indicator measurableSet_Iio,
      Ioi_inter_Iio, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le c0.le,
      intervalIntegral.integral_const_mul]
  rw [L, R] at sub
  have scale : ∫ x in (0:ℝ)..c, (v (x ^ p) - a) = c * Xs v a k s := by
    have h := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := 1)
      (f := fun x => v (x ^ p) - a) c
    rw [mul_zero, mul_one] at h
    rw [← h]
    unfold Xs
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, ← hp]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
    show v ((c * y) ^ p) - a = v (s * y ^ p) - a
    rw [Real.mul_rpow c0.le hy.1.le, cp]
  rw [scale] at sub
  rw [← sub, Real.rpow_neg s0.le, ← hc, hp]
  have := k0.ne'; have := N0.ne'; have := c0.ne'
  field_simp

lemma ys_int (hk : 1 ≤ k) (hv : JC v a) {m : ℝ} (m0 : 0 < m) (m1 : m < 1) :
    IntegrableOn (fun y => v (m * y ^ (((k:ℝ)+1)/k)) - a) (Ioo 0 1) ∧
      ∀ y ∈ Ioo (0:ℝ) 1, m * y ^ (((k:ℝ)+1)/k) ∈ Ioo (0:ℝ) 1 ∧ m * y ^ (((k:ℝ)+1)/k) ≤ m := by
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  have p0 : (0:ℝ) < ((k:ℝ)+1)/k := div_pos (by positivity) k0
  have mem : ∀ y ∈ Ioo (0:ℝ) 1, m * y ^ (((k:ℝ)+1)/k) ∈ Ioo (0:ℝ) 1
      ∧ m * y ^ (((k:ℝ)+1)/k) ≤ m := by
    intro y hy
    have le : m * y ^ (((k:ℝ)+1)/k) ≤ m :=
      mul_le_of_le_one_right m0.le (Real.rpow_le_one hy.1.le hy.2.le p0.le)
    exact ⟨⟨mul_pos m0 (Real.rpow_pos_of_pos hy.1 _), le.trans_lt m1⟩, le⟩
  refine ⟨?_, mem⟩
  have mm : Measurable (fun y : ℝ => v (m * y ^ (((k:ℝ)+1)/k)) - a) :=
    (hv.meas.comp (measurable_const.mul (measurable_id.pow_const _))).sub_const a
  refine Integrable.of_bound mm.aestronglyMeasurable (v m - a)
    ((ae_restrict_mem measurableSet_Ioo).mono fun y hy => ?_)
  have h := mem y hy
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (hv.a_lt h.1).le)]
  exact sub_le_sub_right (hv.mono.monotoneOn h.1 ⟨m0, m1⟩ h.2) a

lemma Xs_smono (hk : 1 ≤ k) (hv : JC v a) {m m' : ℝ} (m0 : 0 < m) (mm : m < m') (m1 : m' < 1) :
    Xs v a k m < Xs v a k m' := by
  have I := ys_int hk hv m0 (mm.trans m1)
  have I' := ys_int hk hv (m0.trans mm) m1
  have pos : 0 < ∫ y in Ioo (0:ℝ) 1, ((v (m' * y ^ (((k:ℝ)+1)/k)) - a)
      - (v (m * y ^ (((k:ℝ)+1)/k)) - a)) := by
    have gt : ∀ y ∈ Ioo (0:ℝ) 1, 0 < (v (m' * y ^ (((k:ℝ)+1)/k)) - a)
        - (v (m * y ^ (((k:ℝ)+1)/k)) - a) := by
      intro y hy
      have := hv.mono (I.2 y hy).1 (I'.2 y hy).1
        (mul_lt_mul_of_pos_right mm (Real.rpow_pos_of_pos hy.1 _))
      linarith
    rw [setIntegral_pos_iff_support_of_nonneg_ae]
    · have : Ioo (0:ℝ) 1 ⊆ Function.support (fun y => (v (m' * y ^ (((k:ℝ)+1)/k)) - a)
          - (v (m * y ^ (((k:ℝ)+1)/k)) - a)) ∩ Ioo 0 1 := fun y hy => ⟨(gt y hy).ne', hy⟩
      exact lt_of_lt_of_le (by rw [Real.volume_Ioo]; norm_num) (measure_mono this)
    · exact (ae_restrict_mem measurableSet_Ioo).mono fun y hy => (gt y hy).le
    · exact I'.1.sub I.1
  rw [integral_sub I'.1 I.1] at pos
  unfold Xs; linarith

/-- **Scale lemma.** There are arbitrarily small `tau` with `X(e^3 tau) ≥ beta(tau) - a`. -/
lemma scales (hk : 1 ≤ k) (hv : JC v a) {t1 : ℝ} (t10 : 0 < t1) :
    ∃ tau, 0 < tau ∧ tau ≤ t1 ∧ Real.exp 3 * tau < 1 ∧
      bet v k tau - a ≤ Xs v a k (Real.exp 3 * tau) := by
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have e3 : (1:ℝ) < Real.exp 3 := Real.one_lt_exp_iff.2 (by norm_num)
  set p : ℝ := ((k:ℝ)+1)/k with hp
  have p0 : 0 < p := div_pos (by positivity) k0
  have p2 : p ≤ 2 := by rw [hp, div_le_iff₀ k0]; linarith
  set τ1 : ℝ := min t1 (Real.exp 3)⁻¹ / 2 with hτ1
  have τ10 : 0 < τ1 := by
    have : 0 < min t1 (Real.exp 3)⁻¹ := lt_min t10 (inv_pos.2 (Real.exp_pos _))
    positivity
  have τ1t : τ1 ≤ t1 := by
    have := min_le_left t1 (Real.exp 3)⁻¹; rw [hτ1]; linarith
  set M : ℝ := Real.exp 3 * τ1 with hM
  have M0 : 0 < M := mul_pos (Real.exp_pos _) τ10
  have M1 : M < 1 := by
    have h1 : τ1 < (Real.exp 3)⁻¹ := by
      have := min_le_right t1 (Real.exp 3)⁻¹
      have := inv_pos.2 (Real.exp_pos 3)
      rw [hτ1]; linarith
    have := mul_lt_mul_of_pos_left h1 (Real.exp_pos 3)
    rwa [mul_inv_cancel₀ (Real.exp_pos _).ne'] at this
  have τ1M : τ1 ≤ M := by rw [hM]; exact le_mul_of_one_le_left τ10.le e3.le
  have small : ∀ tau, 0 < tau → tau ≤ τ1 → Real.exp 3 * tau < 1 := fun tau _ h =>
    (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans_lt M1
  by_contra con
  have lt : ∀ tau, 0 < tau → tau ≤ τ1 → Xs v a k (Real.exp 3 * tau) < bet v k tau - a := by
    intro tau h0 h1
    exact lt_of_not_ge fun c => con ⟨tau, h0, h1.trans τ1t, small tau h0 h1, c⟩
  -- `f(u) = beta(e^u) - a`, frozen above `M`
  set f : ℝ → ℝ := fun u => bet v k (min (Real.exp u) M) - a with hf
  have mem : ∀ u, min (Real.exp u) M ∈ Ioo (0:ℝ) 1 := fun u =>
    ⟨lt_min (Real.exp_pos _) M0, (min_le_right _ _).trans_lt M1⟩
  have fm : Monotone f := fun x y xy =>
    sub_le_sub_right ((hv.bet_mono hk).monotoneOn (mem x) (mem y)
      (min_le_min (Real.exp_le_exp.2 xy) le_rfl)) a
  have f0 : ∀ u, 0 ≤ f u := fun u => sub_nonneg.2 (hv.a_le_bet hk (mem u))
  set u1 : ℝ := Real.log τ1 with hu1
  set Z : ℝ → ℝ := fun y => 3 + p * Real.log y with hZ
  have Zm : Measurable Z := measurable_const.add (measurable_const.mul Real.measurable_log)
  have Zle : ∀ y ∈ Ioo (0:ℝ) 1, Z y ≤ 3 := by
    intro y hy
    have := mul_nonpos_of_nonneg_of_nonpos p0.le (Real.log_nonpos hy.1.le hy.2.le)
    simp only [hZ]; linarith
  have logi : IntegrableOn Real.log (Ioo (0:ℝ) 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
      intervalIntegral.intervalIntegrable_log'
  have Zi : IntegrableOn Z (Ioo 0 1) :=
    (integrableOn_const (by simp [Real.volume_Ioo])).add (logi.const_mul p)
  have vol : (volume.restrict (Ioo (0:ℝ) 1)).real univ = 1 := by
    rw [measureReal_restrict_apply_univ, Real.volume_real_Ioo_of_le zero_le_one, sub_zero]
  have EZ : 1 ≤ ∫ y in Ioo (0:ℝ) 1, Z y := by
    have l : ∫ y in Ioo (0:ℝ) 1, Real.log y = -1 := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
        integral_log]
      simp
    simp only [hZ]
    rw [integral_add (integrableOn_const (by simp [Real.volume_Ioo])) (logi.const_mul p),
      integral_const_mul, l, integral_const, vol, one_smul]
    linarith
  -- the assumed strict inequality in the new variables
  have strict : ∀ u, u ≤ u1 → ∫ y in Ioo (0:ℝ) 1, f (u + Z y) < f u := by
    intro u hu
    have eu : Real.exp u ≤ τ1 := by
      rw [← Real.exp_log τ10]; exact Real.exp_le_exp.2 hu
    have e0 := Real.exp_pos u
    have h := lt _ e0 eu
    have m1 := small _ e0 eu
    have e : f u = bet v k (Real.exp u) - a := by
      simp only [hf, min_eq_left (eu.trans τ1M)]
    rw [e]
    refine lt_of_le_of_lt ?_ h
    have I := ys_int hk hv (mul_pos (Real.exp_pos 3) e0) m1
    unfold Xs
    refine integral_mono_of_nonneg (ae_of_all _ fun y => f0 _) I.1
      ((ae_restrict_mem measurableSet_Ioo).mono fun y hy => ?_)
    have h' := I.2 y hy
    have ee : Real.exp (u + Z y) = Real.exp 3 * Real.exp u * y ^ p := by
      simp only [hZ]
      rw [Real.exp_add, Real.exp_add, Real.rpow_def_of_pos hy.1,
        mul_comm (Real.log y) p]
      ring
    have le : Real.exp 3 * Real.exp u * y ^ p ≤ M :=
      h'.2.trans (mul_le_mul_of_nonneg_left eu (Real.exp_pos _).le)
    show f (u + Z y) ≤ v (Real.exp 3 * Real.exp u * y ^ p) - a
    simp only [hf, ee, min_eq_left le]
    exact sub_le_sub_right (hv.bet_lt hk h'.1).le a
  have fi : ∀ x y, IntervalIntegrable f volume x y := fun x y => fm.intervalIntegrable
  -- `E f(u+Z)` as a function of `u`
  set g : ℝ → ℝ := fun u => ∫ y in Ioo (0:ℝ) 1, f (u + Z y) with hg
  have fb : ∀ u, f u ≤ bet v k M - a := fun u =>
    sub_le_sub_right ((hv.bet_mono hk).monotoneOn (mem u) ⟨M0, M1⟩ (min_le_right _ _)) a
  have jm : Measurable (fun w : ℝ × ℝ => f (w.1 + Z w.2)) :=
    fm.measurable.comp (measurable_fst.add (Zm.comp measurable_snd))
  have gm : Monotone g := by
    intro x y xy
    have i : ∀ u, IntegrableOn (fun y => f (u + Z y)) (Ioo (0:ℝ) 1) := fun u =>
      Integrable.of_bound (jm.comp measurable_prodMk_left).aestronglyMeasurable (bet v k M - a)
        (ae_of_all _ fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (f0 _)]; exact fb _)
    exact integral_mono (i x) (i y) fun z => fm (by linarith)
  have gi : ∀ x y, IntervalIntegrable g volume x y := fun x y => gm.intervalIntegrable
  set D : ℝ → ℝ := fun L => ∫ u in L..u1, (f u - g u) with hD
  have Dpos : 0 < D (u1 - 1) := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on ((fi _ _).sub (gi _ _))
      (fun u hu => sub_pos.2 (strict u hu.2.le)) (by linarith)
  have Dmono : ∀ L, L ≤ u1 - 1 → D (u1 - 1) ≤ D L := by
    intro L hL
    have s := intervalIntegral.integral_add_adjacent_intervals ((fi L (u1-1)).sub (gi L (u1-1)))
      ((fi (u1-1) u1).sub (gi (u1-1) u1))
    have nn : 0 ≤ ∫ u in L..(u1-1), (f u - g u) := by
      refine intervalIntegral.integral_nonneg hL fun u hu => ?_
      exact (sub_pos.2 (strict u (hu.2.trans (by linarith)))).le
    simp only [hD]
    rw [← s]
    exact le_add_of_nonneg_left nn
  have up : ∀ L, D L ≤ f (L + 3) * (∫ y in Ioo (0:ℝ) 1, |Z y|)
      - f u1 * ∫ y in Ioo (0:ℝ) 1, Z y := by
    intro L
    have key : ∀ z : ℝ, (∫ u in L..u1, f u) - (∫ u in L..u1, f (u + z))
        = (∫ u in L..(L+z), f u) - ∫ u in u1..(u1+z), f u := by
      intro z
      rw [intervalIntegral.integral_comp_add_right]
      exact intervalIntegral.integral_interval_sub_interval_comm (fi _ _) (fi _ _) (fi _ _)
    have Fi : Integrable (Function.uncurry fun (u y : ℝ) => f (u + Z y))
        ((volume.restrict (uIoc L u1)).prod (volume.restrict (Ioo (0:ℝ) 1))) := by
      have : IsFiniteMeasure (volume.restrict (uIoc L u1)) := by
        rw [uIoc]; infer_instance
      exact Integrable.of_bound jm.aestronglyMeasurable (bet v k M - a)
        (ae_of_all _ fun w => by
          rw [Real.norm_eq_abs]
          show |f (w.1 + Z w.2)| ≤ _
          rw [abs_of_nonneg (f0 _)]; exact fb _)
    have sw : ∫ u in L..u1, g u = ∫ y in Ioo (0:ℝ) 1, ∫ u in L..u1, f (u + Z y) :=
      intervalIntegral_integral_swap Fi
    have inner : Integrable (fun y => ∫ u in L..u1, f (u + Z y))
        (volume.restrict (Ioo (0:ℝ) 1)) := by
      have m : StronglyMeasurable (fun y => ∫ u in L..u1, f (u + Z y)) := by
        have sm : StronglyMeasurable (fun w : ℝ × ℝ => f (w.2 + Z w.1)) :=
          (jm.comp measurable_swap).stronglyMeasurable
        have e : (fun y => ∫ u in L..u1, f (u + Z y))
            = fun y => (∫ u in Ioc L u1, f (u + Z y)) - ∫ u in Ioc u1 L, f (u + Z y) := rfl
        rw [e]
        exact (sm.integral_prod_right' (ν := volume.restrict (Ioc L u1))).sub
          (sm.integral_prod_right' (ν := volume.restrict (Ioc u1 L)))
      refine Integrable.of_bound m.aestronglyMeasurable ((bet v k M - a) * |u1 - L|)
        (ae_of_all _ fun y => ?_)
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun u _ => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (f0 _)]; exact fb _
    have De : D L = ∫ y in Ioo (0:ℝ) 1, ((∫ u in L..u1, f u) - ∫ u in L..u1, f (u + Z y)) := by
      rw [integral_sub (integrable_const _) inner, integral_const, vol, one_smul]
      simp only [hD]
      rw [intervalIntegral.integral_sub (fi _ _) (gi _ _), sw]
    have bnd : ∀ y ∈ Ioo (0:ℝ) 1, (∫ u in L..u1, f u) - (∫ u in L..u1, f (u + Z y))
        ≤ f (L+3) * |Z y| - f u1 * Z y := by
      intro y hy
      rw [key]
      have A : (∫ u in L..(L + Z y), f u) ≤ f (L+3) * |Z y| := by
        have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := L) (b := L + Z y)
          (f := f) (C := f (L+3)) fun u hu => by
            rw [Real.norm_eq_abs, abs_of_nonneg (f0 _)]
            refine fm ?_
            have := hu.2
            exact this.trans (max_le (by linarith) (by linarith [Zle y hy]))
        rw [add_sub_cancel_left] at h
        exact (Real.le_norm_self _).trans h
      have B : f u1 * Z y ≤ ∫ u in u1..(u1 + Z y), f u := by
        have c : ∀ x z : ℝ, ∫ _ in x..z, f u1 = f u1 * (z - x) := fun x z => by
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
        rcases le_total 0 (Z y) with s | s
        · have h := intervalIntegral.integral_mono_on (by linarith : u1 ≤ u1 + Z y)
            intervalIntegrable_const (fi _ _) fun u hu => fm hu.1
          rwa [c, add_sub_cancel_left] at h
        · have h := intervalIntegral.integral_mono_on (by linarith : u1 + Z y ≤ u1)
            (fi _ _) intervalIntegrable_const fun u hu => fm hu.2
          rw [c] at h
          rw [intervalIntegral.integral_symm]
          have e : u1 - (u1 + Z y) = -Z y := by ring
          rw [e, mul_neg] at h
          linarith
      linarith
    rw [De]
    have ri : Integrable (fun y => f (L+3) * |Z y| - f u1 * Z y) (volume.restrict (Ioo (0:ℝ) 1)) :=
      (Zi.abs.const_mul _).sub (Zi.const_mul _)
    refine (integral_mono_ae ((integrable_const _).sub inner) ri
      ((ae_restrict_mem measurableSet_Ioo).mono bnd)).trans_eq ?_
    rw [integral_sub (Zi.abs.const_mul _) (Zi.const_mul _), integral_const_mul, integral_const_mul]
  have flim : Tendsto (fun L => f (L+3)) atBot (𝓝 0) := by
    have e0 : Tendsto (fun L : ℝ => Real.exp (L+3)) atBot (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall fun _ => Real.exp_pos _)
      exact Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_right _ _ tendsto_id)
    have h0 : Tendsto (fun L => v (Real.exp (L+3)) - a) atBot (𝓝 0) := by
      have := (hv.lim.comp e0).sub_const a
      rwa [sub_self] at this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (Eventually.of_forall fun L => f0 _) ?_
    filter_upwards [e0.eventually (Ioo_mem_nhdsGT M0)] with L hL
    simp only [hf, min_eq_left hL.2.le]
    exact sub_le_sub_right (hv.bet_lt hk ⟨hL.1, hL.2.trans M1⟩).le a
  have fu1 : 0 < f u1 := by
    have e : f u1 = bet v k τ1 - a := by
      simp only [hf, hu1, Real.exp_log τ10, min_eq_left τ1M]
    rw [e]
    have h2 : τ1/2 ∈ Ioo (0:ℝ) 1 := ⟨half_pos τ10, by
      have := τ1M.trans_lt M1; linarith⟩
    have h1 : τ1 ∈ Ioo (0:ℝ) 1 := ⟨τ10, τ1M.trans_lt M1⟩
    have := hv.bet_mono hk h2 h1 (half_lt_self τ10)
    exact sub_pos.2 ((hv.a_le_bet hk h2).trans_lt this)
  have neg : ∀ᶠ L in atBot, f (L+3) * (∫ y in Ioo (0:ℝ) 1, |Z y|)
      - f u1 * (∫ y in Ioo (0:ℝ) 1, Z y) < 0 := by
    have l := (flim.mul_const (∫ y in Ioo (0:ℝ) 1, |Z y|)).sub_const
      (f u1 * ∫ y in Ioo (0:ℝ) 1, Z y)
    rw [zero_mul, zero_sub] at l
    exact l.eventually (gt_mem_nhds (neg_lt_zero.2 (mul_pos fu1 (lt_of_lt_of_le one_pos EZ))))
  obtain ⟨L, h1, h2⟩ := (neg.and (eventually_le_atBot (u1 - 1))).exists
  exact absurd (Dpos.trans_le ((Dmono L h2).trans (up L))) (not_lt.2 h1.le)

/-- The price bound. -/
lemma price_at_scale (hk : 1 ≤ k) (hv : JC v a) (h : G.NSR σ ρ v) {tau : ℝ}
    (t0 : 0 < tau) (t1 : Real.exp 3 * tau < 1)
    (sc : bet v k tau - a ≤ Xs v a k (Real.exp 3 * tau)) :
    Fp G σ ρ (bet v k tau) ≤ ((k:ℝ)+1) * Real.exp 3 * tau := by
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  set N : ℝ := (k:ℝ)+1 with hN
  have N0 : 0 < N := by positivity
  have tm : tau ∈ Ioo (0:ℝ) 1 := ⟨t0, lt_of_le_of_lt
    (le_mul_of_one_le_left t0.le (Real.one_le_exp (by norm_num))) t1⟩
  set x := bet v k tau - a with hx
  have Fb : bet v k tau = a + x := by rw [hx]; ring
  have x0 : 0 < x := by
    have h2 : tau/2 ∈ Ioo (0:ℝ) 1 := ⟨half_pos t0, (half_lt_self t0).trans tm.2⟩
    have := hv.bet_mono hk h2 tm (half_lt_self t0)
    exact sub_pos.2 ((hv.a_le_bet hk h2).trans_lt this)
  have muX : muP G σ ρ a x = Fp G σ ρ (bet v k tau) / N := by
    unfold muP; rw [if_pos x0, Fb]
  by_contra con
  push Not at con
  set s := Real.exp 3 * tau with hs
  have s0 : 0 < s := mul_pos (Real.exp_pos _) t0
  have sm : s < muP G σ ρ a x := by
    rw [muX, lt_div_iff₀ N0]
    exact lt_of_eq_of_lt (by rw [hs]; ring) con
  have F1 : ∀ z, Fp G σ ρ z ≤ 1 := fun z => measureReal_le_one
  obtain ⟨s', ss, s'm⟩ := exists_between (lt_min sm t1)
  have s'mu : s' ≤ muP G σ ρ a x := s'm.le.trans (min_le_left _ _)
  have s'1 : s' < 1 := s'm.trans_le (min_le_right _ _)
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
    (fun x x0 => mu_ineq G σ ρ hk hv h x0) x0 (s0.trans ss) s'mu
  rw [← Xs_eq hk (s0.trans ss)] at core
  have := Xs_smono hk hv s0 ss s'1
  linarith

end B77D
end
end PriceD


section ChainG
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace B77D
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
    (Ki : Integrable K (Measure.pi fun _ : Fin (k+1) => τ)) :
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
    have c : Integrable (fun ω : S × (Fin (k+1) → ℝ × R) => K (Ty ω)) (μ σ ρ k) :=
      (Ty_pres σ ρ (k := k)).integrable_comp_of_integrable Ki
    exact c.indicator Am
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

end B77D
end
end ChainG


section ChainE
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace B77D
open B73 B77

/-- The weight `gamma_z(t)`, jointly measurable. -/
noncomputable def Gam (v : ℝ → ℝ) (k : ℕ) (a : ℝ) (w : ℝ × ℝ) : ℝ :=
  if a < w.1 then (Ioo (0:ℝ) 1).indicator (JC.gam v k w.1) w.2 else 0

/-- `rs`, jointly measurable. -/
noncomputable def JC.R2 (v : ℝ → ℝ) (k : ℕ) (a : ℝ) (w : ℝ × ℝ) : ℝ :=
  if a < w.1 then (Ioo (0:ℝ) 1).indicator (JC.rs v k w.1) w.2 else 0

/-- The uniform bound of the weights above the level `beta tau`. -/
noncomputable def Gb (v : ℝ → ℝ) (k : ℕ) (tau : ℝ) : ℝ := 1 / (JC.gapm v k tau * tau)

variable {a : ℝ} {v : ℝ → ℝ} {k : ℕ}

lemma R2_eq {y t : ℝ} (ay : a < y) (ht : t ∈ Ioo (0:ℝ) 1) : JC.R2 v k a (y, t) = JC.rs v k y t := by
  unfold JC.R2
  rw [if_pos ay, indicator_of_mem ht]

lemma Gam_eq (hv : JC v a) {y t : ℝ} (ay : a < y) (ht : t ∈ Ioo (0:ℝ) 1) :
    Gam v k a (y, t) = if y < bet v k t then
      (v t - y) / ((v (JC.rs v k y t) - y) * JC.rs v k y t) else 0 := by
  unfold Gam
  rw [if_pos ay, indicator_of_mem ht]
  rfl

lemma Gam_meas (hv : JC v a) (hk : 1 ≤ k) : Measurable (Gam v k a) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_fst) (hv.gam_meas2 hk)
    measurable_const

lemma JC.R2_meas (hv : JC v a) : Measurable (JC.R2 v k a) := by
  refine Measurable.ite (measurableSet_lt measurable_const measurable_fst) ?_ measurable_const
  have rm : Measurable (fun w : ℝ × ℝ => min w.2 (JC.tau v k w.1)) :=
    measurable_snd.min ((hv.tau_monotone v k).measurable.comp measurable_fst)
  have e : (fun w : ℝ × ℝ => (Ioo (0:ℝ) 1).indicator (JC.rs v k w.1) w.2)
      = (Prod.snd ⁻¹' Ioo (0:ℝ) 1).indicator (fun w : ℝ × ℝ => min w.2 (JC.tau v k w.1)) := by
    funext w
    by_cases h : w.2 ∈ Ioo (0:ℝ) 1
    · rw [indicator_of_mem h, indicator_of_mem (show w ∈ Prod.snd ⁻¹' Ioo (0:ℝ) 1 from h)]
      rfl
    · rw [indicator_of_notMem h, indicator_of_notMem (show w ∉ Prod.snd ⁻¹' Ioo (0:ℝ) 1 from h)]
  rw [e]
  exact rm.indicator (measurableSet_Ioo.preimage measurable_snd)

lemma Gb_pos (hv : JC v a) (hk : 1 ≤ k) {tau : ℝ} (tm : tau ∈ Ioo (0:ℝ) 1) : 0 < Gb v k tau :=
  one_div_pos.2 (mul_pos (hv.gapm_pos hk tm) tm.1)

lemma Gam_facts (hv : JC v a) (hk : 1 ≤ k) {c tau y t : ℝ} (ac : a < c) (tm : tau ∈ Ioo (0:ℝ) 1)
    (bt : bet v k tau = c) (cy : c ≤ y) (ht : t ∈ Ioo (0:ℝ) 1) :
    0 ≤ Gam v k a (y, t) ∧ Gam v k a (y, t) ≤ Gb v k tau * v t
      ∧ (t ≤ tau → Gam v k a (y, t) = 0)
      ∧ (y < bet v k t → Gam v k a (y, t) / (v t - y) ≤ Gb v k tau) := by
  have ay : a < y := ac.trans_le cy
  have G0 := Gb_pos hv hk tm
  have v0 : 0 ≤ v t := hv.a0.trans (hv.a_lt ht).le
  have e0 : t ≤ tau → ¬ y < bet v k t := fun h => by
    have : bet v k t ≤ bet v k tau := (hv.bet_mono hk).monotoneOn ht tm h
    exact not_lt.2 (this.trans (bt ▸ cy))
  rw [Gam_eq hv ay ht]
  by_cases h : y < bet v k t
  swap
  · rw [if_neg h]
    exact ⟨le_rfl, mul_nonneg G0.le v0, fun _ => rfl, fun c' => absurd c' h⟩
  rw [if_pos h]
  obtain ⟨_, I, _, b⟩ := hv.rs_lt hk ay ht h
  have tt : tau < t := lt_of_not_ge fun c' => e0 c' h
  set r := JC.rs v k y t with hr
  have tr : tau ≤ r := hv.le_rs_of_bet hk ay tm tt.le (bt ▸ cy)
  have m0 := hv.gapm_pos hk tm
  have gp : JC.gapm v k tau ≤ v r - y := by
    have := hv.gapm_le hk tm I tr
    rwa [b] at this
  have p : 0 < v r - y := m0.trans_le gp
  have vt : 0 < v t - y := sub_pos.2 (h.trans (hv.bet_lt hk ht))
  have D : JC.gapm v k tau * tau ≤ (v r - y) * r := mul_le_mul gp tr tm.1.le p.le
  have D0 : 0 < JC.gapm v k tau * tau := mul_pos m0 tm.1
  have vty : v t - y ≤ v t := by have := hv.a0.trans ay.le; linarith
  refine ⟨div_nonneg vt.le (mul_nonneg p.le I.1.le), ?_, fun c' => absurd h (e0 c'), fun _ => ?_⟩
  · unfold Gb
    rw [one_div_mul_eq_div]
    exact div_le_div₀ v0 vty D0 D
  · unfold Gb
    rw [div_right_comm, div_self vt.ne']
    exact one_div_le_one_div_of_le D0 D

variable {S R : Type*} [MeasurableSpace S] [MeasurableSpace R]
  (G : Rule k S R) (σ : Measure S) (ρ : Measure R)
  [IsProbabilityMeasure σ] [IsProbabilityMeasure ρ]

/-- `P(M_i < z)`. -/
noncomputable def Hm (hk : 1 ≤ k) (i : Fin (k+1)) (z : ℝ) : ℝ := G.play.H σ ρ hk i z

/-- The lower bound for one bidder. -/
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

end B77D
end
end ChainE


section ChainF
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace B77D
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
      = k * (JC.gz v k q t / (v t - q) - 1 / t) ∧ JC.gz v k q t / (v t - q) ≤ 1 / tau := by
  have aq : a < q := ac.trans_le cq
  set B := bet v k t with hB
  have BB : B < bet v k 1 := hv.bet_lt_one hk ht
  have Bv : B < v t := hv.bet_lt hk ht
  have M := hv.m_identity hk ht aq qb
  have eq1 : EqOn (fun y => Gam v k a (y, t) / (v t - y))
      (fun z => JC.gam v k z t / (v t - z)) (Ioo q B) := by
    intro y hy
    simp only [Gam_eq hv (aq.trans hy.1) ht, ← hB, if_pos hy.2]
    unfold JC.gam
    rw [if_pos (hB ▸ hy.2 : y < bet v k t)]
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
  · have r : tau ≤ JC.rs v k q t := hv.le_rs_of_bet hk aq tm tt.le (bt ▸ cq)
    have vq : v t - q ≠ 0 := (sub_pos.2 (qb.trans_lt Bv)).ne'
    have e : JC.gz v k q t / (v t - q) = 1 / JC.rs v k q t := by
      unfold JC.gz; rw [div_right_comm, div_self vq]
    rw [e]
    exact one_div_le_one_div_of_le tm.1 r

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
  have G0 := Gb_pos hv hk tm
  have P1i : Integrable P1 (l.prod m) := by
    refine Integrable.mono' (g := fun w => Gb v k tau * |v (w.2.2 i).1|)
      (((vT_int σ ρ hv i).abs.comp_snd l).const_mul _) P1m.aestronglyMeasurable ?_
    filter_upwards [ae1, ae2] with w h1 h2
    rw [Real.norm_eq_abs, hP1]
    by_cases c' : w ∈ {w : ℝ × (S × (Fin (k+1) → ℝ × R)) | G.play.p w.2 < w.1}
    swap
    · rw [indicator_of_notMem c', abs_zero]; exact mul_nonneg G0.le (abs_nonneg _)
    have F := Gam_facts hv hk ac tm bt h1.1.le h2
    have q0 := G.play.hq0 i w.2
    have q1 := G.play.q_le_one i w.2
    rw [indicator_of_mem c', abs_of_nonneg (mul_nonneg F.1 (by linarith))]
    exact (mul_le_of_le_one_right F.1 (by linarith)).trans
      (F.2.1.trans (mul_le_mul_of_nonneg_left (le_abs_self _) G0.le))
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
        rw [(Gam_facts hv hk ac tm bt hy.1.le ht).2.2.1 (not_lt.1 tt), zero_div]
      refine ⟨?_, ?_, nn⟩
      · exact IntegrableOn.congr_fun integrableOn_zero (fun y hy => (z y hy).symm)
          measurableSet_Ioo
      · rw [setIntegral_congr_fun measurableSet_Ioo z, integral_zero]; exact kt
    have cb : c ≤ bet v k (ω.2 i).1 :=
      bt ▸ (hv.bet_mono hk tm ht tt).le
    obtain ⟨i1, i2, i3⟩ := mass hv hk ac tm bt le_rfl ht tt cb
    refine ⟨i1, ?_, nn⟩
    rw [i2]
    have h1 : JC.gz v k c (ω.2 i).1 / (v (ω.2 i).1 - c) - 1 / (ω.2 i).1 ≤ 1/tau := by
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

end B77D
end
end ChainF


section ChainH
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace B77D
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
  ∫ t, (∏ i, cf G ρ y s i (t i)) * kap v k y t ∂(Measure.pi fun _ : Fin (k+1) => τ)

noncomputable def K0 (v : ℝ → ℝ) (k : ℕ) (a y : ℝ) (t : Fin (k+1) → ℝ) : ℝ :=
  k / JC.R2 v k a (y, tmax t) + Gam v k a (y, tmax t) - ∑ i, Gam v k a (y, t i)

lemma tmax_mem {t : Fin (k+1) → ℝ} (ht : ∀ i, t i ∈ Ioo (0:ℝ) 1) : tmax t ∈ Ioo (0:ℝ) 1 := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin (k+1))) t
  unfold tmax; rw [hj]; exact ht j

lemma le_tmax (t : Fin (k+1) → ℝ) (i : Fin (k+1)) : t i ≤ tmax t :=
  Finset.le_sup' t (Finset.mem_univ i)

lemma Gam_gam (hv : JC v a) {y t : ℝ} (ay : a < y) (ht : t ∈ Ioo (0:ℝ) 1) :
    Gam v k a (y, t) = JC.gam v k y t := by
  rw [Gam_eq hv ay ht]
  rfl

lemma K0_kap (hv : JC v a) {y : ℝ} (ay : a < y) {t : Fin (k+1) → ℝ}
    (ht : ∀ i, t i ∈ Ioo (0:ℝ) 1) : K0 v k a y t = kap v k y t := by
  have tm := tmax_mem ht
  unfold K0 kap JC.rho
  rw [R2_eq ay tm, Gam_gam hv ay tm]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Gam_gam hv ay (ht i)

lemma K0_meas (hv : JC v a) (hk : 1 ≤ k) :
    Measurable (fun w : ℝ × (Fin (k+1) → ℝ) => K0 v k a w.1 w.2) := by
  refine ((measurable_const.div (hv.R2_meas.comp (measurable_fst.prodMk
    (tmax_meas.comp measurable_snd)))).add ((Gam_meas hv hk).comp (measurable_fst.prodMk
    (tmax_meas.comp measurable_snd)))).sub ?_
  exact Finset.measurable_fun_sum _ fun i _ => (Gam_meas hv hk).comp
    (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))

lemma mmf_eq (y : ℝ) (s : S) (j : Fin (k+1)) : mmf G ρ y s j = ∫ t, cf G ρ y s j t ∂τ := rfl

lemma XY (hk : 1 ≤ k) (hv : JC v a) {y : ℝ} (ay : a < y) (s : S) :
    Integrable (fun t => (∏ i, cf G ρ y s i (t i)) * kap v k y t)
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
  {ω | tau < tmax (Ty ω)}.indicator (fun ω => k * max (G.play.p ω - bet v k 1) 0
    / tmax (Ty ω)) ω

lemma pen_meas (tau : ℝ) : Measurable (pen G v tau) := by
  have tm : Measurable (fun ω : S × (Fin (k+1) → ℝ × R) => tmax (Ty ω)) :=
    tmax_meas.comp Ty_meas
  exact ((measurable_const.mul (((p_meas G.play).sub_const _).max measurable_const)).div
    tm).indicator (measurableSet_lt measurable_const tm)

lemma pen_nonneg {tau : ℝ} (t0 : 0 ≤ tau) (ω : S × (Fin (k+1) → ℝ × R)) : 0 ≤ pen G v tau ω := by
  unfold pen
  by_cases c : ω ∈ {ω | tau < tmax (Ty ω)}
  swap
  · rw [indicator_of_notMem c]
  rw [indicator_of_mem c]
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg k) (le_max_right _ _))
    (t0.trans (le_of_lt c))

include hv h in
/-- A winner does not bid above its value, so the price is below the highest value. -/
lemma good_ae : ∀ᵐ ω ∂(μ σ ρ k), (∀ i, Ty ω i ∈ Ioo (0:ℝ) 1) ∧ G.play.p ω ≤ v (tmax (Ty ω))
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
lemma vmax_le : ∀ᵐ ω ∂(μ σ ρ k), |v (tmax (Ty ω))| ≤ ∑ i, |v (ω.2 i).1| := by
  refine ae_of_all _ fun ω => ?_
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin (k+1))) (Ty ω)
  unfold tmax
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
  by_cases c : ω ∈ {ω | tau < tmax (Ty ω)}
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

noncomputable def Fi (v : ℝ → ℝ) (tau : ℝ) (i : Fin (k+1))
    (ω : S × (Fin (k+1) → ℝ × R)) : ℝ :=
  {ω | tau < (ω.2 i).1}.indicator (fun ω =>
    (k:ℝ) / (ω.2 i).1 * (G.play.q i ω * (v (ω.2 i).1 - G.play.p ω))) ω

noncomputable def Ut (v : ℝ → ℝ) (i : Fin (k+1)) (t : ℝ) : ℝ :=
  ∫ ω, G.play.q i (upd i t ω) * (v t - G.play.p (upd i t ω)) ∂(μ σ ρ k)

include hk hv in
lemma swapH {c tau : ℝ} (ac : a < c) (cB : c < bet v k 1) (tm : tau ∈ Ioo (0:ℝ) 1)
    (bt : bet v k tau = c) (i : Fin (k+1)) :
    ∫ z in c..(bet v k 1), Hm G σ ρ hk i z
      = ∫ t in Ioo tau 1, JC.gg' v k t * Hm G σ ρ hk i (bet v k t) := by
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
  exact swap

include hk hv h in
lemma Fi_int {tau : ℝ} (tm : tau ∈ Ioo (0:ℝ) 1) (i : Fin (k+1)) :
    Integrable (Fi G v tau i) (μ σ ρ k) := by
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  have kt : (0:ℝ) ≤ k/tau := div_nonneg k0.le tm.1.le
  have pm := p_meas G.play
  have Tm : Measurable (fun ω : S × (Fin (k+1) → ℝ × R) => (ω.2 i).1) :=
    measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd)
  have Fm : Measurable (Fi G v tau i) := (((measurable_const.div Tm)).mul ((G.play.hqm i).mul
    ((hv.meas.comp Tm).sub pm))).indicator (measurableSet_lt measurable_const Tm)
  refine Integrable.mono' (g := fun ω => k/tau * |v (ω.2 i).1|)
    ((vT_int σ ρ hv i).abs.const_mul _) Fm.aestronglyMeasurable ?_
  filter_upwards [good_ae G σ ρ hv h] with ω g
  rw [Real.norm_eq_abs]; unfold Fi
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

include hk hv h in
lemma Fi_types {tau : ℝ} (tm : tau ∈ Ioo (0:ℝ) 1) (i : Fin (k+1)) :
    IntegrableOn (fun t => (k:ℝ)/t * Ut G σ ρ v i t) (Ioo tau 1) ∧
    ∫ ω, Fi G v tau i ω ∂(μ σ ρ k) = ∫ t in Ioo tau 1, (k:ℝ)/t * Ut G σ ρ v i t := by
  have I := Fi_int G σ ρ hk hv h tm i
  have inner : ∀ t, ∫ ω, Fi G v tau i (upd i t ω) ∂(μ σ ρ k)
      = (Ioi tau).indicator (fun t => (k:ℝ)/t * Ut G σ ρ v i t) t := by
    intro t
    have e : ∀ ω, Fi G v tau i (upd i t ω) = (Ioi tau).indicator (fun t => (k:ℝ)/t *
        (G.play.q i (upd i t ω) * (v t - G.play.p (upd i t ω)))) t := by
      intro ω
      unfold Fi
      simp only [indicator_apply, mem_setOf_eq, mem_Ioi, T_upd]
    simp only [e]
    by_cases c : t ∈ Ioi tau
    · simp only [indicator_of_mem c, integral_const_mul, Ut]
    · simp only [indicator_of_notMem c, integral_zero]
  have s' : Ioo 0 1 ∩ Ioi tau = Ioo tau 1 := by
    ext s
    simp only [mem_inter_iff, mem_Ioo, mem_Ioi]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨tm.1.trans h.1, h.2⟩, h.1⟩⟩
  have J : IntegrableOn (fun t => ∫ ω, Fi G v tau i (upd i t ω) ∂(μ σ ρ k)) (Ioo 0 1) :=
    ((upd_pres_μ σ ρ (k := k) i).integrable_comp_of_integrable I).integral_prod_left
  constructor
  · have : IntegrableOn (fun t => ∫ ω, Fi G v tau i (upd i t ω) ∂(μ σ ρ k)) (Ioo tau 1) :=
      J.mono_set (Ioo_subset_Ioo tm.1.le le_rfl)
    refine this.congr_fun (fun t ht => ?_) measurableSet_Ioo
    simp only [inner]; rw [indicator_of_mem (show t ∈ Ioi tau from ht.1)]
  · rw [int_types σ ρ i I, integral_congr_ae (ae_of_all _ inner)]
    unfold τ
    rw [setIntegral_indicator measurableSet_Ioi, s']

include hk hv h in
lemma Ut_ge (i : Fin (k+1)) :
    ∀ᵐ t ∂τ, (v t - bet v k t) * Hm G σ ρ hk i (bet v k t) ≤ Ut G σ ρ v i t := by
  have NR := noRegretC G σ ρ hk hv h i
  filter_upwards [NR, τ_ae_mem] with t ht tm
  have h2 : t/2 ∈ Ioo (0:ℝ) 1 := ⟨half_pos tm.1, (half_lt_self tm.1).trans tm.2⟩
  set d := bet v k t with hd
  have d0 : 0 ≤ d := hv.a0.trans (hv.a_le_bet hk tm)
  have dB : d ≤ bet v k 1 := (hv.bet_lt_one hk tm).le
  have dv : d < v t := hv.bet_lt hk tm
  have v0 : 0 ≤ v t := hv.a0.trans (hv.a_lt tm).le
  have um : Measurable (fun ω : S × (Fin (k+1) → ℝ × R) => upd i t ω) := upd_meas2 i t
  set q : S × (Fin (k+1) → ℝ × R) → ℝ := fun ω => G.play.q i (upd i t ω) with hq
  set qb : S × (Fin (k+1) → ℝ × R) → ℝ := fun ω =>
    G.play.q i (upd i t ω) * G.play.b i (upd i t ω) with hqb
  have qm : Measurable q := (G.play.hqm i).comp um
  have qbm : Measurable qb := qm.mul ((G.play.bm i).comp um)
  have q0 : ∀ ω, 0 ≤ q ω := fun ω => G.play.hq0 _ _
  have qb0 : ∀ ω, 0 ≤ qb ω := fun ω => mul_nonneg (q0 ω) (G.hB0 _ _)
  have qi : Integrable q (μ σ ρ k) := Integrable.of_bound qm.aestronglyMeasurable 1
    (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (q0 ω)]; exact G.play.q_le_one _ _)
  have NRt := ht d d0 dB dv
  have W1 : G.play.W σ ρ i t ≤ 1 := B77.W_le G.play σ ρ i t
  have Wfin : ENNReal.ofReal (v t) * G.play.W σ ρ i t ≠ ∞ := mul_fin _ W1
  have We : G.play.W σ ρ i t = ENNReal.ofReal (∫ ω, q ω ∂(μ σ ρ k)) := by
    rw [ofReal_integral_eq_lintegral_ofReal qi (ae_of_all _ q0)]; rfl
  have Pfin : G.play.Pay σ ρ i t ≠ ∞ :=
    ne_top_of_le_ne_top Wfin (le_trans (le_add_self) NRt)
  have Pdef : G.play.Pay σ ρ i t = ∫⁻ ω, ENNReal.ofReal (qb ω) ∂(μ σ ρ k) := rfl
  have qbi : Integrable qb (μ σ ρ k) := by
    refine ⟨qbm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ qb0), ← Pdef]
    exact Pfin.lt_top
  have Pe : G.play.Pay σ ρ i t = ENNReal.ofReal (∫ ω, qb ω ∂(μ σ ρ k)) := by
    rw [ofReal_integral_eq_lintegral_ofReal qbi (ae_of_all _ qb0), Pdef]
  have Ue : Ut G σ ρ v i t = v t * (∫ ω, q ω ∂(μ σ ρ k)) - ∫ ω, qb ω ∂(μ σ ρ k) := by
    rw [← integral_const_mul, ← integral_sub (qi.const_mul _) qbi]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    show q ω * (v t - G.play.p (upd i t ω)) = v t * q ω - qb ω
    by_cases z : q ω = 0
    · simp only [hqb, ← show q ω = G.play.q i (upd i t ω) from rfl, z]; ring
    have e : G.play.b i (upd i t ω) = G.play.p (upd i t ω) := by
      have le1 : G.play.b i (upd i t ω) ≤ G.play.p (upd i t ω) := by
        unfold Play.p
        exact Finset.le_sup' (fun j => G.play.b j (upd i t ω)) (Finset.mem_univ i)
      have le2 : G.play.p (upd i t ω) ≤ G.play.b i (upd i t ω) := by
        unfold Play.p
        exact Finset.sup'_le _ _ fun j _ => G.play.hqw i (upd i t ω) z j
      exact le_antisymm le1 le2
    simp only [hqb, ← show q ω = G.play.q i (upd i t ω) from rfl, e]; ring
  have H0 : 0 ≤ Hm G σ ρ hk i d := measureReal_nonneg
  have I0 : 0 ≤ ∫ ω, q ω ∂(μ σ ρ k) := integral_nonneg q0
  have I1 : 0 ≤ ∫ ω, qb ω ∂(μ σ ρ k) := integral_nonneg qb0
  rw [We, Pe, ← ENNReal.ofReal_mul v0, ← show Hm G σ ρ hk i d = G.play.H σ ρ hk i d from rfl,
    ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.2 dv.le) H0) I1,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg v0 I0)] at NRt
  rw [Ue]; linarith

include hk hv h in
lemma slack {c tau : ℝ} (ac : a < c) (cB : c < bet v k 1) (tm : tau ∈ Ioo (0:ℝ) 1)
    (bt : bet v k tau = c) (i : Fin (k+1)) :
    IntegrableOn (fun t => (k:ℝ)/t * Ut G σ ρ v i t
      - JC.gg' v k t * Hm G σ ρ hk i (bet v k t)) (Ioo tau 1) ∧
    (∫ ω, Fi G v tau i ω ∂(μ σ ρ k)) - (∫ z in c..(bet v k 1), Hm G σ ρ hk i z)
      = ∫ t in Ioo tau 1, ((k:ℝ)/t * Ut G σ ρ v i t
          - JC.gg' v k t * Hm G σ ρ hk i (bet v k t)) := by
  have F := Fi_types G σ ρ hk hv h tm i
  have ggI : IntegrableOn (JC.gg' v k) (Ioo tau 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le tm.2.le).1 (hv.gg_ii hk tm.1 tm.2.le le_rfl)
  have Hmon : Monotone (Hm G σ ρ hk i) := fun x y xy =>
    measureReal_mono fun ω (hω : G.play.M hk i ω < x) => lt_of_lt_of_le hω xy
  have Hmeas : AEStronglyMeasurable (fun t => Hm G σ ρ hk i (bet v k t))
      (volume.restrict (Ioo tau 1)) := by
    refine ((Hmon.measurable.comp (hv.bet_meas_on hk)).aestronglyMeasurable).congr
      ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => ?_)
    show Hm G σ ρ hk i ((Ioo (0:ℝ) 1).indicator (bet v k) t) = _
    rw [indicator_of_mem (show t ∈ Ioo (0:ℝ) 1 from ⟨tm.1.trans ht.1, ht.2⟩)]
  have gH : IntegrableOn (fun t => JC.gg' v k t * Hm G σ ρ hk i (bet v k t)) (Ioo tau 1) := by
    refine Integrable.mono' ggI.norm (ggI.aestronglyMeasurable.mul Hmeas) (ae_of_all _ fun t => ?_)
    have H0 : 0 ≤ Hm G σ ρ hk i (bet v k t) := measureReal_nonneg
    have H1 : Hm G σ ρ hk i (bet v k t) ≤ 1 := measureReal_le_one
    rw [norm_mul, Real.norm_of_nonneg H0]
    exact mul_le_of_le_one_right (norm_nonneg _) H1
  refine ⟨F.1.sub gH, ?_⟩
  rw [F.2, swapH G σ ρ hk hv ac cB tm bt i, ← integral_sub F.1 gH]

include hk hv h in
/-- **The chain.** -/
theorem chain_bound (K' : CondK v k) {c tau : ℝ} (ac : a < c) (cB : c < bet v k 1)
    (tm : tau ∈ Ioo (0:ℝ) 1) (bt : bet v k tau = c)
    (hp : Fp G σ ρ c ≤ ((k:ℝ)+1) * Real.exp 3 * tau) :
    IntegrableOn (fun y => ∫ s, (Yf G ρ y s - Xf G ρ v y s) ∂σ) (Ioo c (bet v k 1)) ∧
    (∀ y ∈ Ioo c (bet v k 1), Integrable (fun s => Yf G ρ y s - Xf G ρ v y s) σ) ∧
    (∫ y in Ioo c (bet v k 1), ∫ s, (Yf G ρ y s - Xf G ρ v y s) ∂σ)
      + ∫ ω, pen G v tau ω ∂(μ σ ρ k)
      + (∑ i, ((∫ ω, Fi G v tau i ω ∂(μ σ ρ k)) - ∫ z in c..(bet v k 1), Hm G σ ρ hk i z))
    ≤ ((k:ℝ)+1) * bet v k 1 * tau^k + k * (((k:ℝ)+1) * Real.exp 3) * (c - a) := by
  set m := μ σ ρ k with hm
  set B := bet v k 1 with hB
  set l := volume.restrict (Ioo c B) with hl
  set P := Measure.pi fun _ : Fin (k+1) => τ with hP
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  have kt : (0:ℝ) ≤ k/tau := div_nonneg k0.le tm.1.le
  have c0 : 0 ≤ c := hv.a0.trans ac.le
  have B0 : 0 ≤ B := c0.trans cB.le
  have pm := p_meas G.play
  have tmm : Measurable (fun ω : S × (Fin (k+1) → ℝ × R) => tmax (Ty ω)) :=
    tmax_meas.comp Ty_meas
  have Tm : ∀ i, Measurable (fun ω : S × (Fin (k+1) → ℝ × R) => (ω.2 i).1) := fun i =>
    measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd)
  have rs_tau : ∀ y, c ≤ y → ∀ t ∈ Ioo (0:ℝ) 1, tau < t → tau ≤ JC.rs v k y t :=
    fun y cy t ht tt => hv.le_rs_of_bet hk (ac.trans_le cy) tm tt.le (bt ▸ cy)
  -- the weight function with the indicator
  set K : ℝ → (Fin (k+1) → ℝ) → ℝ := fun y t =>
    (if tau < tmax t then k / JC.R2 v k a (y, tmax t) + Gam v k a (y, tmax t) else 0)
      - ∑ i, Gam v k a (y, t i) with hK
  have Kj : Measurable (fun w : ℝ × (Fin (k+1) → ℝ) => K w.1 w.2) := by
    have tm' : Measurable (fun w : ℝ × (Fin (k+1) → ℝ) => tmax w.2) :=
      tmax_meas.comp measurable_snd
    refine (Measurable.ite (measurableSet_lt measurable_const tm')
      ((measurable_const.div (hv.R2_meas.comp (measurable_fst.prodMk tm'))).add
        ((Gam_meas hv hk).comp (measurable_fst.prodMk tm')))
      measurable_const).sub ?_
    exact Finset.measurable_fun_sum _ fun i _ => (Gam_meas hv hk).comp
      (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  set gb : ℝ := Gb v k tau with hgb
  have gb0 : 0 < gb := Gb_pos hv hk tm
  set Cf : (Fin (k+1) → ℝ) → ℝ := fun t => k/tau + 2 * gb * ∑ i, |v (t i)| with hCf
  have Cf0 : ∀ t, 0 ≤ Cf t := fun t => add_nonneg kt (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ => abs_nonneg _))
  have Cfi : Integrable Cf P := by
    have vi : Integrable v τ := hv.int
    have h1 : ∀ i : Fin (k+1), Integrable (fun t : Fin (k+1) → ℝ => |v (t i)|) P := fun i =>
      (measurePreserving_eval (fun _ : Fin (k+1) => τ) i).integrable_comp_of_integrable vi.abs
    have h2 : Integrable (fun t : Fin (k+1) → ℝ => ∑ i, |v (t i)|) P :=
      integrable_finsetSum Finset.univ (fun i _ => h1 i)
    have h3 : Integrable (fun _ : Fin (k+1) → ℝ => (k:ℝ)/tau) P := integrable_const _
    exact h3.add (h2.const_mul (2 * gb))
  have Kb : ∀ y ∈ Ioo c B, ∀ t : Fin (k+1) → ℝ, (∀ i, t i ∈ Ioo (0:ℝ) 1) → |K y t| ≤ Cf t := by
    intro y hy t ht
    have ay : a < y := ac.trans hy.1
    have tM := tmax_mem ht
    set Sv : ℝ := ∑ i, |v (t i)| with hSv
    have one : ∀ i, |v (t i)| ≤ Sv := fun i =>
      Finset.single_le_sum (f := fun i => |v (t i)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have maxv : v (tmax t) ≤ Sv := by
      obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin (k+1))) t
      unfold tmax; rw [hj]; exact (le_abs_self _).trans (one j)
    have A : 0 ≤ (if tau < tmax t then (k:ℝ) / JC.R2 v k a (y, tmax t) + Gam v k a (y, tmax t)
          else 0) ∧
        (if tau < tmax t then (k:ℝ) / JC.R2 v k a (y, tmax t) + Gam v k a (y, tmax t) else 0)
          ≤ k/tau + gb * Sv := by
      have Sv0 : 0 ≤ Sv := Finset.sum_nonneg fun _ _ => abs_nonneg _
      split
      · rename_i c'
        have F := Gam_facts hv hk ac tm bt hy.1.le tM
        rw [R2_eq ay tM]
        have r := rs_tau y hy.1.le _ tM c'
        refine ⟨add_nonneg (div_nonneg k0.le (tm.1.le.trans r)) F.1, add_le_add
          (div_le_div_of_nonneg_left k0.le tm.1 r) (F.2.1.trans
            (mul_le_mul_of_nonneg_left maxv gb0.le))⟩
      · exact ⟨le_rfl, add_nonneg kt (mul_nonneg gb0.le Sv0)⟩
    have G0 : 0 ≤ ∑ i, Gam v k a (y, t i) :=
      Finset.sum_nonneg fun i _ => (Gam_facts hv hk ac tm bt hy.1.le (ht i)).1
    have G1 : ∑ i, Gam v k a (y, t i) ≤ gb * Sv := by
      rw [hSv, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => (Gam_facts hv hk ac tm bt hy.1.le (ht i)).2.1.trans
        (mul_le_mul_of_nonneg_left (le_abs_self _) gb0.le)
    have n1 : 0 ≤ gb * Sv := G0.trans G1
    have e : Cf t = k/tau + gb * Sv + gb * Sv := by simp only [hCf, ← hSv]; ring
    rw [e]
    simp only [hK, abs_le]
    constructor <;> linarith [A.1, A.2]
  -- `J`, the integral over the levels
  set W : ℝ × (S × (Fin (k+1) → ℝ × R)) → ℝ :=
    {w | G.play.p w.2 < w.1}.indicator (fun w => K w.1 (Ty w.2)) with hW
  have Wm : Measurable W := (Kj.comp (measurable_fst.prodMk (Ty_meas.comp measurable_snd))).indicator
    (measurableSet_lt (pm.comp measurable_snd) measurable_fst)
  have Wi : Integrable W (l.prod m) := by
    have Cm : Integrable (fun ω : S × (Fin (k+1) → ℝ × R) => Cf (Ty ω)) m :=
      (Ty_pres σ ρ (k := k)).integrable_comp_of_integrable Cfi
    refine Integrable.mono' (g := fun w => Cf (Ty w.2)) (Cm.comp_snd l) Wm.aestronglyMeasurable ?_
    have ae1 : ∀ᵐ w ∂(l.prod m), w.1 ∈ Ioo c B :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
    have ae2 : ∀ᵐ w ∂(l.prod m), ∀ i, Ty w.2 i ∈ Ioo (0:ℝ) 1 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_all_iff.2 (T_ae σ ρ (k := k)))
    filter_upwards [ae1, ae2] with w h1 h2
    rw [Real.norm_eq_abs, hW]
    by_cases c' : w ∈ {w : ℝ × (S × (Fin (k+1) → ℝ × R)) | G.play.p w.2 < w.1}
    · rw [indicator_of_mem c']; exact Kb w.1 h1 _ h2
    · rw [indicator_of_notMem c', abs_zero]; exact Cf0 _
  set J : S × (Fin (k+1) → ℝ × R) → ℝ := fun ω => ∫ y, W (y, ω) ∂l with hJ
  have Ji : Integrable J m := Wi.integral_prod_right
  -- the pointwise bounds
  set F : Fin (k+1) → S × (Fin (k+1) → ℝ × R) → ℝ := fun i =>
    {ω | tau < (ω.2 i).1}.indicator (fun ω =>
      (k:ℝ) / (ω.2 i).1 * (G.play.q i ω * (v (ω.2 i).1 - G.play.p ω))) with hF
  set kB : S × (Fin (k+1) → ℝ × R) → ℝ := fun ω =>
    {ω | tau < tmax (Ty ω)}.indicator (fun ω =>
      (k:ℝ) * (v (tmax (Ty ω)) - B) / tmax (Ty ω)) ω with hkB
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
    by_cases c' : ω ∈ {ω | tau < tmax (Ty ω)}
    swap
    · simp only [indicator_of_notMem c', abs_zero]; exact mul_nonneg kt s0
    simp only [indicator_of_mem c']
    have t0 : 0 < tmax (Ty ω) := tm.1.trans c'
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
    set tM := tmax T with htM
    have Ti : ∀ i, T i ∈ Ioo (0:ℝ) 1 := g.1
    have tMI : tM ∈ Ioo (0:ℝ) 1 := tmax_mem Ti
    have cq : c ≤ q := le_max_right _ _
    have aq : a < q := ac.trans_le cq
    have p0 : 0 ≤ p := p_nonneg G.play ω
    set I1 : Fin (k+1) → ℝ := fun i => ∫ y in Ioo q B, Gam v k a (y, T i) with hI1
    set M1 : Fin (k+1) → ℝ := fun i => ∫ y in Ioo q B, Gam v k a (y, T i) / (v (T i) - y)
      with hM1
    have zeroT : ∀ i, T i ≤ tau → ∀ y ∈ Ioo q B, Gam v k a (y, T i) = 0 := fun i c' y hy =>
      (Gam_facts hv hk ac tm bt (cq.trans hy.1.le) (Ti i)).2.2.1 c'
    have zeroq : ∀ i, bet v k (T i) < q → ∀ y ∈ Ioo q B, Gam v k a (y, T i) = 0 := by
      intro i c' y hy
      rw [Gam_eq hv (aq.trans hy.1) (Ti i), if_neg (not_lt.2 (c'.trans hy.1).le)]
    have i1 : ∀ i, IntegrableOn (fun y => Gam v k a (y, T i)) (Ioo q B) := by
      intro i
      have mG : Measurable (fun y => Gam v k a (y, T i)) :=
        (Gam_meas hv hk).comp (measurable_id.prodMk measurable_const)
      refine Integrable.of_bound mG.aestronglyMeasurable (gb * v (T i))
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
    set Rv : ℝ := if tau < tM then k * JC.gz v k q tM + k/tau * (q - p) else 0 with hRv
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
        have g0 : 0 ≤ JC.gz v k q tM :=
          div_nonneg (sub_nonneg.2 (qv c')) (hv.rs_pos hk aq tMI).1.le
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
        have gm : JC.gz v k q (T i) ≤ JC.gz v k q tM := hv.gz_mono_t hk K' aq (Ti i) tMI (le_tmax T i)
        have gk := mul_le_mul_of_nonneg_left gm k0.le
        by_cases c2 : q < bet v k (T i)
        · obtain ⟨_, m2, m3⟩ := mass hv hk ac tm bt cq (Ti i) c1 c2.le
          have vq : 0 < v (T i) - q := sub_pos.2 (c2.trans (hv.bet_lt hk (Ti i)))
          have M1e : M1 i = k * (JC.gz v k q (T i) / (v (T i) - q) - 1 / T i) := m2
          have e2 : (v (T i) - p) * (k / T i + M1 i)
              = k * JC.gz v k q (T i) + (q - p) * (k * (JC.gz v k q (T i) / (v (T i) - q))) := by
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
          have ge : JC.gz v k q (T i) = (v (T i) - q) / T i := by
            unfold JC.gz; rw [hv.rs_low hk aq (Ti i) c2]
          have e2 : (v (T i) - p) * (k / T i + M1 i)
              = k * JC.gz v k q (T i) + (q - p) * (k / T i) := by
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
      · rw [if_pos c', indicator_of_mem (show ω ∈ {ω | tau < tmax (Ty ω)} from c')]
      · rw [if_neg c', indicator_of_notMem (show ω ∉ {ω | tau < tmax (Ty ω)} from c')]
    have kBe : kB ω = if tau < tM then k * (v tM - B) / tM else 0 := by
      by_cases c' : tau < tM
      · rw [if_pos c']
        exact indicator_of_mem (show ω ∈ {ω | tau < tmax (Ty ω)} from c') _
      · rw [if_neg c']
        exact indicator_of_notMem (show ω ∉ {ω | tau < tmax (Ty ω)} from c') _
    have main : (if tau < tM then k * JC.gz v k q tM else 0) - ∑ i, I1 i
        = kB ω + J ω - pen G v tau ω := by
      have t0 := tMI.1
      have BtM : bet v k tM ≤ B := (hv.bet_lt_one hk tMI).le
      have aB : a < B := ac.trans cB
      have gB : JC.gz v k B tM = (v tM - B) / tM := by
        unfold JC.gz; rw [hv.rs_low hk aB tMI BtM]
      rw [kBe, Je, pene]
      by_cases c1 : q ≤ B
      · have pB : max (p - B) 0 = 0 := max_eq_right (by linarith [le_max_left p c])
        have rr : ∀ y ∈ Ioo q B, (k:ℝ) / JC.R2 v k a (y, tM) + Gam v k a (y, tM)
            = k * (JC.rho v k y tM / k) := by
          intro y hy
          have ay : a < y := aq.trans hy.1
          rw [R2_eq ay tMI, Gam_gam hv ay tMI, mul_div_cancel₀ _ k0.ne']
          rfl
        have gi := hv.gz_integral hk (p := q) (q := B) (t := tM) tMI aq c1
        have ri : IntegrableOn (fun y => if tau < tM then
            (k:ℝ) / JC.R2 v k a (y, tM) + Gam v k a (y, tM) else 0) (Ioo q B) := by
          split
          · exact IntegrableOn.congr_fun
              (((intervalIntegrable_iff_integrableOn_Ioo_of_le c1).1 gi.1).const_mul (k:ℝ))
              (fun y hy => (rr y hy).symm) measurableSet_Ioo
          · exact integrableOn_zero
        have Ke : ∫ y in Ioo q B, K y T = (∫ y in Ioo q B,
            (if tau < tM then (k:ℝ) / JC.R2 v k a (y, tM) + Gam v k a (y, tM) else 0))
              - ∑ i, I1 i := by
          rw [hI1]
          simp only
          rw [← integral_finsetSum _ fun i _ => i1 i,
            ← integral_sub ri (integrable_finsetSum _ fun i _ => i1 i)]
        rw [Ke, pB]
        split
        · rename_i c'
          have g2 := gi.2
          rw [intervalIntegral.integral_of_le c1, integral_Ioc_eq_integral_Ioo] at g2
          rw [setIntegral_congr_fun measurableSet_Ioo rr, integral_const_mul, ← g2, gB,
            mul_zero, zero_div]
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
        have gq : JC.gz v k q tM = (v tM - q) / tM := by
          unfold JC.gz; rw [hv.rs_low hk aq tMI (BtM.trans c1.le)]
        rw [I0, e0, setIntegral_empty, pq, max_eq_left (sub_nonneg.2 c1.le)]
        split
        · rw [gq]; field_simp; ring
        · ring
    rw [ere]
    have : Rv ≤ (if tau < tM then k * JC.gz v k q tM else 0) + k/tau * (q - p) := by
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
      have d := decomp G σ ρ y (Finset.univ.erase i) (fun _ => (1:ℝ)) measurable_const
        (integrable_const _)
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
  have lower : ∫ y in Ioo c B, ∫ s, Yf G ρ y s ∂σ
      = ∑ i, ∫ z in c..(bet v k 1), Hm G σ ρ hk i z := by
    rw [setIntegral_congr_fun measurableSet_Ioo (fun y _ => (HmY y).symm),
      integral_finsetSum _ fun i _ => Hi i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_of_le cB.le, integral_Ioc_eq_integral_Ioo]
  have slk : (∑ i, ((∫ ω, Fi G v tau i ω ∂(μ σ ρ k)) - ∫ z in c..(bet v k 1), Hm G σ ρ hk i z))
      = (∑ i, ∫ ω, F i ω ∂m) - ∫ y in Ioo c B, ∫ s, Yf G ρ y s ∂σ := by
    rw [Finset.sum_sub_distrib, lower]; rfl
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
    have Ki : Integrable (K y) P := Cfi.mono' KyM.aestronglyMeasurable (Ty_ae.mono fun t ht => by
      rw [Real.norm_eq_abs]; exact Kb y hy t ht)
    have d := decomp G σ ρ y Finset.univ (K y) KyM Ki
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
      refine Ki.bdd_mul (c := 1) (prodm s).aestronglyMeasurable (ae_of_all _ fun t => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (prod01 s t).1]; exact (prod01 s t).2
    have Zm : StronglyMeasurable Z := by
      have : Measurable (fun w : S × (Fin (k+1) → ℝ) =>
          (∏ j, cf G ρ y w.1 j (w.2 j)) * K y w.2) := by
        refine (Finset.measurable_fun_prod _ fun j _ => ?_).mul (KyM.comp measurable_snd)
        exact (cf_meas G ρ j).comp (((measurable_const (a := y)).prodMk measurable_fst).prodMk
          ((measurable_pi_apply j).comp measurable_snd))
      exact this.stronglyMeasurable.integral_prod_right' (ν := P)
    have Zi : Integrable Z σ := by
      refine Integrable.of_bound Zm.aestronglyMeasurable (∫ t, Cf t ∂P) (ae_of_all _ fun s => ?_)
      refine norm_integral_le_of_norm_le Cfi (Ty_ae.mono fun t ht => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (prod01 s t).1]
      exact (mul_le_mul (prod01 s t).2 (Kb y hy t ht) (abs_nonneg _) zero_le_one).trans_eq
        (one_mul _)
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
        exact add_nonneg (div_nonneg k0.le (hv.rs_pos hk ay (tmax_mem ht)).1.le)
          (by rw [Gam_gam hv ay (tmax_mem ht)]; exact hv.gam_nonneg hk ay (tmax_mem ht))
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
    have e1 : ∫ ω, kB ω ∂m = ∫ t, f (tmax t) ∂P := by
      have mp := Ty_pres σ ρ (k := k)
      have : ∫ t, f (tmax t) ∂P = ∫ ω, f (tmax (Ty ω)) ∂m := by
        rw [← hP] at mp
        rw [← mp.map_eq]
        exact integral_map mp.measurable.aemeasurable
          (fm.comp tmax_meas).aestronglyMeasurable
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
  have Eer : ∫ ω, er ω ∂m ≤ k * (((k:ℝ)+1) * Real.exp 3) * (c - a) := by
    have e1 : ∫ ω, er ω ∂m = k/tau * ∫ z in (0:ℝ)..c, Fp G σ ρ z := by
      rw [her, integral_const_mul, Ep_eq G σ ρ c0]
    have e2 : ∫ z in (0:ℝ)..c, Fp G σ ρ z ≤ (c - a) * (((k:ℝ)+1) * Real.exp 3 * tau) := by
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
      exact hp
    rw [e1]
    refine (mul_le_mul_of_nonneg_left e2 kt).trans_eq ?_
    have := tm.1.ne'
    field_simp
  rw [slk]
  linarith

include hk hv h in
/-- the price is at most `B`, and (P) is an equality at almost every level and state. -/
theorem chain (K' : CondK v k) : (∀ᵐ ω ∂(μ σ ρ k), G.play.p ω ≤ bet v k 1) ∧
    (∀ᵐ y ∂(volume.restrict (Ioo a (bet v k 1))), ∀ᵐ s ∂σ, Xf G ρ v y s = Yf G ρ y s) ∧
    (∀ i, ∀ᵐ t ∂τ, Ut G σ ρ v i t = (v t - bet v k t) * Hm G σ ρ hk i (bet v k t)) := by
  set m := μ σ ρ k with hm
  set B := bet v k 1 with hB
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  have h2 : (1/2 : ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  have aB : a < B := lt_of_le_of_lt (hv.a_le_bet hk h2) (hv.bet_lt_one hk h2)
  have B0 : 0 ≤ B := hv.a0.trans aB.le
  -- levels at which the price bound holds
  have lev : ∀ t1 ∈ Ioo (0:ℝ) 1, ∃ tau ∈ Ioo (0:ℝ) 1, tau ≤ t1 ∧ a < bet v k tau ∧
      bet v k tau < B ∧ bet v k tau ≤ bet v k t1 ∧
      Fp G σ ρ (bet v k tau) ≤ ((k:ℝ)+1) * Real.exp 3 * tau := by
    intro t1 h1
    obtain ⟨tau, t0, tle, e1, sc⟩ := scales hk hv h1.1
    have tm : tau ∈ Ioo (0:ℝ) 1 := ⟨t0, tle.trans_lt h1.2⟩
    have h2 : tau/2 ∈ Ioo (0:ℝ) 1 := ⟨half_pos t0, (half_lt_self t0).trans tm.2⟩
    exact ⟨tau, tm, tle, (hv.a_le_bet hk h2).trans_lt (hv.bet_mono hk h2 tm (half_lt_self t0)),
      hv.bet_lt_one hk tm, (hv.bet_mono hk).monotoneOn tm h1 tle,
      price_at_scale G σ ρ hk hv h t0 e1 sc⟩
  have key : ∀ c0 tau0, a < c0 → c0 < B → tau0 ∈ Ioo (0:ℝ) 1 → bet v k tau0 = c0 →
      (∫ y in Ioo c0 B, ∫ s, (Yf G ρ y s - Xf G ρ v y s) ∂σ) = 0 ∧
      (∫ ω, pen G v tau0 ω ∂m) = 0 ∧
      (∀ i, (∫ ω, Fi G v tau0 i ω ∂m) - (∫ z in c0..B, Hm G σ ρ hk i z) = 0) := by
    intro c0 tau0 ac0 c0B t0 b0
    set A := ∫ y in Ioo c0 B, ∫ s, (Yf G ρ y s - Xf G ρ v y s) ∂σ with hA
    set P := ∫ ω, pen G v tau0 ω ∂m with hP
    have gnn : ∀ y, a < y → 0 ≤ ∫ s, (Yf G ρ y s - Xf G ρ v y s) ∂σ := fun y ay =>
      integral_nonneg fun s => sub_nonneg.2 (XY G ρ hk hv ay s).2
    have A0 : 0 ≤ A := setIntegral_nonneg measurableSet_Ioo fun y hy => gnn y (ac0.trans hy.1)
    have P0 : 0 ≤ P := integral_nonneg fun ω => pen_nonneg G t0.1.le ω
    set sl : Fin (k+1) → ℝ := fun i =>
      (∫ ω, Fi G v tau0 i ω ∂m) - (∫ z in c0..B, Hm G σ ρ hk i z) with hsl
    have nnE : ∀ (tau' : ℝ) (i : Fin (k+1)), 0 ≤ tau' → ∀ᵐ t ∂(volume.restrict (Ioo tau' 1)),
        0 ≤ (k:ℝ)/t * Ut G σ ρ v i t - JC.gg' v k t * Hm G σ ρ hk i (bet v k t) := by
      intro tau' i t0'
      have U := Ut_ge G σ ρ hk hv h i
      have U' := ae_restrict_of_ae_restrict_of_subset
        (show Ioo tau' 1 ⊆ Ioo (0:ℝ) 1 from Ioo_subset_Ioo t0' le_rfl) U
      filter_upwards [U', ae_restrict_mem measurableSet_Ioo] with t ht tI
      have tp : 0 < t := lt_of_le_of_lt t0' tI.1
      have := mul_le_mul_of_nonneg_left ht (div_nonneg k0.le tp.le)
      unfold JC.gg'
      rw [mul_assoc]; linarith
    have SL := fun i => slack G σ ρ hk hv h ac0 c0B t0 b0 i
    have sl0 : ∀ i, 0 ≤ sl i := fun i => by
      simp only [hsl]; rw [(SL i).2]; exact integral_nonneg_of_ae (nnE tau0 i t0.1.le)
    have SL0 : 0 ≤ ∑ i, sl i := Finset.sum_nonneg fun i _ => sl0 i
    have small : ∀ e : ℝ, 0 < e → A + P + ∑ i, sl i ≤ e := by
      intro e e0
      set D1 : ℝ := ((k:ℝ)+1) * B with hD1
      set D2 : ℝ := k * (((k:ℝ)+1) * Real.exp 3) with hD2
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
      obtain ⟨s1, sm, bs⟩ := hv.bet_surj hk ac cB
      have sd : s1 < d := by
        by_contra h'
        have := (hv.bet_mono hk).monotoneOn dI sm (not_lt.1 h')
        rw [bs] at this
        exact absurd cd (not_lt.2 this)
      obtain ⟨tau, tm, tle, ac', cB', le', hp⟩ := lev s1 sm
      rw [bs] at le'
      have td : tau < d := tle.trans_lt sd
      have tt0 : tau ≤ tau0 := td.le.trans ((min_le_left _ _).trans (min_le_left _ _))
      obtain ⟨gi, _, cbd⟩ := chain_bound G σ ρ hk hv h K' ac' cB' tm rfl hp
      have mA : A ≤ ∫ y in Ioo (bet v k tau) B, ∫ s, (Yf G ρ y s - Xf G ρ v y s) ∂σ := by
        refine setIntegral_mono_set gi ?_ (ae_of_all _ fun x hx =>
          Ioo_subset_Ioo (le'.trans cc0.le) le_rfl hx)
        exact (ae_restrict_mem measurableSet_Ioo).mono fun y hy => gnn y (ac'.trans hy.1)
      have mP : P ≤ ∫ ω, pen G v tau ω ∂m := by
        refine integral_mono_ae (pen_int G σ ρ hk hv h t0.1) (pen_int G σ ρ hk hv h tm.1) ?_
        filter_upwards [good_ae G σ ρ hv h] with ω g
        have tM := (tmax_mem g.1).1.le
        have nn : 0 ≤ (k:ℝ) * max (G.play.p ω - bet v k 1) 0 / tmax (Ty ω) :=
          div_nonneg (mul_nonneg k0.le (le_max_right _ _)) tM
        unfold pen
        by_cases c' : ω ∈ {ω | tau0 < tmax (Ty ω)}
        · have c'' : ω ∈ {ω | tau < tmax (Ty ω)} :=
            show tau < tmax (Ty ω) from lt_of_le_of_lt tt0 c'
          rw [indicator_of_mem c', indicator_of_mem c'']
        · rw [indicator_of_notMem c']
          exact indicator_apply_nonneg fun _ => nn
      have mS : ∑ i, sl i ≤ ∑ i, ((∫ ω, Fi G v tau i ω ∂m)
          - ∫ z in (bet v k tau)..B, Hm G σ ρ hk i z) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have S' := slack G σ ρ hk hv h ac' cB' tm rfl i
        simp only [hsl]
        rw [(SL i).2, S'.2]
        exact setIntegral_mono_set S'.1 (nnE tau i tm.1.le)
          (ae_of_all _ fun x hx => Ioo_subset_Ioo tt0 le_rfl hx)
      have t1 : D1 * tau^k ≤ e/2 := by
        have tk : tau^k ≤ tau := pow_le_of_le_one tm.1.le tm.2.le (by omega)
        have te : tau ≤ e / (2 * (D1+1)) := td.le.trans (min_le_right _ _)
        refine (mul_le_mul_of_nonneg_left (tk.trans te) D10).trans ?_
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        nlinarith
      have t2 : D2 * (bet v k tau - a) ≤ e/2 := by
        have : bet v k tau - a ≤ e/(2*D2) := by
          have := min_le_right (min ((a + bet v k d)/2) ((a+c0)/2)) (a + e/(2*D2))
          linarith [le']
        refine (mul_le_mul_of_nonneg_left this D20.le).trans_eq ?_
        have := D20.ne'
        field_simp
      linarith
    have le : A + P + ∑ i, sl i ≤ 0 := le_of_forall_pos_le_add fun e e0 => by
      rw [zero_add]; exact small e e0
    refine ⟨by linarith, by linarith, fun i => ?_⟩
    have := Finset.single_le_sum (f := sl) (fun j _ => sl0 j) (Finset.mem_univ i)
    exact le_antisymm (by simp only [hsl] at this ⊢; linarith) (sl0 i)
  -- a sequence of levels `c0 ↓ a`
  have seq : ∀ n : ℕ, ∃ c0 tau0, a < c0 ∧ c0 < B ∧ tau0 ∈ Ioo (0:ℝ) 1 ∧ bet v k tau0 = c0 ∧
      c0 ≤ a + 1/(n+1) ∧ tau0 ≤ 1/(n+2) ∧ Fp G σ ρ c0 ≤ ((k:ℝ)+1) * Real.exp 3 * tau0 := by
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
    set c1 : ℝ := min ((a + bet v k d)/2) (a + 1/((n:ℝ)+1)) with hc
    have ac : a < c1 := lt_min (by linarith) (by linarith)
    have cd : c1 < bet v k d := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have cB : c1 < B := cd.trans (hv.bet_lt_one hk dI)
    obtain ⟨s1, sm, bs⟩ := hv.bet_surj hk ac cB
    have sd : s1 < d := by
      by_contra h'
      have := (hv.bet_mono hk).monotoneOn dI sm (not_lt.1 h')
      rw [bs] at this
      exact absurd cd (not_lt.2 this)
    obtain ⟨tau, tm, tle, ac', cB', le', hp⟩ := lev s1 sm
    rw [bs] at le'
    exact ⟨_, tau, ac', cB', tm, rfl, le'.trans (min_le_right _ _), tle.trans sd.le, hp⟩
  choose c0 t0 ac cB tm bt cle tle hpl using seq
  refine ⟨?_, ?_, ?_⟩
  · have each : ∀ n, ∀ᵐ ω ∂m, t0 n < tmax (Ty ω) → G.play.p ω ≤ B := by
      intro n
      have z := (integral_eq_zero_iff_of_nonneg (fun ω => pen_nonneg G (tm n).1.le ω)
        (pen_int G σ ρ hk hv h (tm n).1)).1 (key _ _ (ac n) (cB n) (tm n) (bt n)).2.1
      filter_upwards [z] with ω hω c'
      have e : pen G v (t0 n) ω = k * max (G.play.p ω - B) 0 / tmax (Ty ω) :=
        indicator_of_mem (show ω ∈ {ω | t0 n < tmax (Ty ω)} from c') _
      rw [e] at hω
      have t' : tmax (Ty ω) ≠ 0 := ((tm n).1.trans c').ne'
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
      obtain ⟨gi, gs, _⟩ := chain_bound G σ ρ hk hv h K' (ac n) (cB n) (tm n) (bt n) (hpl n)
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
  · intro i
    have each : ∀ n, ∀ᵐ t ∂(volume.restrict (Ioo (t0 n) 1)),
        Ut G σ ρ v i t = (v t - bet v k t) * Hm G σ ρ hk i (bet v k t) := by
      intro n
      have S' := slack G σ ρ hk hv h (ac n) (cB n) (tm n) (bt n) i
      have z := (key _ _ (ac n) (cB n) (tm n) (bt n)).2.2 i
      rw [S'.2] at z
      have U' := ae_restrict_of_ae_restrict_of_subset
        (show Ioo (t0 n) 1 ⊆ Ioo (0:ℝ) 1 from Ioo_subset_Ioo (tm n).1.le le_rfl)
        (Ut_ge G σ ρ hk hv h i)
      have nn : ∀ᵐ t ∂(volume.restrict (Ioo (t0 n) 1)),
          0 ≤ (k:ℝ)/t * Ut G σ ρ v i t - JC.gg' v k t * Hm G σ ρ hk i (bet v k t) := by
        filter_upwards [U', ae_restrict_mem measurableSet_Ioo] with t ht tI
        have tp : 0 < t := (tm n).1.trans tI.1
        have := mul_le_mul_of_nonneg_left ht (div_nonneg k0.le tp.le)
        unfold JC.gg'
        rw [mul_assoc]; linarith
      have z' := (integral_eq_zero_iff_of_nonneg_ae nn S'.1).1 z
      filter_upwards [z', ae_restrict_mem measurableSet_Ioo] with t ht tI
      have tp : 0 < t := (tm n).1.trans tI.1
      have e : (k:ℝ)/t * (Ut G σ ρ v i t
          - (v t - bet v k t) * Hm G σ ρ hk i (bet v k t)) = 0 := by
        simp only [Pi.zero_apply] at ht
        unfold JC.gg' at ht
        rw [mul_assoc] at ht
        rw [mul_sub]; exact ht
      rcases mul_eq_zero.1 e with h' | h'
      · exact absurd h' (div_pos k0 tp).ne'
      · exact sub_eq_zero.1 h'
    have cover : Ioo (0:ℝ) 1 = ⋃ n, Ioo (t0 n) 1 := by
      ext t
      simp only [mem_iUnion, mem_Ioo]
      constructor
      · rintro ⟨h1, h2'⟩
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt h1
        refine ⟨n, lt_of_le_of_lt ((tle n).trans ?_) hn, h2'⟩
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      · rintro ⟨n, h1, h2'⟩
        exact ⟨(tm n).1.trans h1, h2'⟩
    show ∀ᵐ t ∂(volume.restrict (Ioo (0:ℝ) 1)), _
    rw [cover, ae_restrict_iUnion_eq, eventually_iSup]
    exact each

end B77D
end
end ChainH

section Strat
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace B77D
open B73 B77

variable {a : ℝ} {v : ℝ → ℝ} {k : ℕ}
variable {S R : Type*} [MeasurableSpace S] [MeasurableSpace R]
  (G : Rule k S R) (σ : Measure S) (ρ : Measure R)
  [IsProbabilityMeasure σ] [IsProbabilityMeasure ρ]

lemma mem_of_pos {α : Type*} [MeasurableSpace α] {m : Measure α} {E : Set α} (hE : m E ≠ 0)
    {P : α → Prop} (hP : ∀ᵐ x ∂m, P x) : ∃ x ∈ E, P x := by
  by_contra c
  push Not at c
  exact hE (measure_mono_null (fun x hx => c x hx) (ae_iff.1 hP))

/-- Fixed bids: one bid `d`, also above `β(1)`. -/
lemma fixedD (hk : 1 ≤ k) (hv : JC v a) (h : G.NSR σ ρ v) (i : Fin (k+1)) (d : ℝ) (d0 : 0 ≤ d) :
    ∀ᵐ t ∂τ, d < v t → (v t - d) * Hm G σ ρ hk i d ≤ Ut G σ ρ v i t := by
  have W1 : ∀ i t, G.play.W σ ρ i t ≤ 1 := B77.W_le G.play σ ρ
  have mul_fin : ∀ (x : ℝ) (w : ℝ≥0∞), w ≤ 1 → ENNReal.ofReal x * w ≠ ∞ :=
    fun x _ hw => B77D.mul_fin x hw
  have Wg1 : ∀ g i t, G.Wg σ ρ g i t ≤ 1 := Wg_le_one G σ ρ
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
  have v0' : ∀ᵐ t ∂τ, 0 ≤ v t := τ_ae_mem.mono fun t tm => hv.a0.trans (hv.a_lt tm).le
  filter_upwards [fixed i d d0, v0'] with t ht v0 dv
  have um : Measurable (fun ω : S × (Fin (k+1) → ℝ × R) => upd i t ω) := upd_meas2 i t
  set q : S × (Fin (k+1) → ℝ × R) → ℝ := fun ω => G.play.q i (upd i t ω) with hq
  set qb : S × (Fin (k+1) → ℝ × R) → ℝ := fun ω =>
    G.play.q i (upd i t ω) * G.play.b i (upd i t ω) with hqb
  have qm : Measurable q := (G.play.hqm i).comp um
  have qbm : Measurable qb := qm.mul ((G.play.bm i).comp um)
  have q0 : ∀ ω, 0 ≤ q ω := fun ω => G.play.hq0 _ _
  have qb0 : ∀ ω, 0 ≤ qb ω := fun ω => mul_nonneg (q0 ω) (G.hB0 _ _)
  have qi : Integrable q (μ σ ρ k) := Integrable.of_bound qm.aestronglyMeasurable 1
    (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (q0 ω)]; exact G.play.q_le_one _ _)
  have NRt := ht dv
  have W1i : G.play.W σ ρ i t ≤ 1 := B77.W_le G.play σ ρ i t
  have Wfin : ENNReal.ofReal (v t) * G.play.W σ ρ i t ≠ ∞ := mul_fin _ _ W1i
  have We : G.play.W σ ρ i t = ENNReal.ofReal (∫ ω, q ω ∂(μ σ ρ k)) := by
    rw [ofReal_integral_eq_lintegral_ofReal qi (ae_of_all _ q0)]; rfl
  have Pfin : G.play.Pay σ ρ i t ≠ ∞ :=
    ne_top_of_le_ne_top Wfin (le_trans (le_add_self) NRt)
  have Pdef : G.play.Pay σ ρ i t = ∫⁻ ω, ENNReal.ofReal (qb ω) ∂(μ σ ρ k) := rfl
  have qbi : Integrable qb (μ σ ρ k) := by
    refine ⟨qbm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ qb0), ← Pdef]
    exact Pfin.lt_top
  have Pe : G.play.Pay σ ρ i t = ENNReal.ofReal (∫ ω, qb ω ∂(μ σ ρ k)) := by
    rw [ofReal_integral_eq_lintegral_ofReal qbi (ae_of_all _ qb0), Pdef]
  have Ue : Ut G σ ρ v i t = v t * (∫ ω, q ω ∂(μ σ ρ k)) - ∫ ω, qb ω ∂(μ σ ρ k) := by
    rw [← integral_const_mul, ← integral_sub (qi.const_mul _) qbi]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    show q ω * (v t - G.play.p (upd i t ω)) = v t * q ω - qb ω
    by_cases z : q ω = 0
    · simp only [hqb, ← show q ω = G.play.q i (upd i t ω) from rfl, z]; ring
    have e : G.play.b i (upd i t ω) = G.play.p (upd i t ω) := by
      have le1 : G.play.b i (upd i t ω) ≤ G.play.p (upd i t ω) := by
        unfold Play.p
        exact Finset.le_sup' (fun j => G.play.b j (upd i t ω)) (Finset.mem_univ i)
      have le2 : G.play.p (upd i t ω) ≤ G.play.b i (upd i t ω) := by
        unfold Play.p
        exact Finset.sup'_le _ _ fun j _ => G.play.hqw i (upd i t ω) z j
      exact le_antisymm le1 le2
    simp only [hqb, ← show q ω = G.play.q i (upd i t ω) from rfl, e]; ring
  have H0 : 0 ≤ Hm G σ ρ hk i d := measureReal_nonneg
  have I0 : 0 ≤ ∫ ω, q ω ∂(μ σ ρ k) := integral_nonneg q0
  have I1 : 0 ≤ ∫ ω, qb ω ∂(μ σ ρ k) := integral_nonneg qb0
  rw [We, Pe, ← ENNReal.ofReal_mul v0, ← show Hm G σ ρ hk i d = G.play.H σ ρ hk i d from rfl,
    ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.2 dv.le) H0) I1,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg v0 I0)] at NRt
  rw [Ue]; linarith

/-- Fixed bids: all bids up to `β(1)` at once. -/
lemma nsrD (hk : 1 ≤ k) (hv : JC v a) (h : G.NSR σ ρ v) (i : Fin (k+1)) :
    ∀ᵐ t ∂τ, ∀ d, 0 ≤ d → d ≤ bet v k 1 → d < v t →
      (v t - d) * Hm G σ ρ hk i d ≤ Ut G σ ρ v i t := by
  have W1 : ∀ i t, G.play.W σ ρ i t ≤ 1 := B77.W_le G.play σ ρ
  have v0' : ∀ᵐ t ∂τ, 0 ≤ v t := τ_ae_mem.mono fun t tm => hv.a0.trans (hv.a_lt tm).le
  filter_upwards [noRegretC G σ ρ hk hv h i, v0'] with t ht v0 d d0 dB dv
  have um : Measurable (fun ω : S × (Fin (k+1) → ℝ × R) => upd i t ω) := upd_meas2 i t
  set q : S × (Fin (k+1) → ℝ × R) → ℝ := fun ω => G.play.q i (upd i t ω) with hq
  set qb : S × (Fin (k+1) → ℝ × R) → ℝ := fun ω =>
    G.play.q i (upd i t ω) * G.play.b i (upd i t ω) with hqb
  have qm : Measurable q := (G.play.hqm i).comp um
  have qbm : Measurable qb := qm.mul ((G.play.bm i).comp um)
  have q0 : ∀ ω, 0 ≤ q ω := fun ω => G.play.hq0 _ _
  have qb0 : ∀ ω, 0 ≤ qb ω := fun ω => mul_nonneg (q0 ω) (G.hB0 _ _)
  have qi : Integrable q (μ σ ρ k) := Integrable.of_bound qm.aestronglyMeasurable 1
    (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (q0 ω)]; exact G.play.q_le_one _ _)
  have NRt := ht d d0 dB dv
  have W1 : G.play.W σ ρ i t ≤ 1 := B77.W_le G.play σ ρ i t
  have Wfin : ENNReal.ofReal (v t) * G.play.W σ ρ i t ≠ ∞ := mul_fin _ W1
  have We : G.play.W σ ρ i t = ENNReal.ofReal (∫ ω, q ω ∂(μ σ ρ k)) := by
    rw [ofReal_integral_eq_lintegral_ofReal qi (ae_of_all _ q0)]; rfl
  have Pfin : G.play.Pay σ ρ i t ≠ ∞ :=
    ne_top_of_le_ne_top Wfin (le_trans (le_add_self) NRt)
  have Pdef : G.play.Pay σ ρ i t = ∫⁻ ω, ENNReal.ofReal (qb ω) ∂(μ σ ρ k) := rfl
  have qbi : Integrable qb (μ σ ρ k) := by
    refine ⟨qbm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ qb0), ← Pdef]
    exact Pfin.lt_top
  have Pe : G.play.Pay σ ρ i t = ENNReal.ofReal (∫ ω, qb ω ∂(μ σ ρ k)) := by
    rw [ofReal_integral_eq_lintegral_ofReal qbi (ae_of_all _ qb0), Pdef]
  have Ue : Ut G σ ρ v i t = v t * (∫ ω, q ω ∂(μ σ ρ k)) - ∫ ω, qb ω ∂(μ σ ρ k) := by
    rw [← integral_const_mul, ← integral_sub (qi.const_mul _) qbi]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    show q ω * (v t - G.play.p (upd i t ω)) = v t * q ω - qb ω
    by_cases z : q ω = 0
    · simp only [hqb, ← show q ω = G.play.q i (upd i t ω) from rfl, z]; ring
    have e : G.play.b i (upd i t ω) = G.play.p (upd i t ω) := by
      have le1 : G.play.b i (upd i t ω) ≤ G.play.p (upd i t ω) := by
        unfold Play.p
        exact Finset.le_sup' (fun j => G.play.b j (upd i t ω)) (Finset.mem_univ i)
      have le2 : G.play.p (upd i t ω) ≤ G.play.b i (upd i t ω) := by
        unfold Play.p
        exact Finset.sup'_le _ _ fun j _ => G.play.hqw i (upd i t ω) z j
      exact le_antisymm le1 le2
    simp only [hqb, ← show q ω = G.play.q i (upd i t ω) from rfl, e]; ring
  have H0 : 0 ≤ Hm G σ ρ hk i d := measureReal_nonneg
  have I0 : 0 ≤ ∫ ω, q ω ∂(μ σ ρ k) := integral_nonneg q0
  have I1 : 0 ≤ ∫ ω, qb ω ∂(μ σ ρ k) := integral_nonneg qb0
  rw [We, Pe, ← ENNReal.ofReal_mul v0, ← show Hm G σ ρ hk i d = G.play.H σ ρ hk i d from rfl,
    ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.2 dv.le) H0) I1,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg v0 I0)] at NRt
  rw [Ue]; linarith

set_option maxHeartbeats 4000000 in
/-- `H_i(β t) = t^(N-1)`. -/
lemma Gpow (hk : 1 ≤ k) (hv : JC v a) (h : G.NSR σ ρ v) (i : Fin (k+1))
    (pB : ∀ᵐ ω ∂(μ σ ρ k), G.play.p ω ≤ bet v k 1)
    (key : ∀ᵐ t ∂τ, Ut G σ ρ v i t = (v t - bet v k t) * Hm G σ ρ hk i (bet v k t)) :
    ∀ t ∈ Ioo (0:ℝ) 1, Hm G σ ρ hk i (bet v k t) = t^k := by
  set B := bet v k 1 with hB
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  set Gf : ℝ → ℝ := fun t => Hm G σ ρ hk i (bet v k t) with hGf
  have H0 : ∀ z, 0 ≤ Hm G σ ρ hk i z := fun _ => measureReal_nonneg
  have H1 : ∀ z, Hm G σ ρ hk i z ≤ 1 := fun _ => measureReal_le_one
  have Hmono : Monotone (Hm G σ ρ hk i) := fun x y xy =>
    measureReal_mono fun ω (hω : G.play.M hk i ω < x) => lt_of_lt_of_le hω xy
  have G0 : ∀ t, 0 ≤ Gf t := fun t => H0 _
  have G1 : ∀ t, Gf t ≤ 1 := fun t => H1 _
  have bmono : StrictMonoOn (bet v k) (Ioc 0 1) := by
    intro x hx y hy xy
    have xI : x ∈ Ioo (0:ℝ) 1 := ⟨hx.1, xy.trans_le hy.2⟩
    rcases hy.2.eq_or_lt with e | h'
    · rw [e]; exact hv.bet_lt_one hk xI
    · exact hv.bet_mono hk xI ⟨hy.1, h'⟩ xy
  have Gmono : MonotoneOn Gf (Ioc 0 1) := fun x hx y hy xy =>
    Hmono (bmono.monotoneOn hx hy xy)
  have dense : ∀ {P : ℝ → Prop}, (∀ᵐ t ∂τ, P t) → ∀ l u : ℝ, 0 ≤ l → u ≤ 1 → l < u →
      ∃ x ∈ Ioo l u, P x := by
    intro P hP l u l0 u1 lu
    have sub : Ioo l u ⊆ Ioo (0:ℝ) 1 := Ioo_subset_Ioo l0 u1
    have ne : (volume.restrict (Ioo l u)) univ ≠ 0 := by
      rw [Measure.restrict_apply_univ, Real.volume_Ioo]
      exact (ENNReal.ofReal_pos.2 (sub_pos.2 lu)).ne'
    have both : ∀ᵐ x ∂(volume.restrict (Ioo l u)), x ∈ Ioo l u ∧ P x := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset sub hP,
        ae_restrict_mem measurableSet_Ioo] with x h1 h3
      exact ⟨h3, h1⟩
    obtain ⟨x, _, hx⟩ := mem_of_pos ne both
    exact ⟨x, hx.1, hx.2⟩
  -- the two-sided inequality on a set of full measure
  set E : ℝ → Prop := fun x => Ut G σ ρ v i x = (v x - bet v k x) * Gf x ∧
    (∀ d, 0 ≤ d → d ≤ B → d < v x → (v x - d) * Hm G σ ρ hk i d ≤ Ut G σ ρ v i x) ∧
    x ∈ Ioo (0:ℝ) 1 with hE
  have Ea : ∀ᵐ x ∂τ, E x := by
    filter_upwards [key, nsrD G σ ρ hk hv h i, τ_ae_mem] with x h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have ineqE : ∀ s x, s ∈ Ioo (0:ℝ) 1 → E x → (v x - bet v k s) * Gf s ≤ (v x - bet v k x) * Gf x := by
    intro s x hs hx
    obtain ⟨h1, h2, xm⟩ := hx
    by_cases c : bet v k s < v x
    · rw [← h1]
      exact h2 _ (hv.a0.trans (hv.a_le_bet hk hs)) (hv.bet_lt_one hk hs).le c
    · refine (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (not_lt.1 c)) (G0 _)).trans ?_
      exact mul_nonneg (sub_nonneg.2 (hv.bet_lt hk xm).le) (G0 _)
  -- `t^k (v - β)` is nondecreasing
  have Rm : ∀ s ∈ Ioo (0:ℝ) 1, ∀ t ∈ Ioo (0:ℝ) 1, s ≤ t →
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
  have bcont : ∀ t ∈ Ioo (0:ℝ) 1, ContinuousAt (bet v k) t := fun t ht =>
    (hv.bet_cont_Ioc hk).continuousAt
      (mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Ioc_self)
  -- `G` is continuous
  have Gc : ∀ t ∈ Ioo (0:ℝ) 1, ContinuousAt Gf t := by
    intro t ht
    set d : ℝ := t/2 with hd
    have dI : d ∈ Ioo (0:ℝ) 1 := ⟨half_pos ht.1, (half_lt_self ht.1).trans ht.2⟩
    set m0 : ℝ := d^k * (v d - bet v k d) with hm0
    have m00 : 0 < m0 := mul_pos (pow_pos dI.1 _) (sub_pos.2 (hv.bet_lt hk dI))
    have low : ∀ x ∈ Ioo (0:ℝ) 1, d ≤ x → m0 ≤ v x - bet v k x := fun x hx dx =>
      (Rm d dI x hx dx).trans (mul_le_of_le_one_left (sub_nonneg.2 (hv.bet_lt hk hx).le)
        (pow_le_one₀ hx.1.le hx.2.le))
    rw [Metric.continuousAt_iff]
    intro e e0
    obtain ⟨r, r0, hr⟩ := Metric.continuousAt_iff.1 (bcont t ht) (e * m0 / 2) (by positivity)
    set r' : ℝ := min r (min (t/2) (1-t)) with hr'
    have r'0 : 0 < r' := lt_min r0 (lt_min (half_pos ht.1) (sub_pos.2 ht.2))
    have r1 : r' ≤ r := min_le_left _ _
    have r2 : r' ≤ t/2 := (min_le_right _ _).trans (min_le_left _ _)
    have r3 : r' ≤ 1-t := (min_le_right _ _).trans (min_le_right _ _)
    have td : d ≤ t - r' := by rw [hd]; linarith
    obtain ⟨x, xI, hx⟩ := dense Ea (t - r') t (dI.1.le.trans td) ht.2.le (by linarith)
    obtain ⟨y, yI, hy⟩ := dense Ea t (t + r') ht.1.le (by linarith) (by linarith)
    have xm := hx.2.2
    have ym := hy.2.2
    have dx : d ≤ x := td.trans xI.1.le
    have xy : x ≤ y := (xI.2.trans yI.1).le
    have gxy := Gmono ⟨xm.1, xm.2.le⟩ ⟨ym.1, ym.2.le⟩ xy
    have bxy := bmono.monotoneOn ⟨xm.1, xm.2.le⟩ ⟨ym.1, ym.2.le⟩ xy
    have l := ineqE y x ym hx
    have bnd : m0 * (Gf y - Gf x) ≤ bet v k y - bet v k x := by
      have h2 : (v x - bet v k x) * (Gf y - Gf x) ≤ (bet v k y - bet v k x) * Gf y := by nlinarith
      exact (mul_le_mul_of_nonneg_right (low x xm dx) (sub_nonneg.2 gxy)).trans
        (h2.trans (mul_le_of_le_one_right (sub_nonneg.2 bxy) (G1 y)))
    have bx := hr (x := x) (by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [xI.1, xI.2])
    have bY := hr (x := y) (by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [yI.1, yI.2])
    rw [Real.dist_eq, abs_lt] at bx bY
    have small : Gf y - Gf x < e := by
      have : m0 * (Gf y - Gf x) < m0 * e := by
        refine bnd.trans_lt ?_
        have : m0 * e = e * m0/2 + e * m0/2 := by ring
        rw [this]; linarith [bx.1, bY.2]
      exact lt_of_mul_lt_mul_left this m00.le
    refine ⟨min (t - x) (y - t), lt_min (sub_pos.2 xI.2) (sub_pos.2 yI.1), fun u hu => ?_⟩
    rw [Real.dist_eq, abs_lt] at hu ⊢
    have m1 := min_le_left (t - x) (y - t)
    have m2 := min_le_right (t - x) (y - t)
    have xu : x ≤ u := by linarith [hu.1]
    have uy : u ≤ y := by linarith [hu.2]
    have uI : u ∈ Ioc (0:ℝ) 1 := ⟨xm.1.trans_le xu, uy.trans ym.2.le⟩
    have tI : t ∈ Ioc (0:ℝ) 1 := ⟨ht.1, ht.2.le⟩
    have a1 := Gmono ⟨xm.1, xm.2.le⟩ uI xu
    have a2 := Gmono uI ⟨ym.1, ym.2.le⟩ uy
    have a3 := Gmono ⟨xm.1, xm.2.le⟩ tI xI.2.le
    have a4 := Gmono tI ⟨ym.1, ym.2.le⟩ yI.1.le
    constructor <;> linarith
  -- the inequality for all types
  have ineq : ∀ s ∈ Ioo (0:ℝ) 1, ∀ t ∈ Ioo (0:ℝ) 1,
      (v t - bet v k s) * Gf s ≤ (v t - bet v k t) * Gf t := by
    intro s hs t ht
    have : ∀ n : ℕ, ∃ x ∈ Ioo t (min (t + 1/((n:ℝ)+1)) 1), E x := fun n =>
      dense Ea t _ ht.1.le (min_le_right _ _) (lt_min (by
        have : (0:ℝ) < 1/((n:ℝ)+1) := by positivity
        linarith) ht.2)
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
    have bx : Tendsto (fun n => bet v k (x n)) atTop (𝓝 (bet v k t)) := (bcont t ht).tendsto.comp xt
    have Gx : Tendsto (fun n => Gf (x n)) atTop (𝓝 (Gf t)) := (Gc t ht).tendsto.comp xt
    exact le_of_tendsto_of_tendsto' ((vx.sub_const _).mul_const _) ((vx.sub bx).mul Gx)
      fun n => ineqE s (x n) hs (xP n)
  -- `G t = C t^k`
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
        (Gc t tI).tendsto.mono_left nhdsWithin_le_nhds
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
  set C : ℝ := Gf t * (t^k)⁻¹ with hC
  have eq : ∀ u ∈ Ioo (0:ℝ) 1, Gf u = C * u^k := by
    intro u hu
    have : Gf u * (u^k)⁻¹ = C := by
      rcases le_total t u with c | c
      · exact const (min t (1-u)) t u (lt_min ht.1 (sub_pos.2 hu.2)) (min_le_left _ _) c
          (by have := min_le_right t (1-u); linarith)
      · exact (const (min u (1-t)) u t (lt_min hu.1 (sub_pos.2 ht.2)) (min_le_left _ _) c
          (by have := min_le_right u (1-t); linarith)).symm
    rw [← this]
    have := (pow_pos hu.1 k).ne'
    field_simp
  have C0 : 0 ≤ C := mul_nonneg (G0 _) (inv_nonneg.2 (pow_nonneg ht.1.le _))
  have tk : (0:ℝ) < t^k := pow_pos ht.1 _
  have Bt : Tendsto (bet v k) (𝓝[<] 1) (𝓝 B) := by
    have w := hv.bet_cont_Ioc hk 1 ⟨one_pos, le_rfl⟩
    have w' := w.mono (show Ioo (0:ℝ) 1 ⊆ Ioc 0 1 from Ioo_subset_Ioc_self)
    rwa [ContinuousWithinAt, nhdsWithin_Ioo_eq_nhdsLT one_pos] at w'
  have pw : Tendsto (fun u : ℝ => u^k) (𝓝[<] 1) (𝓝 1) := by
    have := ((continuous_pow (M := ℝ) k).tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
    rwa [one_pow] at this
  have C1 : C ≤ 1 := by
    have l : Tendsto (fun u => C * u^k) (𝓝[<] 1) (𝓝 (C*1)) := tendsto_const_nhds.mul pw
    rw [mul_one] at l
    refine le_of_tendsto l ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with u hu
    rw [← eq u hu]; exact G1 u
  have Ge : C = 1 := by
    refine le_antisymm C1 ?_
    have h2 : (1/2 : ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
    have B0 : 0 ≤ B := (hv.a0.trans (hv.a_le_bet hk h2)).trans (hv.bet_lt_one hk h2).le
    -- a type whose value exceeds `B`
    obtain ⟨t0, t0I, vt0⟩ : ∃ t0 ∈ Ioo (0:ℝ) 1, B < v t0 := by
      have h4 : (3/4 : ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
      by_contra c
      push Not at c
      have le : ∀ u ∈ Ioo (0:ℝ) 1, v u ≤ B := c
      have lt : ∀ u ∈ Ioo (0:ℝ) 1, v u < B := fun u hu => by
        have h' : (u+1)/2 ∈ Ioo (0:ℝ) 1 := ⟨by have := hu.1; positivity, by linarith [hu.2]⟩
        exact lt_of_lt_of_le (hv.mono hu h' (by linarith [hu.2])) (le _ h')
      have Be : B = k * ∫ r in Ioo (0:ℝ) 1, r^(k-1) * v r := by
        rw [hB]; unfold bet; rw [one_pow, div_one]
      have i0 : IntegrableOn (fun s => s^(k-1) * v s) (Ioo (0:ℝ) 1) := hv.intg ⟨one_pos, le_rfl⟩ _
      have ii : ∀ x y : ℝ, 0 ≤ x → y ≤ 1 → x ≤ y →
          IntervalIntegrable (fun r => r^(k-1) * v r) volume x y := by
        intro x y x0 y1 xy
        refine (intervalIntegrable_iff_integrableOn_Ioo_of_le xy).2 (i0.mono_set ?_)
        exact Ioo_subset_Ioo x0 y1
      have I1 : B = k * ∫ r in (0:ℝ)..1, r^(k-1) * v r := by
        rw [Be, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      have low : (∫ r in (0:ℝ)..(1/2), r^(k-1) * v r)
          ≤ ∫ r in (0:ℝ)..(1/2), r^(k-1) * v (1/2) := by
        refine intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num)
          (ii 0 (1/2) le_rfl (by norm_num) (by norm_num))
          (((continuous_pow _).mul continuous_const).intervalIntegrable _ _) fun r hr => ?_
        exact mul_le_mul_of_nonneg_left (hv.mono.monotoneOn ⟨hr.1, hr.2.trans h2.2⟩ h2 hr.2.le)
          (pow_nonneg hr.1.le _)
      have up : (∫ r in (1/2:ℝ)..1, r^(k-1) * v r) ≤ ∫ r in (1/2:ℝ)..1, r^(k-1) * B := by
        refine intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num)
          (ii (1/2) 1 (by norm_num) le_rfl (by norm_num))
          (((continuous_pow _).mul continuous_const).intervalIntegrable _ _) fun r hr => ?_
        have rI : r ∈ Ioo (0:ℝ) 1 := ⟨lt_trans (by norm_num) hr.1, hr.2⟩
        exact mul_le_mul_of_nonneg_left (lt r rI).le (pow_nonneg rI.1.le _)
      have val : ∀ x y c : ℝ, ∫ r in x..y, r^(k-1) * c = (y^k - x^k)/k * c := by
        intro x y c
        rw [intervalIntegral.integral_mul_const, integral_pow, Nat.sub_add_cancel hk]
        have : ((k-1 : ℕ):ℝ) + 1 = k := by rw [Nat.cast_sub hk]; push_cast; ring
        rw [this]
      rw [val] at low up
      have split := intervalIntegral.integral_add_adjacent_intervals
        (ii 0 (1/2) le_rfl (by norm_num) (by norm_num))
        (ii (1/2) 1 (by norm_num) le_rfl (by norm_num))
      rw [← split, mul_add] at I1
      have l' := mul_le_mul_of_nonneg_left low k0.le
      have u' := mul_le_mul_of_nonneg_left up k0.le
      have e1 : ∀ x y c : ℝ, (k:ℝ) * ((y^k - x^k)/k * c) = (y^k - x^k) * c := by
        intro x y c; field_simp
      rw [e1] at l' u'
      rw [zero_pow (by omega), sub_zero] at l'
      rw [one_pow] at u'
      have p0 : (0:ℝ) < (1/2)^k := by positivity
      have := mul_lt_mul_of_pos_left (lt (1/2) h2) p0
      nlinarith
    have step : ∀ d, B < d → d < v t0 → v t0 * (1 - C) ≤ d - C * B := by
      intro d Bd dv
      have d0 : 0 ≤ d := B0.trans Bd.le
      have H' : Hm G σ ρ hk i d = 1 := by
        have : ∀ᵐ ω ∂(μ σ ρ k), G.play.M hk i ω < d := pB.mono fun ω hω => by
          refine lt_of_le_of_lt (le_trans ?_ hω) Bd
          unfold Play.M Play.p
          exact Finset.sup'_le _ _ fun j _ => Finset.le_sup' (fun j => G.play.b j ω)
            (Finset.mem_univ j)
        show (μ σ ρ k).real {ω | G.play.M hk i ω < d} = 1
        have c : ({ω | G.play.M hk i ω < d} : Set _) =ᵐ[μ σ ρ k] (univ : Set _) :=
          eventuallyEq_set.2 (this.mono fun ω hω => iff_of_true hω (mem_univ ω))
        rw [measureReal_def, measure_congr c, measure_univ, ENNReal.toReal_one]
      have good : ∀ᵐ u ∂τ, u ∈ Ioo t0 1 → v t0 * (1 - C * u^k) ≤ d - C * u^k * bet v k u := by
        filter_upwards [key, fixedD G σ ρ hk hv h i d d0, τ_ae_mem] with u h1 h3 um ut
        have vu : v t0 ≤ v u := hv.mono.monotoneOn t0I um ut.1.le
        have l := h3 (dv.trans_le vu)
        rw [H', mul_one, h1] at l
        have e : Hm G σ ρ hk i (bet v k u) = C * u^k := eq u um
        rw [e] at l
        have le1 : C * u^k ≤ 1 := e ▸ H1 _
        have := mul_le_mul_of_nonneg_right vu (sub_nonneg.2 le1)
        nlinarith
      have : ∀ n : ℕ, ∃ u ∈ Ioo (max t0 (1 - 1/((n:ℝ)+1))) 1,
          v t0 * (1 - C * u^k) ≤ d - C * u^k * bet v k u := by
        intro n
        have np : (0:ℝ) < 1/((n:ℝ)+1) := by positivity
        obtain ⟨u, uI, hu⟩ := dense good (max t0 (1 - 1/((n:ℝ)+1))) 1
          (t0I.1.le.trans (le_max_left _ _)) le_rfl (max_lt t0I.2 (by linarith))
        exact ⟨u, uI, hu ⟨lt_of_le_of_lt (le_max_left _ _) uI.1, uI.2⟩⟩
      choose u uI uP using this
      have ul : Tendsto u atTop (𝓝[<] 1) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
          (Eventually.of_forall fun n => (uI n).2)
        have l : Tendsto (fun n : ℕ => 1 - 1/((n:ℝ)+1)) atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1:ℝ))).sub
            tendsto_one_div_add_atTop_nhds_zero_nat
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le l tendsto_const_nhds
          (fun n => (le_max_right _ _).trans (uI n).1.le) (fun n => (uI n).2.le)
      have pu : Tendsto (fun n => C * (u n)^k) atTop (𝓝 C) := by
        have := (tendsto_const_nhds (x := C)).mul (pw.comp ul)
        rwa [mul_one] at this
      exact le_of_tendsto_of_tendsto' (tendsto_const_nhds.mul (tendsto_const_nhds.sub pu))
        (tendsto_const_nhds.sub (pu.mul (Bt.comp ul))) uP
    have lim : v t0 * (1 - C) ≤ B - C * B := by
      have l : Tendsto (fun d => d - C * B) (𝓝[>] B) (𝓝 (B - C * B)) :=
        (tendsto_id.sub_const _).mono_left nhdsWithin_le_nhds
      refine ge_of_tendsto l ?_
      filter_upwards [Ioo_mem_nhdsGT vt0] with d hd
      exact step d hd.1 hd.2
    by_contra c
    push Not at c
    have := mul_lt_mul_of_pos_right vt0 (sub_pos.2 c)
    nlinarith
  show Gf t = t^k
  rw [eq t ht, Ge, one_mul]

end B77D
end
end Strat

section StratB
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace B77D
open B73 B77

variable {a : ℝ} {v : ℝ → ℝ} {k : ℕ}
variable {S R : Type*} [MeasurableSpace S] [MeasurableSpace R]
  (G : Rule k S R) (σ : Measure S) (ρ : Measure R)
  [IsProbabilityMeasure σ] [IsProbabilityMeasure ρ]

set_option maxHeartbeats 1000000

/-- `P(M_i < y | s)`. -/
noncomputable def Mr (y : ℝ) (s : S) (i : Fin (k+1)) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, mmf G ρ y s j

lemma cf_real (y : ℝ) (s : S) (i : Fin (k+1)) (t : ℝ) :
    cf G ρ y s i t = ρ.real {r | G.B i (s, (t, r)) < y} := by
  unfold cf
  have m : MeasurableSet {r | G.B i (s, (t, r)) < y} :=
    measurableSet_lt ((G.hBm i).comp (measurable_const.prodMk (measurable_const.prodMk
      measurable_id))) measurable_const
  rw [integral_indicator_const _ m, smul_eq_mul, mul_one]

/-- `ν` of a set of (type, coin) pairs as an integral over the types. -/
lemma nu_real {E : Set (ℝ × R)} (Em : MeasurableSet E) :
    (ν ρ).real E = ∫ t, ρ.real (Prod.mk t ⁻¹' E) ∂τ := by
  unfold ν
  rw [measureReal_def, Measure.prod_apply Em]
  refine (integral_toReal (measurable_measure_prodMk_left Em).aemeasurable
    (ae_of_all _ fun t => measure_lt_top _ _)).symm

lemma Bm (i : Fin (k+1)) (s : S) : Measurable (fun w : ℝ × R => G.B i (s, w)) :=
  (G.hBm i).comp (measurable_const.prodMk measurable_id)

lemma nu_lt (y : ℝ) (s : S) (i : Fin (k+1)) :
    (ν ρ).real {w | G.B i (s, w) < y} = mmf G ρ y s i := by
  have m : MeasurableSet {w : ℝ × R | G.B i (s, w) < y} :=
    measurableSet_lt (Bm G i s) measurable_const
  rw [nu_real ρ m]
  unfold mmf
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  show ρ.real (Prod.mk t ⁻¹' {w | G.B i (s, w) < y}) = cf G ρ y s i t
  rw [cf_real]; rfl

lemma nu_up {c : ℝ} (y : ℝ) (s : S) (i : Fin (k+1)) (c0 : 0 ≤ c) (c1 : c ≤ 1) :
    (ν ρ).real {w | c < w.1 ∧ G.B i (s, w) < y}
      = mmf G ρ y s i - ∫ t in (0:ℝ)..c, cf G ρ y s i t := by
  have m : MeasurableSet {w : ℝ × R | c < w.1 ∧ G.B i (s, w) < y} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt (Bm G i s) measurable_const)
  have ci : IntegrableOn (cf G ρ y s i) (Ioo 0 1) := by
    refine Integrable.of_bound (cf_t G ρ y s i).aestronglyMeasurable 1 (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (cf_nonneg G ρ y s i t)]; exact cf_le_one G ρ y s i t
  have e1 : (ν ρ).real {w | c < w.1 ∧ G.B i (s, w) < y}
      = ∫ t in Ioo c 1, cf G ρ y s i t := by
    rw [nu_real ρ m]
    have : (fun t => ρ.real (Prod.mk t ⁻¹' {w | c < w.1 ∧ G.B i (s, w) < y}))
        = (Ioi c).indicator (cf G ρ y s i) := by
      funext t
      by_cases h : c < t
      · rw [indicator_of_mem (show t ∈ Ioi c from h), cf_real]
        congr 1; ext r
        simp only [mem_preimage, mem_setOf_eq, h, true_and]
      · rw [indicator_of_notMem (show t ∉ Ioi c from h)]
        have : Prod.mk t ⁻¹' {w : ℝ × R | c < w.1 ∧ G.B i (s, w) < y} = ∅ := by
          ext r; simp [h]
        rw [this, measureReal_empty]
    rw [this]
    unfold τ
    rw [setIntegral_indicator measurableSet_Ioi]
    congr 2
    ext t
    simp only [mem_inter_iff, mem_Ioo, mem_Ioi]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨c0.trans_lt h.1, h.2⟩, h.1⟩⟩
  have e2 : mmf G ρ y s i = (∫ t in (0:ℝ)..c, cf G ρ y s i t) + ∫ t in Ioo c 1, cf G ρ y s i t := by
    have I : IntervalIntegrable (cf G ρ y s i) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 ci
    have I1 : IntervalIntegrable (cf G ρ y s i) volume 0 c :=
      I.mono_set (by rw [uIcc_of_le c0, uIcc_of_le zero_le_one]; exact Icc_subset_Icc le_rfl c1)
    have I2 : IntervalIntegrable (cf G ρ y s i) volume c 1 :=
      I.mono_set (by rw [uIcc_of_le c1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc c0 le_rfl)
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le c1,
      intervalIntegral.integral_add_adjacent_intervals I1 I2,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    rfl
  rw [e1, e2]; ring

attribute [local irreducible] cf mmf

/-- `H_i(y)` is the mean of `P(M_i < y | s)`. -/
lemma Hm_int (hk : 1 ≤ k) (y : ℝ) (i : Fin (k+1)) :
    Integrable (fun s => Mr G ρ y s i) σ ∧ Hm G σ ρ hk i y = ∫ s, Mr G ρ y s i ∂σ := by
  have mM : Measurable (fun s => Mr G ρ y s i) :=
    Finset.measurable_fun_prod _ fun j _ =>
      (mmf_meas G ρ j).comp ((measurable_const (a := y)).prodMk measurable_id)
  have Mi : Integrable (fun s => Mr G ρ y s i) σ := by
    refine Integrable.of_bound mM.aestronglyMeasurable 1 (ae_of_all _ fun s => ?_)
    have nn : 0 ≤ Mr G ρ y s i := Finset.prod_nonneg fun j _ => mmf_nonneg G ρ y s j
    rw [Real.norm_eq_abs, abs_of_nonneg nn]
    exact Finset.prod_le_one₀ (fun j _ => mmf_nonneg G ρ y s j) fun j _ => mmf_le_one G ρ y s j
  refine ⟨Mi, ?_⟩
  have d := decomp G σ ρ y (Finset.univ.erase i) (fun _ => 1) measurable_const
    (integrable_const _)
  have e : {ω : S × (Fin (k+1) → ℝ × R) | ∀ j ∈ Finset.univ.erase i, G.play.b j ω < y}
      = {ω | G.play.M hk i ω < y} := by
    ext ω
    simp only [mem_setOf_eq, Play.M, Finset.sup'_lt_iff]
  have m : MeasurableSet {ω : S × (Fin (k+1) → ℝ × R) | G.play.M hk i ω < y} :=
    measurableSet_lt (G.play.Mm hk i) measurable_const
  rw [e, integral_indicator_const _ m, smul_eq_mul, mul_one] at d
  refine Eq.trans ?_ (d.trans (integral_congr_ae (ae_of_all _ fun s => ?_)))
  · rfl
  simp only [mul_one]
  have : ∀ t : Fin (k+1) → ℝ, ∏ j ∈ Finset.univ.erase i, cf G ρ y s j (t j)
      = ∏ j, (if j = i then (1:ℝ) else cf G ρ y s j (t j)) := by
    intro t
    rw [← Finset.mul_prod_erase Finset.univ (fun j => if j = i then (1:ℝ) else cf G ρ y s j (t j))
      (Finset.mem_univ i), if_pos rfl, one_mul]
    exact Finset.prod_congr rfl fun j hj => (if_neg (Finset.ne_of_mem_erase hj)).symm
  simp only [this]
  rw [integral_fintype_prod_eq_prod (𝕜 := ℝ)
    (fun j t => if j = i then (1:ℝ) else cf G ρ y s j t)]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [if_true, integral_const, probReal_univ, one_smul, one_mul]
  exact Finset.prod_congr rfl fun j hj => by
    simp only [if_neg (Finset.ne_of_mem_erase hj)]; exact (mmf_eq G ρ y s j).symm

/-- `P(M_i ≤ b | s)`. -/
noncomputable def Nr (i : Fin (k+1)) (s : S) (b : ℝ) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, (ν ρ).real {w | G.B j (s, w) ≤ b}

lemma Nr_nonneg (i : Fin (k+1)) (s : S) (b : ℝ) : 0 ≤ Nr G ρ i s b :=
  Finset.prod_nonneg fun _ _ => measureReal_nonneg

lemma Nr_le_one (i : Fin (k+1)) (s : S) (b : ℝ) : Nr G ρ i s b ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => measureReal_nonneg) fun _ _ => measureReal_le_one

lemma Nr_le_Mr (i : Fin (k+1)) (s : S) {b z : ℝ} (bz : b < z) :
    Nr G ρ i s b ≤ Mr G ρ z s i := by
  refine Finset.prod_le_prod₀ (fun _ _ => measureReal_nonneg) fun j _ => ?_
  rw [← nu_lt]
  exact measureReal_mono fun w (hw : G.B j (s, w) ≤ b) => lt_of_le_of_lt hw bz

lemma Nr_meas (i : Fin (k+1)) : Measurable (fun p : S × ℝ => Nr G ρ i p.1 p.2) := by
  refine Finset.measurable_fun_prod _ fun j _ => ?_
  have A : MeasurableSet {z : (S × ℝ) × (ℝ × R) | G.B j (z.1.1, z.2) ≤ z.1.2} :=
    measurableSet_le ((G.hBm j).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
      (measurable_snd.comp measurable_fst)
  exact (measurable_measure_prodMk_left (ν := ν ρ) A).ennreal_toReal

/-- The lower bound for the gain of bidder `i`. -/
noncomputable def Ga (v : ℝ → ℝ) (y : ℝ) (i : Fin (k+1)) (t : ℝ) (s : S) (r : R) : ℝ :=
  {r' | G.B i (s, (t, r')) < y}.indicator (fun r => (v t - y) * Mr G ρ y s i
    - (v t - G.B i (s, (t, r))) * Nr G ρ i s (G.B i (s, (t, r)))) r

lemma Ga_abs (y : ℝ) (y0 : 0 ≤ y) (i : Fin (k+1)) (t : ℝ) (s : S) (r : R) :
    |Ga G ρ v y i t s r| ≤ 2 * |v t| + 2 * y := by
  have n : 0 ≤ 2 * |v t| + 2 * y := by positivity
  unfold Ga
  by_cases c : r ∈ {r' | G.B i (s, (t, r')) < y}
  swap
  · rw [indicator_of_notMem c, abs_zero]; exact n
  rw [indicator_of_mem c]
  have c' : G.B i (s, (t, r)) < y := c
  have b0 : 0 ≤ G.B i (s, (t, r)) := G.hB0 _ _
  have M0 : 0 ≤ Mr G ρ y s i := Finset.prod_nonneg fun j _ => mmf_nonneg G ρ y s j
  have M1 : Mr G ρ y s i ≤ 1 :=
    Finset.prod_le_one₀ (fun j _ => mmf_nonneg G ρ y s j) fun j _ => mmf_le_one G ρ y s j
  have h1 : |(v t - y) * Mr G ρ y s i| ≤ |v t| + y := by
    rw [abs_mul, abs_of_nonneg M0]
    refine (mul_le_of_le_one_right (abs_nonneg _) M1).trans ((abs_sub _ _).trans ?_)
    rw [abs_of_nonneg y0]
  have h2 : |(v t - G.B i (s, (t, r))) * Nr G ρ i s (G.B i (s, (t, r)))| ≤ |v t| + y := by
    rw [abs_mul, abs_of_nonneg (Nr_nonneg G ρ _ _ _)]
    refine (mul_le_of_le_one_right (abs_nonneg _) (Nr_le_one G ρ _ _ _)).trans
      ((abs_sub _ _).trans ?_)
    rw [abs_of_nonneg b0]; linarith
  exact (abs_sub _ _).trans (by linarith)

lemma Ga_meas (hm : Measurable v) (y : ℝ) (i : Fin (k+1)) :
    Measurable (fun p : S × (ℝ × R) => Ga G ρ v y i p.2.1 p.1 p.2.2) := by
  have Bj : Measurable (fun p : S × (ℝ × R) => G.B i (p.1, (p.2.1, p.2.2))) :=
    (G.hBm i).comp (measurable_fst.prodMk measurable_snd)
  have e : (fun p : S × (ℝ × R) => Ga G ρ v y i p.2.1 p.1 p.2.2)
      = {p : S × (ℝ × R) | G.B i (p.1, (p.2.1, p.2.2)) < y}.indicator (fun p =>
        (v p.2.1 - y) * Mr G ρ y p.1 i
          - (v p.2.1 - G.B i (p.1, (p.2.1, p.2.2))) * Nr G ρ i p.1 (G.B i (p.1, (p.2.1, p.2.2)))) := by
    funext p
    unfold Ga
    simp only [indicator_apply, mem_setOf_eq]
  rw [e]
  refine Measurable.indicator ?_ (measurableSet_lt Bj measurable_const)
  have vm : Measurable (fun p : S × (ℝ × R) => v p.2.1) :=
    hm.comp (measurable_fst.comp measurable_snd)
  have Mm : Measurable (fun p : S × (ℝ × R) => Mr G ρ y p.1 i) :=
    Finset.measurable_fun_prod _ fun j _ =>
      (mmf_meas G ρ j).comp ((measurable_const (a := y)).prodMk measurable_fst)
  exact ((vm.sub_const _).mul Mm).sub ((vm.sub Bj).mul
    ((Nr_meas G ρ i).comp (measurable_fst.prodMk Bj)))

include G in
/-- (U) bounds the mean of `Ga`. -/
lemma Ga_U (hk : 1 ≤ k) (hv : JC v a) (h : G.NSR σ ρ v) (i : Fin (k+1)) {y : ℝ} (y0 : 0 ≤ y) :
    ∀ᵐ t ∂τ, y < v t → ∫ s, ∫ r, Ga G ρ v y i t s r ∂ρ ∂σ ≤ 0 := by
  have U := swap_up G σ ρ hk hv h i
  have Pi' : ∀ᵐ t ∂τ, Integrable (fun ω => Phi G v y i (upd i t ω)) (μ σ ρ k) :=
    ((upd_pres_μ σ ρ (k := k) i).integrable_comp_of_integrable
      (Phi_int G σ ρ hv y0 i)).prod_right_ae
  filter_upwards [U, Pi'] with t ht hi yv
  refine le_trans ?_ (ht y y0)
  -- the bound in product form
  set h1 : S → Fin (k+1) → ℝ × R → ℝ := fun s j w =>
    if j = i then {w : ℝ × R | G.B i (s, (t, w.2)) < y}.indicator (fun _ => (1:ℝ)) w
    else {w : ℝ × R | G.B j (s, w) < y}.indicator (fun _ => (1:ℝ)) w with hh1
  set h2 : S → Fin (k+1) → ℝ × R → ℝ := fun s j w =>
    if j = i then {w : ℝ × R | G.B i (s, (t, w.2)) < y}.indicator
      (fun w => v t - G.B i (s, (t, w.2))) w
    else 0 with hh2
  set L : S × (Fin (k+1) → ℝ × R) → ℝ := fun ω =>
    {r' | G.B i (ω.1, (t, r')) < y}.indicator (fun r =>
      (v t - y) * {x : Fin (k+1) → ℝ × R | ∀ j ∈ Finset.univ.erase i,
          G.B j (ω.1, x j) < y}.indicator (fun _ => (1:ℝ)) ω.2
      - (v t - G.B i (ω.1, (t, r))) * {x : Fin (k+1) → ℝ × R | ∀ j ∈ Finset.univ.erase i,
          G.B j (ω.1, x j) ≤ G.B i (ω.1, (t, r))}.indicator (fun _ => (1:ℝ)) ω.2) (ω.2 i).2
    with hL
  have le : ∀ ω, L ω ≤ Phi G v y i (upd i t ω) := by
    intro ω
    obtain ⟨s, x⟩ := ω
    set b := G.B i (s, (t, (x i).2)) with hb
    have bi : G.play.b i (upd i t (s, x)) = b := by
      show G.B i (s, Function.update x i (t, (x i).2) i) = b
      rw [Function.update_self]
    have bj : ∀ j, j ≠ i → G.play.b j (upd i t (s, x)) = G.B j (s, x j) := by
      intro j ji
      show G.B j (s, Function.update x i (t, (x i).2) j) = _
      rw [Function.update_of_ne ji]
    have pl : G.play.p (upd i t (s, x)) < y ↔ b < y ∧ ∀ j ∈ Finset.univ.erase i,
        G.B j (s, x j) < y := by
      unfold Play.p
      rw [Finset.sup'_lt_iff]
      constructor
      · intro c
        refine ⟨bi ▸ c i (Finset.mem_univ i), fun j hj => ?_⟩
        rw [← bj j (Finset.ne_of_mem_erase hj)]; exact c j (Finset.mem_univ j)
      · intro c j _
        by_cases ji : j = i
        · rw [ji, bi]; exact c.1
        · rw [bj j ji]; exact c.2 j (Finset.mem_erase.2 ⟨ji, Finset.mem_univ j⟩)
    have T : ((upd i t (s, x)).2 i).1 = t := T_upd i t (s, x)
    show L (s, x) ≤ Phi G v y i (upd i t (s, x))
    unfold Phi
    by_cases by' : b < y
    swap
    · have : L (s, x) = 0 := indicator_of_notMem (show (x i).2 ∉ {r' | G.B i (s, (t, r')) < y}
        from by') _
      rw [this]
      rw [indicator_of_notMem]
      intro c
      exact by' (pl.1 c).1
    have Le : L (s, x) = (v t - y) * {x : Fin (k+1) → ℝ × R | ∀ j ∈ Finset.univ.erase i,
          G.B j (s, x j) < y}.indicator (fun _ => (1:ℝ)) x
      - (v t - b) * {x : Fin (k+1) → ℝ × R | ∀ j ∈ Finset.univ.erase i,
          G.B j (s, x j) ≤ b}.indicator (fun _ => (1:ℝ)) x :=
      indicator_of_mem (show (x i).2 ∈ {r' | G.B i (s, (t, r')) < y} from by') _
    rw [Le]
    by_cases o : ∀ j ∈ Finset.univ.erase i, G.B j (s, x j) < y
    swap
    · rw [indicator_of_notMem (show x ∉ {x : Fin (k+1) → ℝ × R | ∀ j ∈ Finset.univ.erase i,
          G.B j (s, x j) < y} from o), mul_zero, zero_sub,
        indicator_of_notMem (show upd i t (s, x) ∉ {ω | G.play.p ω < y} from fun c => o (pl.1 c).2),
        indicator_of_notMem (show x ∉ {x : Fin (k+1) → ℝ × R | ∀ j ∈ Finset.univ.erase i,
          G.B j (s, x j) ≤ b} from fun c => o fun j hj => lt_of_le_of_lt (c j hj) by'),
        mul_zero, neg_zero]
    rw [indicator_of_mem (show x ∈ {x : Fin (k+1) → ℝ × R | ∀ j ∈ Finset.univ.erase i,
          G.B j (s, x j) < y} from o), mul_one,
      indicator_of_mem (show upd i t (s, x) ∈ {ω | G.play.p ω < y} from pl.2 ⟨by', o⟩), T]
    refine sub_le_sub_left ?_ _
    have bt : 0 ≤ v t - b := by linarith
    have ind0 : 0 ≤ {x : Fin (k+1) → ℝ × R | ∀ j ∈ Finset.univ.erase i,
          G.B j (s, x j) ≤ b}.indicator (fun _ => (1:ℝ)) x :=
      indicator_apply_nonneg fun _ => zero_le_one
    by_cases q0 : G.play.q i (upd i t (s, x)) = 0
    · rw [q0, zero_mul]; exact mul_nonneg bt ind0
    have max := G.play.hqw i _ q0
    have e : G.play.b i (upd i t (s, x)) = G.play.p (upd i t (s, x)) := by
      have le1 : G.play.b i (upd i t (s, x)) ≤ G.play.p (upd i t (s, x)) := by
        unfold Play.p
        exact Finset.le_sup' (fun j => G.play.b j (upd i t (s, x))) (Finset.mem_univ i)
      have le2 : G.play.p (upd i t (s, x)) ≤ G.play.b i (upd i t (s, x)) := by
        unfold Play.p
        exact Finset.sup'_le _ _ fun j _ => max j
      exact le_antisymm le1 le2
    have o' : x ∈ {x : Fin (k+1) → ℝ × R | ∀ j ∈ Finset.univ.erase i, G.B j (s, x j) ≤ b} := by
      intro j hj
      rw [← bj j (Finset.ne_of_mem_erase hj), ← bi]
      exact max j
    rw [indicator_of_mem o', mul_one, ← e, bi]
    exact mul_le_of_le_one_left bt (G.play.q_le_one _ _)
  -- its integral
  have Bit : Measurable (fun w : (S × (Fin (k+1) → ℝ × R)) => G.B i (w.1, (t, (w.2 i).2))) :=
    (G.hBm i).comp (measurable_fst.prodMk (measurable_const.prodMk
      (measurable_snd.comp ((measurable_pi_apply i).comp measurable_snd))))
  have Bx : ∀ j, Measurable (fun w : (S × (Fin (k+1) → ℝ × R)) => G.B j (w.1, w.2 j)) := fun j =>
    (G.hBm j).comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))
  have A1 : MeasurableSet {w : (S × (Fin (k+1) → ℝ × R)) | ∀ j ∈ Finset.univ.erase i,
      G.B j (w.1, w.2 j) < y} := by
    have : {w : (S × (Fin (k+1) → ℝ × R)) | ∀ j ∈ Finset.univ.erase i, G.B j (w.1, w.2 j) < y}
        = ⋂ j ∈ Finset.univ.erase i, {w | G.B j (w.1, w.2 j) < y} := by ext w; simp
    rw [this]
    exact (Finset.univ.erase i).measurableSet_biInter fun j _ =>
      measurableSet_lt (Bx j) measurable_const
  have A2 : MeasurableSet {w : (S × (Fin (k+1) → ℝ × R)) | ∀ j ∈ Finset.univ.erase i,
      G.B j (w.1, w.2 j) ≤ G.B i (w.1, (t, (w.2 i).2))} := by
    have : {w : (S × (Fin (k+1) → ℝ × R)) | ∀ j ∈ Finset.univ.erase i,
        G.B j (w.1, w.2 j) ≤ G.B i (w.1, (t, (w.2 i).2))}
        = ⋂ j ∈ Finset.univ.erase i, {w | G.B j (w.1, w.2 j) ≤ G.B i (w.1, (t, (w.2 i).2))} := by
      ext w; simp
    rw [this]
    exact (Finset.univ.erase i).measurableSet_biInter fun j _ => measurableSet_le (Bx j) Bit
  set L1 : S × (Fin (k+1) → ℝ × R) → ℝ := fun ω =>
    {w : (S × (Fin (k+1) → ℝ × R)) | G.B i (w.1, (t, (w.2 i).2)) < y}.indicator (fun _ => (1:ℝ)) ω
      * ((v t - y) * {w : (S × (Fin (k+1) → ℝ × R)) | ∀ j ∈ Finset.univ.erase i,
          G.B j (w.1, w.2 j) < y}.indicator (fun _ => (1:ℝ)) ω) with hL1
  set L2 : S × (Fin (k+1) → ℝ × R) → ℝ := fun ω =>
    {w : (S × (Fin (k+1) → ℝ × R)) | G.B i (w.1, (t, (w.2 i).2)) < y}.indicator (fun _ => (1:ℝ)) ω
      * ((v t - G.B i (ω.1, (t, (ω.2 i).2))) * {w : (S × (Fin (k+1) → ℝ × R)) |
          ∀ j ∈ Finset.univ.erase i, G.B j (w.1, w.2 j) ≤ G.B i (w.1, (t, (w.2 i).2))}.indicator
            (fun _ => (1:ℝ)) ω) with hL2
  have LL : ∀ ω, L ω = L1 ω - L2 ω := by
    intro ω
    simp only [hL, hL1, hL2, indicator_apply, mem_setOf_eq]
    split <;> simp
  have ind01 : ∀ (E : Set (S × (Fin (k+1) → ℝ × R))) ω,
      ‖E.indicator (fun _ => (1:ℝ)) ω‖ ≤ 1 := fun E ω =>
    (norm_indicator_le_norm_self _ _).trans (by simp)
  have Bm1 : MeasurableSet {w : (S × (Fin (k+1) → ℝ × R)) | G.B i (w.1, (t, (w.2 i).2)) < y} :=
    measurableSet_lt Bit measurable_const
  have L1i : Integrable L1 (μ σ ρ k) := by
    refine Integrable.of_bound (((measurable_const.indicator Bm1).mul
      (measurable_const.mul (measurable_const.indicator A1))).aestronglyMeasurable)
      (|v t - y|) (ae_of_all _ fun ω => ?_)
    rw [hL1, norm_mul, norm_mul]
    refine (mul_le_of_le_one_left (by positivity) (ind01 _ ω)).trans ?_
    exact mul_le_of_le_one_right (norm_nonneg _) (ind01 _ ω)
  have L2i : Integrable L2 (μ σ ρ k) := by
    refine Integrable.of_bound (((measurable_const.indicator Bm1).mul
      ((measurable_const.sub Bit).mul (measurable_const.indicator A2))).aestronglyMeasurable)
      (|v t| + y) (ae_of_all _ fun ω => ?_)
    rw [hL2]
    beta_reduce
    by_cases c : ω ∈ {w : (S × (Fin (k+1) → ℝ × R)) | G.B i (w.1, (t, (w.2 i).2)) < y}
    swap
    · rw [indicator_of_notMem c, zero_mul, norm_zero]; positivity
    rw [indicator_of_mem c, one_mul, norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) (ind01 _ ω)).trans ?_
    have c' : G.B i (ω.1, (t, (ω.2 i).2)) < y := c
    rw [Real.norm_eq_abs]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (G.hB0 _ _)]; linarith
  have Li : Integrable L (μ σ ρ k) := by
    rw [show L = fun ω => L1 ω - L2 ω from funext LL]; exact L1i.sub L2i
  refine le_of_eq_of_le ?_ (integral_mono Li hi le)
  show _ = ∫ ω, L ω ∂(σ.prod (π ρ k))
  rw [integral_prod L (show Integrable L (σ.prod (π ρ k)) from Li)]
  refine integral_congr_ae ?_
  have Lr : ∀ᵐ s ∂σ, Integrable (fun x => L (s, x)) (π ρ k) :=
    (show Integrable L (σ.prod (π ρ k)) from Li).prod_right_ae
  filter_upwards [Lr] with s _
  -- the state is fixed
  set b : R → ℝ := fun r => G.B i (s, (t, r)) with hb
  have bm : Measurable b := (G.hBm i).comp (measurable_const.prodMk (measurable_const.prodMk
    measurable_id))
  set E : Set R := {r | b r < y} with hE
  have Em : MeasurableSet E := measurableSet_lt bm measurable_const
  have mp : MeasurePreserving (fun x : Fin (k+1) → ℝ × R => x i) (π ρ k) (ν ρ) := by
    unfold π; exact measurePreserving_eval (fun _ : Fin (k+1) => ν ρ) i
  have mr : MeasurePreserving (fun w : ℝ × R => w.2) (ν ρ) ρ := by
    unfold ν; exact measurePreserving_snd
  have toρ : ∀ f : R → ℝ, Measurable f → ∫ w, f w.2 ∂(ν ρ) = ∫ r, f r ∂ρ := by
    intro f fm
    have := integral_map (μ := ν ρ) mr.measurable.aemeasurable
      (f := f) fm.aestronglyMeasurable
    rw [mr.map_eq] at this
    exact this.symm
  -- product formula for fixed thresholds of the others
  have prodf : ∀ (α : R → ℝ), Measurable α → ∀ (Q : Fin (k+1) → ℝ × R → Prop)
      [∀ j w, Decidable (Q j w)], (∀ j, MeasurableSet {w | Q j w}) →
      ∫ x, α (x i).2 * {x : Fin (k+1) → ℝ × R | ∀ j ∈ Finset.univ.erase i, Q j (x j)}.indicator
        (fun _ => (1:ℝ)) x ∂(π ρ k)
      = (∫ r, α r ∂ρ) * ∏ j ∈ Finset.univ.erase i, (ν ρ).real {w | Q j w} := by
    intro α αm Q _ Qm
    set f : Fin (k+1) → ℝ × R → ℝ := fun j w =>
      if j = i then α w.2 else {w | Q j w}.indicator (fun _ => (1:ℝ)) w with hf
    have pt : ∀ x : Fin (k+1) → ℝ × R, α (x i).2 * {x : Fin (k+1) → ℝ × R |
        ∀ j ∈ Finset.univ.erase i, Q j (x j)}.indicator (fun _ => (1:ℝ)) x = ∏ j, f j (x j) := by
      intro x
      rw [← Finset.mul_prod_erase Finset.univ (fun j => f j (x j)) (Finset.mem_univ i)]
      congr 1
      · simp only [hf, if_true]
      have : ∀ j ∈ Finset.univ.erase i, f j (x j) = if Q j (x j) then (1:ℝ) else 0 := by
        intro j hj
        simp only [hf, if_neg (Finset.ne_of_mem_erase hj), indicator_apply, mem_setOf_eq]
      rw [Finset.prod_congr rfl this, Finset.prod_boole]
      simp only [indicator_apply, mem_setOf_eq]
      split_ifs <;> rfl
    simp only [pt]
    unfold π
    rw [integral_fintype_prod_eq_prod (𝕜 := ℝ) f,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    · simp only [hf, if_true]; exact toρ α αm
    refine Finset.prod_congr rfl fun j hj => ?_
    simp only [hf, if_neg (Finset.ne_of_mem_erase hj)]
    rw [integral_indicator_const _ (Qm j), smul_eq_mul, mul_one]
  -- the two parts
  have I1 : ∫ x, L1 (s, x) ∂(π ρ k) = (∫ r, E.indicator (fun _ => (v t - y)) r ∂ρ)
      * Mr G ρ y s i := by
    have e : ∀ x : Fin (k+1) → ℝ × R, L1 (s, x) = E.indicator (fun _ => (v t - y)) (x i).2
        * {x : Fin (k+1) → ℝ × R | ∀ j ∈ Finset.univ.erase i, G.B j (s, x j) < y}.indicator
          (fun _ => (1:ℝ)) x := by
      intro x
      simp only [hL1, hE, hb, indicator_apply, mem_setOf_eq]
      split <;> split <;> ring
    simp only [e]
    rw [prodf (E.indicator fun _ => (v t - y)) (measurable_const.indicator Em)
      (fun j w => G.B j (s, w) < y) (fun j => measurableSet_lt (Bm G j s) measurable_const)]
    unfold Mr
    simp only [nu_lt]
  set e2 : R → ℝ := fun r => E.indicator (fun r => (v t - b r) * Nr G ρ i s (b r)) r with he2
  have I2 : ∫ x, L2 (s, x) ∂(π ρ k) = ∫ r, e2 r ∂ρ := by
    -- freeze the own coin
    have NrM : Measurable (fun r => Nr G ρ i s (b r)) :=
      (Nr_meas G ρ i).comp (measurable_const.prodMk bm)
    have e2m : Measurable e2 := ((measurable_const.sub bm).mul NrM).indicator Em
    have e : ∫ x, L2 (s, x) ∂(π ρ k) = ∫ x, e2 (x i).2 ∂(π ρ k) := by
      have L2x : Integrable (fun x => L2 (s, x)) (π ρ k) := by
        refine Integrable.of_bound ((((measurable_const.indicator Bm1).mul
          ((measurable_const.sub Bit).mul (measurable_const.indicator A2))).comp
          (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
          (|v t| + y) (ae_of_all _ fun x => ?_)
        rw [hL2]
        beta_reduce
        by_cases c : (s, x) ∈ {w : (S × (Fin (k+1) → ℝ × R)) | G.B i (w.1, (t, (w.2 i).2)) < y}
        swap
        · rw [indicator_of_notMem c, zero_mul, norm_zero]; positivity
        rw [indicator_of_mem c, one_mul, norm_mul]
        refine (mul_le_of_le_one_right (norm_nonneg _) (ind01 _ _)).trans ?_
        have c' : G.B i (s, (t, (x i).2)) < y := c
        rw [Real.norm_eq_abs]
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg (G.hB0 _ _)]; linarith
      set q := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ × R) i with hq
      have mq := measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => ν ρ) i
      have F' : Integrable (fun z => L2 (s, q.symm z))
          ((ν ρ).prod (Measure.pi fun _ : Fin k => ν ρ)) :=
        (mq.symm _).integrable_comp_of_integrable L2x
      have A : ∫ x, L2 (s, x) ∂(π ρ k)
          = ∫ w, ∫ z, L2 (s, q.symm (w, z)) ∂(Measure.pi fun _ : Fin k => ν ρ) ∂(ν ρ) := by
        rw [← integral_prod (fun z => L2 (s, q.symm z)) F']
        exact ((mq.symm _).integral_comp q.symm.measurableEmbedding _).symm
      have B : ∀ w : ℝ × R, ∫ z, L2 (s, q.symm (w, z)) ∂(Measure.pi fun _ : Fin k => ν ρ)
          = e2 w.2 := by
        intro w
        have qi : ∀ z : Fin k → ℝ × R, (q.symm (w, z)) i = w := fun z => by
          show (i.insertNth w z : Fin (k+1) → ℝ × R) i = w
          exact Fin.insertNth_apply_same _ _ _
        have qj : ∀ (z : Fin k → ℝ × R) (j : Fin k), (q.symm (w, z)) (i.succAbove j) = z j :=
          fun z j => by
            show (i.insertNth w z : Fin (k+1) → ℝ × R) (i.succAbove j) = z j
            exact Fin.insertNth_apply_succAbove _ _ _ _
        have others : ∀ z : Fin k → ℝ × R, q.symm (w, z) ∈ {x : Fin (k+1) → ℝ × R |
            ∀ j ∈ Finset.univ.erase i, G.B j (s, x j) ≤ b w.2}
              ↔ ∀ j : Fin k, G.B (i.succAbove j) (s, z j) ≤ b w.2 := by
          intro z
          constructor
          · intro c j
            have := c _ (Finset.mem_erase.2 ⟨Fin.succAbove_ne i j, Finset.mem_univ _⟩)
            rwa [qj] at this
          · intro c l hl
            obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (Finset.ne_of_mem_erase hl)
            rw [qj]; exact c j
        have pt : ∀ z : Fin k → ℝ × R, L2 (s, q.symm (w, z))
            = E.indicator (fun r => v t - b r) w.2 * ∏ j : Fin k,
              {w' : ℝ × R | G.B (i.succAbove j) (s, w') ≤ b w.2}.indicator (fun _ => (1:ℝ))
                (z j) := by
          intro z
          have p1 : (∏ j : Fin k, {w' : ℝ × R | G.B (i.succAbove j) (s, w') ≤ b w.2}.indicator
              (fun _ => (1:ℝ)) (z j)) = {x : Fin (k+1) → ℝ × R |
              ∀ j ∈ Finset.univ.erase i, G.B j (s, x j) ≤ b w.2}.indicator (fun _ => (1:ℝ))
              (q.symm (w, z)) := by
            simp only [indicator_apply, mem_setOf_eq (p := fun x : Fin (k+1) → ℝ × R => _)]
            simp only [show (∀ j ∈ Finset.univ.erase i, G.B j (s, q.symm (w, z) j) ≤ b w.2)
              = (∀ j : Fin k, G.B (i.succAbove j) (s, z j) ≤ b w.2) from propext (others z)]
            simp only [mem_setOf_eq]
            rw [Finset.prod_boole]
            simp only [Finset.mem_univ, true_implies]
          rw [p1]
          have c2 : (s, q.symm (w, z)) ∈ {u : (S × (Fin (k+1) → ℝ × R)) |
              ∀ j ∈ Finset.univ.erase i, G.B j (u.1, u.2 j) ≤ G.B i (u.1, (t, (u.2 i).2))}
              ↔ q.symm (w, z) ∈ {x : Fin (k+1) → ℝ × R |
                ∀ j ∈ Finset.univ.erase i, G.B j (s, x j) ≤ b w.2} := by
            show (∀ j ∈ Finset.univ.erase i, G.B j (s, q.symm (w, z) j)
              ≤ G.B i (s, (t, (q.symm (w, z) i).2))) ↔ _
            rw [qi]; rfl
          have e3 : {u : (S × (Fin (k+1) → ℝ × R)) | ∀ j ∈ Finset.univ.erase i,
                G.B j (u.1, u.2 j) ≤ G.B i (u.1, (t, (u.2 i).2))}.indicator (fun _ => (1:ℝ))
                (s, q.symm (w, z))
              = {x : Fin (k+1) → ℝ × R | ∀ j ∈ Finset.univ.erase i,
                  G.B j (s, x j) ≤ b w.2}.indicator (fun _ => (1:ℝ)) (q.symm (w, z)) := by
            by_cases c : q.symm (w, z) ∈ {x : Fin (k+1) → ℝ × R |
                ∀ j ∈ Finset.univ.erase i, G.B j (s, x j) ≤ b w.2}
            · rw [indicator_of_mem c, indicator_of_mem (c2.2 c)]
            · rw [indicator_of_notMem c, indicator_of_notMem (mt c2.1 c)]
          have e4 : {u : (S × (Fin (k+1) → ℝ × R)) | G.B i (u.1, (t, (u.2 i).2)) < y}.indicator
                (fun _ => (1:ℝ)) (s, q.symm (w, z)) = E.indicator (fun _ => (1:ℝ)) w.2 := by
            have c1 : (s, q.symm (w, z)) ∈ {u : (S × (Fin (k+1) → ℝ × R)) |
                G.B i (u.1, (t, (u.2 i).2)) < y} ↔ w.2 ∈ E := by
              show G.B i (s, (t, (q.symm (w, z) i).2)) < y ↔ _
              rw [qi]; rfl
            by_cases c : w.2 ∈ E
            · rw [indicator_of_mem c, indicator_of_mem (c1.2 c)]
            · rw [indicator_of_notMem c, indicator_of_notMem (mt c1.1 c)]
          simp only [hL2]
          rw [e3, e4, qi]
          by_cases c : w.2 ∈ E
          · simp only [indicator_of_mem c, one_mul, hb]
          · simp only [indicator_of_notMem c, zero_mul]
        simp only [pt]
        rw [integral_const_mul, integral_fintype_prod_eq_prod (𝕜 := ℝ)
          (fun j w' => {w' : ℝ × R | G.B (i.succAbove j) (s, w') ≤ b w.2}.indicator
            (fun _ => (1:ℝ)) w')]
        have each : ∀ j : Fin k, ∫ w', {w' : ℝ × R | G.B (i.succAbove j) (s, w') ≤ b w.2}.indicator
            (fun _ => (1:ℝ)) w' ∂(ν ρ) = (ν ρ).real {w' | G.B (i.succAbove j) (s, w') ≤ b w.2} := by
          intro j
          rw [integral_indicator_const _ (show MeasurableSet
            {w' : ℝ × R | G.B (i.succAbove j) (s, w') ≤ b w.2} from
              measurableSet_le (Bm G _ s) measurable_const), smul_eq_mul, mul_one]
        rw [Finset.prod_congr rfl fun j _ => each j]
        have N : Nr G ρ i s (b w.2)
            = ∏ j : Fin k, (ν ρ).real {w' | G.B (i.succAbove j) (s, w') ≤ b w.2} := by
          unfold Nr
          have h1 := Fin.prod_univ_succAbove (fun l => if l = i then (1:ℝ)
            else (ν ρ).real {w' | G.B l (s, w') ≤ b w.2}) i
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), if_pos rfl, one_mul,
            one_mul] at h1
          rw [Finset.prod_congr rfl (fun l hl => (if_neg (Finset.ne_of_mem_erase hl)).symm), h1]
          exact Finset.prod_congr rfl fun j _ => if_neg (Fin.succAbove_ne i j)
        rw [← N, he2]
        beta_reduce
        by_cases c : w.2 ∈ E
        · simp only [indicator_of_mem c]
        · simp only [indicator_of_notMem c, zero_mul]
      rw [A]
      simp only [B]
      have := integral_map (μ := π ρ k) mp.measurable.aemeasurable
        (f := fun w : ℝ × R => e2 w.2) ((e2m.comp measurable_snd).aestronglyMeasurable)
      rw [mp.map_eq] at this
      exact this
    rw [e, ← toρ e2 e2m]
    have := integral_map (μ := π ρ k) mp.measurable.aemeasurable
      (f := fun w : ℝ × R => e2 w.2) ((e2m.comp measurable_snd).aestronglyMeasurable)
    rw [mp.map_eq] at this
    exact this.symm
  have e : ∀ r, Ga G ρ v y i t s r = E.indicator (fun _ => (v t - y)) r * Mr G ρ y s i - e2 r := by
    intro r
    simp only [Ga, he2, hE, hb, indicator_apply, mem_setOf_eq]
    split <;> ring
  have iE : Integrable (E.indicator fun _ => (v t - y)) ρ := (integrable_const _).indicator Em
  have ie2 : Integrable e2 ρ := by
    have NrM : Measurable (fun r => Nr G ρ i s (b r)) :=
      (Nr_meas G ρ i).comp (measurable_const.prodMk bm)
    refine Integrable.of_bound (((measurable_const.sub bm).mul NrM).indicator Em).aestronglyMeasurable
      (|v t| + y) (ae_of_all _ fun r => ?_)
    rw [he2]
    beta_reduce
    by_cases c : r ∈ E
    swap
    · rw [indicator_of_notMem c, norm_zero]; positivity
    rw [indicator_of_mem c, norm_mul, Real.norm_of_nonneg (Nr_nonneg G ρ _ _ _)]
    refine (mul_le_of_le_one_right (norm_nonneg _) (Nr_le_one G ρ _ _ _)).trans ?_
    have c' : b r < y := c
    rw [Real.norm_eq_abs]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (show 0 ≤ b r from G.hB0 _ _)]; linarith
  show ∫ r, Ga G ρ v y i t s r ∂ρ = ∫ x, L (s, x) ∂(π ρ k)
  have L1s : Integrable (fun x => L1 (s, x)) (π ρ k) := by
    refine Integrable.of_bound ((((measurable_const.indicator Bm1).mul
      (measurable_const.mul (measurable_const.indicator A1))).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
      (|v t - y|) (ae_of_all _ fun x => ?_)
    rw [hL1, norm_mul, norm_mul]
    refine (mul_le_of_le_one_left (by positivity) (ind01 _ _)).trans ?_
    exact mul_le_of_le_one_right (norm_nonneg _) (ind01 _ _)
  have L2s : Integrable (fun x => L2 (s, x)) (π ρ k) := by
    refine Integrable.of_bound ((((measurable_const.indicator Bm1).mul
      ((measurable_const.sub Bit).mul (measurable_const.indicator A2))).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
      (|v t| + y) (ae_of_all _ fun x => ?_)
    rw [hL2]
    beta_reduce
    by_cases c : (s, x) ∈ {w : (S × (Fin (k+1) → ℝ × R)) | G.B i (w.1, (t, (w.2 i).2)) < y}
    swap
    · rw [indicator_of_notMem c, zero_mul, norm_zero]; positivity
    rw [indicator_of_mem c, one_mul, norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) (ind01 _ _)).trans ?_
    have c' : G.B i (s, (t, (x i).2)) < y := c
    rw [Real.norm_eq_abs]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (G.hB0 _ _)]; linarith
  simp only [e, LL]
  rw [integral_sub (iE.mul_const _) ie2, integral_mul_const, integral_sub L1s L2s, I1, I2]

end B77D
end
end StratB

section ThD
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace B77D
open B73 B77

set_option maxHeartbeats 1000000
attribute [local irreducible] cf mmf

variable {a : ℝ} {v : ℝ → ℝ} {k : ℕ}
variable {S R : Type*} [MeasurableSpace S] [MeasurableSpace R]
  (G : Rule k S R) (σ : Measure S) (ρ : Measure R)
  [IsProbabilityMeasure σ] [IsProbabilityMeasure ρ]

/-- What equality in (P) gives at a state. -/
lemma at_eq (hk : 1 ≤ k) (hv : JC v a) {z : ℝ} (az : a < z) (s : S)
    (e : Xf G ρ v z s = Yf G ρ z s) :
    (∀ i, 0 < mmf G ρ z s i - ∫ t in (0:ℝ)..(JC.tau v k z), cf G ρ z s i t →
      Mr G ρ z s i = 0 ∨ Mr G ρ z s i = (JC.tau v k z)^k) ∧
    (∀ l, mmf G ρ z s l = 0 → ∀ j, Mr G ρ z s j = 0) := by
  have P := hv.ineqP hk az (fun i => cf G ρ z s i) (fun i => cf_t G ρ z s i)
    (fun i t => cf_nonneg G ρ z s i t) (fun i t => cf_le_one G ρ z s i t)
    (fun i => mmf G ρ z s i) (fun i => mmf_eq G ρ z s i)
  refine ⟨P.2.2 e, fun l ml j => ?_⟩
  have cl : ∀ᵐ t ∂τ, cf G ρ z s l t = 0 := by
    have ci : Integrable (cf G ρ z s l) τ := by
      refine Integrable.of_bound (cf_t G ρ z s l).aestronglyMeasurable 1 (ae_of_all _ fun t => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (cf_nonneg G ρ z s l t)]; exact cf_le_one G ρ z s l t
    rw [mmf_eq] at ml
    exact (integral_eq_zero_iff_of_nonneg (fun t => cf_nonneg G ρ z s l t) ci).1 ml
  have X0 : Xf G ρ v z s = 0 := by
    unfold Xf
    refine integral_eq_zero_of_ae ?_
    have : ∀ᵐ t ∂(Measure.pi fun _ : Fin (k+1) => τ), cf G ρ z s l (t l) = 0 :=
      (measurePreserving_eval (fun _ : Fin (k+1) => τ) l).quasiMeasurePreserving.ae cl
    filter_upwards [this] with t ht
    rw [Finset.prod_eq_zero (Finset.mem_univ l) ht, zero_mul, Pi.zero_apply]
  rw [X0] at e
  have nn : ∀ i ∈ (Finset.univ : Finset (Fin (k+1))), 0 ≤ Mr G ρ z s i := fun i _ =>
    Finset.prod_nonneg fun j _ => mmf_nonneg G ρ z s j
  exact (Finset.sum_eq_zero_iff_of_nonneg nn).1 (show ∑ i, Mr G ρ z s i = 0 from e.symm) j
    (Finset.mem_univ j)

/-- `r^(N-1) (v t - β r)` increases strictly in `r` below `t`. -/
lemma Wstrict (hk : 1 ≤ k) (hv : JC v a) {r r' t : ℝ} (hr : r ∈ Ioo (0:ℝ) 1)
    (hr' : r' ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1) (rr : r < r') (r't : r' < t) :
    r^k * (v t - bet v k r) < r'^k * (v t - bet v k r') := by
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  have e : ∀ u ∈ Ioo (0:ℝ) 1, u^k * bet v k u = k * ∫ x in (0:ℝ)..u, x^(k-1) * v x := by
    intro u hu
    unfold bet
    rw [intervalIntegral.integral_of_le hu.1.le, integral_Ioc_eq_integral_Ioo]
    have := (pow_pos hu.1 k).ne'
    field_simp
  have ii : ∀ u ∈ Ioo (0:ℝ) 1, IntervalIntegrable (fun x => x^(k-1) * v x) volume 0 u :=
    fun u hu => (intervalIntegrable_iff_integrableOn_Ioo_of_le hu.1.le).2
      (hv.intg ⟨hu.1, hu.2.le⟩ _)
  have ist : IntervalIntegrable (fun x => x^(k-1) * v x) volume r r' :=
    (ii r hr).symm.trans (ii r' hr')
  have up : (∫ x in r..r', x^(k-1) * v x) ≤ ∫ x in r..r', x^(k-1) * v r' := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo rr.le ist
      (((continuous_pow _).mul continuous_const).intervalIntegrable _ _) fun x hx => ?_
    exact mul_le_mul_of_nonneg_left (hv.mono.monotoneOn ⟨hr.1.trans hx.1, hx.2.trans hr'.2⟩ hr'
      hx.2.le) (pow_nonneg (hr.1.trans hx.1).le _)
  have val : ∫ x in r..r', x^(k-1) * v r' = (r'^k - r^k)/k * v r' := by
    rw [intervalIntegral.integral_mul_const, integral_pow, Nat.sub_add_cancel hk]
    have : ((k-1 : ℕ):ℝ) + 1 = k := by rw [Nat.cast_sub hk]; push_cast; ring
    rw [this]
  rw [val] at up
  have split := intervalIntegral.integral_add_adjacent_intervals (ii r hr) ist
  have up' := mul_le_mul_of_nonneg_left up k0.le
  have c : (k:ℝ) * ((r'^k - r^k)/k * v r') = (r'^k - r^k) * v r' := by field_simp
  rw [c] at up'
  have E1 := e r hr
  have E2 := e r' hr'
  rw [← split, mul_add, ← E1] at E2
  have pk : r^k < r'^k := pow_lt_pow_left₀ rr hr.1.le (by omega)
  have vv := mul_lt_mul_of_pos_left (hv.mono hr' ht r't) (sub_pos.2 pk)
  nlinarith

/-- the gain is nonnegative above `τ_y`, positive for a bid below `y`. -/
lemma gain_pos (hk : 1 ≤ k) (hv : JC v a) {y : ℝ} (ay : a < y) (yB : y < bet v k 1) (i : Fin (k+1))
    (s : S) (ey : Xf G ρ v y s = Yf G ρ y s)
    (ez : ∀ᵐ z ∂(volume.restrict (Ioo a (bet v k 1))), Xf G ρ v z s = Yf G ρ z s) :
    ∀ᵐ w ∂(ν ρ), JC.tau v k y < w.1 →
      0 ≤ Ga G ρ v y i w.1 s w.2 ∧
      (G.B i (s, w) < y → 0 < Mr G ρ y s i → 0 < Ga G ρ v y i w.1 s w.2) := by
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  have Ty' := hv.tau_inv hk ay yB
  set c := JC.tau v k y with hc
  have types : ∀ᵐ w ∂(ν ρ), w.1 ∈ Ioo (0:ℝ) 1 := by
    unfold ν; exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  set E : ℝ → Set (ℝ × R) := fun z => {w | JC.tau v k z < w.1 ∧ G.B i (s, w) < z} with hE
  have vt : ∀ t ∈ Ioo (0:ℝ) 1, c < t → y < v t := by
    intro t ht ct
    have : y < bet v k t := by rw [← Ty'.2]; exact hv.bet_mono hk Ty'.1 ht ct
    exact this.trans (hv.bet_lt hk ht)
  have MN : ∀ b z, b < z → Nr G ρ i s b ≤ Mr G ρ z s i := fun b z h => Nr_le_Mr G ρ i s h
  have zeroGa : ∀ w : ℝ × R, ¬ G.B i (s, w) < y → Ga G ρ v y i w.1 s w.2 = 0 := by
    intro w h
    exact indicator_of_notMem (show w.2 ∉ {r' | G.B i (s, (w.1, r')) < y} from h) _
  have GaE : ∀ w : ℝ × R, G.B i (s, w) < y → Ga G ρ v y i w.1 s w.2
      = (v w.1 - y) * Mr G ρ y s i - (v w.1 - G.B i (s, w)) * Nr G ρ i s (G.B i (s, w)) := by
    intro w h
    exact indicator_of_mem (show w.2 ∈ {r' | G.B i (s, (w.1, r')) < y} from h) _
  have M0 : 0 ≤ Mr G ρ y s i := Finset.prod_nonneg fun j _ => mmf_nonneg G ρ y s j
  by_cases Mz : Mr G ρ y s i = 0
  · refine ae_of_all _ fun w _ => ?_
    have : Ga G ρ v y i w.1 s w.2 = 0 := by
      by_cases h : G.B i (s, w) < y
      · have N0 : Nr G ρ i s (G.B i (s, w)) = 0 :=
          le_antisymm ((MN _ _ h).trans Mz.le) (Nr_nonneg G ρ _ _ _)
        rw [GaE w h, Mz, N0]; ring
      · exact zeroGa w h
    exact ⟨this.ge, fun _ h => absurd Mz h.ne'⟩
  by_cases Enull : (ν ρ) (E y) = 0
  · have : ∀ᵐ w ∂(ν ρ), w ∉ E y := measure_eq_zero_iff_ae_notMem.1 Enull
    filter_upwards [this] with w hw ct
    have h : ¬ G.B i (s, w) < y := fun h => hw ⟨ct, h⟩
    exact ⟨(zeroGa w h).ge, fun h' => absurd h' h⟩
  have dpos : ∀ z, a < z → (ν ρ) (E z) ≠ 0 →
      0 < mmf G ρ z s i - ∫ t in (0:ℝ)..(JC.tau v k z), cf G ρ z s i t := by
    intro z az h
    have T := (hv.tau_spec hk az).1
    rw [← nu_up G ρ z s i T.1.le T.2]
    exact ENNReal.toReal_pos h (measure_ne_top _ _)
  have My : Mr G ρ y s i = c^k := ((at_eq G ρ hk hv ay s ey).1 i (dpos y ay Enull)).resolve_left Mz
  -- the levels at which `d_i` vanishes
  set Z : Set ℝ := {z | z ∈ Ioo a y ∧ (ν ρ) (E z) = 0} with hZ
  set Bad : Set (ℝ × R) := {w | c < w.1 ∧ Z.Nonempty ∧ G.B i (s, w) < sSup Z} with hBad
  have Zb : BddAbove Z := ⟨y, fun z hz => hz.1.2.le⟩
  have Bn : (ν ρ) Bad = 0 := by
    rcases Set.eq_empty_or_nonempty Z with h | h
    · have : Bad = ∅ := by
        ext w; simp [hBad, h]
      rw [this, measure_empty]
    obtain ⟨u, _, ul, um⟩ := exists_seq_tendsto_sSup h Zb
    refine measure_mono_null (t := ⋃ n, E (u n)) (fun w hw => ?_)
      (measure_iUnion_null fun n => (um n).2)
    obtain ⟨n, hn⟩ := (ul.eventually (lt_mem_nhds hw.2.2)).exists
    exact mem_iUnion.2 ⟨n, lt_of_le_of_lt (hv.tau_monotone v k (um n).1.2.le) hw.1, hn⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 Bn, types] with w wB wI ct
  by_cases by' : G.B i (s, w) < y
  swap
  · exact ⟨(zeroGa w by').ge, fun h' => absurd h' by'⟩
  set b := G.B i (s, w) with hb
  set t := w.1 with htt
  have yv : y < v t := vt t wI ct
  have bv : 0 < v t - b := by linarith
  suffices h : 0 < Ga G ρ v y i t s w.2 by exact ⟨h.le, fun _ _ => h⟩
  rw [GaE w by', My, ← hb, ← htt]
  have c0 : 0 < c^k := pow_pos Ty'.1.1 _
  -- `N(b) ≤ τ_z^k` for good levels above `b`
  have lo : max a b < y := max_lt ay by'
  have good : ∀ᵐ z ∂(volume.restrict (Ioo (max a b) y)),
      Nr G ρ i s b ≤ (JC.tau v k z)^k := by
    have sub : Ioo (max a b) y ⊆ Ioo a (bet v k 1) := Ioo_subset_Ioo (le_max_left _ _) yB.le
    filter_upwards [ae_restrict_of_ae_restrict_of_subset sub ez,
      ae_restrict_mem measurableSet_Ioo] with z hz zI
    have az : a < z := (le_max_left _ _).trans_lt zI.1
    have bz : b < z := (le_max_right _ _).trans_lt zI.1
    have En : (ν ρ) (E z) ≠ 0 := by
      intro h
      have zZ : z ∈ Z := ⟨⟨az, zI.2⟩, h⟩
      exact wB ⟨ct, ⟨z, zZ⟩, bz.trans_le (le_csSup Zb zZ)⟩
    rcases (at_eq G ρ hk hv az s hz).1 i (dpos z az En) with h | h
    · exact (MN b z bz).trans (h.le.trans (pow_nonneg (hv.tau_spec hk az).1.1.le _))
    · exact (MN b z bz).trans h.le
  have pick : ∀ u, max a b < u → ∃ z ∈ Ioo (max a b) (min u y),
      Nr G ρ i s b ≤ (JC.tau v k z)^k := by
    intro u hu
    have lt : max a b < min u y := lt_min hu lo
    have ne : (volume.restrict (Ioo (max a b) (min u y))) univ ≠ 0 := by
      rw [Measure.restrict_apply_univ, Real.volume_Ioo]
      exact (ENNReal.ofReal_pos.2 (sub_pos.2 lt)).ne'
    have both : ∀ᵐ z ∂(volume.restrict (Ioo (max a b) (min u y))),
        z ∈ Ioo (max a b) (min u y) ∧ Nr G ρ i s b ≤ (JC.tau v k z)^k := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (Ioo_subset_Ioo le_rfl (min_le_right u y)) good,
        ae_restrict_mem measurableSet_Ioo] with z h1 h2
      exact ⟨h2, h1⟩
    obtain ⟨z, _, hz⟩ := mem_of_pos ne both
    exact ⟨z, hz.1, hz.2⟩
  rcases le_or_gt b a with ba | ab
  · have N0 : Nr G ρ i s b ≤ 0 := by
      by_contra h
      push Not at h
      set s0 : ℝ := min (1/2) (Nr G ρ i s b/2) with hs0
      have s00 : 0 < s0 := lt_min (by norm_num) (half_pos h)
      have s0I : s0 ∈ Ioo (0:ℝ) 1 := ⟨s00, lt_of_le_of_lt (min_le_left _ _) (by norm_num)⟩
      have h2 : s0/2 ∈ Ioo (0:ℝ) 1 := ⟨half_pos s00, (half_lt_self s00).trans s0I.2⟩
      have ab0 : a < bet v k s0 :=
        lt_of_le_of_lt (hv.a_le_bet hk h2) (hv.bet_mono hk h2 s0I (half_lt_self s00))
      obtain ⟨z, zI, hz⟩ := pick (bet v k s0) (by rw [max_eq_left ba]; exact ab0)
      have az : a < z := (le_max_left _ _).trans_lt zI.1
      have T := hv.tau_spec hk az
      have zs : z < bet v k s0 := zI.2.trans_le (min_le_left _ _)
      have ts : JC.tau v k z < s0 := by
        by_contra c'
        exact absurd ((T.2 s0 ⟨s00, s0I.2.le⟩).1 (not_lt.1 c')) (not_le.2 zs)
      have : (JC.tau v k z)^k ≤ s0 :=
        (pow_le_pow_left₀ T.1.1.le ts.le _).trans (pow_le_of_le_one s00.le s0I.2.le (by omega))
      have := hz.trans this
      have := min_le_right (1/2) (Nr G ρ i s b/2)
      linarith
    have N00 : Nr G ρ i s b = 0 := le_antisymm N0 (Nr_nonneg G ρ _ _ _)
    rw [N00, mul_zero, sub_zero]
    exact mul_pos (sub_pos.2 yv) c0
  · have bB : b < bet v k 1 := by'.trans yB
    have Tb := hv.tau_inv hk ab bB
    set r := JC.tau v k b with hr
    have Nr' : Nr G ρ i s b ≤ r^k := by
      have : ∀ n : ℕ, ∃ z ∈ Ioo (max a b) (min (b + 1/((n:ℝ)+1)) y),
          Nr G ρ i s b ≤ (JC.tau v k z)^k := fun n => pick _ (by
        rw [max_eq_right ab.le]
        have : (0:ℝ) < 1/((n:ℝ)+1) := by positivity
        linarith)
      choose z zI hz using this
      have zl : Tendsto z atTop (𝓝 b) := by
        have l : Tendsto (fun n : ℕ => b + 1/((n:ℝ)+1)) atTop (𝓝 b) := by
          simpa using (tendsto_const_nhds (x := b)).add tendsto_one_div_add_atTop_nhds_zero_nat
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds l
          (fun n => ((le_max_right _ _).trans_lt (zI n).1).le)
          (fun n => (zI n).2.le.trans (min_le_left _ _))
      exact ge_of_tendsto' (((hv.tau_cont hk ab).tendsto.comp zl).pow k) hz
    have rc : r < c := by
      by_contra h
      have := (hv.bet_mono hk).monotoneOn Ty'.1 Tb.1 (not_lt.1 h)
      rw [Tb.2, Ty'.2] at this
      exact absurd by' (not_lt.2 this)
    have W := Wstrict hk hv Tb.1 Ty'.1 wI rc ct
    rw [Tb.2, Ty'.2] at W
    have := mul_le_mul_of_nonneg_left Nr' bv.le
    nlinarith

include G in
/-- `d_i(y) M_i(y) = 0`. -/
lemma no_low (hk : 1 ≤ k) (hv : JC v a) (h : G.NSR σ ρ v) {y : ℝ} (ay : a < y) (yB : y < bet v k 1)
    (i : Fin (k+1)) (ey : ∀ᵐ s ∂σ, Xf G ρ v y s = Yf G ρ y s)
    (ez : ∀ᵐ s ∂σ, ∀ᵐ z ∂(volume.restrict (Ioo a (bet v k 1))),
      Xf G ρ v z s = Yf G ρ z s) :
    ∀ᵐ s ∂σ, 0 < Mr G ρ y s i → (ν ρ) {w | JC.tau v k y < w.1 ∧ G.B i (s, w) < y} = 0 := by
  have Ty' := hv.tau_inv hk ay yB
  set c := JC.tau v k y with hc
  have h2 : (1/2 : ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  have y0 : 0 ≤ y := (hv.a0.trans ay.le)
  set Ψ : S × (ℝ × R) → ℝ :=
    {p | c < p.2.1}.indicator (fun p => Ga G ρ v y i p.2.1 p.1 p.2.2) with hΨ
  have Ψm : Measurable Ψ := (Ga_meas G ρ hv.meas y i).indicator
    (measurableSet_lt measurable_const (measurable_fst.comp measurable_snd))
  have Ψi : Integrable Ψ (σ.prod (ν ρ)) := by
    have vi : Integrable (fun w : ℝ × R => v w.1) (ν ρ) := by
      unfold ν; exact (show Integrable v τ from hv.int).comp_fst ρ
    refine Integrable.mono' (g := fun p => 2 * |v p.2.1| + 2 * y)
      (((vi.abs.const_mul 2).add (integrable_const (2*y))).comp_snd σ) Ψm.aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, hΨ]
    by_cases c' : p ∈ {p : S × (ℝ × R) | c < p.2.1}
    · rw [indicator_of_mem c']; exact Ga_abs G ρ y y0 i _ _ _
    · rw [indicator_of_notMem c', abs_zero]; positivity
  have pt : ∀ᵐ s ∂σ, ∀ᵐ w ∂(ν ρ), 0 ≤ Ψ (s, w) ∧
      (c < w.1 → G.B i (s, w) < y → 0 < Mr G ρ y s i → 0 < Ψ (s, w)) := by
    filter_upwards [ey, ez] with s h1 h3
    filter_upwards [gain_pos G ρ hk hv ay yB i s h1 h3] with w hw
    by_cases c' : (s, w) ∈ {p : S × (ℝ × R) | c < p.2.1}
    · have e : Ψ (s, w) = Ga G ρ v y i w.1 s w.2 := indicator_of_mem c' _
      rw [e]; exact ⟨(hw c').1, fun _ => (hw c').2⟩
    · have e : Ψ (s, w) = 0 := indicator_of_notMem c' _
      exact ⟨e.ge, fun h => absurd h c'⟩
  have nn : ∀ᵐ p ∂(σ.prod (ν ρ)), 0 ≤ Ψ p := by
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const Ψm)).2 ?_
    exact pt.mono fun s hs => hs.mono fun w hw => hw.1
  -- its integral is not positive, by (U)
  have le : ∫ p, Ψ p ∂(σ.prod (ν ρ)) ≤ 0 := by
    have A := measurePreserving_prodAssoc σ τ ρ
    have Ψ3 : Integrable (fun q : (S × ℝ) × R => Ψ (q.1.1, (q.1.2, q.2))) ((σ.prod τ).prod ρ) := by
      have : Integrable Ψ (σ.prod (τ.prod ρ)) := Ψi
      exact A.integrable_comp_of_integrable this
    have J : Integrable (Function.uncurry fun (s : S) (t : ℝ) => ∫ r, Ψ (s, (t, r)) ∂ρ)
        (σ.prod τ) := Ψ3.integral_prod_left
    have e : ∫ p, Ψ p ∂(σ.prod (ν ρ)) = ∫ t, ∫ s, ∫ r, Ψ (s, (t, r)) ∂ρ ∂σ ∂τ := by
      rw [← integral_integral_swap J]
      have I1 : ∫ q, Ψ (q.1.1, (q.1.2, q.2)) ∂((σ.prod τ).prod ρ) = ∫ p, Ψ p ∂(σ.prod (ν ρ)) := by
        unfold ν
        exact A.integral_comp MeasurableEquiv.prodAssoc.measurableEmbedding Ψ
      rw [← I1, integral_prod _ Ψ3]
      exact integral_prod _ J
    rw [e]
    refine integral_nonpos_of_ae ?_
    filter_upwards [Ga_U G σ ρ hk hv h i y0, τ_ae_mem] with t ht tm
    show (∫ s, ∫ r, Ψ (s, (t, r)) ∂ρ ∂σ) ≤ (0:ℝ)
    by_cases ct : c < t
    · have eΨ : ∀ s r, Ψ (s, (t, r)) = Ga G ρ v y i t s r := fun s r =>
        indicator_of_mem (show (s, (t, r)) ∈ {p : S × (ℝ × R) | c < p.2.1} from ct) _
      simp only [eΨ]
      refine ht ?_
      have : y < bet v k t := by rw [← Ty'.2]; exact hv.bet_mono hk Ty'.1 tm ct
      exact this.trans (hv.bet_lt hk tm)
    · have eΨ : ∀ s r, Ψ (s, (t, r)) = 0 := fun s r =>
        indicator_of_notMem (show (s, (t, r)) ∉ {p : S × (ℝ × R) | c < p.2.1} from ct) _
      simp only [eΨ, integral_zero, le_refl]
  have z := (integral_eq_zero_iff_of_nonneg_ae nn Ψi).1
    (le_antisymm le (integral_nonneg_of_ae nn))
  have z' := Measure.ae_ae_of_ae_prod z
  filter_upwards [z', pt] with s h1 h3 Mpos
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [h1, h3] with w w1 w3 mem
  have := w3.2 mem.1 mem.2 Mpos
  rw [w1] at this
  exact lt_irrefl _ this

include G in
/-- at a good level the bid is below `y` exactly for the types below `τ_y`. -/
lemma level (hk : 1 ≤ k) (hv : JC v a) (h : G.NSR σ ρ v) {y : ℝ} (ay : a < y) (yB : y < bet v k 1)
    (HG : ∀ i, Hm G σ ρ hk i y = (JC.tau v k y)^k)
    (ey : ∀ᵐ s ∂σ, Xf G ρ v y s = Yf G ρ y s)
    (ez : ∀ᵐ s ∂σ, ∀ᵐ z ∂(volume.restrict (Ioo a (bet v k 1))),
      Xf G ρ v z s = Yf G ρ z s) :
    ∀ j, ∀ᵐ s ∂σ, ∀ᵐ w ∂(ν ρ), (G.B j (s, w) < y ↔ bet v k w.1 < y) := by
  have Ty' := hv.tau_inv hk ay yB
  set c := JC.tau v k y with hc
  have c0 : 0 < c := Ty'.1.1
  have cpow : 0 < c^k := pow_pos c0 _
  have NL := ae_all_iff.2 fun i => no_low G σ ρ hk hv h ay yB i ey ez
  have m0 : ∀ s j, 0 ≤ mmf G ρ y s j := fun s j => mmf_nonneg G ρ y s j
  have d0 : ∀ s j, (ν ρ) {w | c < w.1 ∧ G.B j (s, w) < y} = 0 →
      mmf G ρ y s j = ∫ t in (0:ℝ)..c, cf G ρ y s j t := by
    intro s j h0
    have := nu_up G ρ y s j c0.le Ty'.1.2.le
    rw [measureReal_def, h0, ENNReal.toReal_zero] at this
    linarith
  have mc : ∀ s j, (ν ρ) {w | c < w.1 ∧ G.B j (s, w) < y} = 0 → mmf G ρ y s j ≤ c := by
    intro s j h0
    rw [d0 s j h0]
    have ci : IntervalIntegrable (cf G ρ y s j) volume 0 c := by
      refine (intervalIntegrable_const (c := (1:ℝ))).mono_fun'
        (cf_t G ρ y s j).aestronglyMeasurable (ae_of_all _ fun t => ?_)
      show ‖cf G ρ y s j t‖ ≤ (1:ℝ)
      rw [Real.norm_eq_abs, abs_of_nonneg (cf_nonneg G ρ y s j t)]
      exact cf_le_one G ρ y s j t
    refine (intervalIntegral.integral_mono_on c0.le ci intervalIntegrable_const
      (g := fun _ => (1:ℝ)) fun t _ => cf_le_one G ρ y s j t).trans_eq ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
  have Mle : ∀ᵐ s ∂σ, ∀ i, Mr G ρ y s i ≤ c^k := by
    filter_upwards [NL, ey] with s nl e i
    by_cases z : ∃ l, mmf G ρ y s l = 0
    · obtain ⟨l, hl⟩ := z
      rw [(at_eq G ρ hk hv ay s e).2 l hl i]; exact cpow.le
    push Not at z
    have Mp : ∀ i, 0 < Mr G ρ y s i := fun i => Finset.prod_pos fun j _ =>
      lt_of_le_of_ne (m0 s j) (z j).symm
    refine (Finset.prod_le_prod₀ (fun j _ => m0 s j) fun j _ => mc s j (nl j (Mp j))).trans_eq ?_
    rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, Nat.add_sub_cancel]
  have Meq : ∀ᵐ s ∂σ, ∀ i, Mr G ρ y s i = c^k := by
    refine ae_all_iff.2 fun i => ?_
    have Hi := Hm_int G σ ρ hk y i
    have I : Integrable (fun s => c^k - Mr G ρ y s i) σ := (integrable_const _).sub Hi.1
    have nn : ∀ᵐ s ∂σ, 0 ≤ c^k - Mr G ρ y s i := Mle.mono fun s hs => sub_nonneg.2 (hs i)
    have z : ∫ s, (c^k - Mr G ρ y s i) ∂σ = 0 := by
      rw [integral_sub (integrable_const _) Hi.1, ← Hi.2, HG i, integral_const, probReal_univ,
        one_smul, sub_self]
    exact ((integral_eq_zero_iff_of_nonneg_ae nn I).1 z).mono fun s hs => (sub_eq_zero.1 hs).symm
  intro j
  filter_upwards [NL, Meq] with s nl meq
  have other : ∀ l : Fin (k+1), ∃ i, l ∈ Finset.univ.erase i := by
    intro l
    have : Nontrivial (Fin (k+1)) := Fin.nontrivial_iff_two_le.2 (by omega)
    obtain ⟨i, hi⟩ := exists_ne l
    exact ⟨i, Finset.mem_erase.2 ⟨hi.symm, Finset.mem_univ _⟩⟩
  have mp : ∀ l, 0 < mmf G ρ y s l := by
    intro l
    obtain ⟨i, hi⟩ := other l
    refine lt_of_le_of_ne (m0 s l) fun e => ?_
    have : Mr G ρ y s i = 0 := Finset.prod_eq_zero hi e.symm
    rw [meq i] at this
    exact cpow.ne' this
  have Mp : ∀ i, 0 < Mr G ρ y s i := fun i => by rw [meq i]; exact cpow
  have null : ∀ l, (ν ρ) {w | c < w.1 ∧ G.B l (s, w) < y} = 0 := fun l => nl l (Mp l)
  have me : mmf G ρ y s j = c := by
    obtain ⟨i, hi⟩ := other j
    refine le_antisymm (mc s j (null j)) (not_lt.1 fun lt => ?_)
    have : Mr G ρ y s i < ∏ _l ∈ Finset.univ.erase i, c :=
      Finset.prod_lt_prod₀ (fun l _ => mp l) (fun l _ => mc s l (null l)) ⟨j, hi, lt⟩
    rw [meq i, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, Nat.add_sub_cancel] at this
    exact lt_irrefl _ this
  -- the two sets have the same measure
  set L : Set (ℝ × R) := {w | w.1 ≤ c} with hL
  set Bs : Set (ℝ × R) := {w | G.B j (s, w) < y} with hBs
  have Lm : MeasurableSet L := measurableSet_le measurable_fst measurable_const
  have Bsm : MeasurableSet Bs := measurableSet_lt (Bm G j s) measurable_const
  have Lc : (ν ρ).real L = c := by
    have e : L = (Iic c) ×ˢ (univ : Set R) := by ext w; simp [hL]
    have s' : Iic c ∩ Ioo (0:ℝ) 1 = Ioc 0 c := by
      ext x
      simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_Ioc]
      exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans_lt Ty'.1.2⟩⟩
    have t' : τ (Iic c) = ENNReal.ofReal c := by
      unfold τ
      rw [Measure.restrict_apply measurableSet_Iic, s', Real.volume_Ioc, sub_zero]
    rw [measureReal_def, e, ν, Measure.prod_prod, measure_univ, mul_one, t',
      ENNReal.toReal_ofReal c0.le]
  have d : (ν ρ) (Bs \ L) = 0 := by
    refine measure_mono_null (fun w hw => ?_) (null j)
    exact ⟨not_le.1 hw.2, hw.1⟩
  have LB : (ν ρ) (L \ Bs) = 0 := by
    have h1 := measureReal_inter_add_diff (μ := ν ρ) (s := Bs) Lm
    have h2 := measureReal_inter_add_diff (μ := ν ρ) (s := L) Bsm
    have dr : (ν ρ).real (Bs \ L) = 0 := by rw [measureReal_def, d, ENNReal.toReal_zero]
    rw [dr, add_zero, show (ν ρ).real Bs = c from (nu_lt G ρ y s j).trans me, inter_comm] at h1
    rw [h1, Lc] at h2
    have : (ν ρ).real (L \ Bs) = 0 := by linarith
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 this
  have types : ∀ᵐ w ∂(ν ρ), w.1 ∈ Ioo (0:ℝ) 1 ∧ w.1 ≠ c := by
    have ne : ∀ᵐ t ∂τ, t ∈ Ioo (0:ℝ) 1 ∧ t ≠ c := by
      have : ∀ᵐ t : ℝ, t ≠ c := by simp [ae_iff, measure_singleton]
      unfold τ
      filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae this] with t h1 h3
      exact ⟨h1, h3⟩
    unfold ν
    exact Measure.quasiMeasurePreserving_fst.ae ne
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 d, measure_eq_zero_iff_ae_notMem.1 LB, types]
    with w w1 w2 w3
  have iff1 : G.B j (s, w) < y ↔ w.1 ≤ c :=
    ⟨fun h => by_contra fun h' => w1 ⟨h, h'⟩, fun h => by_contra fun h' => w2 ⟨h, h'⟩⟩
  have bm := hv.bet_mono hk
  rw [iff1]
  constructor
  · intro h'
    have := bm w3.1 Ty'.1 (lt_of_le_of_ne h' w3.2)
    rwa [Ty'.2] at this
  · intro h'
    refine le_of_lt (not_le.1 fun h'' => ?_)
    have := bm.monotoneOn Ty'.1 w3.1 h''
    rw [Ty'.2] at this
    exact absurd h' (not_lt.2 this)

/-- No swap regret forces the equilibrium bids. -/
theorem theorem_D (hk : 1 ≤ k) (hv : JC v a) (K' : CondK v k) (h : G.NSR σ ρ v) :
    ∀ i, ∀ᵐ ω ∂(μ σ ρ k), G.play.b i ω = bet v k (ω.2 i).1 := by
  intro j
  set B := bet v k 1 with hB
  obtain ⟨pB, eqXY, key⟩ := chain G σ ρ hk hv h K'
  have HG : ∀ i y, a < y → y < B → Hm G σ ρ hk i y = (JC.tau v k y)^k := by
    intro i y ay yB
    have T := hv.tau_inv hk ay yB
    have := Gpow G σ ρ hk hv h i pB (key i) _ T.1
    rwa [T.2] at this
  obtain ⟨X, Xm, Xe⟩ := Xf_meas G ρ hk hv
  have XX : ∀ y, a < y → ∀ s, Xf G ρ v y s = X (y, s) := fun y ay s => by simp only [Xe y ay]
  set l := volume.restrict (Ioo a B) with hl
  have ez : ∀ᵐ s ∂σ, ∀ᵐ z ∂l, Xf G ρ v z s = Yf G ρ z s := by
    have m : MeasurableSet {p : ℝ × S | X p = Yf G ρ p.1 p.2} :=
      measurableSet_eq_fun Xm (Yf_meas G ρ)
    have h1 : ∀ᵐ z ∂l, ∀ᵐ s ∂σ, X (z, s) = Yf G ρ z s := by
      filter_upwards [eqXY, ae_restrict_mem measurableSet_Ioo] with z hz zI
      exact hz.mono fun s hs => (XX z zI.1 s).symm.trans hs
    have h2 := (Measure.ae_ae_comm m).1 h1
    refine h2.mono fun s hs => ?_
    filter_upwards [hs, ae_restrict_mem measurableSet_Ioo] with z hz zI
    exact (XX z zI.1 s).trans hz
  -- levels in every rational window
  have h2 : (1/2 : ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  have aB : a < B := lt_of_le_of_lt (hv.a_le_bet hk h2) (hv.bet_lt_one hk h2)
  have pick : ∀ p q : ℚ, max a p < min B q → ∃ y ∈ Ioo (max a p) (min B q),
      ∀ᵐ s ∂σ, ∀ᵐ w ∂(ν ρ), (G.B j (s, w) < y ↔ bet v k w.1 < y) := by
    intro p q pq
    have sub : Ioo (max a p) (min B q) ⊆ Ioo a B :=
      Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _)
    have ne : (volume.restrict (Ioo (max a (p:ℝ)) (min B q))) univ ≠ 0 := by
      rw [Measure.restrict_apply_univ, Real.volume_Ioo]
      exact (ENNReal.ofReal_pos.2 (sub_pos.2 pq)).ne'
    have both : ∀ᵐ y ∂(volume.restrict (Ioo (max a (p:ℝ)) (min B q))),
        y ∈ Ioo (max a (p:ℝ)) (min B q) ∧ ∀ᵐ s ∂σ, Xf G ρ v y s = Yf G ρ y s := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset sub eqXY,
        ae_restrict_mem measurableSet_Ioo] with y h1 h3
      exact ⟨h3, h1⟩
    obtain ⟨y, _, yI, ey⟩ := mem_of_pos ne both
    have ay : a < y := (sub yI).1
    have yB : y < B := (sub yI).2
    exact ⟨y, yI, level G σ ρ hk hv h ay yB (fun i => HG i y ay yB) ey ez j⟩
  have all : ∀ᵐ s ∂σ, ∀ᵐ w ∂(ν ρ), ∀ p q : ℚ, ∀ pq : max a (p:ℝ) < min B q,
      (G.B j (s, w) < (pick p q pq).choose ↔ bet v k w.1 < (pick p q pq).choose) := by
    have : ∀ p q : ℚ, ∀ᵐ s ∂σ, ∀ᵐ w ∂(ν ρ), ∀ pq : max a (p:ℝ) < min B q,
        (G.B j (s, w) < (pick p q pq).choose ↔ bet v k w.1 < (pick p q pq).choose) := by
      intro p q
      by_cases pq : max a (p:ℝ) < min B q
      · filter_upwards [(pick p q pq).choose_spec.2] with s hs
        exact hs.mono fun w hw _ => hw
      · exact ae_of_all _ fun s => ae_of_all _ fun w h => absurd h pq
    have := ae_all_iff.2 fun p => ae_all_iff.2 fun q => this p q
    filter_upwards [this] with s hs
    exact ae_all_iff.2 fun p => ae_all_iff.2 fun q => hs p q
  have types : ∀ᵐ w ∂(ν ρ), w.1 ∈ Ioo (0:ℝ) 1 := by
    unfold ν; exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  have fin : ∀ᵐ s ∂σ, ∀ᵐ w ∂(ν ρ), G.B j (s, w) = bet v k w.1 := by
    filter_upwards [all] with s hs
    filter_upwards [hs, types] with w hw wI
    set b := G.B j (s, w) with hb
    set β := bet v k w.1 with hβ
    have h3 : w.1/2 ∈ Ioo (0:ℝ) 1 := ⟨half_pos wI.1, (half_lt_self wI.1).trans wI.2⟩
    have aβ : a < β := lt_of_le_of_lt (hv.a_le_bet hk h3)
      (hv.bet_mono hk h3 wI (half_lt_self wI.1))
    have βB : β < B := hv.bet_lt_one hk wI
    have win : ∀ lo hi : ℝ, a ≤ lo → hi ≤ B → lo < hi → ∃ y, lo < y ∧ y < hi ∧
        (b < y ↔ β < y) := by
      intro lo hi alo hiB lohi
      obtain ⟨p, p1, p2⟩ := exists_rat_btwn lohi
      obtain ⟨q, q1, q2⟩ := exists_rat_btwn p2
      have e1 : max a (p:ℝ) = p := max_eq_right (alo.trans p1.le)
      have e2 : min B (q:ℝ) = q := min_eq_right (q2.le.trans hiB)
      have pq : max a (p:ℝ) < min B q := by rw [e1, e2]; exact q1
      have m := (pick p q pq).choose_spec.1
      exact ⟨_, p1.trans ((le_max_right _ _).trans_lt m.1),
        (m.2.trans_le (min_le_right _ _)).trans q2, hw p q pq⟩
    rcases lt_trichotomy b β with c | c | c
    · obtain ⟨y, y1, y2, iff⟩ := win (max a b) β (le_max_left _ _) βB.le (max_lt aβ c)
      exact absurd (iff.1 ((le_max_right _ _).trans_lt y1)) (not_lt.2 y2.le)
    · exact c
    · obtain ⟨y, y1, y2, iff⟩ := win β (min b B) aβ.le (min_le_right _ _) (lt_min c βB)
      exact absurd (iff.2 y1) (not_lt.2 (y2.le.trans (min_le_left _ _)))
  have mp : MeasurePreserving (fun x : Fin (k+1) → ℝ × R => x j) (π ρ k) (ν ρ) := by
    unfold π; exact measurePreserving_eval (fun _ : Fin (k+1) => ν ρ) j
  -- transfer to the game, through a measurable version of `β` on the types
  set bb : ℝ → ℝ := (Ioo (0:ℝ) 1).indicator (bet v k) with hbb
  have bbm : Measurable bb := hv.bet_meas_on hk
  have Pm : MeasurableSet {ω : S × (Fin (k+1) → ℝ × R) | G.play.b j ω = bb (ω.2 j).1} :=
    measurableSet_eq_fun (G.play.bm j)
      (bbm.comp (measurable_fst.comp ((measurable_pi_apply j).comp measurable_snd)))
  have H : ∀ᵐ ω ∂(σ.prod (π ρ k)), G.play.b j ω = bb (ω.2 j).1 := by
    refine (Measure.ae_prod_iff_ae_ae Pm).2 ?_
    filter_upwards [fin] with s hs
    have : ∀ᵐ w ∂(ν ρ), G.B j (s, w) = bb w.1 := by
      filter_upwards [hs, types] with w h1 h3
      rw [h1, hbb, indicator_of_mem h3]
    exact mp.quasiMeasurePreserving.ae (p := fun w : ℝ × R => G.B j (s, w) = bb w.1) this
  show ∀ᵐ ω ∂(μ σ ρ k), _
  filter_upwards [show ∀ᵐ ω ∂(μ σ ρ k), G.play.b j ω = bb (ω.2 j).1 from H,
    T_ae σ ρ (k := k) j] with ω h1 h3
  rw [h1, hbb]; exact indicator_of_mem h3 _

end B77D
end
end ThD

section CorK
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace B77D
open B73 B77

/-- Condition (J), derivative-free. -/
structure Cond (v : ℝ → ℝ) (a : ℝ) (kap : ℝ → ℝ) : Prop where
  mono : MonotoneOn kap (Ioo 0 1)
  nonneg : ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ kap t
  le : ∀ t ∈ Ioo (0:ℝ) 1, kap t ≤ v t - a
  lower : ∀ s ∈ Ioo (0:ℝ) 1, ∀ t ∈ Ioo (0:ℝ) 1, s ≤ t →
    kap s * (Real.log t - Real.log s) ≤ v t - v s
  upper : ∀ s ∈ Ioo (0:ℝ) 1, ∀ t ∈ Ioo (0:ℝ) 1, s ≤ t →
    v t - a ≤ max (v s - a) (kap t) + kap t * (Real.log t - Real.log s)

/-- A law that also satisfies (J). -/
structure JCc (v : ℝ → ℝ) (a : ℝ) : Prop extends JC v a where
  cond : ∃ kap, Cond v a kap

variable {a : ℝ} {v kap : ℝ → ℝ} {k : ℕ}

/-- First half: `v - β ≤ κ`. -/
lemma sub_bet_le (hv : JC v a) (C : Cond v a kap) (hk : 1 ≤ k) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    v t - bet v k t ≤ kap t := by
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  set K := kap t with hK
  have K0 : 0 ≤ K := C.nonneg t ht
  have av : ∀ u ∈ Ioo (0:ℝ) 1, a < v u := fun u hu => hv.a_lt hu
  have Kp : 0 < K := by
    refine lt_of_le_of_ne K0 fun e => ?_
    have h2 : t/2 ∈ Ioo (0:ℝ) 1 := ⟨half_pos ht.1, (half_lt_self ht.1).trans ht.2⟩
    have u := C.upper _ h2 t ht (half_lt_self ht.1).le
    rw [← hK, ← e, zero_mul, add_zero, max_eq_left (sub_nonneg.2 (av _ h2).le)] at u
    have := hv.mono h2 ht (half_lt_self ht.1)
    linarith
  -- the level `r₀` where `v - a` crosses `κ(t)`
  set A : Set ℝ := {r | r ∈ Ioc 0 t ∧ ∀ u ∈ Ioo 0 r, v u - a ≤ K} with hA
  have Ab : BddAbove A := ⟨t, fun r hr => hr.1.2⟩
  have Ane : A.Nonempty := by
    have : ∀ᶠ u in 𝓝[>] (0:ℝ), v u < a + K := hv.lim.eventually (gt_mem_nhds (by linarith))
    obtain ⟨d, d0, hd⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 this
    refine ⟨min d t, ⟨lt_min d0 ht.1, min_le_right _ _⟩, fun u hu => ?_⟩
    have : v u < a + K := hd ⟨hu.1, hu.2.trans_le (min_le_left _ _)⟩
    linarith
  set r0 := sSup A with hr0
  have r00 : 0 < r0 := by
    obtain ⟨r, hr⟩ := Ane
    exact hr.1.1.trans_le (le_csSup Ab hr)
  have r0t : r0 ≤ t := csSup_le Ane fun r hr => hr.1.2
  have below : ∀ u ∈ Ioo 0 r0, v u - a ≤ K := by
    intro u hu
    obtain ⟨r, hr, ur⟩ := exists_lt_of_lt_csSup Ane hu.2
    exact hr.2 u ⟨hu.1, ur⟩
  have above : ∀ r ∈ Ioo r0 t, v t - v r ≤ K * (Real.log t - Real.log r) := by
    intro r hr
    have rI : r ∈ Ioo (0:ℝ) 1 := ⟨r00.trans hr.1, hr.2.trans ht.2⟩
    have big : K ≤ v r - a := by
      by_contra c
      push Not at c
      have : r ∈ A := ⟨⟨rI.1, hr.2.le⟩, fun u hu =>
        (sub_le_sub_right (hv.mono.monotoneOn ⟨hu.1, hu.2.trans rI.2⟩ rI hu.2.le) a).trans c.le⟩
      exact absurd (le_csSup Ab this) (not_le.2 hr.1)
    have u := C.upper r rI t ht hr.2.le
    rw [← hK, max_eq_left big] at u
    linarith
  have at0 : v t - a ≤ K * (1 + (Real.log t - Real.log r0)) := by
    have lim : Tendsto (fun s => K + K * (Real.log t - Real.log s)) (𝓝[<] r0)
        (𝓝 (K + K * (Real.log t - Real.log r0))) := by
      have c : ContinuousAt (fun s => K + K * (Real.log t - Real.log s)) r0 :=
        continuousAt_const.add (continuousAt_const.mul
          (continuousAt_const.sub (Real.continuousAt_log r00.ne')))
      exact c.tendsto.mono_left nhdsWithin_le_nhds
    have : v t - a ≤ K + K * (Real.log t - Real.log r0) := by
      refine ge_of_tendsto lim ?_
      filter_upwards [Ioo_mem_nhdsLT r00] with s hs
      have sI : s ∈ Ioo (0:ℝ) 1 := ⟨hs.1, (hs.2.trans_le r0t).trans ht.2⟩
      have u := C.upper s sI t ht (hs.2.le.trans r0t)
      rw [← hK, max_eq_right (below s hs)] at u
      exact u
    linarith
  -- integrate against `k u^(k-1) / t^k`
  have i0 : IntegrableOn (fun u => u^(k-1) * v u) (Ioo (0:ℝ) t) := hv.intg ⟨ht.1, ht.2.le⟩ _
  have ii : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ t →
      IntervalIntegrable (fun u => u^(k-1) * (v t - v u)) volume x y := by
    intro x y x0 xy yt
    have I : IntervalIntegrable (fun u => u^(k-1) * v u) volume x y :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le xy).2 (i0.mono_set (Ioo_subset_Ioo x0 yt))
    have J : IntervalIntegrable (fun u : ℝ => u^(k-1) * v t) volume x y :=
      ((continuous_pow _).mul continuous_const).intervalIntegrable _ _
    refine (J.sub I).congr fun u _ => ?_
    ring
  have pw : ∫ u in (0:ℝ)..r0, u^(k-1) = r0^k / k := by
    rw [integral_pow, Nat.sub_add_cancel hk, zero_pow (by omega), sub_zero]
    have : ((k-1 : ℕ):ℝ) + 1 = k := by rw [Nat.cast_sub hk]; push_cast; ring
    rw [this]
  have low : (∫ u in (0:ℝ)..r0, u^(k-1) * (v t - v u))
      ≤ r0^k / k * (K * (1 + (Real.log t - Real.log r0))) := by
    rw [← pw, ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_mono_on_of_le_Ioo r00.le (ii 0 r0 le_rfl r00.le r0t)
      (((continuous_pow _).mul continuous_const).intervalIntegrable _ _) fun u hu => ?_
    have uI : u ∈ Ioo (0:ℝ) 1 := ⟨hu.1, (hu.2.trans_le r0t).trans ht.2⟩
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hu.1.le _)
    have := (av u uI).le
    linarith
  have high : (∫ u in r0..t, u^(k-1) * (v t - v u))
      ≤ K * (t^k/(k:ℝ)^2 - r0^k * (Real.log t - Real.log r0)/k - r0^k/(k:ℝ)^2) := by
    set Fn : ℝ → ℝ := fun u => u^k/k * (Real.log t - Real.log u) + u^k/(k:ℝ)^2 with hFn
    have der : ∀ u ∈ uIcc r0 t, HasDerivAt Fn (u^(k-1) * (Real.log t - Real.log u)) u := by
      intro u hu
      rw [uIcc_of_le r0t] at hu
      have u0 : 0 < u := r00.trans_le hu.1
      have p := hasDerivAt_pow k u
      have l := (Real.hasDerivAt_log u0.ne').const_sub (Real.log t)
      have d := ((p.div_const (k:ℝ)).mul l).add (p.div_const ((k:ℝ)^2))
      refine d.congr_deriv ?_
      have e : u^k = u^(k-1) * u := by rw [← pow_succ, Nat.sub_add_cancel hk]
      rw [e]
      have := u0.ne'
      have := k0.ne'
      field_simp
      ring
    have ci : IntervalIntegrable (fun u => u^(k-1) * (Real.log t - Real.log u)) volume r0 t := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le r0t]
      exact (continuous_pow _).continuousOn.mul (continuousOn_const.sub
        (Real.continuousOn_log.mono fun u hu => (r00.trans_le hu.1).ne'))
    have I := intervalIntegral.integral_eq_sub_of_hasDerivAt der ci
    have v' : Fn t - Fn r0 = t^k/(k:ℝ)^2 - r0^k * (Real.log t - Real.log r0)/k - r0^k/(k:ℝ)^2 := by
      simp only [hFn]; ring
    rw [v'] at I
    rw [← I, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on_of_le_Ioo r0t (ii r0 t r00.le r0t le_rfl)
      (ci.const_mul _) fun u hu => ?_
    have u0 : 0 < u := r00.trans hu.1
    have := mul_le_mul_of_nonneg_left (above u hu) (pow_nonneg u0.le (k-1))
    exact this.trans_eq (by ring)
  have split := intervalIntegral.integral_add_adjacent_intervals (ii 0 r0 le_rfl r00.le r0t)
    (ii r0 t r00.le r0t le_rfl)
  have total : ∫ u in (0:ℝ)..t, u^(k-1) * (v t - v u) = t^k/k * (v t - bet v k t) := by
    have I : IntervalIntegrable (fun u => u^(k-1) * v u) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le).2 i0
    have J : IntervalIntegrable (fun u : ℝ => u^(k-1) * v t) volume 0 t :=
      ((continuous_pow _).mul continuous_const).intervalIntegrable _ _
    have e : (fun u => u^(k-1) * (v t - v u)) = fun u => u^(k-1) * v t - u^(k-1) * v u := by
      funext u; ring
    have pt : ∫ u in (0:ℝ)..t, u^(k-1) = t^k / k := by
      rw [integral_pow, Nat.sub_add_cancel hk, zero_pow (by omega), sub_zero]
      have : ((k-1 : ℕ):ℝ) + 1 = k := by rw [Nat.cast_sub hk]; push_cast; ring
      rw [this]
    rw [e, intervalIntegral.integral_sub J I, intervalIntegral.integral_mul_const, pt]
    unfold bet
    rw [intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo]
    have := (pow_pos ht.1 k).ne'
    have := k0.ne'
    field_simp
  have rk : r0^k ≤ t^k := pow_le_pow_left₀ r00.le r0t _
  have tk : (0:ℝ) < t^k := pow_pos ht.1 _
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have bnd : t^k/k * (v t - bet v k t) ≤ t^k/k * K := by
    rw [← total, ← split]
    refine (add_le_add low high).trans ?_
    have e : r0^k / k * (K * (1 + (Real.log t - Real.log r0)))
        + K * (t^k/(k:ℝ)^2 - r0^k * (Real.log t - Real.log r0)/k - r0^k/(k:ℝ)^2)
        = t^k/k * K - K * ((t^k - r0^k) * ((k:ℝ)-1)) / (k:ℝ)^2 := by
      have := k0.ne'
      field_simp
      ring
    rw [e]
    refine sub_le_self _ (div_nonneg (mul_nonneg K0
      (mul_nonneg (sub_nonneg.2 rk) (sub_nonneg.2 k1))) (sq_nonneg _))
  exact le_of_mul_le_mul_left bnd (div_pos tk k0)

/-- (J) implies (K). -/
lemma condK_of_cond (hv : JC v a) (C : Cond v a kap) (hk : 1 ≤ k) : CondK v k := by
  intro s hs t ht st
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  have sub : uIcc s t ⊆ Ioo (0:ℝ) 1 := by
    rw [uIcc_of_le st]; exact fun u hu => ⟨hs.1.trans_le hu.1, hu.2.trans_lt ht.2⟩
  have vm : MonotoneOn v (uIcc s t) := hv.mono.monotoneOn.mono sub
  have dI := vm.intervalIntegrable_deriv
  have D := vm.intervalIntegral_deriv_mem_uIcc
  have vst : v s ≤ v t := hv.mono.monotoneOn hs ht st
  rw [uIcc_of_le (sub_nonneg.2 vst)] at D
  have ftc := hv.bet_ftc hk hs.1 st ht.2.le
  have le : (∫ u in s..t, JC.gg' v k u) ≤ ∫ u in s..t, (k:ℝ) * deriv v u := by
    refine intervalIntegral.integral_mono_ae_restrict st (hv.gg_ii hk hs.1 st ht.2.le)
      (dI.const_mul _) ?_
    have d1 : ∀ᵐ u, u ∈ uIcc s t → DifferentiableWithinAt ℝ v (uIcc s t) u :=
      vm.ae_differentiableWithinAt_of_mem
    have ne : ∀ᵐ u : ℝ, u ≠ s ∧ u ≠ t := by
      have h1 : ∀ᵐ u : ℝ, u ≠ s := by simp [ae_iff, measure_singleton]
      have h3 : ∀ᵐ u : ℝ, u ≠ t := by simp [ae_iff, measure_singleton]
      filter_upwards [h1, h3] with u p q
      exact ⟨p, q⟩
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae d1,
      ae_restrict_of_ae ne] with u uI du une
    have uo : u ∈ Ioo s t := ⟨lt_of_le_of_ne uI.1 une.1.symm, lt_of_le_of_ne uI.2 une.2⟩
    have u01 : u ∈ Ioo (0:ℝ) 1 := ⟨hs.1.trans uo.1, uo.2.trans ht.2⟩
    have uu : u ∈ uIcc s t := by rw [uIcc_of_le st]; exact uI
    have nb : uIcc s t ∈ 𝓝 u := by rw [uIcc_of_le st]; exact Icc_mem_nhds uo.1 uo.2
    have HD : HasDerivAt v (deriv v u) u := ((du uu).differentiableAt nb).hasDerivAt
    have s1 : Tendsto (slope v u) (𝓝[>] u) (𝓝 (deriv v u)) :=
      (hasDerivWithinAt_iff_tendsto_slope' (by simp)).1 HD.hasDerivWithinAt
    have s2 : Tendsto (slope Real.log u) (𝓝[>] u) (𝓝 u⁻¹) :=
      (hasDerivWithinAt_iff_tendsto_slope' (by simp)).1
        (Real.hasDerivAt_log u01.1.ne').hasDerivWithinAt
    have low : kap u * u⁻¹ ≤ deriv v u := by
      refine le_of_tendsto_of_tendsto (tendsto_const_nhds.mul s2) s1 ?_
      filter_upwards [Ioo_mem_nhdsGT u01.2] with w hw
      have wI : w ∈ Ioo (0:ℝ) 1 := ⟨u01.1.trans hw.1, hw.2⟩
      have l := C.lower u u01 w wI hw.1.le
      rw [slope_def_field, slope_def_field, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right l (sub_nonneg.2 hw.1.le)
    have b := sub_bet_le hv C hk u01
    unfold JC.gg'
    rw [div_mul_eq_mul_div, div_le_iff₀ u01.1]
    have := mul_le_mul_of_nonneg_left (b.trans ((div_le_iff₀ u01.1).1
      (show kap u / u ≤ deriv v u by rwa [div_eq_mul_inv]))) k0.le
    exact this.trans_eq (by ring)
  rw [ftc, intervalIntegral.integral_const_mul] at le
  have := le.trans (mul_le_mul_of_nonneg_left D.2 k0.le)
  have h1 : (bet v k t - bet v k s)/k ≤ v t - v s := (div_le_iff₀ k0).2 (this.trans_eq (by ring))
  rw [sub_div] at h1
  show v s - bet v k s / k ≤ v t - bet v k t / k
  linarith

end B77D
end
end CorK


section ChainCor
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace B77D
open B73 B77

/-- Ratio laws (`(v - a)/t` nondecreasing) satisfy (J) with `kap = v - a`. -/
lemma JC_of_ratio {a : ℝ} {v : ℝ → ℝ} (ha : 0 ≤ a) (hv : Value (fun t => v t - a))
    (rc : ∀ t ∈ Ioo (0:ℝ) 1, ContinuousWithinAt v (Ici t) t) : JCc v a := by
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
    (cv : ConvexOn ℝ (Iio 0) (fun x => v (Real.exp x))) : JCc v a := by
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
lemma JC_power {c : ℝ} (hc : 0 < c) : JCc (fun t => t ^ c) 0 := by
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

/-- The log-derivative condition as a corollary of (K). -/
theorem theorem_J (hk : 1 ≤ k) {a : ℝ} {v : ℝ → ℝ} (hv : JCc v a) (h : G.NSR σ ρ v) :
    ∀ i, ∀ᵐ ω ∂(μ σ ρ k), G.play.b i ω = bet v k (ω.2 i).1 := by
  obtain ⟨kap, C⟩ := hv.cond
  exact theorem_D G σ ρ hk hv.toJC (condK_of_cond hv.toJC C hk) h

theorem logconcave_nsr (hk : 1 ≤ k) {a : ℝ} {v : ℝ → ℝ} (ha : 0 ≤ a) (meas : Measurable v)
    (mono : StrictMonoOn v (Ioo 0 1)) (lim : Tendsto v (𝓝[>] 0) (𝓝 a))
    (int : IntegrableOn v (Ioo 0 1))
    (cv : ConvexOn ℝ (Iio 0) (fun x => v (Real.exp x))) (h : G.NSR σ ρ v) :
    ∀ i, ∀ᵐ ω ∂(μ σ ρ k), G.play.b i ω = bet v k (ω.2 i).1 :=
  theorem_J G σ ρ hk (JC_of_logconcave ha meas mono lim int cv) h

theorem power_nsr (hk : 1 ≤ k) {c : ℝ} (hc : 0 < c) (h : G.NSR σ ρ (fun t => t ^ c)) :
    ∀ i, ∀ᵐ ω ∂(μ σ ρ k), G.play.b i ω = bet (fun t => t ^ c) k (ω.2 i).1 :=
  theorem_J G σ ρ hk (JC_power hc) h

theorem ratio_nsr (hk : 1 ≤ k) {a : ℝ} {v : ℝ → ℝ} (ha : 0 ≤ a) (hv : Value (fun t => v t - a))
    (rc : ∀ t ∈ Ioo (0:ℝ) 1, ContinuousWithinAt v (Ici t) t) (h : G.NSR σ ρ v) :
    ∀ i, ∀ᵐ ω ∂(μ σ ρ k), G.play.b i ω = bet v k (ω.2 i).1 :=
  theorem_J G σ ρ hk (JC_of_ratio ha hv rc) h

end B77D
end
end ChainCor

section OB
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace B77D
open B73 B77

variable {k : ℕ} {S R : Type*} [MeasurableSpace S] [MeasurableSpace R]
  (σ : Measure S) (ρ : Measure R) [IsProbabilityMeasure σ] [IsProbabilityMeasure ρ]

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

end B77D
end
end OB



section ChainNV
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace B77D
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

end B77D
end
end ChainNV

#print axioms B77D.theorem_D
#print axioms B77D.theorem_J
#print axioms B77D.condK_of_cond
#print axioms B77D.logconcave_nsr
#print axioms B77D.power_nsr
#print axioms B77D.ratio_nsr
#print axioms B77D.usual_NSR
#print axioms B77D.chain
#check @B77D.theorem_D
#check @B77D.usual_NSR
