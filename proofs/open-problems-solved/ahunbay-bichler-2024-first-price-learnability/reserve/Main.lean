import Mathlib

/-! # Theorem R: no-regret common-signal play in a first-price auction with a reserve price

The final statements are at the end, namespace `B73R`: `reserve_bids`, `reserve_bids_of_deviations`,
so that values may vanish on an initial interval; the reserve case reduces to it.


`k+1` bidders (`k ≥ 1`).  Outcome `ω = (s, x)`: `s` the common signal, `x i = (type, own randomness)`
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
  nonneg : ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ v t
  ratio : MonotoneOn (fun t => v t / t) (Ioo 0 1)
  int : IntegrableOn v (Ioo 0 1)
  nontriv : ∃ t ∈ Ioo (0:ℝ) 1, 0 < v t

/-- `t0 = sup {t : v t = 0}` (0 if there is no such type). -/
noncomputable def t0 (v : ℝ → ℝ) : ℝ := sSup (insert 0 {t | t ∈ Ioo (0:ℝ) 1 ∧ v t = 0})

noncomputable def beta (v : ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  k / t^k * ∫ r in Ioo 0 t, r^(k-1) * v r

/-- `beta'`. -/
noncomputable def gg (v : ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ := k / t * (v t - beta v k t)

namespace Value
variable {v : ℝ → ℝ} (hv : Value v)
include hv

lemma mono : MonotoneOn v (Ioo 0 1) := by
  intro a ha b hb hab
  have h := hv.ratio ha hb hab
  simp only at h
  have h1 : v a / a * b ≤ v b := (le_div_iff₀ hb.1).1 h
  refine le_trans ?_ h1
  have := div_nonneg (hv.nonneg a ha) ha.1.le
  calc v a = v a / a * a := by rw [div_mul_cancel₀ _ ha.1.ne']
    _ ≤ v a / a * b := mul_le_mul_of_nonneg_left hab this

lemma t0_bdd : BddAbove (insert 0 {t | t ∈ Ioo (0:ℝ) 1 ∧ v t = 0}) :=
  BddAbove.insert 0 ⟨1, fun _ h => h.1.2.le⟩

lemma t0_nonneg : 0 ≤ t0 v := le_csSup hv.t0_bdd (mem_insert _ _)

lemma t0_lt_one : t0 v < 1 := by
  obtain ⟨c, hc, hvc⟩ := hv.nontriv
  refine lt_of_le_of_lt (csSup_le (insert_nonempty _ _) ?_) hc.2
  rintro x (rfl | ⟨hx, hvx⟩)
  · exact hc.1.le
  · refine le_of_not_gt fun h => ?_
    have := hv.mono hc hx h.le
    linarith

lemma pos_above {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (h : t0 v < t) : 0 < v t := by
  refine lt_of_le_of_ne (hv.nonneg t ht) fun e => ?_
  exact absurd (le_csSup hv.t0_bdd (mem_insert_of_mem _ ⟨ht, e.symm⟩)) (not_le.2 h)

lemma zero_below {t : ℝ} (ht : 0 < t) (h : t < t0 v) : v t = 0 := by
  obtain ⟨x, hx, htx⟩ := exists_lt_of_lt_csSup (insert_nonempty _ _) h
  rcases hx with rfl | ⟨hx, hvx⟩
  · exact absurd htx (not_lt.2 ht.le)
  have htI : t ∈ Ioo (0:ℝ) 1 := ⟨ht, htx.trans hx.2⟩
  exact le_antisymm (hvx ▸ hv.mono htI hx htx.le) (hv.nonneg t htI)

lemma strict : StrictMonoOn v (Ioo (t0 v) 1) := by
  intro a ha b hb hab
  have haI : a ∈ Ioo (0:ℝ) 1 := ⟨hv.t0_nonneg.trans_lt ha.1, ha.2⟩
  have hbI : b ∈ Ioo (0:ℝ) 1 := ⟨hv.t0_nonneg.trans_lt hb.1, hb.2⟩
  have h := hv.ratio haI hbI hab.le
  simp only at h
  have h1 : v a / a * b ≤ v b := (le_div_iff₀ hbI.1).1 h
  refine lt_of_lt_of_le ?_ h1
  have := div_pos (hv.pos_above haI ha.1) haI.1
  calc v a = v a / a * a := by rw [div_mul_cancel₀ _ haI.1.ne']
    _ < v a / a * b := mul_lt_mul_of_pos_left hab this

lemma divint : IntegrableOn (fun t => v t / t) (Ioo 0 1) := by
  have h12 : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hb : IntegrableOn (fun t => 2 * v (1/2) + 2 * v t) (Ioo 0 1) :=
    (integrableOn_const (by simp)).add (hv.int.const_mul 2)
  refine Integrable.mono' hb (hv.meas.div measurable_id).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall (fun t ht => ?_))
  have hvt := hv.nonneg t ht
  have hvh := hv.nonneg _ h12
  rw [Real.norm_of_nonneg (div_nonneg hvt ht.1.le)]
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
  have hvt := hv.nonneg t ht
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg ht.1.le _) hvt)]
  exact mul_le_of_le_one_left hvt (pow_le_one₀ ht.1.le ht.2.le)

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
  exact mul_nonneg (pow_nonneg hr.1.le _) (hv.nonneg r ⟨hr.1, lt_of_lt_of_le hr.2 ht1⟩)

lemma beta_le {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : beta v k t ≤ v t := by
  have htk : 0 < t^k := pow_pos ht.1 _
  have h := (hv.block hk (a := 0) (b := t) (lo := 0) (hi := v t) le_rfl ht.1.le ht.2.le
    (fun r hr => hv.nonneg r ⟨hr.1, hr.2.trans ht.2⟩)
    (fun r hr => hv.mono ⟨hr.1, hr.2.trans ht.2⟩ ht hr.2.le)).2
  rw [zero_pow (by omega : k ≠ 0), sub_zero, ← hv.beta_mul hk ht.1, mul_comm (v t)] at h
  exact le_of_mul_le_mul_left h htk

lemma beta_lt {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (h0 : t0 v < t) : beta v k t < v t := by
  have htk : 0 < t^k := pow_pos ht.1 _
  set m := (t0 v + t)/2 with hm
  have hm0t : t0 v < m := by rw [hm]; linarith
  have hm0 : 0 < m := hv.t0_nonneg.trans_lt hm0t
  have hmt : m < t := by rw [hm]; linarith
  have hmI : m ∈ Ioo (0:ℝ) 1 := ⟨hm0, hmt.trans ht.2⟩
  have h1 := (hv.block hk (a := 0) (b := m) (lo := 0) (hi := v m) le_rfl hm0.le (by
    exact hmI.2.le) (fun r hr => hv.nonneg r ⟨hr.1, hr.2.trans hmI.2⟩)
    (fun r hr => hv.mono ⟨hr.1, hr.2.trans hmI.2⟩ hmI hr.2.le)).2
  have h2 := (hv.block hk (a := m) (b := t) (lo := 0) (hi := v t) hm0.le hmt.le ht.2.le
    (fun r hr => hv.nonneg r ⟨hm0.trans hr.1, hr.2.trans ht.2⟩)
    (fun r hr => hv.mono ⟨hm0.trans hr.1, hr.2.trans ht.2⟩ ht hr.2.le)).2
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
    exact mul_lt_mul_of_pos_right (hv.strict ⟨hm0t, hmI.2⟩ ⟨h0, ht.2⟩ hmt) (pow_pos hm0 _)
  have h3 : t^k * beta v k t < t^k * v t := by
    rw [hv.beta_mul hk ht.1, hsplit, mul_add]
    have : (0:ℝ)^k = 0 := zero_pow (by omega)
    rw [this] at h1 hlt
    nlinarith
  exact lt_of_mul_lt_mul_left h3 htk.le

lemma gg_nonneg {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : 0 ≤ gg v k t :=
  mul_nonneg (div_nonneg (Nat.cast_nonneg _) ht.1.le) (sub_nonneg.2 (hv.beta_le hk ht))

lemma gg_pos {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (h0 : t0 v < t) : 0 < gg v k t := by
  have : (0:ℝ) < k := by exact_mod_cast hk
  have h1 : beta v k t < v t := hv.beta_lt hk ht h0
  have h2 : 0 < v t - beta v k t := sub_pos.2 h1
  show 0 < (k:ℝ) / t * (v t - beta v k t)
  exact mul_pos (div_pos this ht.1) h2

lemma beta_below {t : ℝ} (ht1 : t ≤ 1) (h : t ≤ t0 v) : beta v k t = 0 := by
  have : ∫ r in Ioo 0 t, r^(k-1) * v r = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun r hr => ?_
    rw [hv.zero_below hr.1 (hr.2.trans_le h), mul_zero]
  unfold beta; rw [this, mul_zero]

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
    mul_nonneg hk0.le (div_nonneg (hv.nonneg s (hsub hs)) hs.1.le)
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
    mul_nonneg (mul_nonneg hk0.le (pow_nonneg hr.1.le _)) (hv.nonneg r (hsub hr))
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
    have hvr := hv.nonneg r (hsub hr)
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

lemma beta_mono : MonotoneOn (beta v k) (Icc 0 1) := by
  intro a ha b hb hab
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h := intervalIntegral.integral_interval_sub_left (hv.gg_ii hk h0 hb) (hv.gg_ii hk h0 ha)
  rw [hv.beta_interval hk hb, hv.beta_interval hk ha] at h
  have hp : 0 ≤ ∫ x in a..b, gg v k x := by
    rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_nonneg measurableSet_Ioo fun x hx =>
      hv.gg_nonneg hk ⟨ha.1.trans_lt hx.1, hx.2.trans_le hb.2⟩
  linarith

lemma beta_strict : StrictMonoOn (beta v k) (Icc (t0 v) 1) := by
  intro a ha b hb hab
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have ha' : a ∈ Icc (0:ℝ) 1 := ⟨hv.t0_nonneg.trans ha.1, ha.2⟩
  have hb' : b ∈ Icc (0:ℝ) 1 := ⟨hv.t0_nonneg.trans hb.1, hb.2⟩
  have h := intervalIntegral.integral_interval_sub_left (hv.gg_ii hk h0 hb') (hv.gg_ii hk h0 ha')
  rw [hv.beta_interval hk hb', hv.beta_interval hk ha'] at h
  have hp := intervalIntegral.intervalIntegral_pos_of_pos_on (hv.gg_ii hk ha' hb')
    (fun x hx => hv.gg_pos hk ⟨lt_of_le_of_lt ha'.1 hx.1, lt_of_lt_of_le hx.2 hb.2⟩
      (ha.1.trans_lt hx.1)) hab
  linarith

/-- `β a < β t ↔ a < t` when `t` is above `t0`. -/
lemma beta_lt_iff {a t : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) (h0 : t0 v < t) :
    beta v k a < beta v k t ↔ a < t := by
  constructor
  · intro h
    by_contra hc
    exact absurd (hv.beta_mono hk ht ha (not_lt.1 hc)) (not_le.2 h)
  · intro h
    have hm : max a (t0 v) ∈ Icc (0:ℝ) 1 :=
      ⟨ha.1.trans (le_max_left _ _), max_le ha.2 hv.t0_lt_one.le⟩
    refine (hv.beta_mono hk ha hm (le_max_left _ _)).trans_lt ?_
    exact hv.beta_strict hk ⟨le_max_right _ _, hm.2⟩ ⟨h0.le, ht.2⟩ (max_lt h h0)

lemma beta_pos {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (h0 : t0 v < t) : 0 < beta v k t := by
  have h := (hv.beta_lt_iff hk (a := 0) ⟨le_rfl, zero_le_one⟩ ht h0).2 (hv.t0_nonneg.trans_lt h0)
  rwa [hv.beta_zero hk] at h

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
  ∀ i, ∀ᵐ t ∂τ, G.Pay σ ρ i t ≤ ENNReal.ofReal (v t) * G.W σ ρ i t ∧
    ∀ d : ℝ, 0 ≤ d → d < v t →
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
  have hvt := hv.nonneg t hI
  have hW : G.W σ ρ i t ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (G.W_le_one σ ρ i t)
  have hvW : ENNReal.ofReal (v t) * G.W σ ρ i t ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hW
  have hP : G.Pay σ ρ i t ≠ ∞ := ne_top_of_le_ne_top hvW ht.1
  have h0 := ENNReal.toReal_mono hvW ht.1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hvt] at h0
  refine ⟨hI, h0, fun d hd hdv => ?_⟩
  have h := ht.2 d hd hdv
  have h0' : 0 ≤ (v t - d) * G.H σ ρ hk i d :=
    mul_nonneg (sub_nonneg.2 hdv.le) measureReal_nonneg
  have := ENNReal.toReal_mono hvW h
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hP, ENNReal.toReal_ofReal h0',
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hvt] at this
  linarith

include hR in
lemma Pay_ae_fin (i : Fin (k+1)) : ∀ᵐ t ∂τ, G.Pay σ ρ i t ≠ ∞ := by
  filter_upwards [hR i] with t ht
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ne_top_of_le_ne_top ENNReal.one_ne_top (G.W_le_one σ ρ i t))) ht.1

end Play

/-- The law of `beta`'s layers: `∫ beta'(t) 1{m < beta t} dt = beta 1 - min m (beta 1)`. -/
lemma lower_inner {v : ℝ → ℝ} (hv : Value v) (hk : 1 ≤ k) {m : ℝ} (hm : 0 ≤ m) :
    ∫⁻ t, ({t | m < beta v k t}).indicator (fun t => ENNReal.ofReal (gg v k t)) t ∂τ
      = ENNReal.ofReal (beta v k 1 - min m (beta v k 1)) := by
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hmono := hv.beta_mono hk
  rcases lt_or_ge m (beta v k 1) with h | h
  swap
  · rw [min_eq_right h, sub_self, ENNReal.ofReal_zero]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [τ_ae_mem] with t ht
    refine indicator_of_notMem (fun hc : m < beta v k t => ?_) _
    exact absurd ((hmono ⟨ht.1.le, ht.2.le⟩ h1 ht.2.le).trans h) (not_le.2 hc)
  rw [min_eq_left h.le]
  have hiv : m ∈ Icc (beta v k 0) (beta v k 1) := by
    rw [hv.beta_zero hk]; exact ⟨hm, h.le⟩
  obtain ⟨c, hc, hcm⟩ := intermediate_value_Icc zero_le_one (hv.beta_cont hk) hiv
  set E : Set ℝ := Icc 0 1 ∩ beta v k ⁻¹' Iic m with hE
  have Ec : IsClosed E := (hv.beta_cont hk).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have cE : c ∈ E := ⟨hc, hcm.le⟩
  have bdd : BddAbove E := ⟨1, fun x hx => hx.1.2⟩
  set a := sSup E with haE
  have aE : a ∈ E := Ec.csSup_mem ⟨c, cE⟩ bdd
  have ha : a ∈ Icc (0:ℝ) 1 := aE.1
  have ham : beta v k a = m :=
    le_antisymm aE.2 (hcm ▸ hmono hc ha (le_csSup bdd cE))
  have ha1 : a < 1 := by
    refine lt_of_le_of_ne ha.2 (fun e => ?_)
    rw [e] at ham; exact h.ne' ham
  have hset : ∀ᵐ t ∂τ, ({t | m < beta v k t}).indicator (fun t => ENNReal.ofReal (gg v k t)) t
      = (Ioi a).indicator (fun t => ENNReal.ofReal (gg v k t)) t := by
    filter_upwards [τ_ae_mem] with t ht
    have tI : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    have hiff : m < beta v k t ↔ a < t := by
      constructor
      · intro h
        by_contra hc
        exact absurd ((hmono tI ha (not_lt.1 hc)).trans ham.le) (not_le.2 h)
      · intro h
        by_contra hc
        exact absurd (le_csSup bdd (show t ∈ E from ⟨tI, not_lt.1 hc⟩)) (not_le.2 h)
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
      hv.gg_nonneg hk ⟨lt_of_le_of_lt ha.1 ht.1, ht.2⟩))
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
    have h0 : 0 ≤ v t / t := div_nonneg (hv.nonneg t ht) ht.1.le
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
    exact mul_le_of_le_one_right (hv.nonneg t ht.1) (hW1 i t)
  set Ar : Fin (k+1) → ℝ := fun i => ∫ t, v t / t * Wr i t ∂τ with hAr
  set Cr : Fin (k+1) → ℝ := fun i => ∫ t, Pr i t / t ∂τ with hCr
  have hA0 : ∀ i, 0 ≤ Ar i := fun i => integral_nonneg_of_ae (by
    filter_upwards [τ_ae_mem] with t ht
    exact mul_nonneg (div_nonneg (hv.nonneg t ht) ht.1.le) ENNReal.toReal_nonneg)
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
      exact mul_nonneg (div_nonneg (hv.nonneg t ht) ht.1.le) ENNReal.toReal_nonneg)]
    refine lintegral_congr_ae ?_
    filter_upwards [τ_ae_mem] with t ht
    rw [ENNReal.ofReal_mul (div_nonneg (hv.nonneg t ht) ht.1.le), hWr]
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
    filter_upwards [τ_ae_mem, G.Pay_ae_fin σ ρ hk hR i] with t ht hf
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
      mul_nonneg (G.hq0 i ω) (div_nonneg (hv.nonneg _ (h i)) (h i).1.le)
    have n2 : ∀ i, 0 ≤ G.q i ω * G.b i ω / (ω.2 i).1 := fun i =>
      div_nonneg (mul_nonneg (G.hq0 i ω) (G.b0 i ω)) (h i).1.le
    have nV : 0 ≤ v (T ω.2) / T ω.2 := div_nonneg (hv.nonneg _ hTI) hT0.le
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
      exact mul_nonneg (by positivity) (mul_nonneg (pow_nonneg ht.1.le _) (hv.nonneg t ht)))]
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
    exact mul_nonneg (hv.gg_nonneg hk ht) measureReal_nonneg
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
        have := hv.gg_nonneg hk ht; unfold gg at this; exact this),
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
    have h : (v t - beta v k t) * G.H σ ρ hk i (beta v k t)
        ≤ v t * Wr i t - Pr i t := by
      rcases (hv.beta_le hk hI).lt_or_eq with hlt | he
      · exact ht.2.2 _ hβ0 hlt
      · rw [he, sub_self, zero_mul]; exact sub_nonneg.2 ht.2.1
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
      mul_nonneg (G.hq0 i ω) (div_nonneg (hv.nonneg _ (h i)) (h i).1.le)
    have n2 : ∀ i, 0 ≤ G.q i ω * G.b i ω / (ω.2 i).1 := fun i =>
      div_nonneg (mul_nonneg (G.hq0 i ω) (G.b0 i ω)) (h i).1.le
    have nV : 0 ≤ v (T ω.2) / T ω.2 := div_nonneg (hv.nonneg _ hTI) hT0.le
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
    (hout : ∀ i, ∀ᵐ t ∂τ, G.Pay σ ρ i t ≤ ENNReal.ofReal (v t) * G.W σ ρ i t)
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
  filter_upwards [hq, h i 0 le_rfl, hout i] with t ht h0 hu
  refine ⟨hu, fun d hd hdv => ?_⟩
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
    ∃ G : Play k S R, (∀ i y, G.B i y = usualB v k y) ∧
      G.q = evenTie (fun _ => usualB v k) ∧ G.NoRegret σ ρ hk v := by
  have hbc : Continuous (fun x : ℝ => beta v k (max 0 (min x 1))) :=
    (hv.beta_cont hk).comp_continuous (by fun_prop)
      (fun x => ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩)
  have hm : Measurable (usualB v k : S × (ℝ × R) → ℝ) :=
    hbc.measurable.comp (measurable_fst.comp measurable_snd)
  have h0 : ∀ y : S × (ℝ × R), 0 ≤ usualB v k y := fun y =>
    hv.beta_nonneg hk (le_max_left _ _) (max_le zero_le_one (min_le_right _ _))
  set G : Play k S R := mkPlay (fun _ => usualB v k) (fun _ => hm) (fun _ => h0) with hG
  refine ⟨G, fun _ _ => rfl, rfl, fun i => ?_⟩
  filter_upwards [τ_ae_mem, (show ∀ᵐ x ∂τ, x ≠ t0 v from by
    unfold τ; exact ae_restrict_of_ae (Measure.ae_ne volume _))] with t ht htn
  have hmono := hv.beta_mono hk
  have tI : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  have hcl : ∀ x ∈ Ioo (0:ℝ) 1, max 0 (min x 1) = x := fun x hx => by
    rw [min_eq_left hx.2.le, max_eq_right hx.1.le]
  have hbI : ∀ (j : Fin (k+1)) (ω : S × (Fin (k+1) → ℝ × R)), (ω.2 j).1 ∈ Ioo (0:ℝ) 1 →
      G.b j ω = beta v k (ω.2 j).1 := fun j ω h => by
    show beta v k (max 0 (min (ω.2 j).1 1)) = _
    rw [hcl _ h]
  have hb0 : 0 ≤ beta v k t := hv.beta_nonneg hk ht.1.le ht.2.le
  -- winner and payment
  have key0 : t0 v < t → G.W σ ρ i t = ENNReal.ofReal (t^k) ∧
      G.Pay σ ρ i t = ENNReal.ofReal (beta v k t * t^k) := by
    intro h0t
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
          exact absurd h1 (not_le.2 ((hv.beta_lt_iff hk (hjI j) tI h0t).2 hlt))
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
        exact absurd h1 (not_le.2 ((hv.beta_lt_iff hk tI (hjI j) (h0t.trans hjt)).2 hjt))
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
    refine ⟨hW, ?_⟩
    have : G.Pay σ ρ i t = ENNReal.ofReal (beta v k t) * G.W σ ρ i t := by
      rw [Play.Pay, Play.W, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr_ae ?_
      filter_upwards [hwin] with ω h
      rw [h.2, mul_comm, ENNReal.ofReal_mul hb0]
    rw [this, hW, ENNReal.ofReal_mul hb0]
  -- types below `t0` pay nothing
  have pay0 : t < t0 v → G.Pay σ ρ i t = 0 := by
    intro h
    have hbt : beta v k t = 0 := hv.beta_below hk ht.2.le h.le
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards with ω
    have : G.b i (upd i t ω) = 0 := by
      have hs : ((upd i t ω).2 i).1 = t := by simp [upd]
      rw [hbI i _ (by rw [hs]; exact ht), hs, hbt]
    simp [this]
  have hvt := hv.nonneg t ht
  have hu : G.Pay σ ρ i t ≤ ENNReal.ofReal (v t) * G.W σ ρ i t := by
    rcases lt_or_gt_of_ne htn with h | h
    · rw [pay0 h]; exact zero_le
    · obtain ⟨hW, hP⟩ := key0 h
      rw [hW, hP, ← ENNReal.ofReal_mul hvt]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (hv.beta_le hk ht) (pow_nonneg ht.1.le _))
  refine ⟨hu, fun d hd hdv => ?_⟩
  have h0t : t0 v < t := by
    refine (lt_or_gt_of_ne htn).resolve_left fun h => ?_
    rw [hv.zero_below ht.1 h] at hdv; linarith
  obtain ⟨hW, hP⟩ := key0 h0t
  -- a cut-off r for the deviation d
  obtain ⟨r, hr0, hr1, hrd, hHr⟩ : ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ beta v k r ≤ d ∧
      G.H σ ρ hk i d ≤ r^k := by
    rcases lt_or_ge d (beta v k 1) with h | h
    swap
    · refine ⟨1, zero_le_one, le_rfl, h, ?_⟩
      rw [one_pow]; exact measureReal_le_one
    have hiv : d ∈ Icc (beta v k 0) (beta v k 1) := by rw [hv.beta_zero hk]; exact ⟨hd, h.le⟩
    obtain ⟨c, hc, hcd⟩ := intermediate_value_Icc zero_le_one (hv.beta_cont hk) hiv
    set E : Set ℝ := Icc 0 1 ∩ beta v k ⁻¹' Iic d with hE
    have Ec : IsClosed E :=
      (hv.beta_cont hk).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have bdd : BddAbove E := ⟨1, fun x hx => hx.1.2⟩
    have rE : sSup E ∈ E := Ec.csSup_mem ⟨c, hc, hcd.le⟩ bdd
    set r := sSup E with hrE
    refine ⟨r, rE.1.1, rE.1.2, rE.2, ?_⟩
    have hle : μ σ ρ k {ω | G.M hk i ω < d}
        ≤ μ σ ρ k {ω | ∀ j ∈ Finset.univ.erase i, (ω.2 j).1 ≤ r} := by
      refine measure_mono_ae ?_
      filter_upwards [types_ae_μ σ ρ] with ω hty
      intro (hM : G.M hk i ω < d)
      show ∀ j ∈ Finset.univ.erase i, (ω.2 j).1 ≤ r
      intro j hj
      have h1 : G.b j ω < d := lt_of_le_of_lt (Finset.le_sup' (fun j => G.b j ω) hj) hM
      rw [hbI j ω (hty j)] at h1
      exact le_csSup bdd ⟨⟨(hty j).1.le, (hty j).2.le⟩, h1.le⟩
    rw [others_le σ ρ i rE.1.1 rE.1.2] at hle
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rwa [ENNReal.toReal_ofReal (pow_nonneg rE.1.1 _)] at this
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
          (fun s hs => hv.nonneg s ⟨lt_of_le_of_lt hr0 hs.1, hs.2.trans ht.2⟩)
          (fun s hs => hv.mono ⟨lt_of_le_of_lt hr0 hs.1, hs.2.trans ht.2⟩ ht hs.2.le)).2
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
            (hv.mono ht ⟨ht.1.trans hs.1, lt_of_lt_of_le hs.2 hr1⟩ hs.1.le)
            (pow_nonneg (ht.1.trans hs.1).le _)) (Nat.cast_nonneg _)
        have := hsplit t r ht.1.le h hr1
        rw [this, mul_add] at er
        nlinarith
    nlinarith
  have hH0 : 0 ≤ G.H σ ρ hk i d := measureReal_nonneg
  rw [hP, hW, ← ENNReal.ofReal_add (mul_nonneg (by linarith) hH0)
    (mul_nonneg hb0 (pow_nonneg ht.1.le _)), ← ENNReal.ofReal_mul hvt]
  exact ENNReal.ofReal_le_ofReal key

/-- The uniform law is admissible. -/
lemma value_uniform : Value (fun t : ℝ => t) where
  meas := measurable_id
  nonneg t ht := ht.1.le
  ratio a ha b hb _ := by simp only; rw [div_self ha.1.ne', div_self hb.1.ne']
  int := (continuous_id.integrableOn_Icc (a := (0:ℝ)) (b := 1)).mono_set Ioo_subset_Icc_self
  nontriv := ⟨1/2, ⟨by norm_num, by norm_num⟩, by norm_num⟩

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
  · have hu : ∀ t, G.Pay (Measure.dirac ()) (Measure.dirac ()) i t
        ≤ ENNReal.ofReal 1 * G.W (Measure.dirac ()) (Measure.dirac ()) i t := by
      intro t
      rw [ENNReal.ofReal_one, one_mul]
      refine lintegral_mono (fun ω => ?_)
      refine ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (G.hq0 i _) ?_)
      show (if i = 2 then (0:ℝ) else 1) ≤ 1
      split <;> norm_num
    refine Eventually.of_forall (fun t => ⟨hu t, fun d hd hd1 => ?_⟩)
    have hH : G.H (Measure.dirac ()) (Measure.dirac ()) one_le_two i d = 0 := by
      have : {ω : Unit × (Fin (2+1) → ℝ × Unit) | G.M one_le_two i ω < d} = ∅ := by
        ext ω; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_lt, hM]
        exact hd1.le
      rw [Play.H, this, measureReal_empty]
    rw [hH, mul_zero, ENNReal.ofReal_zero, zero_add]
    exact hu t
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

/-! Only change: `beta k v` renamed to `beta v k`; its copy of the definitions is dropped. -/
section Second
set_option linter.all false
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace B73b

/-! ## The quantile function and the equilibrium bid -/

/-- Hypotheses on the quantile function `v` of the value law. Jumps are allowed. -/
structure Quantile (a0 : ℝ) (v : ℝ → ℝ) : Prop where
  floor0 : 0 ≤ a0
  floor1 : a0 < 1
  nonneg : ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ v t
  pos : ∀ t ∈ Ioo a0 1, 0 < v t
  ratio : MonotoneOn (fun t => v t / t) (Ioo 0 1)
  int : IntegrableOn v (Ioo 0 1)

/-- The usual equilibrium bid `β(t) = t^{-(N-1)} ∫_0^t (N-1) s^{N-2} v(s) ds`. -/
def beta (N : ℕ) (v : ℝ → ℝ) (t : ℝ) : ℝ :=
  (t ^ (N-1))⁻¹ * ∫ s in (0:ℝ)..t, ((N:ℝ)-1) * s ^ (N-2) * v s

variable {N : ℕ} {v : ℝ → ℝ} {a0 : ℝ} (hN : 2 ≤ N) (hv : Quantile a0 v)

include hv in
lemma sub01 : Ioo a0 1 ⊆ Ioo (0:ℝ) 1 := Ioo_subset_Ioo hv.floor0 le_rfl

include hv in
lemma v_mono : MonotoneOn v (Ioo 0 1) := by
  intro s hs t ht hst
  have h1 : v s / s * t ≤ v t := (le_div_iff₀ ht.1).1 (hv.ratio hs ht hst)
  refine le_trans ?_ h1
  have h2 : 0 ≤ v s / s := div_nonneg (hv.nonneg s hs) hs.1.le
  calc v s = v s / s * s := by rw [div_mul_cancel₀ _ hs.1.ne']
    _ ≤ v s / s * t := mul_le_mul_of_nonneg_left hst h2

include hv in
lemma v_strict : StrictMonoOn v (Ioo a0 1) := by
  intro s hs t ht hst
  have hs' := sub01 hv hs
  have ht' := sub01 hv ht
  have h1 : v s / s * t ≤ v t := (le_div_iff₀ ht'.1).1 (hv.ratio hs' ht' hst.le)
  refine lt_of_lt_of_le ?_ h1
  have h2 : 0 < v s / s := div_pos (hv.pos s hs) hs'.1
  calc v s = v s / s * s := by rw [div_mul_cancel₀ _ hs'.1.ne']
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
lemma beta_le_v {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : beta N v t ≤ v t := by
  have h := sub_beta hN hv ht
  have hNr : (2:ℝ) ≤ N := by exact_mod_cast hN
  have := div_nonneg (hv.nonneg t ht) (show (0:ℝ) ≤ N by linarith)
  linarith

include hN hv in
lemma beta_lt {t : ℝ} (ht' : t ∈ Ioo a0 1) : beta N v t < v t := by
  have ht := sub01 hv ht'
  have h := sub_beta hN hv ht
  have hNr : (2:ℝ) ≤ N := by exact_mod_cast hN
  have := div_pos (hv.pos t ht') (show (0:ℝ) < N by linarith)
  linarith

include hN hv in
lemma beta_nonneg {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : 0 ≤ beta N v t := by
  refine mul_nonneg (inv_nonneg.2 (pow_nonneg ht.1.le _)) ?_
  refine intervalIntegral.integral_nonneg_of_ae_restrict ht.1.le ?_
  rw [Filter.EventuallyLE, ← Measure.restrict_congr_set Ioo_ae_eq_Icc,
    ae_restrict_iff' measurableSet_Ioo]
  exact ae_of_all _ fun s hs =>
    mul_nonneg (w_nonneg hN hs.1.le) (hv.nonneg s ⟨hs.1, hs.2.trans ht.2⟩)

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
      (sub_le_sub_right (v_mono hv hs (hr r h) h.1.le) _)
      (w_nonneg hN (hr r h).1.le)
  · refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 htp.le)
    refine intervalIntegral.integral_mono_on_of_le_Ioo hst.le hi (hc _) fun r h => ?_
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub_right (v_mono hv (hr r h) ht h.2.le) _)
      (w_nonneg hN (hr r h).1.le)

include hN hv in
lemma beta_strict : StrictMonoOn (beta N v) (Ioo a0 1) := by
  intro s hs' t ht' hst
  have hs := sub01 hv hs'
  have ht := sub01 hv ht'
  have h := (beta_bounds hN hv hs ht hst).1
  have htp : (0:ℝ) < t ^ (N-1) := pow_pos ht.1 _
  have h1 : 0 < (t ^ (N-1) - s ^ (N-1)) / t ^ (N-1) :=
    div_pos (sub_pos.2 (pow_lt_pow_left₀ hst hs.1.le (by omega))) htp
  have := mul_pos h1 (sub_pos.2 (beta_lt hN hv hs'))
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
  have hvb := hv.nonneg b hbI
  rcases hst.eq_or_lt with rfl | hlt
  · simp
  have h := (beta_bounds hN hv hs ht hlt).2
  have h1 : v t - beta N v s ≤ v b := by
    have := v_mono hv ht hbI htb
    linarith [beta_nonneg hN hv hs]
  have h2 : 0 ≤ v t - beta N v s := by
    have := v_mono hv hs ht hst
    linarith [beta_le_v hN hv hs]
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
    · filter_upwards [hmem] with t ht using hv.nonneg t ⟨ht.1, ht.2.trans hh.2⟩
    · filter_upwards [hmem] with t ht
      exact (div_le_iff₀ ht.1).1 (hv.ratio ⟨ht.1, ht.2.trans hh.2⟩ hh ht.2.le)
  refine ⟨h1, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_⟩
  · filter_upwards [hmem] with t ht using beta_nonneg hN hv ⟨ht.1, ht.2.trans hh.2⟩
  · filter_upwards [hmem] with t ht using beta_le_v hN hv ⟨ht.1, ht.2.trans hh.2⟩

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
  have hc : D.Countable := (v_mono hv).countable_not_continuousWithinAt
  obtain ⟨x, hxD, hx⟩ := (hc.dense_compl ℝ).exists_between hab
  have hxI : x ∈ Ioo (0:ℝ) 1 := ⟨ha.trans_lt hx.1, hx.2.trans_le hb⟩
  refine ⟨x, hx, ?_⟩
  have : ContinuousWithinAt v (Ioo 0 1) x := by
    by_contra h
    exact hxD ⟨hxI, h⟩
  exact this.continuousAt (Ioo_mem_nhds hxI.1 hxI.2)

include hN hv hG in
/-- `G` is locally Lipschitz. -/
lemma G_lip {a b s t : ℝ} (hfa : a0 < a) (hb : b < 1) (has : a < s) (hst : s < t) (htb : t < b) :
    G t - G s ≤ (N:ℝ) * ((N:ℝ)-1) * v b / (a * v a) * (t - s) := by
  have hNr : (2:ℝ) ≤ N := by exact_mod_cast hN
  have ha : 0 < a := hv.floor0.trans_lt hfa
  have haI : a ∈ Ioo (0:ℝ) 1 := ⟨ha, has.trans (hst.trans (htb.trans hb))⟩
  have hbI : b ∈ Ioo (0:ℝ) 1 := ⟨haI.1.trans (has.trans (hst.trans htb)), hb⟩
  have hva := hv.pos a ⟨hfa, haI.2⟩
  have hvb := hv.nonneg b hbI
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
      (div_le_div_of_nonneg_right (v_mono hv haI hx hax.le) (by linarith))
      (sub_beta hN hv hx)
    have h2 := beta_lip hN hv ha hb hax.le hxy.le hyb.le
    have h3 : 0 ≤ G y - G x := sub_nonneg.2 (hG.mono hx hy hxy.le)
    have h4 : 0 ≤ beta N v y - beta N v x :=
      sub_nonneg.2 ((beta_strict hN hv).monotoneOn ⟨hfa.trans hax, hx.2⟩
        ⟨(hfa.trans hax).trans hxy, hy.2⟩ hxy.le)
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
lemma G_deriv {t D : ℝ} (ht' : t ∈ Ioo a0 1) (ct : ContinuousAt v t) (hD : HasDerivAt G D t) :
    D = ((N:ℝ)-1) * G t / t := by
  have ht := sub01 hv ht'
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
  have hm : 0 < v t - beta N v t := sub_pos.2 (beta_lt hN hv ht')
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
theorem G_power : ∃ C : ℝ, C ∈ Icc (0:ℝ) 1 ∧ ∀ t ∈ Ioo a0 1, G t = C * t ^ (N-1) := by
  set F := fun t : ℝ => G t * (t ^ (N-1))⁻¹ with hF
  have const : ∀ s t, s ∈ Ioo a0 1 → t ∈ Ioo a0 1 → s < t → F s = F t := by
    intro s t hs' ht' hst
    have hs := sub01 hv hs'
    have ht := sub01 hv ht'
    obtain ⟨a, hfa, has⟩ := exists_between hs'.1
    have ha0 : 0 < a := hv.floor0.trans_lt hfa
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
      div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (hv.nonneg b hbI))
        (mul_nonneg ha0.le (hv.nonneg a haI))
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
      · have := G_lip hN hv hG hfa hb1 hy'.1 h hx'.2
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
        have hc := (v_mono hv).countable_not_continuousWithinAt
        filter_upwards [hc.ae_notMem volume] with x hx hxI
        have : ContinuousWithinAt v (Ioo 0 1) x := by
          by_contra h
          exact hx ⟨hxI, h⟩
        exact this.continuousAt (Ioo_mem_nhds hxI.1 hxI.2)
      filter_upwards [h2, h3] with x gx cx hx
      have hxu : x ∈ uIcc s t := uIoc_subset_uIcc hx
      have hx1 := hsub1 hxu
      have hG' := (gx hxu).hasDerivAt
      have e := G_deriv hN hv hG (hsub.trans (Ioo_subset_Ioo hfa.le hb1.le) hxu) (cx hx1) hG'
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
  set m := (a0 + 1) / 2 with hm
  have hf1 := hv.floor1
  have h12 : m ∈ Ioo a0 1 := ⟨by rw [hm]; linarith, by rw [hm]; linarith⟩
  have h12' := sub01 hv h12
  set C := F m with hC
  have hall : ∀ t ∈ Ioo a0 1, G t = C * t ^ (N-1) := by
    intro t ht'
    have ht := sub01 hv ht'
    have : F t = C := by
      rcases lt_trichotomy t m with h | h | h
      · exact const _ _ ht' h12 h
      · rw [h]
      · exact (const _ _ h12 ht' h).symm
    rw [← this, hF]
    simp only
    rw [mul_assoc, inv_mul_cancel₀ (pow_pos ht.1 _).ne', mul_one]
  refine ⟨C, ⟨mul_nonneg (hG.range _ h12').1 (inv_nonneg.2 (pow_nonneg h12'.1.le _)), ?_⟩, hall⟩
  have h1 : Tendsto (fun t : ℝ => C * t ^ (N-1)) (𝓝[<] 1) (𝓝 C) := by
    have : Tendsto (fun t : ℝ => C * t ^ (N-1)) (𝓝 1) (𝓝 (C * 1 ^ (N-1))) :=
      (by fun_prop : Continuous fun t : ℝ => C * t ^ (N-1)).tendsto 1
    rw [one_pow, mul_one] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto h1 ?_
  filter_upwards [Ioo_mem_nhdsLT h12.2] with t ht
  have htI : t ∈ Ioo a0 1 := ⟨h12.1.trans ht.1, ht.2⟩
  rw [← hall t htI]
  exact (hG.range t (sub01 hv htI)).2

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
  values : Value v
  noRegret : G.NoRegret σ ρ hk v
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
  have hv := h.values
  have hIcc : ∀ {t : ℝ}, t ∈ Ioo (0:ℝ) 1 → t ∈ Icc (0:ℝ) 1 := fun ht => ⟨ht.1.le, ht.2.le⟩
  have hm : MonotoneOn (beta v k) (Ioo 0 1) := (hv.beta_mono hk).mono Ioo_subset_Icc_self
  have hc : ContinuousOn (beta v k) (Ioo 0 1) := (hv.beta_cont hk).mono Ioo_subset_Icc_self
  have hb0 : ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ beta v k t := fun t ht => hv.beta_nonneg hk ht.1.le ht.2.le
  refine ⟨fun a ha b hb' hab => H_mono G σ ρ hk i (hm ha hb' hab), ?_, ?_, ?_⟩
  · intro t ht
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · obtain ⟨d, hd, had⟩ := H_left G σ ρ hk i ha
      have := ((hc.continuousAt (Ioo_mem_nhds ht.1 ht.2)).eventually_const_lt hd)
      filter_upwards [this.filter_mono nhdsWithin_le_nhds] with x hx
      exact had.trans_le (H_mono G σ ρ hk i hx.le)
    · filter_upwards [self_mem_nhdsWithin,
        (eventually_gt_nhds ht.1).filter_mono nhdsWithin_le_nhds] with x hx hx0
      exact (H_mono G σ ρ hk i (hm ⟨hx0, (show x ≤ t from hx).trans_lt ht.2⟩ ht
        hx)).trans_lt ha
  · exact fun t _ => ⟨measureReal_nonneg, measureReal_le_one⟩
  · have good : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ioo (0:ℝ) 1 →
        (G.Pay σ ρ i t ≤ ENNReal.ofReal (v t) * G.W σ ρ i t ∧ ∀ d, 0 ≤ d → d < v t →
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
    obtain ⟨⟨_, nrs⟩, as⟩ := g1 hs
    obtain ⟨⟨_, nrt⟩, at'⟩ := g2 ht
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
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (h.values.nonneg x hx)] at this
      linarith
    have hst := hm hs ht hlt.le
    have d1 : (v q.2 - beta v k q.1) * G.H σ ρ hk i (beta v k q.1)
        ≤ (v q.2 - beta v k q.2) * G.H σ ρ hk i (beta v k q.2) := by
      by_cases hc : beta v k q.1 < v q.2
      · exact dev _ ht nrt at' _ (hb0 _ hs) hc
      · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (not_lt.1 hc))
          measureReal_nonneg).trans (mul_nonneg (sub_nonneg.2 (hv.beta_le hk ht))
          measureReal_nonneg)
    unfold B73b.Pair
    rw [← beta_eq h0.le, ← beta_eq (h0.trans hlt).le]
    constructor
    · linear_combination d1
    · have key : (v q.1 - beta v k q.2) * G.H σ ρ hk i (beta v k q.2)
          ≤ (v q.1 - beta v k q.1) * G.H σ ρ hk i (beta v k q.1) := by
        by_cases hc : beta v k q.2 < v q.1
        · exact dev _ hs nrs as _ (hb0 _ ht) hc
        · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (not_lt.1 hc))
            measureReal_nonneg).trans (mul_nonneg (sub_nonneg.2 (hv.beta_le hk hs))
            measureReal_nonneg)
      linear_combination key

include h in
/-- Conclusions of item 2: `H i (β t) = t^k` above `t0`, and `P(M_i ≤ 0) = t0^k`.
The constant is 1 because of the atom that the highest rival bid would otherwise have at `β 1`. -/
theorem law :
    (∀ i, ∀ t ∈ Ioo (t0 v) 1, G.H σ ρ hk i (beta v k t) = t^k) ∧
    (∀ i, (μ σ ρ k).real {ω | G.M hk i ω ≤ 0} = (t0 v)^k) := by
  have h2 := two_le hk
  have hv := h.values
  have f0 := hv.t0_nonneg
  have f1 := hv.t0_lt_one
  have sub01 : Ioo (t0 v) 1 ⊆ Ioo (0:ℝ) 1 := Ioo_subset_Ioo f0 le_rfl
  have hq : B73b.Quantile (t0 v) v :=
    ⟨f0, f1, hv.nonneg, fun t ht => hv.pos_above (sub01 ht) ht.1, hv.ratio, hv.int⟩
  have pow : ∀ i, ∃ C : ℝ, C ∈ Icc (0:ℝ) 1 ∧
      ∀ t ∈ Ioo (t0 v) 1, G.H σ ρ hk i (beta v k t) = C * t^k := fun i => by
    simpa using B73b.G_power h2 hq (lawStep G σ ρ hk h i)
  choose C hC hH using pow
  have one : ∀ i, C i = 1 := by
    intro i
    set m := (t0 v + 1) / 2 with hm
    have hmI : m ∈ Ioo (t0 v) 1 := ⟨by rw [hm]; linarith, by rw [hm]; linarith⟩
    have hm01 := sub01 hmI
    set c := v m / (k+1) with hc
    have c0 : 0 < c := div_pos (hv.pos_above hm01 hmI.1) (by positivity)
    -- `M_i ≤ β 1` almost surely, so a bid above `β 1` wins surely
    have sure : ∀ d, beta v k 1 < d → G.H σ ρ hk i d = 1 := by
      intro d hd
      have e : ({ω | G.M hk i ω < d} : Set (S × (Fin (k+1) → ℝ × R))) =ᵐ[μ σ ρ k] univ :=
        eventuallyEq_univ.2 ((h.bound_b i).mono fun ω hω => lt_of_le_of_lt hω hd)
      rw [Play.H, measureReal_congr e, probReal_univ]
    have cont1 : Tendsto (beta v k) (𝓝[<] 1) (𝓝 (beta v k 1)) := by
      have hcw := (hv.beta_cont hk) 1 ⟨zero_le_one, le_rfl⟩
      refine hcw.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨nhdsWithin_le_nhds, ?_⟩)
      filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with u hu
        using ⟨hu.1.le, hu.2.le⟩
    have key : c * (1 - C i) ≤ 0 := by
      by_contra hcon
      push Not at hcon
      have C1 := (hC i).2
      have small : ∀ᶠ t in 𝓝[<] (1:ℝ), beta v k 1 - beta v k t < c * (1 - C i) ∧
          t ∈ Ioo m 1 := by
        refine Filter.Eventually.and ?_ (Ioo_mem_nhdsLT hmI.2)
        have : Tendsto (fun t => beta v k 1 - beta v k t) (𝓝[<] 1) (𝓝 0) := by
          simpa using cont1.const_sub (beta v k 1)
        exact this.eventually_lt_const hcon
      obtain ⟨a, ha1, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 small
      have ha1 : a < 1 := ha1
      have good : ∀ᵐ t ∂τ, (∀ d, 0 ≤ d → d < v t → (v t - d) * G.H σ ρ hk i d
          ≤ v t * (G.W σ ρ i t).toReal - (G.Pay σ ρ i t).toReal) ∧
          v t * (W G σ ρ i t).toReal - (Pay G σ ρ i t).toReal
            = (v t - beta v k t) * G.H σ ρ hk i (beta v k t) := by
        filter_upwards [G.regret_real σ ρ hk hv h.noRegret i, h.payoff_a i] with t h1 h2
        exact ⟨h1.2.2, h2⟩
      have none : τ (Ioo (max a 0) 1) = 0 := by
        refine measure_mono_null_ae ?_ (ae_iff.1 good)
        filter_upwards [τ_ae_mem] with t t01 ht hg
        obtain ⟨hs, htm⟩ := hsub ⟨(le_max_left _ _).trans_lt ht.1, ht.2⟩
        obtain ⟨hdev, hpay0⟩ := hg
        have hpay : v t * (G.W σ ρ i t).toReal - (G.Pay σ ρ i t).toReal
            = (v t - beta v k t) * G.H σ ρ hk i (beta v k t) := hpay0
        have htI : t ∈ Ioo (t0 v) 1 := ⟨hmI.1.trans htm.1, htm.2⟩
        have gap : c ≤ v t - beta v k t := by
          have h3 := B73b.sub_beta h2 hq t01
          rw [← beta_eq t01.1.le] at h3
          refine le_trans ?_ h3
          rw [hc]; push_cast
          exact div_le_div_of_nonneg_right (hv.mono hm01 t01 htm.1.le) (by positivity)
        have b1 : beta v k t ≤ beta v k 1 :=
          hv.beta_mono hk ⟨t01.1.le, t01.2.le⟩ ⟨zero_le_one, le_rfl⟩ t01.2.le
        have c1 : c * (1 - C i) ≤ c :=
          mul_le_of_le_one_right c0.le (by linarith [(hC i).1])
        have b0 : 0 ≤ beta v k 1 := hv.beta_nonneg hk zero_le_one le_rfl
        have main : v t - beta v k 1 ≤ (v t - beta v k t) * (C i * t^k) := by
          refine le_of_forall_pos_le_add fun e e0 => ?_
          set e' := min e ((v t - beta v k 1)/2) with he'
          have p0 : 0 < v t - beta v k 1 := by linarith
          have e'0 : 0 < e' := lt_min e0 (by linarith)
          have e'1 : e' ≤ (v t - beta v k 1)/2 := min_le_right _ _
          have := hdev (beta v k 1 + e') (by linarith) (by linarith)
          rw [sure _ (by linarith), mul_one, hpay, hH i t htI] at this
          have : e' ≤ e := min_le_left _ _
          linarith
        have tk : C i * t^k ≤ C i :=
          mul_le_of_le_one_right (hC i).1 (pow_le_one₀ t01.1.le t01.2.le)
        have h4 : c * (1 - C i) ≤ (v t - beta v k t) * (1 - C i * t^k) :=
          mul_le_mul gap (by linarith) (by linarith) (c0.le.trans gap)
        linarith
      have : (0:ℝ) < 1 - max a 0 := sub_pos.2 (max_lt ha1 one_pos)
      rw [τ, Measure.restrict_apply measurableSet_Ioo,
        inter_eq_left.2 (Ioo_subset_Ioo (le_max_right _ _) le_rfl), Real.volume_Ioo,
        ENNReal.ofReal_eq_zero] at none
      linarith
    have := (hC i).2
    refine le_antisymm this (le_of_not_gt fun hlt => ?_)
    exact absurd key (not_le.2 (mul_pos c0 (sub_pos.2 hlt)))
  have HH : ∀ i, ∀ t ∈ Ioo (t0 v) 1, G.H σ ρ hk i (beta v k t) = t^k := fun i t ht => by
    rw [hH i t ht, one i, one_mul]
  refine ⟨HH, fun i => ?_⟩
  set u : ℕ → ℝ := fun n => t0 v + (1 - t0 v) / ((n:ℝ)+2) with hu
  have uI : ∀ n, u n ∈ Ioo (t0 v) 1 := by
    intro n
    have d0 : (0:ℝ) < (n:ℝ)+2 := by positivity
    have q0 : 0 < (1 - t0 v) / ((n:ℝ)+2) := div_pos (by linarith) d0
    have q1 : (1 - t0 v) / ((n:ℝ)+2) < 1 - t0 v := by
      rw [div_lt_iff₀ d0]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    constructor <;> simp only [hu] <;> linarith
  have uanti : Antitone u := by
    intro a b hab
    have : (a:ℝ) ≤ b := by exact_mod_cast hab
    have := div_le_div_of_nonneg_left (show 0 ≤ 1 - t0 v by linarith)
      (show (0:ℝ) < (a:ℝ)+2 by positivity) (show (a:ℝ)+2 ≤ b+2 by linarith)
    simp only [hu]; linarith
  have ulim : Tendsto u atTop (𝓝 (t0 v)) := by
    have : Tendsto (fun n : ℕ => (1 - t0 v) / ((n:ℝ)+2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
    simpa [hu] using this.const_add (t0 v)
  have uIcc' : ∀ n, u n ∈ Icc (0:ℝ) 1 := fun n =>
    ⟨(sub01 (uI n)).1.le, (sub01 (uI n)).2.le⟩
  have blim : Tendsto (fun n => beta v k (u n)) atTop (𝓝 0) := by
    have hfI : t0 v ∈ Icc (0:ℝ) 1 := ⟨f0, f1.le⟩
    have := ((hv.beta_cont hk) _ hfI).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨ulim, Eventually.of_forall uIcc'⟩)
    rwa [hv.beta_below hk f1.le le_rfl] at this
  have U : (⋂ n, {ω | G.M hk i ω < beta v k (u n)}) = {ω | G.M hk i ω ≤ 0} := by
    ext ω
    simp only [mem_iInter, mem_setOf_eq]
    refine ⟨fun h => ge_of_tendsto' blim fun n => (h n).le, fun h n => ?_⟩
    exact h.trans_lt (hv.beta_pos hk (uIcc' n) (uI n).1)
  have t := tendsto_measure_iInter_atTop (μ := μ σ ρ k)
    (s := fun n => {ω | G.M hk i ω < beta v k (u n)})
    (fun n => (measurableSet_lt (G.Mm hk i) measurable_const).nullMeasurableSet)
    (fun a b hab ω (h : G.M hk i ω < beta v k (u b)) =>
      show G.M hk i ω < beta v k (u a) from
        h.trans_le (hv.beta_mono hk (uIcc' b) (uIcc' a) (uanti hab)))
    ⟨0, measure_ne_top _ _⟩
  rw [U] at t
  have t' : Tendsto (fun n => G.H σ ρ hk i (beta v k (u n))) atTop
      (𝓝 ((μ σ ρ k).real {ω | G.M hk i ω ≤ 0})) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp t
  refine tendsto_nhds_unique t' ?_
  simp only [HH i _ (uI _)]
  exact ulim.pow k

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

section Low
variable (hk : 1 ≤ k) {v : ℝ → ℝ} (h : Chain G σ ρ hk v)

/-- All other own draws in `A`, and bidder `i`'s in `E`. -/
lemma π_one (i : Fin (k+1)) {A : Set ℝ} (hA : MeasurableSet A) (E : Set (ℝ × R)) :
    π ρ k {x | x i ∈ E ∧ ∀ j, j ≠ i → (x j).1 ∈ A} = ν ρ E * τ A ^ k := by
  have : {x : Fin (k+1) → ℝ × R | x i ∈ E ∧ ∀ j, j ≠ i → (x j).1 ∈ A}
      = univ.pi (Function.update (fun _ => {y : ℝ × R | y.1 ∈ A}) i E) := by
    ext x
    simp only [mem_setOf_eq, mem_univ_pi]
    constructor
    · rintro ⟨h1, h2⟩ j
      by_cases hj : j = i
      · subst hj; simpa using h1
      · rw [Function.update_of_ne hj]; exact h2 j hj
    · intro h
      refine ⟨by simpa using h i, fun j hj => ?_⟩
      have := h j; rwa [Function.update_of_ne hj] at this
  rw [this, π, Measure.pi_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    Function.update_self]
  congr 1
  rw [Finset.prod_congr rfl (g := fun _ => τ A) fun j hj => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj), ν_fst ρ hA]]
  rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin,
    Nat.add_sub_cancel]

include h in
/-- Step (i): types below `t0` bid 0. -/
lemma zero_low (i : Fin (k+1)) :
    (∀ᵐ ω ∂(μ σ ρ k), (∀ j, (ω.2 j).1 < t0 v) → G.b i ω = 0) ∧
    (∀ᵐ s ∂σ, ∀ᵐ y ∂(ν ρ), y.1 < t0 v → G.B i (s, y) = 0) := by
  have hv := h.values
  have f0 := hv.t0_nonneg
  have f1 := hv.t0_lt_one
  have qb : ∀ l, ∀ᵐ ω ∂(μ σ ρ k), (ω.2 l).1 < t0 v → G.q l ω * G.b l ω = 0 := by
    intro l
    have F := fubini_type σ ρ l (fun ω => ENNReal.ofReal (G.q l ω * G.b l ω))
      ((G.hqm l).mul (G.bm l)).ennreal_ofReal ((Iio (t0 v)).indicator 1)
      (measurable_one.indicator measurableSet_Iio)
    have z : ∫⁻ t, (Iio (t0 v)).indicator 1 t * (∫⁻ ω, ENNReal.ofReal
        (G.q l (upd l t ω) * G.b l (upd l t ω)) ∂(μ σ ρ k)) ∂τ = 0 := by
      refine lintegral_eq_zero_of_ae_eq_zero ?_
      filter_upwards [h.noRegret l, τ_ae_mem] with t ht t01
      by_cases hlt : t < t0 v
      · have : Pay G σ ρ l t = 0 := by
          have := ht.1
          rw [hv.zero_below t01.1 hlt, ENNReal.ofReal_zero, zero_mul] at this
          exact le_antisymm this zero_le
        show _ * Pay G σ ρ l t = 0
        rw [this, mul_zero]
      · simp [indicator_of_notMem (show t ∉ Iio (t0 v) from hlt)]
    rw [z] at F
    have m : Measurable (fun ω : S × (Fin (k+1) → ℝ × R) =>
        ENNReal.ofReal (G.q l ω * G.b l ω)
          * (Iio (t0 v)).indicator (1 : ℝ → ℝ≥0∞) (ω.2 l).1) :=
      (((G.hqm l).mul (G.bm l)).ennreal_ofReal).mul
        ((measurable_one.indicator measurableSet_Iio).comp
          (((measurable_pi_apply l).comp measurable_snd).fst))
    filter_upwards [(lintegral_eq_zero_iff m).1 F] with ω hω hlt
    rw [Pi.zero_apply, indicator_of_mem (show (ω.2 l).1 ∈ Iio (t0 v) from hlt), Pi.one_apply,
      mul_one, ENNReal.ofReal_eq_zero] at hω
    exact le_antisymm hω (mul_nonneg (G.hq0 _ _) (G.b0 _ _))
  have all : ∀ᵐ ω ∂(μ σ ρ k), (∀ j, (ω.2 j).1 < t0 v) → G.b i ω = 0 := by
    filter_upwards [ae_all_iff.2 qb] with ω hω hlow
    have p0 : G.p ω = 0 := by
      have : ∑ l, G.q l ω * G.b l ω = G.p ω := by
        simp only [G.q_b]; rw [← Finset.sum_mul, G.hq1, one_mul]
      rw [← this]
      exact Finset.sum_eq_zero fun l _ => hω l (hlow l)
    exact le_antisymm (p0 ▸ G.b_le_p i ω) (G.b0 i ω)
  refine ⟨all, ?_⟩
  rcases f0.eq_or_lt with hz | hz
  · refine ae_of_all _ fun s => ?_
    filter_upwards [ν_ae_fst ρ (ae_restrict_mem measurableSet_Ioo : ∀ᵐ t ∂τ,
      t ∈ Ioo (0:ℝ) 1)] with y hy hlt
    rw [← hz] at hlt
    exact absurd hlt (not_lt.2 hy.1.le)
  have m : MeasurableSet {ω : S × (Fin (k+1) → ℝ × R) |
      (∀ j, (ω.2 j).1 < t0 v) → G.b i ω = 0} := by
    have e : {ω : S × (Fin (k+1) → ℝ × R) | (∀ j, (ω.2 j).1 < t0 v) → G.b i ω = 0}
        = (⋂ j, {ω : S × (Fin (k+1) → ℝ × R) | (ω.2 j).1 < t0 v})ᶜ ∪ {ω | G.b i ω = 0} := by
      ext ω; simp only [mem_setOf_eq, mem_union, mem_compl_iff, mem_iInter]; tauto
    rw [e]
    exact (MeasurableSet.iInter fun j => measurableSet_lt
      (((measurable_pi_apply j).comp measurable_snd).fst) measurable_const).compl.union
      (measurableSet_eq_fun (G.bm i) measurable_const)
  unfold μ at all m
  filter_upwards [(Measure.ae_prod_iff_ae_ae m).1 all] with s hs
  set E := {y : ℝ × R | y.1 < t0 v ∧ G.B i (s, y) ≠ 0} with hE
  have z : π ρ k {x | x i ∈ E ∧ ∀ j, j ≠ i → (x j).1 ∈ Iio (t0 v)} = 0 := by
    refine measure_mono_null (fun x hx => ?_) (ae_iff.1 hs)
    intro hc
    refine hx.1.2 (hc fun j => ?_)
    by_cases hj : j = i
    · subst hj; exact hx.1.1
    · exact hx.2 j hj
  rw [π_one ρ i measurableSet_Iio, τ_Iio f0 f1.le] at z
  have : ν ρ E = 0 := (mul_eq_zero.1 z).resolve_right
    (pow_ne_zero _ (ENNReal.ofReal_pos.2 hz).ne')
  refine ae_iff.2 (measure_mono_null (fun y hy => ?_) this)
  simp only [mem_setOf_eq, not_forall] at hy
  obtain ⟨h1, h2⟩ := hy
  exact ⟨h1, h2⟩

include h in
/-- Step (ii): types above `t0` bid more than 0. -/
lemma high_pos (he : ∀ᵐ s ∂σ, ∀ᵐ z ∂(volume : Measure ℝ), 0 < z → EqCase G ρ s z)
    (hz : 0 < t0 v) :
    ∀ᵐ s ∂σ, ∀ i, ∀ᵐ y ∂(ν ρ), t0 v < y.1 → 0 < G.B i (s, y) := by
  have hv := h.values
  have f0 := hv.t0_nonneg
  have f1 := hv.t0_lt_one
  have low : ∀ᵐ s ∂σ, ∀ i, ∀ᵐ y ∂(ν ρ), y.1 < t0 v → G.B i (s, y) = 0 :=
    ae_all_iff.2 fun i => (zero_low G σ ρ hk h i).2
  have Msm : ∀ i : Fin (k+1), MeasurableSet {ω : S × (Fin (k+1) → ℝ × R) | G.M hk i ω ≤ 0} :=
    fun i => measurableSet_le (G.Mm hk i) measurable_const
  -- `P(M_i ≤ 0 | s) = t0^k`
  have eqs : ∀ i, ∀ᵐ s ∂σ, (π ρ k).real {x | G.M hk i (s, x) ≤ 0} = (t0 v)^k := by
    intro i
    set g : S → ℝ := fun s => (π ρ k).real {x | G.M hk i (s, x) ≤ 0} with hg
    have gm : Measurable g :=
      (measurable_measure_prodMk_left (Msm i)).ennreal_toReal
    have gi : Integrable g σ := by
      refine Integrable.of_bound gm.aestronglyMeasurable 1 (ae_of_all _ fun s => ?_)
      rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one
    have gI : ∫ s, g s ∂σ = (t0 v)^k := by
      rw [← (law G σ ρ hk h).2 i]
      have e : (μ σ ρ k) {ω | G.M hk i ω ≤ 0}
          = ∫⁻ s, (π ρ k) {x | G.M hk i (s, x) ≤ 0} ∂σ := by
        unfold μ; exact Measure.prod_apply (Msm i)
      rw [Measure.real, e]
      exact integral_toReal (measurable_measure_prodMk_left (Msm i)).aemeasurable
        (ae_of_all _ fun s => measure_lt_top _ _)
    have ge : ∀ᵐ s ∂σ, (t0 v)^k ≤ g s := by
      filter_upwards [low] with s hs
      have h1 : π ρ k {x | ∀ j, j ≠ i → (x j).1 ∈ Iio (t0 v)}
          ≤ π ρ k {x | G.M hk i (s, x) ≤ 0} := by
        refine measure_mono_ae ?_
        have : ∀ᵐ x ∂(π ρ k), ∀ j, (x j).1 < t0 v → G.B j (s, x j) = 0 :=
          ae_all_iff.2 fun j => π_ae_coord ρ j (hs j)
        filter_upwards [this] with x hx
        intro (hA : ∀ j, j ≠ i → (x j).1 ∈ Iio (t0 v))
        exact Finset.sup'_le _ _ fun j hj => (hx j (hA j (Finset.ne_of_mem_erase hj))).le
      rw [π_others ρ i measurableSet_Iio, τ_Iio f0 f1.le, ← ENNReal.ofReal_pow f0] at h1
      have := ENNReal.toReal_mono (measure_ne_top _ _) h1
      rwa [ENNReal.toReal_ofReal (pow_nonneg f0 _)] at this
    have d0 : ∫ s, (g s - (t0 v)^k) ∂σ = 0 := by
      rw [integral_sub gi (integrable_const _), gI]; simp
    have := (integral_eq_zero_iff_of_nonneg_ae (ge.mono fun s hs => sub_nonneg.2 hs)
      (gi.sub (integrable_const _))).1 d0
    filter_upwards [this] with s hs
    exact sub_eq_zero.1 hs
  filter_upwards [he, low, ae_all_iff.2 eqs] with s hes hlow heq
  obtain ⟨z0, bs, z00, mono, lowz, hmax, hM⟩ := common G ρ hk hes
  have z0z : z0 = 0 := by
    refine le_antisymm (le_of_not_gt fun hpos => ?_) z00
    have : π ρ k {x | G.M hk 0 (s, x) ≤ 0} = 0 := by
      refine measure_mono_null (fun x (hx : G.M hk 0 (s, x) ≤ 0) => ?_) (ae_iff.1 (hM 0))
      exact not_le.2 (hx.trans_lt hpos)
    have h0 := heq 0
    rw [Measure.real, this, ENNReal.toReal_zero] at h0
    exact (pow_pos hz k).ne h0
  have Bs : ∀ i, ∀ᵐ y ∂(ν ρ), G.B i (s, y) = bs y.1 := fun i => by
    filter_upwards [hmax i] with y hy
    rwa [z0z, max_eq_left (G.hB0 _ _)] at hy
  set Z : Fin (k+1) → Set (ℝ × R) := fun i => {y | G.B i (s, y) ≤ 0} with hZ
  have Zm : ∀ i, MeasurableSet (Z i) := fun i =>
    measurableSet_le ((G.hBm i).comp measurable_prodMk_left) measurable_const
  have same : ∀ i j, ν ρ (Z i) = ν ρ (Z j) := by
    intro i j
    refine measure_congr ?_
    refine eventuallyEq_set.2 ?_
    filter_upwards [Bs i, Bs j] with y a b
    show G.B i (s, y) ≤ 0 ↔ G.B j (s, y) ≤ 0
    rw [a, b]
  intro i
  obtain ⟨i', hi'⟩ : ∃ i' : Fin (k+1), i' ≠ i := by
    obtain ⟨j, hj⟩ := Play.others_nonempty hk i
    exact ⟨j, Finset.ne_of_mem_erase hj⟩
  have prodZ : π ρ k {x | G.M hk i' (s, x) ≤ 0} = ν ρ (Z i) ^ k := by
    have : {x : Fin (k+1) → ℝ × R | G.M hk i' (s, x) ≤ 0}
        = univ.pi (Function.update Z i' univ) := by
      ext x
      simp only [mem_setOf_eq, mem_univ_pi, Play.M, Finset.sup'_le_iff, Finset.mem_erase,
        Finset.mem_univ, and_true]
      refine forall_congr' fun j => ?_
      by_cases hj : j = i'
      · subst hj; simp
      · simp [Function.update_of_ne hj, hj, hZ, Play.b]
    rw [this, π, Measure.pi_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i'),
      Function.update_self, measure_univ, one_mul]
    rw [Finset.prod_congr rfl (g := fun _ => ν ρ (Z i)) fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj), same j i]]
    rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i'), Finset.card_fin,
      Nat.add_sub_cancel]
  have cZ : (ν ρ).real (Z i) = t0 v := by
    have := heq i'
    rw [Measure.real, prodZ, ENNReal.toReal_pow] at this
    exact (pow_left_inj₀ ENNReal.toReal_nonneg f0 (by omega : k ≠ 0)).1 this
  set L := {y : ℝ × R | y.1 < t0 v} with hL
  have Lm : MeasurableSet L := measurableSet_lt measurable_fst measurable_const
  have cL : ν ρ L = ENNReal.ofReal (t0 v) := by
    rw [show L = {y : ℝ × R | y.1 ∈ Iio (t0 v)} from rfl, ν_fst ρ measurableSet_Iio,
      τ_Iio f0 f1.le]
  have LZ : L ≤ᵐ[ν ρ] Z i := by
    filter_upwards [hlow i] with y hy
    intro (h1 : y.1 < t0 v)
    exact (hy h1).le
  have eLZ : L =ᵐ[ν ρ] Z i := by
    refine ae_eq_of_ae_subset_of_measure_ge LZ ?_ Lm.nullMeasurableSet (measure_ne_top _ _)
    rw [cL, ← cZ, ofReal_measureReal]
  have ne : ∀ᵐ y ∂(ν ρ), y.1 ≠ t0 v := ν_ae_fst ρ (show ∀ᵐ t ∂τ, t ≠ t0 v by
    unfold τ; exact ae_restrict_of_ae (Measure.ae_ne volume _))
  filter_upwards [eLZ.mem_iff, ne] with y hy hne hlt
  refine lt_of_not_ge fun hle => ?_
  exact absurd (hy.2 hle : y.1 < t0 v) (not_lt.2 hlt.le)

include h in
/-- A type above `t0` present implies that the highest bid is positive. -/
lemma p_pos (he : ∀ᵐ s ∂σ, ∀ᵐ z ∂(volume : Measure ℝ), 0 < z → EqCase G ρ s z) :
    ∀ᵐ ω ∂(μ σ ρ k), (∃ m, t0 v < (ω.2 m).1) → 0 < G.p ω := by
  have hv := h.values
  rcases hv.t0_nonneg.eq_or_lt with hz | hz
  · have h0 : (μ σ ρ k) {ω | G.M hk 0 ω ≤ 0} = 0 := by
      have := (law G σ ρ hk h).2 0
      rw [← hz, zero_pow (by omega : k ≠ 0)] at this
      exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 this
    have : ∀ᵐ ω ∂(μ σ ρ k), 0 < G.M hk 0 ω := by
      rw [ae_iff]; simpa only [not_lt] using h0
    filter_upwards [this] with ω hω _
    exact hω.trans_le (G.M_le_p hk 0 ω)
  have m : MeasurableSet {ω : S × (Fin (k+1) → ℝ × R) |
      ∀ i, t0 v < (ω.2 i).1 → 0 < G.b i ω} := by
    have e : {ω : S × (Fin (k+1) → ℝ × R) | ∀ i, t0 v < (ω.2 i).1 → 0 < G.b i ω}
        = ⋂ i, ({ω : S × (Fin (k+1) → ℝ × R) | t0 v < (ω.2 i).1}ᶜ ∪ {ω | 0 < G.b i ω}) := by
      ext ω; simp only [mem_setOf_eq, mem_iInter, mem_union, mem_compl_iff]
      exact forall_congr' fun i => by tauto
    rw [e]
    exact MeasurableSet.iInter fun i => (measurableSet_lt measurable_const
      (((measurable_pi_apply i).comp measurable_snd).fst)).compl.union
      (measurableSet_lt measurable_const (G.bm i))
  have : ∀ᵐ ω ∂(μ σ ρ k), ∀ i, t0 v < (ω.2 i).1 → 0 < G.b i ω := by
    unfold μ at m ⊢
    refine (Measure.ae_prod_iff_ae_ae m).2 ((high_pos G σ ρ hk h he hz).mono fun s hs => ?_)
    exact ae_all_iff.2 fun i => π_ae_coord ρ i
      (P := fun y => t0 v < y.1 → 0 < G.B i (s, y)) (hs i)
  filter_upwards [this] with ω hω ⟨m, hm⟩
  exact (hω m hm).trans_le (G.b_le_p m ω)

include h in
/-- Above `t0` the highest type wins, `W = t^k`; and `Pay = t^k β` for every type. -/
theorem win_pay (he : ∀ᵐ s ∂σ, ∀ᵐ z ∂(volume : Measure ℝ), 0 < z → EqCase G ρ s z) :
    ∀ i, ∀ᵐ t ∂τ, Pay G σ ρ i t = ENNReal.ofReal (t^k * beta v k t) := by
  have hv := h.values
  intro i
  have base : ∀ᵐ ω ∂(μ σ ρ k), (∃ m, t0 v < (ω.2 m).1) →
      ∀ l, G.q l ω ≠ 0 → ∀ j, (ω.2 j).1 ≤ (ω.2 l).1 := by
    filter_upwards [h.winner_c, p_pos G σ ρ hk h he] with ω hc h0 hm
    exact hc (h0 hm)
  have U := (upd_pres_μ σ ρ i).quasiMeasurePreserving.ae base
  have win : ∀ᵐ t ∂τ, t0 v < t → ∀ᵐ ω ∂(μ σ ρ k), G.q i (upd i t ω)
      = {ω : S × (Fin (k+1) → ℝ × R) | ∀ j, j ≠ i → (ω.2 j).1 < t}.indicator (fun _ => 1) ω := by
    filter_upwards [Measure.ae_ae_of_ae_prod U] with t ht htf
    have ne : ∀ᵐ ω ∂(μ σ ρ k), ∀ j, (ω.2 j).1 ≠ t := by
      have : ∀ᵐ x ∂(π ρ k), ∀ j, (x j).1 ≠ t := ae_all_iff.2 fun j =>
        π_ae_coord ρ j (ν_ae_fst ρ (Measure.ae_ne _ _))
      exact (show MeasurePreserving Prod.snd (μ σ ρ k) (π ρ k) from by
        unfold μ; exact measurePreserving_snd).quasiMeasurePreserving.ae this
    filter_upwards [ht, ne] with ω hω0 hne
    set ω' := upd i t ω with hω'
    have ti : (ω'.2 i).1 = t := by simp [hω', upd]
    have tj : ∀ j, j ≠ i → (ω'.2 j).1 = (ω.2 j).1 := fun j hj => by
      simp [hω', upd, Function.update_of_ne hj]
    have hω := hω0 ⟨i, by rw [ti]; exact htf⟩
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
  have Wt : ∀ᵐ t ∂τ, t0 v < t → W G σ ρ i t = ENNReal.ofReal (t^k) := by
    filter_upwards [win, (ae_restrict_mem measurableSet_Ioo : ∀ᵐ t ∂τ, t ∈ Ioo (0:ℝ) 1)]
      with t ht t01 htf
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
      refine lintegral_congr_ae ((ht htf).mono fun ω hω => ?_)
      show ENNReal.ofReal (G.q i (upd i t ω)) = _
      rw [hω]
      by_cases h : ω ∈ A
      · simp [indicator_of_mem h]
      · simp [indicator_of_notMem h]
    rw [this, lintegral_indicator_one Am, e, μ, Measure.prod_prod, measure_univ, one_mul,
      π_others ρ i measurableSet_Iio, τ_Iio t01.1.le t01.2.le, ENNReal.ofReal_pow t01.1.le]
  filter_upwards [Wt, h.payoff_a i, h.noRegret i,
    (ae_restrict_mem measurableSet_Ioo : ∀ᵐ t ∂τ, t ∈ Ioo (0:ℝ) 1),
    (show ∀ᵐ t ∂τ, t ≠ t0 v by
      unfold τ; exact ae_restrict_of_ae (Measure.ae_ne volume _))] with t hW ha hr t01 hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [hv.beta_below hk t01.2.le hlt.le, mul_zero, ENNReal.ofReal_zero]
    have := hr.1
    rw [hv.zero_below t01.1 hlt, ENNReal.ofReal_zero, zero_mul] at this
    exact le_antisymm this zero_le
  have hW := hW hgt
  have fin : Pay G σ ρ i t ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_) hr.1
    exact ne_top_of_le_ne_top ENNReal.one_ne_top (W_le G σ ρ i t)
  rw [hW, ENNReal.toReal_ofReal (pow_nonneg t01.1.le _),
    (law G σ ρ hk h).1 i t ⟨hgt, t01.2⟩] at ha
  rw [← ENNReal.ofReal_toReal fin]
  congr 1
  linear_combination -ha

end Low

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
  have hv := h.values
  have f0 := hv.t0_nonneg
  have f1 := hv.t0_lt_one
  have hH := (law G σ ρ hk h).1
  have pay := win_pay G σ ρ hk h he
  have hmono : MonotoneOn (beta v k) (Ioo 0 1) := (hv.beta_mono hk).mono Ioo_subset_Icc_self
  have hz : Tendsto (beta v k) (𝓝[>] 0) (𝓝 0) := by
    have h0 := (hv.beta_cont hk) 0 ⟨le_rfl, zero_le_one⟩
    have e : beta v k 0 = 0 := hv.beta_zero hk
    rw [ContinuousWithinAt, e] at h0
    refine h0.comp (tendsto_nhdsWithin_iff.2 ⟨nhdsWithin_le_nhds, ?_⟩)
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with u hu
      using ⟨hu.1.le, hu.2.le⟩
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
    have mp : ∀ᵐ s ∂σ, ∀ᵐ x ∂(π ρ k), (∃ m, t0 v < (x m).1) → 0 < G.p (s, x) :=
      Measure.ae_ae_of_ae_prod (p_pos G σ ρ hk h he)
    have zl : ∀ᵐ s ∂σ, ∀ j, ∀ᵐ y ∂(ν ρ), y.1 < t0 v → G.B j (s, y) = 0 :=
      ae_all_iff.2 fun j => (zero_low G σ ρ hk h j).2
    have hp : ∀ᵐ s ∂σ, 0 < t0 v → ∀ i, ∀ᵐ y ∂(ν ρ), t0 v < y.1 → 0 < G.B i (s, y) := by
      rcases f0.eq_or_lt with hz0 | hz0
      · exact ae_of_all _ fun s hc => absurd hc (by rw [← hz0]; exact lt_irrefl _)
      · exact (high_pos G σ ρ hk h he hz0).mono fun s hs _ => hs
    filter_upwards [he, wc, mp, zl, hp] with s hes hwc hmp hzl hhp
    obtain ⟨z0, bs, z00, mono, low, hmax, hM⟩ := common G ρ hk hes
    have z0z : 0 < t0 v → z0 = 0 := by
      intro hz0
      refine le_antisymm (le_of_not_gt fun hpos => ?_) z00
      have : π ρ k {x | ∀ j, j ≠ i → (x j).1 ∈ Iio (t0 v)} = 0 := by
        refine measure_mono_null_ae ?_ (measure_empty (μ := π ρ k))
        have h2 : ∀ᵐ x ∂(π ρ k), ∀ j, (x j).1 < t0 v → G.B j (s, x j) = 0 :=
          ae_all_iff.2 fun j => π_ae_coord ρ j (hzl j)
        filter_upwards [h2, hM i] with x hx hMx
        intro (hA : ∀ j, j ≠ i → (x j).1 ∈ Iio (t0 v))
        have : G.M hk i (s, x) ≤ 0 :=
          Finset.sup'_le _ _ fun j hj => (hx j (hA j (Finset.ne_of_mem_erase hj))).le
        exact absurd (hMx.trans this) (not_le.2 hpos)
      rw [π_others ρ i measurableSet_Iio, τ_Iio f0 f1.le] at this
      exact (pow_ne_zero _ (ENNReal.ofReal_pos.2 hz0).ne') this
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
      have U2 : ∀ᵐ t ∂τ, t0 v < t → ∀ᵐ x ∂(π ρ k),
          G.q i (upd i t (s, x)) = {ω : S × (Fin (k+1) → ℝ × R) |
            ∀ j, j ≠ i → (ω.2 j).1 < t}.indicator (fun _ => 1) (s, x) := by
        have both : ∀ᵐ x ∂(π ρ k), (∃ m, t0 v < (x m).1) →
            (∀ l, G.q l (s, x) ≠ 0 → ∀ j, (x j).1 ≤ (x l).1) := by
          filter_upwards [hwc, hmp] with x h1 h2 hm
          exact h1 (h2 hm)
        have U := (upd_pres ρ (k := k) i).quasiMeasurePreserving.ae both
        filter_upwards [Measure.ae_ae_of_ae_prod U] with t ht0 htf
        have ne : ∀ᵐ x ∂(π ρ k), ∀ j, (x j).1 ≠ t := ae_all_iff.2 fun j =>
          π_ae_coord ρ j (ν_ae_fst ρ (Measure.ae_ne _ _))
        filter_upwards [ht0, ne] with x hx0 hne
        set x' := Function.update x i (t, (x i).2) with hx'
        have eu : upd i t (s, x) = (s, x') := rfl
        rw [eu]
        have ti : (x' i).1 = t := by simp [hx']
        have hx := hx0 ⟨i, by rw [ti]; exact htf⟩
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
      have bs0 : ∀ᵐ t ∂τ, t < t0 v → bs t = 0 := by
        have h1 : ∀ᵐ y ∂(ν ρ), y.1 < t0 v → bs y.1 = 0 := by
          filter_upwards [hzl i, hmax i, ν_ae_fst ρ (ae_restrict_mem measurableSet_Ioo :
            ∀ᵐ t ∂τ, t ∈ Ioo (0:ℝ) 1)] with y a b hy hlt
          rw [← b, a hlt, z0z (hy.1.trans hlt), max_self]
        unfold ν at h1
        filter_upwards [Measure.ae_ae_of_ae_prod h1] with t ht
        exact (eventually_const.1 ht)
      have ne0 : ∀ᵐ t ∂τ, t ≠ t0 v := by
        unfold τ; exact ae_restrict_of_ae (Measure.ae_ne volume _)
      filter_upwards [Measure.ae_ae_of_ae_prod U1, U2, bs0, ne0,
        (ae_restrict_mem measurableSet_Ioo : ∀ᵐ t ∂τ, t ∈ Ioo (0:ℝ) 1)] with t h1 h20 hb0 hne t01
      rcases lt_or_gt_of_ne hne with hlt | htf
      · rw [hb0 hlt, ENNReal.ofReal_zero, zero_mul]
        refine lintegral_eq_zero_of_ae_eq_zero (h1.mono fun x hx => ?_)
        show ENNReal.ofReal (G.q i (s, Function.update x i (t, (x i).2))
          * G.b i (s, Function.update x i (t, (x i).2))) = 0
        rw [hx, Function.update_self, hb0 hlt, mul_zero, ENNReal.ofReal_zero]
      have h2 := h20 htf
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
  have β0 : ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ beta v k t := fun t ht => hv.beta_nonneg hk ht.1.le ht.2.le
  have b1 : ∀ t ∈ Ioo (0:ℝ) 1, beta v k t ≤ beta v k 1 := fun t ht =>
    hv.beta_mono hk ⟨ht.1.le, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ ht.2.le
  have βm : AEMeasurable (beta v k) τ :=
    aemeasurable_restrict_of_monotoneOn measurableSet_Ioo hmono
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
      have hlt : ∀ t ∈ Ioo (t0 v) 1, ∀ᵐ ω ∂(μ σ ρ k),
          (beta v k (T ω.2) < beta v k t ↔ T ω.2 < t) := by
        intro t ht
        filter_upwards [Measure.QuasiMeasurePreserving.ae q2 T01] with ω hω
        exact hv.beta_lt_iff hk ⟨hω.1.le, hω.2.le⟩ ⟨f0.trans ht.1.le, ht.2.le⟩ ht.1
      have hY' : ∀ t ∈ Ioo (t0 v) 1, (μ σ ρ k) (Y ⁻¹' Iio (beta v k t))
          = ENNReal.ofReal (t^k) := by
        intro t ht
        have t0' : 0 ≤ t := f0.trans ht.1.le
        have e : (Y ⁻¹' Iio (beta v k t) : Set _) =ᵐ[μ σ ρ k]
            (univ ×ˢ {x | T x < t} : Set (S × (Fin (k+1) → ℝ × R))) := by
          refine eventuallyEq_set.2 ((hlt t ht).mono fun ω hω => ?_)
          show beta v k (T ω.2) < beta v k t ↔ ω ∈ (univ ×ˢ {x | T x < t} : Set _)
          rw [hω]; simp
        rw [measure_congr e, μ, Measure.prod_prod, measure_univ, one_mul, Tlt,
          π_others ρ i measurableSet_Iio, τ_Iio t0' ht.2.le, ENNReal.ofReal_pow t0']
      have hX' : ∀ t ∈ Ioo (t0 v) 1, (μ σ ρ k) (X ⁻¹' Iio (beta v k t))
          = ENNReal.ofReal (t^k) := fun t ht => by
        rw [← hH i t ht]; exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      rcases le_or_gt (beta v k 1) d with h1 | h1
      · -- above `β 1` both are 1: use levels `β t` with `t → 1`
        have one : ∀ W : S × (Fin (k+1) → ℝ × R) → ℝ,
            (∀ t ∈ Ioo (t0 v) 1, ENNReal.ofReal (t^k) ≤ (μ σ ρ k) (W ⁻¹' Iio (beta v k t))) →
            (μ σ ρ k) (W ⁻¹' Iio d) = 1 := by
          intro W hW
          refine le_antisymm prob_le_one ?_
          have l : Tendsto (fun t : ℝ => ENNReal.ofReal (t^k)) (𝓝[<] 1) (𝓝 1) := by
            have : Tendsto (fun u : ℝ => u^k) (𝓝 1) (𝓝 (1^k)) := (continuous_pow k).tendsto 1
            rw [one_pow] at this
            simpa using ENNReal.tendsto_ofReal (this.mono_left nhdsWithin_le_nhds)
          refine le_of_tendsto l ?_
          filter_upwards [Ioo_mem_nhdsLT f1] with t ht
          exact (hW t ht).trans (measure_mono
            (preimage_mono (Iio_subset_Iio ((b1 t ⟨f0.trans_lt ht.1, ht.2⟩).trans h1))))
        rw [one X fun t ht => (hX' t ht).ge, one Y fun t ht => (hY' t ht).ge]
      · -- `d = β t`
        have : ∃ t ∈ Ioo (t0 v) 1, beta v k t = d := by
          have e0 : beta v k (t0 v) = 0 := hv.beta_below hk f1.le le_rfl
          obtain ⟨t, ht, e⟩ := intermediate_value_Icc f1.le
            ((hv.beta_cont hk).mono (Icc_subset_Icc f0 le_rfl))
            (show d ∈ Icc (beta v k (t0 v)) (beta v k 1) by rw [e0]; exact ⟨hd.le, h1.le⟩)
          refine ⟨t, ⟨lt_of_le_of_ne ht.1 fun c => ?_, lt_of_le_of_ne ht.2 fun c => ?_⟩, e⟩
          · rw [← c, e0] at e; exact hd.ne e
          · rw [c] at e; exact h1.ne' e
        obtain ⟨t, ht, rfl⟩ := this
        rw [hX' t ht, hY' t ht]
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

/-- `k+1 ≥ 2` bidders: every bidder bids the usual equilibrium bid of their type almost surely. -/
theorem bids_eq_beta (hk : 1 ≤ k) {v : ℝ → ℝ} (hv : Value v) (hR : G.NoRegret σ ρ hk v) :
    ∀ i, ∀ᵐ ω ∂(μ σ ρ k), G.b i ω = beta v k (ω.2 i).1 := by
  obtain ⟨ha, hb, hc, hd⟩ := G.chain σ ρ hk hv hR
  have h : Chain G σ ρ hk v :=
    { values := hv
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
for almost every type deviating does not pay: `v W' - Pay' ≤ v W - Pay`. -/
theorem bids_eq_beta_of_deviations (hk : 1 ≤ k) {v : ℝ → ℝ} (hv : Value v)
    (hR : ∀ i, ∀ d : ℝ, 0 ≤ d → ∃ G' : Play k S R, (∀ y, G'.B i y = d) ∧
      (∀ j, j ≠ i → G'.B j = G.B j) ∧ ∀ᵐ t ∂τ,
        ENNReal.ofReal (v t) * G'.W σ ρ i t + G.Pay σ ρ i t
          ≤ ENNReal.ofReal (v t) * G.W σ ρ i t + G'.Pay σ ρ i t) :
    ∀ i, ∀ᵐ ω ∂(μ σ ρ k), G.b i ω = beta v k (ω.2 i).1 := by
  have hout : ∀ i, ∀ᵐ t ∂τ, G.Pay σ ρ i t ≤ ENNReal.ofReal (v t) * G.W σ ρ i t := by
    intro i
    obtain ⟨G', hG1, hG2, h⟩ := hR i 0 le_rfl
    filter_upwards [h] with t ht
    have hb := G.dev_bound σ ρ hk G' i 0 hG1 hG2 t
    have hP : G'.Pay σ ρ i t = 0 := by rw [hb.2, ENNReal.ofReal_zero, zero_mul]
    rw [hP, add_zero] at ht
    exact le_add_self.trans ht
  refine bids_eq_beta G σ ρ hk hv (G.noRegret_of_forall_ae σ ρ hk hout (fun i d hd => ?_))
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
  obtain ⟨G, -, -, hG⟩ := usual_noRegret (S := S) (R := R) σ ρ hk value_uniform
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

/-! # Theorem R: the first-price auction with a reserve price

values `v ≥ 0` that may vanish on an initial interval.  Below is the auction with a reserve price and
its reduction to that theorem by `bid ↦ max (bid - r) 0`, `value ↦ max (value - r) 0`. -/

namespace B73R
open MeasureTheory Filter Set B73
open scoped ENNReal Topology BigOperators

variable {k : ℕ} {r : ℝ} {S R : Type*} [MeasurableSpace S] [MeasurableSpace R]

/-- A play of the first-price auction with reserve `r` and `k+1` bidders.
`B i (s, type, own randomness)` is the bid; a number below `r` means "out".
`q i ω` is the probability that `i` gets the item; it may depend on everything. -/
structure RPlay (k : ℕ) (r : ℝ) (S R : Type*) [MeasurableSpace S] [MeasurableSpace R] where
  B : Fin (k+1) → S × (ℝ × R) → ℝ
  hBm : ∀ i, Measurable (B i)
  q : Fin (k+1) → S × (Fin (k+1) → ℝ × R) → ℝ
  hqm : ∀ i, Measurable (q i)
  hq0 : ∀ i ω, 0 ≤ q i ω
  /-- at most one item -/
  hq1 : ∀ ω, ∑ i, q i ω ≤ 1
  /-- if somebody bids at least `r` the item is sold -/
  hsale : ∀ ω, (∃ j, r ≤ B j (ω.1, ω.2 j)) → ∑ i, q i ω = 1
  /-- only a highest bid, of at least `r`, can win -/
  hwin : ∀ i ω, q i ω ≠ 0 →
    r ≤ B i (ω.1, ω.2 i) ∧ ∀ j, B j (ω.1, ω.2 j) ≤ B i (ω.1, ω.2 i)

/-- `w = (v - r)^+`. -/
noncomputable def excess (v : ℝ → ℝ) (r : ℝ) : ℝ → ℝ := fun t => max (v t - r) 0

namespace RPlay
variable (G : RPlay k r S R) (σ : Measure S) (ρ : Measure R)
  [IsProbabilityMeasure σ] [IsProbabilityMeasure ρ]

/-- Bid of `i`. -/
def b (i : Fin (k+1)) (ω : S × (Fin (k+1) → ℝ × R)) : ℝ := G.B i (ω.1, ω.2 i)

/-- Probability that bidder `i` with type `t` wins. -/
noncomputable def W (i : Fin (k+1)) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (G.q i (upd i t ω)) ∂(μ σ ρ k)

/-- Expected payment of bidder `i` with type `t`. -/
noncomputable def Pay (i : Fin (k+1)) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (G.q i (upd i t ω) * G.b i (upd i t ω)) ∂(μ σ ρ k)

/-- Probability that every rival of `i` is out or bids below `r + d`. -/
noncomputable def H (i : Fin (k+1)) (d : ℝ) : ℝ :=
  (μ σ ρ k).real {ω | ∀ j, j ≠ i → G.b j ω < r + d}

/-- No type gains by staying out (`Pay ≤ v W`, i.e. `u ≥ 0`), nor by any one fixed bid `r + d`
above the reserve, where a deviator is given nothing in a tie. -/
def NoRegret (v : ℝ → ℝ) : Prop :=
  ∀ i, ∀ᵐ t ∂τ, G.Pay σ ρ i t ≤ ENNReal.ofReal (v t) * G.W σ ρ i t ∧
    ∀ d : ℝ, 0 < d → r + d < v t →
      ENNReal.ofReal ((v t - r - d) * G.H σ ρ i d) + G.Pay σ ρ i t
        ≤ ENNReal.ofReal (v t) * G.W σ ρ i t

lemma bm (i) : Measurable (G.b i) :=
  (G.hBm i).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))

lemma W_le_one (i t) : G.W σ ρ i t ≤ 1 := by
  refine (lintegral_mono (g := fun _ => 1) fun ω => ?_).trans_eq (by simp)
  refine ENNReal.ofReal_le_one.2 (le_trans ?_ (G.hq1 (upd i t ω)))
  exact Finset.single_le_sum (fun j _ => G.hq0 j _) (Finset.mem_univ i)

/-- The play in relative bids.  An unsold item is given to bidder 0: then all relative bids are 0. -/
noncomputable def toPlay : Play k S R where
  B i y := max (G.B i y - r) 0
  hBm i := ((G.hBm i).sub measurable_const).max measurable_const
  hB0 i y := le_max_right _ _
  q i ω := G.q i ω + if i = 0 then 1 - ∑ j, G.q j ω else 0
  hqm i := by
    refine (G.hqm i).add ?_
    by_cases h : i = 0
    · simp only [if_pos h]
      exact Measurable.sub (f := fun _ : S × (Fin (k+1) → ℝ × R) => (1:ℝ))
        (g := fun ω => ∑ j, G.q j ω) measurable_const
        (Finset.measurable_fun_sum Finset.univ fun j _ => G.hqm j)
    · simp only [if_neg h]; exact measurable_const
  hq0 i ω := by
    refine add_nonneg (G.hq0 i ω) ?_
    split
    · exact sub_nonneg.2 (G.hq1 ω)
    · exact le_rfl
  hq1 ω := by
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (0 : Fin (k+1))]
    simp
  hqw i ω h j := by
    by_cases hs : ∃ j, r ≤ G.B j (ω.1, ω.2 j)
    · have e : (if i = 0 then 1 - ∑ j, G.q j ω else 0) = 0 := by
        rw [G.hsale ω hs, sub_self, ite_self]
      rw [e, add_zero] at h
      exact max_le_max (sub_le_sub_right ((G.hwin i ω h).2 j) _) le_rfl
    · push Not at hs
      rw [max_eq_right (sub_nonpos.2 (hs j).le)]
      exact le_max_right _ _

/-- `q · (relative bid) = q · (bid - r)`, also where the unsold item was given away. -/
lemma toPlay_qb (i : Fin (k+1)) (ω : S × (Fin (k+1) → ℝ × R)) :
    G.toPlay.q i ω * G.toPlay.b i ω = G.q i ω * G.b i ω - r * G.q i ω := by
  show (G.q i ω + if i = 0 then 1 - ∑ j, G.q j ω else 0) * max (G.b i ω - r) 0 = _
  by_cases hs : ∃ j, r ≤ G.B j (ω.1, ω.2 j)
  · have e : (if i = 0 then 1 - ∑ j, G.q j ω else 0) = 0 := by
      rw [G.hsale ω hs, sub_self, ite_self]
    rw [e, add_zero]
    by_cases hq : G.q i ω = 0
    · simp [hq]
    have : r ≤ G.b i ω := (G.hwin i ω hq).1
    rw [max_eq_left (sub_nonneg.2 this)]; ring
  · have hq : G.q i ω = 0 := by
      by_contra hq
      exact hs ⟨i, (G.hwin i ω hq).1⟩
    push Not at hs
    have : max (G.b i ω - r) 0 = 0 := max_eq_right (sub_nonpos.2 (hs i).le)
    rw [this, hq]; ring

lemma q_le_toPlay (i : Fin (k+1)) (ω : S × (Fin (k+1) → ℝ × R)) : G.q i ω ≤ G.toPlay.q i ω := by
  refine le_add_of_nonneg_right ?_
  split
  · exact sub_nonneg.2 (G.hq1 ω)
  · exact le_rfl

lemma W_le_toPlay (i : Fin (k+1)) (t : ℝ) : G.W σ ρ i t ≤ G.toPlay.W σ ρ i t :=
  lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (G.q_le_toPlay i _)

lemma Pay_split (hr : 0 ≤ r) (i : Fin (k+1)) (t : ℝ) :
    G.Pay σ ρ i t = G.toPlay.Pay σ ρ i t + ENNReal.ofReal r * G.W σ ρ i t := by
  have m : Measurable (fun ω : S × (Fin (k+1) → ℝ × R) => ENNReal.ofReal (G.q i (upd i t ω))) :=
    ((G.hqm i).comp ((upd_meas i).comp (measurable_prodMk_left (x := t)))).ennreal_ofReal
  unfold Pay W Play.Pay
  rw [← lintegral_const_mul _ m, ← lintegral_add_right _ (m.const_mul _)]
  refine lintegral_congr fun ω => ?_
  rw [← ENNReal.ofReal_mul hr, ← ENNReal.ofReal_add
    (mul_nonneg (G.toPlay.hq0 i _) (G.toPlay.b0 i _)) (mul_nonneg hr (G.hq0 i _)),
    G.toPlay_qb, sub_add_cancel]

lemma H_toPlay (hk : 1 ≤ k) (i : Fin (k+1)) {d : ℝ} (hd : 0 < d) :
    G.toPlay.H σ ρ hk i d = G.H σ ρ i d := by
  unfold H Play.H
  congr 1
  ext ω
  simp only [mem_setOf_eq, Play.M, Finset.sup'_lt_iff, Finset.mem_erase, Finset.mem_univ, and_true]
  refine forall₂_congr fun j _ => ?_
  show max (G.b j ω - r) 0 < d ↔ G.b j ω < r + d
  rw [max_lt_iff, sub_lt_iff_lt_add']
  exact ⟨fun h => h.1, fun h => ⟨h, hd⟩⟩

/-- Real form of `u ≥ 0` in relative bids: `Pay' ≤ (v - r) W`. -/
lemma pay_le (hr : 0 ≤ r) (i : Fin (k+1)) {t v0 : ℝ} (hv0 : 0 ≤ v0)
    (h : G.Pay σ ρ i t ≤ ENNReal.ofReal v0 * G.W σ ρ i t) :
    (G.toPlay.Pay σ ρ i t).toReal ≤ (v0 - r) * (G.W σ ρ i t).toReal ∧
    G.toPlay.Pay σ ρ i t ≠ ∞ ∧ G.Pay σ ρ i t ≠ ∞ ∧
    (G.Pay σ ρ i t).toReal = (G.toPlay.Pay σ ρ i t).toReal + r * (G.W σ ρ i t).toReal := by
  have hW : G.W σ ρ i t ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (G.W_le_one σ ρ i t)
  have hvW : ENNReal.ofReal v0 * G.W σ ρ i t ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hW
  have hP : G.Pay σ ρ i t ≠ ∞ := ne_top_of_le_ne_top hvW h
  have hP' : G.toPlay.Pay σ ρ i t ≠ ∞ :=
    ne_top_of_le_ne_top hP (G.Pay_split σ ρ hr i t ▸ le_self_add)
  have e : (G.Pay σ ρ i t).toReal
      = (G.toPlay.Pay σ ρ i t).toReal + r * (G.W σ ρ i t).toReal := by
    rw [G.Pay_split σ ρ hr, ENNReal.toReal_add hP' (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hW),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hr]
  refine ⟨?_, hP', hP, e⟩
  have := ENNReal.toReal_mono hvW h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hv0, e] at this
  linarith

/-- No regret in the auction with reserve implies no regret of the relative play for `(v - r)^+`. -/
lemma toPlay_noRegret (hr : 0 ≤ r) (hk : 1 ≤ k) {v : ℝ → ℝ} (hv0 : ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ v t)
    (hR : G.NoRegret σ ρ v) : G.toPlay.NoRegret σ ρ hk (excess v r) := by
  intro i
  filter_upwards [hR i, τ_ae_mem] with t ht t01
  have hvt := hv0 t t01
  obtain ⟨hle, hP', hP, e⟩ := G.pay_le σ ρ hr i hvt ht.1
  have hW : G.W σ ρ i t ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (G.W_le_one σ ρ i t)
  have hW' : G.toPlay.W σ ρ i t ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (G.toPlay.W_le_one σ ρ i t)
  have WW := ENNReal.toReal_mono hW' (G.W_le_toPlay σ ρ i t)
  set w := excess v r t with hw
  have w0 : 0 ≤ w := le_max_right _ _
  -- it is enough to argue with real numbers
  have back : ∀ x : ℝ, 0 ≤ x → x + (G.toPlay.Pay σ ρ i t).toReal
      ≤ w * (G.toPlay.W σ ρ i t).toReal →
      ENNReal.ofReal x + G.toPlay.Pay σ ρ i t ≤ ENNReal.ofReal w * G.toPlay.W σ ρ i t := by
    intro x x0 h
    have := ENNReal.ofReal_le_ofReal h
    rwa [ENNReal.ofReal_add x0 ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hP',
      ENNReal.ofReal_mul w0, ENNReal.ofReal_toReal hW'] at this
  have stay : (G.toPlay.Pay σ ρ i t).toReal ≤ w * (G.toPlay.W σ ρ i t).toReal := by
    refine hle.trans ((mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg).trans
      (mul_le_mul_of_nonneg_left WW w0))
    exact le_max_left _ _
  have stay' : G.toPlay.Pay σ ρ i t ≤ ENNReal.ofReal w * G.toPlay.W σ ρ i t := by
    have := back 0 le_rfl (by simpa using stay)
    simpa using this
  refine ⟨stay', fun d hd hdw => ?_⟩
  rcases hd.eq_or_lt with rfl | hd
  · have H0 : G.toPlay.H σ ρ hk i 0 = 0 := by
      have : {ω : S × (Fin (k+1) → ℝ × R) | G.toPlay.M hk i ω < 0} = ∅ := by
        ext ω; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_lt]
        exact G.toPlay.M0 hk i ω
      rw [Play.H, this, measureReal_empty]
    rw [H0, mul_zero, ENNReal.ofReal_zero, zero_add]
    exact stay'
  have hwv : w = v t - r := by
    refine max_eq_left (le_of_not_gt fun h => ?_)
    have : w = 0 := max_eq_right h.le
    linarith
  have hdv : r + d < v t := by rw [hwv] at hdw; linarith
  have hH : 0 ≤ (v t - r - d) * G.H σ ρ i d := mul_nonneg (by linarith) measureReal_nonneg
  have dev := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hW) (ht.2 d hd hdv)
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hP, ENNReal.toReal_ofReal hH,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hvt, e] at dev
  rw [G.H_toPlay σ ρ hk i hd]
  refine back _ (mul_nonneg (by linarith) measureReal_nonneg) ?_
  have h2 := mul_le_mul_of_nonneg_left WW w0
  rw [hwv] at h2 ⊢
  linarith

/-- A type with `v < r` does not bid at least `r`. -/
lemma low_out (hr : 0 ≤ r) {v : ℝ → ℝ} (hvm : Measurable v) (hv0 : ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ v t)
    (hR : G.NoRegret σ ρ v) (i : Fin (k+1)) :
    ∀ᵐ ω ∂(μ σ ρ k), v (ω.2 i).1 < r → G.b i ω < r := by
  set L : Set ℝ := {t | v t < r} with hL
  have Lm : MeasurableSet L := measurableSet_lt hvm measurable_const
  have tm' : ∀ j : Fin (k+1), Measurable (fun ω : S × (Fin (k+1) → ℝ × R) => (ω.2 j).1) :=
    fun j => ((measurable_pi_apply j).comp measurable_snd).fst
  -- such a type never wins
  have q0 : ∀ l, ∀ᵐ ω ∂(μ σ ρ k), (ω.2 l).1 ∈ L → G.q l ω = 0 := by
    intro l
    have F := fubini_type σ ρ l (fun ω => ENNReal.ofReal (G.q l ω)) (G.hqm l).ennreal_ofReal
      (L.indicator 1) (measurable_one.indicator Lm)
    have z : ∫⁻ t, L.indicator 1 t * (∫⁻ ω, ENNReal.ofReal (G.q l (upd l t ω)) ∂(μ σ ρ k)) ∂τ
        = 0 := by
      refine lintegral_eq_zero_of_ae_eq_zero ?_
      filter_upwards [hR l, τ_ae_mem] with t ht t01
      by_cases hlt : t ∈ L
      · have hvr : v t < r := hlt
        obtain ⟨hle, -, -, -⟩ := G.pay_le σ ρ hr l (hv0 t t01) ht.1
        have W0 : (G.W σ ρ l t).toReal = 0 := by
          refine le_antisymm (le_of_not_gt fun hpos => ?_) ENNReal.toReal_nonneg
          have := mul_neg_of_neg_of_pos (sub_neg.2 hvr) hpos
          have := ENNReal.toReal_nonneg (a := G.toPlay.Pay σ ρ l t)
          linarith
        have : G.W σ ρ l t = 0 := by
          rcases (ENNReal.toReal_eq_zero_iff _).1 W0 with h | h
          · exact h
          · exact absurd h (ne_top_of_le_ne_top ENNReal.one_ne_top (G.W_le_one σ ρ l t))
        show _ * G.W σ ρ l t = 0
        rw [this, mul_zero]
      · simp [indicator_of_notMem hlt]
    rw [z] at F
    have m : Measurable (fun ω : S × (Fin (k+1) → ℝ × R) =>
        ENNReal.ofReal (G.q l ω) * L.indicator (1 : ℝ → ℝ≥0∞) (ω.2 l).1) :=
      (G.hqm l).ennreal_ofReal.mul ((measurable_one.indicator Lm).comp (tm' l))
    filter_upwards [(lintegral_eq_zero_iff m).1 F] with ω hω hlt
    rw [Pi.zero_apply, indicator_of_mem hlt, Pi.one_apply, mul_one, ENNReal.ofReal_eq_zero] at hω
    exact le_antisymm hω (G.hq0 _ _)
  have all : ∀ᵐ ω ∂(μ σ ρ k), (∀ j, (ω.2 j).1 ∈ L) → G.b i ω < r := by
    filter_upwards [ae_all_iff.2 q0] with ω hω hlow
    refine lt_of_not_ge fun hge => ?_
    have := G.hsale ω ⟨i, hge⟩
    rw [Finset.sum_eq_zero fun l _ => hω l (hlow l)] at this
    exact zero_ne_one this
  by_cases h0 : τ L = 0
  · have : ∀ᵐ t ∂τ, t ∉ L := measure_eq_zero_iff_ae_notMem.1 h0
    have h2 := π_ae_coord ρ (k := k) i (ν_ae_fst ρ this)
    have : ∀ᵐ ω ∂(μ σ ρ k), (ω.2 i).1 ∉ L :=
      (Measure.quasiMeasurePreserving_snd (μ := σ) (ν := π ρ k)).ae h2
    filter_upwards [this] with ω hω h
    exact absurd h hω
  have m : MeasurableSet {ω : S × (Fin (k+1) → ℝ × R) | (∀ j, (ω.2 j).1 ∈ L) → G.b i ω < r} := by
    have e : {ω : S × (Fin (k+1) → ℝ × R) | (∀ j, (ω.2 j).1 ∈ L) → G.b i ω < r}
        = (⋂ j, {ω : S × (Fin (k+1) → ℝ × R) | (ω.2 j).1 ∈ L})ᶜ ∪ {ω | G.b i ω < r} := by
      ext ω; simp only [mem_setOf_eq, mem_union, mem_compl_iff, mem_iInter]; tauto
    rw [e]
    exact (MeasurableSet.iInter fun j => tm' j Lm).compl.union
      (measurableSet_lt (G.bm i) measurable_const)
  have per : ∀ᵐ s ∂σ, ∀ᵐ y ∂(ν ρ), y.1 ∈ L → G.B i (s, y) < r := by
    unfold μ at all m
    filter_upwards [(Measure.ae_prod_iff_ae_ae m).1 all] with s hs
    set E := {y : ℝ × R | y.1 ∈ L ∧ r ≤ G.B i (s, y)} with hE
    have z : π ρ k {x | x i ∈ E ∧ ∀ j, j ≠ i → (x j).1 ∈ L} = 0 := by
      refine measure_mono_null (fun x hx => ?_) (ae_iff.1 hs)
      intro hc
      refine absurd hx.1.2 (not_le.2 (hc fun j => ?_))
      by_cases hj : j = i
      · subst hj; exact hx.1.1
      · exact hx.2 j hj
    rw [π_one ρ i Lm] at z
    have : ν ρ E = 0 := (mul_eq_zero.1 z).resolve_right (pow_ne_zero _ h0)
    refine ae_iff.2 (measure_mono_null (fun y hy => ?_) this)
    simp only [mem_setOf_eq, Classical.not_imp, not_lt] at hy
    exact hy
  have m2 : MeasurableSet {ω : S × (Fin (k+1) → ℝ × R) | (ω.2 i).1 ∈ L → G.b i ω < r} := by
    have e : {ω : S × (Fin (k+1) → ℝ × R) | (ω.2 i).1 ∈ L → G.b i ω < r}
        = {ω : S × (Fin (k+1) → ℝ × R) | (ω.2 i).1 ∈ L}ᶜ ∪ {ω | G.b i ω < r} := by
      ext ω; simp only [mem_setOf_eq, mem_union, mem_compl_iff]; tauto
    rw [e]
    exact (tm' i Lm).compl.union (measurableSet_lt (G.bm i) measurable_const)
  show ∀ᵐ ω ∂(μ σ ρ k), (ω.2 i).1 ∈ L → G.b i ω < r
  unfold μ at m2 ⊢
  refine (Measure.ae_prod_iff_ae_ae m2).2 (per.mono fun s hs => ?_)
  exact π_ae_coord ρ i (P := fun y => y.1 ∈ L → G.B i (s, y) < r) hs

end RPlay

/-- The hypotheses on the quantile function `v` of the value law and on the reserve `r`. -/
structure Values (v : ℝ → ℝ) (r : ℝ) : Prop where
  reserve : 0 ≤ r
  meas : Measurable v
  nonneg : ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ v t
  /-- `(v - r)^+ / t` is nondecreasing -/
  ratio : MonotoneOn (fun t => max (v t - r) 0 / t) (Ioo 0 1)
  /-- `(v - r)^+` has a finite mean -/
  int : IntegrableOn (fun t => max (v t - r) 0) (Ioo 0 1)
  /-- and is not identically 0 -/
  nontriv : ∃ t ∈ Ioo (0:ℝ) 1, r < v t

lemma Values.value {v : ℝ → ℝ} (h : Values v r) : Value (excess v r) where
  meas := (h.meas.sub measurable_const).max measurable_const
  nonneg _ _ := le_max_right _ _
  ratio := h.ratio
  int := h.int
  nontriv := by
    obtain ⟨t, ht, hv⟩ := h.nontriv
    exact ⟨t, ht, lt_max_of_lt_left (sub_pos.2 hv)⟩

variable (G : RPlay k r S R) (σ : Measure S) (ρ : Measure R)
  [IsProbabilityMeasure σ] [IsProbabilityMeasure ρ]

/-- **Theorem R.**  `k+1 ≥ 2` bidders, reserve `r ≥ 0`, common signal, any tie rule.  If no type
gains by staying out or by any one fixed bid above `r`, then almost surely every bidder with `v > r`
bids `r + β(type)`, `β` the usual bid for `(v - r)^+`, and every bidder with `v < r` stays out. -/
theorem reserve_bids (hk : 1 ≤ k) {v : ℝ → ℝ} (hv : Values v r) (hR : G.NoRegret σ ρ v) :
    ∀ i, ∀ᵐ ω ∂(μ σ ρ k),
      (r < v (ω.2 i).1 → G.b i ω = r + beta (excess v r) k (ω.2 i).1) ∧
      (v (ω.2 i).1 < r → G.b i ω < r) := by
  intro i
  have hw := hv.value
  have rel := bids_eq_beta G.toPlay σ ρ hk hw (G.toPlay_noRegret σ ρ hv.reserve hk hv.nonneg hR) i
  have ne : ∀ᵐ ω ∂(μ σ ρ k), (ω.2 i).1 ≠ t0 (excess v r) := by
    have h1 : ∀ᵐ t ∂τ, t ≠ t0 (excess v r) := by
      unfold τ; exact ae_restrict_of_ae (Measure.ae_ne volume _)
    exact (Measure.quasiMeasurePreserving_snd (μ := σ) (ν := π ρ k)).ae
      (π_ae_coord ρ i (ν_ae_fst ρ h1))
  filter_upwards [rel, ne, types_ae_μ (k := k) σ ρ,
    G.low_out σ ρ hv.reserve hv.meas hv.nonneg hR i] with ω h hne ht hlow
  refine ⟨fun hrv => ?_, hlow⟩
  have t01 := ht i
  have wpos : 0 < excess v r (ω.2 i).1 := lt_max_of_lt_left (sub_pos.2 hrv)
  have above : t0 (excess v r) < (ω.2 i).1 := by
    refine (lt_or_gt_of_ne hne).resolve_left fun hlt => ?_
    exact wpos.ne' (hw.zero_below t01.1 hlt)
  have bpos := hw.beta_pos hk ⟨t01.1.le, t01.2.le⟩ above
  have h' : max (G.b i ω - r) 0 = beta (excess v r) k (ω.2 i).1 := h
  rcases le_total (G.b i ω - r) 0 with hc | hc
  · rw [max_eq_right hc] at h'; exact absurd h' bpos.ne
  · rw [max_eq_left hc] at h'; linarith

/-! ### The usual regret condition -/

/-- **Theorem R under the usual condition**: for every bidder `i` and every fixed bid `c` (any
`c < r` is "out") there is a play `G'` in which `i` always bids `c`, the others as before, with its
own tie rule, and for almost every type the deviation does not pay: `v W' - Pay' ≤ v W - Pay`. -/
theorem noRegret_of_deviations (hk : 1 ≤ k) {v : ℝ → ℝ} (hv : Values v r)
    (hR : ∀ i, ∀ c : ℝ, ∃ G' : RPlay k r S R, (∀ y, G'.B i y = c) ∧
      (∀ j, j ≠ i → G'.B j = G.B j) ∧ ∀ᵐ t ∂τ,
        ENNReal.ofReal (v t) * G'.W σ ρ i t + G.Pay σ ρ i t
          ≤ ENNReal.ofReal (v t) * G.W σ ρ i t + G'.Pay σ ρ i t) :
    G.NoRegret σ ρ v := by
  intro i
  have out : ∀ᵐ t ∂τ, G.Pay σ ρ i t ≤ ENNReal.ofReal (v t) * G.W σ ρ i t := by
    obtain ⟨G', h1, -, h⟩ := hR i (r - 1)
    have q0 : ∀ ω, G'.q i ω = 0 := fun ω => by
      by_contra hq
      have := (G'.hwin i ω hq).1
      rw [h1] at this; linarith
    have W0 : ∀ t, G'.W σ ρ i t = 0 := fun t => by simp [RPlay.W, q0]
    have P0 : ∀ t, G'.Pay σ ρ i t = 0 := fun t => by simp [RPlay.Pay, q0]
    filter_upwards [h] with t ht
    rwa [W0, P0, mul_zero, zero_add, add_zero] at ht
  -- "for every `d`, almost every `t`"
  have one : ∀ d : ℝ, 0 < d → ∀ᵐ t ∂τ, r + d < v t →
      ENNReal.ofReal ((v t - r - d) * G.H σ ρ i d) + G.Pay σ ρ i t
        ≤ ENNReal.ofReal (v t) * G.W σ ρ i t := by
    intro d hd
    obtain ⟨G', h1, h2, h⟩ := hR i (r + d)
    filter_upwards [h, τ_ae_mem] with t ht t01 hdv
    have c0 : 0 ≤ r + d := by linarith [hv.reserve]
    have P' : G'.Pay σ ρ i t = ENNReal.ofReal (r + d) * G'.W σ ρ i t := by
      unfold RPlay.Pay RPlay.W
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun ω => ?_
      have : G'.b i (upd i t ω) = r + d := h1 _
      rw [this, mul_comm, ENNReal.ofReal_mul c0]
    have HW : ENNReal.ofReal (G.H σ ρ i d) ≤ G'.W σ ρ i t := by
      have hs : MeasurableSet {ω : S × (Fin (k+1) → ℝ × R) | ∀ j, j ≠ i → G.b j ω < r + d} := by
        have e : {ω : S × (Fin (k+1) → ℝ × R) | ∀ j, j ≠ i → G.b j ω < r + d}
            = ⋂ j, ⋂ (_ : j ≠ i), {ω | G.b j ω < r + d} := by
          ext; simp
        rw [e]
        exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
          measurableSet_lt (G.bm j) measurable_const
      rw [RPlay.H, ofReal_measureReal, RPlay.W, ← lintegral_indicator_one hs]
      refine lintegral_mono fun ω => ?_
      by_cases hc : ∀ j, j ≠ i → G.b j ω < r + d
      swap
      · rw [indicator_of_notMem (show ω ∉ {ω | ∀ j, j ≠ i → G.b j ω < r + d} from hc)]
        exact zero_le
      rw [indicator_of_mem (show ω ∈ {ω | ∀ j, j ≠ i → G.b j ω < r + d} from hc), Pi.one_apply]
      have hz : ∀ j, j ≠ i → G'.q j (upd i t ω) = 0 := by
        intro j hj
        by_contra hne
        have := (G'.hwin j _ hne).2 i
        have e1 : (upd i t ω).2 j = ω.2 j := by simp [upd, Function.update_of_ne hj]
        rw [h1, h2 j hj, e1] at this
        exact absurd (hc j hj) (not_lt.2 this)
      have sold : ∑ l, G'.q l (upd i t ω) = 1 :=
        G'.hsale _ ⟨i, by rw [h1]; linarith⟩
      rw [Finset.sum_eq_single i (fun j _ hj => hz j hj)
        (fun h => absurd (Finset.mem_univ i) h)] at sold
      rw [sold, ENNReal.ofReal_one]
    have hW : G'.W σ ρ i t ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (G'.W_le_one σ ρ i t)
    have hP : G'.Pay σ ρ i t ≠ ∞ := P' ▸ ENNReal.mul_ne_top ENNReal.ofReal_ne_top hW
    have e : ENNReal.ofReal (v t) * G'.W σ ρ i t
        = ENNReal.ofReal (v t - r - d) * G'.W σ ρ i t + G'.Pay σ ρ i t := by
      rw [P', ← add_mul, ← ENNReal.ofReal_add (by linarith) c0]
      congr 2; ring
    rw [e, add_right_comm] at ht
    have h3 := (ENNReal.add_le_add_iff_right hP).1 ht
    refine le_trans (add_le_add ?_ le_rfl) h3
    rw [ENNReal.ofReal_mul (by linarith)]
    exact mul_le_mul_right HW _
  have rat : ∀ᵐ t ∂τ, ∀ q : ℚ, (0:ℝ) < q → r + q < v t →
      ENNReal.ofReal ((v t - r - q) * G.H σ ρ i q) + G.Pay σ ρ i t
        ≤ ENNReal.ofReal (v t) * G.W σ ρ i t := by
    rw [ae_all_iff]; intro q
    by_cases hq : (0:ℝ) < q
    · filter_upwards [one q hq] with t ht _ using ht
    · exact Eventually.of_forall fun _ h => absurd h hq
  filter_upwards [rat, out, τ_ae_mem] with t ht ho t01
  refine ⟨ho, fun d hd hdv => ?_⟩
  have hW : G.W σ ρ i t ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (G.W_le_one σ ρ i t)
  have hvW : ENNReal.ofReal (v t) * G.W σ ρ i t ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hW
  have hP : G.Pay σ ρ i t ≠ ∞ := ne_top_of_le_ne_top hvW ho
  set A := (ENNReal.ofReal (v t) * G.W σ ρ i t).toReal - (G.Pay σ ρ i t).toReal with hA
  have iff : ∀ x : ℝ, 0 ≤ x → (ENNReal.ofReal x + G.Pay σ ρ i t
      ≤ ENNReal.ofReal (v t) * G.W σ ρ i t ↔ x ≤ A) := by
    intro x x0
    rw [← ENNReal.toReal_le_toReal (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, hP⟩) hvW,
      ENNReal.toReal_add ENNReal.ofReal_ne_top hP, ENNReal.toReal_ofReal x0, hA, le_sub_iff_add_le]
  have gap : 0 < v t - r - d := by linarith
  refine (iff ((v t - r - d) * G.H σ ρ i d) (mul_nonneg gap.le measureReal_nonneg)).2 ?_
  by_contra hc
  push Not at hc
  have h1 : A / (v t - r - d) < G.toPlay.H σ ρ hk i d := by
    rw [G.H_toPlay σ ρ hk i hd, div_lt_iff₀' gap]; exact hc
  obtain ⟨d0, hd0, h0⟩ := H_left G.toPlay σ ρ hk i h1
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt hd0 hd)
  have q0 : (0:ℝ) < q := (le_max_right _ _).trans_lt hq1
  have h2 : A / (v t - r - d) < G.H σ ρ i q := by
    rw [← G.H_toPlay σ ρ hk i q0]
    exact h0.trans_le (H_mono G.toPlay σ ρ hk i ((le_max_left _ _).trans hq1.le))
  have h3 := ht q q0 (by linarith)
  replace h3 := (iff ((v t - r - q) * G.H σ ρ i q)
    (mul_nonneg (by linarith) measureReal_nonneg)).1 h3
  rw [div_lt_iff₀' gap] at h2
  have h4 : (v t - r - d) * G.H σ ρ i q ≤ (v t - r - q) * G.H σ ρ i q :=
    mul_le_mul_of_nonneg_right (by linarith) measureReal_nonneg
  linarith

/-- Theorem R with the usual regret condition as hypothesis. -/
theorem reserve_bids_of_deviations (hk : 1 ≤ k) {v : ℝ → ℝ} (hv : Values v r)
    (hR : ∀ i, ∀ c : ℝ, ∃ G' : RPlay k r S R, (∀ y, G'.B i y = c) ∧
      (∀ j, j ≠ i → G'.B j = G.B j) ∧ ∀ᵐ t ∂τ,
        ENNReal.ofReal (v t) * G'.W σ ρ i t + G.Pay σ ρ i t
          ≤ ENNReal.ofReal (v t) * G.W σ ρ i t + G'.Pay σ ρ i t) :
    ∀ i, ∀ᵐ ω ∂(μ σ ρ k),
      (r < v (ω.2 i).1 → G.b i ω = r + beta (excess v r) k (ω.2 i).1) ∧
      (v (ω.2 i).1 < r → G.b i ω < r) :=
  reserve_bids G σ ρ hk hv (noRegret_of_deviations G σ ρ hk hv hR)

/-! ### Non-vacuity -/

/-- **Non-vacuity.**  For all admissible `v`, `r`: the usual equilibrium with reserve (out if
`v ≤ r`, else `r + β(type)`, ties split evenly) satisfies the hypothesis of Theorem R. -/
theorem reserve_usual (hk : 1 ≤ k) {v : ℝ → ℝ} (hv : Values v r) :
    ∃ G : RPlay k r S R, (∀ i y, G.B i y = if r < v y.2.1
        then r + beta (excess v r) k (max 0 (min y.2.1 1)) else r - 1) ∧
      G.NoRegret σ ρ v := by
  have hw := hv.value
  set w := excess v r with hwdef
  set cl : ℝ → ℝ := fun x => max 0 (min x 1) with hcl
  have clI : ∀ x, cl x ∈ Icc (0:ℝ) 1 := fun x =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have clid : ∀ x ∈ Ioo (0:ℝ) 1, cl x = x := fun x hx => by
    simp only [hcl]; rw [min_eq_left hx.2.le, max_eq_right hx.1.le]
  have hbc : Continuous (fun x : ℝ => beta w k (cl x)) :=
    (hw.beta_cont hk).comp_continuous (by fun_prop) clI
  set Br : S × (ℝ × R) → ℝ := fun y => if r < v y.2.1 then r + beta w k (cl y.2.1) else r - 1
    with hBr
  have Bm : Measurable Br := by
    have m : Measurable (fun y : S × (ℝ × R) => y.2.1) := measurable_fst.comp measurable_snd
    exact Measurable.ite (measurableSet_lt measurable_const (hv.meas.comp m))
      (measurable_const.add (hbc.measurable.comp m)) measurable_const
  have b0 : ∀ y : S × (ℝ × R), 0 ≤ beta w k (cl y.2.1) := fun y =>
    hw.beta_nonneg hk (clI _).1 (clI _).2
  have Bge : ∀ y, r - 1 ≤ Br y := fun y => by
    simp only [hBr]; split
    · linarith [b0 y]
    · exact le_rfl
  -- the even tie rule; shifting all bids does not change it
  set P : Play k S R := mkPlay (fun _ y => Br y - (r - 1)) (fun _ => Bm.sub measurable_const)
    (fun _ y => sub_nonneg.2 (Bge y)) with hP
  have eT : ∀ i ω, P.q i ω = evenTie (fun _ => Br) i ω := fun i ω => by
    show evenTie (fun _ y => Br y - (r - 1)) i ω = _
    unfold evenTie
    simp only [sub_le_sub_iff_right]
  set q : Fin (k+1) → S × (Fin (k+1) → ℝ × R) → ℝ := fun i ω =>
    if r ≤ Br (ω.1, ω.2 i) then P.q i ω else 0 with hq
  have qle : ∀ i ω, q i ω ≤ P.q i ω := fun i ω => by
    simp only [hq]; split
    · exact le_rfl
    · exact P.hq0 i ω
  have top : ∀ i ω, P.q i ω ≠ 0 → ∀ j, Br (ω.1, ω.2 j) ≤ Br (ω.1, ω.2 i) := fun i ω h j => by
    have := P.hqw i ω h j
    change Br (ω.1, ω.2 j) - (r - 1) ≤ Br (ω.1, ω.2 i) - (r - 1) at this
    linarith
  set G : RPlay k r S R :=
    { B := fun _ => Br
      hBm := fun _ => Bm
      q := q
      hqm := fun i => by
        refine Measurable.ite (measurableSet_le measurable_const (Bm.comp
          (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))))
          (P.hqm i) measurable_const
      hq0 := fun i ω => by
        simp only [hq]; split
        · exact P.hq0 i ω
        · exact le_rfl
      hq1 := fun ω => (Finset.sum_le_sum fun i _ => qle i ω).trans_eq (P.hq1 ω)
      hsale := fun ω ⟨j, hj⟩ => by
        rw [← P.hq1 ω]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [hq]
        split
        · rfl
        · rename_i h
          refine (?_ : P.q i ω = 0).symm
          by_contra hne
          exact h (hj.trans (top i ω hne j))
      hwin := fun i ω h => by
        simp only [hq] at h
        split at h
        · rename_i hb
          exact ⟨hb, top i ω h⟩
        · exact absurd rfl h } with hG
  refine ⟨G, fun _ _ => rfl, fun i => ?_⟩
  obtain ⟨G0, hB0, hq0, hR0⟩ := usual_noRegret (S := S) (R := R) σ ρ hk hw
  -- at types in (0,1) other than `t0`, the two plays agree
  have val : ∀ x ∈ Ioo (0:ℝ) 1, x ≠ t0 w → ∀ y : S × (ℝ × R), y.2.1 = x →
      (t0 w < x → r < v x ∧ Br y = r + beta w k x ∧ 0 < beta w k x) ∧
      (x < t0 w → v x ≤ r ∧ Br y = r - 1 ∧ beta w k x = 0) := by
    intro x hx _ y hy
    constructor
    · intro h
      have wp := hw.pos_above hx h
      have rv : r < v x := by
        refine lt_of_not_ge fun hc => ?_
        have : w x = 0 := max_eq_right (sub_nonpos.2 hc)
        exact wp.ne' this
      refine ⟨rv, ?_, hw.beta_pos hk ⟨hx.1.le, hx.2.le⟩ h⟩
      simp only [hBr, hy, if_pos rv, clid x hx]
    · intro h
      have wz : max (v x - r) 0 = 0 := hw.zero_below hx.1 h
      have rv : v x ≤ r := sub_nonpos.1 (wz ▸ le_max_left _ _)
      refine ⟨rv, ?_, hw.beta_below hk hx.2.le h.le⟩
      simp only [hBr, hy, if_neg (not_lt.2 rv)]
  have tne : ∀ᵐ t ∂τ, t ≠ t0 w := by
    unfold τ; exact ae_restrict_of_ae (Measure.ae_ne volume _)
  have types : ∀ᵐ ω ∂(μ σ ρ k), ∀ j, (ω.2 j).1 ∈ Ioo (0:ℝ) 1 ∧ (ω.2 j).1 ≠ t0 w := by
    have h3 : ∀ᵐ x ∂τ, x ∈ Ioo (0:ℝ) 1 ∧ x ≠ t0 w := by
      filter_upwards [τ_ae_mem, tne] with t h1 h2 using ⟨h1, h2⟩
    have h4 : ∀ᵐ x ∂(π ρ k), ∀ j, (x j).1 ∈ Ioo (0:ℝ) 1 ∧ (x j).1 ≠ t0 w :=
      ae_all_iff.2 fun j => π_ae_coord ρ j
        (ν_ae_fst ρ (P := fun x => x ∈ Ioo (0:ℝ) 1 ∧ x ≠ t0 w) h3)
    unfold μ
    exact (Measure.quasiMeasurePreserving_snd (μ := σ) (ν := π ρ k)).ae h4
  filter_upwards [hR0 i, τ_ae_mem, tne] with t h0 t01 hne
  have pt : ∀ᵐ ω ∂(μ σ ρ k),
      (t0 w < t → G.q i (upd i t ω) = G0.q i (upd i t ω) ∧
        G.b i (upd i t ω) = r + beta w k t ∧ G0.b i (upd i t ω) = beta w k t) ∧
      (t < t0 w → G.q i (upd i t ω) = 0) := by
    filter_upwards [types] with ω hω
    set ω' := upd i t ω with hω'
    have ty : ∀ j, (ω'.2 j).1 ∈ Ioo (0:ℝ) 1 ∧ (ω'.2 j).1 ≠ t0 w := by
      intro j
      by_cases hj : j = i
      · subst hj
        have : (ω'.2 j).1 = t := by simp [hω', upd]
        rw [this]; exact ⟨t01, hne⟩
      · have : ω'.2 j = ω.2 j := by simp [hω', upd, Function.update_of_ne hj]
        rw [this]; exact hω j
    have ti : (ω'.2 i).1 = t := by simp [hω', upd]
    have vi := val t t01 hne (ω'.1, ω'.2 i) ti
    constructor
    · intro h
      obtain ⟨_, bi, bp⟩ := vi.1 h
      have rb : r ≤ Br (ω'.1, ω'.2 i) := by rw [bi]; linarith
      have U : ∀ j, usualB w k (ω'.1, ω'.2 j) = beta w k (ω'.2 j).1 := fun j => by
        show beta w k (cl (ω'.2 j).1) = _
        rw [clid _ (ty j).1]
      refine ⟨?_, bi, ?_⟩
      swap
      · show G0.B i (ω'.1, ω'.2 i) = _
        rw [hB0, U, ti]
      have iff : (∀ j, Br (ω'.1, ω'.2 j) ≤ Br (ω'.1, ω'.2 i)) ↔
          ∀ j, beta w k (ω'.2 j).1 ≤ beta w k t := by
        refine forall_congr' fun j => ?_
        have vj := val (ω'.2 j).1 (ty j).1 (ty j).2 (ω'.1, ω'.2 j) rfl
        rcases lt_or_gt_of_ne (ty j).2 with c | c
        · obtain ⟨_, bj, bz⟩ := vj.2 c
          rw [bi, bj, bz]
          exact ⟨fun _ => bp.le, fun _ => by linarith⟩
        · obtain ⟨_, bj, _⟩ := vj.1 c
          rw [bi, bj, add_le_add_iff_left]
      have iffj : ∀ l, (∀ j, beta w k (ω'.2 j).1 ≤ beta w k t) →
          ((∀ j, Br (ω'.1, ω'.2 j) ≤ Br (ω'.1, ω'.2 l)) ↔
            ∀ j, beta w k (ω'.2 j).1 ≤ beta w k (ω'.2 l).1) := by
        intro l _
        have vl := val (ω'.2 l).1 (ty l).1 (ty l).2 (ω'.1, ω'.2 l) rfl
        have eqv : ∀ j, t0 w < (ω'.2 l).1 → (Br (ω'.1, ω'.2 j) ≤ Br (ω'.1, ω'.2 l) ↔
            beta w k (ω'.2 j).1 ≤ beta w k (ω'.2 l).1) := by
          intro j cl'
          obtain ⟨_, bl, bpl⟩ := vl.1 cl'
          have vj := val (ω'.2 j).1 (ty j).1 (ty j).2 (ω'.1, ω'.2 j) rfl
          rcases lt_or_gt_of_ne (ty j).2 with c | c
          · obtain ⟨_, bj, bz⟩ := vj.2 c
            rw [bl, bj, bz]
            exact ⟨fun _ => bpl.le, fun _ => by linarith⟩
          · obtain ⟨_, bj, _⟩ := vj.1 c
            rw [bl, bj, add_le_add_iff_left]
        rcases lt_or_gt_of_ne (ty l).2 with c | c
        · obtain ⟨_, bl, bz⟩ := vl.2 c
          constructor
          · intro h2
            have := h2 i
            rw [bi, bl] at this; linarith
          · intro h2
            have := h2 i
            rw [ti, bz] at this; linarith
        · exact forall_congr' fun j => eqv j c
      show q i ω' = G0.q i ω'
      rw [hq0]
      simp only [hq, if_pos rb]
      rw [eT]
      unfold evenTie
      simp only [U]
      by_cases hm : ∀ j, beta w k (ω'.2 j).1 ≤ beta w k t
      · have e : Finset.univ.filter (fun l => ∀ j, Br (ω'.1, ω'.2 j) ≤ Br (ω'.1, ω'.2 l))
            = Finset.univ.filter (fun l => ∀ j, beta w k (ω'.2 j).1 ≤ beta w k (ω'.2 l).1) :=
          Finset.filter_congr fun l _ => iffj l hm
        have m1 : ∀ j, beta w k (ω'.2 j).1 ≤ beta w k (ω'.2 i).1 := by rw [ti]; exact hm
        rw [e, if_pos (Finset.mem_filter.2 ⟨Finset.mem_univ i, m1⟩)]
      · have m1 : ¬ ∀ j, beta w k (ω'.2 j).1 ≤ beta w k (ω'.2 i).1 := by rw [ti]; exact hm
        have m2 : ¬ ∀ j, Br (ω'.1, ω'.2 j) ≤ Br (ω'.1, ω'.2 i) := fun h => hm (iff.1 h)
        rw [if_neg (fun h => m2 (Finset.mem_filter.1 h).2),
          if_neg (fun h => m1 (Finset.mem_filter.1 h).2)]
    · intro h
      obtain ⟨_, bi, _⟩ := vi.2 h
      have : ¬ r ≤ Br (ω'.1, ω'.2 i) := by rw [bi]; linarith
      show q i ω' = 0
      simp only [hq, if_neg this]
  have vt := hv.nonneg t t01
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have P0 : G.Pay σ ρ i t = 0 := by
      refine lintegral_eq_zero_of_ae_eq_zero (pt.mono fun ω hω => ?_)
      simp [hω.2 hlt]
    refine ⟨P0 ▸ zero_le, fun d hd hdv => ?_⟩
    have := (val t t01 hne (Classical.choice (nonempty_of_isProbabilityMeasure σ),
      (t, Classical.choice (nonempty_of_isProbabilityMeasure ρ))) rfl).2 hlt
    linarith [this.1]
  have rv : r < v t := ((val t t01 hne (Classical.choice (nonempty_of_isProbabilityMeasure σ),
      (t, Classical.choice (nonempty_of_isProbabilityMeasure ρ))) rfl).1 hgt).1
  have wt : w t = v t - r := max_eq_left (sub_nonneg.2 rv.le)
  have bt0 : 0 ≤ beta w k t := hw.beta_nonneg hk t01.1.le t01.2.le
  have eW : G.W σ ρ i t = G0.W σ ρ i t := by
    refine lintegral_congr_ae (pt.mono fun ω hω => ?_)
    show ENNReal.ofReal (G.q i (upd i t ω)) = ENNReal.ofReal (G0.q i (upd i t ω))
    rw [(hω.1 hgt).1]
  have m0 : Measurable (fun ω : S × (Fin (k+1) → ℝ × R) => ENNReal.ofReal (G.q i (upd i t ω))) :=
    ((G.hqm i).comp ((upd_meas i).comp (measurable_prodMk_left (x := t)))).ennreal_ofReal
  have eP : G.Pay σ ρ i t = G0.Pay σ ρ i t + ENNReal.ofReal r * G.W σ ρ i t := by
    unfold RPlay.Pay RPlay.W Play.Pay
    rw [← lintegral_const_mul _ m0, ← lintegral_add_right _ (m0.const_mul _)]
    refine lintegral_congr_ae (pt.mono fun ω hω => ?_)
    obtain ⟨e1, e2, e3⟩ := hω.1 hgt
    dsimp only
    rw [e2, e3, ← e1, ← ENNReal.ofReal_mul hv.reserve, ← ENNReal.ofReal_add
      (mul_nonneg (G.hq0 _ _) bt0) (mul_nonneg hv.reserve (G.hq0 _ _))]
    congr 1; ring
  have hW : G0.W σ ρ i t ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (G0.W_le_one σ ρ i t)
  have eV : ENNReal.ofReal (v t) * G0.W σ ρ i t
      = ENNReal.ofReal (w t) * G0.W σ ρ i t + ENNReal.ofReal r * G0.W σ ρ i t := by
    rw [← add_mul, ← ENNReal.ofReal_add (hw.nonneg t t01) hv.reserve, wt, sub_add_cancel]
  refine ⟨?_, fun d hd hdv => ?_⟩
  · rw [eP, eW, eV]; exact add_le_add h0.1 le_rfl
  have dw : d < w t := by rw [wt]; linarith
  have eH : G.H σ ρ i d = G0.H σ ρ hk i d := by
    refine measureReal_congr (eventuallyEq_set.2 (types.mono fun ω hω => ?_))
    show (∀ j, j ≠ i → G.b j ω < r + d) ↔ G0.M hk i ω < d
    simp only [Play.M, Finset.sup'_lt_iff, Finset.mem_erase, Finset.mem_univ, and_true]
    refine forall₂_congr fun j _ => ?_
    have e0 : G0.b j ω = beta w k (ω.2 j).1 := by
      show G0.B j (ω.1, ω.2 j) = _
      rw [hB0]
      show beta w k (cl (ω.2 j).1) = _
      rw [clid _ (hω j).1]
    have vj := val (ω.2 j).1 (hω j).1 (hω j).2 (ω.1, ω.2 j) rfl
    show Br (ω.1, ω.2 j) < r + d ↔ _
    rw [e0]
    rcases lt_or_gt_of_ne (hω j).2 with c | c
    · obtain ⟨_, bj, bz⟩ := vj.2 c
      rw [bj, bz]
      exact ⟨fun _ => hd, fun _ => by linarith⟩
    · obtain ⟨_, bj, _⟩ := vj.1 c
      rw [bj, add_lt_add_iff_left]
  have e : v t - r - d = w t - d := by rw [wt]
  rw [eP, eW, eV, eH, e, ← add_assoc]
  exact add_le_add (h0.2 d hd.le dw) le_rfl

/-- Uniform values on `[0,1]`, reserve `r ∈ (0,1)`. -/
lemma values_uniform01 {r : ℝ} (h0 : 0 < r) (h1 : r < 1) : Values (fun t : ℝ => t) r where
  reserve := h0.le
  meas := measurable_id
  nonneg t ht := ht.1.le
  ratio a ha b hb hab := by
    have e : ∀ x : ℝ, 0 < x → max (x - r) 0 / x = max (1 - r / x) 0 := fun x hx => by
      rw [← max_div_div_right hx.le, zero_div, sub_div, div_self hx.ne']
    simp only
    rw [e a ha.1, e b hb.1]
    exact max_le_max (sub_le_sub_left (div_le_div_of_nonneg_left h0.le ha.1 hab) 1) le_rfl
  int := (show Continuous (fun t : ℝ => max (t - r) 0) by fun_prop).integrableOn_Icc.mono_set
    (Ioo_subset_Icc_self (a := (0:ℝ)) (b := 1))
  nontriv := ⟨(r+1)/2, ⟨by linarith, by linarith⟩, by linarith⟩

/-- Uniform values on `[1,2]`, reserve 1. -/
lemma values_uniform12 : Values (fun t : ℝ => 1 + t) 1 where
  reserve := zero_le_one
  meas := measurable_const.add measurable_id
  nonneg t ht := by linarith [ht.1]
  ratio a ha b hb _ := by
    simp only [add_sub_cancel_left]
    rw [max_eq_left ha.1.le, max_eq_left hb.1.le, div_self ha.1.ne', div_self hb.1.ne']
  int := (show Continuous (fun t : ℝ => max (1 + t - 1) 0) by fun_prop).integrableOn_Icc.mono_set
    (Ioo_subset_Icc_self (a := (0:ℝ)) (b := 1))
  nontriv := ⟨1/2, ⟨by norm_num, by norm_num⟩, by norm_num⟩

/-- Uniform on `[0,1]`: a play satisfying all hypotheses exists, and it bids as Theorem R says. -/
theorem uniform01_nonvacuous (hk : 1 ≤ k) {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    ∃ G : RPlay k r S R, G.NoRegret σ ρ (fun t => t) ∧ ∀ i, ∀ᵐ ω ∂(μ σ ρ k),
      (r < (ω.2 i).1 → G.b i ω = r + beta (excess (fun t => t) r) k (ω.2 i).1) ∧
      ((ω.2 i).1 < r → G.b i ω < r) := by
  obtain ⟨G, -, hG⟩ := reserve_usual (S := S) (R := R) σ ρ hk (values_uniform01 h0 h1)
  exact ⟨G, hG, reserve_bids G σ ρ hk (values_uniform01 h0 h1) hG⟩

/-- Uniform on `[1,2]` with reserve 1: everybody bids `1 + k/(k+1) · type`. -/
theorem uniform12_nonvacuous (hk : 1 ≤ k) :
    ∃ G : RPlay k 1 S R, G.NoRegret σ ρ (fun t => 1 + t) ∧ ∀ i, ∀ᵐ ω ∂(μ σ ρ k),
      G.b i ω = 1 + (k:ℝ)/(k+1) * (ω.2 i).1 := by
  obtain ⟨G, -, hG⟩ := reserve_usual (S := S) (R := R) σ ρ hk values_uniform12
  refine ⟨G, hG, fun i => ?_⟩
  filter_upwards [reserve_bids G σ ρ hk values_uniform12 hG i, types_ae_μ (k := k) σ ρ]
    with ω h ht
  have h0 : (0:ℝ) < (ω.2 i).1 := (ht i).1
  rw [h.1 (by linarith)]
  have e := integral_Ioo_pow (k := k+1) (by omega) h0.le
  rw [zero_pow (Nat.succ_ne_zero k), sub_zero, integral_const_mul, Nat.add_sub_cancel] at e
  have e2 : ∫ x in Ioo 0 (ω.2 i).1, x^(k-1) * excess (fun t => 1 + t) 1 x
      = ∫ x in Ioo 0 (ω.2 i).1, x^k :=
    setIntegral_congr_fun measurableSet_Ioo (fun x hx => by
      simp only [excess, add_sub_cancel_left]
      rw [max_eq_left hx.1.le, ← pow_succ, Nat.sub_add_cancel hk])
  have e3 : ∫ x in Ioo 0 (ω.2 i).1, x^k = (ω.2 i).1^(k+1) / (k+1) := by
    rw [eq_div_iff (by positivity), mul_comm]; exact_mod_cast e
  unfold beta
  rw [e2, e3, pow_succ]
  have := h0.ne'
  field_simp

/-! ### Control: the condition on `(v - r)^+ / t` cannot be dropped -/

/-- Reserve 1, common known value 2, three bidders bidding 2, 2 and 1: nobody regrets, and the third
does not bid `r + β = 2`. -/
theorem control_reserve :
    ∃ G : RPlay 2 1 Unit Unit,
      G.NoRegret (Measure.dirac ()) (Measure.dirac ()) (fun _ => 2) ∧
      ¬ ∀ᵐ ω ∂(μ (Measure.dirac ()) (Measure.dirac ()) 2),
        G.b 2 ω = 1 + beta (excess (fun _ => 2) 1) 2 (ω.2 2).1 := by
  set B : Fin (2+1) → Unit × (ℝ × Unit) → ℝ := fun i _ => if i = 2 then 1 else 2 with hB
  set P : Play 2 Unit Unit := mkPlay B (fun _ => measurable_const)
    (fun i _ => by simp only [hB]; split <;> norm_num) with hP
  have B1 : ∀ i y, 1 ≤ B i y := fun i y => by simp only [hB]; split <;> norm_num
  have B2 : ∀ i y, B i y ≤ 2 := fun i y => by simp only [hB]; split <;> norm_num
  set G : RPlay 2 1 Unit Unit :=
    { B := B
      hBm := P.hBm
      q := P.q
      hqm := P.hqm
      hq0 := P.hq0
      hq1 := fun ω => (P.hq1 ω).le
      hsale := fun ω _ => P.hq1 ω
      hwin := fun i ω h => ⟨B1 i (ω.1, ω.2 i), P.hqw i ω h⟩ } with hG
  refine ⟨G, fun i => Eventually.of_forall fun t => ?_, fun h => ?_⟩
  · have hu : G.Pay (Measure.dirac ()) (Measure.dirac ()) i t
        ≤ ENNReal.ofReal 2 * G.W (Measure.dirac ()) (Measure.dirac ()) i t := by
      unfold RPlay.Pay RPlay.W
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun ω => ?_
      rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), mul_comm (2:ℝ)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (B2 i ((upd i t ω).1, (upd i t ω).2 i)) (G.hq0 _ _))
    refine ⟨hu, fun d hd hdv => ?_⟩
    have H0 : G.H (Measure.dirac ()) (Measure.dirac ()) i d = 0 := by
      have : {ω : Unit × (Fin (2+1) → ℝ × Unit) | ∀ j, j ≠ i → G.b j ω < 1 + d} = ∅ := by
        ext ω
        simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
        intro hc
        have other : ∀ i : Fin 3, ∃ j : Fin 3, j ≠ i ∧ j ≠ 2 := by decide
        obtain ⟨j, hj, hj2⟩ := other i
        have h1 := hc j hj
        have : G.b j ω = 2 := by
          show (if j = 2 then (1:ℝ) else 2) = 2
          rw [if_neg hj2]
        linarith
      rw [RPlay.H, this, measureReal_empty]
    rw [H0, mul_zero, ENNReal.ofReal_zero, zero_add]
    exact hu
  · have hbeta : ∀ t ∈ Ioo (0:ℝ) 1, beta (excess (fun _ => 2) 1) 2 t = 1 := by
      intro t ht
      have e := integral_Ioo_pow (k := 2) one_le_two ht.1.le
      rw [zero_pow two_ne_zero, sub_zero, integral_const_mul] at e
      have w1 : excess (fun _ => (2:ℝ)) 1 = fun _ => 1 := by
        funext x; unfold excess; norm_num
      unfold beta
      rw [w1]
      simp only [mul_one]
      rw [div_mul_eq_mul_div, e, div_self (pow_ne_zero _ ht.1.ne')]
    have : ∀ᵐ ω ∂(μ (Measure.dirac ()) (Measure.dirac ()) 2), False := by
      filter_upwards [h, types_ae_μ (k := 2) (Measure.dirac ()) (Measure.dirac ())] with ω hω ht
      rw [hbeta _ (ht 2)] at hω
      have : G.b 2 ω = 1 := by
        show (if (2 : Fin 3) = 2 then (1:ℝ) else 2) = 1
        exact if_pos rfl
      rw [this] at hω
      norm_num at hω
    exact Filter.eventually_false_iff_eq_bot.1 this |> (ae_neBot.2
      (IsProbabilityMeasure.ne_zero _)).ne

/-! ### A sufficient condition with a density -/

/-- If `v` is nondecreasing, `F (v t) = t`, and above `r` the distribution function `F` has a
positive derivative `f` with `x - F x / f x ≤ r`, then `(v - r)^+ / t` is nondecreasing. -/
lemma ratio_of_density {v F f : ℝ → ℝ} {r : ℝ} (hmono : MonotoneOn v (Ioo 0 1))
    (hFv : ∀ t ∈ Ioo (0:ℝ) 1, F (v t) = t)
    (hF : ∀ s ∈ Ioo (0:ℝ) 1, ∀ t ∈ Ioo (0:ℝ) 1, ∀ x ∈ Icc (v s) (v t), r < x →
      HasDerivAt F (f x) x ∧ 0 < f x ∧ x - F x / f x ≤ r) :
    MonotoneOn (fun t => max (v t - r) 0 / t) (Ioo 0 1) := by
  intro s hs t ht hst
  simp only
  rcases le_or_gt (v s) r with h | h
  · rw [max_eq_right (sub_nonpos.2 h), zero_div]
    exact div_nonneg (le_max_right _ _) ht.1.le
  have vst := hmono hs ht hst
  have ht' : r < v t := h.trans_le vst
  have anti : AntitoneOn (fun x => F x / (x - r)) (Icc (v s) (v t)) := by
    have d : ∀ x ∈ Icc (v s) (v t), HasDerivAt (fun x => F x / (x - r))
        ((f x * (x - r) - F x * 1) / (x - r)^2) x := fun x hx =>
      (hF s hs t ht x hx (h.trans_le hx.1)).1.div ((hasDerivAt_id x).sub_const r)
        (sub_pos.2 (h.trans_le hx.1)).ne'
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun x => (f x * (x - r) - F x * 1) / (x - r)^2)
      (convex_Icc _ _)
      (fun x hx => (d x hx).continuousAt.continuousWithinAt)
      (fun x hx => (d x (interior_subset hx)).hasDerivWithinAt) fun x hx => ?_
    have hx' := interior_subset hx
    obtain ⟨_, fp, h3⟩ := hF s hs t ht x hx' (h.trans_le hx'.1)
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
    have : x - r ≤ F x / f x := by linarith
    rw [le_div_iff₀ fp] at this
    linarith
  have := anti (left_mem_Icc.2 vst) (right_mem_Icc.2 vst) vst
  simp only [hFv s hs, hFv t ht] at this
  rw [div_le_div_iff₀ (sub_pos.2 ht') (sub_pos.2 h)] at this
  rw [max_eq_left (sub_nonneg.2 h.le), max_eq_left (sub_nonneg.2 ht'.le),
    div_le_div_iff₀ hs.1 ht.1]
  linarith

end B73R

#print axioms B73.bids_eq_beta
#print axioms B73R.reserve_bids
#print axioms B73R.noRegret_of_deviations
#print axioms B73R.reserve_bids_of_deviations
#print axioms B73R.reserve_usual
#print axioms B73R.uniform01_nonvacuous
#print axioms B73R.uniform12_nonvacuous
#print axioms B73R.control_reserve
#print axioms B73R.ratio_of_density
