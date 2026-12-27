/-
Conjecture 1 of Chen, Liu, Liu, Wang, "Ordering and inequalities for mixtures on risk aggregation"
(arXiv:2007.12338v2), in its weakest form (iii), is false for every n ≥ 2.
-/
import Mathlib

open MeasureTheory Set
open scoped ENNReal

namespace QuantileMixture

variable {n : ℕ}

/-- The aggregation set: laws of `X₁ + ⋯ + Xₙ` over all couplings with `Xᵢ ∼ F i`. -/
def D (F : Fin n → Measure ℝ) : Set (Measure ℝ) :=
  {ν | ∃ π : Measure (Fin n → ℝ), IsProbabilityMeasure π ∧
    (∀ i, π.map (fun x => x i) = F i) ∧ π.map (fun x => ∑ i, x i) = ν}

/-- Uniform law on `[0, b]`. -/
noncomputable def U (b : ℝ) : Measure ℝ := (ENNReal.ofReal b)⁻¹ • volume.restrict (Icc 0 b)

/-- The marginal: `(1 - 1/n) U[0, ε] + (1/n) U[0, 1]`. -/
noncomputable def F (n : ℕ) (ε : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - 1 / n) • U ε + ENNReal.ofReal (1 / n) • U 1

lemma U_prob {b : ℝ} (hb : 0 < b) : IsProbabilityMeasure (U b) := by
  constructor
  simp only [U, smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
    smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by simpa using hb) ENNReal.ofReal_ne_top

lemma U_real_Ioi {b t : ℝ} (hb : 0 < b) (ht : 0 ≤ t) (htb : t ≤ b) :
    (U b).real (Ioi t) = 1 - t / b := by
  have h : Ioi t ∩ Icc 0 b = Ioc t b := by
    ext x; simp only [mem_inter_iff, mem_Ioi, mem_Icc, mem_Ioc]
    constructor
    · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith, h2⟩
  rw [Measure.real, U, smul_apply, Measure.restrict_apply measurableSet_Ioi, h,
    Real.volume_Ioc, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hb.le, ENNReal.toReal_ofReal (by linarith)]
  field_simp

lemma F_prob (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) : IsProbabilityMeasure (F n ε) := by
  have := U_prob hε
  have := U_prob one_pos
  have h1 : (1 : ℝ) / n ≤ 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [div_le_one (by linarith)]; exact this
  constructor
  rw [F, add_apply, smul_apply, smul_apply, measure_univ, measure_univ,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add (by linarith) (by positivity)]
  norm_num

lemma F_real (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) (s : Set ℝ) :
    (F n ε).real s = (1 - 1 / n) * (U ε).real s + (1 / n) * (U 1).real s := by
  have := U_prob hε
  have := U_prob one_pos
  have h1 : (1 : ℝ) / n ≤ 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [div_le_one (by linarith)]; exact this
  have f1 : (ENNReal.ofReal (1 - 1 / n) • U ε) s ≠ ∞ := by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have f2 : (ENNReal.ofReal (1 / n) • U 1) s ≠ ∞ := by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  rw [F, measureReal_add_apply f1 f2, measureReal_ennreal_smul_apply, measureReal_ennreal_smul_apply,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by positivity)]

/-! ### Upper bound: every coupling of `n` copies of `F` -/

lemma pointwise (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) (hnε : n * ε < 1) (x : Fin n → ℝ) :
    ({y : Fin n → ℝ | n * ε < ∑ i, y i}.indicator 1 x : ℝ)
      + {y : Fin n → ℝ | 1 < ∑ i, y i}.indicator 1 x
      ≤ ∑ i, ({y : Fin n → ℝ | ε < y i}.indicator 1 x : ℝ)
        + ∑ i, ({y : Fin n → ℝ | 1 - (n - 1) * ε < y i}.indicator 1 x : ℝ) := by
  classical
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  simp only [indicator_apply, mem_ofPred_eq, Pi.one_apply]
  have nn : ∀ (p : Fin n → Prop) [DecidablePred p], (0:ℝ) ≤ ∑ i, (if p i then (1:ℝ) else 0) :=
    fun p _ => Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
  have one : ∀ (p : Fin n → Prop) [DecidablePred p] (i), p i →
      (1:ℝ) ≤ ∑ i, (if p i then (1:ℝ) else 0) := by
    intro p _ i hi
    refine le_trans ?_ (Finset.single_le_sum (fun j _ => by split_ifs <;> norm_num)
      (Finset.mem_univ i))
    simp [hi]
  by_cases hA : (n:ℝ) * ε < ∑ i, x i
  swap
  · have hB : ¬ 1 < ∑ i, x i := by linarith
    rw [ite_eq_right hA, ite_eq_right hB, add_zero]
    exact add_nonneg (nn _) (nn _)
  have : ∃ i, ε < x i := by
    by_contra h
    push Not at h
    have := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
    simp at this
    linarith
  obtain ⟨i, hi⟩ := this
  rw [ite_eq_left hA]
  by_cases hB : 1 < ∑ i, x i
  swap
  · rw [ite_eq_right hB, add_zero]
    exact le_add_of_le_of_nonneg (one _ i hi) (nn _)
  rw [ite_eq_left hB]
  by_cases hj : ∃ j, j ≠ i ∧ ε < x j
  · obtain ⟨j, hji, hj⟩ := hj
    refine le_add_of_le_of_nonneg ?_ (nn _)
    have h2 : ∑ k ∈ ({i, j} : Finset (Fin n)), (if ε < x k then (1:ℝ) else 0)
        ≤ ∑ k, (if ε < x k then (1:ℝ) else 0) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => by split_ifs <;> norm_num)
    rw [Finset.sum_pair hji.symm, ite_eq_left hi, ite_eq_left hj] at h2
    exact h2
  · push Not at hj
    have hbig : 1 - (n - 1) * ε < x i := by
      have h1 := Finset.sum_erase_add Finset.univ x (Finset.mem_univ i)
      have h2 : ∑ k ∈ Finset.univ.erase i, x k ≤ ∑ k ∈ Finset.univ.erase i, ε :=
        Finset.sum_le_sum fun k hk => hj k (Finset.ne_of_mem_erase hk)
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one] at h2
      linarith
    exact add_le_add (one _ i hi) (one _ i hbig)

lemma upper (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) (hnε : n * ε < 1)
    (π : Measure (Fin n → ℝ)) [IsProbabilityMeasure π]
    (hm : ∀ i, π.map (fun x => x i) = F n ε) :
    π.real {x | n * ε < ∑ i, x i} + π.real {x | 1 < ∑ i, x i} ≤ 1 + (n - 2) * ε := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hS : Measurable fun x : Fin n → ℝ => ∑ i, x i := by fun_prop
  have mS : ∀ t : ℝ, MeasurableSet {x : Fin n → ℝ | t < ∑ i, x i} :=
    fun t => measurableSet_lt measurable_const hS
  have mx : ∀ (t : ℝ) i, MeasurableSet {x : Fin n → ℝ | t < x i} :=
    fun t i => measurableSet_lt measurable_const (measurable_pi_apply i)
  have int : ∀ s : Set (Fin n → ℝ), MeasurableSet s → Integrable (s.indicator (1 : (Fin n → ℝ) → ℝ)) π :=
    fun s hs => (integrable_const 1).indicator hs
  have key := integral_mono (μ := π)
    ((int _ (mS (n * ε))).add (int _ (mS 1)))
    ((integrable_finsetSum Finset.univ fun i _ => int _ (mx ε i)).add
      (integrable_finsetSum Finset.univ fun i _ => int _ (mx (1 - (n - 1) * ε) i)))
    (fun x => pointwise hn hε hnε x)
  simp only [Pi.add_apply] at key
  rw [integral_add (int _ (mS _)) (int _ (mS _)),
    integral_add (integrable_finsetSum Finset.univ fun i _ => int _ (mx _ i))
      (integrable_finsetSum Finset.univ fun i _ => int _ (mx _ i)),
    integral_finsetSum _ (fun i _ => int _ (mx _ i)),
    integral_finsetSum _ (fun i _ => int _ (mx _ i))] at key
  simp only [integral_indicator_one (mS _), integral_indicator_one (mx _ _)] at key
  have marg : ∀ (t : ℝ) i, π.real {x | t < x i} = (F n ε).real (Ioi t) := by
    intro t i
    rw [← hm i, map_measureReal_apply (measurable_pi_apply i) measurableSet_Ioi]
    rfl
  simp only [marg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at key
  have h1 : (n - 1) * ε ≤ 1 - ε := by nlinarith
  have hε1 : ε ≤ 1 := by nlinarith
  have h0 : 0 ≤ (n - 1) * ε := mul_nonneg (by linarith) hε.le
  have hge : ε ≤ 1 - (n - 1) * ε := by linarith
  have e1 : (F n ε).real (Ioi ε) = (1 / n) * (1 - ε) := by
    rw [F_real (by omega) hε, U_real_Ioi hε hε.le le_rfl, U_real_Ioi one_pos hε.le hε1,
      div_self hε.ne']
    ring
  have e2 : (F n ε).real (Ioi (1 - (n - 1) * ε)) = (1 / n) * ((n - 1) * ε) := by
    have hU : (U ε).real (Ioi (1 - (n - 1) * ε)) = 0 := by
      have : Ioi (1 - (n - 1) * ε) ∩ Icc 0 ε = ∅ := by
        ext x; simp only [mem_inter_iff, mem_Ioi, mem_Icc, mem_empty_iff_false, iff_false]
        rintro ⟨a, _, b⟩; linarith
      rw [Measure.real, U, smul_apply, Measure.restrict_apply measurableSet_Ioi, this]
      simp
    rw [F_real (by omega) hε, hU, U_real_Ioi one_pos (by linarith) (by linarith)]
    ring
  rw [e1, e2] at key
  have hn0 : (n:ℝ) ≠ 0 := by positivity
  have : (n:ℝ) * (1 / n * (1 - ε)) + n * (1 / n * ((n - 1) * ε)) = 1 + (n - 2) * ε := by
    field_simp; ring
  linarith

/-! ### The coupling of the heterogeneous marginals: one randomly chosen large risk -/

noncomputable def comp (a : Fin n → ℝ) (ε : ℝ) (j i : Fin n) : Measure ℝ :=
  (if i = j then U 1 else U ε).map (fun u => a i * u)

noncomputable def coupling (a : Fin n → ℝ) (ε : ℝ) : Measure (Fin n → ℝ) :=
  ∑ j, ENNReal.ofReal (1 / n) • Measure.pi (comp a ε j)

lemma comp_prob (a : Fin n → ℝ) {ε : ℝ} (hε : 0 < ε) (j i : Fin n) :
    IsProbabilityMeasure (comp a ε j i) := by
  have := U_prob hε
  have := U_prob one_pos
  have : IsProbabilityMeasure (if i = j then U 1 else U ε) := by split_ifs <;> infer_instance
  have hf : AEMeasurable (fun u : ℝ => a i * u) (if i = j then U 1 else U ε) :=
    Measurable.aemeasurable (by fun_prop)
  exact (Measure.isProbabilityMeasure_map_iff hf).2 this

lemma sum_weights (hn : 1 ≤ n) : ∑ _j : Fin n, ENNReal.ofReal (1 / n) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  have : (n:ℝ) ≠ 0 := by positivity
  simp [this]

lemma coupling_prob (hn : 1 ≤ n) (a : Fin n → ℝ) {ε : ℝ} (hε : 0 < ε) :
    IsProbabilityMeasure (coupling a ε) := by
  have := comp_prob a hε
  constructor
  simp only [coupling, FunLike.coe_sum, Finset.sum_apply, smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  exact sum_weights hn

lemma coupling_marginal (hn : 1 ≤ n) (a : Fin n → ℝ) {ε : ℝ} (hε : 0 < ε) (i : Fin n) :
    (coupling a ε).map (fun x => x i) = (F n ε).map (fun u => a i * u) := by
  classical
  have := comp_prob a hε
  have := U_prob hε
  have := U_prob one_pos
  have hm : Measurable fun u : ℝ => a i * u := by fun_prop
  refine Measure.ext fun s hs => ?_
  have hL : ∀ j, Measure.pi (comp a ε j) ((fun x => x i) ⁻¹' s) = comp a ε j i s := by
    intro j
    rw [← Measure.map_apply (measurable_pi_apply i) hs]
    exact congrFun (congrArg _ (measurePreserving_eval (comp a ε j) i).map_eq) s
  have hc : ∀ j, comp a ε j i s
      = if i = j then U 1 ((fun u => a i * u) ⁻¹' s) else U ε ((fun u => a i * u) ⁻¹' s) := by
    intro j
    rw [comp, Measure.map_apply hm hs]
    split_ifs <;> rfl
  rw [Measure.map_apply (measurable_pi_apply i) hs, Measure.map_apply hm hs]
  simp only [coupling, F, FunLike.coe_sum, Finset.sum_apply, smul_apply,
    add_apply, smul_eq_mul, hL, hc]
  set p := U 1 ((fun u => a i * u) ⁻¹' s)
  set q := U ε ((fun u => a i * u) ⁻¹' s)
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), ite_eq_left rfl]
  have : ∑ x ∈ Finset.univ.erase i, ENNReal.ofReal (1 / n) * (if i = x then p else q)
      = ∑ x ∈ Finset.univ.erase i, ENNReal.ofReal (1 / n) * q :=
    Finset.sum_congr rfl fun x hx => by rw [ite_eq_right (Finset.ne_of_mem_erase hx).symm]
  rw [this, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hc' : ((n - 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal (n - 1) := by
    rw [← ENNReal.ofReal_natCast, Nat.cast_sub hn, Nat.cast_one]
  have hw : ((n - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1 / n) = ENNReal.ofReal (1 - 1 / n) := by
    rw [hc', ← ENNReal.ofReal_mul (by linarith)]
    congr 1
    have : (n:ℝ) ≠ 0 := by positivity
    field_simp
  rw [← mul_assoc, hw]

lemma coupling_real (a : Fin n → ℝ) {ε : ℝ} (hε : 0 < ε) (s : Set (Fin n → ℝ)) :
    (coupling a ε).real s = ∑ j, (1 / n) * (Measure.pi (comp a ε j)).real s := by
  have := comp_prob a hε
  have hfin : ∀ j, (ENNReal.ofReal (1 / n) • Measure.pi (comp a ε j)) s ≠ ∞ := by
    intro j
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  rw [Measure.real, coupling, FunLike.coe_sum, Finset.sum_apply,
    ENNReal.toReal_sum (fun j _ => hfin j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  rfl

/-- Under the `j`-th component all risks are nonnegative and the `j`-th one is large. -/
lemma comp_lower (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) {ε : ℝ} (hε : 0 < ε) (j : Fin n)
    {t : ℝ} (ht : 0 ≤ t) :
    1 - t / a j ≤ (Measure.pi (comp a ε j)).real {x | t < ∑ i, x i} := by
  have := comp_prob a hε
  have := U_prob hε
  have := U_prob one_pos
  by_cases hta : t ≤ a j
  swap
  · have : 1 ≤ t / a j := by rw [one_le_div (ha j)]; linarith
    exact le_trans (by linarith) measureReal_nonneg
  have hpos : ∀ᵐ x ∂(Measure.pi (comp a ε j)), ∀ i, 0 ≤ x i := by
    rw [ae_all_iff]
    intro i
    have h0 : ∀ b : ℝ, ∀ᵐ u ∂(U b), 0 ≤ a i * u := by
      intro b
      refine Measure.ae_smul_measure ?_ _
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      exact mul_nonneg (ha i).le hu.1
    have h1 : ∀ᵐ y ∂(comp a ε j i), 0 ≤ y := by
      have hf : ∀ μ : Measure ℝ, AEMeasurable (fun u : ℝ => a i * u) μ :=
        fun μ => Measurable.aemeasurable (by fun_prop)
      have hs : MeasurableSet {y : ℝ | 0 ≤ y} := measurableSet_Ici
      rw [comp, ae_map_iff (hf _) hs]
      split_ifs <;> exact h0 _
    exact (measurePreserving_eval (comp a ε j) i).quasiMeasurePreserving.ae h1
  have hj : (Measure.pi (comp a ε j)).real {x | t < x j} = 1 - t / a j := by
    have h1 : (Measure.pi (comp a ε j)).real {x | t < x j} = (comp a ε j j).real (Ioi t) := by
      rw [← (measurePreserving_eval (comp a ε j) j).map_eq,
        map_measureReal_apply (measurable_pi_apply j) measurableSet_Ioi]
      rfl
    have h2 : (fun u => a j * u) ⁻¹' Ioi t = Ioi (t / a j) := by
      ext u
      simp only [mem_preimage, mem_Ioi]
      rw [div_lt_iff₀ (ha j), mul_comm]
    rw [h1, comp, ite_eq_left rfl, map_measureReal_apply (by fun_prop) measurableSet_Ioi, h2,
      U_real_Ioi one_pos (div_nonneg ht (ha j).le) ((div_le_one (ha j)).2 hta), div_one]
  rw [← hj]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hpos] with x hx h
  exact lt_of_lt_of_le (show t < x j from h)
    (Finset.single_le_sum (fun i _ => hx i) (Finset.mem_univ j))

/-! ### The theorem -/

/-- Explicit form: any `a` with mean one, some `a M > 1`, and `ε` small enough. -/
theorem not_subset (hn : 2 ≤ n) (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) (hsum : ∑ i, a i = n)
    (M : Fin n) {ε : ℝ} (hε : 0 < ε) (hnε : n * ε < 1)
    (hsmall : ε * (∑ i, 1 / a i + (n - 2)) < (1 - 1 / a M) / n) :
    ¬ D (fun i => (F n ε).map (fun u => a i * u)) ⊆ D (fun _ : Fin n => F n ε) := by
  intro hsub
  have hn1 : 1 ≤ n := by omega
  have hn0 : (n:ℝ) ≠ 0 := by positivity
  have := coupling_prob hn1 a hε
  have hS : Measurable fun x : Fin n → ℝ => ∑ i, x i := by fun_prop
  obtain ⟨π, hπ, hm, hlaw⟩ := hsub ⟨coupling a ε, this, coupling_marginal hn1 a hε, rfl⟩
  have law : ∀ t : ℝ, π.real {x | t < ∑ i, x i} = (coupling a ε).real {x | t < ∑ i, x i} := by
    intro t
    have := congrArg (fun μ : Measure ℝ => μ.real (Ioi t)) hlaw
    rw [map_measureReal_apply hS measurableSet_Ioi,
      map_measureReal_apply hS measurableSet_Ioi] at this
    exact this
  have up := upper hn hε hnε π hm
  rw [law, law] at up
  have low1 : 1 - ε * ∑ i, 1 / a i ≤ (coupling a ε).real {x | n * ε < ∑ i, x i} := by
    rw [coupling_real a hε]
    have : 1 - ε * ∑ i, 1 / a i = ∑ j, (1 / n) * (1 - n * ε / a j) := by
      have : ∀ j, (1 / (n:ℝ)) * (1 - n * ε / a j) = 1 / n - ε * (1 / a j) := by
        intro j; have := (ha j).ne'; field_simp
      simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    rw [this]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (comp_lower a ha hε j (by positivity)) (by positivity)
  have low2 : (1 - 1 / a M) / n ≤ (coupling a ε).real {x | 1 < ∑ i, x i} := by
    rw [coupling_real a hε]
    refine le_trans ?_ (Finset.single_le_sum
      (fun j _ => mul_nonneg (by positivity) measureReal_nonneg) (Finset.mem_univ M))
    rw [div_eq_inv_mul, one_div (n:ℝ)]
    exact mul_le_mul_of_nonneg_left (comp_lower a ha hε M zero_le_one) (by positivity)
  nlinarith

/-- **Conjecture 1 (iii) is false** for every `n ≥ 2` and every interior `lam ≠ (1/n, …, 1/n)`.
`F^{n λᵢ}` is the law of `n λᵢ X` with `X ∼ F`. -/
theorem conjecture_iii_false (hn : 2 ≤ n) (lam : Fin n → ℝ) (hpos : ∀ i, 0 < lam i)
    (hsum : ∑ i, lam i = 1) (hne : ∃ i, lam i ≠ 1 / n) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      ¬ D (fun i => (F n ε).map (fun u => (n * lam i) * u)) ⊆ D (fun _ : Fin n => F n ε) := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n:ℝ) ≠ 0 := by positivity
  set a : Fin n → ℝ := fun i => n * lam i with hadef
  have ha : ∀ i, 0 < a i := fun i => mul_pos (by linarith) (hpos i)
  have has : ∑ i, a i = n := by simp [hadef, ← Finset.mul_sum, hsum]
  have : ∃ M, 1 < a M := by
    by_contra h
    push Not at h
    obtain ⟨i, hi⟩ := hne
    have h1 : a i < 1 := by
      refine lt_of_le_of_ne (h i) fun e => hi ?_
      rw [eq_div_iff hn0, mul_comm]; exact e
    have := Finset.sum_lt_sum (s := Finset.univ) (f := a) (g := fun _ => (1:ℝ))
      (fun j _ => h j) ⟨i, Finset.mem_univ i, h1⟩
    simp [has] at this
  obtain ⟨M, hM⟩ := this
  set K : ℝ := ∑ i, 1 / a i + (n - 2) with hK
  set g : ℝ := (1 - 1 / a M) / n with hg
  have hg0 : 0 < g := by
    have : 1 / a M < 1 := (div_lt_one (ha M)).2 hM
    exact div_pos (by linarith) (by linarith)
  have hK0 : 0 ≤ K := by
    have : 0 ≤ ∑ i, 1 / a i := Finset.sum_nonneg fun i _ => (div_pos one_pos (ha i)).le
    linarith
  set ε : ℝ := min (1 / (2 * n)) (g / (K + 1)) with hε
  have hε0 : 0 < ε := lt_min (by positivity) (div_pos hg0 (by linarith))
  have hnε : n * ε < 1 := by
    have := mul_le_mul_of_nonneg_left (min_le_left (1 / (2 * (n:ℝ))) (g / (K + 1)))
      (show (0:ℝ) ≤ n by positivity)
    have e : (n:ℝ) * (1 / (2 * n)) = 1 / 2 := by field_simp
    rw [e, ← hε] at this; linarith
  have hsm : ε * K < g := by
    have h1 : ε * (K + 1) ≤ g := by
      have := min_le_right (1 / (2 * (n:ℝ))) (g / (K + 1))
      rw [← hε, le_div_iff₀ (by linarith)] at this; exact this
    nlinarith
  refine ⟨ε, hε0, by nlinarith, ?_⟩
  exact not_subset hn a ha has M hε0 hnε hsm

/-! ### `F` has a decreasing density on its support `[0, 1]` -/

noncomputable def density (n : ℕ) (ε x : ℝ) : ℝ≥0∞ :=
  (Icc 0 ε).indicator (fun _ => ENNReal.ofReal (1 - 1 / n) * (ENNReal.ofReal ε)⁻¹) x
    + (Icc 0 1).indicator (fun _ => ENNReal.ofReal (1 / n)) x

lemma F_eq_withDensity (ε : ℝ) : F n ε = volume.withDensity (density n ε) := by
  have h : density n ε
      = (Icc 0 ε).indicator (fun _ => ENNReal.ofReal (1 - 1 / n) * (ENNReal.ofReal ε)⁻¹)
        + (Icc 0 1).indicator (fun _ => ENNReal.ofReal (1 / n)) := rfl
  rw [h, withDensity_add_left (measurable_const.indicator measurableSet_Icc),
    withDensity_indicator measurableSet_Icc, withDensity_indicator measurableSet_Icc,
    withDensity_const, withDensity_const, F, U, U, smul_smul]
  simp

lemma density_antitone (ε : ℝ) : AntitoneOn (density n ε) (Icc 0 1) := by
  intro x hx y hy hxy
  unfold density
  refine add_le_add ?_ ?_
  · by_cases h : y ∈ Icc 0 ε
    · have : x ∈ Icc 0 ε := ⟨hx.1, le_trans hxy h.2⟩
      rw [indicator_of_mem h, indicator_of_mem this]
    · rw [indicator_of_notMem h]; exact zero_le
  · rw [indicator_of_mem hx, indicator_of_mem hy]

lemma density_support {ε : ℝ} (h1 : ε ≤ 1) {x : ℝ} (hx : x ∉ Icc (0:ℝ) 1) :
    density n ε x = 0 := by
  have : x ∉ Icc 0 ε := fun h => hx ⟨h.1, le_trans h.2 h1⟩
  rw [density, indicator_of_notMem this, indicator_of_notMem hx, add_zero]

/-! ### Non-vacuity: a concrete instance, `n = 2`, `lam = (3/4, 1/4)`, `ε = 1/20` -/

example : ¬ D (fun i : Fin 2 => (F 2 (1/20)).map (fun u => (![3/2, 1/2] : Fin 2 → ℝ) i * u))
    ⊆ D (fun _ : Fin 2 => F 2 (1/20)) := by
  refine not_subset le_rfl _ ?_ ?_ 0 (by norm_num) (by norm_num) ?_
  · intro i; fin_cases i <;> norm_num
  · simp [Fin.sum_univ_two]; norm_num
  · simp [Fin.sum_univ_two]; norm_num

/-- The left aggregation set in the instance is nonempty. -/
example : (D (fun i : Fin 2 => (F 2 (1/20)).map (fun u => (![3/2, 1/2] : Fin 2 → ℝ) i * u))).Nonempty :=
  ⟨_, coupling ![3/2, 1/2] (1/20), coupling_prob (by norm_num) _ (by norm_num),
    coupling_marginal (by norm_num) _ (by norm_num), rfl⟩

example : IsProbabilityMeasure (F 2 (1/20)) := F_prob (by norm_num) (by norm_num)

end QuantileMixture

#print axioms QuantileMixture.conjecture_iii_false
#print axioms QuantileMixture.not_subset
#print axioms QuantileMixture.F_eq_withDensity
#print axioms QuantileMixture.density_antitone
