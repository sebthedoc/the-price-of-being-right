import Mathlib

/-!
Guo, Wang, Xia, Yang, "Rating criteria, risk measures, and risk consistency" (arXiv 2506.13435v2):
"We do not know whether [S-PE] ⇔ [S-PM] for S-distortion risk measures."  Answer: they are equivalent.

For `X ∈ [0,1]` the S-distortion risk measure with S-distortion function `g` is
`ρ(X) = ∫₀¹ g(P₁(X>t), …, P_s(X>t)) dt`.  Under each scenario `j` the pool losses are conditionally iid:
a mixing law `π j` on a latent variable and a conditional law `κ j w` of one loss (de Finetti form).
-/

namespace Pooling
open MeasureTheory ProbabilityTheory Set Filter Finset

variable {s : ℕ} {W : Type} [MeasurableSpace W]

/-- tail `P(L^(ℓ) > t)` of the average of `ℓ` conditionally iid losses -/
noncomputable def S (π : Measure W) (κ : Kernel W ℝ) (ℓ : ℕ) (t : ℝ) : ℝ :=
  ∫ w, (Measure.pi fun _ : Fin ℓ => κ w).real {x | t < (∑ k, x k) / ℓ} ∂π

/-- `ρ` of the standardised senior tranche `(L^(ℓ) - K)⁺ / (1 - K)` -/
noncomputable def rho (g : (Fin s → ℝ) → ℝ) (π : Fin s → Measure W) (κ : Fin s → Kernel W ℝ) (ℓ : ℕ) (K : ℝ) : ℝ :=
  ∫ u in (0:ℝ)..1, g (fun j => S (π j) (κ j) ℓ (K + (1 - K) * u))

/-- [S-PM]: scenario-based pooling monotonicity -/
def SPM (g : (Fin s → ℝ) → ℝ) : Prop :=
  ∀ (W : Type) [MeasurableSpace W] (π : Fin s → Measure W) (κ : Fin s → Kernel W ℝ)
    [∀ j, IsProbabilityMeasure (π j)] [∀ j, IsMarkovKernel (κ j)],
    (∀ j w, ∀ᵐ x ∂κ j w, x ∈ Icc (0:ℝ) 1) →
    ∀ ℓ ℓ' : ℕ, 0 < ℓ → ℓ ≤ ℓ' → rho g π κ ℓ' 0 ≤ rho g π κ ℓ 0

/-- [S-PE]: scenario-based pooling effect consistency -/
def SPE (g : (Fin s → ℝ) → ℝ) : Prop :=
  ∀ (W : Type) [MeasurableSpace W] (π : Fin s → Measure W) (κ : Fin s → Kernel W ℝ)
    [∀ j, IsProbabilityMeasure (π j)] [∀ j, IsMarkovKernel (κ j)],
    (∀ j w, ∀ᵐ x ∂κ j w, x ∈ Icc (0:ℝ) 1) →
    ∀ ℓ ℓ' : ℕ, 0 < ℓ → ℓ ≤ ℓ' → ∀ K ∈ Ico (0:ℝ) 1, rho g π κ ℓ' K ≤ rho g π κ ℓ K

theorem spm_of_spe (g : (Fin s → ℝ) → ℝ) (h : SPE g) : SPM g :=
  fun W _ π κ _ _ hs ℓ ℓ' h0 hl => h W π κ hs ℓ ℓ' h0 hl 0 ⟨le_rfl, one_pos⟩

/-! ### Facts on averages of conditionally iid losses -/

section Tail
variable (κ : Kernel W ℝ) [IsMarkovKernel κ]

lemma meas_pi (n : ℕ) : Measurable fun w => Measure.pi fun _ : Fin n => κ w := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure (generateFrom_pi.symm) isPiSystem_pi ?_
  rintro _ ⟨t, ht, rfl⟩
  simp only [Measure.pi_pi]
  exact Finset.measurable_prod _ fun i _ => Kernel.measurable_coe κ (ht i (Set.mem_univ i))

lemma meas_mean (n : ℕ) : Measurable fun x : Fin n → ℝ => (∑ k, x k) / n :=
  (Finset.measurable_sum _ fun k _ => measurable_pi_apply k).div_const _

lemma meas_a (n : ℕ) (t : ℝ) :
    Measurable fun w => (Measure.pi fun _ : Fin n => κ w).real {x | t < (∑ k, x k) / n} :=
  ((Measure.measurable_coe (measurableSet_lt measurable_const (meas_mean n))).comp
    (meas_pi κ n)).ennreal_toReal

variable (π : Measure W) [IsProbabilityMeasure π]

lemma int_a (n : ℕ) (t : ℝ) :
    Integrable (fun w => (Measure.pi fun _ : Fin n => κ w).real {x | t < (∑ k, x k) / n}) π :=
  Integrable.of_bound (meas_a κ n t).aestronglyMeasurable 1
    (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)

lemma S_mem (n : ℕ) (t : ℝ) : S π κ n t ∈ Icc (0:ℝ) 1 := by
  refine ⟨integral_nonneg fun w => measureReal_nonneg, ?_⟩
  refine (integral_mono (int_a κ π n t) (integrable_const 1) fun w => measureReal_le_one).trans ?_
  simp

lemma S_anti (n : ℕ) : Antitone (S π κ n) := fun a b hab =>
  integral_mono (int_a κ π n b) (int_a κ π n a) fun w =>
    measureReal_mono fun x (hx : b < _) => lt_of_le_of_lt hab hx

omit [IsProbabilityMeasure π] in
/-- one loss versus the average of `n` losses, given the latent variable -/
lemma a_bounds (n : ℕ) (hn : 0 < n) (t : ℝ) (w : W) :
    let a := (Measure.pi fun _ : Fin n => κ w).real {x | t < (∑ k, x k) / n}
    let q := (κ w).real (Ioi t)
    q ^ n ≤ a ∧ a ≤ n * q ∧ (1 - q) ^ n ≤ 1 - a ∧ 1 - a ≤ n * (1 - q) := by
  intro a q
  set P := Measure.pi fun _ : Fin n => κ w with hP
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have ms : MeasurableSet {x : Fin n → ℝ | t < (∑ k, x k) / n} :=
    measurableSet_lt measurable_const (meas_mean n)
  have box : ∀ A : Set ℝ, P.real (Set.univ.pi fun _ => A) = (κ w).real A ^ n := by
    intro A
    rw [measureReal_def, hP, Measure.pi_pi, Finset.prod_const, card_univ, Fintype.card_fin,
      ENNReal.toReal_pow, measureReal_def]
  have coord : ∀ (k : Fin n) (A : Set ℝ), MeasurableSet A → P.real ((fun x => x k) ⁻¹' A) = (κ w).real A := by
    intro k A hA
    rw [measureReal_def, measureReal_def, (measurePreserving_eval (fun _ : Fin n => κ w) k).measure_preimage
      hA.nullMeasurableSet]
  have hup : ∀ x : Fin n → ℝ, (∀ k, t < x k) → t < (∑ k, x k) / n := by
    intro x h
    rw [lt_div_iff₀ hnR]
    have : ∑ _k : Fin n, t < ∑ k, x k := sum_lt_sum_of_nonempty univ_nonempty fun k _ => h k
    simpa [mul_comm] using this
  have hdn : ∀ x : Fin n → ℝ, (∀ k, x k ≤ t) → ¬ t < (∑ k, x k) / n := by
    intro x h
    rw [not_lt, div_le_iff₀ hnR]
    have : ∑ k, x k ≤ ∑ _k : Fin n, t := sum_le_sum fun k _ => h k
    simpa [mul_comm] using this
  have ub : ∀ (E : Set (Fin n → ℝ)) (A : Set ℝ), MeasurableSet A → E ⊆ ⋃ k, (fun x => x k) ⁻¹' A →
      P.real E ≤ n * (κ w).real A := by
    intro E A hA hE
    refine (measureReal_mono hE).trans ((measureReal_iUnion_fintype_le _).trans ?_)
    simp_rw [coord _ A hA]; simp
  have hc : (κ w).real (Iic t) = 1 - q := by
    rw [← compl_Ioi, probReal_compl_eq_one_sub measurableSet_Ioi]
  have hac : P.real {x | t < (∑ k, x k) / n}ᶜ = 1 - a := probReal_compl_eq_one_sub ms
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← box]; exact measureReal_mono fun x hx => hup x fun k => hx k (Set.mem_univ k)
  · refine ub _ _ measurableSet_Ioi fun x hx => ?_
    by_contra h
    simp only [Set.mem_iUnion, not_exists, Set.mem_preimage, Set.mem_Ioi, not_lt] at h
    exact hdn x h hx
  · rw [← hac, ← hc, ← box]; exact measureReal_mono fun x hx => hdn x fun k => hx k (Set.mem_univ k)
  · rw [← hac, ← hc]
    refine ub _ _ measurableSet_Iic fun x hx => ?_
    by_contra h
    simp only [Set.mem_iUnion, not_exists, Set.mem_preimage, Set.mem_Iic, not_le] at h
    exact hx (hup x h)

/-- whether the tail of the average is `0` or `1` does not depend on the pool size -/
lemma S_zero_one (n : ℕ) (hn : 0 < n) (t : ℝ) :
    (S π κ n t = 0 ↔ ∫ w, (κ w).real (Ioi t) ∂π = 0) ∧
    (S π κ n t = 1 ↔ ∫ w, (κ w).real (Ioi t) ∂π = 1) := by
  set a := fun w => (Measure.pi fun _ : Fin n => κ w).real {x | t < (∑ k, x k) / n} with ha
  set q := fun w => (κ w).real (Ioi t) with hq
  have ia : Integrable a π := int_a κ π n t
  have iq : Integrable q π := Integrable.of_bound
    (Kernel.measurable_coe κ measurableSet_Ioi).ennreal_toReal.aestronglyMeasurable 1
    (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have q0 : ∀ w, 0 ≤ q w := fun w => measureReal_nonneg
  have q1 : ∀ w, q w ≤ 1 := fun w => measureReal_le_one
  have a0 : ∀ w, 0 ≤ a w := fun w => measureReal_nonneg
  have a1 : ∀ w, a w ≤ 1 := fun w => measureReal_le_one
  have zero : ∀ f : W → ℝ, Integrable f π → (∀ w, 0 ≤ f w) → (∫ w, f w ∂π = 0 ↔ ∀ᵐ w ∂π, f w = 0) :=
    fun f hf h0 => integral_eq_zero_iff_of_nonneg h0 hf
  have one : ∀ f : W → ℝ, Integrable f π → (∀ w, f w ≤ 1) → (∫ w, f w ∂π = 1 ↔ ∀ᵐ w ∂π, 1 - f w = 0) := by
    intro f hf h1
    have : ∫ w, (1 - f w) ∂π = 1 - ∫ w, f w ∂π := by
      rw [integral_sub (integrable_const 1) hf]; simp
    rw [← zero (fun w => 1 - f w) ((integrable_const 1).sub hf) (fun w => sub_nonneg.2 (h1 w)), this,
      sub_eq_zero, eq_comm]
  have key0 : ∀ w, a w = 0 ↔ q w = 0 := by
    intro w
    obtain ⟨l, u, _, _⟩ := a_bounds κ n hn t w
    constructor
    · intro h
      have : q w ^ n ≤ 0 := l.trans h.le
      exact pow_eq_zero_iff hn.ne' |>.1 (le_antisymm this (pow_nonneg (q0 w) _))
    · intro h
      refine le_antisymm (u.trans ?_) (a0 w)
      change (n:ℝ) * q w ≤ 0
      rw [h, mul_zero]
  have key1 : ∀ w, 1 - a w = 0 ↔ 1 - q w = 0 := by
    intro w
    obtain ⟨_, _, l, u⟩ := a_bounds κ n hn t w
    constructor
    · intro h
      have : (1 - q w) ^ n ≤ 0 := l.trans h.le
      exact pow_eq_zero_iff hn.ne' |>.1 (le_antisymm this (pow_nonneg (sub_nonneg.2 (q1 w)) _))
    · intro h
      refine le_antisymm (u.trans ?_) (sub_nonneg.2 (a1 w))
      change (n:ℝ) * (1 - q w) ≤ 0
      rw [h, mul_zero]
  constructor
  · rw [show S π κ n t = ∫ w, a w ∂π from rfl, zero a ia a0, zero q iq q0]
    exact ⟨fun h => h.mono fun w => (key0 w).1, fun h => h.mono fun w => (key0 w).2⟩
  · rw [show S π κ n t = ∫ w, a w ∂π from rfl, one a ia a1, one q iq q1]
    exact ⟨fun h => h.mono fun w => (key1 w).1, fun h => h.mono fun w => (key1 w).2⟩

/-- sub-families of iid variables are iid -/
lemma map_comp_pi (μ : Measure ℝ) [IsProbabilityMeasure μ] {m n : ℕ} (e : Fin m → Fin n)
    (he : Function.Injective e) :
    (Measure.pi fun _ : Fin n => μ).map (fun x => x ∘ e) = Measure.pi fun _ : Fin m => μ := by
  classical
  have hm : Measurable fun x : Fin n → ℝ => x ∘ e :=
    measurable_pi_iff.2 fun k => measurable_pi_apply (e k)
  refine (Measure.pi_eq fun t ht => ?_).symm
  rw [Measure.map_apply hm (MeasurableSet.univ_pi ht)]
  set u : Fin n → Set ℝ := fun i => if h : ∃ k, e k = i then t h.choose else Set.univ with hu
  have hue : ∀ k, u (e k) = t k := by
    intro k
    have h : ∃ k', e k' = e k := ⟨k, rfl⟩
    simp only [hu, dif_pos h]
    rw [he h.choose_spec]
  have : (fun x : Fin n → ℝ => x ∘ e) ⁻¹' Set.univ.pi t = Set.univ.pi u := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi, Function.comp]
    constructor
    · intro h i
      simp only [hu]
      split_ifs with hi
      · have := h hi.choose; rwa [hi.choose_spec] at this
      · trivial
    · intro h k
      have := h (e k); rwa [hue] at this
  rw [this, Measure.pi_pi]
  refine (Fintype.prod_of_injective e he _ _ (fun i hi => ?_) (fun k => by rw [hue])).symm
  have : ¬ ∃ k, e k = i := fun ⟨k, hk⟩ => hi ⟨k, hk⟩
  simp [hu, dif_neg this]

/-- expected tranche loss of the average is nonincreasing in the pool size (given the latent variable) -/
lemma cx (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1) {m n : ℕ} (hm : 0 < m)
    (hmn : m ≤ n) (t : ℝ) (ht : 0 ≤ t) :
    ∫ x, max ((∑ k, x k) / n - t) 0 ∂(Measure.pi fun _ : Fin n => μ)
      ≤ ∫ x, max ((∑ k, x k) / m - t) 0 ∂(Measure.pi fun _ : Fin m => μ) := by
  have hn : 0 < n := lt_of_lt_of_le hm hmn
  haveI : NeZero n := ⟨hn.ne'⟩
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  set e : Fin n → Fin m → Fin n := fun r k => Fin.castLE hmn k + r with he
  have einj : ∀ r, Function.Injective (e r) := fun r a b h =>
    Fin.castLE_injective hmn (add_right_cancel h)
  set φ : (Fin m → ℝ) → ℝ := fun y => max ((∑ k, y k) / m - t) 0 with hφ
  have φm : Measurable φ := ((meas_mean m).sub_const t).max measurable_const
  have mr : ∀ r, Measurable fun x : Fin n → ℝ => x ∘ e r := fun r =>
    measurable_pi_iff.2 fun k => measurable_pi_apply (e r k)
  have bdd : ∀ (l : ℕ), 0 < l → ∀ (x : Fin l → ℝ), (∀ k, x k ∈ Icc (0:ℝ) 1) →
      ‖max ((∑ k, x k) / l - t) 0‖ ≤ 1 := by
    intro l hl x hx
    have hlR : (0:ℝ) < l := by exact_mod_cast hl
    have : (∑ k, x k) / l ≤ 1 := by
      rw [div_le_one hlR]
      exact (sum_le_sum (g := fun _ => (1:ℝ)) fun k _ => (hx k).2).trans (by simp)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith) zero_le_one
  have aex : ∀ (l : ℕ), ∀ᵐ x ∂(Measure.pi fun _ : Fin l => μ), ∀ k, x k ∈ Icc (0:ℝ) 1 := by
    intro l
    rw [ae_all_iff]
    intro k
    exact (measurePreserving_eval (fun _ : Fin l => μ) k).quasiMeasurePreserving.ae hμ
  have intg : ∀ (l : ℕ), 0 < l →
      Integrable (fun x : Fin l → ℝ => max ((∑ k, x k) / l - t) 0) (Measure.pi fun _ => μ) := by
    intro l hl
    refine Integrable.of_bound (((meas_mean l).sub_const t).max measurable_const).aestronglyMeasurable 1 ?_
    exact (aex l).mono fun x hx => bdd l hl x hx
  have int_r : ∀ r, Integrable (fun x => φ (x ∘ e r)) (Measure.pi fun _ : Fin n => μ) := by
    intro r
    have := (intg m hm)
    rw [← map_comp_pi μ (e r) (einj r)] at this
    exact this.comp_measurable (mr r)
  have val : ∀ r, ∫ x, φ (x ∘ e r) ∂(Measure.pi fun _ : Fin n => μ) = ∫ y, φ y ∂(Measure.pi fun _ : Fin m => μ) := by
    intro r
    rw [← map_comp_pi μ (e r) (einj r), integral_map (mr r).aemeasurable φm.aestronglyMeasurable]
  have pw : ∀ x : Fin n → ℝ, max ((∑ k, x k) / n - t) 0 ≤ (∑ r, φ (x ∘ e r)) / n := by
    intro x
    have tot : ∑ r, (∑ k, x (e r k)) = m * ∑ i, x i := by
      rw [sum_comm]
      have : ∀ k : Fin m, ∑ r, x (e r k) = ∑ i, x i := fun k =>
        Equiv.sum_comp (Equiv.addLeft (Fin.castLE hmn k)) x
      simp [this]
    have avg : (∑ r : Fin n, ((∑ k, x (e r k)) / m - t)) / n = (∑ k, x k) / n - t := by
      rw [sum_sub_distrib, ← Finset.sum_div, tot]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    refine max_le ?_ (div_nonneg (sum_nonneg fun r _ => le_max_right _ _) hnR.le)
    rw [← avg]
    exact div_le_div_of_nonneg_right (sum_le_sum fun r _ => le_max_left _ _) hnR.le
  refine (integral_mono (intg n hn) ((integrable_finsetSum _ fun r _ => int_r r).div_const _) pw).trans
    (le_of_eq ?_)
  rw [integral_div, integral_finsetSum _ fun r _ => int_r r]
  simp_rw [val]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- `∫_t^1 P(L^(n) > u) du = E (L^(n) - t)⁺` -/
lemma int_S (hκ : ∀ w, ∀ᵐ x ∂κ w, x ∈ Icc (0:ℝ) 1) (n : ℕ) (hn : 0 < n) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    Integrable (fun w => ∫ x, max ((∑ k, x k) / n - t) 0 ∂(Measure.pi fun _ : Fin n => κ w)) π ∧
    ∫ u in t..1, S π κ n u = ∫ w, ∫ x, max ((∑ k, x k) / n - t) 0 ∂(Measure.pi fun _ : Fin n => κ w) ∂π := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have inner : ∀ w, ∫ u in Ioc t 1, (Measure.pi fun _ : Fin n => κ w).real {x | u < (∑ k, x k) / n}
      = ∫ x, max ((∑ k, x k) / n - t) 0 ∂(Measure.pi fun _ : Fin n => κ w) := by
    intro w
    set P := Measure.pi fun _ : Fin n => κ w with hP
    set F : ℝ → (Fin n → ℝ) → ℝ := fun u x => if u < (∑ k, x k) / n then 1 else 0 with hF
    have Fm : Measurable (Function.uncurry F) :=
      Measurable.ite (measurableSet_lt measurable_fst ((meas_mean n).comp measurable_snd))
        measurable_const measurable_const
    have Fi : Integrable (Function.uncurry F) ((volume.restrict (Ioc t 1)).prod P) := by
      refine Integrable.of_bound Fm.aestronglyMeasurable 1 (ae_of_all _ fun p => ?_)
      simp only [Function.uncurry, hF]; split_ifs <;> norm_num
    have e1 : ∀ u, P.real {x | u < (∑ k, x k) / n} = ∫ x, F u x ∂P := by
      intro u
      have ms : MeasurableSet {x : Fin n → ℝ | u < (∑ k, x k) / n} :=
        measurableSet_lt measurable_const (meas_mean n)
      rw [← integral_indicator_one ms]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp [hF, Set.indicator_apply]
    simp_rw [e1]
    rw [integral_integral_swap Fi]
    have aex : ∀ᵐ x ∂P, ∀ k, x k ∈ Icc (0:ℝ) 1 := by
      rw [ae_all_iff]
      intro k
      exact (measurePreserving_eval (fun _ : Fin n => κ w) k).quasiMeasurePreserving.ae (hκ w)
    refine integral_congr_ae (aex.mono fun x hx => ?_)
    have h1 : (∑ k, x k) / n ≤ 1 := by
      rw [div_le_one hnR]
      exact (sum_le_sum (g := fun _ => (1:ℝ)) fun k _ => (hx k).2).trans (by simp)
    set M := (∑ k, x k) / n with hM
    have e2 : (fun u => F u x) = (Iio M).indicator (fun _ => (1:ℝ)) := by
      funext u; simp [hF, Set.indicator_apply, hM]
    simp only []
    rw [e2, integral_indicator_const _ measurableSet_Iio, measureReal_def,
      Measure.restrict_apply measurableSet_Iio]
    have : Iio M ∩ Ioc t 1 = Ioo t M := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioc, Set.mem_Ioo]
      constructor
      · rintro ⟨a, b, _⟩; exact ⟨b, a⟩
      · rintro ⟨a, b⟩; exact ⟨b, a, by linarith⟩
    rw [this, Real.volume_Ioo, ENNReal.toReal_ofReal', smul_eq_mul, mul_one]
  have Gm : Measurable (Function.uncurry fun (u:ℝ) (w:W) =>
      (Measure.pi fun _ : Fin n => κ w).real {x | u < (∑ k, x k) / n}) := by
    haveI : ∀ w, IsProbabilityMeasure (Measure.pi fun _ : Fin n => κ w) := fun w => inferInstance
    let κn : Kernel (ℝ × W) (Fin n → ℝ) :=
      ⟨fun p => Measure.pi fun _ : Fin n => κ p.2, (meas_pi κ n).comp measurable_snd⟩
    haveI : IsMarkovKernel κn := ⟨fun p => by simp only [κn, Kernel.coe_mk]; infer_instance⟩
    have ms : MeasurableSet {q : (ℝ × W) × (Fin n → ℝ) | q.1.1 < (∑ k, q.2 k) / n} :=
      measurableSet_lt (measurable_fst.comp measurable_fst) ((meas_mean n).comp measurable_snd)
    exact (Kernel.measurable_kernel_prodMk_left (κ := κn) ms).ennreal_toReal
  have Gi : Integrable (Function.uncurry fun (u:ℝ) (w:W) =>
      (Measure.pi fun _ : Fin n => κ w).real {x | u < (∑ k, x k) / n}) ((volume.restrict (Ioc t 1)).prod π) := by
    refine Integrable.of_bound Gm.aestronglyMeasurable 1 (ae_of_all _ fun p => ?_)
    simp only [Function.uncurry]
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one
  refine ⟨?_, ?_⟩
  · have := Gi.integral_prod_right
    exact this.congr (ae_of_all _ fun w => inner w)
  · rw [intervalIntegral.integral_of_le ht.2]
    unfold S
    rw [integral_integral_swap Gi]
    exact integral_congr_ae (ae_of_all _ inner)

/-- increasing convex order of the pool losses -/
lemma S_order (hκ : ∀ w, ∀ᵐ x ∂κ w, x ∈ Icc (0:ℝ) 1) {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ∫ u in t..1, S π κ n u ≤ ∫ u in t..1, S π κ m u := by
  obtain ⟨i1, e1⟩ := int_S κ π hκ n (lt_of_lt_of_le hm hmn) t ht
  obtain ⟨i2, e2⟩ := int_S κ π hκ m hm t ht
  rw [e1, e2]
  exact integral_mono i1 i2 fun w => cx (κ w) (hκ w) hm hmn t ht.1

end Tail

/-! ### Sufficiency: concave and submodular on the interior implies [S-PE] -/

/-- a nonnegative nondecreasing weight preserves tail inequalities (layer cake) -/
lemma weighted (K M : ℝ) (hK : K ≤ 1) (hM : 0 ≤ M) (V D : ℝ → ℝ) (hV : MonotoneOn V (Icc K 1))
    (hV0 : ∀ t ∈ Icc K 1, 0 ≤ V t) (hVM : ∀ t ∈ Icc K 1, V t ≤ M) (hD : IntervalIntegrable D volume K 1)
    (hDt : ∀ t ∈ Icc K 1, ∫ u in t..1, D u ≤ 0) : ∫ t in K..1, V t * D t ≤ 0 := by
  set μ := volume.restrict (Ioc K 1) with hμ
  have Di : Integrable D μ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hK).1 hD
  have Vae : AEMeasurable V μ :=
    (aemeasurable_restrict_of_monotoneOn measurableSet_Icc hV).mono_measure
      (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)
  have V'm : Measurable (Vae.mk V) := Vae.measurable_mk
  set F : ℝ → ℝ → ℝ := fun l t => (if l < Vae.mk V t then 1 else 0) * D t with hF
  have Fi : Integrable (Function.uncurry F) ((volume.restrict (Ioc 0 M)).prod μ) := by
    have h1 : Integrable (fun p : ℝ × ℝ => D p.2) ((volume.restrict (Ioc 0 M)).prod μ) := Di.comp_snd _
    refine h1.bdd_mul (c := 1) ?_ (ae_of_all _ fun p => ?_)
    · exact (Measurable.ite (measurableSet_lt measurable_fst (V'm.comp measurable_snd))
        measurable_const measurable_const).aestronglyMeasurable
    · split_ifs <;> norm_num
  have mem : ∀ᵐ t ∂μ, t ∈ Ioc K 1 := ae_restrict_mem measurableSet_Ioc
  have e1 : ∫ t in K..1, V t * D t = ∫ t, (∫ l in Ioc 0 M, F l t) ∂μ := by
    rw [intervalIntegral.integral_of_le hK]
    refine integral_congr_ae ?_
    filter_upwards [mem, Vae.ae_eq_mk] with t ht he
    have h0 := hV0 t (Set.Ioc_subset_Icc_self ht)
    have hm := hVM t (Set.Ioc_subset_Icc_self ht)
    have : (fun l => F l t) = fun l => (Iio (Vae.mk V t)).indicator (fun _ => D t) l := by
      funext l; simp [hF, Set.indicator_apply]
    rw [this, integral_indicator_const _ measurableSet_Iio, measureReal_def,
      Measure.restrict_apply measurableSet_Iio, ← he]
    have : Iio (V t) ∩ Ioc 0 M = Ioo 0 (V t) := by
      ext l
      simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioc, Set.mem_Ioo]
      constructor
      · rintro ⟨a, b, _⟩; exact ⟨b, a⟩
      · rintro ⟨a, b⟩; exact ⟨b, a, by linarith⟩
    rw [this, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal h0, smul_eq_mul]
  rw [e1, ← integral_integral_swap Fi]
  refine integral_nonpos fun l => ?_
  -- each level set is an upper interval
  set A := {t | t ∈ Icc K 1 ∧ l < V t} with hA
  have e2 : ∫ t, F l t ∂μ = ∫ t in Ioc K 1, A.indicator D t := by
    refine integral_congr_ae ?_
    filter_upwards [mem, Vae.ae_eq_mk] with t ht he
    have : t ∈ A ↔ l < Vae.mk V t := by
      rw [← he]; exact ⟨fun h => h.2, fun h => ⟨Set.Ioc_subset_Icc_self ht, h⟩⟩
    simp only [hF, Set.indicator_apply, this]
    split_ifs <;> simp
  show ∫ t, F l t ∂μ ≤ 0
  rw [e2]
  rcases A.eq_empty_or_nonempty with h | h
  · simp [h]
  have bdd : BddBelow A := ⟨K, fun t ht => ht.1.1⟩
  set c := sInf A with hc
  have cK : K ≤ c := le_csInf h fun t ht => ht.1.1
  have c1 : c ≤ 1 := by
    obtain ⟨t, ht⟩ := h; exact (csInf_le bdd ht).trans ht.1.2
  have up : ∀ t ∈ Ioc c 1, t ∈ A := by
    intro t ht
    obtain ⟨a, ha, hat⟩ := exists_lt_of_csInf_lt h ht.1
    have htI : t ∈ Icc K 1 := ⟨cK.trans ht.1.le, ht.2⟩
    exact ⟨htI, lt_of_lt_of_le ha.2 (hV ha.1 htI hat.le)⟩
  have e3 : ∫ t in Ioc K 1, A.indicator D t = ∫ t in Ioc c 1, D t := by
    rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae ?_
    have : ∀ᵐ t : ℝ, t ≠ c := by
      rw [ae_iff]; simp
    filter_upwards [this] with t htc
    simp only [Set.indicator_apply]
    by_cases h1 : t ∈ Ioc c 1
    · rw [if_pos ⟨lt_of_le_of_lt cK h1.1, h1.2⟩, if_pos (up t h1), if_pos h1]
    · rw [if_neg h1]
      split_ifs with h2 h3
      · exact absurd ⟨lt_of_le_of_ne (csInf_le bdd h3) (Ne.symm htc), h2.2⟩ h1
      · rfl
      · rfl
  rw [e3, ← intervalIntegral.integral_of_le c1]
  exact hDt c ⟨cK, c1⟩

/-- the structure of `g` that [S-PM] forces: concave in coordinate `i` on `(0,1)`, with slopes
decreasing in the other coordinates -/
structure Good (g : (Fin s → ℝ) → ℝ) : Prop where
  concave : ∀ i, ∀ z ∈ Icc (0 : Fin s → ℝ) 1,
    ConcaveOn ℝ (Ioo (0:ℝ) 1) fun u => g (Function.update z i u)
  submod : ∀ i, ∀ z ∈ Icc (0 : Fin s → ℝ) 1, ∀ z' ∈ Icc (0 : Fin s → ℝ) 1, z ≤ z' →
    ∀ a ∈ Ioo (0:ℝ) 1, ∀ b ∈ Ioo (0:ℝ) 1, a ≤ b →
      g (Function.update z' i b) - g (Function.update z' i a) ≤
      g (Function.update z i b) - g (Function.update z i a)

lemma upd_mem {z : Fin s → ℝ} (hz : z ∈ Icc (0 : Fin s → ℝ) 1) (i : Fin s) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    Function.update z i u ∈ Icc (0 : Fin s → ℝ) 1 := by
  constructor <;> intro j <;> rcases eq_or_ne j i with rfl | h <;>
    simp [*, hu.1, hu.2, hz.1 _, hz.2 _] <;> first | exact hz.1 j | exact hz.2 j

variable {g : (Fin s → ℝ) → ℝ}

/-- right slope of `g` in coordinate `i` -/
noncomputable def slopeR (g : (Fin s → ℝ) → ℝ) (i : Fin s) (z : Fin s → ℝ) (u : ℝ) : ℝ :=
  -derivWithin (fun v => -g (Function.update z i v)) (Ioi u) u

section Slope
variable (hg : MonotoneOn g (Icc 0 1)) (hG : Good g) (i : Fin s)
include hg hG

omit hg in
lemma cvx {z : Fin s → ℝ} (hz : z ∈ Icc (0 : Fin s → ℝ) 1) :
    ConvexOn ℝ (Ioo (0:ℝ) 1) fun v => -g (Function.update z i v) := (hG.concave i z hz).neg

omit hg in
lemma hd {z : Fin s → ℝ} (hz : z ∈ Icc (0 : Fin s → ℝ) 1) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    HasDerivWithinAt (fun v => -g (Function.update z i v)) (-slopeR g i z u) (Ioi u) u := by
  rw [slopeR, neg_neg]
  exact (cvx hG i hz).hasDerivWithinAt_rightDeriv_of_mem_interior (by rwa [interior_Ioo])

omit hg in
/-- the supporting-line inequality -/
lemma support {z : Fin s → ℝ} (hz : z ∈ Icc (0 : Fin s → ℝ) 1) {u v : ℝ} (hu : u ∈ Ioo (0:ℝ) 1)
    (hv : v ∈ Ioo (0:ℝ) 1) :
    g (Function.update z i v) - g (Function.update z i u) ≤ slopeR g i z u * (v - u) := by
  have c := cvx hG i hz
  have hi : u ∈ interior (Ioo (0:ℝ) 1) := by rwa [interior_Ioo]
  have eR : derivWithin (fun v => -g (Function.update z i v)) (Ioi u) u = -slopeR g i z u := by
    rw [slopeR, neg_neg]
  rcases lt_trichotomy u v with h | rfl | h
  · have := c.rightDeriv_le_slope_of_mem_interior hi hv h
    rw [eR, slope_def_field, le_div_iff₀ (sub_pos.2 h)] at this
    linarith
  · simp
  · have h1 := c.slope_le_leftDeriv_of_mem_interior hv hi h
    have h2 := c.leftDeriv_le_rightDeriv_of_mem_interior hi
    have := h1.trans h2
    rw [eR, slope_def_field, div_le_iff₀ (sub_pos.2 h)] at this
    linarith

lemma slope_nonneg {z : Fin s → ℝ} (hz : z ∈ Icc (0 : Fin s → ℝ) 1) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    0 ≤ slopeR g i z u := by
  obtain ⟨v, huv, hv1⟩ := exists_between hu.2
  have hv : v ∈ Ioo (0:ℝ) 1 := ⟨hu.1.trans huv, hv1⟩
  have h := support hG i hz hu hv
  have m : g (Function.update z i u) ≤ g (Function.update z i v) := by
    refine hg (upd_mem hz i (Ioo_subset_Icc_self hu)) (upd_mem hz i (Ioo_subset_Icc_self hv)) ?_
    exact update_le_update_iff.2 ⟨huv.le, fun _ _ => le_rfl⟩
  exact nonneg_of_mul_nonneg_left (show 0 ≤ slopeR g i z u * (v - u) by linarith) (sub_pos.2 huv)

/-- the slope times the point is bounded -/
lemma slope_mul_le {z : Fin s → ℝ} (hz : z ∈ Icc (0 : Fin s → ℝ) 1) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    slopeR g i z u * u ≤ g 1 - g 0 := by
  have one : (1 : Fin s → ℝ) ∈ Icc (0 : Fin s → ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have zero : (0 : Fin s → ℝ) ∈ Icc (0 : Fin s → ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have key : ∀ v ∈ Ioo (0:ℝ) u, slopeR g i z u * (u - v) ≤ g 1 - g 0 := by
    intro v hv
    have hv' : v ∈ Ioo (0:ℝ) 1 := ⟨hv.1, hv.2.trans hu.2⟩
    have h := support hG i hz hu hv'
    have a : g (Function.update z i u) ≤ g 1 :=
      hg (upd_mem hz i (Ioo_subset_Icc_self hu)) one (upd_mem hz i (Ioo_subset_Icc_self hu)).2
    have b : g 0 ≤ g (Function.update z i v) :=
      hg zero (upd_mem hz i (Ioo_subset_Icc_self hv')) (upd_mem hz i (Ioo_subset_Icc_self hv')).1
    nlinarith
  have t : Tendsto (fun v => slopeR g i z u * (u - v)) (nhdsWithin 0 (Ioi 0)) (nhds (slopeR g i z u * u)) := by
    have : Tendsto (fun v => slopeR g i z u * (u - v)) (nhds 0) (nhds (slopeR g i z u * (u - 0))) :=
      (tendsto_const_nhds.sub tendsto_id).const_mul _
    rw [sub_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto t ?_
  filter_upwards [Ioo_mem_nhdsGT hu.1] with v hv
  exact key v hv

omit hg in
/-- slopes increase as the point decreases and as the other coordinates decrease -/
lemma slope_mono {z z' : Fin s → ℝ} (hz : z ∈ Icc (0 : Fin s → ℝ) 1) (hz' : z' ∈ Icc (0 : Fin s → ℝ) 1)
    (hzz : z ≤ z') {u u' : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (hu' : u' ∈ Ioo (0:ℝ) 1) (huu : u ≤ u') :
    slopeR g i z' u' ≤ slopeR g i z u := by
  have h1 : slopeR g i z' u' ≤ slopeR g i z' u := by
    have := (cvx hG i hz').monotoneOn_rightDeriv (by rwa [interior_Ioo]) (by rwa [interior_Ioo]) huu
    unfold slopeR; exact neg_le_neg this
  refine h1.trans ?_
  have d1 := (hasDerivWithinAt_iff_tendsto_slope' (notMem_Ioi.2 le_rfl)).1 (hd hG i hz' hu)
  have d2 := (hasDerivWithinAt_iff_tendsto_slope' (notMem_Ioi.2 le_rfl)).1 (hd hG i hz hu)
  have : -slopeR g i z u ≤ -slopeR g i z' u := by
    refine le_of_tendsto_of_tendsto d2 d1 ?_
    filter_upwards [Ioo_mem_nhdsGT hu.2] with v hv
    have hv' : v ∈ Ioo (0:ℝ) 1 := ⟨hu.1.trans hv.1, hv.2⟩
    have h := hG.submod i z hz z' hz' hzz u hu v hv' hv.1.le
    rw [slope_def_field, slope_def_field]
    exact div_le_div_of_nonneg_right (by linarith) (sub_nonneg.2 hv.1.le)
  linarith

/-- replacing the pool level in one coordinate lowers the integral -/
lemma one_coord (z : ℝ → Fin s → ℝ) (hz : ∀ t, z t ∈ Icc (0 : Fin s → ℝ) 1) (za : Antitone z)
    (a b : ℝ → ℝ) (aa : Antitone a) (ba : Antitone b) (a01 : ∀ t, a t ∈ Icc (0:ℝ) 1)
    (b01 : ∀ t, b t ∈ Icc (0:ℝ) 1) (e0 : ∀ t, a t = 0 ↔ b t = 0) (e1 : ∀ t, a t = 1 ↔ b t = 1)
    (ord : ∀ t ∈ Icc (0:ℝ) 1, ∫ u in t..1, b u ≤ ∫ u in t..1, a u) (K : ℝ) (hK : K ∈ Ico (0:ℝ) 1) :
    ∫ t in K..1, g (Function.update (z t) i (b t)) ≤ ∫ t in K..1, g (Function.update (z t) i (a t)) := by
  classical
  set f1 : ℝ → ℝ := fun t => g (Function.update (z t) i (b t)) with hf1
  set f0 : ℝ → ℝ := fun t => g (Function.update (z t) i (a t)) with hf0
  have anti : ∀ c : ℝ → ℝ, Antitone c → (∀ t, c t ∈ Icc (0:ℝ) 1) →
      Antitone fun t => g (Function.update (z t) i (c t)) := by
    intro c ca c01 x y hxy
    refine hg (upd_mem (hz _) i (c01 _)) (upd_mem (hz _) i (c01 _)) ?_
    exact update_le_update_iff.2 ⟨ca hxy, fun j _ => za hxy j⟩
  have if1 : IntervalIntegrable f1 volume K 1 := (anti b ba b01).intervalIntegrable
  have if0 : IntervalIntegrable f0 volume K 1 := (anti a aa a01).intervalIntegrable
  have iab : ∀ x y : ℝ, IntervalIntegrable (fun t => b t - a t) volume x y := fun x y =>
    ba.intervalIntegrable.sub aa.intervalIntegrable
  set G := g 1 - g 0 with hGG
  have one : (1 : Fin s → ℝ) ∈ Icc (0 : Fin s → ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have zero : (0 : Fin s → ℝ) ∈ Icc (0 : Fin s → ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have rng : ∀ (c : ℝ → ℝ), (∀ t, c t ∈ Icc (0:ℝ) 1) → ∀ t,
      g 0 ≤ g (Function.update (z t) i (c t)) ∧ g (Function.update (z t) i (c t)) ≤ g 1 := by
    intro c c01 t
    have m := upd_mem (hz t) i (c01 t)
    exact ⟨hg zero m m.1, hg m one m.2⟩
  have G0 : 0 ≤ G := sub_nonneg.2 (hg zero one zero_le_one)
  have int1 : ∀ t, a t ≠ 0 → a t ≠ 1 → a t ∈ Ioo (0:ℝ) 1 ∧ b t ∈ Ioo (0:ℝ) 1 := by
    intro t h0 h1
    exact ⟨⟨lt_of_le_of_ne (a01 t).1 (Ne.symm h0), lt_of_le_of_ne (a01 t).2 h1⟩,
      ⟨lt_of_le_of_ne (b01 t).1 (Ne.symm (mt (e0 t).2 h0)), lt_of_le_of_ne (b01 t).2 (mt (e1 t).2 h1)⟩⟩
  -- the truncated slope
  set V : ℕ → ℝ → ℝ := fun n t =>
    if a t = 1 then 0 else if a t = 0 then (n:ℝ) else min (slopeR g i (z t) (a t)) n with hV
  have V0 : ∀ n t, 0 ≤ V n t := by
    intro n t
    simp only [hV]; split_ifs with h1 h0
    · exact le_rfl
    · exact Nat.cast_nonneg _
    · exact le_min (slope_nonneg hg hG i (hz t) (int1 t h0 h1).1) (Nat.cast_nonneg _)
  have Vn : ∀ n t, V n t ≤ n := by
    intro n t
    simp only [hV]; split_ifs
    · exact Nat.cast_nonneg _
    · exact le_rfl
    · exact min_le_right _ _
  have Vm : ∀ n, Monotone (V n) := by
    intro n x y hxy
    by_cases hx1 : a x = 1
    · have : V n x = 0 := by simp only [hV, if_pos hx1]
      rw [this]; exact V0 n y
    have hy1 : a y ≠ 1 := fun h => hx1 (le_antisymm (a01 x).2 (h ▸ aa hxy))
    by_cases hy0 : a y = 0
    · have : V n y = n := by simp only [hV, if_neg hy1, if_pos hy0]
      rw [this]; exact Vn n x
    have hx0 : a x ≠ 0 := fun h => hy0 (le_antisymm (h ▸ aa hxy) (a01 y).1)
    simp only [hV, if_neg hx1, if_neg hx0, if_neg hy1, if_neg hy0]
    exact min_le_min_right _ (slope_mono hG i (hz y) (hz x) (za hxy) (int1 y hy0 hy1).1
      (int1 x hx0 hx1).1 (aa hxy))
  set err : ℕ → ℝ → ℝ := fun n t => max (f1 t - f0 t - V n t * (b t - a t)) 0 with herr
  have iVD : ∀ n, IntervalIntegrable (fun t => V n t * (b t - a t)) volume K 1 := by
    intro n
    rw [intervalIntegrable_iff]
    refine Integrable.bdd_mul (intervalIntegrable_iff.1 (iab K 1)) (c := n)
      (Vm n).measurable.aestronglyMeasurable (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (V0 n t)]; exact Vn n t
  have ierr : ∀ n, IntervalIntegrable (err n) volume K 1 := by
    intro n
    have h := ((if1.sub if0).sub (iVD n))
    rw [intervalIntegrable_iff] at h ⊢
    exact h.pos_part
  have neg : ∀ n, ∫ t in K..1, V n t * (b t - a t) ≤ 0 := by
    intro n
    refine weighted K n hK.2.le (Nat.cast_nonneg _) (V n) _ ((Vm n).monotoneOn _) (fun t _ => V0 n t)
      (fun t _ => Vn n t) (iab K 1) fun t ht => ?_
    rw [intervalIntegral.integral_sub ba.intervalIntegrable aa.intervalIntegrable]
    have := ord t ⟨hK.1.trans ht.1, ht.2⟩
    linarith
  have le : ∀ n, (∫ t in K..1, f1 t) - (∫ t in K..1, f0 t) ≤ ∫ t in K..1, err n t := by
    intro n
    have h1 : ∫ t in K..1, (f1 t - f0 t) ≤ ∫ t in K..1, (V n t * (b t - a t) + err n t) := by
      refine intervalIntegral.integral_mono_on hK.2.le (if1.sub if0) ((iVD n).add (ierr n)) fun t _ => ?_
      have := le_max_left (f1 t - f0 t - V n t * (b t - a t)) 0
      simp only [herr]; linarith
    rw [intervalIntegral.integral_sub if1 if0, intervalIntegral.integral_add (iVD n) (ierr n)] at h1
    linarith [neg n]
  -- the error vanishes pointwise and is bounded
  have bound : ∀ n t, ‖err n t‖ ≤ 2 * G := by
    intro n t
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    refine max_le ?_ (by positivity)
    have r1 := rng b b01 t
    have r0 := rng a a01 t
    have : -(V n t * (b t - a t)) ≤ G := by
      have hva : V n t * a t ≤ G := by
        by_cases h1 : a t = 1
        · simp only [hV, if_pos h1, zero_mul]; exact G0
        by_cases h0 : a t = 0
        · rw [h0, mul_zero]; exact G0
        have m := (int1 t h0 h1).1
        refine (mul_le_mul_of_nonneg_right ?_ (a01 t).1).trans (slope_mul_le hg hG i (hz t) m)
        simp only [hV, if_neg h1, if_neg h0]; exact min_le_left _ _
      have := mul_nonneg (V0 n t) (b01 t).1
      nlinarith
    simp only [hf1, hf0, hGG] at *; linarith [r1.1, r1.2, r0.1, r0.2]
  have lim : ∀ t, Tendsto (fun n => err n t) atTop (nhds 0) := by
    intro t
    have zero_of : ∀ n, f1 t - f0 t ≤ V n t * (b t - a t) → err n t = 0 := fun n h =>
      max_eq_right (by linarith)
    refine tendsto_const_nhds.congr' (EventuallyEq.symm ?_)
    by_cases h1 : a t = 1
    · refine Eventually.of_forall fun n => zero_of n ?_
      have hb : b t = 1 := (e1 t).1 h1
      simp [hf1, hf0, h1, hb]
    by_cases h0 : a t = 0
    · refine Eventually.of_forall fun n => zero_of n ?_
      have hb : b t = 0 := (e0 t).1 h0
      simp [hf1, hf0, h0, hb]
    obtain ⟨m0, m1⟩ := int1 t h0 h1
    obtain ⟨N, hN⟩ := exists_nat_ge (slopeR g i (z t) (a t))
    filter_upwards [eventually_ge_atTop N] with n hn
    refine zero_of n ?_
    have : V n t = slopeR g i (z t) (a t) := by
      simp only [hV, if_neg h1, if_neg h0]
      exact min_eq_left (hN.trans (by exact_mod_cast hn))
    rw [this]; exact support hG i (hz t) m0 m1
  have tz : Tendsto (fun n => ∫ t in K..1, err n t) atTop (nhds (∫ _t in K..1, (0:ℝ))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 2 * G) ?_ ?_
      intervalIntegrable_const (ae_of_all _ fun t _ => lim t)
    · exact Eventually.of_forall fun n => (intervalIntegrable_iff.1 (ierr n)).aestronglyMeasurable
    · exact Eventually.of_forall fun n => ae_of_all _ fun t _ => bound n t
  rw [intervalIntegral.integral_zero] at tz
  have := ge_of_tendsto' tz le
  linarith

end Slope

theorem spe_of_good (g : (Fin s → ℝ) → ℝ) (hg : MonotoneOn g (Icc 0 1)) (hG : Good g) : SPE g := by
  intro W _ π κ _ _ hs ℓ ℓ' h0 hl K hK
  have h0' : 0 < ℓ' := lt_of_lt_of_le h0 hl
  set V : Finset (Fin s) → ℝ → Fin s → ℝ := fun J t j =>
    if j ∈ J then S (π j) (κ j) ℓ' t else S (π j) (κ j) ℓ t with hV
  have Vmem : ∀ J t, V J t ∈ Icc (0 : Fin s → ℝ) 1 := by
    intro J t
    constructor <;> intro j <;> simp only [hV] <;> split_ifs <;>
      first
        | exact (S_mem (κ j) (π j) _ t).1
        | exact (S_mem (κ j) (π j) _ t).2
  have Vanti : ∀ J, Antitone (V J) := by
    intro J x y hxy j
    simp only [hV]; split_ifs <;> exact S_anti (κ j) (π j) _ hxy
  have step : ∀ J, ∫ t in K..1, g (V J t) ≤ ∫ t in K..1, g (V ∅ t) := by
    intro J
    induction J using Finset.induction with
    | empty => exact le_rfl
    | insert i J hi ih =>
      refine le_trans ?_ ih
      have e1 : ∀ t, V (insert i J) t = Function.update (V J t) i (S (π i) (κ i) ℓ' t) := by
        intro t; funext j
        rcases eq_or_ne j i with rfl | h
        · simp [hV]
        · simp [hV, h]
      have e0 : ∀ t, V J t = Function.update (V J t) i (S (π i) (κ i) ℓ t) := by
        intro t
        conv_lhs => rw [← Function.update_eq_self i (V J t)]
        simp [hV, hi]
      have := one_coord hg hG i (V J) (Vmem J) (Vanti J) (S (π i) (κ i) ℓ) (S (π i) (κ i) ℓ')
        (S_anti _ _ _) (S_anti _ _ _) (S_mem _ _ _) (S_mem _ _ _)
        (fun t => ((S_zero_one (κ i) (π i) ℓ h0 t).1).trans (S_zero_one (κ i) (π i) ℓ' h0' t).1.symm)
        (fun t => ((S_zero_one (κ i) (π i) ℓ h0 t).2).trans (S_zero_one (κ i) (π i) ℓ' h0' t).2.symm)
        (fun t ht => S_order (κ i) (π i) (hs i) h0 hl t ht) K hK
      calc ∫ t in K..1, g (V (insert i J) t)
          = ∫ t in K..1, g (Function.update (V J t) i (S (π i) (κ i) ℓ' t)) := by simp_rw [e1]
        _ ≤ ∫ t in K..1, g (Function.update (V J t) i (S (π i) (κ i) ℓ t)) := this
        _ = ∫ t in K..1, g (V J t) := by simp_rw [← e0]
  have key := step univ
  have e1 : ∀ t, V univ t = fun j => S (π j) (κ j) ℓ' t := fun t => by funext j; simp [hV]
  have e0 : ∀ t, V ∅ t = fun j => S (π j) (κ j) ℓ t := fun t => by funext j; simp [hV]
  simp only [e1, e0] at key
  have cv : ∀ F : ℝ → ℝ, ∫ u in (0:ℝ)..1, F (K + (1-K) * u) = (1-K)⁻¹ * ∫ t in K..1, F t := by
    intro F
    have h1 : (1-K) ≠ 0 := by have := hK.2; linarith
    rw [intervalIntegral.integral_comp_add_mul F h1, smul_eq_mul]
    ring_nf
  unfold rho
  rw [cv (fun t => g fun j => S (π j) (κ j) ℓ' t), cv (fun t => g fun j => S (π j) (κ j) ℓ t)]
  exact mul_le_mul_of_nonneg_left key (inv_nonneg.2 (by linarith [hK.2]))

/-! ### Necessity: [S-PM] forces the structure -/

/-- midpoint inequality for admissible half-widths implies continuity and concavity on `(0,1)` -/
lemma concave_of_mid (h : ℝ → ℝ) (mono : MonotoneOn h (Icc 0 1))
    (mid : ∀ m ∈ Ioo (0:ℝ) 1, ∀ d ∈ Icc 0 (m * (1 - m)), h (m + d) + h (m - d) ≤ 2 * h m) :
    ContinuousOn h (Ioo 0 1) ∧ ConcaveOn ℝ (Ioo (0:ℝ) 1) h := by
  have cont : ∀ c ∈ Ioo (0:ℝ) 1, ContinuousAt h c := by
    intro c hc
    set L := sSup (h '' Ioo 0 c) with hL
    have ne : (h '' Ioo 0 c).Nonempty := (Set.nonempty_Ioo.2 hc.1).image h
    have inc : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, x ≤ y → h x ≤ h y := fun x hx y hy => mono hx hy
    have bdd : BddAbove (h '' Ioo 0 c) := by
      refine ⟨h c, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      exact inc x ⟨hx.1.le, (hx.2.trans hc.2).le⟩ c (Ioo_subset_Icc_self hc) hx.2.le
    have Lc : L ≤ h c := by
      refine csSup_le ne ?_
      rintro _ ⟨x, hx, rfl⟩
      exact inc x ⟨hx.1.le, (hx.2.trans hc.2).le⟩ c (Ioo_subset_Icc_self hc) hx.2.le
    rw [Metric.continuousAt_iff]
    intro η hη
    obtain ⟨_, ⟨a, ha, rfl⟩, hat⟩ := exists_lt_of_lt_csSup ne (show L - η/3 < sSup (h '' Ioo 0 c) by rw [← hL]; linarith)
    set e := min (min ((c - a) / 4) ((1 - c) / 2)) (c * (1 - c) / 8) with he
    have c1 : 0 < c * (1 - c) := mul_pos hc.1 (by linarith [hc.2])
    have e0 : 0 < e := lt_min (lt_min (by linarith [ha.2]) (by linarith [hc.2])) (by linarith)
    have e1 : e ≤ (c - a) / 4 := (min_le_left _ _).trans (min_le_left _ _)
    have e2 : e ≤ (1 - c) / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have e3 : e ≤ c * (1 - c) / 8 := min_le_right _ _
    have hce : c + e ∈ Icc (0:ℝ) 1 := ⟨by linarith [hc.1], by linarith [hc.2]⟩
    have h3 : c - 3 * e ∈ Icc (0:ℝ) 1 := ⟨by linarith [ha.1], by linarith [hc.2]⟩
    have low : L - η/3 < h (c - 3 * e) :=
      lt_of_lt_of_le hat (inc a ⟨ha.1.le, (ha.2.trans hc.2).le⟩ _ h3 (by linarith))
    have m1 : c - e ∈ Ioo (0:ℝ) 1 := ⟨by linarith [ha.1], by linarith [hc.2]⟩
    have md := mid (c - e) m1 (2 * e) ⟨by linarith, by nlinarith [hc.1, hc.2]⟩
    rw [show c - e + 2 * e = c + e by ring, show c - e - 2 * e = c - 3 * e by ring] at md
    have le_L : h (c - e) ≤ L := le_csSup bdd ⟨c - e, ⟨m1.1, by linarith⟩, rfl⟩
    have up : h (c + e) < L + η/2 := by linarith
    refine ⟨e, e0, fun x hx => ?_⟩
    rw [Real.dist_eq, abs_lt] at hx
    have hxI : x ∈ Icc (0:ℝ) 1 := ⟨by linarith [hx.1, ha.1], by linarith [hx.2]⟩
    have a1 := inc _ h3 x hxI (by linarith [hx.1])
    have a2 := inc x hxI _ hce (by linarith [hx.2])
    have a3 := inc c (Ioo_subset_Icc_self hc) _ hce (by linarith)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have contOn : ContinuousOn h (Ioo 0 1) := fun c hc => (cont c hc).continuousWithinAt
  refine ⟨contOn, LinearOrder.concaveOn_of_lt (convex_Ioo 0 1) fun x hx y hy hxy a b ha hb hab => ?_⟩
  set k := (h y - h x) / (y - x) with hk
  set φ : ℝ → ℝ := fun u => h u - (h x + k * (u - x)) with hφ
  have sub : Icc x y ⊆ Ioo (0:ℝ) 1 := fun u hu => ⟨hx.1.trans_le hu.1, hu.2.trans_lt hy.2⟩
  have φc : ContinuousOn φ (Icc x y) := (contOn.mono sub).sub (by fun_prop)
  have φx : φ x = 0 := by simp [hφ]
  have φy : φ y = 0 := by
    have : y - x ≠ 0 := (sub_pos.2 hxy).ne'
    simp only [hφ, hk]; field_simp; ring
  have nonneg : ∀ u ∈ Icc x y, 0 ≤ φ u := by
    obtain ⟨c, hc, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hxy.le) φc
    intro u hu
    refine le_trans ?_ (hmin hu)
    by_contra neg
    push Not at neg
    set A := Icc x y ∩ φ ⁻¹' {φ c} with hA
    have Ac : IsClosed A := φc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have Ane : A.Nonempty := ⟨c, hc, rfl⟩
    have Ab : BddBelow A := ⟨x, fun t ht => ht.1.1⟩
    have c0 := Ac.csInf_mem Ane Ab
    set c' := sInf A with hc'
    have v : φ c' = φ c := c0.2
    have cx : x < c' := lt_of_le_of_ne c0.1.1 fun h' => by rw [← h', φx] at v; linarith
    have cy : c' < y := lt_of_le_of_ne c0.1.2 fun h' => by rw [h', φy] at v; linarith
    have cI : c' ∈ Ioo (0:ℝ) 1 := sub c0.1
    set d := min (min (c' - x) (y - c')) (c' * (1 - c')) with hd
    have d0 : 0 < d := lt_min (lt_min (sub_pos.2 cx) (sub_pos.2 cy)) (mul_pos cI.1 (by linarith [cI.2]))
    have d1 : d ≤ c' - x := (min_le_left _ _).trans (min_le_left _ _)
    have d2 : d ≤ y - c' := (min_le_left _ _).trans (min_le_right _ _)
    have md := mid c' cI d ⟨d0.le, min_le_right _ _⟩
    have l : c' - d ∈ Icc x y := ⟨by linarith, by linarith⟩
    have r : c' + d ∈ Icc x y := ⟨by linarith, by linarith⟩
    have r1 : φ c ≤ φ (c' + d) := hmin r
    have l1 : φ c < φ (c' - d) := by
      refine lt_of_le_of_ne (hmin l) fun h' => ?_
      have : c' ≤ c' - d := csInf_le Ab ⟨l, h'.symm⟩
      linarith
    have : φ (c' + d) + φ (c' - d) ≤ 2 * φ c' := by simp only [hφ]; linarith
    rw [v] at this; linarith
  have hu : a • x + b • y ∈ Icc x y := by
    have : b = 1 - a := by linarith
    subst this
    simp only [smul_eq_mul]
    constructor <;> nlinarith
  have := nonneg _ hu
  have φu : φ (a • x + b • y) = h (a • x + b • y) - (a • h x + b • h y) := by
    have eb : b = 1 - a := by linarith
    have : y - x ≠ 0 := (sub_pos.2 hxy).ne'
    simp only [hφ, hk, smul_eq_mul, eb]; field_simp; ring
  rw [φu] at this; linarith

/-- increments ordering from the one-step inequality -/
lemma incr_of_step (hi lo : ℝ → ℝ) (ci : ContinuousOn hi (Ioo 0 1)) (cl : ContinuousOn lo (Ioo 0 1))
    (step : ∀ x e : ℝ, 0 < e → 0 < x - e → x + e < 1 → hi (x + e) - hi x ≤ lo x - lo (x - e))
    (a b : ℝ) (ha : a ∈ Ioo (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1) (hab : a < b) : hi b - hi a ≤ lo b - lo a := by
  set e : ℕ → ℝ := fun n => (b - a) / (n + 1) with he
  have e0 : ∀ n, 0 < e n := fun n => div_pos (sub_pos.2 hab) (by positivity)
  have en : ∀ n : ℕ, a + ((n:ℝ) + 1) * e n = b := by
    intro n
    have : ((n:ℝ)+1) ≠ 0 := by positivity
    simp only [he]; field_simp; ring
  have main : ∀ n, hi b - hi (a + e n) ≤ lo (b - e n) - lo a := by
    intro n
    have term : ∀ k ∈ Finset.range n, hi (a + ((k+1:ℕ)+1) * e n) - hi (a + ((k:ℕ)+1) * e n)
        ≤ lo (a + ((k+1:ℕ):ℝ) * e n) - lo (a + (k:ℝ) * e n) := by
      intro k hk
      have hk' : ((k:ℝ) + 1) ≤ n := by exact_mod_cast Finset.mem_range.1 hk
      have p : 0 ≤ (k:ℝ) * e n := mul_nonneg (Nat.cast_nonneg _) (e0 n).le
      have q : ((k:ℝ) + 2) * e n ≤ ((n:ℝ)+1) * e n := mul_le_mul_of_nonneg_right (by linarith) (e0 n).le
      have h := step (a + ((k:ℝ)+1) * e n) (e n) (e0 n) (by nlinarith [ha.1]) (by nlinarith [en n, hb.2])
      push_cast
      rw [show a + ((k:ℝ)+1+1) * e n = a + ((k:ℝ)+1) * e n + e n by ring,
        show a + (k:ℝ) * e n = a + ((k:ℝ)+1) * e n - e n by ring]
      exact h
    have sm := Finset.sum_le_sum term
    rw [Finset.sum_range_sub (fun k => hi (a + ((k:ℕ)+1) * e n)),
      Finset.sum_range_sub (fun k => lo (a + (k:ℝ) * e n))] at sm
    simp only [Nat.cast_zero, zero_add, one_mul, zero_mul, add_zero] at sm
    rw [en n, show a + (n:ℝ) * e n = b - e n by linear_combination en n] at sm
    exact sm
  have te : Tendsto e atTop (nhds 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (b - a)
    rw [mul_zero] at this
    exact this.congr fun n => by simp only [he]; ring
  have t1 : Tendsto (fun n => hi b - hi (a + e n)) atTop (nhds (hi b - hi a)) := by
    refine tendsto_const_nhds.sub ((ci.continuousAt (Ioo_mem_nhds ha.1 ha.2)).tendsto.comp ?_)
    simpa using tendsto_const_nhds.add te
  have t2 : Tendsto (fun n => lo (b - e n) - lo a) atTop (nhds (lo b - lo a)) := by
    refine ((cl.continuousAt (Ioo_mem_nhds hb.1 hb.2)).tendsto.comp ?_).sub tendsto_const_nhds
    simpa using tendsto_const_nhds.sub te
  exact le_of_tendsto_of_tendsto' t1 t2 main

/-! #### Test pools -/

/-- mixing law on three states -/
noncomputable def mix (p0 p1 p2 : ℝ) : Measure (Fin 3) :=
  ENNReal.ofReal p0 • Measure.dirac 0 + ENNReal.ofReal p1 • Measure.dirac 1 + ENNReal.ofReal p2 • Measure.dirac 2

lemma mix_prob {p0 p1 p2 : ℝ} (h0 : 0 ≤ p0) (h1 : 0 ≤ p1) (h2 : 0 ≤ p2) (h : p0 + p1 + p2 = 1) :
    IsProbabilityMeasure (mix p0 p1 p2) := by
  constructor
  simp only [mix, Measure.coe_add, Pi.add_apply, Measure.coe_smul, Pi.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add h0 h1, ← ENNReal.ofReal_add (add_nonneg h0 h1) h2, h, ENNReal.ofReal_one]

lemma int_mix {p0 p1 p2 : ℝ} (h0 : 0 ≤ p0) (h1 : 0 ≤ p1) (h2 : 0 ≤ p2) (f : Fin 3 → ℝ) :
    ∫ w, f w ∂mix p0 p1 p2 = p0 * f 0 + p1 * f 1 + p2 * f 2 := by
  have i : ∀ (c : ℝ) (w : Fin 3), Integrable f (ENNReal.ofReal c • Measure.dirac w) := fun c w =>
    (Integrable.of_finite).smul_measure ENNReal.ofReal_ne_top
  rw [mix, integral_add_measure ((i _ _).add_measure (i _ _)) (i _ _), integral_add_measure (i _ _) (i _ _)]
  simp [integral_smul_measure, ENNReal.toReal_ofReal, h0, h1, h2]

/-- loss taking the value `c` with probability `1 - m` and `d` with probability `m` -/
noncomputable def two (c d m : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - m) • Measure.dirac c + ENNReal.ofReal m • Measure.dirac d

lemma two_prob (c d : ℝ) {m : ℝ} (h0 : 0 ≤ m) (h1 : m ≤ 1) : IsProbabilityMeasure (two c d m) := by
  constructor
  simp only [two, Measure.coe_add, Pi.add_apply, Measure.coe_smul, Pi.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by linarith) h0]; simp

lemma two_real (c d : ℝ) {m : ℝ} (h0 : 0 ≤ m) (h1 : m ≤ 1) {A : Set ℝ} (hA : MeasurableSet A)
    [Decidable (c ∈ A)] [Decidable (d ∈ A)] :
    (two c d m).real A = (1 - m) * (if c ∈ A then 1 else 0) + m * (if d ∈ A then 1 else 0) := by
  have h1' : 0 ≤ 1 - m := by linarith
  simp only [measureReal_def, two, Measure.coe_add, Pi.add_apply, Measure.coe_smul, Pi.smul_apply,
    Measure.dirac_apply' _ hA, smul_eq_mul, Set.indicator_apply]
  split_ifs <;> simp [ENNReal.toReal_add, ENNReal.toReal_ofReal, h0, h1']

lemma two_ae (c d m : ℝ) (P : ℝ → Prop) (hP : MeasurableSet {x | P x}) (hc : P c) (hd : P d) :
    ∀ᵐ x ∂two c d m, P x := by
  rw [two, ae_add_measure_iff]
  exact ⟨Measure.ae_smul_measure ((ae_dirac_iff hP).2 hc) _, Measure.ae_smul_measure ((ae_dirac_iff hP).2 hd) _⟩

noncomputable def ker (μ0 μ1 μ2 : Measure ℝ) : Kernel (Fin 3) ℝ := ⟨![μ0, μ1, μ2], measurable_of_countable _⟩

lemma ker_markov (μ0 μ1 μ2 : Measure ℝ) [IsProbabilityMeasure μ0] [IsProbabilityMeasure μ1]
    [IsProbabilityMeasure μ2] : IsMarkovKernel (ker μ0 μ1 μ2) := by
  constructor
  intro w
  fin_cases w <;> simp [ker] <;> infer_instance

/-- tail of the average of `n` losses under one conditional law -/
noncomputable def av (μ : Measure ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (Measure.pi fun _ : Fin n => μ).real {x | t < (∑ k, x k) / n}

lemma av_bounds (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) (hn : 0 < n) (t : ℝ) :
    μ.real (Ioi t) ^ n ≤ av μ n t ∧ av μ n t ≤ n * μ.real (Ioi t) ∧
    (1 - μ.real (Ioi t)) ^ n ≤ 1 - av μ n t ∧ 1 - av μ n t ≤ n * (1 - μ.real (Ioi t)) :=
  a_bounds (W := Unit) (Kernel.const Unit μ) n hn t ()

lemma av_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) : av μ 1 t = μ.real (Ioi t) := by
  obtain ⟨a, b, _, _⟩ := av_bounds μ 1 one_pos t
  rw [pow_one] at a; rw [Nat.cast_one, one_mul] at b
  exact le_antisymm b a

lemma av_dirac (c : ℝ) (n : ℕ) (hn : 0 < n) (t : ℝ) : av (Measure.dirac c) n t = if t < c then 1 else 0 := by
  obtain ⟨a, b, _, _⟩ := av_bounds (Measure.dirac c) n hn t
  have e : (Measure.dirac c).real (Ioi t) = if t < c then 1 else 0 := by
    rw [measureReal_def, Measure.dirac_apply' _ measurableSet_Ioi, Set.indicator_apply]
    by_cases h : t < c <;> simp [h]
  rw [e] at a b
  split_ifs at a b ⊢ with h
  · rw [one_pow] at a; exact le_antisymm measureReal_le_one a
  · rw [mul_zero] at b; exact le_antisymm b measureReal_nonneg

lemma S_mix {p0 p1 p2 : ℝ} (h0 : 0 ≤ p0) (h1 : 0 ≤ p1) (h2 : 0 ≤ p2) (μ0 μ1 μ2 : Measure ℝ) (n : ℕ) (t : ℝ) :
    S (mix p0 p1 p2) (ker μ0 μ1 μ2) n t = p0 * av μ0 n t + p1 * av μ1 n t + p2 * av μ2 n t := by
  unfold S
  rw [int_mix h0 h1 h2]
  rfl

/-- `av` of two Bernoulli losses -/
lemma av_two_bernoulli {m : ℝ} (h0 : 0 ≤ m) (h1 : m ≤ 1) (t : ℝ) (ht : 0 ≤ t) (ht1 : t < 1) :
    av (two 0 1 m) 2 t = if t < 1/2 then 1 - (1 - m) ^ 2 else m ^ 2 := by
  classical
  haveI := two_prob 0 1 h0 h1
  set P := Measure.pi fun _ : Fin 2 => two 0 1 m with hP
  have aex : ∀ᵐ x ∂P, ∀ k, x k = 0 ∨ x k = 1 := by
    rw [ae_all_iff]
    intro k
    have h1 : ∀ᵐ y ∂two 0 1 m, y = 0 ∨ y = 1 :=
      two_ae 0 1 m (fun y => y = 0 ∨ y = 1) ((measurableSet_singleton (0:ℝ)).union (measurableSet_singleton (1:ℝ)))
        (Or.inl rfl) (Or.inr rfl)
    exact (measurePreserving_eval (fun _ : Fin 2 => two 0 1 m) k).quasiMeasurePreserving.ae h1
  have box : ∀ A : Set ℝ, P.real (Set.univ.pi fun _ => A) = (two 0 1 m).real A ^ 2 := by
    intro A
    rw [measureReal_def, hP, Measure.pi_pi, Finset.prod_const, card_univ, Fintype.card_fin,
      ENNReal.toReal_pow, measureReal_def]
  have ms : MeasurableSet {x : Fin 2 → ℝ | t < (∑ k, x k) / (2:ℕ)} :=
    measurableSet_lt measurable_const (meas_mean 2)
  unfold av
  rw [← hP]
  split_ifs with h
  · have e : {x : Fin 2 → ℝ | t < (∑ k, x k) / (2:ℕ)} =ᵐ[P] ((Set.univ.pi fun _ => Iic (1/2 : ℝ))ᶜ : Set (Fin 2 → ℝ)) := by
      refine eventuallyEq_set.2 (aex.mono fun x hx => ?_)
      simp only [Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_univ_pi, Set.mem_Iic, Fin.sum_univ_two,
        Fin.forall_fin_two, Nat.cast_ofNat]
      rcases hx 0 with a | a <;> rcases hx 1 with b | b <;> rw [a, b] <;> norm_num <;> linarith
    rw [measureReal_congr e, probReal_compl_eq_one_sub (MeasurableSet.univ_pi fun _ => measurableSet_Iic),
      box, two_real 0 1 h0 h1 measurableSet_Iic]
    norm_num
  · have e : {x : Fin 2 → ℝ | t < (∑ k, x k) / (2:ℕ)} =ᵐ[P] (Set.univ.pi fun _ => Ioi (1/2 : ℝ) : Set (Fin 2 → ℝ)) := by
      refine eventuallyEq_set.2 (aex.mono fun x hx => ?_)
      simp only [Set.mem_setOf_eq, Set.mem_univ_pi, Set.mem_Ioi, Fin.sum_univ_two, Fin.forall_fin_two,
        Nat.cast_ofNat]
      rcases hx 0 with a | a <;> rcases hx 1 with b | b <;> rw [a, b] <;> norm_num <;> linarith
    rw [measureReal_congr e, box, two_real 0 1 h0 h1 measurableSet_Ioi]
    norm_num

/-- law of large numbers for the two-point loss `1/4, 3/4` -/
lemma av_lln (t : ℝ) (ht : t ≠ 1/2) :
    Tendsto (fun n => av (two (1/4) (3/4) (1/2)) n t) atTop (nhds (if t < 1/2 then 1 else 0)) := by
  classical
  haveI := two_prob (1/4) (3/4) (m := 1/2) (by norm_num) (by norm_num)
  set μ := two (1/4) (3/4) (1/2) with hμ
  set g : ℝ → ℝ := fun x => x with hg
  have ae2 : ∀ᵐ x ∂μ, x = 1/4 ∨ x = 3/4 :=
    two_ae _ _ _ _ ((measurableSet_singleton (1/4 : ℝ)).union (measurableSet_singleton (3/4 : ℝ)))
      (Or.inl rfl) (Or.inr rfl)
  have gLp : MemLp g 2 μ := MemLp.of_bound measurable_id.aestronglyMeasurable 1
    (ae2.mono fun x hx => by rcases hx with h | h <;> simp only [hg, h] <;> norm_num)
  have Eg : ∫ x, x ∂μ = 1/2 := by
    have i : ∀ (c d : ℝ), Integrable (fun x : ℝ => x) (ENNReal.ofReal c • Measure.dirac d) := fun c d =>
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    rw [hμ, two, integral_add_measure (i _ _) (i _ _), integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have vg : variance g μ = 1/16 := by
    rw [variance_eq_integral gLp.aemeasurable]
    have : (fun x => (g x - ∫ y, g y ∂μ)^2) =ᵐ[μ] fun _ => (1/16 : ℝ) := by
      refine ae2.mono fun x hx => ?_
      simp only [hg, Eg]; rcases hx with h | h <;> rw [h] <;> norm_num
    rw [integral_congr_ae this]; simp
  have bound : ∀ n : ℕ, 0 < n → ∀ c : ℝ, 0 < c →
      (Measure.pi fun _ : Fin n => μ).real {x | c ≤ |(∑ k, x k) / n - 1/2|} ≤ (1/16) / n / c^2 := by
    intro n hn c hc
    set P := Measure.pi fun _ : Fin n => μ with hP
    have hnR : (0:ℝ) < n := by exact_mod_cast hn
    set M : (Fin n → ℝ) → ℝ := fun x => (∑ k, x k) / n with hM
    have coordLp : ∀ k : Fin n, MemLp (fun x : Fin n → ℝ => x k) 2 P := fun k =>
      gLp.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n => μ) k)
    have MLp : MemLp M 2 P := by
      have := (memLp_finsetSum (univ : Finset (Fin n)) fun k _ => coordLp k).const_mul ((n:ℝ)⁻¹)
      refine this.ae_eq (ae_of_all _ fun x => ?_)
      simp only [hM]; ring
    have EM : ∫ x, M x ∂P = 1/2 := by
      simp only [hM]
      rw [integral_div, integral_finsetSum _ fun k _ => (coordLp k).integrable one_le_two]
      have : ∀ k : Fin n, ∫ x, x k ∂P = 1/2 := by
        intro k
        rw [hP, integral_comp_eval (μ := fun _ : Fin n => μ) (f := fun y => y)
          measurable_id.aestronglyMeasurable, Eg]
      rw [sum_congr rfl fun k _ => this k, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    have VM : variance M P = (1/16) / n := by
      have e : M = fun x => (n:ℝ)⁻¹ * (∑ i, fun ω : Fin n → ℝ => g (ω i)) x := by
        funext x; simp only [hM, hg, Finset.sum_apply]; ring
      rw [e, variance_const_mul, hP, variance_sum_pi (μ := fun _ : Fin n => μ) (X := fun _ => g) (fun _ => gLp)]
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, vg]
      field_simp
    have h := meas_ge_le_variance_div_sq MLp hc
    rw [EM, VM] at h
    rw [measureReal_def]
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans (le_of_eq ?_)
    rw [ENNReal.toReal_ofReal (by positivity)]
  have to0 : ∀ c : ℝ, Tendsto (fun n : ℕ => (1/16 : ℝ) / n / c^2) atTop (nhds 0) := by
    intro c
    have := ((tendsto_const_div_atTop_nhds_zero_nat (1/16 : ℝ)).div_const (c^2))
    rwa [zero_div] at this
  split_ifs with h
  · have c0 : 0 < 1/2 - t := by linarith
    have low : ∀ᶠ n : ℕ in atTop, 1 - (1/16 : ℝ) / n / (1/2 - t)^2 ≤ av μ n t := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      have ms : MeasurableSet {x : Fin n → ℝ | t < (∑ k, x k) / n} :=
        measurableSet_lt measurable_const (meas_mean n)
      have hc := probReal_compl_eq_one_sub (μ := Measure.pi fun _ : Fin n => μ) ms
      have : (Measure.pi fun _ : Fin n => μ).real {x | t < (∑ k, x k) / n}ᶜ ≤ (1/16) / n / (1/2 - t)^2 := by
        refine (measureReal_mono fun x hx => ?_).trans (bound n hn _ c0)
        simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_lt] at hx ⊢
        rw [le_abs]; right; linarith
      unfold av; linarith
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun n : ℕ => 1 - (1/16 : ℝ) / n / (1/2 - t)^2)
      (h := fun _ => (1:ℝ)) ?_ tendsto_const_nhds low (Eventually.of_forall fun n => measureReal_le_one)
    have := (to0 (1/2 - t)).const_sub 1
    rwa [sub_zero] at this
  · have c0 : 0 < t - 1/2 := by
      have := lt_of_le_of_ne (not_lt.1 h) (Ne.symm ht); linarith
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ => (0:ℝ))
      (h := fun n : ℕ => (1/16 : ℝ) / n / (t - 1/2)^2) tendsto_const_nhds (to0 _)
      (Eventually.of_forall fun n => measureReal_nonneg) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    refine le_trans (measureReal_mono (show {x : Fin n → ℝ | t < (∑ k, x k) / n} ⊆
      {x | t - 1/2 ≤ |(∑ k, x k) / n - 1/2|} from fun x (hx : t < (∑ k, x k) / n) => ?_)) (bound n hn _ c0)
    show t - 1/2 ≤ |(∑ k, x k) / n - 1/2|
    rw [le_abs]; left; linarith

lemma int_const {F : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (h : ∀ t ∈ Ioo a b, F t = c) :
    IntervalIntegrable F volume a b ∧ ∫ t in a..b, F t = (b - a) * c := by
  have ae : ∀ᵐ t : ℝ, t ∈ Set.uIoc a b → F t = c := by
    have : ∀ᵐ t : ℝ, t ≠ b := by
      rw [ae_iff]; simp
    filter_upwards [this] with t htb ht
    rw [Set.uIoc_of_le hab] at ht
    exact h t ⟨ht.1, lt_of_le_of_ne ht.2 htb⟩
  refine ⟨?_, ?_⟩
  · have : (fun _ : ℝ => c) =ᵐ[volume.restrict (Set.uIoc a b)] F := by
      rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      exact ae.mono fun t ht hm => (ht hm).symm
    exact (intervalIntegrable_const (c := c)).congr_ae this
  · rw [intervalIntegral.integral_congr_ae ae, intervalIntegral.integral_const, smul_eq_mul]

section Necessity
variable {g : (Fin s → ℝ) → ℝ} (hg : MonotoneOn g (Icc 0 1)) (hP : SPM g)
include hg hP

omit hg in
/-- first test pool: the midpoint inequality -/
lemma mid_of_spm (i : Fin s) (z : Fin s → ℝ) (hz : z ∈ Icc (0 : Fin s → ℝ) 1) (m : ℝ) (hm : m ∈ Ioo (0:ℝ) 1)
    (d : ℝ) (hd : d ∈ Icc 0 (m * (1 - m))) :
    g (Function.update z i (m + d)) + g (Function.update z i (m - d)) ≤ 2 * g (Function.update z i m) := by
  have m1 : 0 < m * (1 - m) := mul_pos hm.1 (by linarith [hm.2])
  set lam := 1 - d / (m * (1 - m)) with hlam
  have l0 : 0 ≤ lam := by rw [hlam, sub_nonneg, div_le_one m1]; exact hd.2
  have l1 : lam ≤ 1 := by rw [hlam]; exact sub_le_self _ (div_nonneg hd.1 m1.le)
  have ld : (1 - lam) * (m * (1 - m)) = d := by
    have := hm.1.ne'
    have : (1:ℝ) - m ≠ 0 := by have := hm.2; linarith
    rw [hlam]; field_simp; ring
  haveI := two_prob 0 1 hm.1.le hm.2.le
  set κ0 := ker (Measure.dirac 0) (Measure.dirac 1) (two 0 1 m) with hκ
  haveI : IsMarkovKernel κ0 := ker_markov _ _ _
  set p : Fin s → ℝ × ℝ × ℝ := Function.update (fun k => (1 - z k, z k, 0)) i (lam * (1 - m), lam * m, 1 - lam)
    with hp
  have pos : ∀ j, 0 ≤ (p j).1 ∧ 0 ≤ (p j).2.1 ∧ 0 ≤ (p j).2.2 ∧ (p j).1 + (p j).2.1 + (p j).2.2 = 1 := by
    intro j
    rcases eq_or_ne j i with rfl | h
    · simp only [hp, Function.update_self]
      exact ⟨mul_nonneg l0 (by linarith [hm.2]), mul_nonneg l0 hm.1.le, by linarith, by ring⟩
    · simp only [hp, Function.update_of_ne h]
      have a := hz.1 j; have b := hz.2 j
      simp only [Pi.zero_apply, Pi.one_apply] at a b
      exact ⟨by linarith, a, le_rfl, by ring⟩
  set π : Fin s → Measure (Fin 3) := fun j => mix (p j).1 (p j).2.1 (p j).2.2 with hπ
  haveI : ∀ j, IsProbabilityMeasure (π j) := fun j =>
    mix_prob (pos j).1 (pos j).2.1 (pos j).2.2.1 (pos j).2.2.2
  have supp : ∀ (j : Fin s) (w : Fin 3), ∀ᵐ x ∂κ0 w, x ∈ Icc (0:ℝ) 1 := by
    intro _ w
    fin_cases w
    · exact (ae_dirac_iff measurableSet_Icc).2 ⟨le_rfl, zero_le_one⟩
    · exact (ae_dirac_iff measurableSet_Icc).2 ⟨zero_le_one, le_rfl⟩
    · exact two_ae 0 1 m _ measurableSet_Icc ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have key := hP (Fin 3) π (fun _ => κ0) supp 1 2 one_pos one_le_two
  have Sk : ∀ j, j ≠ i → ∀ n, 0 < n → ∀ t ∈ Ioo (0:ℝ) 1, S (π j) κ0 n t = z j := by
    intro j h n hn t ht
    have a := hz.1 j; have b := hz.2 j
    simp only [Pi.zero_apply, Pi.one_apply] at a b
    simp only [hπ, hp, Function.update_of_ne h, hκ]
    rw [S_mix (by linarith) a le_rfl, av_dirac _ _ hn, av_dirac _ _ hn, if_neg (not_lt.2 ht.1.le), if_pos ht.2]
    ring
  have Si : ∀ n t, S (π i) κ0 n t = lam * (1 - m) * av (Measure.dirac 0) n t
      + lam * m * av (Measure.dirac 1) n t + (1 - lam) * av (two 0 1 m) n t := by
    intro n t
    simp only [hπ, hp, Function.update_self, hκ]
    rw [S_mix (mul_nonneg l0 (by linarith [hm.2])) (mul_nonneg l0 hm.1.le) (by linarith)]
  have vec : ∀ n, 0 < n → ∀ t ∈ Ioo (0:ℝ) 1, ∀ u, S (π i) κ0 n t = u →
      g (fun j => S (π j) κ0 n (0 + (1 - 0) * t)) = g (Function.update z i u) := by
    intro n hn t ht u hu
    congr 1
    funext j
    rw [show (0:ℝ) + (1 - 0) * t = t by ring]
    rcases eq_or_ne j i with rfl | h
    · rw [Function.update_self, hu]
    · rw [Function.update_of_ne h, Sk j h n hn t ht]
  have S1 : ∀ t ∈ Ioo (0:ℝ) 1, S (π i) κ0 1 t = m := by
    intro t ht
    rw [Si, av_dirac _ _ one_pos, av_dirac _ _ one_pos, if_neg (not_lt.2 ht.1.le), if_pos ht.2, av_one,
      two_real 0 1 hm.1.le hm.2.le measurableSet_Ioi]
    rw [if_neg (show (0:ℝ) ∉ Ioi t from not_lt.2 ht.1.le), if_pos (show (1:ℝ) ∈ Ioi t from ht.2)]
    ring
  have S2 : ∀ t ∈ Ioo (0:ℝ) 1, S (π i) κ0 2 t = if t < 1/2 then m + d else m - d := by
    intro t ht
    rw [Si, av_dirac _ _ two_pos, av_dirac _ _ two_pos, if_neg (not_lt.2 ht.1.le), if_pos ht.2,
      av_two_bernoulli hm.1.le hm.2.le t ht.1.le ht.2]
    split_ifs <;> rw [← ld] <;> ring
  have r1 := int_const (F := fun t => g (fun j => S (π j) κ0 1 (0 + (1 - 0) * t))) (c := g (Function.update z i m))
    zero_le_one fun t ht => vec 1 one_pos t ht m (S1 t ht)
  have r2a := int_const (F := fun t => g (fun j => S (π j) κ0 2 (0 + (1 - 0) * t)))
    (c := g (Function.update z i (m + d))) (a := 0) (b := 1/2) (by norm_num) fun t ht =>
    vec 2 two_pos t ⟨ht.1, by linarith [ht.2]⟩ _ (by rw [S2 t ⟨ht.1, by linarith [ht.2]⟩, if_pos ht.2])
  have r2b := int_const (F := fun t => g (fun j => S (π j) κ0 2 (0 + (1 - 0) * t)))
    (c := g (Function.update z i (m - d))) (a := 1/2) (b := 1) (by norm_num) fun t ht =>
    vec 2 two_pos t ⟨by linarith [ht.1], ht.2⟩ _ (by
      rw [S2 t ⟨by linarith [ht.1], ht.2⟩, if_neg (not_lt.2 ht.1.le)])
  unfold rho at key
  rw [← intervalIntegral.integral_add_adjacent_intervals r2a.1 r2b.1, r2a.2, r2b.2, r1.2] at key
  linarith

/-- concavity and continuity of every section -/
lemma section_of_spm (i : Fin s) (z : Fin s → ℝ) (hz : z ∈ Icc (0 : Fin s → ℝ) 1) :
    ContinuousOn (fun u => g (Function.update z i u)) (Ioo 0 1) ∧
    ConcaveOn ℝ (Ioo (0:ℝ) 1) fun u => g (Function.update z i u) := by
  refine concave_of_mid _ (fun a ha b hb hab => ?_) (mid_of_spm hP i z hz)
  exact hg (upd_mem hz i ha) (upd_mem hz i hb) (update_le_update_iff.2 ⟨hab, fun _ _ => le_rfl⟩)

/-- second test pool: the cross inequality -/
lemma cross_of_spm (i j : Fin s) (hij : i ≠ j) (z : Fin s → ℝ) (hz : z ∈ Icc (0 : Fin s → ℝ) 1)
    (x e y δ : ℝ) (he : 0 < e) (hxl : 0 < x - e) (hxr : x + e < 1) (hy : 0 ≤ y) (hδ : 0 ≤ δ) (hyd : y + δ ≤ 1) :
    g (Function.update (Function.update z j (y + δ)) i (x + e)) + g (Function.update (Function.update z j y) i (x - e))
      ≤ g (Function.update (Function.update z j (y + δ)) i x) + g (Function.update (Function.update z j y) i x) := by
  have yI : y ∈ Icc (0:ℝ) 1 := ⟨hy, by linarith⟩
  have ydI : y + δ ∈ Icc (0:ℝ) 1 := ⟨by linarith, hyd⟩
  set v : ℝ → ℝ → Fin s → ℝ := fun a b => Function.update (Function.update z j b) i a with hv
  haveI := two_prob (1/4) (3/4) (m := 1/2) (by norm_num) (by norm_num)
  set μU := two (1/4) (3/4) (1/2) with hμU
  set κ : Fin s → Kernel (Fin 3) ℝ := Function.update
    (fun _ => ker (Measure.dirac 0) (Measure.dirac 1) (Measure.dirac (1/2))) i
    (ker (Measure.dirac 0) (Measure.dirac 1) μU) with hκ
  haveI : ∀ k, IsMarkovKernel (κ k) := by
    intro k
    rcases eq_or_ne k i with rfl | h
    · simp only [hκ, Function.update_self]; exact ker_markov _ _ _
    · simp only [hκ, Function.update_of_ne h]; exact ker_markov _ _ _
  set p : Fin s → ℝ × ℝ × ℝ := Function.update (Function.update (fun k => (1 - z k, z k, 0)) j (1 - y - δ, y, δ)) i
    (1 - x - e, x - e, 2 * e) with hp
  have pos : ∀ k, 0 ≤ (p k).1 ∧ 0 ≤ (p k).2.1 ∧ 0 ≤ (p k).2.2 ∧ (p k).1 + (p k).2.1 + (p k).2.2 = 1 := by
    intro k
    rcases eq_or_ne k i with rfl | h
    · simp only [hp, Function.update_self]
      exact ⟨by linarith, hxl.le, by linarith, by ring⟩
    rcases eq_or_ne k j with rfl | h'
    · simp only [hp, Function.update_of_ne h, Function.update_self]
      exact ⟨by linarith, hy, hδ, by ring⟩
    · simp only [hp, Function.update_of_ne h, Function.update_of_ne h']
      have a := hz.1 k; have b := hz.2 k
      simp only [Pi.zero_apply, Pi.one_apply] at a b
      exact ⟨by linarith, a, le_rfl, by ring⟩
  set π : Fin s → Measure (Fin 3) := fun k => mix (p k).1 (p k).2.1 (p k).2.2 with hπ
  haveI : ∀ k, IsProbabilityMeasure (π k) := fun k =>
    mix_prob (pos k).1 (pos k).2.1 (pos k).2.2.1 (pos k).2.2.2
  have d01 : ∀ c : ℝ, c ∈ Icc (0:ℝ) 1 → ∀ᵐ x ∂(Measure.dirac c), x ∈ Icc (0:ℝ) 1 := fun c hc =>
    (ae_dirac_iff measurableSet_Icc).2 hc
  have supp : ∀ (k : Fin s) (w : Fin 3), ∀ᵐ x ∂κ k w, x ∈ Icc (0:ℝ) 1 := by
    intro k w
    rcases eq_or_ne k i with rfl | h
    · simp only [hκ, Function.update_self]
      fin_cases w
      · exact d01 0 ⟨le_rfl, zero_le_one⟩
      · exact d01 1 ⟨zero_le_one, le_rfl⟩
      · exact two_ae _ _ _ _ measurableSet_Icc ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    · simp only [hκ, Function.update_of_ne h]
      fin_cases w
      · exact d01 0 ⟨le_rfl, zero_le_one⟩
      · exact d01 1 ⟨zero_le_one, le_rfl⟩
      · exact d01 _ ⟨by norm_num, by norm_num⟩
  -- the other scenarios do not depend on the pool size
  have Sk : ∀ k, k ≠ i → ∀ n, 0 < n → ∀ t ∈ Ioo (0:ℝ) 1,
      S (π k) (κ k) n t = Function.update z j (if t < 1/2 then y + δ else y) k := by
    intro k h n hn t ht
    have t0 : ¬ t < 0 := not_lt.2 ht.1.le
    simp only [hπ, hκ, Function.update_of_ne h]
    rw [S_mix (pos k).1 (pos k).2.1 (pos k).2.2.1, av_dirac _ _ hn, av_dirac _ _ hn, av_dirac _ _ hn,
      if_neg t0, if_pos ht.2]
    rcases eq_or_ne k j with rfl | h'
    · simp only [hp, Function.update_of_ne h, Function.update_self]
      split_ifs <;> ring
    · simp only [hp, Function.update_of_ne h, Function.update_of_ne h']
      ring
  have Si : ∀ n, 0 < n → ∀ t ∈ Ioo (0:ℝ) 1, S (π i) (κ i) n t = (x - e) + 2 * e * av μU n t := by
    intro n hn t ht
    have t0 : ¬ t < 0 := not_lt.2 ht.1.le
    simp only [hπ, hκ, Function.update_self]
    rw [S_mix (pos i).1 (pos i).2.1 (pos i).2.2.1, av_dirac _ _ hn, av_dirac _ _ hn, if_neg t0, if_pos ht.2]
    simp only [hp, Function.update_self]
    ring
  have vec : ∀ n, 0 < n → ∀ t ∈ Ioo (0:ℝ) 1,
      (fun k => S (π k) (κ k) n (0 + (1 - 0) * t))
        = v ((x - e) + 2 * e * av μU n t) (if t < 1/2 then y + δ else y) := by
    intro n hn t ht
    funext k
    rw [show (0:ℝ) + (1 - 0) * t = t by ring]
    rcases eq_or_ne k i with rfl | h
    · simp only [hv, Function.update_self, Si n hn t ht]
    · simp only [hv, Function.update_of_ne h]
      exact Sk k h n hn t ht
  set F : ℕ → ℝ → ℝ := fun n t => g (fun k => S (π k) (κ k) n (0 + (1 - 0) * t)) with hF
  have key : ∀ n, 0 < n → ∫ t in (0:ℝ)..1, F n t ≤ ∫ t in (0:ℝ)..1, F 1 t := fun n hn =>
    hP (Fin 3) π κ supp 1 n one_pos hn
  -- pool of size one
  have q : ∀ t ∈ Ioo (0:ℝ) 1, av μU 1 t = (1/2) * (if t < 1/4 then 1 else 0) + (1/2) * (if t < 3/4 then 1 else 0) := by
    intro t _
    rw [av_one, hμU, two_real _ _ (by norm_num) (by norm_num) measurableSet_Ioi]
    simp only [Set.mem_Ioi]; norm_num
  have piece : ∀ (a b c : ℝ) (w : Fin s → ℝ), 0 ≤ a → a ≤ b → b ≤ 1 → c = b - a →
      (∀ t ∈ Ioo a b, v ((x - e) + 2 * e * av μU 1 t) (if t < 1/2 then y + δ else y) = w) →
      IntervalIntegrable (F 1) volume a b ∧ ∫ t in a..b, F 1 t = c * g w := by
    intro a b c w ha hab hb hc h
    subst hc
    refine int_const hab fun t ht => ?_
    have t01 : t ∈ Ioo (0:ℝ) 1 := ⟨ha.trans_lt ht.1, ht.2.trans_le hb⟩
    simp only [hF]
    rw [vec 1 one_pos t t01, h t ht]
  have p1 := piece 0 (1/4) (1/4) (v (x + e) (y + δ)) le_rfl (by norm_num) (by norm_num) (by norm_num)
    fun t ht => by
      have h2 : t < 3/4 := by linarith [ht.2]
      have h3 : t < 1/2 := by linarith [ht.2]
      rw [q t ⟨ht.1, by linarith [ht.2]⟩, if_pos ht.2, if_pos h2, if_pos h3]; congr 1; ring
  have p2 := piece (1/4) (1/2) (1/4) (v x (y + δ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    fun t ht => by
      have h1 : ¬ t < 1/4 := not_lt.2 ht.1.le
      have h2 : t < 3/4 := by linarith [ht.2]
      rw [q t ⟨by linarith [ht.1], by linarith [ht.2]⟩, if_neg h1, if_pos h2, if_pos ht.2]; congr 1; ring
  have p3 := piece (1/2) (3/4) (1/4) (v x y) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    fun t ht => by
      have h1 : ¬ t < 1/4 := not_lt.2 (by linarith [ht.1])
      have h3 : ¬ t < 1/2 := not_lt.2 ht.1.le
      rw [q t ⟨by linarith [ht.1], by linarith [ht.2]⟩, if_neg h1, if_pos ht.2, if_neg h3]; congr 1; ring
  have p4 := piece (3/4) 1 (1/4) (v (x - e) y) (by norm_num) (by norm_num) le_rfl (by norm_num)
    fun t ht => by
      have h1 : ¬ t < 1/4 := not_lt.2 (by linarith [ht.1])
      have h2 : ¬ t < 3/4 := not_lt.2 ht.1.le
      have h3 : ¬ t < 1/2 := not_lt.2 (by linarith [ht.1])
      rw [q t ⟨by linarith [ht.1], ht.2⟩, if_neg h1, if_neg h2, if_neg h3]; congr 1; ring
  have one : ∫ t in (0:ℝ)..1, F 1 t = (1/4) * g (v (x+e) (y+δ)) + (1/4) * g (v x (y+δ))
      + (1/4) * g (v x y) + (1/4) * g (v (x-e) y) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals ((p1.1.trans p2.1).trans p3.1) p4.1,
      ← intervalIntegral.integral_add_adjacent_intervals (p1.1.trans p2.1) p3.1,
      ← intervalIntegral.integral_add_adjacent_intervals p1.1 p2.1, p1.2, p2.2, p3.2, p4.2]
  -- large pools
  set lim : ℝ → ℝ := fun t => if t < 1/2 then g (v (x+e) (y+δ)) else g (v (x-e) y) with hlim
  have vmem : ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1, v a b ∈ Icc (0 : Fin s → ℝ) 1 := fun a ha b hb =>
    upd_mem (upd_mem hz j hb) i ha
  have one1 : (1 : Fin s → ℝ) ∈ Icc (0 : Fin s → ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have zero0 : (0 : Fin s → ℝ) ∈ Icc (0 : Fin s → ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have Smem : ∀ n t, (fun k => S (π k) (κ k) n t) ∈ Icc (0 : Fin s → ℝ) 1 := fun n t =>
    ⟨fun k => (S_mem (κ k) (π k) n t).1, fun k => (S_mem (κ k) (π k) n t).2⟩
  have Fanti : ∀ n, Antitone (F n) := by
    intro n a b hab
    refine hg (Smem _ _) (Smem _ _) fun k => S_anti (κ k) (π k) n ?_
    linarith
  have large : Tendsto (fun n => ∫ t in (0:ℝ)..1, F n t) atTop (nhds (∫ t in (0:ℝ)..1, lim t)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => |g 0| + |g 1|) ?_ ?_
      intervalIntegrable_const ?_
    · exact Eventually.of_forall fun n => (Fanti n).measurable.aestronglyMeasurable
    · refine Eventually.of_forall fun n => ae_of_all _ fun t _ => ?_
      have a := hg zero0 (Smem n (0 + (1-0)*t)) (Smem n (0 + (1-0)*t)).1
      have b := hg (Smem n (0 + (1-0)*t)) one1 (Smem n (0 + (1-0)*t)).2
      rw [Real.norm_eq_abs, abs_le]
      simp only [hF]
      constructor
      · have := neg_abs_le (g 0); have := abs_nonneg (g 1); linarith
      · have := le_abs_self (g 1); have := abs_nonneg (g 0); linarith
    · have h1 : ∀ᵐ t : ℝ, t ≠ 1 := by rw [ae_iff]; simp
      have h2 : ∀ᵐ t : ℝ, t ≠ 1/2 := by rw [ae_iff]; simp
      filter_upwards [h1, h2] with t t1 t2 ht
      rw [Set.uIoc_of_le zero_le_one] at ht
      have t01 : t ∈ Ioo (0:ℝ) 1 := ⟨ht.1, lt_of_le_of_ne ht.2 t1⟩
      set b := if t < 1/2 then y + δ else y with hb
      have bI : b ∈ Icc (0:ℝ) 1 := by rw [hb]; split_ifs <;> assumption
      have cont := (section_of_spm hg hP i _ (upd_mem hz j bI)).1
      have tl : Tendsto (fun n => (x - e) + 2 * e * av μU n t) atTop
          (nhds (if t < 1/2 then x + e else x - e)) := by
        have := ((av_lln t t2).const_mul (2 * e)).const_add (x - e)
        refine this.trans (le_of_eq (congrArg nhds ?_))
        split_ifs <;> ring
      have tI : (if t < 1/2 then x + e else x - e) ∈ Ioo (0:ℝ) 1 := by
        split_ifs <;> constructor <;> linarith
      have := (cont.continuousAt (Ioo_mem_nhds tI.1 tI.2)).tendsto.comp tl
      have el : lim t = g (v (if t < 1/2 then x + e else x - e) b) := by
        simp only [hlim, hb]; split_ifs <;> rfl
      rw [el]
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      simp only [Function.comp, hF]
      rw [vec n hn t t01]
  have q1 := int_const (F := lim) (c := g (v (x+e) (y+δ))) (a := 0) (b := 1/2) (by norm_num)
    fun t ht => by simp only [hlim, if_pos ht.2]
  have q2 := int_const (F := lim) (c := g (v (x-e) y)) (a := 1/2) (b := 1) (by norm_num)
    fun t ht => by simp only [hlim, if_neg (not_lt.2 ht.1.le)]
  rw [← intervalIntegral.integral_add_adjacent_intervals q1.1 q2.1, q1.2, q2.2] at large
  have := le_of_tendsto large ((eventually_gt_atTop 0).mono fun n hn => key n hn)
  rw [one] at this
  simp only [hv] at this ⊢
  linarith

theorem good_of_spm : Good g := by
  refine ⟨fun i z hz => (section_of_spm hg hP i z hz).2, fun i z hz z' hz' hzz a ha b hb hab => ?_⟩
  rcases hab.eq_or_lt with rfl | hab'
  · simp
  classical
  -- change one other coordinate
  have single : ∀ j, j ≠ i → ∀ w ∈ Icc (0 : Fin s → ℝ) 1, ∀ y y' : ℝ, 0 ≤ y → y ≤ y' → y' ≤ 1 →
      g (Function.update (Function.update w j y') i b) - g (Function.update (Function.update w j y') i a) ≤
      g (Function.update (Function.update w j y) i b) - g (Function.update (Function.update w j y) i a) := by
    intro j hj w hw y y' hy hyy hy'
    have m1 := upd_mem hw j (show y ∈ Icc (0:ℝ) 1 from ⟨hy, hyy.trans hy'⟩)
    have m2 := upd_mem hw j (show y' ∈ Icc (0:ℝ) 1 from ⟨hy.trans hyy, hy'⟩)
    refine incr_of_step _ _ (section_of_spm hg hP i _ m2).1 (section_of_spm hg hP i _ m1).1
      (fun x e he hxl hxr => ?_) a b ha hb hab'
    have := cross_of_spm hg hP i j hj.symm w hw x e y (y' - y) he hxl hxr hy (sub_nonneg.2 hyy) (by linarith)
    rw [add_sub_cancel] at this
    linarith
  set inc : (Fin s → ℝ) → ℝ := fun w => g (Function.update w i b) - g (Function.update w i a) with hinc
  set w : Finset (Fin s) → Fin s → ℝ := fun J k => if k ∈ J then z' k else z k with hw
  have wmem : ∀ J, w J ∈ Icc (0 : Fin s → ℝ) 1 := by
    intro J
    constructor <;> intro k <;> simp only [hw] <;> split_ifs <;>
      first
        | exact hz'.1 k
        | exact hz.1 k
        | exact hz'.2 k
        | exact hz.2 k
  have step : ∀ J, inc (w J) ≤ inc (w ∅) := by
    intro J
    induction J using Finset.induction with
    | empty => exact le_rfl
    | insert j J hj ih =>
      refine le_trans ?_ ih
      have e1 : w (insert j J) = Function.update (w J) j (z' j) := by
        funext k
        rcases eq_or_ne k j with rfl | h
        · simp [hw]
        · simp [hw, h]
      have e0 : w J = Function.update (w J) j (z j) := by
        conv_lhs => rw [← Function.update_eq_self j (w J)]
        simp [hw, hj]
      rcases eq_or_ne j i with rfl | h
      · rw [e1]; simp only [hinc, Function.update_idem, le_refl]
      · have := single j h (w J) (wmem J) (z j) (z' j) (hz.1 j) (hzz j) (hz'.2 j)
        rw [← e0, ← e1] at this
        exact this
  have key := step univ
  have e1 : w univ = z' := by funext k; simp [hw]
  have e0 : w ∅ = z := by funext k; simp [hw]
  rw [e1, e0] at key
  exact key

end Necessity

/-- **The two properties are equivalent** for every monotone S-distortion function, continuous or not. -/
theorem spm_iff_spe (g : (Fin s → ℝ) → ℝ) (hg : MonotoneOn g (Icc 0 1)) : SPM g ↔ SPE g :=
  ⟨fun h => spe_of_good g hg (good_of_spm hg h), spm_of_spe g⟩

/-- the characterisation that comes out of the proof -/
theorem spm_iff_good (g : (Fin s → ℝ) → ℝ) (hg : MonotoneOn g (Icc 0 1)) : SPM g ↔ Good g :=
  ⟨good_of_spm hg, fun h => spm_of_spe g (spe_of_good g hg h)⟩

/-! ### Non-vacuity -/

/-- the discontinuous `g = 1{x = 1}` (worst essential infimum) satisfies both properties -/
example : SPE (fun x : Fin 2 → ℝ => if ∀ i, x i = 1 then (1:ℝ) else 0) := by
  refine spe_of_good _ (fun x _ y hy hxy => ?_) ⟨fun i z _ => ?_, fun i z _ z' _ _ a ha b hb _ => ?_⟩
  · by_cases h : ∀ i, x i = 1
    · have : ∀ i, y i = 1 := fun i => le_antisymm (hy.2 i) (h i ▸ hxy i)
      simp [h, this]
    · simp only [if_neg h]; split_ifs <;> norm_num
  · refine (concaveOn_const (0:ℝ) (convex_Ioo 0 1)).congr fun u hu => ?_
    rw [if_neg]
    intro h
    have := h i
    rw [Function.update_self] at this
    exact hu.2.ne this
  · have h : ∀ (w : Fin 2 → ℝ) (c : ℝ), c ∈ Ioo (0:ℝ) 1 → ¬ ∀ k, Function.update w i c k = 1 := by
      intro w c hc h
      have := h i
      rw [Function.update_self] at this
      exact hc.2.ne this
    simp [h _ a ha, h _ b hb]

end Pooling

#print axioms Pooling.spm_iff_spe
#print axioms Pooling.spm_iff_good
