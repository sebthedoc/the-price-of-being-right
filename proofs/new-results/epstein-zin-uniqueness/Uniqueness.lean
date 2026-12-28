import Mathlib

/-!
Uniqueness of the Epstein-Zin value function for `theta < 0` without growth conditions.

`u z = 1 - β + β * (∫ y, u y ^ θ ∂(K z)) ^ (1/θ)`
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace EZ

variable {Z : Type*} [MeasurableSpace Z]

/-- Standing assumptions: every `K z` is finite and non-zero, `0 < β < 1`, `θ < 0`. -/
structure Model (Z : Type*) [MeasurableSpace Z] where
  K : Kernel Z Z
  β : ℝ
  θ : ℝ
  fin : ∀ z, IsFiniteMeasure (K z)
  ne : ∀ z, K z ≠ 0
  β0 : 0 < β
  β1 : β < 1
  θneg : θ < 0

variable (m : Model Z)

instance (z : Z) : IsFiniteMeasure (m.K z) := m.fin z

noncomputable def I (u : Z → ℝ) (z : Z) : ℝ := ∫ y, u y ^ m.θ ∂(m.K z)

noncomputable def T (u : Z → ℝ) (z : Z) : ℝ := 1 - m.β + m.β * I m u z ^ (1 / m.θ)

/-- A positive measurable solution of `u = 1 - β + β (K u^θ)^(1/θ)`. -/
def IsSol (u : Z → ℝ) : Prop := Measurable u ∧ (∀ z, 0 < u z) ∧ ∀ z, u z = T m u z

/-- `u` is measurable and at least `1 - β`. -/
def Adm (u : Z → ℝ) : Prop := Measurable u ∧ ∀ z, 1 - m.β ≤ u z

variable {m}

lemma c_pos : 0 < 1 - m.β := by linarith [m.β1]

lemma Adm.pos {u : Z → ℝ} (h : Adm m u) (z : Z) : 0 < u z := lt_of_lt_of_le c_pos (h.2 z)

lemma Adm.integrable {u : Z → ℝ} (h : Adm m u) (μ : Measure Z) [IsFiniteMeasure μ] :
    Integrable (fun y => u y ^ m.θ) μ := by
  refine Integrable.of_bound (C := (1 - m.β) ^ m.θ)
    (h.1.pow_const m.θ).aestronglyMeasurable (ae_of_all _ (fun y => ?_))
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (h.pos y).le _)]
  exact Real.rpow_le_rpow_of_nonpos c_pos (h.2 y) m.θneg.le

lemma integral_rpow_pos {u : Z → ℝ} (h : Adm m u) (μ : Measure Z) [IsFiniteMeasure μ]
    (hμ : μ ≠ 0) : 0 < ∫ y, u y ^ m.θ ∂μ := by
  rw [integral_pos_iff_support_of_nonneg (fun y => Real.rpow_nonneg (h.pos y).le _)
    (h.integrable μ)]
  have : Function.support (fun y => u y ^ m.θ) = univ := by
    ext y
    simp [(Real.rpow_pos_of_pos (h.pos y) m.θ).ne']
  rw [this]
  exact Measure.measure_univ_pos.2 hμ

lemma Adm.I_pos {u : Z → ℝ} (h : Adm m u) (z : Z) : 0 < I m u z :=
  integral_rpow_pos h (m.K z) (m.ne z)

lemma measurable_I {u : Z → ℝ} (h : Adm m u) : Measurable (I m u) := by
  have : I m u = fun z => (∫⁻ y, ENNReal.ofReal (u y ^ m.θ) ∂(m.K z)).toReal := by
    funext z
    exact integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ (fun y => Real.rpow_nonneg (h.pos y).le _))
      (h.1.pow_const m.θ).aestronglyMeasurable
  rw [this]
  exact ((h.1.pow_const m.θ).ennreal_ofReal.lintegral_kernel).ennreal_toReal

lemma adm_T {u : Z → ℝ} (h : Adm m u) : Adm m (T m u) := by
  refine ⟨((measurable_I h).pow_const _).const_mul _ |>.const_add _, fun z => ?_⟩
  have := mul_nonneg m.β0.le (Real.rpow_nonneg (h.I_pos z).le (1 / m.θ))
  unfold T
  linarith

lemma inv_theta_nonpos : 1 / m.θ ≤ 0 := (div_neg_of_pos_of_neg one_pos m.θneg).le

lemma T_mono {u v : Z → ℝ} (hu : Adm m u) (hv : Adm m v) (huv : ∀ z, u z ≤ v z) (z : Z) :
    T m u z ≤ T m v z := by
  have h1 : I m v z ≤ I m u z :=
    integral_mono (hv.integrable _) (hu.integrable _)
      (fun y => Real.rpow_le_rpow_of_nonpos (hu.pos y) (huv y) m.θneg.le)
  have h2 := Real.rpow_le_rpow_of_nonpos (hv.I_pos z) h1 (inv_theta_nonpos (m := m))
  have h3 := mul_le_mul_of_nonneg_left h2 m.β0.le
  unfold T
  linarith

/-- A positive solution is at least `1 - β`, so no integral in the equation is a default value. -/
lemma IsSol.adm {u : Z → ℝ} (h : IsSol m u) : Adm m u := by
  refine ⟨h.1, fun z => ?_⟩
  have hI : 0 ≤ I m u z := integral_nonneg (fun y => Real.rpow_nonneg (h.2.1 y).le _)
  have := mul_nonneg m.β0.le (Real.rpow_nonneg hI (1 / m.θ))
  rw [h.2.2 z]
  unfold T
  linarith

/-! ### 1. The minimal solution -/

variable (m) in
noncomputable def iter : ℕ → Z → ℝ
  | 0 => fun _ => 1 - m.β
  | n + 1 => T m (iter n)

variable (m) in
noncomputable def ustar (z : Z) : ℝ := ⨆ n, iter m n z

lemma adm_iter (n : ℕ) : Adm m (iter m n) := by
  induction n with
  | zero => exact ⟨measurable_const, fun _ => le_rfl⟩
  | succ n ih => exact adm_T ih

lemma iter_mono (z : Z) : Monotone (fun n => iter m n z) := by
  have : ∀ n z, iter m n z ≤ iter m (n + 1) z := by
    intro n
    induction n with
    | zero => exact fun z => (adm_iter 1).2 z
    | succ n ih => exact fun z => T_mono (adm_iter n) (adm_iter (n + 1)) ih z
  exact monotone_nat_of_le_succ (fun n => this n z)

lemma iter_le {v : Z → ℝ} (hv : Adm m v) (hsup : ∀ z, T m v z ≤ v z) (n : ℕ) (z : Z) :
    iter m n z ≤ v z := by
  induction n generalizing z with
  | zero => exact hv.2 z
  | succ n ih => exact le_trans (T_mono (adm_iter n) hv ih z) (hsup z)

section Minimal

variable {v : Z → ℝ} (hv : Adm m v) (hsup : ∀ z, T m v z ≤ v z)
include hv hsup

lemma tendsto_iter (z : Z) : Tendsto (fun n => iter m n z) atTop (𝓝 (ustar m z)) :=
  tendsto_atTop_ciSup (iter_mono z)
    ⟨v z, by rintro _ ⟨n, rfl⟩; exact iter_le hv hsup n z⟩

lemma ustar_le (z : Z) : ustar m z ≤ v z := ciSup_le (fun n => iter_le hv hsup n z)

lemma adm_ustar : Adm m (ustar m) := by
  refine ⟨Measurable.iSup (fun n => (adm_iter n).1), fun z => ?_⟩
  exact le_ciSup (f := fun n => iter m n z)
    ⟨v z, by rintro _ ⟨n, rfl⟩; exact iter_le hv hsup n z⟩ 0

lemma ustar_isSol : IsSol m (ustar m) := by
  have hu := adm_ustar hv hsup
  refine ⟨hu.1, hu.pos, fun z => ?_⟩
  have h1 : Tendsto (fun n => I m (iter m n) z) atTop (𝓝 (I m (ustar m) z)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 - m.β) ^ m.θ)
      (fun n => ((adm_iter n).1.pow_const m.θ).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ (fun y => ?_)) (ae_of_all _ (fun y => ?_))
    · rw [Real.norm_of_nonneg (Real.rpow_nonneg ((adm_iter n).pos y).le _)]
      exact Real.rpow_le_rpow_of_nonpos c_pos ((adm_iter n).2 y) m.θneg.le
    · exact (tendsto_iter hv hsup y).rpow_const (Or.inl (hu.pos y).ne')
  have h2 : Tendsto (fun n => iter m (n + 1) z) atTop (𝓝 (T m (ustar m) z)) :=
    ((h1.rpow_const (Or.inl (hu.I_pos z).ne')).const_mul m.β).const_add (1 - m.β)
  exact tendsto_nhds_unique ((tendsto_iter hv hsup z).comp (tendsto_add_atTop_nat 1)) h2

end Minimal

/-- **Item 1.** If there is a supersolution (in particular a solution), the iterates from `1 - β`
increase to a solution `ustar`, and every solution is at least `ustar`. -/
theorem minimal_solution {v : Z → ℝ} (hv : Adm m v) (hsup : ∀ z, T m v z ≤ v z) :
    IsSol m (ustar m) ∧ (∀ z, Monotone (fun n => iter m n z)) ∧
    (∀ z, Tendsto (fun n => iter m n z) atTop (𝓝 (ustar m z))) ∧
    (∀ z, ustar m z ≤ v z) ∧ ∀ u, IsSol m u → ∀ z, ustar m z ≤ u z :=
  ⟨ustar_isSol hv hsup, iter_mono, tendsto_iter hv hsup, ustar_le hv hsup,
    fun _ hu z => ustar_le hu.adm (fun z => (hu.2.2 z).ge) z⟩

lemma IsSol.sup {u : Z → ℝ} (h : IsSol m u) : ∀ z, T m u z ≤ u z := fun z => (h.2.2 z).ge

/-! ### 2. The tilted chain -/

/-- `M u`, recovered from the equation. -/
lemma IsSol.M_eq {u : Z → ℝ} (h : IsSol m u) (z : Z) :
    u z = 1 - m.β + m.β * I m u z ^ (1 / m.θ) ∧ 0 < I m u z ^ (1 / m.θ) ∧
    (I m u z ^ (1 / m.θ)) ^ m.θ = I m u z := by
  refine ⟨h.2.2 z, Real.rpow_pos_of_pos (h.adm.I_pos z) _, ?_⟩
  rw [← Real.rpow_mul (h.adm.I_pos z).le, one_div_mul_cancel m.θneg.ne, Real.rpow_one]

variable (m) in
/-- `Q* f z = ∫ f u*^θ dK z / ∫ u*^θ dK z`. -/
noncomputable def Qs (f : Z → ℝ) (z : Z) : ℝ :=
  (∫ y, f y * ustar m y ^ m.θ ∂(m.K z)) / I m (ustar m) z

variable (m) in
noncomputable def hh (u : Z → ℝ) (z : Z) : ℝ := (u z / ustar m z) ^ m.θ

lemma hh_mul {u : Z → ℝ} (hu : IsSol m u) (y : Z) :
    hh m u y * ustar m y ^ m.θ = u y ^ m.θ := by
  have h1 := (adm_ustar hu.adm hu.sup).pos y
  unfold hh
  rw [Real.div_rpow (hu.2.1 y).le h1.le, div_mul_cancel₀]
  exact (Real.rpow_pos_of_pos h1 _).ne'

lemma Qs_hh {u : Z → ℝ} (hu : IsSol m u) (z : Z) :
    Qs m (hh m u) z = I m u z / I m (ustar m) z := by
  unfold Qs I
  simp only [hh_mul hu]

/-- **Item 2.** `h = (u*/u)^|θ|` lies in `(0,1]`, `Q* h ≤ h`, equality only where `u = u*`. -/
theorem superharmonic {u : Z → ℝ} (hu : IsSol m u) (z : Z) :
    0 < hh m u z ∧ hh m u z ≤ 1 ∧ Qs m (hh m u) z ≤ hh m u z ∧
    (Qs m (hh m u) z = hh m u z → u z = ustar m z) := by
  have hs := ustar_isSol hu.adm hu.sup
  have hle : ∀ y, ustar m y ≤ u y := ustar_le hu.adm hu.sup
  have hus := hs.2.1 z
  have huz := hu.2.1 z
  obtain ⟨e1, p1, q1⟩ := hu.M_eq z
  obtain ⟨e2, p2, q2⟩ := hs.M_eq z
  set M := I m u z ^ (1 / m.θ) with hM
  set M' := I m (ustar m) z ^ (1 / m.θ) with hM'
  have hMM : M' ≤ M := by
    have h1 : m.β * M' ≤ m.β * M := by have := hle z; linarith
    exact le_of_mul_le_mul_left h1 m.β0
  have hQ : Qs m (hh m u) z = (M / M') ^ m.θ := by
    rw [Qs_hh hu, Real.div_rpow p1.le p2.le, q1, q2]
  have hcross : u z * M' = ustar m z * M + (1 - m.β) * (M' - M) := by
    rw [e1, e2]; ring
  refine ⟨Real.rpow_pos_of_pos (div_pos huz hus) _, ?_, ?_, ?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos ((one_le_div hus).2 (hle z)) m.θneg.le
  · rw [hQ]
    refine Real.rpow_le_rpow_of_nonpos (div_pos huz hus) ?_ m.θneg.le
    rw [div_le_div_iff₀ hus p2]
    have := mul_nonpos_of_nonneg_of_nonpos (c_pos (m := m)).le (sub_nonpos.2 hMM)
    nlinarith
  · intro heq
    by_contra hne
    have hlt : ustar m z < u z := lt_of_le_of_ne (hle z) (Ne.symm hne)
    have hMlt : M' < M := by
      have h1 : m.β * M' < m.β * M := by linarith
      exact lt_of_mul_lt_mul_left h1 m.β0.le
    have h2 : u z / ustar m z < M / M' := by
      rw [div_lt_div_iff₀ hus p2]
      have := mul_neg_of_pos_of_neg (c_pos (m := m)) (sub_neg.2 hMlt)
      nlinarith
    have h3 := Real.rpow_lt_rpow_of_neg (div_pos huz hus) h2 m.θneg
    rw [hQ] at heq
    exact absurd heq (ne_of_lt h3)

/-- The defect `h - Q* h` is uniformly positive where `u`, `u*` are bounded and `h` is away
from one. -/
lemma defect {u : Z → ℝ} (hu : IsSol m u) (B κ : ℝ) (hκ : 0 < κ) (hκ1 : κ < 1) :
    ∃ d > 0, ∀ z, u z ≤ B → hh m u z ≤ 1 - κ → Qs m (hh m u) z ≤ hh m u z - d := by
  set c := 1 - m.β with hc
  have hc0 : 0 < c := c_pos
  by_cases hB : c ≤ B
  swap
  · exact ⟨1, one_pos, fun z h _ => absurd (le_trans (hu.adm.2 z) h) hB⟩
  have hBpos : 0 < B := lt_of_lt_of_le hc0 hB
  set r : ℝ := (1 - κ) ^ (1 / m.θ) with hr
  have hr1 : 1 < r :=
    Real.one_lt_rpow_of_pos_of_lt_one_of_neg (by linarith) (by linarith)
      (div_neg_of_pos_of_neg one_pos m.θneg)
  set lam : ℝ := c / B * ((r - 1) / r) with hlam
  have hlam0 : 0 < lam :=
    mul_pos (div_pos hc0 hBpos) (div_pos (by linarith) (by linarith))
  have h1lam : (1 + lam) ^ m.θ < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by linarith) m.θneg
  refine ⟨(B / c) ^ m.θ * (1 - (1 + lam) ^ m.θ),
    mul_pos (Real.rpow_pos_of_pos (div_pos hBpos hc0) _) (by linarith), fun z hzB hzh => ?_⟩
  have hs := ustar_isSol hu.adm hu.sup
  have hle : ustar m z ≤ u z := ustar_le hu.adm hu.sup z
  have hus := hs.2.1 z
  have huz := hu.2.1 z
  have husc : c ≤ ustar m z := hs.adm.2 z
  obtain ⟨e1, p1, q1⟩ := hu.M_eq z
  obtain ⟨e2, p2, q2⟩ := hs.M_eq z
  set M := I m u z ^ (1 / m.θ) with hM
  set M' := I m (ustar m) z ^ (1 / m.θ) with hM'
  have hQ : Qs m (hh m u) z = (M / M') ^ m.θ := by
    rw [Qs_hh hu, Real.div_rpow p1.le p2.le, q1, q2]
  set t := u z / ustar m z with ht
  have ht0 : 0 < t := div_pos huz hus
  have hhz : hh m u z = t ^ m.θ := rfl
  -- `t ≥ r`
  have htr : r ≤ t := by
    have h1 : (1 - κ) ^ (1 / m.θ) ≤ (t ^ m.θ) ^ (1 / m.θ) :=
      Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos ht0 _) (hhz ▸ hzh)
        (inv_theta_nonpos (m := m))
    rwa [← Real.rpow_mul ht0.le, mul_one_div_cancel m.θneg.ne, Real.rpow_one] at h1
  have htB : t ≤ B / c := div_le_div₀ hBpos.le hzB hc0 husc
  -- `M / M' ≥ t (1 + lam)`
  have hgap : t * (1 + lam) ≤ M / M' := by
    have htu : u z = t * ustar m z := by rw [ht, div_mul_cancel₀ _ hus.ne']
    have hbM : m.β * M = u z - c := by linarith
    have hbM' : m.β * M' = ustar m z - c := by linarith
    rw [le_div_iff₀ p2]
    have key : t * (1 + lam) * (ustar m z - c) ≤ u z - c := by
      have h1 : lam * (t * (ustar m z - c)) ≤ c * (t - 1) := by
        have h2 : lam * (t * (ustar m z - c)) ≤ lam * (t * B) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ ht0.le) hlam0.le
          have := le_trans hle hzB
          linarith
        have h3 : lam * (t * B) = c * ((r - 1) / r * t) := by
          rw [hlam]; field_simp
        have h4 : (r - 1) / r * t ≤ t - 1 := by
          have h5 : (r - 1) / r * t = t - t / r := by
            have : r ≠ 0 := by linarith
            field_simp
          have h6 : 1 ≤ t / r := (one_le_div (by linarith)).2 htr
          linarith
        have := mul_le_mul_of_nonneg_left h4 hc0.le
        linarith
      rw [htu]
      nlinarith
    have h7 : m.β * (t * (1 + lam) * M') ≤ m.β * M := by
      have h8 : m.β * (t * (1 + lam) * M') = t * (1 + lam) * (m.β * M') := by ring
      rw [h8, hbM', hbM]
      exact key
    exact le_of_mul_le_mul_left h7 m.β0
  have h9 : (M / M') ^ m.θ ≤ t ^ m.θ * (1 + lam) ^ m.θ := by
    rw [← Real.mul_rpow ht0.le (by linarith)]
    exact Real.rpow_le_rpow_of_nonpos (mul_pos ht0 (by linarith)) hgap m.θneg.le
  have h10 : (B / c) ^ m.θ ≤ t ^ m.θ := Real.rpow_le_rpow_of_nonpos ht0 htB m.θneg.le
  have h11 := mul_le_mul_of_nonneg_right h10 (by linarith : 0 ≤ 1 - (1 + lam) ^ m.θ)
  rw [hQ, hhz]
  nlinarith

/-! ### 3. Uniqueness -/

variable (m) in
/-- Drift condition: `β^θ K F ≤ F` wherever `F > R₀`. -/
def Drift (F : Z → ℝ) (R₀ : ℝ) : Prop :=
  Measurable F ∧ (∀ z, 0 ≤ F z) ∧
  ∀ z, R₀ < F z →
    ENNReal.ofReal (m.β ^ m.θ) * ∫⁻ y, ENNReal.ofReal (F y) ∂(m.K z) ≤ ENNReal.ofReal (F z)

lemma Drift.real {F : Z → ℝ} {R₀ : ℝ} (hF : Drift m F R₀) {z : Z} (hz : R₀ < F z) :
    Integrable F (m.K z) ∧ m.β ^ m.θ * ∫ y, F y ∂(m.K z) ≤ F z := by
  have hb : 0 < m.β ^ m.θ := Real.rpow_pos_of_pos m.β0 _
  have h := hF.2.2 z hz
  have hfin : ∫⁻ y, ENNReal.ofReal (F y) ∂(m.K z) ≠ ∞ := by
    intro htop
    rw [htop, ENNReal.mul_top (by simpa using hb)] at h
    exact ENNReal.ofReal_ne_top (top_le_iff.1 h)
  have hae : 0 ≤ᵐ[m.K z] F := ae_of_all _ hF.2.1
  have hint : Integrable F (m.K z) :=
    ⟨hF.1.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hae).2 hfin.lt_top⟩
  refine ⟨hint, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint hae, ← ENNReal.ofReal_mul hb.le] at h
  exact (ENNReal.ofReal_le_ofReal_iff (hF.2.1 z)).1 h

/-- A solution equals the minimal one if `β^θ K F ≤ F` outside `{F ≤ R₀}` and every solution is
bounded on every set `{F ≤ R}`. -/
theorem eq_ustar {F : Z → ℝ} {R₀ : ℝ} (hF : Drift m F R₀)
    (hb : ∀ u, IsSol m u → ∀ R, ∃ B, ∀ z, F z ≤ R → u z ≤ B)
    {u : Z → ℝ} (hu : IsSol m u) : ∀ z, u z = ustar m z := by
  have hs := ustar_isSol hu.adm hu.sup
  set c := 1 - m.β with hc
  have hc0 : 0 < c := c_pos
  have hθ := m.θneg
  have hIs : ∀ z, 0 < I m (ustar m) z := fun z => hs.adm.I_pos z
  have hw : ∀ z, 0 < ustar m z ^ m.θ := fun z => Real.rpow_pos_of_pos (hs.2.1 z) _
  have hwc : ∀ z, ustar m z ^ m.θ ≤ c ^ m.θ := fun z =>
    Real.rpow_le_rpow_of_nonpos hc0 (hs.adm.2 z) hθ.le
  have hsh := fun z => superharmonic hu z
  set h := hh m u with hh_def
  -- `Q* h` is an average of `h`
  have hQ : ∀ (z : Z) (a : ℝ), (∀ y, a ≤ h y) → a ≤ Qs m h z := by
    intro z a ha
    rw [Qs_hh hu, le_div_iff₀ (hIs z)]
    unfold I
    rw [← integral_const_mul]
    refine integral_mono ((hs.adm.integrable _).const_mul a) (hu.adm.integrable _) (fun y => ?_)
    have := mul_le_mul_of_nonneg_right (ha y) (hw y).le
    rwa [hh_mul hu y] at this
  set S : Set ℝ := insert 1 (h '' {z | F z ≤ R₀}) with hS
  have hSne : S.Nonempty := ⟨1, mem_insert _ _⟩
  have hSbdd : BddBelow S := by
    refine ⟨0, fun x hx => ?_⟩
    rcases hx with rfl | ⟨z, _, rfl⟩
    · exact zero_le_one
    · exact (hsh z).1.le
  set a := sInf S with ha
  have ha1 : a ≤ 1 := csInf_le hSbdd (mem_insert _ _)
  have haC : ∀ z, F z ≤ R₀ → a ≤ h z := fun z hz =>
    csInf_le hSbdd (mem_insert_of_mem _ ⟨z, hz, rfl⟩)
  -- (a) minimum principle
  have hmin : ∀ z, a ≤ h z := by
    intro z0
    by_contra hcon
    push Not at hcon
    have hden : 0 < F z0 / ustar m z0 ^ m.θ + 1 := by
      have := div_nonneg (hF.2.1 z0) (hw z0).le
      linarith
    set ε := (a - h z0) / (2 * (F z0 / ustar m z0 ^ m.θ + 1)) with hε
    have hε0 : 0 < ε := div_pos (by linarith) (by linarith)
    set g : Z → ℝ := fun z => h z + ε * (F z / ustar m z ^ m.θ) - a with hg
    have hV : ∀ z, 0 ≤ ε * (F z / ustar m z ^ m.θ) := fun z =>
      mul_nonneg hε0.le (div_nonneg (hF.2.1 z) (hw z).le)
    have hg0 : g z0 < 0 := by
      have h1 : ε * (F z0 / ustar m z0 ^ m.θ + 1) = (a - h z0) / 2 := by
        rw [hε]; field_simp
      have h2 : ε * (F z0 / ustar m z0 ^ m.θ) ≤ (a - h z0) / 2 := by
        rw [← h1, mul_add]
        linarith
      simp only [hg]
      linarith
    have hglb : ∀ z, -1 ≤ g z := by
      intro z
      have := (hsh z).1
      have := hV z
      simp only [hg]
      linarith
    have hbdd : BddBelow (range g) := ⟨-1, by rintro _ ⟨z, rfl⟩; exact hglb z⟩
    have : Nonempty Z := ⟨z0⟩
    set μ := sInf (range g) with hμ
    have hμg : ∀ z, μ ≤ g z := fun z => csInf_le hbdd (mem_range_self z)
    have hμ0 : μ < 0 := lt_of_le_of_lt (hμg z0) hg0
    have hμ1 : -1 ≤ μ := le_csInf (range_nonempty g) (by rintro _ ⟨z, rfl⟩; exact hglb z)
    set κ := -μ / 2 with hκ
    have hκ0 : 0 < κ := by rw [hκ]; linarith
    have hκ1 : κ < 1 := by rw [hκ]; linarith
    obtain ⟨B, hB⟩ := hb u hu (c ^ m.θ / ε)
    obtain ⟨d, hd0, hd⟩ := defect hu B κ hκ0 hκ1
    obtain ⟨_, ⟨z, rfl⟩, hz⟩ := exists_lt_of_csInf_lt (range_nonempty g)
      (show sInf (range g) < μ + min d κ by
        have := lt_min hd0 hκ0
        rw [← hμ]; linarith)
    have hmd := min_le_left d κ
    have hmk := min_le_right d κ
    have hgz : g z < -κ := by rw [hκ] at hz hmk ⊢; linarith
    have hout : R₀ < F z := by
      by_contra hin
      push Not at hin
      have := haC z hin
      have := hV z
      simp only [hg] at hgz
      linarith
    have hhz : h z ≤ 1 - κ := by
      have := hV z
      simp only [hg] at hgz
      linarith
    have hFz : F z ≤ c ^ m.θ / ε := by
      have h1 : ε * (F z / ustar m z ^ m.θ) < 1 := by
        have := (hsh z).1
        simp only [hg] at hgz
        linarith
      have h2 : ε * F z < ustar m z ^ m.θ := by
        have h3 := mul_lt_mul_of_pos_right h1 (hw z)
        rwa [mul_assoc, div_mul_cancel₀ _ (hw z).ne', one_mul] at h3
      rw [le_div_iff₀ hε0, mul_comm]
      exact le_trans h2.le (hwc z)
    have hdz := hd z (hB z hFz) hhz
    obtain ⟨hint, hdr⟩ := hF.real hout
    -- `Q* (F / w*) ≤ F / w*`
    have hIw : ustar m z ^ m.θ ≤ m.β ^ m.θ * I m (ustar m) z := by
      obtain ⟨e, p, q⟩ := hs.M_eq z
      have h1 : m.β * I m (ustar m) z ^ (1 / m.θ) ≤ ustar m z := by linarith
      have h2 := Real.rpow_le_rpow_of_nonpos (mul_pos m.β0 p) h1 hθ.le
      rwa [Real.mul_rpow m.β0.le p.le, q] at h2
    have hVQ : (∫ y, F y ∂(m.K z)) / I m (ustar m) z ≤ F z / ustar m z ^ m.θ := by
      rw [div_le_div_iff₀ (hIs z) (hw z)]
      have h1 : 0 ≤ ∫ y, F y ∂(m.K z) := integral_nonneg hF.2.1
      have h2 := mul_le_mul_of_nonneg_left hIw h1
      have h3 := mul_le_mul_of_nonneg_right hdr (hIs z).le
      nlinarith
    -- `μ ≤ Q* g`
    have hQg : μ * I m (ustar m) z ≤
        I m u z + ε * (∫ y, F y ∂(m.K z)) - a * I m (ustar m) z := by
      have i1 : Integrable (fun y => u y ^ m.θ) (m.K z) := hu.adm.integrable _
      have i2 : Integrable (fun y => ustar m y ^ m.θ) (m.K z) := hs.adm.integrable _
      have i3 : Integrable (fun y => u y ^ m.θ + ε * F y) (m.K z) := i1.add (hint.const_mul ε)
      have h1 : ∫ y, μ * ustar m y ^ m.θ ∂(m.K z)
          ≤ ∫ y, (u y ^ m.θ + ε * F y - a * ustar m y ^ m.θ) ∂(m.K z) := by
        refine integral_mono (i2.const_mul μ) (i3.sub (i2.const_mul a)) (fun y => ?_)
        have h2 := mul_le_mul_of_nonneg_right (hμg y) (hw y).le
        have h3 : g y * ustar m y ^ m.θ
            = u y ^ m.θ + ε * F y - a * ustar m y ^ m.θ := by
          simp only [hg]
          rw [sub_mul, add_mul, show h y * ustar m y ^ m.θ = u y ^ m.θ from hh_mul hu y,
            mul_assoc, div_mul_cancel₀ _ (hw y).ne']
        rw [h3] at h2
        exact h2
      rw [integral_const_mul, integral_sub i3 (i2.const_mul a),
        integral_add i1 (hint.const_mul ε), integral_const_mul, integral_const_mul] at h1
      exact h1
    have hQg' : μ ≤ Qs m h z + ε * ((∫ y, F y ∂(m.K z)) / I m (ustar m) z) - a := by
      have h1 : Qs m h z + ε * ((∫ y, F y ∂(m.K z)) / I m (ustar m) z) - a
          = (I m u z + ε * (∫ y, F y ∂(m.K z)) - a * I m (ustar m) z) / I m (ustar m) z := by
        rw [Qs_hh hu]
        have := (hIs z).ne'
        field_simp
      rw [h1, le_div_iff₀ (hIs z)]
      exact hQg
    have h4 := mul_le_mul_of_nonneg_left hVQ hε0.le
    have h5 : g z = h z + ε * (F z / ustar m z ^ m.θ) - a := rfl
    linarith
  -- (b) `a = 1`
  have haone : a = 1 := by
    by_contra hne
    have hlt : a < 1 := lt_of_le_of_ne ha1 hne
    have ha0 : 0 ≤ a := le_csInf hSne (fun x hx => by
      rcases hx with rfl | ⟨z, _, rfl⟩
      · exact zero_le_one
      · exact (hsh z).1.le)
    set κ := (1 - a) / 2 with hκ
    have hκ0 : 0 < κ := by rw [hκ]; linarith
    have hκ1 : κ < 1 := by rw [hκ]; linarith
    obtain ⟨B, hB⟩ := hb u hu R₀
    obtain ⟨d, hd0, hd⟩ := defect hu B κ hκ0 hκ1
    obtain ⟨x, hxS, hx⟩ := exists_lt_of_csInf_lt hSne
      (show sInf S < a + min d κ by
        have := lt_min hd0 hκ0
        rw [← ha]; linarith)
    have hmd := min_le_left d κ
    have hmk := min_le_right d κ
    rcases hxS with rfl | ⟨z, hz, rfl⟩
    · rw [hκ] at hmk
      linarith
    · have hhz : h z ≤ 1 - κ := by rw [hκ] at hmk ⊢; linarith
      have h1 := hd z (hB z hz) hhz
      have h2 := hQ z a hmin
      linarith
  intro z
  have h1 : 1 ≤ h z := haone ▸ hmin z
  have h2 : h z = 1 := le_antisymm (hsh z).2.1 h1
  have h3 := (hsh z).2.2.1
  refine (hsh z).2.2.2 (le_antisymm h3 ?_)
  rw [h2]
  exact hQ z 1 (fun y => haone ▸ hmin y)

/-- **Item 3, general form.** -/
theorem unique_of_bounded {F : Z → ℝ} {R₀ : ℝ} (hF : Drift m F R₀)
    (hb : ∀ u, IsSol m u → ∀ R, ∃ B, ∀ z, F z ≤ R → u z ≤ B)
    {u v : Z → ℝ} (hu : IsSol m u) (hv : IsSol m v) : u = v := by
  funext z
  rw [eq_ustar hF hb hu z, eq_ustar hF hb hv z]

/-- **Item 3, condition on `K` alone**: on every set `{F ≤ R}` the kernel lies above one
non-zero measure. -/
theorem unique_of_minorised {F : Z → ℝ} {R₀ : ℝ} (hF : Drift m F R₀)
    (hmin : ∀ R, ∃ ν : Measure Z, ν ≠ 0 ∧ ∀ z, F z ≤ R → ν ≤ m.K z)
    {u v : Z → ℝ} (hu : IsSol m u) (hv : IsSol m v) : u = v := by
  refine unique_of_bounded hF (fun u hu R => ?_) hu hv
  obtain ⟨ν, hν, hle⟩ := hmin R
  by_cases hne : ∃ z, F z ≤ R
  swap
  · exact ⟨0, fun z hz => absurd ⟨z, hz⟩ hne⟩
  obtain ⟨z1, hz1⟩ := hne
  have : IsFiniteMeasure ν := isFiniteMeasure_of_le _ (hle z1 hz1)
  have hpos := integral_rpow_pos hu.adm ν hν
  refine ⟨1 - m.β + m.β * (∫ y, u y ^ m.θ ∂ν) ^ (1 / m.θ), fun z hz => ?_⟩
  have h1 : ∫ y, u y ^ m.θ ∂ν ≤ I m u z :=
    integral_mono_measure (hle z hz)
      (ae_of_all _ (fun y => Real.rpow_nonneg (hu.2.1 y).le _)) (hu.adm.integrable _)
  have h2 := Real.rpow_le_rpow_of_nonpos hpos h1 (inv_theta_nonpos (m := m))
  have h3 := mul_le_mul_of_nonneg_left h2 m.β0.le
  rw [hu.2.2 z]
  unfold T
  linarith

/-! ### 4. The scalar Gaussian model -/

section Gauss

/-- Weight of the growth factor after integrating out `e'`. -/
noncomputable def wt (μ g d x : ℝ) : ℝ := Real.exp (g * (μ + x) + g ^ 2 * d ^ 2 / 2)

/-- `K(x, dx') = E exp(g Δ) · N(ρx, v)(dx')`, with `v = s²`. -/
noncomputable def gker (ρ : ℝ) (v : ℝ≥0) (μ g d : ℝ) : Kernel ℝ ℝ where
  toFun x := ENNReal.ofReal (wt μ g d x) • (gaussianReal 0 v).map (fun y => ρ * x + y)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ (fun A hA => ?_)
    have h1 : ∀ x : ℝ, (gaussianReal 0 v).map (fun y => ρ * x + y) A
        = gaussianReal 0 v (Prod.mk x ⁻¹' ((fun p : ℝ × ℝ => ρ * p.1 + p.2) ⁻¹' A)) := by
      intro x
      rw [Measure.map_apply (by fun_prop) hA]
      rfl
    simp only [smul_apply, smul_eq_mul, h1]
    refine Measurable.mul ?_ (measurable_measure_prodMk_left
      ((by fun_prop : Measurable fun p : ℝ × ℝ => ρ * p.1 + p.2) hA))
    unfold wt
    fun_prop

variable {ρ : ℝ} {v : ℝ≥0} {μ g d : ℝ}

lemma gker_apply (x : ℝ) :
    gker ρ v μ g d x = ENNReal.ofReal (wt μ g d x) • (gaussianReal 0 v).map (fun y => ρ * x + y) :=
  rfl

lemma map_shift (x : ℝ) : (gaussianReal 0 v).map (fun y => ρ * x + y) = gaussianReal (ρ * x) v := by
  have := gaussianReal_map_const_add (μ := 0) (v := v) (ρ * x)
  simpa using this

/-- The kernel is the expectation in the model: `E f(ρx + s e) exp(g (μ + x + d e'))`. -/
lemma gker_eq_expectation (s x : ℝ) (f : ℝ → ℝ) (hf : Measurable f) :
    ∫ y, f y ∂(gker ρ (s ^ 2).toNNReal μ g d x)
      = ∫ e, (∫ e', f (ρ * x + s * e) * Real.exp (g * (μ + x + d * e'))
          ∂(gaussianReal 0 1)) ∂(gaussianReal 0 1) := by
  have hmgf : ∫ e', Real.exp (g * (μ + x + d * e')) ∂(gaussianReal 0 1) = wt μ g d x := by
    have h1 : ∀ e', Real.exp (g * (μ + x + d * e'))
        = Real.exp (g * (μ + x)) * Real.exp (g * d * id e') := by
      intro e'
      rw [← Real.exp_add]
      congr 1
      simp only [id]
      ring
    have h2 : ∫ e', Real.exp (g * d * id e') ∂(gaussianReal 0 1)
        = Real.exp ((g * d) ^ 2 / 2) := by
      have := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) (g * d)
      unfold mgf at this
      rw [this]
      congr 1
      simp
    simp only [h1]
    rw [integral_const_mul, h2, ← Real.exp_add]
    unfold wt
    congr 1
    ring
  have hmap : (gaussianReal 0 1).map (fun e => s * e) = gaussianReal 0 (s ^ 2).toNNReal := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · ring
    · ext
      simp [Real.coe_toNNReal _ (sq_nonneg s)]
  have hwt : 0 ≤ wt μ g d x := (Real.exp_pos _).le
  rw [gker_apply, integral_smul_measure, ENNReal.toReal_ofReal hwt,
    integral_map (by fun_prop) hf.aestronglyMeasurable, ← hmap,
    integral_map (by fun_prop)
      (show AEStronglyMeasurable (fun y => f (ρ * x + y)) ((gaussianReal 0 1).map (fun e => s * e))
        from (hf.comp (measurable_const_add (ρ * x))).aestronglyMeasurable)]
  simp only [integral_const_mul, hmgf]
  rw [integral_mul_const, smul_eq_mul, mul_comm]

/-- The Gaussian model as a `Model`. -/
noncomputable def gauss (ρ : ℝ) (v : ℝ≥0) (μ g d β θ : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hθ : θ < 0) : Model ℝ where
  K := gker ρ v μ g d
  β := β
  θ := θ
  fin x := by
    rw [gker_apply]
    exact Measure.smul_finite _ ENNReal.ofReal_ne_top
  ne x := by
    rw [gker_apply, map_shift]
    intro h
    have := congrArg (fun ν : Measure ℝ => ν univ) h
    simp [wt] at this
    exact absurd this (not_le.2 (Real.exp_pos _))
  β0 := hβ0
  β1 := hβ1
  θneg := hθ

lemma integrable_exp_abs (a b : ℝ) (ha : 0 ≤ a) :
    Integrable (fun y => Real.exp (a * |b + y|)) (gaussianReal 0 v) ∧
    ∫ y, Real.exp (a * |b + y|) ∂(gaussianReal 0 v)
      ≤ 2 * Real.exp (a ^ 2 * v / 2) * Real.exp (a * |b|) := by
  have hi : ∀ t : ℝ, Integrable (fun y => Real.exp (t * y)) (gaussianReal 0 v) :=
    fun t => integrable_exp_mul_gaussianReal t
  have hm : ∀ t : ℝ, ∫ y, Real.exp (t * y) ∂(gaussianReal 0 v) = Real.exp (t ^ 2 * v / 2) := by
    intro t
    have := congrFun (mgf_id_gaussianReal (μ := 0) (v := v)) t
    unfold mgf at this
    simp only [id] at this
    rw [this]
    congr 1
    ring
  have hbound : ∀ y, Real.exp (a * |b + y|)
      ≤ Real.exp (a * |b|) * (Real.exp (a * y) + Real.exp (-a * y)) := by
    intro y
    have h1 : Real.exp (a * |b + y|) ≤ Real.exp (a * |b|) * Real.exp (a * |y|) := by
      rw [← Real.exp_add, ← mul_add]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (abs_add_le b y) ha)
    have h2 : Real.exp (a * |y|) ≤ Real.exp (a * y) + Real.exp (-a * y) := by
      rcases abs_cases y with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h]; linarith [Real.exp_pos (-a * y)]
      · rw [h, mul_neg, ← neg_mul]; linarith [Real.exp_pos (a * y)]
    exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)
  have hdom : Integrable (fun y => Real.exp (a * |b|) * (Real.exp (a * y) + Real.exp (-a * y)))
      (gaussianReal 0 v) := ((hi a).add (hi (-a))).const_mul _
  have hint : Integrable (fun y => Real.exp (a * |b + y|)) (gaussianReal 0 v) :=
    hdom.mono' (by fun_prop) (ae_of_all _ (fun y => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hbound y))
  refine ⟨hint, le_trans (integral_mono hint hdom hbound) (le_of_eq ?_)⟩
  rw [integral_const_mul, integral_add (hi a) (hi (-a)), hm, hm, neg_sq]
  ring

variable {β θ : ℝ} {hβ0 : 0 < β} {hβ1 : β < 1} {hθ : θ < 0}

lemma gauss_drift (hρ : |ρ| < 1) (a : ℝ) (ha : |g| < a * (1 - |ρ|)) :
    ∃ R₀, Drift (gauss ρ v μ g d β θ hβ0 hβ1 hθ) (fun x => Real.exp (a * |x|)) R₀ := by
  have h1ρ : 0 < 1 - |ρ| := by linarith
  have ha0 : 0 < a := by
    by_contra h
    push Not at h
    have := mul_nonpos_of_nonpos_of_nonneg h h1ρ.le
    linarith [abs_nonneg g]
  set δ := a * (1 - |ρ|) - |g| with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  set C := Real.log (β ^ θ) + g * μ + g ^ 2 * d ^ 2 / 2 + Real.log 2 + a ^ 2 * v / 2 with hC
  refine ⟨Real.exp (a * (C / δ)), by fun_prop, fun x => (Real.exp_pos _).le, fun x hx => ?_⟩
  have hx' : C / δ < |x| :=
    lt_of_mul_lt_mul_left (Real.exp_lt_exp.1 hx) ha0.le
  have hCx : C ≤ δ * |x| := by
    rw [div_lt_iff₀ hδ0] at hx'
    linarith
  have hbθ : 0 < β ^ θ := Real.rpow_pos_of_pos hβ0 _
  have hwt : 0 ≤ wt μ g d x := (Real.exp_pos _).le
  obtain ⟨hint, hle⟩ := integrable_exp_abs (v := v) a (ρ * x) ha0.le
  change ENNReal.ofReal (β ^ θ) * ∫⁻ y, ENNReal.ofReal (Real.exp (a * |y|)) ∂(gker ρ v μ g d x)
    ≤ ENNReal.ofReal (Real.exp (a * |x|))
  rw [gker_apply, lintegral_smul_measure, lintegral_map (by fun_prop) (by fun_prop),
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ (fun y => (Real.exp_pos _).le)),
    smul_eq_mul, ← ENNReal.ofReal_mul hwt, ← ENNReal.ofReal_mul hbθ.le]
  refine ENNReal.ofReal_le_ofReal ?_
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle hwt) hbθ.le) ?_
  have hrw : β ^ θ * (wt μ g d x * (2 * Real.exp (a ^ 2 * v / 2) * Real.exp (a * |ρ * x|)))
      = Real.exp (Real.log (β ^ θ) + (g * (μ + x) + g ^ 2 * d ^ 2 / 2) + Real.log 2
          + a ^ 2 * v / 2 + a * |ρ * x|) := by
    simp only [Real.exp_add, Real.exp_log hbθ, Real.exp_log (two_pos (α := ℝ)), wt]
    ring
  rw [hrw]
  refine Real.exp_le_exp.2 ?_
  have h1 : g * x ≤ |g| * |x| := by rw [← abs_mul]; exact le_abs_self _
  rw [abs_mul]
  have h2 : δ * |x| = a * |x| - a * (|ρ| * |x|) - |g| * |x| := by rw [hδ]; ring
  rw [h2, hC] at hCx
  nlinarith

lemma gauss_minorised (hv : v ≠ 0) {a : ℝ} (ha : 0 < a) (R : ℝ) :
    ∃ ν : Measure ℝ, ν ≠ 0 ∧ ∀ x, Real.exp (a * |x|) ≤ R →
      ν ≤ (gauss ρ v μ g d β θ hβ0 hβ1 hθ).K x := by
  set L := |Real.log R| / a with hL
  have hL0 : 0 ≤ L := div_nonneg (abs_nonneg _) ha.le
  have hv0 : (0:ℝ) < v := by
    have : 0 < v := pos_iff_ne_zero.2 hv
    exact_mod_cast this
  set wlo := Real.exp (g * μ - |g| * L + g ^ 2 * d ^ 2 / 2) with hwlo
  set plo := (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(1 + |ρ| * L) ^ 2 / (2 * v)) with hplo
  have hplo0 : 0 < plo :=
    mul_pos (inv_pos.2 (Real.sqrt_pos.2 (by positivity))) (Real.exp_pos _)
  refine ⟨(ENNReal.ofReal wlo * ENNReal.ofReal plo) • volume.restrict (Icc (-1:ℝ) 1), ?_,
    fun x hx => ?_⟩
  · intro h
    have h1 := congrArg (fun ν : Measure ℝ => ν univ) h
    have h2 : (0:ℝ) < 1 - -1 := by norm_num
    rw [Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, smul_eq_mul] at h1
    exact mul_ne_zero (mul_ne_zero (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
      (ENNReal.ofReal_pos.2 hplo0).ne') (ENNReal.ofReal_pos.2 h2).ne' h1
  have hxL : |x| ≤ L := by
    have h1 : a * |x| ≤ Real.log R := by
      have := Real.log_le_log (Real.exp_pos _) hx
      rwa [Real.log_exp] at this
    rw [hL, le_div_iff₀ ha, mul_comm]
    exact le_trans h1 (le_abs_self _)
  change _ ≤ gker ρ v μ g d x
  rw [gker_apply, map_shift, mul_smul]
  have hw : wlo ≤ wt μ g d x := by
    unfold wt
    refine Real.exp_le_exp.2 ?_
    have h1 : -(|g| * L) ≤ g * x := by
      have h2 : |g * x| ≤ |g| * L := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hxL (abs_nonneg _)
      exact (abs_le.1 h2).1
    nlinarith
  have hdens : ENNReal.ofReal plo • volume.restrict (Icc (-1:ℝ) 1) ≤ gaussianReal (ρ * x) v := by
    refine Measure.le_iff.2 (fun A hA => ?_)
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hA, gaussianReal_apply _ hv,
      ← setLIntegral_const]
    refine le_trans (setLIntegral_mono (measurable_gaussianPDF _ _) (fun y hy => ?_))
      (lintegral_mono_set inter_subset_left)
    have hy := hy.2
    unfold gaussianPDF gaussianPDFReal
    refine ENNReal.ofReal_le_ofReal ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
      (inv_nonneg.2 (Real.sqrt_nonneg _))
    have h1 : |y - ρ * x| ≤ 1 + |ρ| * L := by
      have h2 : |y| ≤ 1 := abs_le.2 ⟨hy.1, hy.2⟩
      have h3 : |ρ * x| ≤ |ρ| * L := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hxL (abs_nonneg _)
      exact le_trans (abs_sub _ _) (add_le_add h2 h3)
    have h4 : (y - ρ * x) ^ 2 ≤ (1 + |ρ| * L) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_right h4 (by positivity)
  refine Measure.le_iff.2 (fun A hA => ?_)
  simp only [smul_apply, smul_eq_mul]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal hw) ?_
  have := hdens A
  simpa only [smul_apply, smul_eq_mul] using this

/-- **Item 4.** Scalar Gaussian state: at most one positive measurable solution, for every
`|ρ| < 1`, `v = s² ≠ 0`, `μ`, `g = 1 - γ`, `d`, `0 < β < 1`, `θ < 0`. -/
theorem gaussian_unique (hρ : |ρ| < 1) (hv : v ≠ 0) {u₁ u₂ : ℝ → ℝ}
    (h₁ : IsSol (gauss ρ v μ g d β θ hβ0 hβ1 hθ) u₁)
    (h₂ : IsSol (gauss ρ v μ g d β θ hβ0 hβ1 hθ) u₂) : u₁ = u₂ := by
  have h1ρ : 0 < 1 - |ρ| := by linarith
  set a := (|g| + 1) / (1 - |ρ|) with ha
  have ha0 : 0 < a := div_pos (by positivity) h1ρ
  have hag : |g| < a * (1 - |ρ|) := by
    rw [ha, div_mul_cancel₀ _ h1ρ.ne']
    linarith
  obtain ⟨R₀, hF⟩ := gauss_drift (v := v) (μ := μ) (d := d) (β := β) (θ := θ)
    (hβ0 := hβ0) (hβ1 := hβ1) (hθ := hθ) hρ a hag
  exact unique_of_minorised hF (gauss_minorised hv ha0) h₁ h₂

/-! ### 5. Non-vacuity -/

/-- For `g ≠ 0` there is a drift `μ` at which the Gaussian model has a solution, hence exactly
one. -/
theorem gaussian_exists (ρ : ℝ) (v : ℝ≥0) (g d β θ : ℝ) (hρ : |ρ| < 1) (hv : v ≠ 0) (hg : g ≠ 0)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hθ : θ < 0) :
    ∃ μ, ∃! u, IsSol (gauss ρ v μ g d β θ hβ0 hβ1 hθ) u := by
  have h1ρ : 0 < 1 - |ρ| := by linarith
  set k := g / θ with hk
  have hk0 : k ≠ 0 := div_ne_zero hg hθ.ne
  set a := |k| / (1 - |ρ|) with ha
  have ha0 : 0 ≤ a := div_nonneg (abs_nonneg _) h1ρ.le
  have hak : |k| + a * |ρ| = a := by
    have : a * (1 - |ρ|) = |k| := div_mul_cancel₀ _ h1ρ.ne'
    linarith
  set c := 1 - β with hc
  have hc0 : 0 < c := by rw [hc]; linarith
  set p := (gaussianReal 0 v).real (Icc (-1:ℝ) 1) with hp
  have hp0 : 0 < p := by
    rw [hp]
    refine ENNReal.toReal_pos (fun h => ?_) (measure_ne_top _ _)
    have h1 := (gaussianReal_absolutelyContinuous' 0 hv) h
    simp at h1
    linarith
  set v1 := c + Real.exp a with hv1
  have hv10 : 0 < v1 := add_pos hc0 (Real.exp_pos _)
  set N := β * p ^ (1 / θ) * Real.exp (g ^ 2 * d ^ 2 / 2 / θ) * v1 with hN
  have hN0 : 0 < N :=
    mul_pos (mul_pos (mul_pos hβ0 (Real.rpow_pos_of_pos hp0 _)) (Real.exp_pos _)) hv10
  set μ := -Real.log N / k with hμ
  have hkμ : k * μ = -Real.log N := by rw [hμ]; field_simp
  refine ⟨μ, ?_⟩
  set m := gauss ρ v μ g d β θ hβ0 hβ1 hθ with hm
  set V : ℝ → ℝ := fun x => c + Real.exp (a * |x|) with hV
  have hVadm : Adm m V := by
    refine ⟨by fun_prop, fun x => ?_⟩
    change c ≤ V x
    simp only [hV]
    linarith [Real.exp_pos (a * |x|)]
  have hsup : ∀ x, T m V x ≤ V x := by
    intro x
    set vmax := c + Real.exp (a * |ρ| * |x| + a) with hvmax
    have hvmax0 : 0 < vmax := add_pos hc0 (Real.exp_pos _)
    have hwt : 0 < wt μ g d x := Real.exp_pos _
    -- lower bound for `K V^θ` from the window `ρ x + [-1, 1]`
    have hlow : wt μ g d x * (p * vmax ^ θ) ≤ I m V x := by
      have hint : Integrable (fun y => V y ^ θ) (m.K x) := hVadm.integrable _
      change wt μ g d x * (p * vmax ^ θ) ≤ ∫ y, V y ^ θ ∂(gker ρ v μ g d x)
      rw [gker_apply, integral_smul_measure, ENNReal.toReal_ofReal hwt.le,
        integral_map (by fun_prop)
          (show AEStronglyMeasurable (fun y => V y ^ θ) ((gaussianReal 0 v).map (fun y => ρ * x + y))
            from (hVadm.1.pow_const θ).aestronglyMeasurable), smul_eq_mul]
      refine mul_le_mul_of_nonneg_left ?_ hwt.le
      have hint' : Integrable (fun y => V (ρ * x + y) ^ θ) (gaussianReal 0 v) := by
        refine Integrable.of_bound (C := c ^ θ)
          ((hVadm.1.comp (measurable_const_add (ρ * x))).pow_const θ).aestronglyMeasurable (ae_of_all _ (fun y => ?_))
        have h1 : c ≤ V (ρ * x + y) := hVadm.2 _
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (le_trans hc0.le h1) _)]
        exact Real.rpow_le_rpow_of_nonpos hc0 h1 hθ.le
      have h1 : ∫ y in Icc (-1:ℝ) 1, vmax ^ θ ∂(gaussianReal 0 v)
          ≤ ∫ y in Icc (-1:ℝ) 1, V (ρ * x + y) ^ θ ∂(gaussianReal 0 v) := by
        refine setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
          hint'.integrableOn measurableSet_Icc (fun y hy => ?_)
        have h2 : |ρ * x + y| ≤ |ρ| * |x| + 1 := by
          rw [← abs_mul]
          exact le_trans (abs_add_le _ _) (add_le_add le_rfl (abs_le.2 ⟨hy.1, hy.2⟩))
        have h3 : V (ρ * x + y) ≤ vmax := by
          simp only [hV, hvmax]
          have h4 := mul_le_mul_of_nonneg_left h2 ha0
          rw [mul_add, mul_one, ← mul_assoc] at h4
          exact add_le_add le_rfl (Real.exp_le_exp.2 h4)
        exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hc0 (hVadm.2 _)) h3 hθ.le
      rw [setIntegral_const, smul_eq_mul, ← hp] at h1
      exact le_trans h1 (setIntegral_le_integral hint' (ae_of_all _ (fun y =>
        Real.rpow_nonneg (le_trans hc0.le (hVadm.2 _)) _)))
    have hM : I m V x ^ (1 / θ) ≤ (wt μ g d x * (p * vmax ^ θ)) ^ (1 / θ) :=
      Real.rpow_le_rpow_of_nonpos (mul_pos hwt (mul_pos hp0 (Real.rpow_pos_of_pos hvmax0 _)))
        hlow (div_neg_of_pos_of_neg one_pos hθ).le
    have hpow : (wt μ g d x * (p * vmax ^ θ)) ^ (1 / θ)
        = Real.exp (k * μ + k * x + g ^ 2 * d ^ 2 / 2 / θ) * p ^ (1 / θ) * vmax := by
      rw [Real.mul_rpow hwt.le (mul_nonneg hp0.le (Real.rpow_nonneg hvmax0.le _)),
        Real.mul_rpow hp0.le (Real.rpow_nonneg hvmax0.le _),
        ← Real.rpow_mul hvmax0.le, mul_one_div_cancel hθ.ne, Real.rpow_one, mul_assoc]
      congr 1
      unfold wt
      rw [← Real.exp_mul]
      congr 1
      rw [hk]
      field_simp
    have hvm : vmax ≤ v1 * Real.exp (a * |ρ| * |x|) := by
      have h1 : 1 ≤ Real.exp (a * |ρ| * |x|) :=
        Real.one_le_exp (mul_nonneg (mul_nonneg ha0 (abs_nonneg _)) (abs_nonneg _))
      have h2 := mul_le_mul_of_nonneg_left h1 hc0.le
      rw [hvmax, hv1, add_mul, Real.exp_add, mul_comm (Real.exp (a * |ρ| * |x|))]
      linarith
    have hfinal : β * I m V x ^ (1 / θ) ≤ Real.exp (a * |x|) := by
      have h1 := mul_le_mul_of_nonneg_left (le_trans hM hpow.le) hβ0.le
      refine le_trans h1 ?_
      have h2 : β * (Real.exp (k * μ + k * x + g ^ 2 * d ^ 2 / 2 / θ) * p ^ (1 / θ) * vmax)
          ≤ β * (Real.exp (k * μ + k * x + g ^ 2 * d ^ 2 / 2 / θ) * p ^ (1 / θ)
              * (v1 * Real.exp (a * |ρ| * |x|))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvm
          (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hp0.le _))) hβ0.le
      refine le_trans h2 ?_
      have h3 : β * (Real.exp (k * μ + k * x + g ^ 2 * d ^ 2 / 2 / θ) * p ^ (1 / θ)
          * (v1 * Real.exp (a * |ρ| * |x|)))
          = N * Real.exp (k * μ) * Real.exp (k * x + a * |ρ| * |x|) := by
        rw [hN, Real.exp_add, Real.exp_add, Real.exp_add]
        ring
      have h4 : N * Real.exp (k * μ) = 1 := by
        rw [hkμ, Real.exp_neg, Real.exp_log hN0, mul_inv_cancel₀ hN0.ne']
      rw [h3, h4, one_mul]
      refine Real.exp_le_exp.2 ?_
      have h5 : k * x ≤ |k| * |x| := by rw [← abs_mul]; exact le_abs_self _
      have h6 : |k| * |x| + a * |ρ| * |x| = a * |x| := by rw [← add_mul, hak]
      linarith
    change c + β * I m V x ^ (1 / θ) ≤ c + Real.exp (a * |x|)
    linarith
  have hsol := (minimal_solution hVadm hsup).1
  exact ⟨ustar m, hsol, fun u hu => gaussian_unique hρ hv hu hsol⟩

end Gauss

/-! ### The condition on the chain is needed -/

/-- The chain that only moves up, with constant growth factor `k`. -/
noncomputable def upward (k β θ : ℝ) (hk : 0 < k) (hβ0 : 0 < β) (hβ1 : β < 1) (hθ : θ < 0) :
    Model ℕ where
  K := ⟨fun n => ENNReal.ofReal k • Measure.dirac (n + 1), measurable_of_countable _⟩
  β := β
  θ := θ
  fin n := Measure.smul_finite (Measure.dirac (n + 1)) ENNReal.ofReal_ne_top
  ne n := by
    intro h
    have := congrArg (fun ν : Measure ℕ => ν univ) h
    simp at this
    exact absurd this (not_le.2 hk)
  β0 := hβ0
  β1 := hβ1
  θneg := hθ

theorem upward_not_unique (k β θ : ℝ) (hk : 0 < k) (hβ0 : 0 < β) (hβ1 : β < 1) (hθ : θ < 0)
    (hb : β * k ^ (1 / θ) < 1) (t : ℝ) (ht : 0 ≤ t) :
    IsSol (upward k β θ hk hβ0 hβ1 hθ)
      (fun n => (1 - β) / (1 - β * k ^ (1 / θ)) + t * (1 / (β * k ^ (1 / θ))) ^ n) := by
  set b := β * k ^ (1 / θ) with hbdef
  have hb0 : 0 < b := mul_pos hβ0 (Real.rpow_pos_of_pos hk _)
  set u : ℕ → ℝ := fun n => (1 - β) / (1 - b) + t * (1 / b) ^ n with hu
  have hupos : ∀ n, 0 < u n := fun n => by
    have h1 : 0 < (1 - β) / (1 - b) := div_pos (by linarith) (by linarith)
    have h2 : 0 ≤ t * (1 / b) ^ n := mul_nonneg ht (pow_nonneg (by positivity) _)
    simp only [hu]; linarith
  refine ⟨measurable_of_countable _, hupos, fun n => ?_⟩
  have hI : I (upward k β θ hk hβ0 hβ1 hθ) u n = k * u (n + 1) ^ θ := by
    change ∫ y, u y ^ θ ∂(ENNReal.ofReal k • Measure.dirac (n + 1)) = _
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hk.le, smul_eq_mul]
  change u n = 1 - β + β * I (upward k β θ hk hβ0 hβ1 hθ) u n ^ (1 / θ)
  rw [hI, Real.mul_rpow hk.le (Real.rpow_nonneg (hupos _).le _),
    ← Real.rpow_mul (hupos _).le, mul_one_div_cancel hθ.ne, Real.rpow_one, ← mul_assoc, ← hbdef]
  simp only [hu, pow_succ]
  have h1 : 1 - b ≠ 0 := by linarith
  have h2 := hb0.ne'
  field_simp
  ring

/-- The parameters of the previous theorem exist, so the witness is not empty. -/
theorem upward_two_solutions : ∃ m : Model ℕ, ∃ u v, IsSol m u ∧ IsSol m v ∧ u ≠ v := by
  have hθ : (-1:ℝ) < 0 := by norm_num
  have hb : (1/2 : ℝ) * (1:ℝ) ^ (1 / (-1:ℝ)) < 1 := by rw [Real.one_rpow]; norm_num
  refine ⟨upward 1 (1/2) (-1) one_pos (by norm_num) (by norm_num) hθ, _, _,
    upward_not_unique 1 (1/2) (-1) one_pos (by norm_num) (by norm_num) hθ hb 0 le_rfl,
    upward_not_unique 1 (1/2) (-1) one_pos (by norm_num) (by norm_num) hθ hb 1 zero_le_one,
    fun h => ?_⟩
  have := congrFun h 0
  simp at this

/-! ## Part 2 -/

/-! ### A condition is needed even with a stationary chain -/

section Reset

variable (θ β p r : ℝ)

/-- From `n` go to `n+1` with weight `p`, to `0` with weight `(1-p) r^n`. -/
noncomputable def resetMeasure (n : ℕ) : Measure ℕ :=
  ENNReal.ofReal p • Measure.dirac (n + 1) + ENNReal.ofReal ((1 - p) * r ^ n) • Measure.dirac 0

noncomputable def reset (hp0 : 0 < p) (hβ0 : 0 < β) (hβ1 : β < 1) (hθ : θ < 0) : Model ℕ where
  K := ⟨resetMeasure p r, measurable_of_countable _⟩
  β := β
  θ := θ
  fin n := by
    change IsFiniteMeasure (resetMeasure p r n)
    unfold resetMeasure
    have := Measure.smul_finite (Measure.dirac (n + 1)) (c := ENNReal.ofReal p)
      ENNReal.ofReal_ne_top
    have := Measure.smul_finite (Measure.dirac 0) (c := ENNReal.ofReal ((1 - p) * r ^ n))
      ENNReal.ofReal_ne_top
    infer_instance
  ne n := by
    change resetMeasure p r n ≠ 0
    intro h
    have h1 := congrArg (fun ν : Measure ℕ => ν univ) h
    unfold resetMeasure at h1
    simp at h1
    exact absurd h1.1 (not_le.2 hp0)
  β0 := hβ0
  β1 := hβ1
  θneg := hθ

variable {θ β p r}

/-- **Item 1.** Every `s ∈ (0, w̄]` is the value `u(0)^θ` of a solution. -/
theorem reset_continuum (hθ : θ < 0) (hβ0 : 0 < β) (hβ1 : β < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (hr0 : 0 < r) (ha : β ^ (-θ) < p) (hC : 1 - p * (1 - r) ≤ β ^ (-θ)) (s : ℝ) (hs0 : 0 < s)
    (hs : s ≤ ((1 - β) / (1 - β * p ^ (1 / θ))) ^ θ) :
    ∃ u, IsSol (reset θ β p r hp0 hβ0 hβ1 hθ) u ∧ u 0 ^ θ = s := by
  set c := 1 - β with hc
  have hc0 : 0 < c := by rw [hc]; linarith
  set a := β ^ (-θ) with haa
  have ha0 : 0 < a := Real.rpow_pos_of_pos hβ0 _
  have hθ' : θ ≠ 0 := hθ.ne
  have hinv : 1 / θ < 0 := div_neg_of_pos_of_neg one_pos hθ
  -- `β p^(1/θ) < 1`
  have hbp : β * p ^ (1 / θ) < 1 := by
    have h1 := Real.rpow_lt_rpow_of_neg ha0 ha hinv
    have h2 : a ^ (1 / θ) = β⁻¹ := by
      rw [haa, ← Real.rpow_mul hβ0.le, show -θ * (1 / θ) = -1 by field_simp, Real.rpow_neg_one]
    rw [h2] at h1
    have h3 := mul_lt_mul_of_pos_left h1 hβ0
    rwa [mul_inv_cancel₀ hβ0.ne'] at h3
  set q := c / (1 - β * p ^ (1 / θ)) with hq
  have hq0 : 0 < q := div_pos hc0 (by linarith)
  have hcq : c ≤ q := by
    rw [hq, le_div_iff₀ (by linarith)]
    have : 0 ≤ β * p ^ (1 / θ) := mul_nonneg hβ0.le (Real.rpow_nonneg hp0.le _)
    nlinarith
  set wbar := q ^ θ with hwbar
  -- the inverse of `Φ`
  set inv : ℝ → ℝ := fun w => ((w ^ (1 / θ) - c) / β) ^ θ with hinvdef
  have hbig : ∀ w, 0 < w → w ≤ wbar → q ≤ w ^ (1 / θ) := by
    intro w hw hle
    have := Real.rpow_le_rpow_of_nonpos hw hle hinv.le
    rwa [hwbar, ← Real.rpow_mul hq0.le, mul_one_div_cancel hθ', Real.rpow_one] at this
  have hgt : ∀ w, 0 < w → w ≤ wbar → c < w ^ (1 / θ) := by
    intro w hw hle
    refine lt_of_lt_of_le ?_ (hbig w hw hle)
    rw [hq, lt_div_iff₀ (by linarith)]
    have : 0 < β * p ^ (1 / θ) := mul_pos hβ0 (Real.rpow_pos_of_pos hp0 _)
    nlinarith
  have hinvpos : ∀ w, 0 < w → w ≤ wbar → 0 < inv w := fun w hw hle =>
    Real.rpow_pos_of_pos (div_pos (sub_pos.2 (hgt w hw hle)) hβ0) _
  have haθ : β⁻¹ ^ θ = a := by
    rw [haa, Real.inv_rpow hβ0.le, Real.rpow_neg hβ0.le]
  have hlow : ∀ w, 0 < w → w ≤ wbar → a * w ≤ inv w := by
    intro w hw hle
    have h1 : (w ^ (1 / θ) - c) / β ≤ w ^ (1 / θ) / β :=
      div_le_div_of_nonneg_right (by linarith) hβ0.le
    have h2 := Real.rpow_le_rpow_of_nonpos (div_pos (sub_pos.2 (hgt w hw hle)) hβ0) h1 hθ.le
    have h3 : (w ^ (1 / θ) / β) ^ θ = a * w := by
      rw [div_eq_mul_inv, Real.mul_rpow (Real.rpow_nonneg hw.le _) (inv_nonneg.2 hβ0.le),
        ← Real.rpow_mul hw.le, one_div_mul_cancel hθ', Real.rpow_one, haθ, mul_comm]
    rwa [h3] at h2
  have hupp : ∀ w, 0 < w → w ≤ wbar → inv w ≤ p * w := by
    intro w hw hle
    set t := w ^ (1 / θ) with ht
    have htq := hbig w hw hle
    have ht0 : 0 < t := lt_of_lt_of_le hq0 htq
    have htw : t ^ θ = w := by
      rw [ht, ← Real.rpow_mul hw.le, one_div_mul_cancel hθ', Real.rpow_one]
    have h1 : p ^ (1 / θ) * t ≤ (t - c) / β := by
      rw [le_div_iff₀ hβ0]
      have h2 : c ≤ t * (1 - β * p ^ (1 / θ)) := by
        rw [hq, div_le_iff₀ (by linarith)] at htq
        exact htq
      nlinarith
    have h3 := Real.rpow_le_rpow_of_nonpos (mul_pos (Real.rpow_pos_of_pos hp0 _) ht0) h1 hθ.le
    rwa [Real.mul_rpow (Real.rpow_nonneg hp0.le _) ht0.le, ← Real.rpow_mul hp0.le,
      one_div_mul_cancel hθ', Real.rpow_one, htw] at h3
  -- the recursion
  let w : ℕ → ℝ := fun n => Nat.rec s (fun k x => (inv x - (1 - p) * r ^ k * s) / p) n
  have hw0 : w 0 = s := rfl
  have hwsucc : ∀ n, w (n + 1) = (inv (w n) - (1 - p) * r ^ n * s) / p := fun n => rfl
  set lam := a / p with hlam
  have hlam0 : 0 < lam := div_pos ha0 hp0
  have hlamr : r < lam := by
    rw [hlam, lt_div_iff₀ hp0]
    nlinarith
  set C := (1 - p) / (p * (lam - r)) with hCd
  have hden : 0 < p * (lam - r) := mul_pos hp0 (by linarith)
  have hC0 : 0 ≤ C := div_nonneg (by linarith) hden.le
  have hC1 : C ≤ 1 := by
    rw [hCd, div_le_one hden, hlam, mul_sub, mul_div_cancel₀ _ hp0.ne']
    nlinarith
  have hCeq : (1 - p) / p = C * (lam - r) := by
    rw [hCd]
    have : lam - r ≠ 0 := by linarith
    field_simp
  have key : ∀ n, 0 < w n ∧ w n ≤ wbar ∧ s * ((1 - C) * lam ^ n + C * r ^ n) ≤ w n := by
    intro n
    induction n with
    | zero =>
      refine ⟨hs0, hs, ?_⟩
      rw [hw0, pow_zero, pow_zero]
      linarith
    | succ n ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      have hlow' : s * ((1 - C) * lam ^ (n + 1) + C * r ^ (n + 1)) ≤ w (n + 1) := by
        have h4 : lam * w n - (1 - p) / p * r ^ n * s ≤ w (n + 1) := by
          rw [hwsucc]
          have h5 : lam * w n - (1 - p) / p * r ^ n * s
              = (a * w n - (1 - p) * r ^ n * s) / p := by
            rw [hlam]; ring
          rw [h5]
          have := hlow (w n) h1 h2
          exact div_le_div_of_nonneg_right (by linarith) hp0.le
        have h6 := mul_le_mul_of_nonneg_left h3 hlam0.le
        have h7 : s * ((1 - C) * lam ^ (n + 1) + C * r ^ (n + 1))
            = lam * (s * ((1 - C) * lam ^ n + C * r ^ n)) - (1 - p) / p * r ^ n * s := by
          rw [hCeq, pow_succ, pow_succ]; ring
        linarith
      have hpos : 0 < w (n + 1) := by
        refine lt_of_lt_of_le (mul_pos hs0 ?_) hlow'
        have h8 : 0 ≤ (1 - C) * lam ^ (n + 1) :=
          mul_nonneg (by linarith) (pow_nonneg hlam0.le _)
        rcases eq_or_lt_of_le hC0 with h | h
        · rw [← h]; simp only [sub_zero, one_mul, zero_mul, add_zero]; exact pow_pos hlam0 _
        · have := mul_pos h (pow_pos hr0 (n + 1)); linarith
      refine ⟨hpos, le_trans ?_ h2, hlow'⟩
      rw [hwsucc, div_le_iff₀ hp0]
      have := hupp (w n) h1 h2
      have : 0 ≤ (1 - p) * r ^ n * s :=
        mul_nonneg (mul_nonneg (by linarith) (pow_nonneg hr0.le _)) hs0.le
      linarith
  set u : ℕ → ℝ := fun n => w n ^ (1 / θ) with hu
  have huθ : ∀ n, u n ^ θ = w n := fun n => by
    simp only [hu]
    rw [← Real.rpow_mul (key n).1.le, one_div_mul_cancel hθ', Real.rpow_one]
  refine ⟨u, ⟨measurable_of_countable _,
    fun n => Real.rpow_pos_of_pos (key n).1 _, fun n => ?_⟩, by rw [huθ, hw0]⟩
  have hI : I (reset θ β p r hp0 hβ0 hβ1 hθ) u n = inv (w n) := by
    change ∫ y, u y ^ θ ∂(resetMeasure p r n) = _
    unfold resetMeasure
    have hi : ∀ (k : ℝ) (m : ℕ), Integrable (fun y => u y ^ θ)
        (ENNReal.ofReal k • Measure.dirac m) := fun k m =>
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    have h2 : 0 ≤ (1 - p) * r ^ n := mul_nonneg (by linarith) (pow_nonneg hr0.le _)
    rw [integral_add_measure (hi _ _) (hi _ _), integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, ENNReal.toReal_ofReal hp0.le, ENNReal.toReal_ofReal h2,
      smul_eq_mul, smul_eq_mul]
    simp only [huθ]
    rw [hw0, hwsucc]
    field_simp
    ring
  change u n = 1 - β + β * I (reset θ β p r hp0 hβ0 hβ1 hθ) u n ^ (1 / θ)
  have h9 := hgt (w n) (key n).1 (key n).2.1
  have h10 : inv (w n) ^ (1 / θ) = (w n ^ (1 / θ) - c) / β := by
    simp only [hinvdef]
    rw [← Real.rpow_mul (div_nonneg (by linarith) hβ0.le), mul_one_div_cancel hθ', Real.rpow_one]
  rw [hI, h10, mul_div_cancel₀ _ hβ0.ne', ← hc]
  simp only [hu]
  ring

/-- The underlying chain. -/
noncomputable def resetChain (p : ℝ) (n : ℕ) : Measure ℕ :=
  ENNReal.ofReal p • Measure.dirac (n + 1) + ENNReal.ofReal (1 - p) • Measure.dirac 0

/-- The growth factor along a step. -/
noncomputable def resetGrowth (r : ℝ) (n y : ℕ) : ℝ≥0∞ :=
  if y = 0 then ENNReal.ofReal (r ^ n) else 1

lemma resetMeasure_eq (hp1 : p ≤ 1) (n : ℕ) :
    resetMeasure p r n = (resetChain p n).withDensity (resetGrowth r n) := by
  have hd : ∀ m : ℕ, (Measure.dirac m).withDensity (resetGrowth r n)
      = resetGrowth r n m • Measure.dirac m := by
    intro m
    refine Measure.ext_of_singleton (fun a => ?_)
    rw [withDensity_apply _ (measurableSet_singleton a), lintegral_singleton, Measure.smul_apply,
      smul_eq_mul]
    by_cases h : a = m
    · subst h; rfl
    · simp [Ne.symm h]
  unfold resetMeasure resetChain
  rw [withDensity_add_measure, withDensity_smul_measure, withDensity_smul_measure, hd, hd]
  congr 1
  · simp [resetGrowth]
  · rw [smul_smul, ENNReal.ofReal_mul (by linarith)]
    simp [resetGrowth]

/-- The stationary law. -/
noncomputable def resetPi (p : ℝ) : Measure ℕ :=
  Measure.sum (fun n => ENNReal.ofReal ((1 - p) * p ^ n) • Measure.dirac n)

lemma resetPi_singleton (n : ℕ) : resetPi p {n} = ENNReal.ofReal ((1 - p) * p ^ n) := by
  unfold resetPi
  rw [Measure.sum_apply _ (measurableSet_singleton n), tsum_eq_single n]
  · simp
  · intro m hm
    simp [hm]

lemma resetChain_bind_singleton (ν : Measure ℕ) (n : ℕ) :
    ν.bind (resetChain p) {n}
      = ∑' m, resetChain p m {n} * ν {m} := by
  rw [Measure.bind_apply (measurableSet_singleton n)
    (measurable_of_countable _).aemeasurable, lintegral_countable']

lemma resetChain_succ (m n : ℕ) : resetChain p m {n + 1}
    = if m = n then ENNReal.ofReal p else 0 := by
  unfold resetChain
  by_cases h : m = n <;> simp [h]

lemma resetChain_zero (m : ℕ) : resetChain p m {0} = ENNReal.ofReal (1 - p) := by
  unfold resetChain
  simp

/-- **Stationarity.** The chain has exactly one stationary probability, the geometric law. -/
theorem reset_stationary (hp0 : 0 < p) (hp1 : p < 1) :
    IsProbabilityMeasure (resetPi p) ∧ (resetPi p).bind (resetChain p) = resetPi p ∧
    ∀ ν : Measure ℕ, IsProbabilityMeasure ν → ν.bind (resetChain p) = ν → ν = resetPi p := by
  have hsum : ∑' n : ℕ, ENNReal.ofReal ((1 - p) * p ^ n) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun n => mul_nonneg (by linarith) (pow_nonneg hp0.le _))
      ((summable_geometric_of_lt_one hp0.le hp1).mul_left _), tsum_mul_left,
      tsum_geometric_of_lt_one hp0.le hp1, mul_inv_cancel₀ (by linarith), ENNReal.ofReal_one]
  have huniv : resetPi p univ = 1 := by
    unfold resetPi
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simpa using hsum
  have hprob : IsProbabilityMeasure (resetPi p) := ⟨huniv⟩
  refine ⟨hprob, ?_, fun ν hν hinv => ?_⟩
  · refine Measure.ext_of_singleton (fun n => ?_)
    rw [resetChain_bind_singleton]
    cases n with
    | zero =>
      simp only [resetChain_zero]
      rw [ENNReal.tsum_mul_left]
      simp only [resetPi_singleton]
      rw [hsum, mul_one]
      simp
    | succ n =>
      simp only [resetChain_succ, ite_mul, zero_mul]
      rw [tsum_ite_eq, resetPi_singleton, resetPi_singleton, ← ENNReal.ofReal_mul hp0.le]
      congr 1
      ring
  · have hstep : ∀ n, ν {n + 1} = ENNReal.ofReal p * ν {n} := by
      intro n
      conv_lhs => rw [← hinv]
      rw [resetChain_bind_singleton]
      simp only [resetChain_succ, ite_mul, zero_mul]
      rw [tsum_ite_eq]
    have hzero : ν {0} = ENNReal.ofReal (1 - p) := by
      conv_lhs => rw [← hinv]
      rw [resetChain_bind_singleton]
      simp only [resetChain_zero]
      rw [ENNReal.tsum_mul_left]
      have : ∑' m, ν {m} = 1 := by
        have h1 := lintegral_countable' (μ := ν) (fun _ => (1:ℝ≥0∞))
        simp only [lintegral_one, one_mul, measure_univ] at h1
        exact h1.symm
      rw [this, mul_one]
    refine Measure.ext_of_singleton (fun n => ?_)
    rw [resetPi_singleton]
    induction n with
    | zero => simpa using hzero
    | succ n ih =>
      rw [hstep, ih, ← ENNReal.ofReal_mul hp0.le]
      congr 1
      ring

/-- The numbers of the worked example satisfy the conditions. -/
theorem reset_example : (0.998:ℝ) ^ (-(-27:ℝ)) < 0.98 ∧
    1 - (0.98:ℝ) * (1 - 0.9) ≤ (0.998:ℝ) ^ (-(-27:ℝ)) := by
  have h : (0.998:ℝ) ^ (-(-27:ℝ)) = (0.998:ℝ) ^ (27:ℕ) := by
    rw [neg_neg]
    exact Real.rpow_natCast _ 27
  rw [h]
  constructor <;> norm_num

end Reset

/-! ### Existence for the scalar Gaussian model -/

section Exist

variable {ρ : ℝ} {v : ℝ≥0} {μ g d β θ : ℝ} {hβ0 : 0 < β} {hβ1 : β < 1} {hθ : θ < 0}

/-- The eigenvalue of `exp (κ x)`, `κ = g/(1-ρ)`. -/
noncomputable def rr (ρ : ℝ) (v : ℝ≥0) (μ g d : ℝ) : ℝ :=
  Real.exp (g * μ + g ^ 2 * d ^ 2 / 2 + (g / (1 - ρ)) ^ 2 * v / 2)

noncomputable def Lam (ρ : ℝ) (v : ℝ≥0) (μ g d β θ : ℝ) : ℝ := β * rr ρ v μ g d ^ (1 / θ)

/-- Change of measure: `K h (x) = r e(x) E[h(x')/e(x')]`, `x' ~ N(ρ x + κ v, v)`. -/
lemma gker_tilt (hρ : |ρ| < 1) (hv : v ≠ 0) (x : ℝ) (h : ℝ → ℝ≥0∞) (hh : Measurable h) :
    ∫⁻ y, h y ∂(gker ρ v μ g d x)
      = ENNReal.ofReal (rr ρ v μ g d * Real.exp (g / (1 - ρ) * x))
        * ∫⁻ y, h y * ENNReal.ofReal (Real.exp (-(g / (1 - ρ)) * y))
            ∂(gaussianReal (ρ * x + g / (1 - ρ) * v) v) := by
  set k := g / (1 - ρ) with hk
  have h1ρ : 1 - ρ ≠ 0 := by have := (abs_lt.1 hρ).2; linarith
  have hv0 : (v:ℝ) ≠ 0 := by exact_mod_cast hv
  have hgk : g + k * ρ = k := by rw [hk]; field_simp; ring
  have hpdf : ∀ y, gaussianPDF 0 v y
      = gaussianPDF (k * v) v y * ENNReal.ofReal (Real.exp (-(k * y) + k ^ 2 * v / 2)) := by
    intro y
    unfold gaussianPDF
    rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
    congr 1
    unfold gaussianPDFReal
    rw [mul_assoc (Real.sqrt (2 * Real.pi * v))⁻¹, ← Real.exp_add]
    congr 2
    field_simp
    ring
  have h1 : ∫⁻ y, h (ρ * x + y) ∂(gaussianReal 0 v)
      = ∫⁻ y, h (ρ * x + y) * ENNReal.ofReal (Real.exp (-(k * y) + k ^ 2 * v / 2))
          ∂(gaussianReal (k * v) v) := by
    rw [gaussianReal_of_var_ne_zero _ hv, gaussianReal_of_var_ne_zero _ hv,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) (by fun_prop),
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
    refine lintegral_congr (fun y => ?_)
    simp only [Pi.mul_apply]
    rw [hpdf y]
    ring
  have h2 : (gaussianReal (k * v) v).map (fun y => ρ * x + y)
      = gaussianReal (ρ * x + k * v) v := by
    have := gaussianReal_map_const_add (μ := k * v) (v := v) (ρ * x)
    rwa [add_comm (k * (v:ℝ))] at this
  rw [gker_apply, lintegral_smul_measure, lintegral_map hh (by fun_prop), h1, ← h2,
    lintegral_map (by fun_prop) (by fun_prop), smul_eq_mul,
    ← lintegral_const_mul _ (by fun_prop), ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_congr (fun y => ?_)
  have hwt : 0 ≤ wt μ g d x := (Real.exp_pos _).le
  have hre : 0 ≤ rr ρ v μ g d * Real.exp (k * x) :=
    mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have e : wt μ g d x * Real.exp (-(k * y) + k ^ 2 * v / 2)
      = rr ρ v μ g d * Real.exp (k * x) * Real.exp (-k * (ρ * x + y)) := by
    unfold wt rr
    rw [← hk, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    linear_combination x * hgk
  have e' := congrArg ENNReal.ofReal e
  rw [ENNReal.ofReal_mul hwt, ENNReal.ofReal_mul hre] at e'
  calc ENNReal.ofReal (wt μ g d x)
        * (h (ρ * x + y) * ENNReal.ofReal (Real.exp (-(k * y) + k ^ 2 * v / 2)))
      = h (ρ * x + y) * (ENNReal.ofReal (wt μ g d x)
          * ENNReal.ofReal (Real.exp (-(k * y) + k ^ 2 * v / 2))) := by ring
    _ = h (ρ * x + y) * (ENNReal.ofReal (rr ρ v μ g d * Real.exp (k * x))
          * ENNReal.ofReal (Real.exp (-k * (ρ * x + y)))) := by rw [e']
    _ = _ := by ring

/-- `N(κv/(1-ρ), v/(1-ρ²))` is stationary for `x' = ρ x + κ v + s e`. -/
lemma stationary (hρ : |ρ| < 1) (k : ℝ) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, (∫⁻ y, f y ∂(gaussianReal (ρ * x + k * v) v))
        ∂(gaussianReal (k * v / (1 - ρ)) (v / (1 - ρ ^ 2).toNNReal))
      = ∫⁻ y, f y ∂(gaussianReal (k * v / (1 - ρ)) (v / (1 - ρ ^ 2).toNNReal)) := by
  have h1ρ : 1 - ρ ≠ 0 := by have := (abs_lt.1 hρ).2; linarith
  have h2ρ : 0 < 1 - ρ ^ 2 := by
    have := (abs_lt.1 hρ)
    nlinarith
  set m0 := k * v / (1 - ρ) with hm0
  set V := v / (1 - ρ ^ 2).toNNReal with hV
  have hinner : ∀ x, ∫⁻ y, f y ∂(gaussianReal (ρ * x + k * v) v)
      = ∫⁻ z, f (ρ * x + z) ∂(gaussianReal (k * v) v) := by
    intro x
    have h2 : (gaussianReal (k * v) v).map (fun z => ρ * x + z)
        = gaussianReal (ρ * x + k * v) v := by
      have := gaussianReal_map_const_add (μ := k * v) (v := v) (ρ * x)
      rwa [add_comm (k * (v:ℝ))] at this
    rw [← h2, lintegral_map hf (by fun_prop)]
  simp only [hinner]
  have hmap : (gaussianReal m0 V).map (fun x => ρ * x)
      = gaussianReal (ρ * m0) (⟨ρ ^ 2, sq_nonneg _⟩ * V) := gaussianReal_map_const_mul ρ
  have hconv : (gaussianReal (ρ * m0) (⟨ρ ^ 2, sq_nonneg _⟩ * V)) ∗ (gaussianReal (k * v) v)
      = gaussianReal m0 V := by
    rw [gaussianReal_conv_gaussianReal]
    congr 1
    · rw [hm0]; field_simp; ring
    · ext
      change ρ ^ 2 * (V:ℝ) + v = V
      rw [hV, NNReal.coe_div, Real.coe_toNNReal _ h2ρ.le]
      have := h2ρ.ne'
      field_simp
      ring
  conv_rhs => rw [← hconv]
  rw [Measure.lintegral_conv hf, ← hmap, lintegral_map (by fun_prop) (by fun_prop)]

/-- **Necessity.** A solution forces `Λ < 1`. -/
theorem gaussian_necessary (hρ : |ρ| < 1) (hv : v ≠ 0) {u : ℝ → ℝ}
    (hu : IsSol (gauss ρ v μ g d β θ hβ0 hβ1 hθ) u) : Lam ρ v μ g d β θ < 1 := by
  set m := gauss ρ v μ g d β θ hβ0 hβ1 hθ with hm
  set k := g / (1 - ρ) with hk
  set r := rr ρ v μ g d with hr
  have hr0 : 0 < r := Real.exp_pos _
  set π := gaussianReal (k * v / (1 - ρ)) (v / (1 - ρ ^ 2).toNNReal) with hπ
  set w : ℝ → ℝ := fun y => u y ^ θ with hw
  have hwpos : ∀ y, 0 < w y := fun y => Real.rpow_pos_of_pos (hu.2.1 y) _
  have hwm : Measurable w := hu.1.pow_const θ
  set c := 1 - β with hc
  have hc0 : 0 < c := by rw [hc]; linarith
  have hwc : ∀ y, w y ≤ c ^ θ := fun y =>
    Real.rpow_le_rpow_of_nonpos hc0 (hu.adm.2 y) hθ.le
  set e1 : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (Real.exp (-k * y)) with he1
  set W : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (w y) with hW
  have hWm : Measurable W := hwm.ennreal_ofReal
  set N := ∫⁻ y, W y * e1 y ∂π with hN
  have hbθ : 0 < β ^ θ := Real.rpow_pos_of_pos hβ0 _
  -- `N` is positive and finite
  have hπ0 : π ≠ 0 := IsProbabilityMeasure.ne_zero π
  have hNpos : N ≠ 0 := by
    have h1 : ∀ y, W y * e1 y ≠ 0 := fun y => by
      refine mul_ne_zero ?_ ?_
      · exact (ENNReal.ofReal_pos.2 (hwpos y)).ne'
      · exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
    intro h
    rw [hN, lintegral_eq_zero_iff (by fun_prop)] at h
    have : ∀ᵐ y ∂π, False := h.mono (fun y hy => h1 y hy)
    rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot] at this
    exact hπ0 this
  have hNfin : N ≠ ∞ := by
    have h1 : N ≤ ∫⁻ y, ENNReal.ofReal (c ^ θ) * e1 y ∂π :=
      lintegral_mono (fun y => mul_le_mul_left (ENNReal.ofReal_le_ofReal (hwc y)) _)
    have h2 : ∫⁻ y, e1 y ∂π ≠ ∞ :=
      (integrable_exp_mul_gaussianReal (-k)).lintegral_lt_top.ne
    rw [lintegral_const_mul _ (by fun_prop)] at h1
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h2) h1
  -- `∫ K w / e dπ = r N`
  have hKw : ∀ x, ∫⁻ y, W y ∂(gker ρ v μ g d x) = ENNReal.ofReal (I m u x) := by
    intro x
    have h1 : Integrable w (m.K x) := hu.adm.integrable _
    exact (ofReal_integral_eq_lintegral_ofReal h1 (ae_of_all _ (fun y => (hwpos y).le))).symm
  have hint : ∫⁻ x, ENNReal.ofReal (I m u x) * e1 x ∂π = ENNReal.ofReal r * N := by
    have h1 : ∀ x, ENNReal.ofReal (I m u x) * e1 x
        = ENNReal.ofReal r * ∫⁻ y, W y * e1 y ∂(gaussianReal (ρ * x + k * v) v) := by
      intro x
      rw [← hKw, gker_tilt hρ hv x W hWm]
      have h2 : ENNReal.ofReal (r * Real.exp (k * x)) * e1 x = ENNReal.ofReal r := by
        simp only [he1]
        rw [← ENNReal.ofReal_mul (mul_nonneg hr0.le (Real.exp_pos _).le), mul_assoc,
          ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, mul_one]
      rw [mul_right_comm, h2]
    simp only [h1]
    have hmeas : Measurable fun x => ∫⁻ y, W y * e1 y ∂(gaussianReal (ρ * x + k * v) v) := by
      have h3 : (fun x => ∫⁻ y, W y * e1 y ∂(gaussianReal (ρ * x + k * v) v))
          = fun x => ∫⁻ z, W (ρ * x + z) * e1 (ρ * x + z) ∂(gaussianReal (k * v) v) := by
        funext x
        have h4 : (gaussianReal (k * v) v).map (fun z => ρ * x + z)
            = gaussianReal (ρ * x + k * v) v := by
          have := gaussianReal_map_const_add (μ := k * v) (v := v) (ρ * x)
          rwa [add_comm (k * (v:ℝ))] at this
        rw [← h4, lintegral_map (by fun_prop) (by fun_prop)]
      rw [h3]
      exact Measurable.lintegral_prod_right' (ν := gaussianReal (k * v) v)
        (f := fun q : ℝ × ℝ => W (ρ * q.1 + q.2) * e1 (ρ * q.1 + q.2)) (by fun_prop)
    rw [lintegral_const_mul _ hmeas, stationary hρ k (fun y => W y * e1 y) (by fun_prop)]
  -- `w < β^θ K w`
  have hlt : ∀ x, W x * e1 x < ENNReal.ofReal (β ^ θ) * (ENNReal.ofReal (I m u x) * e1 x) := by
    intro x
    have hIpos : 0 < I m u x := hu.adm.I_pos x
    have h1 : w x < β ^ θ * I m u x := by
      obtain ⟨e, pM, q⟩ := hu.M_eq x
      have h2 : β * I m u x ^ (1 / θ) < u x := by
        change β * I m u x ^ (1 / θ) < u x
        have h5 : u x = 1 - β + β * I m u x ^ (1 / θ) := e
        linarith
      have h3 := Real.rpow_lt_rpow_of_neg (mul_pos hβ0 pM) h2 hθ
      change u x ^ θ < (β * I m u x ^ (1 / θ)) ^ θ at h3
      have h4 : (β * I m u x ^ (1 / θ)) ^ θ = β ^ θ * I m u x := by
        rw [Real.mul_rpow hβ0.le (Real.rpow_nonneg hIpos.le _), ← Real.rpow_mul hIpos.le,
          one_div_mul_cancel hθ.ne, Real.rpow_one]
      rwa [h4] at h3
    rw [← mul_assoc, ← ENNReal.ofReal_mul hbθ.le]
    refine ENNReal.mul_lt_mul_left (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
      ENNReal.ofReal_ne_top ?_
    exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos hbθ hIpos)).2 h1
  have hIm : Measurable (I m u) := measurable_I hu.adm
  have hstrict : N < ∫⁻ x, ENNReal.ofReal (β ^ θ) * (ENNReal.ofReal (I m u x) * e1 x) ∂π :=
    lintegral_strict_mono hπ0 (by fun_prop) hNfin (ae_of_all _ hlt)
  rw [lintegral_const_mul _ (by fun_prop), hint, ← mul_assoc, ← ENNReal.ofReal_mul hbθ.le]
    at hstrict
  have h1 : 1 < β ^ θ * r := by
    by_contra h
    push Not at h
    have h2 : ENNReal.ofReal (β ^ θ * r) * N ≤ 1 * N :=
      mul_le_mul_left (ENNReal.ofReal_le_one.2 h) _
    rw [one_mul] at h2
    exact absurd hstrict (not_lt.2 h2)
  have h3 := Real.rpow_lt_rpow_of_neg one_pos h1 (div_neg_of_pos_of_neg one_pos hθ)
  rwa [Real.one_rpow, Real.mul_rpow hbθ.le hr0.le, ← Real.rpow_mul hβ0.le,
    mul_one_div_cancel hθ.ne, Real.rpow_one] at h3

/-- **Sufficiency.** `Λ < 1` gives a supersolution, hence a solution. -/
theorem gaussian_sufficient (hρ : |ρ| < 1) (hv : v ≠ 0)
    (hL : Lam ρ v μ g d β θ < 1) : ∃ u, IsSol (gauss ρ v μ g d β θ hβ0 hβ1 hθ) u := by
  set m := gauss ρ v μ g d β θ hβ0 hβ1 hθ with hm
  set k := g / (1 - ρ) with hk
  set r := rr ρ v μ g d with hr
  have hr0 : 0 < r := Real.exp_pos _
  set L := Lam ρ v μ g d β θ with hLd
  have hL0 : 0 < L := mul_pos hβ0 (Real.rpow_pos_of_pos hr0 _)
  set al := -k / θ with hal
  set mt : ℕ → ℝ := fun t => k * v * ∑ i ∈ Finset.range t, ρ ^ i with hmt
  set vt : ℕ → ℝ := fun t => v * ∑ i ∈ Finset.range t, (ρ ^ 2) ^ i with hvt
  set f : ℕ → ℝ → ℝ := fun t x => Real.exp (al * (ρ ^ t * x + mt t) + al ^ 2 * vt t / 2) with hf
  have hρ2 : ρ ^ 2 < 1 := by
    have := abs_lt.1 hρ
    nlinarith
  set Cx : ℝ → ℝ := fun x => |al| * (|x| + |k * v| * (1 - |ρ|)⁻¹) + al ^ 2 * (v * (1 - ρ ^ 2)⁻¹) / 2
    with hCx
  have hfle : ∀ t x, f t x ≤ Real.exp (Cx x) := by
    intro t x
    simp only [hf, hCx]
    refine Real.exp_le_exp.2 (add_le_add ?_ ?_)
    · refine le_trans (le_abs_self _) ?_
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left (le_trans (abs_add_le _ _) (add_le_add ?_ ?_))
        (abs_nonneg _)
      · rw [abs_mul, abs_pow]
        exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hρ.le)
      · simp only [hmt]
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
        simp only [abs_pow]
        rw [← tsum_geometric_of_lt_one (abs_nonneg ρ) hρ]
        exact (summable_geometric_of_lt_one (abs_nonneg ρ) hρ).sum_le_tsum _
          (fun i _ => pow_nonneg (abs_nonneg _) _)
    · refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) two_pos.le
      simp only [hvt]
      refine mul_le_mul_of_nonneg_left ?_ v.coe_nonneg
      rw [← tsum_geometric_of_lt_one (sq_nonneg ρ) hρ2]
      exact (summable_geometric_of_lt_one (sq_nonneg ρ) hρ2).sum_le_tsum _
        (fun i _ => pow_nonneg (sq_nonneg _) _)
  have hsum : ∀ x, Summable (fun t => L ^ t * f t x) := by
    intro x
    refine Summable.of_nonneg_of_le
      (fun t => mul_nonneg (pow_nonneg hL0.le _) (Real.exp_pos _).le)
      (fun t => mul_le_mul_of_nonneg_left (hfle t x) (pow_nonneg hL0.le _))
      ((summable_geometric_of_lt_one hL0.le hL).mul_right _)
  set G : ℝ → ℝ := fun x => ∑' t, L ^ t * f t x with hG
  have hGm : Measurable G := by
    refine measurable_of_tendsto_metrizable
      (f := fun n x => ∑ t ∈ Finset.range n, L ^ t * f t x) (fun n => ?_) ?_
    · exact Finset.measurable_sum _ (fun t _ => by simp only [hf]; fun_prop)
    · rw [tendsto_pi_nhds]
      exact fun x => (hsum x).hasSum.tendsto_sum_nat
  have hf0 : ∀ x, f 0 x = Real.exp (al * x) := by
    intro x
    simp [hf, hmt, hvt]
  have hG0 : ∀ x, Real.exp (al * x) ≤ G x := by
    intro x
    have h1 := (hsum x).le_tsum 0 (fun t _ => mul_nonneg (pow_nonneg hL0.le _) (Real.exp_pos _).le)
    rwa [pow_zero, one_mul, hf0] at h1
  have hGpos : ∀ x, 0 < G x := fun x => lt_of_lt_of_le (Real.exp_pos _) (hG0 x)
  set c := 1 - β with hc
  have hc0 : 0 < c := by rw [hc]; linarith
  set V : ℝ → ℝ := fun x => c * Real.exp (-al * x) * G x with hV
  have hVc : ∀ x, c ≤ V x := by
    intro x
    have h1 := mul_le_mul_of_nonneg_left (hG0 x) (mul_pos hc0 (Real.exp_pos (-al * x))).le
    rwa [mul_assoc c, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one,
      ← neg_mul] at h1
  have hVm : Measurable V := by simp only [hV]; fun_prop
  have hVadm : Adm m V := ⟨hVm, hVc⟩
  -- the step `f t → f (t+1)`
  have hstep : ∀ t x, Integrable (f t) (gaussianReal (ρ * x + k * v) v) ∧
      ∫ y, f t y ∂(gaussianReal (ρ * x + k * v) v) = f (t + 1) x := by
    intro t x
    have hfy : ∀ y, f t y = Real.exp (al * mt t + al ^ 2 * vt t / 2)
        * Real.exp (al * ρ ^ t * y) := by
      intro y
      simp only [hf]
      rw [← Real.exp_add]
      congr 1
      ring
    have h1 : Integrable (fun y => Real.exp (al * ρ ^ t * y))
        (gaussianReal (ρ * x + k * v) v) := integrable_exp_mul_gaussianReal _
    have h2 : ∫ y, Real.exp (al * ρ ^ t * y) ∂(gaussianReal (ρ * x + k * v) v)
        = Real.exp ((ρ * x + k * v) * (al * ρ ^ t) + v * (al * ρ ^ t) ^ 2 / 2) := by
      have := congrFun (mgf_id_gaussianReal (μ := ρ * x + k * v) (v := v)) (al * ρ ^ t)
      unfold mgf at this
      simpa only [id] using this
    refine ⟨(h1.const_mul (Real.exp (al * mt t + al ^ 2 * vt t / 2))).congr
      (ae_of_all _ (fun y => (hfy y).symm)), ?_⟩
    simp only [hfy]
    rw [integral_const_mul, h2, ← Real.exp_add]
    simp only [hf]
    congr 1
    have e1 : mt (t + 1) = mt t + k * v * ρ ^ t := by
      simp only [hmt]; rw [Finset.sum_range_succ]; ring
    have e2 : vt (t + 1) = vt t + v * (ρ ^ t) ^ 2 := by
      simp only [hvt]; rw [Finset.sum_range_succ]; ring
    rw [e1, e2, pow_succ]
    ring
  -- `L · P G = G - e^{α x}`
  have hPG : ∀ x, Integrable G (gaussianReal (ρ * x + k * v) v) ∧
      L * ∫ y, G y ∂(gaussianReal (ρ * x + k * v) v) = G x - Real.exp (al * x) := by
    intro x
    set P := gaussianReal (ρ * x + k * v) v with hP
    have hi : ∀ t, Integrable (fun y => L ^ t * f t y) P := fun t => (hstep t x).1.const_mul _
    have hval : ∀ t, ∫ y, L ^ t * f t y ∂P = L ^ t * f (t + 1) x := fun t => by
      rw [integral_const_mul, (hstep t x).2]
    have hn : ∀ t, ∫ y, ‖L ^ t * f t y‖ ∂P = L ^ t * f (t + 1) x := fun t => by
      rw [← hval]
      exact integral_congr_ae (ae_of_all _ (fun y => Real.norm_of_nonneg
        (mul_nonneg (pow_nonneg hL0.le _) (Real.exp_pos _).le)))
    have hs1 : Summable (fun t => L ^ t * f (t + 1) x) := by
      refine Summable.of_nonneg_of_le
        (fun t => mul_nonneg (pow_nonneg hL0.le _) (Real.exp_pos _).le)
        (fun t => mul_le_mul_of_nonneg_left (hfle (t + 1) x) (pow_nonneg hL0.le _))
        ((summable_geometric_of_lt_one hL0.le hL).mul_right _)
    have hs2 : Summable (fun t => ∫ y, ‖L ^ t * f t y‖ ∂P) := by simpa only [hn] using hs1
    have h1 := integral_tsum_of_summable_integral_norm hi hs2
    simp only [hval] at h1
    have hGi : Integrable G P := by
      refine ⟨hGm.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun y => (hGpos y).le))]
      have h2 : ∀ y, ENNReal.ofReal (G y) = ∑' t, ENNReal.ofReal (L ^ t * f t y) := fun y =>
        ENNReal.ofReal_tsum_of_nonneg
          (fun t => mul_nonneg (pow_nonneg hL0.le _) (Real.exp_pos _).le) (hsum y)
      simp only [h2]
      rw [lintegral_tsum (fun t => by simp only [hf]; fun_prop)]
      have h3 : ∀ t, ∫⁻ y, ENNReal.ofReal (L ^ t * f t y) ∂P
          = ENNReal.ofReal (L ^ t * f (t + 1) x) := fun t => by
        rw [← hval, ofReal_integral_eq_lintegral_ofReal (hi t)
          (ae_of_all _ (fun y => mul_nonneg (pow_nonneg hL0.le _) (Real.exp_pos _).le))]
      simp only [h3]
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun t => mul_nonneg (pow_nonneg hL0.le _) (Real.exp_pos _).le) hs1]
      exact ENNReal.ofReal_lt_top
    refine ⟨hGi, ?_⟩
    change L * ∫ y, (∑' t, L ^ t * f t y) ∂P = G x - Real.exp (al * x)
    rw [← h1, ← tsum_mul_left]
    have h4 := (hsum x).tsum_eq_zero_add
    rw [pow_zero, one_mul, hf0] at h4
    have h5 : ∀ t, L * (L ^ t * f (t + 1) x) = L ^ (t + 1) * f (t + 1) x := fun t => by
      rw [pow_succ]; ring
    simp only [h5, hG]
    rw [h4]
    ring
  have hsup : ∀ x, T m V x ≤ V x := by
    intro x
    set P := gaussianReal (ρ * x + k * v) v with hP
    obtain ⟨hGi, hGeq⟩ := hPG x
    set J := ∫ y, c * G y ∂P with hJ
    have hcG : ∀ y, 0 < c * G y := fun y => mul_pos hc0 (hGpos y)
    have hcGi : Integrable (fun y => c * G y) P := hGi.const_mul c
    have hJ0 : 0 < J := by
      rw [hJ, integral_pos_iff_support_of_nonneg (fun y => (hcG y).le) hcGi]
      have : Function.support (fun y => c * G y) = univ := by
        ext y
        simp [hc0.ne', (hGpos y).ne']
      rw [this]
      simp
    -- `(c G)^θ` is integrable
    have hpi : Integrable (fun y => (c * G y) ^ θ) P := by
      have h1 : Integrable (fun y => c ^ θ * Real.exp (-k * y)) P :=
        (integrable_exp_mul_gaussianReal (-k)).const_mul _
      refine h1.mono' ((measurable_const.mul hGm).pow_const θ).aestronglyMeasurable
        (ae_of_all _ (fun y => ?_))
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hcG y).le _)]
      have h2 := Real.rpow_le_rpow_of_nonpos (mul_pos hc0 (Real.exp_pos (al * y)))
        (mul_le_mul_of_nonneg_left (hG0 y) hc0.le) hθ.le
      have h3 : al * y * θ = -k * y := by
        have := hθ.ne
        rw [hal]; field_simp
      rwa [Real.mul_rpow hc0.le (Real.exp_pos _).le, ← Real.exp_mul, h3] at h2
    -- Jensen for `t ↦ t^θ`
    have hjen : J ^ θ ≤ ∫ y, (c * G y) ^ θ ∂P := by
      have h1 : ∀ y, J ^ θ * (1 + θ * (c * G y / J - 1)) ≤ (c * G y) ^ θ := by
        intro y
        have h2 : 1 + θ * (c * G y / J - 1) ≤ (c * G y / J) ^ θ := by
          have hz : 0 < c * G y / J := div_pos (hcG y) hJ0
          rw [Real.rpow_def_of_pos hz]
          have h3 := Real.log_le_sub_one_of_pos hz
          have h4 := Real.add_one_le_exp (Real.log (c * G y / J) * θ)
          have h5 := mul_le_mul_of_nonpos_left h3 hθ.le
          linarith
        have h6 := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hJ0.le θ)
        rwa [← Real.mul_rpow hJ0.le (div_nonneg (hcG y).le hJ0.le),
          mul_div_cancel₀ _ hJ0.ne'] at h6
      have h7 : (fun y => J ^ θ * (1 + θ * (c * G y / J - 1)))
          = fun y => J ^ θ * (1 - θ) + (J ^ θ * θ / J) * (c * G y) := by
        funext y; ring
      have h8 : Integrable (fun y => J ^ θ * (1 + θ * (c * G y / J - 1))) P := by
        rw [h7]; exact (integrable_const _).add (hcGi.const_mul _)
      have h9 := integral_mono h8 hpi h1
      rw [h7, integral_add (integrable_const _) (hcGi.const_mul _), integral_const,
        integral_const_mul, ← hJ, probReal_univ, one_smul, div_mul_cancel₀ _ hJ0.ne'] at h9
      linarith
    -- `K V^θ (x) = r e(x) E (cG)^θ`
    have hVθ : ∀ y, V y ^ θ * Real.exp (-k * y) = (c * G y) ^ θ := by
      intro y
      have h1 : V y = Real.exp (-al * y) * (c * G y) := by simp only [hV]; ring
      have h2 : -al * y * θ = k * y := by
        have := hθ.ne
        rw [hal]; field_simp
      rw [h1, Real.mul_rpow (Real.exp_pos _).le (hcG y).le, ← Real.exp_mul, h2,
        mul_right_comm, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul]
    have hI : I m V x = r * Real.exp (k * x) * ∫ y, (c * G y) ^ θ ∂P := by
      have hre : 0 ≤ r * Real.exp (k * x) := mul_nonneg hr0.le (Real.exp_pos _).le
      have h1 : Integrable (fun y => V y ^ θ) (m.K x) := hVadm.integrable _
      have h2 : ENNReal.ofReal (I m V x)
          = ENNReal.ofReal (r * Real.exp (k * x) * ∫ y, (c * G y) ^ θ ∂P) := by
        have h3 : ENNReal.ofReal (I m V x)
            = ∫⁻ y, ENNReal.ofReal (V y ^ θ) ∂(gker ρ v μ g d x) :=
          ofReal_integral_eq_lintegral_ofReal h1
            (ae_of_all _ (fun y => Real.rpow_nonneg (le_trans hc0.le (hVc y)) _))
        rw [h3, gker_tilt hρ hv x (fun y => ENNReal.ofReal (V y ^ θ))
          (hVm.pow_const θ).ennreal_ofReal, ENNReal.ofReal_mul hre,
          ofReal_integral_eq_lintegral_ofReal hpi
            (ae_of_all _ (fun y => Real.rpow_nonneg (hcG y).le _))]
        congr 1
        refine lintegral_congr (fun y => ?_)
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (le_trans hc0.le (hVc y)) _), ← hk, hVθ]
      exact (ENNReal.ofReal_eq_ofReal_iff (hVadm.I_pos x).le
        (mul_nonneg hre (integral_nonneg (fun y => Real.rpow_nonneg (hcG y).le _)))).1 h2
    have hlow : r * Real.exp (k * x) * J ^ θ ≤ I m V x := by
      rw [hI]
      exact mul_le_mul_of_nonneg_left hjen (mul_nonneg hr0.le (Real.exp_pos _).le)
    have hM : I m V x ^ (1 / θ) ≤ r ^ (1 / θ) * Real.exp (-al * x) * J := by
      have h1 := Real.rpow_le_rpow_of_nonpos
        (mul_pos (mul_pos hr0 (Real.exp_pos (k * x))) (Real.rpow_pos_of_pos hJ0 θ)) hlow
        (div_neg_of_pos_of_neg one_pos hθ).le
      have h2 : k * x * (1 / θ) = -al * x := by
        have := hθ.ne
        rw [hal]; field_simp
      rwa [Real.mul_rpow (mul_nonneg hr0.le (Real.exp_pos _).le) (Real.rpow_nonneg hJ0.le _),
        Real.mul_rpow hr0.le (Real.exp_pos _).le, ← Real.exp_mul, h2, ← Real.rpow_mul hJ0.le,
        mul_one_div_cancel hθ.ne, Real.rpow_one] at h1
    have hfinal : β * I m V x ^ (1 / θ) ≤ V x - c := by
      have h1 := mul_le_mul_of_nonneg_left hM hβ0.le
      have h2 : β * (r ^ (1 / θ) * Real.exp (-al * x) * J)
          = c * Real.exp (-al * x) * (L * ∫ y, G y ∂P) := by
        have h3 : L = β * r ^ (1 / θ) := rfl
        rw [hJ, integral_const_mul, h3]; ring
      have h4 : c * Real.exp (-al * x) * (G x - Real.exp (al * x)) = V x - c := by
        have h5 : Real.exp (-al * x) * Real.exp (al * x) = 1 := by
          rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
        simp only [hV]
        linear_combination (-c) * h5
      rw [h2, hGeq, h4] at h1
      exact h1
    change c + β * I m V x ^ (1 / θ) ≤ V x
    linarith
  exact ⟨ustar m, (minimal_solution hVadm hsup).1⟩

/-- **Item 2.** A solution exists if and only if `Λ < 1`. -/
theorem gaussian_exists_iff (hρ : |ρ| < 1) (hv : v ≠ 0) :
    (∃ u, IsSol (gauss ρ v μ g d β θ hβ0 hβ1 hθ) u) ↔ Lam ρ v μ g d β θ < 1 :=
  ⟨fun ⟨_, hu⟩ => gaussian_necessary hρ hv hu, gaussian_sufficient hρ hv⟩

/-- Exactly one solution if `Λ < 1`, none otherwise. -/
theorem gaussian_exactly_one (hρ : |ρ| < 1) (hv : v ≠ 0) :
    (Lam ρ v μ g d β θ < 1 → ∃! u, IsSol (gauss ρ v μ g d β θ hβ0 hβ1 hθ) u) ∧
    (¬ Lam ρ v μ g d β θ < 1 → ¬ ∃ u, IsSol (gauss ρ v μ g d β θ hβ0 hβ1 hθ) u) := by
  refine ⟨fun hL => ?_, fun hL h => hL ((gaussian_exists_iff hρ hv).1 h)⟩
  obtain ⟨u, hu⟩ := gaussian_sufficient (hβ0 := hβ0) (hβ1 := hβ1) (hθ := hθ) hρ hv hL
  exact ⟨u, hu, fun u' hu' => gaussian_unique hρ hv hu' hu⟩

/-- `Λ` in the preference parameters, `g = 1 - γ`, `θ = (1-γ)/(1-1/ψ)`, `v = s²`. -/
lemma Lam_eq (ρ s μ γ d β ψ : ℝ) (hρ : |ρ| < 1) (hγ : γ ≠ 1) (hψ : 1 - 1 / ψ ≠ 0) :
    Lam ρ (s ^ 2).toNNReal μ (1 - γ) d β ((1 - γ) / (1 - 1 / ψ))
      = β * Real.exp ((1 - 1 / ψ) * (μ + (1 - γ) * (s ^ 2 / (1 - ρ) ^ 2 + d ^ 2) / 2)) := by
  unfold Lam rr
  rw [← Real.exp_mul, Real.coe_toNNReal _ (sq_nonneg s)]
  congr 2
  have h1 : 1 - ρ ≠ 0 := by have := (abs_lt.1 hρ).2; linarith
  have h2 : 1 - γ ≠ 0 := sub_ne_zero.2 (Ne.symm hγ)
  rw [one_div_div]
  field_simp
  ring

end Exist

end EZ

#print axioms EZ.reset_continuum
#print axioms EZ.reset_stationary
#print axioms EZ.reset_example
#print axioms EZ.gaussian_necessary
#print axioms EZ.gaussian_sufficient
#print axioms EZ.gaussian_exists_iff
#print axioms EZ.gaussian_exactly_one
#print axioms EZ.Lam_eq
