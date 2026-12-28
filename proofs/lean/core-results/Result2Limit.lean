import Mathlib

/-!
How wrong can a price be when nobody who knows one part of the value can gain much on it?

`H` is a real Hilbert space (read: square-integrable random variables with mean zero).
`θ i` are the parts of the value, pairwise orthogonal with `‖θ i‖² = s`; the value is `∑ θ i`.
`K` is what the public knows, `p ∈ K` is the price (any public variable),
`W i ⊇ K` is what a corrector of kind `i` knows, and it contains `θ i`.
Conditional expectation is the orthogonal projection, so `‖(W i).starProjection (S - p)‖²`
is the mean square of that corrector's lead over the price.
-/

open scoped RealInnerProductSpace
open Finset

namespace PartialKnowledge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {m : ℕ}

lemma norm_sq_sum_of_orth (θ : Fin m → H) (s : ℝ) (hn : ∀ i, ‖θ i‖ ^ 2 = s)
    (ho : ∀ i j, i ≠ j → ⟪θ i, θ j⟫ = 0) (c : Fin m → ℝ) :
    ‖∑ i, c i • θ i‖ ^ 2 = s * ∑ i, c i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [inner_sum, sum_eq_single i]
  · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hn]; ring
  · intro j _ hj
    rw [real_inner_smul_left, real_inner_smul_right, ho i j (Ne.symm hj)]; ring
  · simp

/-- Dispersion of the unknown parts around their mean is at most that of the prior. -/
lemma dispersion (u : Fin m → H) (s : ℝ) (hm : 0 < m)
    (hu : ∀ c : Fin m → ℝ, ‖∑ i, c i • u i‖ ^ 2 ≤ s * ∑ i, c i ^ 2) :
    ∑ i, ‖u i - (m : ℝ)⁻¹ • ∑ j, u j‖ ^ 2 ≤ s * ((m : ℝ) - 1) := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have key : ∀ i, ‖u i - (m : ℝ)⁻¹ • ∑ j, u j‖ ^ 2 ≤ s * (1 - (m : ℝ)⁻¹) := by
    intro i
    let c : Fin m → ℝ := fun j => (if j = i then 1 else 0) - (m : ℝ)⁻¹
    have h1 : ∑ j, c j • u j = u i - (m : ℝ)⁻¹ • ∑ j, u j := by
      simp [c, sub_smul, sum_sub_distrib, ite_smul, smul_sum]
    have h2 : ∑ j, c j ^ 2 = 1 - (m : ℝ)⁻¹ := by
      have : ∀ j, c j ^ 2 = (if j = i then 1 - 2 * (m : ℝ)⁻¹ else 0) + ((m : ℝ)⁻¹) ^ 2 := by
        intro j; simp only [c]; split <;> ring
      simp only [this, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp; ring
    have := hu c
    rwa [h1, h2] at this
  calc ∑ i, ‖u i - (m : ℝ)⁻¹ • ∑ j, u j‖ ^ 2
      ≤ ∑ _i : Fin m, s * (1 - (m : ℝ)⁻¹) := sum_le_sum fun i _ => key i
    _ = s * ((m : ℝ) - 1) := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp

/-- Each corrector's lead bounds the covariance of the error with what that corrector knows. -/
lemma inner_le_lead (W : Submodule ℝ H) [W.HasOrthogonalProjection] (U w : H) (hw : w ∈ W)
    (a : ℝ) (ha : ‖W.starProjection U‖ ≤ a) : ⟪U, w⟫ ≤ a * ‖w‖ := by
  have h : ⟪U, w⟫ = ⟪W.starProjection U, w⟫ := by
    have := W.starProjection_inner_eq_zero U w hw
    rw [inner_sub_left, sub_eq_zero] at this
    exact this
  rw [h]
  exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))

/-- Main bound. -/
theorem sq_error_le
    (K : Submodule ℝ H) [K.HasOrthogonalProjection]
    (W : Fin m → Submodule ℝ H) [∀ i, (W i).HasOrthogonalProjection]
    (θ : Fin m → H) (p : H) (s k : ℝ) (hm : 0 < m) (hk : 0 ≤ k)
    (hn : ∀ i, ‖θ i‖ ^ 2 = s) (ho : ∀ i j, i ≠ j → ⟪θ i, θ j⟫ = 0)
    (hp : p ∈ K) (hKW : ∀ i, K ≤ W i) (hθ : ∀ i, θ i ∈ W i)
    (hlead : ∀ i, ‖(W i).starProjection ((∑ j, θ j) - p)‖ ^ 2 ≤ 2 * k) :
    ‖(∑ j, θ j) - p‖ ^ 2 ≤
      k + Real.sqrt (k ^ 2 + 2 * k * (((m : ℝ) - 1) * (m * s))) := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hs : 0 ≤ s := by
    have := hn ⟨0, hm⟩
    rw [← this]; positivity
  set S := ∑ j, θ j with hS
  set u : Fin m → H := fun i => θ i - K.starProjection (θ i) with hu_def
  set b : H := K.starProjection S - p with hb_def
  set U : H := S - p with hU
  set w : Fin m → H := fun i => u i + (m : ℝ)⁻¹ • b with hw_def
  have hbK : b ∈ K := K.sub_mem (K.starProjection_apply_mem S) hp
  have huK : ∀ i, ⟪u i, b⟫ = 0 := fun i => K.starProjection_inner_eq_zero (θ i) b hbK
  have hsumu : ∑ i, u i = S - K.starProjection S := by
    simp only [hu_def, sum_sub_distrib, hS, map_sum]
  have hUsum : U = (∑ i, u i) + b := by rw [hsumu, hU, hb_def]; abel
  have hwsum : ∑ i, w i = U := by
    rw [hUsum]
    simp only [hw_def, sum_add_distrib, sum_const, card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hm', one_smul]
  have hwW : ∀ i, w i ∈ W i := fun i =>
    (W i).add_mem ((W i).sub_mem (hθ i) (hKW i (K.starProjection_apply_mem _)))
      ((W i).smul_mem _ (hKW i hbK))
  -- the unknown parts are no more spread than the parts themselves
  have hu : ∀ c : Fin m → ℝ, ‖∑ i, c i • u i‖ ^ 2 ≤ s * ∑ i, c i ^ 2 := by
    intro c
    have h1 : ∑ i, c i • u i = Kᗮ.starProjection (∑ i, c i • θ i) := by
      rw [Submodule.starProjection_orthogonal_val, map_sum]
      simp only [hu_def, smul_sub, sum_sub_distrib, map_smul]
    rw [h1, ← norm_sq_sum_of_orth θ s hn ho c]
    exact pow_le_pow_left₀ (norm_nonneg _) (Kᗮ.norm_starProjection_apply_le _) 2
  have hsplit : ∑ i, ‖w i‖ ^ 2
      = ‖U‖ ^ 2 / m + ∑ i, ‖u i - (m : ℝ)⁻¹ • ∑ j, u j‖ ^ 2 := by
    set a := ∑ j, u j with ha
    have hab : ⟪a, b⟫ = 0 := by
      rw [ha, sum_inner]; exact sum_eq_zero fun i _ => huK i
    have hU2 : ‖U‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
      rw [hUsum, norm_add_sq_real, hab]; ring
    have h1 : ∀ i, ‖w i‖ ^ 2 = ‖u i‖ ^ 2 + ((m : ℝ)⁻¹) ^ 2 * ‖b‖ ^ 2 := by
      intro i
      simp only [hw_def]
      rw [norm_add_sq_real, real_inner_smul_right, huK i, norm_smul, mul_pow,
        Real.norm_eq_abs, sq_abs]
      ring
    have h2 : ∀ i, ‖u i - (m : ℝ)⁻¹ • a‖ ^ 2
        = ‖u i‖ ^ 2 - 2 * (m : ℝ)⁻¹ * ⟪u i, a⟫ + ((m : ℝ)⁻¹) ^ 2 * ‖a‖ ^ 2 := by
      intro i
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      ring
    have h3 : ∑ i, ⟪u i, a⟫ = ‖a‖ ^ 2 := by
      rw [← sum_inner, ← ha, real_inner_self_eq_norm_sq]
    simp only [h1, h2, sum_add_distrib, sum_sub_distrib, ← mul_sum, h3, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [hU2]; field_simp; ring
  have hwsq : ∑ i, ‖w i‖ ^ 2 ≤ ‖U‖ ^ 2 / m + s * ((m : ℝ) - 1) := by
    rw [hsplit]; gcongr; exact dispersion u s hm hu
  set V := ‖U‖ ^ 2 with hV
  have hV0 : 0 ≤ V := by positivity
  have hVle : V ≤ Real.sqrt (2 * k) * ∑ i, ‖w i‖ := by
    have : V = ∑ i, ⟪U, w i⟫ := by rw [← inner_sum, hwsum, hV, real_inner_self_eq_norm_sq]
    rw [this, mul_sum]
    refine sum_le_sum fun i _ => inner_le_lead (W i) U (w i) (hwW i) _ ?_
    exact Real.le_sqrt_of_sq_le (hlead i)
  have hCS : (∑ i, ‖w i‖) ^ 2 ≤ m * ∑ i, ‖w i‖ ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => ‖w i‖)
    simpa using this
  have hsq : V ^ 2 ≤ 2 * k * (V + ((m : ℝ) - 1) * (m * s)) := by
    calc V ^ 2 ≤ (Real.sqrt (2 * k) * ∑ i, ‖w i‖) ^ 2 := pow_le_pow_left₀ hV0 hVle 2
      _ = 2 * k * (∑ i, ‖w i‖) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by positivity)]
      _ ≤ 2 * k * (m * (V / m + s * ((m : ℝ) - 1))) := by
        gcongr
        exact hCS.trans (by gcongr)
      _ = 2 * k * (V + ((m : ℝ) - 1) * (m * s)) := by field_simp
  have : (V - k) ^ 2 ≤ k ^ 2 + 2 * k * (((m : ℝ) - 1) * (m * s)) := by nlinarith
  have := Real.abs_le_sqrt this
  have := le_abs_self (V - k)
  linarith

/-- Sharpness: one price, one noisy public sum `y`. The price is right given `y`, and every
kind's lead has mean square exactly `V² / (V + (m-1) V0)`, where `V` is the error and `V0 = m s`. -/
theorem sharp
    (W : Fin m → Submodule ℝ H) [∀ i, (W i).HasOrthogonalProjection]
    (θ : Fin m → H) (e : H) (s t : ℝ) (hm : 0 < m) (hs : 0 < s) (ht : 0 < t)
    (hn : ∀ i, ‖θ i‖ ^ 2 = s) (ho : ∀ i j, i ≠ j → ⟪θ i, θ j⟫ = 0)
    (he : ‖e‖ ^ 2 = t) (hoe : ∀ i, ⟪θ i, e⟫ = 0)
    (hW : ∀ i, W i = Submodule.span ℝ {θ i, (∑ j, θ j) + e}) :
    let S := ∑ j, θ j
    let y := S + e
    let p := (m * s / (m * s + t)) • y
    let V := ‖S - p‖ ^ 2
    V = m * s * t / (m * s + t) ∧ ⟪S - p, y⟫ = 0 ∧
      ∀ i, ‖(W i).starProjection (S - p)‖ ^ 2 = V ^ 2 / (V + ((m : ℝ) - 1) * (m * s)) := by
  intro S y p V
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hD : (m : ℝ) * s + t ≠ 0 := by positivity
  have hθS : ∀ i, ⟪θ i, S⟫ = s := by
    intro i
    simp only [S, inner_sum]
    rw [sum_eq_single i]
    · rw [real_inner_self_eq_norm_sq, hn]
    · intro j _ hj; exact ho i j (Ne.symm hj)
    · simp
  have hSS : ⟪S, S⟫ = m * s := by
    conv_lhs => arg 2; simp only [S]
    rw [sum_inner]; simp [hθS]
  have hSe : ⟪S, e⟫ = 0 := by
    simp only [S, sum_inner]; exact sum_eq_zero fun i _ => hoe i
  have hee : ⟪e, e⟫ = t := by rw [real_inner_self_eq_norm_sq, he]
  have hyy : ⟪y, y⟫ = m * s + t := by
    simp only [y, inner_add_left, inner_add_right, hSS, hSe, real_inner_comm S e, hee]; ring
  have hSy : ⟪S, y⟫ = m * s := by simp only [y, inner_add_right, hSS, hSe, add_zero]
  have hθy : ∀ i, ⟪θ i, y⟫ = s := by
    intro i; simp only [y, inner_add_right, hθS, hoe, add_zero]
  have hUy : ⟪S - p, y⟫ = 0 := by
    simp only [p, inner_sub_left, real_inner_smul_left, hSy, hyy]; field_simp; ring
  have hV : V = m * s * t / (m * s + t) := by
    have : V = ⟪S - p, S⟫ := by
      have h0 : ⟪S - p, p⟫ = 0 := by simp only [p, real_inner_smul_right, hUy, mul_zero]
      simp only [V, ← real_inner_self_eq_norm_sq]
      rw [inner_sub_right (S - p), h0, sub_zero]
    rw [this]
    simp only [p, inner_sub_left, real_inner_smul_left, real_inner_comm S y, hSy, hSS]
    field_simp; ring
  refine ⟨hV, hUy, fun i => ?_⟩
  set v := θ i - (s / (m * s + t)) • y with hv
  have hUθ : ⟪S - p, θ i⟫ = s * t / (m * s + t) := by
    rw [real_inner_comm]
    simp only [p, inner_sub_right, real_inner_smul_right, hθS, hθy]; field_simp; ring
  have hvθ : ⟪v, θ i⟫ = s - s ^ 2 / (m * s + t) := by
    simp only [hv, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn,
      real_inner_comm (θ i) y, hθy]; ring
  have hvy : ⟪v, y⟫ = 0 := by
    simp only [hv, inner_sub_left, real_inner_smul_left, hθy, hyy]; field_simp; ring
  have hvv : ‖v‖ ^ 2 = s - s ^ 2 / (m * s + t) := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => arg 3; rw [hv]
    rw [inner_sub_right, real_inner_smul_right, hvy, hvθ]; ring
  have hpos : 0 < s - s ^ 2 / (m * s + t) := by
    have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have : s < m * s + t := by nlinarith
    rw [sub_pos, div_lt_iff₀ (by positivity)]; nlinarith
  set c := (s * t / (m * s + t)) / (s - s ^ 2 / (m * s + t)) with hc
  have hproj : (W i).starProjection (S - p) = c • v := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · rw [hW i]
      refine Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span ?_)
        (Submodule.smul_mem _ _ (Submodule.subset_span ?_)))
      · simp
      · simp [y, S]
    · intro z hz
      rw [hW i] at hz
      obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hz
      change ⟪S - p - c • v, a • θ i + b • y⟫ = 0
      have h1 : ⟪S - p - c • v, θ i⟫ = 0 := by
        rw [inner_sub_left, real_inner_smul_left, hUθ, hvθ, hc,
          div_mul_cancel₀ _ hpos.ne', sub_self]
      have h2 : ⟪S - p - c • v, y⟫ = 0 := by
        rw [inner_sub_left, real_inner_smul_left, hUy, hvy]; ring
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, h1, h2]; ring
  rw [hproj, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hvv, hc, hV]
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hden : (m : ℝ) * s * t / (m * s + t) + ((m : ℝ) - 1) * (m * s) ≠ 0 := by
    have : 0 < (m : ℝ) * s * t / (m * s + t) := by positivity
    have : 0 ≤ ((m : ℝ) - 1) * (m * s) := mul_nonneg (by linarith) (by positivity)
    positivity
  have h3 : (m : ℝ) * s + t - s ≠ 0 := by
    have : 0 < (m : ℝ) * s + t - s := by nlinarith
    exact this.ne'
  have h4 : s - s ^ 2 / (m * s + t) = s * (m * s + t - s) / (m * s + t) := by field_simp
  have h5 : (m : ℝ) * s * t / (m * s + t) + ((m : ℝ) - 1) * (m * s)
      = m ^ 2 * s * (m * s + t - s) / (m * s + t) := by field_simp; ring
  rw [h4, h5]
  field_simp

#print axioms sq_error_le
#print axioms sharp

end PartialKnowledge
