import Mathlib

/-!
# A linear reward: the finite game's value differences do not follow the potential

Theorem 1 (`Lin.lin_main`) and Theorem 2 (`Lin.lin_open`); the statements are
at the end of the file.
-/

/-! ### Part 1 -/
/-! Theorem 1. -/

set_option linter.all false

namespace Lin

open Set Real Finset Filter
open scoped NNReal Topology

/-! ## General analytic lemmas -/

lemma le_zero_of_deriv {a b C : ℝ} {v v' : ℝ → ℝ}
    (hv : ∀ t ∈ Icc a b, HasDerivWithinAt v (v' t) (Icc a b) t)
    (h0 : v a ≤ 0) (h : ∀ t ∈ Icc a b, 0 < v t → v' t ≤ C * v t) :
    ∀ t ∈ Icc a b, v t ≤ 0 := by
  intro t ht
  set u : ℝ → ℝ := fun s => v s * exp (-C*s) with hu
  set u' : ℝ → ℝ := fun s => (v' s - C * v s) * exp (-C*s) with hu'
  have hud : ∀ s ∈ Icc a b, HasDerivWithinAt u (u' s) (Icc a b) s := by
    intro s hs
    have he : HasDerivAt (fun s => exp (-C*s)) (exp (-C*s) * (-C)) s := by
      have := ((hasDerivAt_id s).const_mul (-C)).exp
      simpa using this
    have := (hv s hs).mul he.hasDerivWithinAt
    refine this.congr_deriv ?_
    simp only [hu']; ring
  have key : ∀ δ > 0, u t ≤ δ * (t - a + 1) := by
    intro δ hδ
    refine image_le_of_deriv_right_lt_deriv_boundary' (f := u) (f' := u') (a := a) (b := b)
      (B := fun s => δ * (s - a + 1)) (B' := fun _ => δ)
      (fun s hs => (hud s hs).continuousWithinAt) ?_ ?_ (by fun_prop) ?_ ?_ ht
    · intro s hs
      exact (hud s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)
    · have : u a ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h0 (exp_pos _).le
      nlinarith
    · intro s hs
      have := (((hasDerivAt_id s).sub_const a).add_const 1).const_mul δ
      simpa using this.hasDerivWithinAt
    · intro s hs hsB
      have h1 : 0 < δ * (s - a + 1) := mul_pos hδ (by linarith [hs.1])
      have h2 : 0 < v s := by
        have : 0 < v s * exp (-C*s) := by rw [show v s * exp (-C*s) = u s from rfl, hsB]; exact h1
        exact pos_of_mul_pos_left this (exp_pos _).le
      have h3 := h s (Ico_subset_Icc_self hs) h2
      have : u' s ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (exp_pos _).le
      linarith
  have hu0 : u t ≤ 0 := by
    refine le_of_forall_pos_le_add (fun ε hε => ?_)
    have hpos : 0 < t - a + 1 := by linarith [ht.1]
    have := key (ε/(t - a + 1)) (div_pos hε hpos)
    rw [div_mul_cancel₀ _ hpos.ne'] at this
    linarith
  exact nonpos_of_mul_nonpos_left hu0 (exp_pos _)

lemma hasDerivAt_posSq (x : ℝ) : HasDerivAt (fun y : ℝ => (max y 0)^2) (2 * max x 0) x := by
  rcases lt_trichotomy x 0 with h | h | h
  · have : (fun y : ℝ => (max y 0)^2) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with y hy
      simp [max_eq_right (le_of_lt (mem_Iio.1 hy))]
    rw [max_eq_right h.le, mul_zero]
    exact (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq this
  · subst h
    rw [max_self, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, max_self, smul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    have h1 : (fun y : ℝ => (max y 0)^2) =O[𝓝 0] fun y => y^2 := by
      refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun y => ?_)
      rw [one_mul, Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
      rcases le_total y 0 with hy | hy
      · rw [max_eq_right hy]; nlinarith
      · rw [max_eq_left hy]
    exact h1.trans_isLittleO (Asymptotics.isLittleO_pow_id (by norm_num))
  · have : (fun y : ℝ => (max y 0)^2) =ᶠ[𝓝 x] fun y => y^2 := by
      filter_upwards [Ioi_mem_nhds h] with y hy
      simp [max_eq_left (le_of_lt (mem_Ioi.1 hy))]
    rw [max_eq_left h.le]
    exact (by simpa using hasDerivAt_pow 2 x : HasDerivAt (fun y : ℝ => y^2) (2*x) x).congr_of_eventuallyEq this

/-- Maximum principle for a finite coupled system, in integrated (square) form. -/
lemma vector_le_zero {ι : Type*} [Fintype ι] {a b K : ℝ} {v v' : ι → ℝ → ℝ}
    (hv : ∀ i, ∀ t ∈ Icc a b, HasDerivWithinAt (v i) (v' i t) (Icc a b) t)
    (h0 : ∀ i, v i a ≤ 0)
    (h : ∀ t ∈ Icc a b, ∑ i, max (v i t) 0 * v' i t ≤ K * ∑ i, (max (v i t) 0)^2) :
    ∀ i, ∀ t ∈ Icc a b, v i t ≤ 0 := by
  have hΦ : ∀ t ∈ Icc a b, ∑ i, (max (v i t) 0)^2 ≤ 0 := by
    refine le_zero_of_deriv (C := 2*K) (v := fun t => ∑ i, (max (v i t) 0)^2)
      (v' := fun t => ∑ i, 2 * max (v i t) 0 * v' i t) (fun t ht => ?_) ?_ (fun t ht _ => ?_)
    · exact HasDerivWithinAt.fun_sum (fun i _ => (hasDerivAt_posSq _).comp_hasDerivWithinAt t (hv i t ht))
    · exact le_of_eq (Finset.sum_eq_zero fun i _ => by simp [max_eq_right (h0 i)])
    · have := h t ht
      have e : ∑ i, 2 * max (v i t) 0 * v' i t = 2 * ∑ i, max (v i t) 0 * v' i t := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [e]; linarith
  intro i t ht
  have h1 : (max (v i t) 0)^2 ≤ 0 :=
    (Finset.single_le_sum (f := fun i => (max (v i t) 0)^2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)).trans (hΦ t ht)
  have h2 : max (v i t) 0 = 0 := by
    have := le_antisymm h1 (sq_nonneg _)
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  exact (le_max_left _ _).trans h2.le

lemma exists_ode {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : ℝ → E → E) (K C : ℝ≥0) (hlip : ∀ t, LipschitzWith K (f t))
    (hcont : ∀ x, Continuous (f · x)) (hb : ∀ t x, ‖f t x‖ ≤ C) (x0 : E) {S : ℝ} (hS : 0 ≤ S) :
    ∃ u : ℝ → E, u 0 = x0 ∧ ∀ t ∈ Icc 0 S, HasDerivWithinAt u (f t (u t)) (Icc 0 S) t := by
  have h : IsPicardLindelof f (tmin := 0) (tmax := S) ⟨0, le_rfl, hS⟩ x0 (C * S.toNNReal) 0 C K := by
    refine ⟨fun t _ => (hlip t).lipschitzOnWith, fun x _ => (hcont x).continuousOn,
      fun t _ x _ => hb t x, ?_⟩
    simp [Real.coe_toNNReal _ hS, max_eq_left hS]
  exact IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt₀ h

/-- Continuity induction. -/
def BL {E : Type*} [PseudoMetricSpace E] (f : E → ℝ) : Prop :=
  (∃ K : ℝ≥0, LipschitzWith K f) ∧ ∃ C, ∀ x, |f x| ≤ C

section
variable {E : Type*} [PseudoMetricSpace E] {f g : E → ℝ}

lemma BL.const (c : ℝ) : BL (fun _ : E => c) := ⟨⟨0, LipschitzWith.const c⟩, |c|, fun _ => le_rfl⟩

lemma BL.add (hf : BL f) (hg : BL g) : BL (fun x => f x + g x) := by
  obtain ⟨⟨K, hK⟩, C, hC⟩ := hf
  obtain ⟨⟨L, hL⟩, D, hD⟩ := hg
  exact ⟨⟨K+L, hK.add hL⟩, C+D, fun x => (abs_add_le _ _).trans (add_le_add (hC x) (hD x))⟩

lemma BL.neg (hf : BL f) : BL (fun x => -f x) := by
  obtain ⟨⟨K, hK⟩, C, hC⟩ := hf
  exact ⟨⟨K, hK.neg⟩, C, fun x => by rw [abs_neg]; exact hC x⟩

lemma BL.sub (hf : BL f) (hg : BL g) : BL (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma BL.mul (hf : BL f) (hg : BL g) : BL (fun x => f x * g x) := by
  obtain ⟨⟨K, hK⟩, C, hC⟩ := hf
  obtain ⟨⟨L, hL⟩, D, hD⟩ := hg
  refine ⟨⟨C.toNNReal * L + D.toNNReal * K, LipschitzWith.of_dist_le_mul fun x y => ?_⟩, C*D, fun x => ?_⟩
  · have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC x)
    have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD x)
    have h1 := hK.dist_le_mul x y
    have h2 := hL.dist_le_mul x y
    rw [Real.dist_eq] at h1 h2 ⊢
    push_cast
    rw [Real.coe_toNNReal _ hC0, Real.coe_toNNReal _ hD0]
    have e : f x * g x - f y * g y = f x * (g x - g y) + g y * (f x - f y) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have a := mul_le_mul (hC x) h2 (abs_nonneg _) hC0
    have b := mul_le_mul (hD y) h1 (abs_nonneg _) hD0
    linear_combination a + b
  · have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC x)
    rw [abs_mul]; exact mul_le_mul (hC x) (hD x) (abs_nonneg _) hC0

lemma BL.max0 (hf : BL f) : BL (fun x => max (f x) 0) := by
  obtain ⟨⟨K, hK⟩, C, hC⟩ := hf
  refine ⟨⟨K, hK.max_const 0⟩, C, fun x => ?_⟩
  rw [abs_of_nonneg (le_max_right _ _)]
  exact max_le ((le_abs_self _).trans (hC x)) ((abs_nonneg _).trans (hC x))

lemma BL.sq (hf : BL f) : BL (fun x => (f x)^2) := by
  simpa only [pow_two] using hf.mul hf

lemma BL.div (hf : BL f) (c : ℝ) : BL (fun x => f x / c) := by
  simpa only [div_eq_mul_inv] using hf.mul (BL.const c⁻¹)

lemma BL.sum {ι : Type*} (S : Finset ι) {F : ι → E → ℝ} (h : ∀ i ∈ S, BL (F i)) :
    BL (fun x => ∑ i ∈ S, F i x) := by
  classical
  induction S using Finset.induction with
  | empty => simpa using BL.const (E := E) 0
  | insert a S ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

end

lemma BL.pi {ι : Type*} [Fintype ι] {F : (ι → ℝ) → (ι → ℝ)} (h : ∀ i, BL (fun y => F y i)) :
    ∃ K C : ℝ≥0, LipschitzWith K F ∧ ∀ y, ‖F y‖ ≤ C := by
  have h1 : ∀ i, ∃ K : ℝ≥0, LipschitzWith K (fun y => F y i) := fun i => (h i).1
  have h2 : ∀ i, ∃ C, ∀ y, |F y i| ≤ C := fun i => (h i).2
  choose K hK using h1
  choose C hC using h2
  refine ⟨∑ i, K i, ∑ i, (C i).toNNReal, LipschitzWith.of_dist_le_mul fun x y => ?_, fun y => ?_⟩
  · refine (dist_pi_le_iff (mul_nonneg (NNReal.coe_nonneg _) dist_nonneg)).2 fun i => ?_
    refine ((hK i).dist_le_mul x y).trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
    exact_mod_cast single_le_sum (f := K) (fun j _ => by positivity) (mem_univ i)
  · refine (pi_norm_le_iff_of_nonneg (NNReal.coe_nonneg _)).2 fun i => ?_
    rw [Real.norm_eq_abs]
    refine (hC i y).trans ((Real.le_coe_toNNReal _).trans ?_)
    exact_mod_cast single_le_sum (f := fun i => (C i).toNNReal) (fun j _ => by positivity) (mem_univ i)

/-- a vector maximum principle: a positive component grows at most like the sum of positive parts -/
lemma vector_le_zero' {ι : Type*} [Fintype ι] {a b C : ℝ} (hC : 0 ≤ C) {v v' : ι → ℝ → ℝ}
    (hv : ∀ i, ∀ t ∈ Set.Icc a b, HasDerivWithinAt (v i) (v' i t) (Set.Icc a b) t)
    (h0 : ∀ i, v i a ≤ 0)
    (h : ∀ t ∈ Set.Icc a b, ∀ i, 0 < v i t → v' i t ≤ C * ∑ j, max (v j t) 0) :
    ∀ i, ∀ t ∈ Set.Icc a b, v i t ≤ 0 := by
  refine vector_le_zero (K := C * Fintype.card ι) hv h0 (fun t ht => ?_)
  set S := ∑ j, max (v j t) 0 with hS
  have h1 : ∑ i, max (v i t) 0 * v' i t ≤ ∑ i, max (v i t) 0 * (C * S) := by
    refine sum_le_sum fun i _ => ?_
    rcases le_or_gt (v i t) 0 with hi | hi
    · simp [max_eq_right hi]
    · exact mul_le_mul_of_nonneg_left (h t ht i hi) (le_max_right _ _)
  rw [← sum_mul] at h1
  have h2 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset ι)) (f := fun j => max (v j t) 0)
  have h3 := mul_le_mul_of_nonneg_left h2 hC
  rw [← hS] at h1 h3
  rw [card_univ] at h3
  refine h1.trans ?_
  linear_combination h3

/-! ### The two-way system of values -/

variable {M : ℕ}


lemma exists_sys {ι : Type*} [Fintype ι] (F : (ι → ℝ) → (ι → ℝ)) (h : ∀ i, BL (fun y => F y i))
    (y0 : ι → ℝ) {T : ℝ} (hT : 0 ≤ T) : ∃ u : ℝ → ι → ℝ, u 0 = y0 ∧
      ∀ i, ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt (fun t => u t i) (F (u t) i) (Set.Icc 0 T) t := by
  obtain ⟨K, C, hK, hC⟩ := BL.pi h
  obtain ⟨u, h0, hu⟩ := exists_ode (fun _ => F) K C (fun _ => hK) (fun _ => continuous_const)
    (fun _ y => hC y) y0 hT
  exact ⟨u, h0, fun i t ht => hasDerivWithinAt_pi.1 (hu t ht) i⟩

/-- a function with nonpositive derivative does not increase -/
lemma le_of_deriv_nonpos {a b : ℝ} {g g' : ℝ → ℝ}
    (hg : ∀ t ∈ Icc a b, HasDerivWithinAt g (g' t) (Icc a b) t)
    (h : ∀ t ∈ Icc a b, g' t ≤ 0) : ∀ t ∈ Icc a b, g t ≤ g a := by
  intro t ht
  have := le_zero_of_deriv (a := a) (b := b) (C := 0) (v := fun s => g s - g a) (v' := g')
    (fun s hs => (hg s hs).sub_const _) (by simp) (fun s hs _ => by simpa using h s hs) t ht
  linarith

/-- Gronwall for Φ' ≤ kΦ + σ. -/
lemma gron {a b k σ : ℝ} (hk : 0 ≤ k) (hσ : 0 ≤ σ) {Φ Φ' : ℝ → ℝ}
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt Φ (Φ' t) (Icc a b) t)
    (h : ∀ t ∈ Icc a b, Φ' t ≤ k * Φ t + σ) :
    ∀ t ∈ Icc a b, Φ t ≤ (Φ a + σ * (t - a)) * exp (k * (t - a)) := by
  intro t ht
  set g : ℝ → ℝ := fun s => Φ s * exp (-(k * (s - a))) - σ * (s - a) with hg
  have he : ∀ s : ℝ, HasDerivAt (fun s => exp (-(k * (s - a)))) (exp (-(k * (s - a))) * (-k)) s := by
    intro s
    have := (((hasDerivAt_id s).sub_const a).const_mul k).neg.exp
    simpa using this
  have hgd : ∀ s ∈ Icc a b, HasDerivWithinAt g
      ((Φ' s - k * Φ s) * exp (-(k * (s - a))) - σ) (Icc a b) s := by
    intro s hs
    have h1 := (hd s hs).mul (he s).hasDerivWithinAt
    have h2 : HasDerivWithinAt (fun s => σ * (s - a)) σ (Icc a b) s := by
      have := (((hasDerivAt_id s).sub_const a).const_mul σ).hasDerivWithinAt (s := Icc a b)
      simpa using this
    refine (h1.sub h2).congr_deriv ?_
    ring
  have := le_of_deriv_nonpos hgd (fun s hs => by
    have e1 : exp (-(k * (s - a))) ≤ 1 := by
      rw [exp_le_one_iff, neg_nonpos]
      exact mul_nonneg hk (by linarith [hs.1])
    have e0 := exp_pos (-(k * (s - a)))
    have := mul_le_mul_of_nonneg_right (show Φ' s - k * Φ s ≤ σ by linarith [h s hs]) e0.le
    nlinarith [mul_le_mul_of_nonneg_left e1 hσ]) t ht
  have ga : g a = Φ a := by simp [hg]
  rw [ga] at this
  have e : exp (-(k * (t - a))) * exp (k * (t - a)) = 1 := by
    rw [← exp_add, neg_add_cancel, exp_zero]
  have := mul_le_mul_of_nonneg_right (show Φ t * exp (-(k * (t - a))) ≤ Φ a + σ * (t - a) by
    simp only [hg] at this; linarith) (exp_pos (k * (t - a))).le
  rwa [mul_assoc, e, mul_one] at this

/-- Weighted l1 bound for a linear system with nonnegative off-diagonal coefficients. -/
lemma l1_growth {ι : Type*} [Fintype ι] {a b k σ R : ℝ} (hk : 0 ≤ k) (hσ : 0 ≤ σ)
    (f d s : ι → ℝ → ℝ) (c : ι → ι → ℝ → ℝ) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hf : ∀ i, ∀ t ∈ Icc a b, HasDerivWithinAt (f i)
      (-(d i t) * f i t + ∑ j, c i j t * f j t + s i t) (Icc a b) t)
    (hc : ∀ t ∈ Icc a b, ∀ i j, 0 ≤ c i j t)
    (hd : ∀ t ∈ Icc a b, ∀ i, 0 ≤ d i t ∧ d i t ≤ R)
    (k1 k2 : ℝ) (hk12 : k1 + k2 ≤ k)
    (hcol : ∀ t ∈ Icc a b, ∀ j, ∑ i, w i * c i j t ≤ w j * (d j t + k1))
    (hs : ∀ t ∈ Icc a b, ∑ i, w i * |s i t| ≤ k2 * (∑ i, w i * |f i t|) + σ)
    (hk2 : 0 ≤ k2) (hk1 : 0 ≤ k1) :
    ∀ t ∈ Icc a b, ∑ i, w i * |f i t|
      ≤ ((∑ i, w i * |f i a|) + σ * (t - a)) * exp (k * (t - a)) := by
  intro t ht
  have key : ∀ ε > 0, ∑ i, w i * |f i t|
      ≤ ((∑ i, w i * |f i a|) + ε * (∑ i, w i) + (σ + ε * (|R| * ∑ i, w i)) * (t - a))
        * exp (k * (t - a)) := by
    intro ε hε
    set φ : ι → ℝ → ℝ := fun i t => sqrt ((f i t)^2 + ε^2) with hφ
    have φpos : ∀ i t, 0 < φ i t := fun i t => sqrt_pos.2 (by positivity)
    have abs_le_φ : ∀ i t, |f i t| ≤ φ i t := fun i t => by
      rw [hφ, ← sqrt_sq_eq_abs]; exact sqrt_le_sqrt (by nlinarith)
    have φ_le : ∀ i t, φ i t ≤ |f i t| + ε := fun i t => by
      rw [hφ, sqrt_le_left (by positivity), add_sq, sq_abs]
      nlinarith [mul_nonneg (abs_nonneg (f i t)) hε.le]
    have hD : ∀ t ∈ Icc a b, HasDerivWithinAt (fun t => ∑ i, w i * φ i t)
        (∑ i, w i * (f i t / φ i t * (-(d i t) * f i t + ∑ j, c i j t * f j t + s i t)))
        (Icc a b) t := by
      intro t ht
      refine HasDerivWithinAt.fun_sum fun i _ => ?_
      refine HasDerivWithinAt.const_mul _ ?_
      have h1 := ((hf i t ht).pow 2).add_const (ε^2)
      have h2 := h1.sqrt (show f i t ^ 2 + ε ^ 2 ≠ 0 from ne_of_gt (by nlinarith [sq_nonneg (f i t), pow_pos hε 2]))
      refine h2.congr_deriv ?_
      simp only [hφ, Pi.pow_apply]
      have : sqrt (f i t ^ 2 + ε ^ 2) ≠ 0 := (φpos i t).ne'
      field_simp
      push_cast; ring
    have G := gron (a := a) (b := b) (k := k) (σ := σ + ε * (|R| * ∑ i, w i)) hk
      (add_nonneg hσ (mul_nonneg hε.le (mul_nonneg (abs_nonneg _) (sum_nonneg fun i _ => hw i)))) hD
      (fun t ht => by
        have one : ∀ i, f i t / φ i t * (-(d i t) * f i t + ∑ j, c i j t * f j t + s i t)
            ≤ -(d i t) * |f i t| + ε * |R| + ∑ j, c i j t * |f j t| + |s i t| := by
          intro i
          have hq : |f i t / φ i t| ≤ 1 := by
            rw [abs_div, abs_of_pos (φpos i t), div_le_one (φpos i t)]
            exact abs_le_φ i t
          have h1 : f i t / φ i t * (-(d i t) * f i t) ≤ -(d i t) * |f i t| + ε * |R| := by
            have h3 : |f i t| - ε ≤ (f i t)^2 / φ i t := by
              rw [le_div_iff₀ (φpos i t)]
              rcases le_or_gt ε (|f i t|) with h | h
              · have := mul_le_mul_of_nonneg_left (φ_le i t) (sub_nonneg.2 h)
                nlinarith [sq_abs (f i t)]
              · have := mul_nonpos_of_nonpos_of_nonneg (show |f i t| - ε ≤ 0 by linarith) (φpos i t).le
                nlinarith [sq_nonneg (f i t)]
            have h4 := mul_le_mul_of_nonneg_left h3 (hd t ht i).1
            have h5 : d i t * ε ≤ ε * |R| := by
              rw [mul_comm]
              exact mul_le_mul_of_nonneg_left ((hd t ht i).2.trans (le_abs_self _)) hε.le
            have e : f i t / φ i t * (-(d i t) * f i t) = -(d i t * ((f i t)^2 / φ i t)) := by ring
            rw [e]; linarith
          have h2 : f i t / φ i t * (∑ j, c i j t * f j t) ≤ ∑ j, c i j t * |f j t| := by
            refine (le_abs_self _).trans ?_
            rw [abs_mul]
            refine (mul_le_of_le_one_left (abs_nonneg _) hq).trans ?_
            refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun j _ => ?_))
            rw [abs_mul, abs_of_nonneg (hc t ht i j)]
          have h3 : f i t / φ i t * s i t ≤ |s i t| := by
            refine (le_abs_self _).trans ?_
            rw [abs_mul]
            exact mul_le_of_le_one_left (abs_nonneg _) hq
          rw [mul_add, mul_add]
          linarith
        refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (one i) (hw i)).trans ?_
        have e : ∑ i, w i * (-(d i t) * |f i t| + ε * |R| + ∑ j, c i j t * |f j t| + |s i t|)
            = -(∑ j, w j * d j t * |f j t|) + ε * (|R| * ∑ i, w i)
              + (∑ j, (∑ i, w i * c i j t) * |f j t|) + ∑ i, w i * |s i t| := by
          have e2 : ∑ j, (∑ i, w i * c i j t) * |f j t| = ∑ i, w i * ∑ j, c i j t * |f j t| := by
            simp only [sum_mul, mul_sum]
            rw [sum_comm]
            exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
          rw [e2, mul_sum, mul_sum, ← sum_neg_distrib, ← sum_add_distrib, ← sum_add_distrib,
            ← sum_add_distrib]
          exact sum_congr rfl fun i _ => by ring
        rw [e]
        have hC : ∑ j, (∑ i, w i * c i j t) * |f j t|
            ≤ ∑ j, w j * d j t * |f j t| + k1 * ∑ j, w j * |f j t| := by
          rw [mul_sum, ← sum_add_distrib]
          refine sum_le_sum fun j _ => ?_
          have := mul_le_mul_of_nonneg_right (hcol t ht j) (abs_nonneg (f j t))
          linarith
        have hS := hs t ht
        have mono : ∑ i, w i * |f i t| ≤ ∑ i, w i * φ i t :=
          sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (abs_le_φ i t) (hw i)
        have nn : 0 ≤ ∑ i, w i * |f i t| := sum_nonneg fun i _ => mul_nonneg (hw i) (abs_nonneg _)
        have m1 := mul_le_mul_of_nonneg_right hk12 nn
        have m2 := mul_le_mul_of_nonneg_left mono hk
        linarith) t ht
    have mono : ∑ i, w i * |f i t| ≤ ∑ i, w i * φ i t :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (abs_le_φ i t) (hw i)
    have ha : ∑ i, w i * φ i a ≤ (∑ i, w i * |f i a|) + ε * (∑ i, w i) := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      have := mul_le_mul_of_nonneg_left (φ_le i a) (hw i)
      linarith
    refine (mono.trans G).trans (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)
    linarith
  set W := ∑ i, w i with hW
  set E := exp (k * (t - a)) with hE
  have lin : ∀ ε > 0, ∑ i, w i * |f i t| ≤ ((∑ i, w i * |f i a|) + σ * (t - a)) * E
      + ε * ((W + |R| * W * (t - a)) * E) := by
    intro ε hε
    refine (key ε hε).trans (le_of_eq (by ring))
  have W0 : 0 ≤ W := sum_nonneg fun i _ => hw i
  have C0 : 0 ≤ (W + |R| * W * (t - a)) * E :=
    mul_nonneg (add_nonneg W0 (mul_nonneg (mul_nonneg (abs_nonneg _) W0) (by linarith [ht.1])))
      (exp_pos _).le
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  refine (lin (δ / ((W + |R| * W * (t - a)) * E + 1)) (by positivity)).trans ?_
  have : δ / ((W + |R| * W * (t - a)) * E + 1) * ((W + |R| * W * (t - a)) * E) ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  linarith

/-! ## The value system of section 0.1 -/

/-- best rate of a player in +1 who sees values v (stay) and w (switched) -/
noncomputable def pos (x : ℝ) : ℝ := max x 0

/-- right side for V_i; M others, V W indexed by the number of others in -1 -/
noncomputable def FV (M : ℕ) (V W : ℕ → ℝ) (i : ℕ) : ℝ :=
  -(pos (V i - W i))^2/2 + (i:ℝ) * pos (W (i-1) - V (i-1)) * (V (i-1) - V i)
    + ((M:ℝ)-i) * pos (V i - W i) * (V (i+1) - V i)

noncomputable def FW (M : ℕ) (V W : ℕ → ℝ) (i : ℕ) : ℝ :=
  -(pos (W i - V i))^2/2 + (i:ℝ) * pos (W i - V i) * (W (i-1) - W i)
    + ((M:ℝ)-i) * pos (V (i+1) - W (i+1)) * (W (i+1) - W i)

/-- A solution of the full system on [0,T]; t is the time to go; g(x)/2 = 2(θ - x). -/
structure Sol (M : ℕ) (θ T : ℝ) where
  V : ℕ → ℝ → ℝ
  W : ℕ → ℝ → ℝ
  hV : ∀ i ≤ M, ∀ t ∈ Icc 0 T, HasDerivWithinAt (V i)
    (FV M (fun j => V j t) (fun j => W j t) i) (Icc 0 T) t
  hW : ∀ i ≤ M, ∀ t ∈ Icc 0 T, HasDerivWithinAt (W i)
    (FW M (fun j => V j t) (fun j => W j t) i) (Icc 0 T) t
  V0 : ∀ i ≤ M, V i 0 = -(2 * (θ - i/M))
  W0 : ∀ i ≤ M, W i 0 = 2 * (θ - i/M)
  bound : ∀ t ∈ Icc 0 T, ∀ i, |V i t| ≤ 2 ∧ |W i t| ≤ 2

noncomputable def clip (b x : ℝ) : ℝ := max (-b) (min b x)

lemma clip_of {b x : ℝ} (h : |x| ≤ b) : clip b x = x := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  unfold clip; rw [min_eq_right h2, max_eq_right h1]

lemma abs_clip {b : ℝ} (hb : 0 ≤ b) (x : ℝ) : |clip b x| ≤ b :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

lemma BL.max0' {E : Type*} [PseudoMetricSpace E] {f : E → ℝ} (hf : BL f) : BL (fun x => pos (f x)) :=
  hf.max0

lemma BL.coord {ι : Type*} [Fintype ι] (i : ι) {b : ℝ} (hb : 0 ≤ b) :
    BL (fun y : ι → ℝ => clip b (y i)) := by
  refine ⟨⟨1, ?_⟩, b, fun y => abs_clip hb _⟩
  exact ((LipschitzWith.eval i).const_min b).const_max (-b)

def fin (M k : ℕ) : Fin (M+1) := ⟨min k M, by omega⟩

/-- the clamped field; (false,k) is V_k, (true,k) is W_k -/
noncomputable def field (M : ℕ) (y : Bool × Fin (M+1) → ℝ) (i : Bool × Fin (M+1)) : ℝ :=
  if i.1 then FW M (fun k => clip 2 (y (false, fin M k))) (fun k => clip 2 (y (true, fin M k))) i.2.val
  else FV M (fun k => clip 2 (y (false, fin M k))) (fun k => clip 2 (y (true, fin M k))) i.2.val

lemma field_BL (M : ℕ) (i : Bool × Fin (M+1)) : BL (fun y => field M y i) := by
  have c : ∀ j : Bool × Fin (M+1), BL (fun y : Bool × Fin (M+1) → ℝ => clip 2 (y j)) :=
    fun j => BL.coord j zero_le_two
  obtain ⟨b, k⟩ := i
  cases b
  · simp only [field, FV, Bool.false_eq_true, if_false]
    exact ((((c _).sub (c _)).max0'.sq.neg.div 2).add
      (((BL.const _).mul ((c _).sub (c _)).max0').mul ((c _).sub (c _)))).add
      (((BL.const _).mul ((c _).sub (c _)).max0').mul ((c _).sub (c _)))
  · simp only [field, FW, if_true]
    exact ((((c _).sub (c _)).max0'.sq.neg.div 2).add
      (((BL.const _).mul ((c _).sub (c _)).max0').mul ((c _).sub (c _)))).add
      (((BL.const _).mul ((c _).sub (c _)).max0').mul ((c _).sub (c _)))

lemma pos_nonneg (x : ℝ) : 0 ≤ pos x := le_max_right _ _
lemma le_pos (x : ℝ) : x ≤ pos x := le_max_left _ _
lemma pos_of_nonneg {x : ℝ} (h : 0 ≤ x) : pos x = x := max_eq_left h
lemma pos_of_nonpos {x : ℝ} (h : x ≤ 0) : pos x = 0 := max_eq_right h
lemma pos_le {x y : ℝ} (h : x ≤ y) (hy : 0 ≤ y) : pos x ≤ y := max_le h hy
lemma abs_pos_sub (x y : ℝ) : |pos x - pos y| ≤ |x - y| := abs_max_sub_max_le_abs x y 0

theorem exists_Sol (M : ℕ) {θ T : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hT : 0 ≤ T) :
    Nonempty (Sol M θ T) := by
  set init : Bool × Fin (M+1) → ℝ := fun i =>
    if i.1 then 2 * (θ - i.2.val/M) else -(2 * (θ - i.2.val/M)) with hinit
  have hi : ∀ i, |init i| ≤ 2 := by
    intro i
    have h1 : (i.2.val : ℝ) / M ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast Nat.lt_succ_iff.1 i.2.2) (Nat.cast_nonneg _)
    have h0 : (0:ℝ) ≤ (i.2.val : ℝ) / M := by positivity
    simp only [hinit]; split <;> rw [abs_le] <;> constructor <;> linarith
  obtain ⟨u, h0, hu⟩ := exists_sys (field M) (field_BL M) init hT
  have hk : ∀ k : Fin (M+1), (0:ℝ) ≤ (M:ℝ) - k.val := fun k => by
    have : k.val ≤ M := Nat.lt_succ_iff.1 k.2
    have : (k.val:ℝ) ≤ M := by exact_mod_cast this
    linarith
  have ef : ∀ k : Fin (M+1), fin M k.val = k := fun k => by
    ext; simp only [fin]; have := k.2; omega
  have cb : ∀ (t : ℝ) (j), -2 ≤ clip 2 (u t j) ∧ clip 2 (u t j) ≤ 2 := fun t j =>
    abs_le.1 (abs_clip zero_le_two _)
  have up : ∀ i, ∀ t ∈ Set.Icc 0 T, u t i - 2 ≤ 0 := by
    refine vector_le_zero' (C := 0) le_rfl (v := fun i t => u t i - 2)
      (v' := fun i t => field M (u t) i) (fun i t ht => (hu i t ht).sub_const 2)
      (fun i => by have := (abs_le.1 (hi i)).2; rw [h0]; linarith) (fun t _ i hpos => ?_)
    rw [zero_mul]
    obtain ⟨b, k⟩ := i
    have hc : clip 2 (u t (b, k)) = 2 := by
      unfold clip
      rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
    have n1 : ∀ (r x : ℝ), 0 ≤ r → x ≤ 2 → r * (x - 2) ≤ 0 := fun r x hr hx =>
      mul_nonpos_of_nonneg_of_nonpos hr (by linarith)
    cases b
    · simp only [field, FV, Bool.false_eq_true, if_false, ef, hc]
      refine add_nonpos (add_nonpos ?_ (n1 _ _ ?_ (cb t _).2)) (n1 _ _ ?_ (cb t _).2)
      · have := sq_nonneg (pos (2 - clip 2 (u t (true, k))))
        linarith
      · exact mul_nonneg (Nat.cast_nonneg _) (pos_nonneg _)
      · exact mul_nonneg (hk k) (pos_nonneg _)
    · simp only [field, FW, if_true, ef, hc]
      refine add_nonpos (add_nonpos ?_ (n1 _ _ ?_ (cb t _).2)) (n1 _ _ ?_ (cb t _).2)
      · have := sq_nonneg (pos (2 - clip 2 (u t (false, k))))
        linarith
      · exact mul_nonneg (Nat.cast_nonneg _) (pos_nonneg _)
      · exact mul_nonneg (hk k) (pos_nonneg _)
  have dn : ∀ i, ∀ t ∈ Set.Icc 0 T, -2 - u t i ≤ 0 := by
    refine vector_le_zero' (C := 0) le_rfl (v := fun i t => -2 - u t i)
      (v' := fun i t => -(field M (u t) i)) (fun i t ht => (hu i t ht).const_sub (-2))
      (fun i => by have := (abs_le.1 (hi i)).1; rw [h0]; linarith) (fun t _ i hpos => ?_)
    rw [zero_mul, neg_nonpos]
    obtain ⟨b, k⟩ := i
    have hc : clip 2 (u t (b, k)) = -2 := by
      unfold clip
      rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    have n1 : ∀ (r x : ℝ), 0 ≤ r → -2 ≤ x → 0 ≤ r * (x - -2) := fun r x hr hx =>
      mul_nonneg hr (by linarith)
    cases b
    · have z : pos (-2 - clip 2 (u t (true, k))) = 0 :=
        pos_of_nonpos (by have := (cb t (true, k)).1; linarith)
      simp only [field, FV, Bool.false_eq_true, if_false, ef, hc, z]
      refine add_nonneg (add_nonneg (by norm_num) ?_) (by simp)
      exact n1 _ _ (mul_nonneg (Nat.cast_nonneg _) (pos_nonneg _)) (cb t _).1
    · have z : pos (-2 - clip 2 (u t (false, k))) = 0 :=
        pos_of_nonpos (by have := (cb t (false, k)).1; linarith)
      simp only [field, FW, if_true, ef, hc, z]
      refine add_nonneg (add_nonneg (by norm_num) (n1 _ _ ?_ (cb t _).1)) (n1 _ _ ?_ (cb t _).1)
      · exact mul_nonneg (Nat.cast_nonneg _) (by first | exact le_rfl | exact pos_nonneg _)
      · exact mul_nonneg (hk k) (by first | exact le_rfl | exact pos_nonneg _)
  have hb : ∀ t ∈ Set.Icc 0 T, ∀ i, |u t i| ≤ 2 := by
    intro t ht i
    rw [abs_le]; constructor
    · have := dn i t ht; linarith
    · have := up i t ht; linarith
  have ev : ∀ k ≤ M, (fin M k).val = k := fun k hk => by simp [fin, hk]
  have c : ∀ t ∈ Set.Icc 0 T, ∀ j, clip 2 (u t j) = u t j := fun t ht j => clip_of (hb t ht j)
  refine ⟨{ V := fun k t => u t (false, fin M k), W := fun k t => u t (true, fin M k)
            hV := fun k hk t ht => ?_, hW := fun k hk t ht => ?_
            V0 := fun k hk => by simp only [h0, hinit, Bool.false_eq_true, if_false, ev k hk]
            W0 := fun k hk => by simp only [h0, hinit, if_true, ev k hk]
            bound := fun t ht k => ⟨hb t ht _, hb t ht _⟩ }⟩
  · refine (hu (false, fin M k) t ht).congr_deriv ?_
    simp only [field, FV, Bool.false_eq_true, if_false, ev k hk, c t ht]
  · refine (hu (true, fin M k) t ht).congr_deriv ?_
    simp only [field, FW, if_true, ev k hk, c t ht]

end Lin

/-! ### Part 2 -/
set_option linter.all false

namespace Lin

open Set Real Finset
open scoped Topology

/-! ## Lemma 3 by an explicit entropy argument -/

/-- eta' is a tent of height 4 on [a, a+1/2] -/
noncomputable def etaD (a u : ℝ) : ℝ := 16 * (pos (u-a) - 2 * pos (u-a-1/4) + pos (u-a-1/2))
/-- eta is a C^1 ramp from 0 (u ≤ a) to 1 (u ≥ a+1/2) -/
noncomputable def eta (a u : ℝ) : ℝ := 8 * ((pos (u-a))^2 - 2 * (pos (u-a-1/4))^2 + (pos (u-a-1/2))^2)
noncomputable def Gq (c u : ℝ) : ℝ := (pos (u-c))^2 * (2*u+c) / 6
/-- entropy flux, Q' = u eta' -/
noncomputable def Qf (a u : ℝ) : ℝ := 16 * (Gq a u - 2 * Gq (a+1/4) u + Gq (a+1/2) u)

lemma hasDerivAt_posSq_sub (c u : ℝ) : HasDerivAt (fun y => (pos (y-c))^2) (2 * pos (u-c)) u := by
  have := (hasDerivAt_posSq (u-c)).comp u ((hasDerivAt_id u).sub_const c)
  simpa [pos, Function.comp_def] using this

lemma eta_deriv (a u : ℝ) : HasDerivAt (eta a) (etaD a u) u := by
  have h1 := hasDerivAt_posSq_sub a u
  have h2 := hasDerivAt_posSq_sub (a+1/4) u
  have h3 := hasDerivAt_posSq_sub (a+1/2) u
  have := ((h1.sub (h2.const_mul 2)).add h3).const_mul 8
  have e : eta a = fun y => 8 * ((pos (y-a))^2 - 2 * (pos (y-(a+1/4)))^2 + (pos (y-(a+1/2)))^2) := by
    funext y; simp only [eta, sub_add_eq_sub_sub]
  rw [e]
  refine this.congr_deriv ?_
  simp only [etaD, sub_add_eq_sub_sub]; ring

lemma Gq_deriv (c u : ℝ) : HasDerivAt (Gq c) (u * pos (u-c)) u := by
  have h1 := hasDerivAt_posSq_sub c u
  have h2 : HasDerivAt (fun y : ℝ => 2*y+c) 2 u := by
    simpa using ((hasDerivAt_id u).const_mul 2).add_const c
  refine ((h1.mul h2).div_const 6).congr_deriv ?_
  rcases le_total (u-c) 0 with h | h
  · simp [pos_of_nonpos h]
  · rw [pos_of_nonneg h]; ring

lemma Qf_deriv (a u : ℝ) : HasDerivAt (Qf a) (u * etaD a u) u := by
  have := (((Gq_deriv a u).sub ((Gq_deriv (a+1/4) u).const_mul 2)).add (Gq_deriv (a+1/2) u)).const_mul 16
  refine this.congr_deriv ?_
  simp only [etaD, sub_add_eq_sub_sub]; ring

lemma ramp_mono {d x y : ℝ} (hd : 0 ≤ d) (h : y ≤ x) :
    0 ≤ (pos x - pos (x-d)) - (pos y - pos (y-d)) ∧ (pos x - pos (x-d)) - (pos y - pos (y-d)) ≤ x - y := by
  unfold pos
  rcases le_total x 0 with a | a <;> rcases le_total y 0 with b | b <;>
  rcases le_total (x-d) 0 with c | c <;> rcases le_total (y-d) 0 with e | e <;>
  simp only [max_eq_left, max_eq_right, a, b, c, e] <;> constructor <;> linarith

lemma etaD_lip (a x y : ℝ) : |etaD a x - etaD a y| ≤ 16 * |x - y| := by
  have key : ∀ x y : ℝ, y ≤ x → |etaD a x - etaD a y| ≤ 16 * |x - y| := by
    intro x y h
    have h1 := ramp_mono (d := 1/4) (x := x-a) (y := y-a) (by norm_num) (by linarith)
    have h2 := ramp_mono (d := 1/4) (x := x-a-1/4) (y := y-a-1/4) (by norm_num) (by linarith)
    have e : ∀ z : ℝ, z-a-1/4-1/4 = z-a-1/2 := fun z => by ring
    rw [e, e] at h2
    rw [abs_of_nonneg (show 0 ≤ x - y by linarith), abs_le]
    unfold etaD
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  rcases le_total y x with h | h
  · exact key x y h
  · rw [abs_sub_comm, abs_sub_comm x]; exact key y x h

lemma etaD_abs (a u : ℝ) : |etaD a u| ≤ 4 := by
  unfold etaD pos
  rw [abs_le]
  rcases le_total (u-a) 0 with x | x <;> rcases le_total (u-a-1/4) 0 with y | y <;>
  rcases le_total (u-a-1/2) 0 with z | z <;>
  simp only [max_eq_left, max_eq_right, x, y, z] <;> constructor <;> linarith

lemma eta_low {a u : ℝ} (h : u ≤ a) : eta a u = 0 := by
  unfold eta
  rw [pos_of_nonpos (by linarith : u-a ≤ 0), pos_of_nonpos (by linarith : u-a-1/4 ≤ 0),
    pos_of_nonpos (by linarith : u-a-1/2 ≤ 0)]; ring

lemma eta_high {a u : ℝ} (h : a+1/2 ≤ u) : eta a u = 1 := by
  unfold eta
  rw [pos_of_nonneg (by linarith : 0 ≤ u-a), pos_of_nonneg (by linarith : 0 ≤ u-a-1/4),
    pos_of_nonneg (by linarith : 0 ≤ u-a-1/2)]; ring

lemma eta_mono (a : ℝ) : Monotone (eta a) := by
  refine monotone_of_deriv_nonneg (fun u => (eta_deriv a u).differentiableAt) (fun u => ?_)
  rw [(eta_deriv a u).deriv]
  unfold etaD
  have h := ramp_mono (d := 1/4) (x := u-a) (y := u-a-1/4) (by norm_num) (by linarith)
  have e : u-a-1/4-1/4 = u-a-1/2 := by ring
  rw [e] at h
  linarith [h.1]

lemma eta_bounds (a u : ℝ) : 0 ≤ eta a u ∧ eta a u ≤ 1 := by
  have h1 := eta_mono a (min_le_left u a)
  have h2 := eta_mono a (le_max_left u (a+1/2))
  rw [eta_low (min_le_right _ _)] at h1
  rw [eta_high (le_max_right _ _)] at h2
  exact ⟨h1, h2⟩

lemma eta_order (u : ℝ) : eta (11/4) u ≤ eta (3/4) u := by
  rcases le_total u (11/4) with h | h
  · rw [eta_low h]; exact (eta_bounds _ _).1
  · rw [eta_high (a := 3/4) (by linarith)]; exact (eta_bounds _ _).2

lemma Qf_low {a u : ℝ} (ha : 0 ≤ a) (h : u ≤ a) : Qf a u = 0 := by
  unfold Qf Gq
  rw [pos_of_nonpos (by linarith : u-a ≤ 0), pos_of_nonpos (by linarith : u-(a+1/4) ≤ 0),
    pos_of_nonpos (by linarith : u-(a+1/2) ≤ 0)]; ring

lemma Qf_high {a u : ℝ} (h : a+1/2 ≤ u) : Qf a u = a + 1/4 := by
  unfold Qf Gq
  rw [pos_of_nonneg (by linarith : 0 ≤ u-a), pos_of_nonneg (by linarith : 0 ≤ u-(a+1/4)),
    pos_of_nonneg (by linarith : 0 ≤ u-(a+1/2))]; ring

/-- discrete chain rule -/
lemma Qf_chain (a : ℝ) {B x y : ℝ} (hx : |x| ≤ B) (hy : |y| ≤ B) :
    |Qf a x - Qf a y - etaD a x * (x^2 - y^2)/2| ≤ 16 * B * (x-y)^2 := by
  have hB : 0 ≤ B := (abs_nonneg _).trans hx
  set g : ℝ → ℝ := fun v => Qf a v - etaD a x * v^2/2 with hg
  have hd : ∀ v, HasDerivAt g (v * (etaD a v - etaD a x)) v := by
    intro v
    have := (Qf_deriv a v).sub (((hasDerivAt_pow 2 v).const_mul (etaD a x)).div_const 2)
    refine this.congr_deriv ?_
    push_cast; ring
  have bnd : ∀ v ∈ uIcc y x, ‖v * (etaD a v - etaD a x)‖ ≤ B * (16 * |x-y|) := by
    intro v hv
    have h1 : |v| ≤ B := by
      rw [abs_le]
      rw [abs_le] at hx hy
      rcases mem_uIcc.1 hv with ⟨p, q⟩ | ⟨p, q⟩ <;> constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
    have h2 : |v - x| ≤ |x - y| := by
      rcases mem_uIcc.1 hv with ⟨p, q⟩ | ⟨p, q⟩
      · rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; linarith
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul h1 ((etaD_lip a v x).trans (by linarith)) (abs_nonneg _) hB
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (s := uIcc y x)
    (fun v _ => (hd v).hasDerivWithinAt) bnd (convex_uIcc y x) left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
  have e : g x - g y = Qf a x - Qf a y - etaD a x * (x^2 - y^2)/2 := by simp only [hg]; ring
  rw [e] at this
  refine this.trans (le_of_eq ?_)
  have : |x-y| * |x-y| = (x-y)^2 := by rw [← abs_mul, ← pow_two, abs_of_nonneg (sq_nonneg _)]
  rw [← this]; ring

lemma sum_Ico_tele (f : ℕ → ℝ) {m n : ℕ} (hm : 1 ≤ m) (h : m ≤ n) :
    ∑ i ∈ Finset.Ico m n, (f i - f (i-1)) = f (n-1) - f (m-1) := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [Finset.sum_Ico_succ_top hmn, ih, Nat.add_sub_cancel]; ring

/-- the entropy balance on the sites j0..M, at one time -/
lemma entropy_balance {j0 M : ℕ} (hj : 1 ≤ j0) (hjM : j0 ≤ M) {h B a : ℝ} (hh : 0 < h) (ha : 0 ≤ a)
    (u r : ℕ → ℝ) (hu : ∀ i, j0 - 1 ≤ i → i ≤ M → |u i| ≤ B) (hl : a+1/2 ≤ u (j0-1)) (hr : u M ≤ a) :
    |1/((M:ℝ)*h^2) * ∑ i ∈ Finset.Ico j0 (M+1), etaD a (u i) * (-((M:ℝ)*h/2) * ((u i)^2 - (u (i-1))^2) + r i)
      - (a+1/4)/h|
    ≤ 16*B/h * (∑ i ∈ Finset.Ico j0 (M+1), (u i - u (i-1))^2) + 4/((M:ℝ)*h^2) * ∑ i ∈ Finset.Ico j0 (M+1), |r i| := by
  have M0 : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  set E : ℕ → ℝ := fun i => Qf a (u i) - Qf a (u (i-1)) - etaD a (u i) * ((u i)^2 - (u (i-1))^2)/2 with hE
  have tele : ∑ i ∈ Finset.Ico j0 (M+1), (Qf a (u i) - Qf a (u (i-1))) = -(a+1/4) := by
    rw [sum_Ico_tele (fun i => Qf a (u i)) hj (by omega), Nat.add_sub_cancel, Qf_low ha hr,
      Qf_high hl]; ring
  have split : ∑ i ∈ Finset.Ico j0 (M+1), etaD a (u i) * (-((M:ℝ)*h/2) * ((u i)^2 - (u (i-1))^2) + r i)
      = ((M:ℝ)*h) * (∑ i ∈ Finset.Ico j0 (M+1), E i) + (M:ℝ)*h*(a+1/4) + ∑ i ∈ Finset.Ico j0 (M+1), etaD a (u i) * r i := by
    have : ∑ i ∈ Finset.Ico j0 (M+1), E i = -(a+1/4)
        - ∑ i ∈ Finset.Ico j0 (M+1), etaD a (u i) * ((u i)^2 - (u (i-1))^2)/2 := by
      rw [← tele, ← sum_sub_distrib]
    rw [this, mul_sub, mul_sum]
    have : ∑ i ∈ Finset.Ico j0 (M+1), etaD a (u i) * (-((M:ℝ)*h/2) * ((u i)^2 - (u (i-1))^2) + r i)
        = -(∑ i ∈ Finset.Ico j0 (M+1), (M:ℝ)*h * (etaD a (u i) * ((u i)^2 - (u (i-1))^2)/2))
          + ∑ i ∈ Finset.Ico j0 (M+1), etaD a (u i) * r i := by
      rw [← sum_neg_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [this]; ring
  rw [split]
  have e : 1/((M:ℝ)*h^2) * (((M:ℝ)*h) * (∑ i ∈ Finset.Ico j0 (M+1), E i) + (M:ℝ)*h*(a+1/4)
        + ∑ i ∈ Finset.Ico j0 (M+1), etaD a (u i) * r i) - (a+1/4)/h
      = 1/h * (∑ i ∈ Finset.Ico j0 (M+1), E i) + 1/((M:ℝ)*h^2) * ∑ i ∈ Finset.Ico j0 (M+1), etaD a (u i) * r i := by
    field_simp; ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1/h)]
    have : |∑ i ∈ Finset.Ico j0 (M+1), E i| ≤ 16*B * ∑ i ∈ Finset.Ico j0 (M+1), (u i - u (i-1))^2 := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      rw [mul_sum]
      refine sum_le_sum fun i hi => ?_
      rw [Finset.mem_Ico] at hi
      exact Qf_chain a (hu i (by omega) (by omega)) (hu (i-1) (by omega) (by omega))
    refine (mul_le_mul_of_nonneg_left this (by positivity)).trans (le_of_eq (by ring))
  · rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1/((M:ℝ)*h^2))]
    have : |∑ i ∈ Finset.Ico j0 (M+1), etaD a (u i) * r i| ≤ 4 * ∑ i ∈ Finset.Ico j0 (M+1), |r i| := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (etaD_abs _ _) (abs_nonneg _)
    refine (mul_le_mul_of_nonneg_left this (by positivity)).trans (le_of_eq (by ring))

/-- F_a = sum eta_a(u_i) / (M h^2) with u_i = -2 V_i / h -/
noncomputable def Fent (M j0 : ℕ) (h a : ℝ) (V : ℕ → ℝ) : ℝ :=
  1/((M:ℝ)*h^2) * ∑ i ∈ Finset.Ico j0 (M+1), eta a (-2 * V i / h)

/-- time derivative of F_a along dV_i/dt = M (V_i^2 - V_{i-1}^2) + eps_i -/
lemma Fent_deriv {j0 M : ℕ} (hj : 1 ≤ j0) (hjM : j0 ≤ M) {h B a b c : ℝ} (hh : 0 < h) (ha : 0 ≤ a)
    (V : ℕ → ℝ → ℝ) (ε : ℕ → ℝ) (t : ℝ)
    (hV : ∀ i ∈ Finset.Ico j0 (M+1), HasDerivWithinAt (V i)
      ((M:ℝ) * ((V i t)^2 - (V (i-1) t)^2) + ε i) (Icc b c) t)
    (hu : ∀ i, j0 - 1 ≤ i → i ≤ M → |-2 * V i t / h| ≤ B)
    (hl : a+1/2 ≤ -2 * V (j0-1) t / h) (hr : -2 * V M t / h ≤ a) :
    ∃ F', HasDerivWithinAt (fun s => Fent M j0 h a (fun i => V i s)) F' (Icc b c) t ∧
      |F' - (a+1/4)/h| ≤ 64*B/h^3 * (∑ i ∈ Finset.Ico j0 (M+1), (V i t - V (i-1) t)^2)
        + 8/((M:ℝ)*h^3) * ∑ i ∈ Finset.Ico j0 (M+1), |ε i| := by
  have M0 : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  set u : ℕ → ℝ := fun i => -2 * V i t / h with hudef
  set r : ℕ → ℝ := fun i => -2 * ε i / h with hrdef
  have B0 : 0 ≤ B := (abs_nonneg _).trans (hu M (by omega) le_rfl)
  have der : HasDerivWithinAt (fun s => Fent M j0 h a (fun i => V i s))
      (1/((M:ℝ)*h^2) * ∑ i ∈ Finset.Ico j0 (M+1),
        etaD a (u i) * (-((M:ℝ)*h/2) * ((u i)^2 - (u (i-1))^2) + r i)) (Icc b c) t := by
    refine HasDerivWithinAt.const_mul _ (HasDerivWithinAt.fun_sum fun i hi => ?_)
    have h1 := ((hV i hi).const_mul (-2)).div_const h
    have h2 := (eta_deriv a (u i)).comp_hasDerivWithinAt t h1
    refine h2.congr_deriv ?_
    simp only [hudef, hrdef]
    field_simp; ring
  refine ⟨_, der, ?_⟩
  refine (entropy_balance hj hjM hh ha u r hu hl hr).trans (le_of_eq ?_)
  have e1 : ∑ i ∈ Finset.Ico j0 (M+1), (u i - u (i-1))^2
      = 4/h^2 * ∑ i ∈ Finset.Ico j0 (M+1), (V i t - V (i-1) t)^2 := by
    rw [mul_sum]; refine sum_congr rfl fun i _ => ?_
    simp only [hudef]; field_simp; ring
  have e2 : ∑ i ∈ Finset.Ico j0 (M+1), |r i| = 2/h * ∑ i ∈ Finset.Ico j0 (M+1), |ε i| := by
    rw [mul_sum]; refine sum_congr rfl fun i _ => ?_
    simp only [hrdef]
    rw [abs_div, abs_mul, abs_of_pos hh]; norm_num; ring
  rw [e1, e2]; field_simp; ring

/-! ## Section 4: the production identity -/

noncomputable def qq (x : ℝ) : ℝ := pos (-x)

lemma pos_qq (z : ℝ) : pos z - qq z = z ∧ pos z * qq z = 0 := by
  unfold qq pos
  rcases le_total z 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith : (0:ℝ) ≤ -z)]; constructor <;> ring
  · rw [max_eq_left h, max_eq_right (by linarith : -z ≤ (0:ℝ))]; constructor <;> ring

/-- identity (5): P = (a^2 - b^2)/2 + Q + R -/
lemma identity5 {z0 z1 a b : ℝ} (h : z0 - z1 = a + b) :
    pos z0 * a + pos z1 * b - ((pos z0)^2 - (pos z1)^2)/2
      = (a^2 - b^2)/2 + (qq z0 * a + qq z1 * b) + ((qq z0)^2 - (qq z1)^2)/2 := by
  obtain ⟨h1, h2⟩ := pos_qq z0
  obtain ⟨h3, h4⟩ := pos_qq z1
  set p0 := pos z0
  set m0 := qq z0
  set p1 := pos z1
  set m1 := qq z1
  have ea : a = (p0 - m0) - (p1 - m1) - b := by rw [h1, h3]; linarith
  subst ea
  linear_combination (-1 : ℝ) * h2 + h4

/-- reindexing S' -/
lemma sum_prod (M : ℕ) (Z a b : ℕ → ℝ) (hq : qq (Z 0) = 0) (hp : pos (Z M) = 0)
    (ha0 : ∀ i, a i = a i) :
    ∑ i ∈ range (M+1),
      ((-(pos (Z i))^2/2 + (i:ℝ) * pos (Z i) * b i - ((M:ℝ)-i) * qq (Z (i+1)) * b (i+1))
        - (-(qq (Z i))^2/2 - (i:ℝ) * pos (Z (i-1)) * a (i-1) + ((M:ℝ)-i) * qq (Z i) * a i))
    = ∑ j ∈ Finset.Ico 1 (M+1),
      ((j:ℝ) * (pos (Z (j-1)) * a (j-1) + pos (Z j) * b j - ((pos (Z (j-1)))^2 - (pos (Z j))^2)/2)
        - ((M:ℝ)-j+1) * ((qq (Z (j-1)) * a (j-1) + qq (Z j) * b j) + ((qq (Z (j-1)))^2 - (qq (Z j))^2)/2)) := by
  have gen : ∀ n : ℕ, n ≤ M →
      ∑ i ∈ range (n+1),
        ((-(pos (Z i))^2/2 + (i:ℝ) * pos (Z i) * b i - ((M:ℝ)-i) * qq (Z (i+1)) * b (i+1))
          - (-(qq (Z i))^2/2 - (i:ℝ) * pos (Z (i-1)) * a (i-1) + ((M:ℝ)-i) * qq (Z i) * a i))
      = ∑ j ∈ Finset.Ico 1 (n+1),
        ((j:ℝ) * (pos (Z (j-1)) * a (j-1) + pos (Z j) * b j - ((pos (Z (j-1)))^2 - (pos (Z j))^2)/2)
          - ((M:ℝ)-j+1) * ((qq (Z (j-1)) * a (j-1) + qq (Z j) * b j) + ((qq (Z (j-1)))^2 - (qq (Z j))^2)/2))
        + (-((n:ℝ)+1) * (pos (Z n))^2/2 - ((M:ℝ)-n) * qq (Z (n+1)) * b (n+1) - ((M:ℝ)-n) * qq (Z n) * a n
            - ((M:ℝ)-n) * (qq (Z n))^2/2) := by
    intro n
    induction n with
    | zero => intro _; simp [hq]; try ring
    | succ n ih =>
      intro hn
      rw [sum_range_succ, ih (by omega), Finset.sum_Ico_succ_top (show 1 ≤ n+1 by omega)]
      simp only [Nat.add_sub_cancel]
      push_cast; ring
  rw [gen M le_rfl]
  simp [hp]

end Lin

/-! ### Part 3 -/
set_option linter.all false

namespace Lin

open Set Real
open scoped Topology

/-! ## The smooth branch (section 1.1) -/

/-- theta - x = cF(d), where x = (theta-d)(1+2td)^2 -/
def cF (θ t d : ℝ) : ℝ := θ - (θ-d)*(1+2*t*d)^2
def Sl (θ t d e : ℝ) : ℝ := (1-4*t*θ) + (4*t-4*t^2*θ)*(d+e) + 4*t^2*(d^2+d*e+e^2)
def F2 (θ t d : ℝ) : ℝ := 2*(4*t-4*t^2*θ) + 24*t^2*d

lemma cF_sub (θ t d e : ℝ) : cF θ t d - cF θ t e = (d-e) * Sl θ t d e := by
  unfold cF Sl; ring

lemma cF_zero (θ t : ℝ) : cF θ t 0 = 0 := by unfold cF; ring

lemma Sl_comm (θ t d e : ℝ) : Sl θ t d e = Sl θ t e d := by unfold Sl; ring

/-- standing assumptions on the parameters -/
structure Par (θ t : ℝ) : Prop where
  θ0 : 0 < θ
  θ1 : θ ≤ 1
  t0 : 0 ≤ t
  t1 : t ≤ 1/3

lemma Par.c2 {θ t : ℝ} (P : Par θ t) : 0 ≤ 4*t-4*t^2*θ := by
  have : t*θ ≤ 1 := by
    have := mul_le_mul P.t1 P.θ1 P.θ0.le (by norm_num : (0:ℝ) ≤ 1/3)
    linarith
  have := mul_nonneg P.t0 (sub_nonneg.2 this)
  nlinarith

lemma Sl_ge0 {θ t d e : ℝ} (P : Par θ t) (hd : 0 ≤ d) (he : 0 ≤ e) : 1-4*t*θ ≤ Sl θ t d e := by
  unfold Sl
  have := mul_nonneg P.c2 (add_nonneg hd he)
  have : 0 ≤ 4*t^2*(d^2+d*e+e^2) := by positivity
  linarith

open Classical in
noncomputable def dd (θ t x : ℝ) : ℝ :=
  if h : x < θ ∧ ∃ d, d ∈ Icc 0 (θ+1) ∧ cF θ t d = θ - x then h.2.choose else 0

lemma dd_spec {θ t x : ℝ} (P : Par θ t) (h1 : -1 < x) (h2 : x < θ) :
    0 < dd θ t x ∧ dd θ t x ≤ θ+1 ∧ cF θ t (dd θ t x) = θ - x := by
  have ex : ∃ d, d ∈ Icc 0 (θ+1) ∧ cF θ t d = θ - x := by
    have hc : ContinuousOn (cF θ t) (Icc 0 (θ+1)) := by
      unfold cF; fun_prop
    have hb : θ - x ∈ Icc (cF θ t 0) (cF θ t (θ+1)) := by
      rw [cF_zero]
      refine ⟨by linarith, ?_⟩
      have : 1 ≤ (1+2*t*(θ+1))^2 := by
        have : 0 ≤ 2*t*(θ+1) := by
          have := P.t0; have := P.θ0; positivity
        nlinarith
      unfold cF; nlinarith
    obtain ⟨d, hd, e⟩ := intermediate_value_Icc (by linarith [P.θ0] : (0:ℝ) ≤ θ+1) hc hb
    exact ⟨d, hd, e⟩
  have h : x < θ ∧ ∃ d, d ∈ Icc 0 (θ+1) ∧ cF θ t d = θ - x := ⟨h2, ex⟩
  have e : dd θ t x = h.2.choose := dif_pos h
  obtain ⟨hm, hv⟩ := h.2.choose_spec
  rw [e]
  refine ⟨lt_of_le_of_ne hm.1 fun h0 => ?_, hm.2, hv⟩
  rw [← h0, cF_zero] at hv
  linarith

lemma dd_ge {θ t x : ℝ} (h : θ ≤ x) : dd θ t x = 0 := by
  unfold dd; rw [dif_neg]; exact fun h' => absurd h'.1 (not_lt.2 h)

lemma dd_nonneg {θ t x : ℝ} (P : Par θ t) (h1 : -1 < x) : 0 ≤ dd θ t x := by
  rcases lt_or_ge x θ with h | h
  · exact (dd_spec P h1 h).1.le
  · rw [dd_ge h]

/-- on x in (-1, θ] the relation holds when 4tθ < 1 (x = θ gives d = 0) -/
lemma dd_eq {θ t x : ℝ} (P : Par θ t) (h1 : -1 < x) (h2 : x ≤ θ) : cF θ t (dd θ t x) = θ - x := by
  rcases h2.lt_or_eq with h | h
  · exact (dd_spec P h1 h).2.2
  · rw [dd_ge h.ge, cF_zero, h, sub_self]

/-- d ≤ θ when x ≥ 0 -/
lemma dd_le {θ t x : ℝ} (P : Par θ t) (h0 : 0 ≤ x) : dd θ t x ≤ θ := by
  rcases lt_or_ge x θ with h | h
  · obtain ⟨a, b, c⟩ := dd_spec P (by linarith) h
    by_contra hc
    push Not at hc
    have : 0 < (1+2*t*dd θ t x)^2 := by
      have : 0 ≤ 2*t*dd θ t x := by have := P.t0; positivity
      positivity
    have := mul_neg_of_neg_of_pos (show θ - dd θ t x < 0 by linarith) this
    unfold cF at c; linarith
  · rw [dd_ge h]; exact P.θ0.le

/-- slope bound from the value: convexity -/
lemma Sl_ge1 {θ t x e : ℝ} (P : Par θ t) (h1 : -1 < x) (h2 : x < θ) (he : 0 ≤ e) :
    (θ - x)/(θ+1) ≤ Sl θ t (dd θ t x) e := by
  obtain ⟨a, b, c⟩ := dd_spec P h1 h2
  have h3 : (dd θ t x) * Sl θ t (dd θ t x) 0 = θ - x := by
    have := cF_sub θ t (dd θ t x) 0
    rw [cF_zero, c, sub_zero, sub_zero] at this; exact this.symm
  have mono : Sl θ t (dd θ t x) 0 ≤ Sl θ t (dd θ t x) e := by
    have h := mul_nonneg P.c2 he
    have h' : 0 ≤ 4*t^2*(dd θ t x * e + e^2) := by
      have := mul_nonneg a.le he; positivity
    unfold Sl; nlinarith
  refine le_trans ?_ mono
  rw [div_le_iff₀ (by linarith [P.θ0])]
  have : 0 ≤ Sl θ t (dd θ t x) 0 := by
    by_contra hc
    have := mul_neg_of_pos_of_neg a (lt_of_not_ge hc)
    linarith
  nlinarith

/-- the region: x < X1 ≤ θ, with slope at least m -/
structure Reg (θ t m X1 : ℝ) : Prop extends Par θ t where
  m0 : 0 < m
  m1 : m ≤ 1
  X : X1 ≤ θ
  slope : ∀ x, -1 < x → x < X1 → ∀ e, 0 ≤ e → m ≤ Sl θ t (dd θ t x) e

variable {θ t m X1 : ℝ}

lemma dd_lip (P : Par θ t) {x y m : ℝ} (hm : 0 < m) (hx : -1 < x) (hx' : x ≤ θ) (hy : -1 < y)
    (hy' : y ≤ θ) (hs : m ≤ Sl θ t (dd θ t x) (dd θ t y)) : |dd θ t x - dd θ t y| ≤ |x-y|/m := by
  have h := cF_sub θ t (dd θ t x) (dd θ t y)
  rw [dd_eq P hx hx', dd_eq P hy hy'] at h
  rw [le_div_iff₀ hm]
  have S0 : 0 < Sl θ t (dd θ t x) (dd θ t y) := lt_of_lt_of_le hm hs
  have : |dd θ t x - dd θ t y| * Sl θ t (dd θ t x) (dd θ t y) = |x-y| := by
    rw [← abs_of_pos S0, ← abs_mul, ← h, ← abs_neg]; congr 1; ring
  rw [← this]
  exact mul_le_mul_of_nonneg_left hs (abs_nonneg _)

noncomputable def d1 (θ t x : ℝ) : ℝ := -1 / Sl θ t (dd θ t x) (dd θ t x)
noncomputable def d2 (θ t x : ℝ) : ℝ := -(F2 θ t (dd θ t x)) / (Sl θ t (dd θ t x) (dd θ t x))^3
noncomputable def d3 (θ t x : ℝ) : ℝ :=
  (24*t^2 * Sl θ t (dd θ t x) (dd θ t x) - 3 * (F2 θ t (dd θ t x))^2)
    / (Sl θ t (dd θ t x) (dd θ t x))^5

lemma Reg.slope_self (R : Reg θ t m X1) {x : ℝ} (h1 : -1 < x) (h2 : x < X1) :
    m ≤ Sl θ t (dd θ t x) (dd θ t x) :=
  R.slope x h1 h2 _ (dd_nonneg R.toPar h1)

lemma dd_deriv (R : Reg θ t m X1) {x : ℝ} (h1 : -1 < x) (h2 : x < X1) :
    HasDerivAt (dd θ t) (d1 θ t x) x := by
  have P := R.toPar
  have nhds : Ioo (-1) X1 ∈ 𝓝 x := Ioo_mem_nhds h1 h2
  have cont : ContinuousAt (dd θ t) x := by
    refine Metric.continuousAt_iff.2 fun ε hε => ?_
    obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.1 nhds
    refine ⟨min r (ε*m), lt_min hr (mul_pos hε R.m0), fun y hy => ?_⟩
    have hy1 := sub (Metric.ball_subset_ball (min_le_left _ _) hy)
    rw [Real.dist_eq]
    have := dd_lip P R.m0 hy1.1 (hy1.2.le.trans R.X) h1 (h2.le.trans R.X)
      (R.slope y hy1.1 hy1.2 _ (dd_nonneg P h1))
    refine lt_of_le_of_lt this ?_
    rw [div_lt_iff₀ R.m0, ← Real.dist_eq]
    exact lt_of_lt_of_le hy (min_le_right _ _)
  have S0 : Sl θ t (dd θ t x) (dd θ t x) ≠ 0 := (lt_of_lt_of_le R.m0 (R.slope_self h1 h2)).ne'
  rw [hasDerivAt_iff_tendsto_slope]
  have lim : Filter.Tendsto (fun y => -1 / Sl θ t (dd θ t y) (dd θ t x)) (𝓝[≠] x)
      (𝓝 (d1 θ t x)) := by
    have : ContinuousAt (fun y => -1 / Sl θ t (dd θ t y) (dd θ t x)) x := by
      have H : Continuous (fun d => Sl θ t d (dd θ t x)) := by unfold Sl; fun_prop
      exact ContinuousAt.div continuousAt_const (H.continuousAt.comp cont) S0
    exact this.tendsto.mono_left nhdsWithin_le_nhds
  refine lim.congr' ?_
  have : Ioo (-1) X1 ∈ 𝓝[≠] x := nhdsWithin_le_nhds nhds
  filter_upwards [this, self_mem_nhdsWithin] with y hy hne
  have h := cF_sub θ t (dd θ t y) (dd θ t x)
  rw [dd_eq P hy.1 (hy.2.le.trans R.X), dd_eq P h1 (h2.le.trans R.X)] at h
  have Sy : Sl θ t (dd θ t y) (dd θ t x) ≠ 0 :=
    (lt_of_lt_of_le R.m0 (R.slope y hy.1 hy.2 _ (dd_nonneg P h1))).ne'
  have yx : y - x ≠ 0 := sub_ne_zero.2 hne
  rw [slope_def_field, div_eq_div_iff Sy yx]
  linear_combination h

lemma Sl_diag_deriv (θ t : ℝ) (f : ℝ → ℝ) (f' x : ℝ) (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y => Sl θ t (f y) (f y)) (F2 θ t (f x) * f') x := by
  have e : (fun y => Sl θ t (f y) (f y))
      = fun y => (1-4*t*θ) + (4*t-4*t^2*θ)*(f y + f y) + 4*t^2*((f y)^2 + f y * f y + (f y)^2) := by
    funext y; unfold Sl; ring
  rw [e]
  have := (((hf.add hf).const_mul (4*t-4*t^2*θ)).const_add (1-4*t*θ)).add
    ((((hf.pow 2).add (hf.mul hf)).add (hf.pow 2)).const_mul (4*t^2))
  refine this.congr_deriv ?_
  unfold F2; push_cast; ring

lemma d1_deriv (R : Reg θ t m X1) {x : ℝ} (h1 : -1 < x) (h2 : x < X1) :
    HasDerivAt (d1 θ t) (d2 θ t x) x := by
  have S0 : Sl θ t (dd θ t x) (dd θ t x) ≠ 0 := (lt_of_lt_of_le R.m0 (R.slope_self h1 h2)).ne'
  have hS := Sl_diag_deriv θ t _ _ _ (dd_deriv R h1 h2)
  have := (hasDerivAt_const x (-1:ℝ)).div hS S0
  refine this.congr_deriv ?_
  unfold d2 d1; field_simp; ring

lemma F2_deriv (θ t : ℝ) (f : ℝ → ℝ) (f' x : ℝ) (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y => F2 θ t (f y)) (24*t^2 * f') x := by
  unfold F2
  exact (hf.const_mul (24*t^2)).const_add _

lemma d2_deriv (R : Reg θ t m X1) {x : ℝ} (h1 : -1 < x) (h2 : x < X1) :
    HasDerivAt (d2 θ t) (d3 θ t x) x := by
  have S0 : Sl θ t (dd θ t x) (dd θ t x) ≠ 0 := (lt_of_lt_of_le R.m0 (R.slope_self h1 h2)).ne'
  have hd := dd_deriv R h1 h2
  have hS := Sl_diag_deriv θ t _ _ _ hd
  have := ((F2_deriv θ t _ _ _ hd).neg).div (hS.pow 3) (pow_ne_zero 3 S0)
  refine this.congr_deriv ?_
  unfold d3 d1
  simp only [Pi.neg_apply, Pi.pow_apply]
  field_simp; push_cast; ring

/-! ### The speed p = 4d/(1+2td) as a function of x -/

noncomputable def pf (θ t x : ℝ) : ℝ := 4 * dd θ t x / (1 + 2*t*dd θ t x)
noncomputable def q1 (θ t x : ℝ) : ℝ := 4 / (1+2*t*dd θ t x)^2 * d1 θ t x
noncomputable def q2 (θ t x : ℝ) : ℝ :=
  -(16*t) / (1+2*t*dd θ t x)^3 * (d1 θ t x)^2 + 4 / (1+2*t*dd θ t x)^2 * d2 θ t x
noncomputable def q3 (θ t x : ℝ) : ℝ :=
  96*t^2 / (1+2*t*dd θ t x)^4 * (d1 θ t x)^3 - 48*t / (1+2*t*dd θ t x)^3 * (d1 θ t x * d2 θ t x)
    + 4 / (1+2*t*dd θ t x)^2 * d3 θ t x

lemma den_ge (P : Par θ t) {x : ℝ} (h1 : -1 < x) : 1 ≤ 1+2*t*dd θ t x := by
  have := mul_nonneg (mul_nonneg zero_le_two P.t0) (dd_nonneg P h1)
  linarith

lemma pf_deriv (R : Reg θ t m X1) {x : ℝ} (h1 : -1 < x) (h2 : x < X1) :
    HasDerivAt (pf θ t) (q1 θ t x) x := by
  have D : (1+2*t*dd θ t x) ≠ 0 := by have := den_ge R.toPar h1; linarith
  have hd := dd_deriv R h1 h2
  have := (hd.const_mul 4).div ((hd.const_mul (2*t)).const_add 1) D
  refine this.congr_deriv ?_
  unfold q1; field_simp; ring

lemma q1_deriv (R : Reg θ t m X1) {x : ℝ} (h1 : -1 < x) (h2 : x < X1) :
    HasDerivAt (q1 θ t) (q2 θ t x) x := by
  have D : (1+2*t*dd θ t x) ≠ 0 := by have := den_ge R.toPar h1; linarith
  have hd := dd_deriv R h1 h2
  have h3 := ((hd.const_mul (2*t)).const_add 1).pow 2
  have := ((hasDerivAt_const x (4:ℝ)).div h3 (pow_ne_zero 2 D)).mul (d1_deriv R h1 h2)
  refine this.congr_deriv ?_
  unfold q2; simp only [Pi.pow_apply, Pi.div_apply]; field_simp; push_cast; ring

lemma q2_deriv (R : Reg θ t m X1) {x : ℝ} (h1 : -1 < x) (h2 : x < X1) :
    HasDerivAt (q2 θ t) (q3 θ t x) x := by
  have D : (1+2*t*dd θ t x) ≠ 0 := by have := den_ge R.toPar h1; linarith
  have hd := dd_deriv R h1 h2
  have h2' := ((hd.const_mul (2*t)).const_add 1).pow 2
  have h3 := ((hd.const_mul (2*t)).const_add 1).pow 3
  have e1 := d1_deriv R h1 h2
  have := (((hasDerivAt_const x (-(16*t))).div h3 (pow_ne_zero 3 D)).mul (e1.pow 2)).add
    (((hasDerivAt_const x (4:ℝ)).div h2' (pow_ne_zero 2 D)).mul (d2_deriv R h1 h2))
  refine this.congr_deriv ?_
  unfold q3; simp only [Pi.pow_apply, Pi.div_apply]; field_simp; push_cast; ring

/-- all these are bounded by a constant depending on m only -/
noncomputable def Bm (m : ℝ) : ℝ := 100000000 / m^7

lemma branch_bounds (R : Reg θ t m X1) {x : ℝ} (h1 : -1 < x) (h2 : x < X1) :
    |pf θ t x| ≤ Bm m ∧ |q1 θ t x| ≤ Bm m ∧ |q2 θ t x| ≤ Bm m ∧ |q3 θ t x| ≤ Bm m
    ∧ |d1 θ t x| ≤ Bm m ∧ |d2 θ t x| ≤ Bm m ∧ |d3 θ t x| ≤ Bm m := by
  have P := R.toPar
  have S := R.slope_self h1 h2
  have d0 := dd_nonneg P h1
  have dle : dd θ t x ≤ 2 := by
    have := (dd_spec P h1 (lt_of_lt_of_le h2 R.X)).2.1; linarith [P.θ1]
  have m0 := R.m0
  have m1 := R.m1
  have t0 := P.t0
  have t1 := P.t1
  have D := den_ge P h1
  set k := 1/m with hk
  have k1 : 1 ≤ k := by rw [hk, le_div_iff₀ m0]; linarith
  have k0 : 0 ≤ k := by linarith
  have Bk : Bm m = 100000000 * k^7 := by unfold Bm; rw [hk, div_pow]; ring
  have kp : ∀ n ≤ 7, k^n ≤ k^7 := fun n hn => pow_le_pow_right₀ k1 hn
  have k7 : 1 ≤ k^7 := one_le_pow₀ k1
  have inv : ∀ n : ℕ, |1/(Sl θ t (dd θ t x) (dd θ t x))^n| ≤ k^n := by
    intro n
    have S0 : 0 < Sl θ t (dd θ t x) (dd θ t x) := lt_of_lt_of_le m0 S
    rw [abs_of_nonneg (by positivity), hk, div_pow, one_pow]
    exact one_div_le_one_div_of_le (pow_pos m0 n) (pow_le_pow_left₀ m0.le S n)
  have F2b : |F2 θ t (dd θ t x)| ≤ 10 := by
    have c2 := P.c2
    have a : 4*t-4*t^2*θ ≤ 4/3 := by
      have := mul_nonneg (sq_nonneg t) P.θ0.le
      nlinarith
    have b : t^2 ≤ 1/9 := by nlinarith
    have c : t^2 * dd θ t x ≤ 1/9 * 2 := mul_le_mul b dle d0 (by norm_num)
    have : 0 ≤ t^2 * dd θ t x := mul_nonneg (sq_nonneg _) d0
    rw [F2, abs_of_nonneg (by nlinarith)]
    nlinarith
  have b1 : |d1 θ t x| ≤ k := by
    have := inv 1
    rw [pow_one, pow_one] at this
    unfold d1
    rw [neg_div, abs_neg]; exact this
  have b2 : |d2 θ t x| ≤ 10 * k^3 := by
    have e : d2 θ t x = -(F2 θ t (dd θ t x)) * (1/(Sl θ t (dd θ t x) (dd θ t x))^3) := by
      unfold d2; ring
    rw [e, abs_mul, abs_neg]
    exact mul_le_mul F2b (inv 3) (abs_nonneg _) (by norm_num)
  have Sub : Sl θ t (dd θ t x) (dd θ t x) ≤ 20 := by
    have c2 := P.c2
    have a : 4*t-4*t^2*θ ≤ 4/3 := by
      have := mul_nonneg (sq_nonneg t) P.θ0.le
      nlinarith
    have b : t^2 ≤ 1/9 := by nlinarith
    have dd2 : (dd θ t x)^2 ≤ 4 := by nlinarith
    have c : t^2 * (dd θ t x)^2 ≤ 1/9 * 4 := mul_le_mul b dd2 (sq_nonneg _) (by norm_num)
    have e : (4*t-4*t^2*θ) * (dd θ t x + dd θ t x) ≤ 4/3 * 4 :=
      mul_le_mul a (by linarith) (by linarith) (by norm_num)
    have : 0 ≤ t*θ := mul_nonneg t0 P.θ0.le
    unfold Sl; nlinarith
  have b3 : |d3 θ t x| ≤ 400 * k^5 := by
    have e : d3 θ t x = (24*t^2 * Sl θ t (dd θ t x) (dd θ t x) - 3 * (F2 θ t (dd θ t x))^2)
        * (1/(Sl θ t (dd θ t x) (dd θ t x))^5) := by unfold d3; ring
    rw [e, abs_mul]
    refine mul_le_mul ?_ (inv 5) (abs_nonneg _) (by norm_num)
    have a : 0 ≤ 24*t^2 * Sl θ t (dd θ t x) (dd θ t x) := mul_nonneg (by positivity) (m0.le.trans S)
    have b : 24*t^2 * Sl θ t (dd θ t x) (dd θ t x) ≤ 24*(1/9) * 20 :=
      mul_le_mul (by nlinarith) Sub (m0.le.trans S) (by norm_num)
    have c : (F2 θ t (dd θ t x))^2 ≤ 100 := by
      have := abs_le.1 F2b; nlinarith
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (F2 θ t (dd θ t x))]
  have Dn : ∀ (a : ℝ) (n : ℕ), |a / (1+2*t*dd θ t x)^n| ≤ |a| := by
    intro a n
    rw [abs_div, abs_of_nonneg (by positivity : (0:ℝ) ≤ (1+2*t*dd θ t x)^n)]
    exact div_le_self (abs_nonneg _) (one_le_pow₀ D)
  have le1 : ∀ (c n : ℝ), 0 ≤ c → c ≤ 100000000 → 0 ≤ n → n ≤ k^7 → c * n ≤ Bm m := by
    intro c n hc hc' hn hn'
    rw [Bk]; exact mul_le_mul hc' hn' hn (by norm_num)
  have k3 : k^3 ≤ k^7 := kp 3 (by norm_num)
  have k5 : k^5 ≤ k^7 := kp 5 (by norm_num)
  have k1' : k ≤ k^7 := by simpa using kp 1 (by norm_num)
  have pk : ∀ n : ℕ, 0 ≤ k^n := fun n => pow_nonneg k0 n
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := Dn (4 * dd θ t x) 1
    rw [pow_one] at this
    refine this.trans ?_
    rw [abs_of_nonneg (by linarith)]
    exact le_trans (by linarith) (le1 8 1 (by norm_num) (by norm_num) zero_le_one k7)
  · unfold q1
    rw [abs_mul]
    refine (mul_le_mul (Dn 4 2) b1 (abs_nonneg _) (abs_nonneg _)).trans ?_
    rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
    exact le1 4 k (by norm_num) (by norm_num) k0 k1'
  · unfold q2
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_pow]
    have a := mul_le_mul (Dn (-(16*t)) 3) (pow_le_pow_left₀ (abs_nonneg _) b1 2)
      (pow_nonneg (abs_nonneg _) _) (abs_nonneg _)
    have b := mul_le_mul (Dn 4 2) b2 (abs_nonneg _) (abs_nonneg _)
    have c : |-(16*t)| ≤ 6 := by rw [abs_neg, abs_of_nonneg (by linarith)]; linarith
    rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)] at b
    have a' := a.trans (mul_le_mul_of_nonneg_right c (pk 2))
    have k2 : k^2 ≤ k^3 := pow_le_pow_right₀ k1 (by norm_num)
    exact (add_le_add a' b).trans (le_trans (by linarith [pk 3]) (le1 46 (k^3) (by norm_num) (by norm_num) (pk 3) k3))
  · unfold q3
    refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
    rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_mul (4 / (1 + 2 * t * dd θ t x) ^ 2)]
    have c1 : |96*t^2| ≤ 11 := by rw [abs_of_nonneg (by positivity)]; nlinarith
    have c2 : |48*t| ≤ 16 := by rw [abs_of_nonneg (by positivity)]; linarith
    have a := mul_le_mul ((Dn (96*t^2) 4).trans c1) (pow_le_pow_left₀ (abs_nonneg _) b1 3)
      (pow_nonneg (abs_nonneg _) _) (by norm_num : (0:ℝ) ≤ 11)
    have b := mul_le_mul ((Dn (48*t) 3).trans c2) (mul_le_mul b1 b2 (abs_nonneg _) k0)
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num : (0:ℝ) ≤ 16)
    have c := mul_le_mul (Dn 4 2) b3 (abs_nonneg _) (abs_nonneg _)
    rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)] at c
    have e : k * (10*k^3) = 10*k^4 := by ring
    rw [e] at b
    have k4 : k^4 ≤ k^5 := pow_le_pow_right₀ k1 (by norm_num)
    have k35 : k^3 ≤ k^5 := pow_le_pow_right₀ k1 (by norm_num)
    exact (add_le_add (add_le_add a b) c).trans
      (le_trans (by linarith [pk 5]) (le1 1771 (k^5) (by norm_num) (by norm_num) (pk 5) k5))
  · exact b1.trans (le_trans (by linarith) (le1 1 k zero_le_one (by norm_num) k0 k1'))
  · exact b2.trans (le1 10 (k^3) (by norm_num) (by norm_num) (pk 3) k3)
  · exact b3.trans (le1 400 (k^5) (by norm_num) (by norm_num) (pk 5) k5)

/-! ### Time derivative -/

lemma dd_t_deriv (θ x c e m : ℝ) (hm : 0 < m) (hx : -1 < x) (hx' : x < θ)
    (hP : ∀ t ∈ Icc c e, Par θ t ∧ ∀ y, 0 ≤ y → m ≤ Sl θ t (dd θ t x) y)
    {t : ℝ} (ht : t ∈ Icc c e) :
    HasDerivWithinAt (fun s => dd θ s x)
      (4 * dd θ t x * (θ - dd θ t x) * (1+2*t*dd θ t x) / Sl θ t (dd θ t x) (dd θ t x))
      (Icc c e) t := by
  have P := (hP t ht).1
  set E : ℝ → ℝ → ℝ := fun s d => -4*θ*d + (4-4*(t+s)*θ)*d^2 + 4*(t+s)*d^3 with hE
  have key : ∀ s ∈ Icc c e, (dd θ s x - dd θ t x) * Sl θ t (dd θ t x) (dd θ s x)
      = -((s - t) * E s (dd θ s x)) := by
    intro s hs
    have a := (dd_spec (hP s hs).1 hx hx').2.2
    have b := (dd_spec P hx hx').2.2
    have c := cF_sub θ t (dd θ s x) (dd θ t x)
    rw [Sl_comm] at c
    have d : cF θ s (dd θ s x) - cF θ t (dd θ s x) = (s-t) * E s (dd θ s x) := by
      simp only [hE, cF]; ring
    linear_combination -c - d + a - b
  have bd : ∀ s ∈ Icc c e, |dd θ s x - dd θ t x| ≤ 200 / m * |s - t| := by
    intro s hs
    have Ps := (hP s hs).1
    have d0 := dd_nonneg Ps hx
    have d2 : dd θ s x ≤ 2 := by
      have := (dd_spec Ps hx hx').2.1; linarith [P.θ1]
    have S := (hP t ht).2 (dd θ s x) d0
    have S0 : 0 < Sl θ t (dd θ t x) (dd θ s x) := lt_of_lt_of_le hm S
    have Eb : |E s (dd θ s x)| ≤ 200 := by
      set d := dd θ s x
      have dd2 : d^2 ≤ 4 := by nlinarith
      have dd3 : d^3 ≤ 8 := by
        have := mul_le_mul dd2 d2 d0 (by norm_num : (0:ℝ) ≤ 4)
        nlinarith
      have ts : 0 ≤ t+s := by linarith [P.t0, Ps.t0]
      have ts' : t+s ≤ 1 := by linarith [P.t1, Ps.t1]
      have h1 : |-4*θ*d| ≤ 8 := by
        rw [show -4*θ*d = -(4*θ*d) by ring, abs_neg, abs_of_nonneg (by have := P.θ0; positivity)]
        have := mul_le_mul P.θ1 d2 d0 zero_le_one
        linarith
      have h2 : |(4-4*(t+s)*θ)*d^2| ≤ 16 := by
        have a : (t+s)*θ ≤ 1 := by
          have := mul_le_mul ts' P.θ1 P.θ0.le zero_le_one; linarith
        have b : 0 ≤ (t+s)*θ := mul_nonneg ts P.θ0.le
        rw [abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ 4-4*(t+s)*θ), abs_of_nonneg (sq_nonneg _)]
        have := mul_le_mul (show 4-4*(t+s)*θ ≤ 4 by linarith) dd2 (sq_nonneg _) (by norm_num : (0:ℝ) ≤ 4)
        linarith
      have h3 : |4*(t+s)*d^3| ≤ 32 := by
        rw [abs_of_nonneg (by positivity)]
        have := mul_le_mul ts' dd3 (pow_nonneg d0 3) zero_le_one
        nlinarith
      simp only [hE]
      exact (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans (by linarith))
    have : |dd θ s x - dd θ t x| * Sl θ t (dd θ t x) (dd θ s x) = |s-t| * |E s (dd θ s x)| := by
      rw [← abs_of_pos S0, ← abs_mul, key s hs, abs_neg, abs_mul]
    rw [div_mul_eq_mul_div, le_div_iff₀ hm]
    calc |dd θ s x - dd θ t x| * m
        ≤ |dd θ s x - dd θ t x| * Sl θ t (dd θ t x) (dd θ s x) := mul_le_mul_of_nonneg_left S (abs_nonneg _)
      _ ≤ 200 * |s-t| := by
          rw [this, mul_comm 200]; exact mul_le_mul_of_nonneg_left Eb (abs_nonneg _)
  have cont : ContinuousWithinAt (fun s => dd θ s x) (Icc c e) t := by
    rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      (eventually_nhdsWithin_of_forall fun s hs => bd s hs) ?_
    have : Filter.Tendsto (fun s : ℝ => 200/m * |s-t|) (𝓝 t) (𝓝 (200/m * |t-t|)) :=
      (Continuous.tendsto (by fun_prop) t)
    rw [sub_self, abs_zero, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have S0 : Sl θ t (dd θ t x) (dd θ t x) ≠ 0 :=
    (lt_of_lt_of_le hm ((hP t ht).2 _ (dd_nonneg P hx))).ne'
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have lim : Filter.Tendsto (fun s => -(E s (dd θ s x)) / Sl θ t (dd θ t x) (dd θ s x))
      (𝓝[Icc c e \ {t}] t)
      (𝓝 (-(E t (dd θ t x)) / Sl θ t (dd θ t x) (dd θ t x))) := by
    have c1 : Filter.Tendsto (fun s => dd θ s x) (𝓝[Icc c e \ {t}] t) (𝓝 (dd θ t x)) :=
      cont.mono_left (nhdsWithin_mono _ diff_subset)
    have c2 : Filter.Tendsto (fun s : ℝ => s) (𝓝[Icc c e \ {t}] t) (𝓝 t) :=
      tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id
    refine Filter.Tendsto.div ?_ ?_ S0
    · simp only [hE]
      exact (((c1.const_mul (-4*θ)).add ((((c2.const_add t).const_mul 4).mul_const θ |>.const_sub 4).mul
        (c1.pow 2))).add (((c2.const_add t).const_mul 4).mul (c1.pow 3))).neg
    · unfold Sl
      exact ((((c1.const_add _).const_mul _).const_add _).add
        ((((c1.const_mul _).const_add _).add (c1.pow 2)).const_mul _))
  have val : -(E t (dd θ t x)) / Sl θ t (dd θ t x) (dd θ t x)
      = 4 * dd θ t x * (θ - dd θ t x) * (1+2*t*dd θ t x) / Sl θ t (dd θ t x) (dd θ t x) := by
    congr 1; simp only [hE]; ring
  rw [val] at lim
  refine lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have h := key s hs.1
  have Sy : Sl θ t (dd θ t x) (dd θ s x) ≠ 0 :=
    (lt_of_lt_of_le hm ((hP t ht).2 _ (dd_nonneg (hP s hs.1).1 hx))).ne'
  have st : s - t ≠ 0 := sub_ne_zero.2 hs.2
  rw [slope_def_field, div_eq_div_iff Sy st]
  linear_combination -h

end Lin

/-! ### Part 4 -/
set_option linter.all false
set_option maxHeartbeats 1000000

namespace Lin

open Set Real Finset
open scoped Topology

/-! ## The branch on [0,1] and its samples (section 1.2) -/

noncomputable def Vs (θ t x : ℝ) : ℝ :=
  if x ≤ θ then -2 * dd θ t x else -2 * dd (1-θ) t (1-x) + pf (1-θ) t (1-x)
noncomputable def Ws (θ t x : ℝ) : ℝ :=
  if x ≤ θ then -2 * dd θ t x + pf θ t x else -2 * dd (1-θ) t (1-x)
noncomputable def dVl (θ t x : ℝ) : ℝ := -(x * pf θ t x * (-2 * d1 θ t x))
noncomputable def dWl (θ t x : ℝ) : ℝ := -(x * pf θ t x * (-2 * d1 θ t x + q1 θ t x)) - (pf θ t x)^2/2
noncomputable def dVs (θ t x : ℝ) : ℝ := if x ≤ θ then dVl θ t x else dWl (1-θ) t (1-x)
noncomputable def dWs (θ t x : ℝ) : ℝ := if x ≤ θ then dWl θ t x else dVl (1-θ) t (1-x)

lemma pf_ge (θ t : ℝ) {x : ℝ} (h : θ ≤ x) : pf θ t x = 0 := by
  unfold pf; rw [dd_ge h]; simp

lemma Vs_sym (θ t x : ℝ) : Vs θ t x = Ws (1-θ) t (1-x) := by
  unfold Vs Ws
  rcases lt_trichotomy x θ with h | h | h
  · rw [if_pos h.le, if_neg (by push Not; linarith), sub_sub_cancel, sub_sub_cancel]
  · subst h
    rw [if_pos le_rfl, if_pos le_rfl, dd_ge le_rfl, dd_ge le_rfl, pf_ge _ _ le_rfl]; simp
  · rw [if_neg (by linarith), if_pos (by linarith)]

lemma Ws_sym (θ t x : ℝ) : Ws θ t x = Vs (1-θ) t (1-x) := by
  have := Vs_sym (1-θ) t (1-x)
  rw [sub_sub_cancel, sub_sub_cancel] at this
  exact this.symm

lemma dVs_sym (θ t x : ℝ) : dVs θ t x = dWs (1-θ) t (1-x) := by
  unfold dVs dWs
  rcases lt_trichotomy x θ with h | h | h
  · rw [if_pos h.le, if_neg (by push Not; linarith), sub_sub_cancel, sub_sub_cancel]
  · subst h
    rw [if_pos le_rfl, if_pos le_rfl]
    unfold dVl dWl; simp only [pf_ge _ _ (le_refl _)]; simp
  · rw [if_neg (by linarith), if_pos (by linarith)]

lemma dWs_sym (θ t x : ℝ) : dWs θ t x = dVs (1-θ) t (1-x) := by
  have := dVs_sym (1-θ) t (1-x)
  rw [sub_sub_cancel, sub_sub_cancel] at this
  exact this.symm

/-- the data of the region before the shock -/
structure Pre (θ t0 : ℝ) : Prop where
  θ0 : 0 < θ
  θ1 : θ < 1
  t00 : 0 ≤ t0
  t01 : t0 < 1/4

variable {θ t0 t : ℝ}

lemma Pre.flip (P : Pre θ t0) : Pre (1-θ) t0 :=
  ⟨by linarith [P.θ1], by linarith [P.θ0], P.t00, P.t01⟩

lemma Pre.par (P : Pre θ t0) (ht : t ∈ Icc 0 t0) : Par θ t :=
  ⟨P.θ0, P.θ1.le, ht.1, by linarith [ht.2, P.t01]⟩

lemma Pre.slope (P : Pre θ t0) (ht : t ∈ Icc 0 t0) {d e : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e) :
    1-4*t0 ≤ Sl θ t d e := by
  refine le_trans ?_ (Sl_ge0 (P.par ht) hd he)
  have := mul_le_mul ht.2 P.θ1.le P.θ0.le P.t00
  linarith

lemma Pre.reg (P : Pre θ t0) (ht : t ∈ Icc 0 t0) : Reg θ t (1-4*t0) θ where
  toPar := P.par ht
  m0 := by linarith [P.t01]
  m1 := by linarith [P.t00]
  X := le_rfl
  slope := fun x h1 _ e he => P.slope ht (dd_nonneg (P.par ht) h1) he

/-! ### time derivative -/

lemma VsWs_dt_left (P : Pre θ t0) {x : ℝ} (hx : 0 ≤ x) (hxθ : x ≤ θ) (ht : t ∈ Icc 0 t0) :
    HasDerivWithinAt (fun s => Vs θ s x) (dVs θ t x) (Icc 0 t0) t ∧
    HasDerivWithinAt (fun s => Ws θ s x) (dWs θ t x) (Icc 0 t0) t := by
  simp only [Vs, Ws, dVs, dWs, if_pos hxθ]
  rcases hxθ.lt_or_eq with h | h
  swap
  · subst h
    simp only [dVl, dWl, pf_ge _ _ (le_refl x), dd_ge (le_refl x)]
    simp [hasDerivWithinAt_const]
  have Pt := P.par ht
  have hdd := dd_t_deriv θ x 0 t0 (1-4*t0) (by linarith [P.t01]) (by linarith) h
    (fun s hs => ⟨P.par hs, fun y hy => P.slope hs (dd_nonneg (P.par hs) (by linarith)) hy⟩) ht
  set d := dd θ t x with hd
  have d0 : 0 ≤ d := dd_nonneg Pt (by linarith)
  have S0 : Sl θ t d d ≠ 0 := by
    have := P.slope ht d0 d0; have := P.t01; intro h0; linarith
  have D : 1+2*t*d ≠ 0 := by
    have := mul_nonneg (mul_nonneg zero_le_two Pt.t0) d0; intro h0; linarith
  have xe : x = (θ - d)*(1+2*t*d)^2 := by
    have := (dd_spec Pt (show -1 < x by linarith) h).2.2
    rw [← hd] at this; unfold cF at this; linarith
  set dt := 4 * d * (θ - d) * (1+2*t*d) / Sl θ t d d with hdt
  have hdt' : dt = -(x * pf θ t x * d1 θ t x) := by
    rw [hdt]; unfold pf d1; rw [← hd]
    conv_rhs => rw [xe]
    field_simp
  have hV : HasDerivWithinAt (fun s => -2 * dd θ s x) (-2 * dt) (Icc 0 t0) t := hdd.const_mul (-2)
  have hp : HasDerivWithinAt (fun s => pf θ s x)
      (4/(1+2*t*d)^2 * dt - (pf θ t x)^2/2) (Icc 0 t0) t := by
    have hs : HasDerivWithinAt (fun s : ℝ => 2*s) 2 (Icc 0 t0) t := by
      simpa using (hasDerivWithinAt_id t (Icc 0 t0)).const_mul 2
    have := (hdd.const_mul 4).div ((hs.mul hdd).const_add 1) (by simpa [← hd] using D)
    refine this.congr_deriv ?_
    simp only [Pi.mul_apply, ← hd, ← hdt]
    unfold pf; rw [← hd]; field_simp; ring
  constructor
  · refine hV.congr_deriv ?_
    unfold dVl; rw [hdt']; ring
  · refine (hV.add hp).congr_deriv ?_
    unfold dWl q1; rw [← hd, hdt']; ring

lemma VsWs_dt (P : Pre θ t0) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (ht : t ∈ Icc 0 t0) :
    HasDerivWithinAt (fun s => Vs θ s x) (dVs θ t x) (Icc 0 t0) t ∧
    HasDerivWithinAt (fun s => Ws θ s x) (dWs θ t x) (Icc 0 t0) t := by
  rcases le_total x θ with h | h
  · exact VsWs_dt_left P hx h ht
  · have := VsWs_dt_left P.flip (x := 1-x) (by linarith) (by linarith) ht
    have e1 : (fun s => Vs θ s x) = fun s => Ws (1-θ) s (1-x) := by funext s; exact Vs_sym _ _ _
    have e2 : (fun s => Ws θ s x) = fun s => Vs (1-θ) s (1-x) := by funext s; exact Ws_sym _ _ _
    rw [e1, e2, dVs_sym θ t x, dWs_sym θ t x]
    exact ⟨this.2, this.1⟩

/-! ### sizes and Lipschitz bounds -/

lemma dd_unit (P : Pre θ t0) (ht : t ∈ Icc 0 t0) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ dd θ t x ∧ dd θ t x ≤ 1 :=
  ⟨dd_nonneg (P.par ht) (by linarith), (dd_le (P.par ht) hx).trans P.θ1.le⟩

lemma pf_bounds (P : Par θ t) {x : ℝ} (hx : -1 < x) : 0 ≤ pf θ t x ∧ pf θ t x ≤ 4 * dd θ t x := by
  have d0 := dd_nonneg P hx
  have D := den_ge P hx
  unfold pf
  exact ⟨div_nonneg (by linarith) (by linarith), div_le_self (by linarith) D⟩

lemma VsWs_abs_left (P : Pre θ t0) (ht : t ∈ Icc 0 t0) {x : ℝ} (hx : 0 ≤ x) (h : x ≤ θ) :
    |Vs θ t x| ≤ 2 * dd θ t x ∧ |Ws θ t x| ≤ 2 * dd θ t x := by
  have d := dd_unit P ht hx
  have p := pf_bounds (P.par ht) (show -1 < x by linarith)
  simp only [Vs, Ws, if_pos h]
  constructor <;> rw [abs_le] <;> constructor <;> linarith [d.1, p.1, p.2]

lemma VsWs_abs (P : Pre θ t0) (ht : t ∈ Icc 0 t0) {x : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1) :
    |Vs θ t x| ≤ 2 ∧ |Ws θ t x| ≤ 2 := by
  rcases le_total x θ with h | h
  · have a := VsWs_abs_left P ht hx h
    have d := dd_unit P ht hx
    exact ⟨a.1.trans (by linarith), a.2.trans (by linarith)⟩
  · have a := VsWs_abs_left P.flip ht (x := 1-x) (by linarith) (by linarith)
    have d := dd_unit P.flip ht (x := 1-x) (by linarith)
    rw [Vs_sym θ t x, Ws_sym θ t x]
    exact ⟨a.2.trans (by linarith), a.1.trans (by linarith)⟩

lemma lip_left (P : Pre θ t0) (ht : t ∈ Icc 0 t0) {x y : ℝ} (hx : 0 ≤ x) (hxθ : x ≤ θ)
    (hy : 0 ≤ y) (hyθ : y ≤ θ) :
    |Vs θ t x - Vs θ t y| ≤ 6/(1-4*t0) * |x-y| ∧ |Ws θ t x - Ws θ t y| ≤ 6/(1-4*t0) * |x-y| := by
  have m0 : 0 < 1-4*t0 := by linarith [P.t01]
  have dx := dd_nonneg (P.par ht) (show -1 < x by linarith)
  have dy := dd_nonneg (P.par ht) (show -1 < y by linarith)
  have L := dd_lip (P.par ht) m0 (by linarith) hxθ (by linarith) hyθ (P.slope ht dx dy)
  have pL : |pf θ t x - pf θ t y| ≤ 4 * |dd θ t x - dd θ t y| := by
    have Dx := den_ge (P.par ht) (show -1 < x by linarith)
    have Dy := den_ge (P.par ht) (show -1 < y by linarith)
    have e : pf θ t x - pf θ t y
        = 4 * (dd θ t x - dd θ t y) / ((1+2*t*dd θ t x) * (1+2*t*dd θ t y)) := by
      unfold pf; rw [div_sub_div _ _ (by linarith) (by linarith)]; congr 1; ring
    rw [e, abs_div, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4),
      abs_of_nonneg (show 0 ≤ (1+2*t*dd θ t x) * (1+2*t*dd θ t y) by
        exact mul_nonneg (by linarith) (by linarith))]
    exact div_le_self (mul_nonneg (by norm_num) (abs_nonneg _)) (one_le_mul_of_one_le_of_one_le Dx Dy)
  have e : 6/(1-4*t0) * |x-y| = 6 * (|x-y|/(1-4*t0)) := by ring
  have A0 : 0 ≤ |x-y|/(1-4*t0) := div_nonneg (abs_nonneg _) m0.le
  have V : |(-2 * dd θ t x) - (-2 * dd θ t y)| = 2 * |dd θ t x - dd θ t y| := by
    rw [show -2 * dd θ t x - -2 * dd θ t y = -2 * (dd θ t x - dd θ t y) by ring, abs_mul]
    norm_num
  simp only [Vs, Ws, if_pos hxθ, if_pos hyθ]
  rw [e]
  constructor
  · rw [V]; linarith
  · rw [show -2 * dd θ t x + pf θ t x - (-2 * dd θ t y + pf θ t y)
        = (-2 * dd θ t x - -2 * dd θ t y) + (pf θ t x - pf θ t y) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [V]; linarith

lemma lip_VsWs (P : Pre θ t0) (ht : t ∈ Icc 0 t0) {x y : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    |Vs θ t x - Vs θ t y| ≤ 6/(1-4*t0) * |x-y| ∧ |Ws θ t x - Ws θ t y| ≤ 6/(1-4*t0) * |x-y| := by
  have key : ∀ x y : ℝ, 0 ≤ x → y ≤ 1 → x ≤ y →
      |Vs θ t x - Vs θ t y| ≤ 6/(1-4*t0) * |x-y| ∧ |Ws θ t x - Ws θ t y| ≤ 6/(1-4*t0) * |x-y| := by
    intro x y hx hy1 hxy
    have right : ∀ x y : ℝ, θ ≤ x → x ≤ 1 → θ ≤ y → y ≤ 1 →
        |Vs θ t x - Vs θ t y| ≤ 6/(1-4*t0) * |x-y| ∧ |Ws θ t x - Ws θ t y| ≤ 6/(1-4*t0) * |x-y| := by
      intro x y a b c d
      have h := lip_left P.flip ht (x := 1-x) (y := 1-y) (by linarith) (by linarith) (by linarith)
        (by linarith)
      have e : |(1-x) - (1-y)| = |x-y| := by rw [← abs_neg]; congr 1; ring
      rw [e] at h
      rw [Vs_sym θ t x, Vs_sym θ t y, Ws_sym θ t x, Ws_sym θ t y]
      exact ⟨h.2, h.1⟩
    rcases le_total y θ with h | h
    · exact lip_left P ht hx (hxy.trans h) (by linarith) h
    rcases le_total θ x with h' | h'
    · exact right x y h' (hxy.trans hy1) h hy1
    have l := lip_left P ht hx h' P.θ0.le le_rfl
    have r := right θ y le_rfl P.θ1.le h hy1
    have e : |x-y| = |x-θ| + |θ-y| := by
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      ring
    rw [e, mul_add]
    exact ⟨(abs_sub_le _ (Vs θ t θ) _).trans (add_le_add l.1 r.1),
      (abs_sub_le _ (Ws θ t θ) _).trans (add_le_add l.2 r.2)⟩
  rcases le_total x y with h | h
  · exact key x y hx hy1 h
  · have := key y x hy hx1 h
    rw [abs_sub_comm (Vs θ t x), abs_sub_comm (Ws θ t x), abs_sub_comm x]
    exact this

/-- the branch difference Z* -/
lemma Zs_left (P : Pre θ t0) (ht : t ∈ Icc 0 t0) {x : ℝ} (hx : 0 ≤ x) (h : x ≤ θ) :
    (θ - x)/20 ≤ Ws θ t x - Vs θ t x := by
  have Pt := P.par ht
  have e : Ws θ t x - Vs θ t x = pf θ t x := by simp only [Vs, Ws, if_pos h]; ring
  rw [e]
  have d := dd_unit P ht hx
  set k := dd θ t x with hk
  have D := den_ge Pt (show -1 < x by linarith)
  rw [← hk] at D
  have tk : t * k ≤ 1/4 := by
    have := mul_le_mul (ht.2.trans P.t01.le) d.2 d.1 (by norm_num : (0:ℝ) ≤ 1/4)
    linarith
  have ge : k ≤ pf θ t x := by
    unfold pf; rw [← hk, le_div_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left tk d.1]
  refine le_trans ?_ ge
  have h1 := cF_sub θ t k 0
  rw [cF_zero, sub_zero, sub_zero] at h1
  have h2 := dd_eq Pt (show -1 < x by linarith) h
  rw [← hk] at h2
  have S : Sl θ t k 0 ≤ 20 := by
    have c2 := Pt.c2
    have t4 : t ≤ 1/4 := ht.2.trans P.t01.le
    have a : 4*t-4*t^2*θ ≤ 1 := by
      have := mul_nonneg (sq_nonneg t) P.θ0.le
      linarith
    have b : t^2 ≤ 1/16 := by nlinarith [Pt.t0]
    have k2 : k^2 ≤ 1 := by nlinarith [d.1, d.2]
    have c : t^2 * k^2 ≤ 1/16 * 1 := mul_le_mul b k2 (sq_nonneg _) (by norm_num)
    have e : (4*t-4*t^2*θ) * (k+0) ≤ 1 * 1 := mul_le_mul a (by linarith [d.2]) (by linarith [d.1]) zero_le_one
    have : 0 ≤ t*θ := mul_nonneg Pt.t0 P.θ0.le
    unfold Sl; nlinarith
  have := mul_le_mul_of_nonneg_left S d.1
  linarith [h2 ▸ h1]

lemma Zs_right (P : Pre θ t0) (ht : t ∈ Icc 0 t0) {x : ℝ} (hx : x ≤ 1) (h : θ ≤ x) :
    Ws θ t x - Vs θ t x ≤ -((x - θ)/20) := by
  have := Zs_left P.flip ht (x := 1-x) (by linarith) (by linarith)
  rw [Vs_sym θ, Ws_sym θ]
  linarith

lemma Zs_abs (P : Pre θ t0) (ht : t ∈ Icc 0 t0) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    |x - θ|/20 ≤ |Ws θ t x - Vs θ t x| := by
  rcases le_total x θ with h | h
  · have a := Zs_left P ht h0 h
    rw [abs_of_nonpos (by linarith : x-θ ≤ 0), abs_of_nonneg (by linarith : 0 ≤ Ws θ t x - Vs θ t x)]
    linarith
  · have a := Zs_right P ht h1 h
    rw [abs_of_nonneg (by linarith : 0 ≤ x-θ), abs_of_nonpos (by linarith : Ws θ t x - Vs θ t x ≤ 0)]
    linarith

/-! ### Taylor estimates -/

lemma mvt_bound {a b C : ℝ} {g g' : ℝ → ℝ} (hg : ∀ y ∈ Icc a b, HasDerivAt g (g' y) y)
    (h : ∀ y ∈ Icc a b, |g' y| ≤ C) {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |g x - g y| ≤ C * |x-y| := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (f' := g') (s := Icc a b)
    (fun v hv => (hg v hv).hasDerivWithinAt) (C := C) (fun v hv => by rw [Real.norm_eq_abs]; exact h v hv)
    (convex_Icc a b) hy hx
  rwa [Real.norm_eq_abs, Real.norm_eq_abs] at this

lemma quot_bound {lo hi B δ x : ℝ} {f f1 f2 : ℝ → ℝ} (hf : ∀ y ∈ Ioo lo hi, HasDerivAt f (f1 y) y)
    (hf1 : ∀ y ∈ Ioo lo hi, HasDerivAt f1 (f2 y) y) (b2 : ∀ y ∈ Ioo lo hi, |f2 y| ≤ B)
    (hδ : 0 < δ) (h1 : lo < x - δ) (h2 : x < hi) : |(f x - f (x-δ))/δ - f1 x| ≤ B * δ := by
  have sub : Icc (x-δ) x ⊆ Ioo lo hi := fun y hy => ⟨h1.trans_le hy.1, hy.2.trans_lt h2⟩
  have xm : x ∈ Icc (x-δ) x := right_mem_Icc.2 (by linarith)
  have B0 : 0 ≤ B := (abs_nonneg _).trans (b2 x (sub xm))
  have a : ∀ y ∈ Icc (x-δ) x, |f1 y - f1 x| ≤ B * δ := by
    intro y hy
    refine (mvt_bound (fun z hz => hf1 z (sub hz)) (fun z hz => b2 z (sub hz)) hy xm).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ B0
    rw [abs_of_nonpos (by linarith [hy.2])]; linarith [hy.1]
  have := mvt_bound (g := fun y => f y - y * f1 x) (g' := fun y => f1 y - f1 x) (a := x-δ) (b := x)
    (C := B*δ) (fun y hy => by
      have := (hf y (sub hy)).sub ((hasDerivAt_id y).mul_const (f1 x))
      simpa only [id_eq, one_mul, Pi.sub_def] using this) a xm (left_mem_Icc.2 (by linarith))
  have e : f x - x * f1 x - (f (x-δ) - (x-δ) * f1 x) = (f x - f (x-δ)) - δ * f1 x := by ring
  have e2 : |x - (x-δ)| = δ := by rw [sub_sub_cancel, abs_of_pos hδ]
  rw [e, e2] at this
  have e3 : (f x - f (x-δ))/δ - f1 x = ((f x - f (x-δ)) - δ * f1 x)/δ := by field_simp
  rw [e3, abs_div, abs_of_pos hδ, div_le_iff₀ hδ]
  exact this

/-- the upwind residual and its difference -/
lemma residual_taylor {hi B δ σ : ℝ} {f f1 f2 f3 p p1 p2 : ℝ → ℝ}
    (hf : ∀ y ∈ Ioo (-1) hi, HasDerivAt f (f1 y) y) (hf1 : ∀ y ∈ Ioo (-1) hi, HasDerivAt f1 (f2 y) y)
    (hf2 : ∀ y ∈ Ioo (-1) hi, HasDerivAt f2 (f3 y) y) (hp : ∀ y ∈ Ioo (-1) hi, HasDerivAt p (p1 y) y)
    (hp1 : ∀ y ∈ Ioo (-1) hi, HasDerivAt p1 (p2 y) y)
    (bd : ∀ y ∈ Ioo (-1) hi, |f1 y| ≤ B ∧ |f2 y| ≤ B ∧ |f3 y| ≤ B ∧ |p y| ≤ B ∧ |p1 y| ≤ B ∧ |p2 y| ≤ B)
    (hδ : 0 < δ) (hδ4 : δ ≤ 1/4) (hσ : σ = 0 ∨ σ = δ) (h2 : hi ≤ 1) (hhi : 0 ≤ hi)
    (R : ℝ → ℝ) (hR : ∀ x, R x = x * (p (x-σ) * ((f x - f (x-δ))/δ) - p x * f1 x)) :
    (∀ x, 0 ≤ x → x < hi → |R x| ≤ 2*B^2*δ) ∧
    (∀ x, 0 ≤ x → x + δ < hi → |R (x+δ) - R x| ≤ 6*B^2*δ^2) := by
  have σ0 : 0 ≤ σ := by rcases hσ with h | h <;> rw [h]; exact hδ.le
  have σ1 : σ ≤ δ := by rcases hσ with h | h <;> rw [h]; exact hδ.le
  have mem : ∀ x, 0 ≤ x → x < hi → x ∈ Ioo (-1) hi ∧ (x-δ) ∈ Ioo (-1) hi ∧ (x-σ) ∈ Ioo (-1) hi :=
    fun x h0 h1 => ⟨⟨by linarith, h1⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have parts : ∀ x, 0 ≤ x → x < hi → |(f x - f (x-δ))/δ| ≤ B ∧ |p (x-σ) - p x| ≤ B*δ
      ∧ |p1 (x-σ) - p1 x| ≤ B*δ ∧ |(f x - f (x-δ))/δ - f1 x| ≤ B*δ
      ∧ |(f1 x - f1 (x-δ))/δ - f2 x| ≤ B*δ ∧ |(f1 x - f1 (x-δ))/δ| ≤ B := by
    intro x h0 h1
    obtain ⟨m1, m2, m3⟩ := mem x h0 h1
    have B0 : 0 ≤ B := (abs_nonneg _).trans (bd x m1).1
    have lip : ∀ (g g' : ℝ → ℝ), (∀ y ∈ Ioo (-1) hi, HasDerivAt g (g' y) y) →
        (∀ y ∈ Ioo (-1) hi, |g' y| ≤ B) → ∀ a ∈ Ioo (-1) hi, |g a - g x| ≤ B * |a - x| := by
      intro g g' hg hb a ha
      have sub : Icc (min a x) (max a x) ⊆ Ioo (-1) hi := fun y hy =>
        ⟨lt_of_lt_of_le (lt_min ha.1 m1.1) hy.1, lt_of_le_of_lt hy.2 (max_lt ha.2 m1.2)⟩
      exact mvt_bound (fun z hz => hg z (sub hz)) (fun z hz => hb z (sub hz))
        ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
    have q : ∀ (g g' : ℝ → ℝ), (∀ y ∈ Ioo (-1) hi, HasDerivAt g (g' y) y) →
        (∀ y ∈ Ioo (-1) hi, |g' y| ≤ B) → |(g x - g (x-δ))/δ| ≤ B := by
      intro g g' hg hb
      have := lip g g' hg hb (x-δ) m2
      rw [show x - δ - x = -δ by ring, abs_neg, abs_of_pos hδ, abs_sub_comm] at this
      rw [abs_div, abs_of_pos hδ, div_le_iff₀ hδ]; exact this
    have sh : ∀ (g g' : ℝ → ℝ), (∀ y ∈ Ioo (-1) hi, HasDerivAt g (g' y) y) →
        (∀ y ∈ Ioo (-1) hi, |g' y| ≤ B) → |g (x-σ) - g x| ≤ B*δ := by
      intro g g' hg hb
      refine (lip g g' hg hb _ m3).trans (mul_le_mul_of_nonneg_left ?_ B0)
      rw [show x - σ - x = -σ by ring, abs_neg, abs_of_nonneg σ0]; exact σ1
    refine ⟨q f f1 hf (fun y hy => (bd y hy).1), sh p p1 hp (fun y hy => (bd y hy).2.2.2.2.1),
      sh p1 p2 hp1 (fun y hy => (bd y hy).2.2.2.2.2), ?_, ?_, q f1 f2 hf1 (fun y hy => (bd y hy).2.1)⟩
    · exact quot_bound hf hf1 (fun y hy => (bd y hy).2.1) hδ m2.1 h1
    · exact quot_bound hf1 hf2 (fun y hy => (bd y hy).2.2.1) hδ m2.1 h1
  constructor
  · intro x h0 h1
    obtain ⟨a, b, -, d, -, -⟩ := parts x h0 h1
    obtain ⟨m1, -, -⟩ := mem x h0 h1
    have B0 : 0 ≤ B := (abs_nonneg _).trans (bd x m1).1
    have x1 : |x| ≤ 1 := by rw [abs_of_nonneg h0]; linarith
    have e : p (x-σ) * ((f x - f (x-δ))/δ) - p x * f1 x
        = (p (x-σ) - p x) * ((f x - f (x-δ))/δ) + p x * ((f x - f (x-δ))/δ - f1 x) := by ring
    rw [hR, e, abs_mul]
    refine le_trans (mul_le_of_le_one_left (abs_nonneg _) x1) ?_
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have u := mul_le_mul b a (abs_nonneg _) (mul_nonneg B0 hδ.le)
    have v := mul_le_mul (bd x m1).2.2.2.1 d (abs_nonneg _) B0
    linarith
  · intro x h0 h1
    have B0 : 0 ≤ B := (abs_nonneg _).trans (bd x (mem x h0 (by linarith)).1).1
    set R' : ℝ → ℝ := fun y => (p (y-σ) * ((f y - f (y-δ))/δ) - p y * f1 y)
      + y * (p1 (y-σ) * ((f y - f (y-δ))/δ) + p (y-σ) * ((f1 y - f1 (y-δ))/δ)
          - (p1 y * f1 y + p y * f2 y)) with hR'
    have der : ∀ y ∈ Icc x (x+δ), HasDerivAt R (R' y) y := by
      intro y hy
      obtain ⟨m1, m2, m3⟩ := mem y (h0.trans hy.1) (hy.2.trans_lt h1)
      have a := (hp _ m3).comp_sub_const y σ
      have b := ((hf _ m1).sub ((hf _ m2).comp_sub_const y δ)).div_const δ
      have c := (hp _ m1).mul (hf1 _ m1)
      have := (hasDerivAt_id y).mul ((a.mul b).sub c)
      have eR : R = fun x => x * (p (x-σ) * ((f x - f (x-δ))/δ) - p x * f1 x) := funext hR
      rw [eR]
      refine this.congr_deriv ?_
      simp only [hR', Pi.mul_apply, Pi.sub_apply, id_eq]; ring
    have bnd : ∀ y ∈ Icc x (x+δ), |R' y| ≤ 6*B^2*δ := by
      intro y hy
      have y0 := h0.trans hy.1
      have y1 := hy.2.trans_lt h1
      obtain ⟨a, b, c, d, e, g⟩ := parts y y0 y1
      obtain ⟨m1, m2, m3⟩ := mem y y0 y1
      obtain ⟨-, -, -, bp, bp1, -⟩ := bd y m1
      have x1 : |y| ≤ 1 := by rw [abs_of_nonneg y0]; linarith
      have e1 : p (y-σ) * ((f y - f (y-δ))/δ) - p y * f1 y
          = (p (y-σ) - p y) * ((f y - f (y-δ))/δ) + p y * ((f y - f (y-δ))/δ - f1 y) := by ring
      have e2 : p1 (y-σ) * ((f y - f (y-δ))/δ) + p (y-σ) * ((f1 y - f1 (y-δ))/δ)
            - (p1 y * f1 y + p y * f2 y)
          = (p1 (y-σ) - p1 y) * ((f y - f (y-δ))/δ) + p1 y * ((f y - f (y-δ))/δ - f1 y)
            + (p (y-σ) - p y) * ((f1 y - f1 (y-δ))/δ) + p y * ((f1 y - f1 (y-δ))/δ - f2 y) := by ring
      have Bd := mul_nonneg B0 hδ.le
      have t : ∀ u v U V : ℝ, |u| ≤ U → |v| ≤ V → 0 ≤ U → |u*v| ≤ U*V := fun u v U V h1 h2 h3 => by
        rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) h3
      have A : |p (y-σ) * ((f y - f (y-δ))/δ) - p y * f1 y| ≤ 2*B^2*δ := by
        rw [e1]
        refine (abs_add_le _ _).trans ?_
        linarith [t _ _ _ _ b a Bd, t _ _ _ _ bp d B0]
      have C : |p1 (y-σ) * ((f y - f (y-δ))/δ) + p (y-σ) * ((f1 y - f1 (y-δ))/δ)
            - (p1 y * f1 y + p y * f2 y)| ≤ 4*B^2*δ := by
        rw [e2]
        refine (abs_add_le _ _).trans (le_trans (add_le_add (abs_add_le _ _) le_rfl) ?_)
        refine le_trans (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl) ?_
        linarith [t _ _ _ _ c a Bd, t _ _ _ _ bp1 d B0, t _ _ _ _ b g Bd, t _ _ _ _ bp e B0]
      simp only [hR']
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul y]
      have := le_trans (mul_le_of_le_one_left (abs_nonneg _) x1) C
      linarith
    have := mvt_bound der bnd (x := x+δ) (y := x) (right_mem_Icc.2 (by linarith))
      (left_mem_Icc.2 (by linarith))
    rw [add_sub_cancel_left, abs_of_pos hδ] at this
    exact this.trans (le_of_eq (by ring))

/-! ### the samples and their residual -/

noncomputable def vs (M : ℕ) (θ t : ℝ) (i : ℕ) : ℝ := Vs θ t (i/M)
noncomputable def ws (M : ℕ) (θ t : ℝ) (i : ℕ) : ℝ := Ws θ t (i/M)
noncomputable def rhoV (M : ℕ) (θ t : ℝ) (i : ℕ) : ℝ := dVs θ t (i/M) - FV M (vs M θ t) (ws M θ t) i
noncomputable def rhoW (M : ℕ) (θ t : ℝ) (i : ℕ) : ℝ := dWs θ t (i/M) - FW M (vs M θ t) (ws M θ t) i

lemma FV_flip (M : ℕ) (v w v' w' : ℕ → ℝ) (i : ℕ) (hi : i ≤ M)
    (hv : ∀ j ≤ M, v' j = w (M-j)) (hw : ∀ j ≤ M, w' j = v (M-j)) :
    FV M v' w' i = FW M v w (M-i) := by
  have c : ((M-i : ℕ):ℝ) = (M:ℝ) - i := by rw [Nat.cast_sub hi]
  have e1 : v' i = w (M-i) := hv i hi
  have e2 : w' i = v (M-i) := hw i hi
  unfold FV FW
  rw [c, e1, e2, show (M:ℝ) - ((M:ℝ) - i) = i by ring]
  have A : (i:ℝ) * pos (w' (i-1) - v' (i-1)) * (v' (i-1) - w (M-i))
      = (i:ℝ) * pos (v (M-i+1) - w (M-i+1)) * (w (M-i+1) - w (M-i)) := by
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h; simp
    · rw [hv (i-1) (by omega), hw (i-1) (by omega), show M - (i-1) = M-i+1 by omega]
  have B : ((M:ℝ)-i) * pos (w (M-i) - v (M-i)) * (v' (i+1) - w (M-i))
      = ((M:ℝ)-i) * pos (w (M-i) - v (M-i)) * (w (M-i-1) - w (M-i)) := by
    rcases hi.lt_or_eq with h | h
    · rw [hv (i+1) (by omega), show M - (i+1) = M-i-1 by omega]
    · subst h; simp
  rw [A, B]; ring

lemma samples_flip (M : ℕ) (hM : 0 < M) (θ t : ℝ) (j : ℕ) (hj : j ≤ M) :
    vs M θ t j = ws M (1-θ) t (M-j) ∧ ws M θ t j = vs M (1-θ) t (M-j) := by
  have e : ((M-j : ℕ):ℝ)/M = 1 - (j:ℝ)/M := by
    have : (M:ℝ) ≠ 0 := by positivity
    rw [Nat.cast_sub hj]; field_simp
  unfold vs ws
  rw [e]
  exact ⟨Vs_sym _ _ _, Ws_sym _ _ _⟩

lemma rho_flip (M : ℕ) (hM : 0 < M) (θ t : ℝ) (j : ℕ) (hj : j ≤ M) :
    rhoV M θ t j = rhoW M (1-θ) t (M-j) := by
  have e : ((M-j : ℕ):ℝ)/M = 1 - (j:ℝ)/M := by
    have : (M:ℝ) ≠ 0 := by positivity
    rw [Nat.cast_sub hj]; field_simp
  unfold rhoV rhoW
  rw [e, dVs_sym, FV_flip M (vs M (1-θ) t) (ws M (1-θ) t) (vs M θ t) (ws M θ t) j hj
    (fun k hk => (samples_flip M hM θ t k hk).1) (fun k hk => (samples_flip M hM θ t k hk).2)]

lemma rho_flip' (M : ℕ) (hM : 0 < M) (θ t : ℝ) (j : ℕ) (hj : j ≤ M) :
    rhoW M θ t j = rhoV M (1-θ) t (M-j) := by
  have := rho_flip M hM (1-θ) t (M-j) (by omega)
  rw [sub_sub_cancel, Nat.sub_sub_self hj] at this
  exact this.symm

/-- residual on the sites left of theta -/
lemma resid_left (θ t0 : ℝ) (P : Pre θ t0) : ∃ C, 0 ≤ C ∧ ∀ M : ℕ, 8 ≤ M → ∀ t ∈ Icc 0 t0,
    (∀ i ≤ M, (i:ℝ)/M ≤ θ → |rhoV M θ t i| ≤ C/M ∧ |rhoW M θ t i| ≤ C/M) ∧
    (∀ i : ℕ, i+1 ≤ M → (i:ℝ)/M + 3/M ≤ θ →
      |rhoV M θ t (i+1) - rhoV M θ t i| ≤ C/(M:ℝ)^2 ∧ |rhoW M θ t (i+1) - rhoW M θ t i| ≤ C/(M:ℝ)^2) := by
  set m := 1-4*t0 with hm
  have m0 : 0 < m := by rw [hm]; linarith [P.t01]
  set B := 3 * Bm m with hB
  set L := 6/m with hL
  have Bm0 : 0 ≤ Bm m := by unfold Bm; positivity
  have B0 : 0 ≤ B := by rw [hB]; linarith
  have L0 : 0 ≤ L := by rw [hL]; positivity
  set C1 := 6*B^2 with hC1
  set C2 := 2 * (3*L) * (6*(2*L)) + 2*(3*L)*(4*L) + 8 * (3*L)^2 with hC2
  have C10 : 0 ≤ C1 := by rw [hC1]; positivity
  have C20 : 0 ≤ C2 := by rw [hC2]; positivity
  refine ⟨C1 + 100 * (C2 + B^2 + L^2 * 1000), by positivity, fun M hM t ht => ?_⟩
  have Mr : (8:ℝ) ≤ M := by exact_mod_cast hM
  have M0 : (0:ℝ) < M := by linarith
  set δ : ℝ := 1/M with hδ
  have δ0 : 0 < δ := by rw [hδ]; positivity
  have δ4 : δ ≤ 1/4 := by rw [hδ, div_le_div_iff₀ M0 (by norm_num)]; linarith
  have Pt := P.par ht
  have reg := P.reg ht
  have bb : ∀ y ∈ Ioo (-1) θ, |-2 * d1 θ t y| ≤ B ∧ |-2 * d2 θ t y| ≤ B ∧ |-2 * d3 θ t y| ≤ B
      ∧ |-2 * d1 θ t y + q1 θ t y| ≤ B ∧ |-2 * d2 θ t y + q2 θ t y| ≤ B
      ∧ |-2 * d3 θ t y + q3 θ t y| ≤ B ∧ |pf θ t y| ≤ B ∧ |q1 θ t y| ≤ B ∧ |q2 θ t y| ≤ B := by
    intro y hy
    obtain ⟨a, b, c, d, e, f, g⟩ := branch_bounds reg hy.1 hy.2
    have two : ∀ z : ℝ, |z| ≤ Bm m → |-2*z| ≤ 2 * Bm m := fun z hz => by
      rw [abs_mul]; norm_num; linarith
    have sm : ∀ u v : ℝ, |u| ≤ Bm m → |v| ≤ Bm m → |-2*u + v| ≤ B := fun u v hu hv =>
      (abs_add_le _ _).trans (by rw [hB]; linarith [two u hu])
    refine ⟨(two _ e).trans (by rw [hB]; linarith), (two _ f).trans (by rw [hB]; linarith),
      (two _ g).trans (by rw [hB]; linarith), sm _ _ e b, sm _ _ f c, sm _ _ g d,
      a.trans (by rw [hB]; linarith), b.trans (by rw [hB]; linarith), c.trans (by rw [hB]; linarith)⟩
  have nhd : ∀ y ∈ Ioo (-1) θ, -1 < y ∧ y < θ := fun y hy => hy
  -- the two Taylor statements
  have TV := residual_taylor (hi := θ) (B := B) (δ := δ) (σ := δ)
    (f := fun y => -2 * dd θ t y) (f1 := fun y => -2 * d1 θ t y) (f2 := fun y => -2 * d2 θ t y)
    (f3 := fun y => -2 * d3 θ t y) (p := pf θ t) (p1 := q1 θ t) (p2 := q2 θ t)
    (fun y hy => (dd_deriv reg hy.1 hy.2).const_mul _) (fun y hy => (d1_deriv reg hy.1 hy.2).const_mul _)
    (fun y hy => (d2_deriv reg hy.1 hy.2).const_mul _) (fun y hy => pf_deriv reg hy.1 hy.2)
    (fun y hy => q1_deriv reg hy.1 hy.2)
    (fun y hy => by
      obtain ⟨a, b, c, -, -, -, g, h, i⟩ := bb y hy
      exact ⟨a, b, c, g, h, i⟩) δ0 δ4 (Or.inr rfl) P.θ1.le P.θ0.le
    (fun x => x * (pf θ t (x-δ) * ((-2 * dd θ t x - -2 * dd θ t (x-δ))/δ) - pf θ t x * (-2 * d1 θ t x)))
    (fun _ => rfl)
  have TW := residual_taylor (hi := θ) (B := B) (δ := δ) (σ := 0)
    (f := fun y => -2 * dd θ t y + pf θ t y) (f1 := fun y => -2 * d1 θ t y + q1 θ t y)
    (f2 := fun y => -2 * d2 θ t y + q2 θ t y) (f3 := fun y => -2 * d3 θ t y + q3 θ t y)
    (p := pf θ t) (p1 := q1 θ t) (p2 := q2 θ t)
    (fun y hy => ((dd_deriv reg hy.1 hy.2).const_mul _).add (pf_deriv reg hy.1 hy.2))
    (fun y hy => ((d1_deriv reg hy.1 hy.2).const_mul _).add (q1_deriv reg hy.1 hy.2))
    (fun y hy => ((d2_deriv reg hy.1 hy.2).const_mul _).add (q2_deriv reg hy.1 hy.2))
    (fun y hy => pf_deriv reg hy.1 hy.2) (fun y hy => q1_deriv reg hy.1 hy.2)
    (fun y hy => by
      obtain ⟨-, -, -, a, b, c, g, h, i⟩ := bb y hy
      exact ⟨a, b, c, g, h, i⟩) δ0 δ4 (Or.inl rfl) P.θ1.le P.θ0.le
    (fun x => x * (pf θ t (x-0) * (((-2 * dd θ t x + pf θ t x) - (-2 * dd θ t (x-δ) + pf θ t (x-δ)))/δ)
      - pf θ t x * (-2 * d1 θ t x + q1 θ t x))) (fun _ => rfl)
  have xi : ∀ i : ℕ, ((i-1 : ℕ):ℝ)/M = (i:ℝ)/M - δ ∨ i = 0 := by
    intro i
    rcases Nat.eq_zero_or_pos i with h | h
    · exact Or.inr h
    · left; rw [hδ, Nat.cast_sub h]; push_cast; ring
  have xs : ∀ i : ℕ, ((i+1 : ℕ):ℝ)/M = (i:ℝ)/M + δ := by
    intro i; rw [hδ]; push_cast; ring
  -- formula for the residual on sites well left of theta
  have form : ∀ i : ℕ, (i:ℝ)/M < θ → (i:ℝ)/M + δ ≤ θ →
      rhoV M θ t i = (fun x => x * (pf θ t (x-δ) * ((-2 * dd θ t x - -2 * dd θ t (x-δ))/δ)
          - pf θ t x * (-2 * d1 θ t x))) ((i:ℝ)/M) ∧
      rhoW M θ t i = (fun x => x * (pf θ t (x-0) * (((-2 * dd θ t x + pf θ t x)
          - (-2 * dd θ t (x-δ) + pf θ t (x-δ)))/δ) - pf θ t x * (-2 * d1 θ t x + q1 θ t x))) ((i:ℝ)/M) := by
    intro i h1 h2
    have x0 : (0:ℝ) ≤ (i:ℝ)/M := by positivity
    set x := (i:ℝ)/M with hx
    have left : ∀ y : ℝ, y ≤ θ → Vs θ t y = -2 * dd θ t y ∧ Ws θ t y = -2 * dd θ t y + pf θ t y :=
      fun y hy => by simp only [Vs, Ws, if_pos hy, and_self]
    have zz : ∀ y : ℝ, -1 < y → y ≤ θ → Vs θ t y - Ws θ t y = -(pf θ t y) ∧ Ws θ t y - Vs θ t y = pf θ t y := by
      intro y _ hy
      rw [(left y hy).1, (left y hy).2]; constructor <;> ring
    have q0 : ∀ y : ℝ, -1 < y → y ≤ θ → pos (Vs θ t y - Ws θ t y) = 0 := fun y a b => by
      rw [(zz y a b).1]; exact pos_of_nonpos (by linarith [(pf_bounds Pt a).1])
    have pp : ∀ y : ℝ, -1 < y → y ≤ θ → pos (Ws θ t y - Vs θ t y) = pf θ t y := fun y a b => by
      rw [(zz y a b).2]; exact pos_of_nonneg (pf_bounds Pt a).1
    have qi : pos (vs M θ t i - ws M θ t i) = 0 := q0 x (by linarith) h1.le
    have qs : pos (vs M θ t (i+1) - ws M θ t (i+1)) = 0 := by
      unfold vs ws; rw [xs, ← hx]; exact q0 _ (by linarith) h2
    have im : (i:ℝ) * pos (ws M θ t (i-1) - vs M θ t (i-1)) * (vs M θ t (i-1) - vs M θ t i)
          = (i:ℝ) * pf θ t (x-δ) * (Vs θ t (x-δ) - Vs θ t x) ∧
        (i:ℝ) * pos (ws M θ t i - vs M θ t i) * (ws M θ t (i-1) - ws M θ t i)
          = (i:ℝ) * pf θ t x * (Ws θ t (x-δ) - Ws θ t x) := by
      rcases xi i with h | h
      · have mδ : -1 < x - δ := by linarith
        constructor
        · unfold vs ws; rw [h, ← hx, pp _ mδ (by linarith)]
        · unfold vs ws; rw [h, ← hx, pp x (by linarith) h1.le]
      · rw [h]; simp
    have iM : (i:ℝ) = x * M := by rw [hx]; field_simp
    have dt : dVs θ t x = dVl θ t x ∧ dWs θ t x = dWl θ t x := by
      simp only [dVs, dWs, if_pos h1.le, and_self]
    have m1 : x - δ ≤ θ := by linarith
    have Mδ : (M:ℝ) = 1/δ := by rw [hδ, one_div_one_div]
    constructor
    · show dVs θ t x - FV M (vs M θ t) (ws M θ t) i = _
      unfold FV
      rw [qi, im.1, dt.1, (left _ m1).1, (left _ h1.le).1]
      unfold dVl
      simp only
      rw [iM, Mδ]; field_simp; ring
    · show dWs θ t x - FW M (vs M θ t) (ws M θ t) i = _
      have pi : pos (ws M θ t i - vs M θ t i) = pf θ t x := pp x (by linarith) h1.le
      unfold FW
      rw [qs, im.2, pi, dt.2, (left _ m1).2, (left _ h1.le).2]
      unfold dWl
      simp only [sub_zero]
      rw [iM, Mδ]; field_simp; ring
  -- crude bound near theta
  have near : ∀ i ≤ M, (i:ℝ)/M ≤ θ → θ - 3*δ ≤ (i:ℝ)/M → |rhoV M θ t i| ≤ C2/M ∧ |rhoW M θ t i| ≤ C2/M := by
    intro i hi h1 h2
    set x := (i:ℝ)/M with hx
    have x0 : (0:ℝ) ≤ x := by positivity
    have x1 : x ≤ 1 := h1.trans P.θ1.le
    have Lv : ∀ j ≤ M, |(j:ℝ)/M - x| ≤ δ → |vs M θ t j| ≤ 4*L*δ ∧ |ws M θ t j| ≤ 4*L*δ := by
      intro j hj hd
      have j1 : (j:ℝ)/M ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hj) M0.le
      have l := lip_VsWs P ht (x := (j:ℝ)/M) (y := θ) (by positivity) j1 P.θ0.le P.θ1.le
      have v0 : Vs θ t θ = 0 := by simp [Vs, dd_ge (le_refl θ)]
      have w0 : Ws θ t θ = 0 := by simp [Ws, dd_ge (le_refl θ), pf_ge θ t (le_refl θ)]
      rw [v0, w0, sub_zero, sub_zero, ← hm, ← hL] at l
      have : |(j:ℝ)/M - θ| ≤ 4*δ := by
        have := abs_le.1 hd
        rw [abs_le]; constructor <;> linarith [this.1, this.2]
      have := mul_le_mul_of_nonneg_left this L0
      exact ⟨l.1.trans (by linarith), l.2.trans (by linarith)⟩
    have pb : ∀ j ≤ M, |(j:ℝ)/M - x| ≤ δ → pos (ws M θ t j - vs M θ t j) ≤ 8*L*δ
        ∧ pos (vs M θ t j - ws M θ t j) ≤ 8*L*δ := by
      intro j hj hd
      obtain ⟨a, b⟩ := Lv j hj hd
      have a' := abs_le.1 a
      have b' := abs_le.1 b
      have n : 0 ≤ 8*L*δ := by positivity
      exact ⟨pos_le (by linarith [a'.1, b'.2]) n, pos_le (by linarith [a'.2, b'.1]) n⟩
    have dif : ∀ j k : ℕ, j ≤ M → k ≤ M → |(j:ℝ)/M - (k:ℝ)/M| ≤ δ →
        |vs M θ t j - vs M θ t k| ≤ L*δ ∧ |ws M θ t j - ws M θ t k| ≤ L*δ := by
      intro j k hj hk hd
      have j1 : (j:ℝ)/M ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hj) M0.le
      have k1 : (k:ℝ)/M ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hk) M0.le
      have l := lip_VsWs P ht (x := (j:ℝ)/M) (y := (k:ℝ)/M) (by positivity) j1 (by positivity) k1
      rw [← hm, ← hL] at l
      exact ⟨l.1.trans (mul_le_mul_of_nonneg_left hd L0), l.2.trans (mul_le_mul_of_nonneg_left hd L0)⟩
    have self : |(i:ℝ)/M - x| ≤ δ := by rw [← hx, sub_self, abs_zero]; exact δ0.le
    -- the neighbour terms
    have T : ∀ (n : ℝ) (r d : ℝ), 0 ≤ n → n ≤ M → 0 ≤ r → r ≤ 8*L*δ → |d| ≤ L*δ → |n * r * d| ≤ 8*L^2*δ := by
      intro n r d n0 n1 r0 r1 d1'
      rw [abs_mul, abs_mul, abs_of_nonneg n0, abs_of_nonneg r0]
      refine (mul_le_mul (mul_le_mul n1 r1 r0 M0.le) d1' (abs_nonneg _)
        (mul_nonneg M0.le (by positivity))).trans (le_of_eq ?_)
      rw [hδ]; field_simp
    have im : ∀ (r d : ℕ → ℝ), (∀ j ≤ M, |(j:ℝ)/M - x| ≤ δ → 0 ≤ r j ∧ r j ≤ 8*L*δ) →
        (∀ j k : ℕ, j ≤ M → k ≤ M → |(j:ℝ)/M - (k:ℝ)/M| ≤ δ → |d j - d k| ≤ L*δ) →
        ∀ a : ℕ, (a = i ∨ a = i-1) → |(i:ℝ) * r a * (d (i-1) - d i)| ≤ 8*L^2*δ := by
      intro r d hr hd a ha
      rcases Nat.eq_zero_or_pos i with h | h
      · rw [h]; simp; positivity
      have e1 : |((i-1 : ℕ):ℝ)/M - x| ≤ δ := by
        rcases xi i with h' | h'
        · rw [h', ← hx, show x - δ - x = -δ by ring, abs_neg, abs_of_pos δ0]
        · omega
      have ea : a ≤ M ∧ |(a:ℝ)/M - x| ≤ δ := by
        rcases ha with h | h <;> rw [h]
        · exact ⟨hi, self⟩
        · exact ⟨by omega, e1⟩
      obtain ⟨r0, r1⟩ := hr a ea.1 ea.2
      exact T _ _ _ (Nat.cast_nonneg _) (by exact_mod_cast hi) r0 r1
        (hd (i-1) i (by omega) hi (by rw [← hx]; exact e1))
    have ip : ∀ (r d : ℕ → ℝ), (∀ j ≤ M, |(j:ℝ)/M - x| ≤ δ → 0 ≤ r j ∧ r j ≤ 8*L*δ) →
        (∀ j k : ℕ, j ≤ M → k ≤ M → |(j:ℝ)/M - (k:ℝ)/M| ≤ δ → |d j - d k| ≤ L*δ) →
        ∀ a : ℕ, (a = i ∨ a = i+1) → |((M:ℝ)-i) * r a * (d (i+1) - d i)| ≤ 8*L^2*δ := by
      intro r d hr hd a ha
      rcases hi.lt_or_eq with h | h
      swap
      · rw [h]; simp; positivity
      have e1 : |((i+1 : ℕ):ℝ)/M - x| ≤ δ := by
        rw [xs, ← hx, add_sub_cancel_left, abs_of_pos δ0]
      have ea : a ≤ M ∧ |(a:ℝ)/M - x| ≤ δ := by
        rcases ha with h' | h' <;> rw [h']
        · exact ⟨hi, self⟩
        · exact ⟨by omega, e1⟩
      obtain ⟨r0, r1⟩ := hr a ea.1 ea.2
      have ci : (i:ℝ) ≤ M := by exact_mod_cast hi
      exact T _ _ _ (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) i]) r0 r1
        (hd (i+1) i (by omega) hi (by rw [← hx]; exact e1))
    have rp : ∀ j ≤ M, |(j:ℝ)/M - x| ≤ δ → 0 ≤ pos (ws M θ t j - vs M θ t j)
        ∧ pos (ws M θ t j - vs M θ t j) ≤ 8*L*δ := fun j hj hd => ⟨pos_nonneg _, (pb j hj hd).1⟩
    have rq : ∀ j ≤ M, |(j:ℝ)/M - x| ≤ δ → 0 ≤ pos (vs M θ t j - ws M θ t j)
        ∧ pos (vs M θ t j - ws M θ t j) ≤ 8*L*δ := fun j hj hd => ⟨pos_nonneg _, (pb j hj hd).2⟩
    have sq : ∀ r : ℝ, 0 ≤ r → r ≤ 8*L*δ → |-(r)^2/2| ≤ 8*(3*L)^2*δ/2 := by
      intro r r0 r1
      have δ1 : δ ≤ 1 := by linarith
      have : r^2 ≤ (8*L*δ)^2 := pow_le_pow_left₀ r0 r1 2
      have e : (8*L*δ)^2 = 64*L^2*(δ*δ) := by ring
      have : δ*δ ≤ δ := mul_le_of_le_one_left δ0.le δ1
      have := mul_le_mul_of_nonneg_left this (show 0 ≤ 64*L^2 by positivity)
      rw [abs_div, abs_neg, abs_of_nonneg (sq_nonneg r), abs_two]
      nlinarith [mul_nonneg (sq_nonneg L) δ0.le]
    have dt : |dVs θ t x| ≤ 4*L^2*δ*3 ∧ |dWs θ t x| ≤ 4*L^2*δ*3 + 8*(3*L)^2*δ/2 := by
      have d0 := dd_nonneg Pt (show -1 < x by linarith)
      have dv : dd θ t x ≤ 3*δ/m := by
        have l := dd_lip Pt m0 (show -1 < x by linarith) h1 (show -1 < θ by linarith [P.θ0]) le_rfl
          (P.slope ht d0 (by rw [dd_ge le_rfl]))
        rw [dd_ge (le_refl θ), sub_zero, abs_of_nonneg d0] at l
        refine l.trans ?_
        refine div_le_div_of_nonneg_right ?_ m0.le
        rw [abs_of_nonpos (by linarith)]; linarith
      have pv := pf_bounds Pt (show -1 < x by linarith)
      have pv' : pf θ t x ≤ 2*L*δ := by
        refine pv.2.trans ((mul_le_mul_of_nonneg_left dv (by norm_num)).trans (le_of_eq ?_))
        rw [hL]; ring
      have d1b : |d1 θ t x| ≤ L/6 := by
        have : m ≤ Sl θ t (dd θ t x) (dd θ t x) := P.slope ht d0 d0
        have S0 := lt_of_lt_of_le m0 this
        unfold d1
        rw [neg_div, abs_neg, abs_of_pos (by positivity)]
        refine (one_div_le_one_div_of_le m0 this).trans (le_of_eq ?_)
        rw [hL]; ring
      have q1b : |q1 θ t x| ≤ 4*(L/6) := by
        unfold q1
        rw [abs_mul]
        refine mul_le_mul ?_ d1b (abs_nonneg _) (by norm_num)
        have D := den_ge Pt (show -1 < x by linarith)
        have D2 : (1:ℝ) ≤ (1+2*t*dd θ t x)^2 := one_le_pow₀ D
        rw [abs_of_nonneg (div_nonneg (by norm_num) (by linarith))]
        exact div_le_self (by norm_num) D2
      have xa : |x| ≤ 1 := by rw [abs_of_nonneg x0]; exact x1
      have pa : |x * pf θ t x| ≤ 2*L*δ := by
        rw [abs_mul, abs_of_nonneg pv.1]
        exact (mul_le_of_le_one_left pv.1 xa).trans pv'
      have prod : ∀ u : ℝ, |u| ≤ L → |-(x * pf θ t x * u)| ≤ 4*L^2*δ*3 := by
        intro u hu
        rw [abs_neg, abs_mul]
        refine (mul_le_mul pa hu (abs_nonneg _) (by positivity)).trans ?_
        nlinarith [mul_nonneg (sq_nonneg L) δ0.le]
      have u1 : |-2 * d1 θ t x| ≤ L := by
        rw [abs_mul]; norm_num; linarith
      have u2 : |-2 * d1 θ t x + q1 θ t x| ≤ L := (abs_add_le _ _).trans (by
        have : |-2 * d1 θ t x| ≤ L/3 := by rw [abs_mul]; norm_num; linarith
        linarith)
      constructor
      · simp only [dVs, if_pos h1, dVl]; exact prod _ u1
      · simp only [dWs, if_pos h1, dWl]
        refine (abs_sub _ _).trans (add_le_add (prod _ u2) ?_)
        have := sq (pf θ t x) pv.1 (pv'.trans (by nlinarith [mul_nonneg L0 δ0.le]))
        rwa [neg_div, abs_neg] at this
    have CC : ∀ z : ℝ, |z| ≤ C2 * δ → |z| ≤ C2/M := fun z hz => hz.trans (le_of_eq (by rw [hδ]; ring))
    have sqv := sq _ (pos_nonneg (vs M θ t i - ws M θ t i)) (pb i hi self).2
    have sqw := sq _ (pos_nonneg (ws M θ t i - vs M θ t i)) (pb i hi self).1
    have Ld : 0 ≤ L^2*δ := mul_nonneg (sq_nonneg _) δ0.le
    constructor
    · refine CC _ ?_
      have a := im (fun j => pos (ws M θ t j - vs M θ t j)) (vs M θ t) rp (fun j k a b c => (dif j k a b c).1) (i-1) (Or.inr rfl)
      have b := ip (fun j => pos (vs M θ t j - ws M θ t j)) (vs M θ t) rq (fun j k a b c => (dif j k a b c).1) i (Or.inl rfl)
      unfold rhoV FV
      rw [← hx]
      refine (abs_sub _ _).trans ((add_le_add dt.1 ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add sqv a)) b))).trans ?_)
      have eC : C2*δ = 168*(L^2*δ) := by rw [hC2]; ring
      linarith only [eC, Ld]
    · refine CC _ ?_
      have a := im (fun j => pos (ws M θ t j - vs M θ t j)) (ws M θ t) rp (fun j k a b c => (dif j k a b c).2) i (Or.inl rfl)
      have b := ip (fun j => pos (vs M θ t j - ws M θ t j)) (ws M θ t) rq (fun j k a b c => (dif j k a b c).2) (i+1) (Or.inr rfl)
      unfold rhoW FW
      rw [← hx]
      refine (abs_sub _ _).trans ((add_le_add dt.2 ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add sqw a)) b))).trans ?_)
      have eC : C2*δ = 168*(L^2*δ) := by rw [hC2]; ring
      linarith only [eC, Ld]
  have big : ∀ z c : ℝ, |z| ≤ c / M → c ≤ C1 + 100 * (C2 + B^2 + L^2 * 1000) →
      |z| ≤ (C1 + 100 * (C2 + B^2 + L^2 * 1000))/M := fun z c h hc =>
    h.trans (div_le_div_of_nonneg_right hc M0.le)
  have L2 : 0 ≤ L^2 := sq_nonneg _
  have B2 : 0 ≤ B^2 := sq_nonneg _
  constructor
  · intro i hi h1
    by_cases h2 : θ - 3*δ ≤ (i:ℝ)/M
    · obtain ⟨a, b⟩ := near i hi h1 h2
      exact ⟨big _ C2 a (by linarith), big _ C2 b (by linarith)⟩
    · push Not at h2
      have h3 : (i:ℝ)/M < θ := by linarith
      have h4 : (i:ℝ)/M + δ ≤ θ := by linarith
      obtain ⟨fv, fw⟩ := form i h3 h4
      have a := TV.1 ((i:ℝ)/M) (by positivity) h3
      have b := TW.1 ((i:ℝ)/M) (by positivity) h3
      rw [fv, fw]
      have e : 2*B^2*δ = (2*B^2)/M := by rw [hδ]; ring
      exact ⟨big _ (2*B^2) (a.trans e.le) (by linarith), big _ (2*B^2) (b.trans e.le) (by linarith)⟩
  · intro i hi h1
    have h1' : (i:ℝ)/M + 3*δ ≤ θ := by rw [hδ]; rwa [mul_one_div]
    have h3 : (i:ℝ)/M < θ := by linarith
    obtain ⟨fv, fw⟩ := form i h3 (by linarith)
    obtain ⟨fv', fw'⟩ := form (i+1) (by rw [xs]; linarith) (by rw [xs]; linarith)
    have a := TV.2 ((i:ℝ)/M) (by positivity) (by linarith)
    have b := TW.2 ((i:ℝ)/M) (by positivity) (by linarith)
    rw [fv, fw, fv', fw', xs]
    have e : 6*B^2*δ^2 = C1/(M:ℝ)^2 := by rw [hC1, hδ]; ring
    have le : C1/(M:ℝ)^2 ≤ (C1 + 100 * (C2 + B^2 + L^2 * 1000))/(M:ℝ)^2 :=
      div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
    exact ⟨a.trans (e.le.trans le), b.trans (e.le.trans le)⟩

end Lin

/-! ### Part 5 -/
set_option linter.all false
set_option maxHeartbeats 1000000

namespace Lin

open Set Real Finset
open scoped Topology

/-! ## Transport systems on a line of n sites -/

lemma sum_fin_pred (n : ℕ) (i : Fin n) (g : ℕ → ℝ) :
    ∑ j : Fin n, (if j.val + 1 = i.val then g j.val else 0) = if 0 < i.val then g (i.val - 1) else 0 := by
  split_ifs with h
  · have hi : i.val - 1 < n := by omega
    rw [sum_eq_single (⟨i.val - 1, hi⟩ : Fin n)]
    · rw [if_pos (by simp; omega)]
    · intro j _ hj
      rw [if_neg]; intro e; apply hj; ext; simp; omega
    · simp
  · exact sum_eq_zero fun j _ => by rw [if_neg]; omega

lemma sum_fin_succ (n : ℕ) (i : Fin n) (g : ℕ → ℝ) :
    ∑ j : Fin n, (if i.val + 1 = j.val then g j.val else 0) = if i.val + 1 < n then g (i.val + 1) else 0 := by
  split_ifs with h
  · rw [sum_eq_single (⟨i.val + 1, h⟩ : Fin n)]
    · rw [if_pos rfl]
    · intro j _ hj
      rw [if_neg]; intro e; apply hj; ext; simp [e]
    · simp
  · exact sum_eq_zero fun j _ => by rw [if_neg]; omega

/-- jumps to the right at rate r, to the left at rate l, killing outside 0..n-1 -/
noncomputable def Tr (n : ℕ) (r l f : ℕ → ℝ) (i : ℕ) : ℝ :=
  -(r i + l i) * f i + (if 0 < i then r (i-1) * f (i-1) else 0)
    + (if i+1 < n then l (i+1) * f (i+1) else 0)

lemma tr_growth (n : ℕ) {a b k σ R : ℝ} (hk : 0 ≤ k) (hσ : 0 ≤ σ)
    (r l f s : Bool → ℕ → ℝ → ℝ) (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hf : ∀ β, ∀ i < n, ∀ t ∈ Icc a b, HasDerivWithinAt (f β i)
      (Tr n (fun j => r β j t) (fun j => l β j t) (fun j => f β j t) i + s β i t) (Icc a b) t)
    (hr : ∀ t ∈ Icc a b, ∀ β, ∀ i < n, 0 ≤ r β i t ∧ r β i t ≤ R)
    (hl : ∀ t ∈ Icc a b, ∀ β, ∀ i < n, 0 ≤ l β i t ∧ l β i t ≤ R)
    (k1 k2 : ℝ) (hk1 : 0 ≤ k1) (hk2 : 0 ≤ k2) (hk12 : k1 + k2 ≤ k)
    (hcol : ∀ t ∈ Icc a b, ∀ β, ∀ j < n,
      (if j+1 < n then w (j+1) * r β j t else 0) + (if 0 < j then w (j-1) * l β j t else 0)
        ≤ w j * (r β j t + l β j t + k1))
    (hs : ∀ t ∈ Icc a b, ∑ β, ∑ i ∈ range n, w i * |s β i t|
      ≤ k2 * (∑ β, ∑ i ∈ range n, w i * |f β i t|) + σ) :
    ∀ t ∈ Icc a b, ∑ β, ∑ i ∈ range n, w i * |f β i t|
      ≤ ((∑ β, ∑ i ∈ range n, w i * |f β i a|) + σ * (t - a)) * exp (k * (t - a)) := by
  intro t ht
  have conv : ∀ g : Bool → ℕ → ℝ, ∑ q : Bool × Fin n, g q.1 q.2.val = ∑ β, ∑ i ∈ range n, g β i := by
    intro g
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun β _ => Fin.sum_univ_eq_sum_range (g β) n
  have main := l1_growth (ι := Bool × Fin n) (a := a) (b := b) (k := k) (σ := σ) (R := 2*R) hk hσ
    (fun q t => f q.1 q.2.val t) (fun q t => r q.1 q.2.val t + l q.1 q.2.val t)
    (fun q t => s q.1 q.2.val t)
    (fun q p t => if p.1 = q.1 then (if p.2.val + 1 = q.2.val then r q.1 p.2.val t else 0)
      + (if q.2.val + 1 = p.2.val then l q.1 p.2.val t else 0) else 0)
    (fun q => w q.2.val) (fun q => hw _)
    (fun q t ht => by
      refine (hf q.1 q.2.val q.2.2 t ht).congr_deriv ?_
      have key : ∑ p : Bool × Fin n, (if p.1 = q.1 then (if p.2.val + 1 = q.2.val then r q.1 p.2.val t else 0)
            + (if q.2.val + 1 = p.2.val then l q.1 p.2.val t else 0) else 0) * f p.1 p.2.val t
          = (if 0 < q.2.val then r q.1 (q.2.val-1) t * f q.1 (q.2.val-1) t else 0)
            + (if q.2.val+1 < n then l q.1 (q.2.val+1) t * f q.1 (q.2.val+1) t else 0) := by
        rw [Fintype.sum_prod_type, sum_eq_single q.1]
        · rw [← sum_fin_pred n q.2 (fun j => r q.1 j t * f q.1 j t),
            ← sum_fin_succ n q.2 (fun j => l q.1 j t * f q.1 j t), ← sum_add_distrib]
          refine sum_congr rfl fun j _ => ?_
          simp only [if_true]
          split_ifs <;> ring
        · intro β _ hβ
          exact sum_eq_zero fun j _ => by simp [hβ]
        · simp
      rw [key]; unfold Tr; ring)
    (fun t ht q p => by
      split_ifs with h h1 h2 h2
      all_goals first
        | exact le_rfl
        | (have a := (hr t ht q.1 p.2.val p.2.2).1
           have b := (hl t ht q.1 p.2.val p.2.2).1
           linarith))
    (fun t ht q => by
      have a := hr t ht q.1 q.2.val q.2.2
      have b := hl t ht q.1 q.2.val q.2.2
      constructor <;> linarith [a.1, a.2, b.1, b.2])
    k1 k2 hk12
    (fun t ht p => by
      have e : ∑ q : Bool × Fin n, w q.2.val * (if p.1 = q.1 then (if p.2.val + 1 = q.2.val then r q.1 p.2.val t else 0)
            + (if q.2.val + 1 = p.2.val then l q.1 p.2.val t else 0) else 0)
          = (if p.2.val+1 < n then w (p.2.val+1) * r p.1 p.2.val t else 0)
            + (if 0 < p.2.val then w (p.2.val-1) * l p.1 p.2.val t else 0) := by
        rw [Fintype.sum_prod_type, sum_eq_single p.1]
        · have A := sum_fin_succ n p.2 (fun j => w j * r p.1 p.2.val t)
          have B := sum_fin_pred n p.2 (fun j => w j * l p.1 p.2.val t)
          rw [← A, ← B, ← sum_add_distrib]
          refine sum_congr rfl fun j _ => ?_
          simp only [if_true]
          split_ifs <;> ring
        · intro β _ hβ
          exact sum_eq_zero fun j _ => by simp [Ne.symm hβ]
        · simp
      rw [e]
      exact hcol t ht p.1 p.2.val p.2.2)
    (fun t ht => by
      rw [conv (fun β i => w i * |s β i t|), conv (fun β i => w i * |f β i t|)]
      exact hs t ht)
    hk2 hk1 t ht
  rwa [conv (fun β i => w i * |f β i t|), conv (fun β i => w i * |f β i a|)] at main

/-- the l1 norm of the difference of the flux (i+1) u_i g_i -/
lemma flux_bound (M : ℕ) (u g κ : ℕ → ℝ) {e L : ℝ} (he : 0 ≤ e) (hL : 0 ≤ L) (hM : 0 < M)
    (hu : ∀ i < M, |u i| ≤ e) (hg : ∀ i < M, |g i| ≤ L/M)
    (hκ0 : ∀ i < M, 0 ≤ κ i) (hκ : ∀ i < M, 0 < i → |g i - g (i-1)| ≤ κ i) :
    ∑ i ∈ range M, |((i:ℝ)+1) * u i * g i - (if 0 < i then (i:ℝ) * u (i-1) * g (i-1) else 0)|
      ≤ 2*L * (∑ i ∈ range M, (if 0 < i then |u i - u (i-1)| else 0))
        + e * (∑ i ∈ range M, (L/M + (M:ℝ) * κ i)) := by
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [Finset.mem_range] at hi
  have Mr : (0:ℝ) < M := by exact_mod_cast hM
  have iM : (i:ℝ)+1 ≤ M := by exact_mod_cast hi
  have LM : 0 ≤ L/M := div_nonneg hL Mr.le
  have κi := hκ0 i hi
  have Mκ : 0 ≤ (M:ℝ) * κ i := mul_nonneg Mr.le κi
  have LL : ((i:ℝ)+1) * (L/M) ≤ L := by
    refine (mul_le_mul_of_nonneg_right iM LM).trans (le_of_eq ?_)
    field_simp
  split_ifs with h
  · have e1 : ((i:ℝ)+1) * u i * g i - (i:ℝ) * u (i-1) * g (i-1)
        = (((i:ℝ)+1) * g i) * (u i - u (i-1)) + u (i-1) * (g i + (i:ℝ) * (g i - g (i-1))) := by ring
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (i:ℝ)+1)]
    have a : ((i:ℝ)+1) * |g i| ≤ 2*L := by
      have := mul_le_mul_of_nonneg_left (hg i hi) (by positivity : (0:ℝ) ≤ (i:ℝ)+1)
      linarith
    have b : |g i + (i:ℝ) * (g i - g (i-1))| ≤ L/M + (M:ℝ) * κ i := by
      refine (abs_add_le _ _).trans (add_le_add (hg i hi) ?_)
      rw [abs_mul, Nat.abs_cast]
      exact mul_le_mul (by linarith) (hκ i hi h) (abs_nonneg _) Mr.le
    exact add_le_add (mul_le_mul_of_nonneg_right a (abs_nonneg _))
      (mul_le_mul (hu (i-1) (by omega)) b (abs_nonneg _) he)
  · have i0 : i = 0 := by omega
    subst i0
    simp only [Nat.cast_zero, zero_add, one_mul, sub_zero, mul_zero]
    rw [abs_mul]
    have : |g 0| ≤ L/M + (M:ℝ) * κ 0 := (hg 0 hi).trans (by linarith)
    exact mul_le_mul (hu 0 hi) this (abs_nonneg _) he

/-- number of sites within N0 of a point -/
lemma near_card (n N0 : ℕ) (c : ℝ) :
    ((range n).filter (fun i : ℕ => |(i:ℝ) - c| ≤ N0)).card ≤ 2*N0+1 := by
  set S := (range n).filter (fun i : ℕ => |(i:ℝ) - c| ≤ N0) with hS
  rcases S.eq_empty_or_nonempty with h | h
  · rw [h]; simp
  have hm := S.min'_mem h
  have : S ⊆ Finset.Icc (S.min' h) (S.min' h + 2*N0) := by
    intro i hi
    rw [Finset.mem_Icc]
    refine ⟨S.min'_le i hi, ?_⟩
    have a := (abs_le.1 (mem_filter.1 hi).2).2
    have b := (abs_le.1 (mem_filter.1 hm).2).1
    have : (i:ℝ) ≤ ((S.min' h + 2*N0 : ℕ):ℝ) := by push_cast; linarith
    exact_mod_cast this
  refine (Finset.card_le_card this).trans ?_
  rw [Nat.card_Icc]; omega

lemma sum_near (n N0 : ℕ) (c big small : ℝ) (hb : 0 ≤ big) (hs : 0 ≤ small) (f : ℕ → ℝ)
    (h1 : ∀ i < n, |(i:ℝ) - c| ≤ N0 → f i ≤ big) (h2 : ∀ i < n, ¬ |(i:ℝ) - c| ≤ N0 → f i ≤ small) :
    ∑ i ∈ range n, f i ≤ (2*N0+1) * big + n * small := by
  rw [← sum_filter_add_sum_filter_not (range n) (fun i : ℕ => |(i:ℝ) - c| ≤ N0)]
  refine add_le_add ?_ ?_
  · refine (sum_le_card_nsmul _ _ big fun i hi => ?_).trans ?_
    · rw [mem_filter, Finset.mem_range] at hi; exact h1 i hi.1 hi.2
    · rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ hb
      exact_mod_cast near_card n N0 c
  · refine (sum_le_card_nsmul _ _ small fun i hi => ?_).trans ?_
    · rw [mem_filter, Finset.mem_range] at hi; exact h2 i hi.1 hi.2
    · rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ hs
      exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_range n).le

/-! ## Second differences of the branch -/

variable {θ t0 t : ℝ}

lemma second_left (P : Pre θ t0) : ∃ C, 0 ≤ C ∧ ∀ t ∈ Icc 0 t0, ∀ x δ : ℝ, 0 < δ → δ ≤ x → x + δ < θ →
    |Vs θ t (x+δ) - 2 * Vs θ t x + Vs θ t (x-δ)| ≤ C*δ^2
    ∧ |Ws θ t (x+δ) - 2 * Ws θ t x + Ws θ t (x-δ)| ≤ C*δ^2 := by
  have m0 : 0 < 1-4*t0 := by linarith [P.t01]
  have Bm0 : 0 ≤ Bm (1-4*t0) := by unfold Bm; positivity
  refine ⟨3 * Bm (1-4*t0), by linarith, fun t ht x δ δ0 h1 h2 => ?_⟩
  have reg := P.reg ht
  set B := 3 * Bm (1-4*t0) with hB
  have B0 : 0 ≤ B := by linarith
  have key : ∀ g g1 g2 : ℝ → ℝ, (∀ y ∈ Ioo (-1) θ, HasDerivAt g (g1 y) y) →
      (∀ y ∈ Ioo (-1) θ, HasDerivAt g1 (g2 y) y) → (∀ y ∈ Ioo (-1) θ, |g2 y| ≤ B) →
      |g (x+δ) - 2 * g x + g (x-δ)| ≤ B*δ^2 := by
    intro g g1 g2 hg hg1 hb
    have mem : ∀ y ∈ Icc (x-δ) x, y ∈ Ioo (-1) θ ∧ (y+δ) ∈ Ioo (-1) θ := fun y hy =>
      ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
    have := mvt_bound (g := fun y => g (y+δ) - g y) (g' := fun y => g1 (y+δ) - g1 y) (a := x-δ) (b := x)
      (C := B*δ) (fun y hy => ((hg _ (mem y hy).2).comp_add_const y δ).sub (hg y (mem y hy).1))
      (fun y hy => by
        have := mvt_bound (a := y) (b := y+δ) (g := g1) (g' := g2) (C := B)
          (fun z hz => hg1 z ⟨lt_of_lt_of_le (mem y hy).1.1 hz.1, lt_of_le_of_lt hz.2 (mem y hy).2.2⟩)
          (fun z hz => hb z ⟨lt_of_lt_of_le (mem y hy).1.1 hz.1, lt_of_le_of_lt hz.2 (mem y hy).2.2⟩)
          (x := y+δ) (y := y) (right_mem_Icc.2 (by linarith)) (left_mem_Icc.2 (by linarith))
        rwa [add_sub_cancel_left, abs_of_pos δ0] at this)
      (x := x) (y := x-δ) (right_mem_Icc.2 (by linarith)) (left_mem_Icc.2 (by linarith))
    rw [sub_sub_cancel, abs_of_pos δ0, sub_add_cancel] at this
    have e : g (x+δ) - 2 * g x + g (x-δ) = g (x+δ) - g x - (g x - g (x-δ)) := by ring
    rw [e]; exact this.trans (le_of_eq (by ring))
  have two : ∀ z : ℝ, |z| ≤ Bm (1-4*t0) → |-2*z| ≤ 2 * Bm (1-4*t0) := fun z hz => by
    rw [abs_mul]; norm_num; linarith
  have V := key (fun y => -2 * dd θ t y) (fun y => -2 * d1 θ t y) (fun y => -2 * d2 θ t y)
    (fun y hy => (dd_deriv reg hy.1 hy.2).const_mul _) (fun y hy => (d1_deriv reg hy.1 hy.2).const_mul _)
    (fun y hy => by
      obtain ⟨-, -, -, -, -, f, -⟩ := branch_bounds reg hy.1 hy.2
      exact (two _ f).trans (by rw [hB]; linarith))
  have W := key (fun y => -2 * dd θ t y + pf θ t y) (fun y => -2 * d1 θ t y + q1 θ t y)
    (fun y => -2 * d2 θ t y + q2 θ t y)
    (fun y hy => ((dd_deriv reg hy.1 hy.2).const_mul _).add (pf_deriv reg hy.1 hy.2))
    (fun y hy => ((d1_deriv reg hy.1 hy.2).const_mul _).add (q1_deriv reg hy.1 hy.2))
    (fun y hy => by
      obtain ⟨-, -, c, -, -, f, -⟩ := branch_bounds reg hy.1 hy.2
      exact (abs_add_le _ _).trans (by rw [hB]; linarith [two _ f]))
  have l : ∀ y : ℝ, y ≤ θ → Vs θ t y = -2 * dd θ t y ∧ Ws θ t y = -2 * dd θ t y + pf θ t y :=
    fun y hy => by simp only [Vs, Ws, if_pos hy, and_self]
  have a := l (x+δ) h2.le
  have b := l x (by linarith)
  have c := l (x-δ) (by linarith)
  rw [a.1, a.2, b.1, b.2, c.1, c.2]
  exact ⟨V, W⟩

lemma second_diff (P : Pre θ t0) : ∃ C, 0 ≤ C ∧ ∀ t ∈ Icc 0 t0, ∀ x δ : ℝ, 0 < δ → δ ≤ x → x + δ ≤ 1 →
    2*δ < |x - θ| →
    |Vs θ t (x+δ) - 2 * Vs θ t x + Vs θ t (x-δ)| ≤ C*δ^2
    ∧ |Ws θ t (x+δ) - 2 * Ws θ t x + Ws θ t (x-δ)| ≤ C*δ^2 := by
  obtain ⟨C1, C10, H1⟩ := second_left P
  obtain ⟨C2, C20, H2⟩ := second_left P.flip
  refine ⟨C1 + C2, add_nonneg C10 C20, fun t ht x δ δ0 h1 h2 h3 => ?_⟩
  have le1 : C1*δ^2 ≤ (C1+C2)*δ^2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have le2 : C2*δ^2 ≤ (C1+C2)*δ^2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  rcases lt_abs.1 h3 with h | h
  · have := H2 t ht (1-x) δ δ0 (by linarith) (by linarith)
    have e1 : 1 - x + δ = 1 - (x-δ) := by ring
    have e2 : 1 - x - δ = 1 - (x+δ) := by ring
    rw [e1, e2, ← Vs_sym θ, ← Vs_sym θ, ← Vs_sym θ, ← Ws_sym θ, ← Ws_sym θ, ← Ws_sym θ] at this
    obtain ⟨a, b⟩ := this
    constructor
    · refine le_trans (le_of_eq ?_) (b.trans le2); congr 1; ring
    · refine le_trans (le_of_eq ?_) (a.trans le2); congr 1; ring
  · have := H1 t ht x δ δ0 h1 (by linarith)
    exact ⟨this.1.trans le1, this.2.trans le1⟩

/-! ## Initial data -/

lemma Vs_zero_left {θ x : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) (hx : -1 < x) (h : x ≤ θ) :
    Vs θ 0 x = -(2 * (θ - x)) ∧ Ws θ 0 x = 2 * (θ - x) := by
  have P : Par θ 0 := ⟨h0, h1, le_rfl, by norm_num⟩
  have e := dd_eq P hx h
  have e' : dd θ 0 x = θ - x := by unfold cF at e; linarith
  simp only [Vs, Ws, if_pos h, pf, e']
  constructor <;> ring

lemma VsWs_zero (P : Pre θ t0) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Vs θ 0 x = -(2 * (θ - x)) ∧ Ws θ 0 x = 2 * (θ - x) := by
  rcases le_total x θ with h | h
  · exact Vs_zero_left P.θ0 P.θ1.le (by linarith) h
  · have := Vs_zero_left (θ := 1-θ) (x := 1-x) (by linarith [P.θ1]) (by linarith [P.θ0])
      (by linarith) (by linarith)
    rw [Vs_sym θ, Ws_sym θ, this.1, this.2]
    constructor <;> ring

/-! ## Values up to t0 -/

variable {M : ℕ} {T : ℝ}

lemma Sol.deriv_on (s : Sol M θ T) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ T) {i : ℕ} (hi : i ≤ M) {t : ℝ}
    (ht : t ∈ Icc a b) :
    HasDerivWithinAt (s.V i) (FV M (fun j => s.V j t) (fun j => s.W j t) i) (Icc a b) t ∧
    HasDerivWithinAt (s.W i) (FW M (fun j => s.V j t) (fun j => s.W j t) i) (Icc a b) t := by
  have sub : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha hb
  exact ⟨(s.hV i hi t (sub ht)).mono sub, (s.hW i hi t (sub ht)).mono sub⟩

lemma pos_diff_le {a b c d B : ℝ} (h1 : |a - c| ≤ B) (h2 : |b - d| ≤ B) :
    |pos (a - b) - pos (c - d)| ≤ 2*B := by
  refine (abs_pos_sub _ _).trans ?_
  have e : a - b - (c - d) = (a-c) - (b-d) := by ring
  rw [e]; exact (abs_sub _ _).trans (by linarith)

lemma pos_le_four {a b : ℝ} (ha : |a| ≤ 2) (hb : |b| ≤ 2) : pos (a - b) ≤ 4 := by
  refine pos_le ?_ (by norm_num)
  have := abs_le.1 ha
  have := abs_le.1 hb
  linarith

lemma value_err (P : Pre θ t0) : ∃ C, 0 ≤ C ∧ ∀ M : ℕ, 8 ≤ M → ∀ T : ℝ, t0 ≤ T → ∀ s : Sol M θ T,
    ∀ t ∈ Icc 0 t0, ∀ i ≤ M, |s.V i t - vs M θ t i| ≤ C/M ∧ |s.W i t - ws M θ t i| ≤ C/M := by
  obtain ⟨C1, C10, H1⟩ := resid_left θ t0 P
  obtain ⟨C2, C20, H2⟩ := resid_left (1-θ) t0 P.flip
  set L := 6/(1-4*t0) with hL
  have m0 : 0 < 1-4*t0 := by linarith [P.t01]
  have L0 : 0 ≤ L := by rw [hL]; positivity
  set K0 := 8 + 4*L with hK0
  set Cr := C1 + C2 with hCr
  refine ⟨Cr * exp ((K0+1) * t0), mul_nonneg (by linarith) (exp_pos _).le, fun M hM T hT s t ht i hi => ?_⟩
  have M0 : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have x1 : ∀ j ≤ M, (0:ℝ) ≤ (j:ℝ)/M ∧ (j:ℝ)/M ≤ 1 := fun j hj =>
    ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hj) M0.le⟩
  -- residual bound at all sites
  have rho : ∀ t ∈ Icc 0 t0, ∀ j ≤ M, |rhoV M θ t j| ≤ Cr/M ∧ |rhoW M θ t j| ≤ Cr/M := by
    intro t ht j hj
    have a1 : C1/M ≤ Cr/M := div_le_div_of_nonneg_right (by linarith) M0.le
    have a2 : C2/M ≤ Cr/M := div_le_div_of_nonneg_right (by linarith) M0.le
    rcases le_total ((j:ℝ)/M) θ with h | h
    · have := (H1 M hM t ht).1 j hj h
      exact ⟨this.1.trans a1, this.2.trans a1⟩
    · have e : ((M-j : ℕ):ℝ)/M = 1 - (j:ℝ)/M := by rw [Nat.cast_sub hj]; field_simp
      have := (H2 M hM t ht).1 (M-j) (by omega) (by rw [e]; linarith)
      rw [rho_flip M (by omega) θ t j hj, rho_flip' M (by omega) θ t j hj]
      exact ⟨this.2.trans a2, this.1.trans a2⟩
  set e : Bool × Bool × Fin (M+1) → ℝ → ℝ := fun q t =>
    (if q.1 then 1 else -1) * (if q.2.1 then s.W q.2.2.val t - ws M θ t q.2.2.val
      else s.V q.2.2.val t - vs M θ t q.2.2.val) with he
  set φ : ℝ → ℝ := fun t => Cr/M * exp ((K0+1) * t) with hφ
  have Cr0 : 0 ≤ Cr := by linarith
  have K00 : 0 ≤ K0 := by rw [hK0]; linarith
  have φ_ge : ∀ t ∈ Icc 0 t0, Cr/M ≤ φ t := by
    intro t ht
    refine le_mul_of_one_le_right (div_nonneg Cr0 M0.le) (one_le_exp ?_)
    exact mul_nonneg (by linarith) ht.1
  have φ0 : ∀ t ∈ Icc 0 t0, 0 ≤ φ t := fun t ht => (div_nonneg Cr0 M0.le).trans (φ_ge t ht)
  have φd : ∀ t, HasDerivAt φ ((K0+1) * φ t) t := by
    intro t
    have := (((hasDerivAt_id t).const_mul (K0+1)).exp).const_mul (Cr/M)
    refine this.congr_deriv ?_
    simp only [hφ, id_eq]; ring
  have abse : ∀ (b : Bool) (j : Fin (M+1)) (t : ℝ),
      |s.V j.val t - vs M θ t j.val| = |e (b, false, j) t| ∧
      |s.W j.val t - ws M θ t j.val| = |e (b, true, j) t| := by
    intro b j t
    cases b <;> simp [he, abs_sub_comm]
  have main : ∀ q, ∀ t ∈ Icc 0 t0, e q t - φ t ≤ 0 := by
    refine vector_le_zero' (C := 8*M + K0) (by positivity)
      (v := fun q t => e q t - φ t)
      (v' := fun q t => (if q.1 then 1 else -1) * (if q.2.1 then
          FW M (fun j => s.V j t) (fun j => s.W j t) q.2.2.val - dWs θ t (q.2.2.val/M)
        else FV M (fun j => s.V j t) (fun j => s.W j t) q.2.2.val - dVs θ t (q.2.2.val/M))
        - (K0+1) * φ t) ?_ ?_ ?_
    · intro q t ht
      have hj : q.2.2.val ≤ M := Nat.lt_succ_iff.1 q.2.2.2
      have d := s.deriv_on (a := 0) (b := t0) le_rfl hT hj ht
      have db := VsWs_dt P (x1 _ hj).1 (x1 _ hj).2 ht
      refine HasDerivWithinAt.sub (HasDerivWithinAt.const_mul _ ?_) (φd t).hasDerivWithinAt
      cases h : q.2.1
      · simp only [Bool.false_eq_true, if_false]; exact d.1.sub db.1
      · simp only [if_true]; exact d.2.sub db.2
    · intro q
      have hj : q.2.2.val ≤ M := Nat.lt_succ_iff.1 q.2.2.2
      have z := VsWs_zero P (x1 _ hj).1 (x1 _ hj).2
      have a : s.V q.2.2.val 0 - vs M θ 0 q.2.2.val = 0 := by
        unfold vs; rw [s.V0 _ hj, z.1, sub_self]
      have b : s.W q.2.2.val 0 - ws M θ 0 q.2.2.val = 0 := by
        unfold ws; rw [s.W0 _ hj, z.2, sub_self]
      have : e q 0 = 0 := by simp only [he, a, b]; simp
      rw [this, zero_sub, neg_nonpos]
      exact φ0 0 (left_mem_Icc.2 P.t00)
    · intro t ht q hpos
      obtain ⟨sg, b, k⟩ := q
      set i := k.val with hik
      have hi : i ≤ M := Nat.lt_succ_iff.1 k.2
      set S := ∑ q, max (e q t - φ t) 0 with hS
      have S0 : 0 ≤ S := sum_nonneg fun _ _ => le_max_right _ _
      have leS : ∀ q, max (e q t - φ t) 0 ≤ S := fun q =>
        single_le_sum (f := fun q => max (e q t - φ t) 0) (fun _ _ => le_max_right _ _) (mem_univ q)
      set E := φ t + S with hE
      have eE : ∀ j ≤ M, |s.V j t - vs M θ t j| ≤ E ∧ |s.W j t - ws M θ t j| ≤ E := by
        intro j hj
        have one : ∀ c : Bool, |e (true, c, ⟨j, by omega⟩) t| ≤ E := by
          intro c
          have a := (le_max_left _ _).trans (leS (true, c, ⟨j, by omega⟩))
          have b := (le_max_left _ _).trans (leS (false, c, ⟨j, by omega⟩))
          have n : e (false, c, ⟨j, by omega⟩) t = - e (true, c, ⟨j, by omega⟩) t := by
            simp only [he, if_true, Bool.false_eq_true, if_false]; ring
          rw [abs_le]; rw [n] at b; constructor <;> linarith
        have a := abse true ⟨j, by omega⟩ t
        exact ⟨a.1 ▸ one false, a.2 ▸ one true⟩
      have E0 : 0 ≤ E := by have := φ0 t ht; linarith
      have bnd : ∀ j, |s.V j t| ≤ 2 ∧ |s.W j t| ≤ 2 := fun j => s.bound t ⟨ht.1, ht.2.trans hT⟩ j
      have bs : ∀ j ≤ M, |vs M θ t j| ≤ 2 ∧ |ws M θ t j| ≤ 2 := fun j hj =>
        VsWs_abs P ht (x1 j hj).1 (x1 j hj).2
      have dvs : ∀ j k : ℕ, j ≤ M → k ≤ M → |(j:ℝ) - k| ≤ 1 →
          |vs M θ t j - vs M θ t k| ≤ L/M ∧ |ws M θ t j - ws M θ t k| ≤ L/M := by
        intro j k hj hk hd
        have l := lip_VsWs P ht (x1 j hj).1 (x1 j hj).2 (x1 k hk).1 (x1 k hk).2
        rw [← hL] at l
        have : |(j:ℝ)/M - (k:ℝ)/M| ≤ 1/M := by
          rw [← sub_div, abs_div, abs_of_pos M0]; exact div_le_div_of_nonneg_right hd M0.le
        have := mul_le_mul_of_nonneg_left this L0
        rw [mul_one_div] at this
        exact ⟨l.1.trans this, l.2.trans this⟩
      -- one-sided bound for a jump term
      have jump : ∀ (j : ℕ) (hj : j ≤ M) (c : Bool) (n r : ℝ), 0 ≤ n → n ≤ M → 0 ≤ r → r ≤ 4 →
          e (sg, b, k) t - φ t > 0 →
          n * r * (e (sg, c, ⟨j, by omega⟩) t - e (sg, c, k) t) ≤ 4*M * S → True := fun _ _ _ _ _ _ _ _ _ _ _ => trivial
      have J : ∀ (j : ℕ) (hj : j ≤ M) (n r : ℝ), 0 ≤ n → n ≤ M → 0 ≤ r → r ≤ 4 →
          n * r * (e (sg, b, ⟨j, by omega⟩) t - e (sg, b, k) t) ≤ 4*M * S := by
        intro j hj n r n0 n1 r0 r1
        have h1 : e (sg, b, ⟨j, by omega⟩) t - e (sg, b, k) t ≤ S := by
          have a := (le_max_left _ _).trans (leS (sg, b, ⟨j, by omega⟩))
          linarith
        refine (mul_le_mul_of_nonneg_left h1 (mul_nonneg n0 r0)).trans (mul_le_mul_of_nonneg_right ?_ S0)
        exact (mul_le_mul n1 r1 r0 M0.le).trans (le_of_eq (by ring))
      -- source
      have src : ∀ (j : ℕ) (hj : j ≤ M) (n x y d : ℝ), 0 ≤ n → n ≤ M → |x - y| ≤ 2*E → |d| ≤ L/M →
          |n * (x - y) * d| ≤ 2*L*E := by
        intro j hj n x y d n0 n1 h1 h2
        rw [abs_mul, abs_mul, abs_of_nonneg n0]
        refine (mul_le_mul (mul_le_mul n1 h1 (abs_nonneg _) M0.le) h2 (abs_nonneg _)
          (mul_nonneg M0.le (by linarith))).trans (le_of_eq ?_)
        field_simp
      have sq : ∀ x y : ℝ, 0 ≤ x → x ≤ 4 → 0 ≤ y → y ≤ 4 → |x - y| ≤ 2*E → |-(x^2)/2 - -(y^2)/2| ≤ 8*E := by
        intro x y x0 x1' y0 y1 h
        have e1 : -(x^2)/2 - -(y^2)/2 = -((x-y) * ((x+y)/2)) := by ring
        rw [e1, abs_neg, abs_mul, abs_of_nonneg (by linarith : 0 ≤ (x+y)/2)]
        exact (mul_le_mul h (by linarith : (x+y)/2 ≤ 4) (by linarith) (by linarith)).trans (le_of_eq (by ring))
      have iM : (i:ℝ) ≤ M := by exact_mod_cast hi
      have i0 : (0:ℝ) ≤ i := Nat.cast_nonneg _
      have im : i-1 ≤ M := by omega
      have dim : |((i-1 : ℕ):ℝ) - i| ≤ 1 := by
        rcases Nat.eq_zero_or_pos i with h | h
        · rw [h]; simp
        · rw [Nat.cast_sub h]; simp
      have rr := rho t ht i hi
      have fin_eq : (⟨i, by omega⟩ : Fin (M+1)) = k := Fin.ext rfl
      have goal_bound : (if sg then 1 else -1) * (if b then
            FW M (fun j => s.V j t) (fun j => s.W j t) i - dWs θ t (i/M)
          else FV M (fun j => s.V j t) (fun j => s.W j t) i - dVs θ t (i/M))
          ≤ 8*M*S + K0 * E + Cr/M := by
        -- the neighbour i+1, capped at M
        set ip := min (i+1) M with hip
        have ipM : ip ≤ M := min_le_right _ _
        have dip : |((ip : ℕ):ℝ) - i| ≤ 1 := by
          have a : i ≤ ip := le_min (by omega) hi
          have b' : ip ≤ i+1 := min_le_left _ _
          have a' : (i:ℝ) ≤ ip := by exact_mod_cast a
          have b'' : (ip:ℝ) ≤ i+1 := by exact_mod_cast b'
          rw [abs_of_nonneg (by linarith)]; linarith
        have cap : ∀ F : ℕ → ℝ, ((M:ℝ)-i) * F (i+1) = ((M:ℝ)-i) * F ip := by
          intro F
          rcases hi.lt_or_eq with h | h
          · rw [hip, min_eq_left (by omega)]
          · rw [h]; simp
        have cap2 : ∀ (r : ℝ) (F : ℕ → ℝ) (c : ℝ), ((M:ℝ)-i) * r * (F (i+1) - c) = ((M:ℝ)-i) * r * (F ip - c) := by
          intro r F c
          have := cap (fun j => r * (F j - c))
          linear_combination this
        have Mi0 : 0 ≤ (M:ℝ)-i := by linarith
        have Mi1 : (M:ℝ)-i ≤ M := by linarith
        set sign : ℝ := if sg then 1 else -1 with hsign
        have asg : |sign| = 1 := by rw [hsign]; split <;> simp
        have le_abs' : ∀ z : ℝ, sign * z ≤ |z| := fun z => by
          refine (le_abs_self _).trans ?_
          rw [abs_mul, asg, one_mul]
        have eV : ∀ j (hj : j ≤ M), sign * (s.V j t - vs M θ t j) = e (sg, false, ⟨j, by omega⟩) t := by
          intro j hj; simp only [he, Bool.false_eq_true, if_false, hsign]
        have eW : ∀ j (hj : j ≤ M), sign * (s.W j t - ws M θ t j) = e (sg, true, ⟨j, by omega⟩) t := by
          intro j hj; simp only [he, if_true, hsign]
        cases hb : b
        · simp only [Bool.false_eq_true, if_false]
          set p := pos (s.W (i-1) t - s.V (i-1) t) with hp
          set ps := pos (ws M θ t (i-1) - vs M θ t (i-1)) with hps
          set q := pos (s.V i t - s.W i t) with hq
          set qs := pos (vs M θ t i - ws M θ t i) with hqs
          have dV : dVs θ t (i/M) = FV M (vs M θ t) (ws M θ t) i + rhoV M θ t i := by
            unfold rhoV; ring
          have deco : FV M (fun j => s.V j t) (fun j => s.W j t) i - dVs θ t (i/M)
              = (i:ℝ) * p * ((s.V (i-1) t - vs M θ t (i-1)) - (s.V i t - vs M θ t i))
                + ((M:ℝ)-i) * q * ((s.V ip t - vs M θ t ip) - (s.V i t - vs M θ t i))
                + ((-(q^2)/2 - -(qs^2)/2) + (i:ℝ) * (p - ps) * (vs M θ t (i-1) - vs M θ t i)
                  + ((M:ℝ)-i) * (q - qs) * (vs M θ t ip - vs M θ t i) - rhoV M θ t i) := by
            rw [dV]
            unfold FV
            rw [cap2 _ (fun j => s.V j t) (s.V i t), cap2 _ (vs M θ t) (vs M θ t i)]
            rw [← hp, ← hq, ← hps, ← hqs]; ring
          rw [deco, mul_add, mul_add]
          have J1 : sign * ((i:ℝ) * p * ((s.V (i-1) t - vs M θ t (i-1)) - (s.V i t - vs M θ t i))) ≤ 4*M*S := by
            have := J (i-1) im i p i0 iM (pos_nonneg _) (pos_le_four (bnd _).2 (bnd _).1)
            rw [hb] at this
            refine le_trans (le_of_eq ?_) this
            rw [← eV (i-1) im, show k = ⟨i, by omega⟩ from rfl, ← eV i hi]; ring
          have J2 : sign * (((M:ℝ)-i) * q * ((s.V ip t - vs M θ t ip) - (s.V i t - vs M θ t i))) ≤ 4*M*S := by
            have := J ip ipM ((M:ℝ)-i) q Mi0 Mi1 (pos_nonneg _) (pos_le_four (bnd _).1 (bnd _).2)
            rw [hb] at this
            refine le_trans (le_of_eq ?_) this
            rw [← eV ip ipM, show k = ⟨i, by omega⟩ from rfl, ← eV i hi]; ring
          have pd : |p - ps| ≤ 2*E := pos_diff_le (eE _ im).2 (eE _ im).1
          have qd : |q - qs| ≤ 2*E := pos_diff_le (eE i hi).1 (eE i hi).2
          have q4 : q ≤ 4 := pos_le_four (bnd _).1 (bnd _).2
          have qs4 : qs ≤ 4 := pos_le_four (bs i hi).1 (bs i hi).2
          have S1 := sq q qs (pos_nonneg _) q4 (pos_nonneg _) qs4 qd
          have S2 := src i hi i p ps _ i0 iM pd (dvs (i-1) i im hi dim).1
          have S3 := src i hi ((M:ℝ)-i) q qs _ Mi0 Mi1 qd (dvs ip i ipM hi dip).1
          have S4 := rr.1
          have tot : sign * (((-(q^2)/2 - -(qs^2)/2) + (i:ℝ) * (p - ps) * (vs M θ t (i-1) - vs M θ t i)
                + ((M:ℝ)-i) * (q - qs) * (vs M θ t ip - vs M θ t i) - rhoV M θ t i)) ≤ K0 * E + Cr/M := by
            refine (le_abs' _).trans ((abs_sub _ _).trans ?_)
            refine (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add S1 S2)) S3)) S4).trans ?_
            rw [hK0]; linarith
          linarith
        · simp only [if_true]
          set p := pos (s.W i t - s.V i t) with hp
          set ps := pos (ws M θ t i - vs M θ t i) with hps
          set q := pos (s.V (i+1) t - s.W (i+1) t) with hq
          set qs := pos (vs M θ t (i+1) - ws M θ t (i+1)) with hqs
          set q' := pos (s.V ip t - s.W ip t) with hq'
          set qs' := pos (vs M θ t ip - ws M θ t ip) with hqs'
          have cq : ((M:ℝ)-i) * q = ((M:ℝ)-i) * q' := cap (fun j => pos (s.V j t - s.W j t))
          have cqs : ((M:ℝ)-i) * qs = ((M:ℝ)-i) * qs' := cap (fun j => pos (vs M θ t j - ws M θ t j))
          have dW : dWs θ t (i/M) = FW M (vs M θ t) (ws M θ t) i + rhoW M θ t i := by
            unfold rhoW; ring
          have deco : FW M (fun j => s.V j t) (fun j => s.W j t) i - dWs θ t (i/M)
              = (i:ℝ) * p * ((s.W (i-1) t - ws M θ t (i-1)) - (s.W i t - ws M θ t i))
                + ((M:ℝ)-i) * q' * ((s.W ip t - ws M θ t ip) - (s.W i t - ws M θ t i))
                + ((-(p^2)/2 - -(ps^2)/2) + (i:ℝ) * (p - ps) * (ws M θ t (i-1) - ws M θ t i)
                  + ((M:ℝ)-i) * (q' - qs') * (ws M θ t ip - ws M θ t i) - rhoW M θ t i) := by
            rw [dW]
            unfold FW
            rw [cap2 _ (fun j => s.W j t) (s.W i t), cap2 _ (ws M θ t) (ws M θ t i)]
            rw [← hp, ← hq, ← hps, ← hqs, cq, cqs]; ring
          rw [deco, mul_add, mul_add]
          have J1 : sign * ((i:ℝ) * p * ((s.W (i-1) t - ws M θ t (i-1)) - (s.W i t - ws M θ t i))) ≤ 4*M*S := by
            have := J (i-1) im i p i0 iM (pos_nonneg _) (pos_le_four (bnd _).2 (bnd _).1)
            rw [hb] at this
            refine le_trans (le_of_eq ?_) this
            rw [← eW (i-1) im, show k = ⟨i, by omega⟩ from rfl, ← eW i hi]; ring
          have J2 : sign * (((M:ℝ)-i) * q' * ((s.W ip t - ws M θ t ip) - (s.W i t - ws M θ t i))) ≤ 4*M*S := by
            have := J ip ipM ((M:ℝ)-i) q' Mi0 Mi1 (pos_nonneg _) (pos_le_four (bnd _).1 (bnd _).2)
            rw [hb] at this
            refine le_trans (le_of_eq ?_) this
            rw [← eW ip ipM, show k = ⟨i, by omega⟩ from rfl, ← eW i hi]; ring
          have pd : |p - ps| ≤ 2*E := pos_diff_le (eE i hi).2 (eE i hi).1
          have qd : |q' - qs'| ≤ 2*E := pos_diff_le (eE _ ipM).1 (eE _ ipM).2
          have p4 : p ≤ 4 := pos_le_four (bnd _).2 (bnd _).1
          have ps4 : ps ≤ 4 := pos_le_four (bs i hi).2 (bs i hi).1
          have S1 := sq p ps (pos_nonneg _) p4 (pos_nonneg _) ps4 pd
          have S2 := src i hi i p ps _ i0 iM pd (dvs (i-1) i im hi dim).2
          have S3 := src i hi ((M:ℝ)-i) q' qs' _ Mi0 Mi1 qd (dvs ip i ipM hi dip).2
          have S4 := rr.2
          have tot : sign * (((-(p^2)/2 - -(ps^2)/2) + (i:ℝ) * (p - ps) * (ws M θ t (i-1) - ws M θ t i)
                + ((M:ℝ)-i) * (q' - qs') * (ws M θ t ip - ws M θ t i) - rhoW M θ t i)) ≤ K0 * E + Cr/M := by
            refine (le_abs' _).trans ((abs_sub _ _).trans ?_)
            refine (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add S1 S2)) S3)) S4).trans ?_
            rw [hK0]; linarith
          linarith
      have φg := φ_ge t ht
      have e1 : K0 * E = K0 * φ t + K0 * S := by rw [hE]; ring
      have e2 : (8*(M:ℝ) + K0) * S = 8*M*S + K0*S := by ring
      show _ - (K0+1) * φ t ≤ (8*(M:ℝ)+K0) * S
      rw [e2]
      have e3 : (K0+1) * φ t = K0 * φ t + φ t := by ring
      linarith
  have hj : i < M+1 := by omega
  have le : ∀ b : Bool, ∀ sg : Bool, e (sg, b, ⟨i, hj⟩) t ≤ Cr * exp ((K0+1) * t0) / M := by
    intro b sg
    have a := main (sg, b, ⟨i, hj⟩) t ht
    have b' : φ t ≤ Cr * exp ((K0+1) * t0) / M := by
      simp only [hφ]
      rw [div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ Cr0) M0.le
      exact exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 (by linarith))
    linarith
  have both : ∀ b : Bool, |e (true, b, ⟨i, hj⟩) t| ≤ Cr * exp ((K0+1) * t0) / M := by
    intro b
    have n : e (false, b, ⟨i, hj⟩) t = - e (true, b, ⟨i, hj⟩) t := by
      simp only [he, if_true, Bool.false_eq_true, if_false]; ring
    have a := le b true
    have c := le b false
    rw [n] at c
    exact abs_le.2 ⟨by linarith, a⟩
  have a := abse true ⟨i, hj⟩ t
  exact ⟨a.1 ▸ both false, a.2 ▸ both true⟩

end Lin

/-! ### Part 6 -/
set_option linter.all false
set_option maxHeartbeats 1000000

namespace Lin

open Set Real Finset
open scoped Topology

variable {θ t0 t T : ℝ} {M : ℕ}

/-! ## Gradients (section 1.2) -/

/-- a_i = V_{i+1} - V_i -/
def ga (v : ℕ → ℝ) (i : ℕ) : ℝ := v (i+1) - v i
/-- b_{i+1} = W_i - W_{i+1} -/
def gb (w : ℕ → ℝ) (i : ℕ) : ℝ := w i - w (i+1)

noncomputable def pz (v w : ℕ → ℝ) (i : ℕ) : ℝ := pos (w i - v i)
noncomputable def qz (v w : ℕ → ℝ) (i : ℕ) : ℝ := pos (v i - w i)

lemma a_eq (M : ℕ) (v w : ℕ → ℝ) (i : ℕ) (hi : i < M) :
    FV M v w (i+1) - FV M v w i
      = Tr M (fun j => ((j:ℝ)+1) * pz v w j) (fun j => ((M:ℝ)-j) * qz v w j) (ga v) i
        + ((qz v w i)^2 - (qz v w (i+1))^2)/2 := by
  have e2 : (if i+1 < M then ((M:ℝ)-((i+1 : ℕ):ℝ)) * qz v w (i+1) * ga v (i+1) else 0)
      = ((M:ℝ)-((i+1 : ℕ):ℝ)) * qz v w (i+1) * ga v (i+1) := by
    split_ifs with h
    · rfl
    · have : i+1 = M := by omega
      rw [this]; simp
  have e1 : (if 0 < i then (((i-1 : ℕ):ℝ)+1) * pz v w (i-1) * ga v (i-1) else 0)
      = (i:ℝ) * pz v w (i-1) * (v i - v (i-1)) := by
    split_ifs with h
    · have c : ((i-1 : ℕ):ℝ)+1 = i := by rw [Nat.cast_sub h]; simp
      have d : i-1+1 = i := by omega
      rw [c]; unfold ga; rw [d]
    · have : i = 0 := by omega
      subst this; simp
  unfold Tr
  rw [e1, e2]
  unfold FV ga pz qz
  rw [Nat.add_sub_cancel, show i+1+1 = i+2 from rfl]
  push_cast; ring

lemma b_eq (M : ℕ) (v w : ℕ → ℝ) (i : ℕ) (hi : i < M) :
    FW M v w i - FW M v w (i+1)
      = Tr M (fun j => ((j:ℝ)+1) * pz v w (j+1)) (fun j => ((M:ℝ)-j) * qz v w (j+1)) (gb w) i
        + ((pz v w (i+1))^2 - (pz v w i)^2)/2 := by
  have e2 : (if i+1 < M then ((M:ℝ)-((i+1 : ℕ):ℝ)) * qz v w (i+1+1) * gb w (i+1) else 0)
      = ((M:ℝ)-((i+1 : ℕ):ℝ)) * qz v w (i+1+1) * gb w (i+1) := by
    split_ifs with h
    · rfl
    · have : i+1 = M := by omega
      rw [this]; simp
  have e1 : (if 0 < i then (((i-1 : ℕ):ℝ)+1) * pz v w (i-1+1) * gb w (i-1) else 0)
      = (i:ℝ) * pz v w i * (w (i-1) - w i) := by
    split_ifs with h
    · have c : ((i-1 : ℕ):ℝ)+1 = i := by rw [Nat.cast_sub h]; simp
      have d : i-1+1 = i := by omega
      rw [c, d]; unfold gb; rw [d]
    · have : i = 0 := by omega
      subst this; simp
  unfold Tr
  rw [e1, e2]
  unfold FW gb pz qz
  rw [Nat.add_sub_cancel, show i+1+1 = i+2 from rfl]
  push_cast; ring

/-- difference of two transports applied to the same vector -/
lemma Tr_diff (M : ℕ) (P Q P' Q' g : ℕ → ℝ) (i : ℕ) (hi : i < M) :
    Tr M (fun j => ((j:ℝ)+1) * P j) (fun j => ((M:ℝ)-j) * Q j) g i
      - Tr M (fun j => ((j:ℝ)+1) * P' j) (fun j => ((M:ℝ)-j) * Q' j) g i
    = -(((i:ℝ)+1) * (P i - P' i) * g i - (if 0 < i then (i:ℝ) * (P (i-1) - P' (i-1)) * g (i-1) else 0))
      + ((if i+1 < M then ((M:ℝ)-((i+1 : ℕ):ℝ)) * (Q (i+1) - Q' (i+1)) * g (i+1) else 0)
          - ((M:ℝ)-i) * (Q i - Q' i) * g i) := by
  have c : 0 < i → ((i-1 : ℕ):ℝ) = (i:ℝ)-1 := fun h => by rw [Nat.cast_sub h]; simp
  unfold Tr
  dsimp only
  split_ifs with h1 h2 h2
  all_goals first
    | (rw [c h1]; push_cast; ring)
    | (push_cast; ring)

/-- the two flux sums together -/
lemma Tr_diff_bound (M : ℕ) (hM : 0 < M) (u1 u2 g κ : ℕ → ℝ) {e L : ℝ} (he : 0 ≤ e) (hL : 0 ≤ L)
    (hu1 : ∀ i < M, |u1 i| ≤ e) (hu2 : ∀ i < M, |u2 i| ≤ e) (hg : ∀ i < M, |g i| ≤ L/M)
    (hκ0 : ∀ i, 0 ≤ κ i) (hκ : ∀ i < M, 0 < i → |g i - g (i-1)| ≤ κ i) :
    ∑ i ∈ range M, |-(((i:ℝ)+1) * u1 i * g i - (if 0 < i then (i:ℝ) * u1 (i-1) * g (i-1) else 0))
        + ((if i+1 < M then ((M:ℝ)-((i+1 : ℕ):ℝ)) * u2 (i+1) * g (i+1) else 0) - ((M:ℝ)-i) * u2 i * g i)|
      ≤ 2*L * (∑ i ∈ range M, (if 0 < i then |u1 i - u1 (i-1)| else 0))
        + 2*L * (∑ i ∈ range M, (if i+1 < M then |u2 (i+1) - u2 i| else 0))
        + e * (∑ i ∈ range M, (L/M + (M:ℝ) * κ i))
        + e * (∑ i ∈ range M, (L/M + (M:ℝ) * κ (M-i))) := by
  set u' : ℕ → ℝ := fun j => u2 (M-1-j) with hu'
  set g' : ℕ → ℝ := fun j => g (M-1-j) with hg'
  have F := flux_bound M u1 g κ he hL hM hu1 hg (fun i _ => hκ0 i) hκ
  have G := flux_bound M u' g' (fun j => κ (M-j)) he hL hM
    (fun j hj => hu2 _ (by omega)) (fun j hj => hg _ (by omega)) (fun j _ => hκ0 _)
    (fun j hj h0 => by
      have a := hκ (M-j) (by omega) (by omega)
      have e1 : M-1-j = M-j-1 := by omega
      have e2 : M-1-(j-1) = M-j := by omega
      simp only [hg', e1, e2]
      rwa [abs_sub_comm])
  have refl1 : ∑ i ∈ range M, |(if i+1 < M then ((M:ℝ)-((i+1 : ℕ):ℝ)) * u2 (i+1) * g (i+1) else 0)
        - ((M:ℝ)-i) * u2 i * g i|
      = ∑ j ∈ range M, |((j:ℝ)+1) * u' j * g' j - (if 0 < j then (j:ℝ) * u' (j-1) * g' (j-1) else 0)| := by
    rw [← sum_range_reflect (fun j => |((j:ℝ)+1) * u' j * g' j - (if 0 < j then (j:ℝ) * u' (j-1) * g' (j-1) else 0)|) M]
    refine sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    have c1 : M-1-(M-1-i) = i := by omega
    have c2 : (((M-1-i : ℕ)):ℝ)+1 = (M:ℝ)-i := by
      rw [show M-1-i = M-(i+1) by omega, Nat.cast_sub (show i+1 ≤ M by omega)]; push_cast; ring
    have c3 : (((M-1-i : ℕ)):ℝ) = (M:ℝ)-((i+1 : ℕ):ℝ) := by
      rw [show M-1-i = M-(i+1) by omega, Nat.cast_sub (show i+1 ≤ M by omega)]
    simp only [hu', hg', c1, c2]
    rw [abs_sub_comm]
    congr 2
    by_cases h : i+1 < M
    · have c4 : M-1-(M-1-i-1) = i+1 := by omega
      rw [if_pos h, if_pos (show 0 < M-1-i by omega), c3, c4]
    · rw [if_neg h, if_neg (show ¬ 0 < M-1-i by omega)]
  have refl2 : ∑ i ∈ range M, (if 0 < i then |u' i - u' (i-1)| else 0)
      = ∑ i ∈ range M, (if i+1 < M then |u2 (i+1) - u2 i| else 0) := by
    rw [← sum_range_reflect (fun i => if i+1 < M then |u2 (i+1) - u2 i| else 0) M]
    refine sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    by_cases h : 0 < i
    · rw [if_pos h, if_pos (show M-1-i+1 < M by omega)]
      simp only [hu']
      rw [show M-1-i+1 = M-1-(i-1) by omega, abs_sub_comm]
    · rw [if_neg h, if_neg (show ¬ M-1-i+1 < M by omega)]
  rw [refl2] at G
  refine le_trans (sum_le_sum fun i _ => abs_add_le _ _) ?_
  simp only [abs_neg]
  rw [sum_add_distrib, refl1]
  linarith

lemma sq_diff {x0 x1 y0 y1 e B Δ : ℝ} (hx0 : 0 ≤ x0) (hx0' : x0 ≤ 4) (hx1 : 0 ≤ x1) (hx1' : x1 ≤ 4)
    (h0 : |x0 - y0| ≤ e) (h1 : |x1 - y1| ≤ e) (hy : |y1 - y0| ≤ B) (hd : |(x1 - y1) - (x0 - y0)| ≤ Δ) :
    |(x1^2 - x0^2)/2 - (y1^2 - y0^2)/2| ≤ 4*Δ + B*e := by
  have E : (x1^2 - x0^2)/2 - (y1^2 - y0^2)/2
      = ((x1 - y1) - (x0 - y0)) * ((x1+x0)/2) + (y1 - y0) * (((x1 - y1) + (x0 - y0))/2) := by ring
  rw [E]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have Δ0 : 0 ≤ Δ := (abs_nonneg _).trans hd
  have B0 : 0 ≤ B := (abs_nonneg _).trans hy
  have a : |(x1+x0)/2| ≤ 4 := by rw [abs_of_nonneg (by linarith)]; linarith
  have b : |((x1 - y1) + (x0 - y0))/2| ≤ e := by
    rw [abs_div, abs_two, div_le_iff₀ two_pos]
    exact (abs_add_le _ _).trans (by linarith)
  have := mul_le_mul hd a (abs_nonneg _) Δ0
  have := mul_le_mul hy b (abs_nonneg _) B0
  linarith

/-- away from theta the signs of Z and Z* agree -/
lemma sign_split {z z' y y' e : ℝ} (h : |z - y| ≤ e) (h' : |z' - y'| ≤ e)
    (s : (e < y ∧ e < y') ∨ (y < -e ∧ y' < -e)) :
    |(pos z' - pos y') - (pos z - pos y)| ≤ |(z' - z) - (y' - y)|
      ∧ |(pos (-z') - pos (-y')) - (pos (-z) - pos (-y))| ≤ |(z' - z) - (y' - y)| := by
  have e0 : 0 ≤ e := (abs_nonneg _).trans h
  have a := abs_le.1 h
  have b := abs_le.1 h'
  rcases s with ⟨s1, s2⟩ | ⟨s1, s2⟩
  · rw [pos_of_nonneg (show 0 ≤ z by linarith [a.1]), pos_of_nonneg (show 0 ≤ z' by linarith [b.1]),
      pos_of_nonneg (show 0 ≤ y by linarith), pos_of_nonneg (show 0 ≤ y' by linarith),
      pos_of_nonpos (show -z ≤ 0 by linarith [a.1]), pos_of_nonpos (show -z' ≤ 0 by linarith [b.1]),
      pos_of_nonpos (show -y ≤ 0 by linarith), pos_of_nonpos (show -y' ≤ 0 by linarith)]
    constructor
    · exact le_of_eq (by congr 1; ring)
    · simp
  · rw [pos_of_nonpos (show z ≤ 0 by linarith [a.2]), pos_of_nonpos (show z' ≤ 0 by linarith [b.2]),
      pos_of_nonpos (show y ≤ 0 by linarith), pos_of_nonpos (show y' ≤ 0 by linarith),
      pos_of_nonneg (show 0 ≤ -z by linarith [a.2]), pos_of_nonneg (show 0 ≤ -z' by linarith [b.2]),
      pos_of_nonneg (show 0 ≤ -y by linarith), pos_of_nonneg (show 0 ≤ -y' by linarith)]
    constructor
    · simp
    · rw [← abs_neg]; exact le_of_eq (by congr 1; ring)

/-- residual differences -/
lemma resid_diff (P : Pre θ t0) : ∃ C, 0 ≤ C ∧ ∀ M : ℕ, 8 ≤ M → ∀ t ∈ Icc 0 t0,
    ∑ i ∈ range M, |rhoV M θ t (i+1) - rhoV M θ t i| ≤ C/M ∧
    ∑ i ∈ range M, |rhoW M θ t i - rhoW M θ t (i+1)| ≤ C/M := by
  obtain ⟨C1, C10, H1⟩ := resid_left θ t0 P
  obtain ⟨C2, C20, H2⟩ := resid_left (1-θ) t0 P.flip
  set C := C1 + C2 with hC
  have C0 : 0 ≤ C := by linarith
  refine ⟨18*C + C, by linarith, fun M hM t ht => ?_⟩
  have M0 : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have a1 : C1/M ≤ C/M := div_le_div_of_nonneg_right (by linarith) M0.le
  have a2 : C2/M ≤ C/M := div_le_div_of_nonneg_right (by linarith) M0.le
  have b1 : C1/(M:ℝ)^2 ≤ C/(M:ℝ)^2 := div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
  have b2 : C2/(M:ℝ)^2 ≤ C/(M:ℝ)^2 := div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
  have cast_flip : ∀ j ≤ M, ((M-j : ℕ):ℝ)/M = 1 - (j:ℝ)/M := fun j hj => by
    rw [Nat.cast_sub hj]; field_simp
  have one : ∀ j ≤ M, |rhoV M θ t j| ≤ C/M ∧ |rhoW M θ t j| ≤ C/M := by
    intro j hj
    rcases le_total ((j:ℝ)/M) θ with h | h
    · have := (H1 M hM t ht).1 j hj h
      exact ⟨this.1.trans a1, this.2.trans a1⟩
    · have := (H2 M hM t ht).1 (M-j) (by omega) (by rw [cast_flip j hj]; linarith)
      rw [rho_flip M (by omega) θ t j hj, rho_flip' M (by omega) θ t j hj]
      exact ⟨this.2.trans a2, this.1.trans a2⟩
  have away : ∀ i < M, ¬ |(i:ℝ) - M*θ| ≤ (4:ℕ) →
      |rhoV M θ t (i+1) - rhoV M θ t i| ≤ C/(M:ℝ)^2 ∧ |rhoW M θ t i - rhoW M θ t (i+1)| ≤ C/(M:ℝ)^2 := by
    intro i hi h
    push Not at h
    push_cast at h
    rcases lt_abs.1 h with h | h
    · have e1 : ((M-(i+1) : ℕ):ℝ) = (M:ℝ) - i - 1 := by
        rw [Nat.cast_sub (show i+1 ≤ M by omega)]; push_cast; ring
      have h3 : ((M-(i+1) : ℕ):ℝ)/M + 3/M ≤ 1-θ := by
        rw [← add_div, div_le_iff₀ M0, e1]; linarith
      have := (H2 M hM t ht).2 (M-(i+1)) (by omega) h3
      rw [show M-(i+1)+1 = M-i by omega] at this
      rw [rho_flip M (by omega) θ t i hi.le, rho_flip M (by omega) θ t (i+1) (by omega),
        rho_flip' M (by omega) θ t i hi.le, rho_flip' M (by omega) θ t (i+1) (by omega)]
      refine ⟨?_, this.1.trans b2⟩
      rw [abs_sub_comm]
      exact this.2.trans b2
    · have h3 : (i:ℝ)/M + 3/M ≤ θ := by
        rw [← add_div, div_le_iff₀ M0]; linarith
      have := (H1 M hM t ht).2 i hi h3
      refine ⟨this.1.trans b1, ?_⟩
      rw [abs_sub_comm]; exact this.2.trans b1
  have total : ∀ f : ℕ → ℝ, (∀ j < M, |f j| ≤ 2*C/M) → (∀ j < M, ¬ |(j:ℝ) - M*θ| ≤ (4:ℕ) → |f j| ≤ C/(M:ℝ)^2) →
      ∑ i ∈ range M, |f i| ≤ (18*C + C)/M := by
    intro f h1 h2
    refine (sum_near M 4 (M*θ) (2*C/M) (C/(M:ℝ)^2) (by positivity) (by positivity) _
      (fun i hi _ => h1 i hi) h2).trans (le_of_eq ?_)
    push_cast; field_simp; ring
  constructor
  · refine total (fun i => rhoV M θ t (i+1) - rhoV M θ t i) (fun j hj => ?_) (fun j hj h => (away j hj h).1)
    refine (abs_sub _ _).trans ?_
    exact (add_le_add (one (j+1) (by omega)).1 (one j (by omega)).1).trans (le_of_eq (by ring))
  · refine total (fun i => rhoW M θ t i - rhoW M θ t (i+1)) (fun j hj => ?_) (fun j hj h => (away j hj h).2)
    refine (abs_sub _ _).trans ?_
    exact (add_le_add (one j (by omega)).2 (one (j+1) (by omega)).2).trans (le_of_eq (by ring))

/-- l1 closeness of the gradients up to t0 -/
theorem grad_err (P : Pre θ t0) : ∃ C, 0 ≤ C ∧ ∃ M1 : ℕ, ∀ M : ℕ, M1 ≤ M → ∀ T : ℝ, t0 ≤ T → ∀ s : Sol M θ T,
    ∀ t ∈ Icc 0 t0,
    (∀ i ≤ M, |s.V i t - vs M θ t i| ≤ C/M ∧ |s.W i t - ws M θ t i| ≤ C/M) ∧
    ∑ i ∈ range M, (|ga (fun j => s.V j t) i - ga (vs M θ t) i|
      + |gb (fun j => s.W j t) i - gb (ws M θ t) i|) ≤ C/M := by
  obtain ⟨Cv, Cv0, HV⟩ := value_err P
  obtain ⟨Cr, Cr0, HR⟩ := resid_diff P
  obtain ⟨B, B0, HB⟩ := second_diff P
  set L := 6/(1-4*t0) with hL
  have m0 : 0 < 1-4*t0 := by linarith [P.t01]
  have L0 : 0 ≤ L := by rw [hL]; positivity
  set N0 : ℕ := ⌈40*Cv⌉₊ + 5 with hN0
  have N0r : 40*Cv + 5 ≤ (N0:ℝ) := by
    rw [hN0]; push_cast; linarith [Nat.le_ceil (40*Cv)]
  set E := (2*(N0:ℝ)+1) * (8*Cv) with hE
  set Kκ := L + ((2*(N0:ℝ)+1) * (2*L) + B) with hKκ
  set k := 40*L + 64 with hk
  set σ := (8*L + 16) * E + 16*L*Cv + 8*(2*Cv)*Kκ + Cr*2 with hσ
  have E0 : 0 ≤ E := by rw [hE]; positivity
  have Kκ0 : 0 ≤ Kκ := by rw [hKκ]; positivity
  have k0 : 0 ≤ k := by rw [hk]; linarith
  have σ0 : 0 ≤ σ := by rw [hσ]; positivity
  refine ⟨Cv + σ * t0 * exp (k*t0), ?_, 8, fun M hM T hT s t ht => ?_⟩
  · have := mul_nonneg (mul_nonneg σ0 P.t00) (exp_pos (k*t0)).le
    linarith
  have Mr : (8:ℝ) ≤ M := by exact_mod_cast hM
  have M0 : (0:ℝ) < M := by linarith
  have Mn : 0 < M := by omega
  have x1 : ∀ j ≤ M, (0:ℝ) ≤ (j:ℝ)/M ∧ (j:ℝ)/M ≤ 1 := fun j hj =>
    ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hj) M0.le⟩
  have extra : ∀ X : ℝ, 0 ≤ X → Cv/M ≤ (Cv + σ * t0 * exp (k*t0))/M ∧ (0 ≤ X) := fun X hX =>
    ⟨div_le_div_of_nonneg_right (le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg σ0 P.t00) (exp_pos (k*t0)).le)) M0.le, hX⟩
  refine ⟨fun i hi => ?_, ?_⟩
  · have := HV M hM T hT s t ht i hi
    exact ⟨this.1.trans (extra 0 le_rfl).1, this.2.trans (extra 0 le_rfl).1⟩
  -- quantities
  set v : ℝ → ℕ → ℝ := fun t j => s.V j t with hv
  set w : ℝ → ℕ → ℝ := fun t j => s.W j t with hw
  set f : Bool → ℕ → ℝ → ℝ := fun β i t => cond β (gb (w t) i - gb (ws M θ t) i) (ga (v t) i - ga (vs M θ t) i) with hf
  set c : Bool → ℕ := fun β => cond β 1 0 with hc
  set r : Bool → ℕ → ℝ → ℝ := fun β j t => ((j:ℝ)+1) * pz (v t) (w t) (j + c β) with hr
  set l : Bool → ℕ → ℝ → ℝ := fun β j t => ((M:ℝ)-j) * qz (v t) (w t) (j + c β) with hl
  set src : ℝ → Bool → ℕ → ℝ := fun t β i => cond β
      (((pz (v t) (w t) (i+1))^2 - (pz (v t) (w t) i)^2)/2)
      (((qz (v t) (w t) i)^2 - (qz (v t) (w t) (i+1))^2)/2) with hsrc
  set srcs : ℝ → Bool → ℕ → ℝ := fun t β i => cond β
      (((pz (vs M θ t) (ws M θ t) (i+1))^2 - (pz (vs M θ t) (ws M θ t) i)^2)/2)
      (((qz (vs M θ t) (ws M θ t) i)^2 - (qz (vs M θ t) (ws M θ t) (i+1))^2)/2) with hsrcs
  set gs : ℝ → Bool → ℕ → ℝ := fun t β i => cond β (gb (ws M θ t) i) (ga (vs M θ t) i) with hgs
  set dρ : ℝ → Bool → ℕ → ℝ := fun t β i => cond β (rhoW M θ t i - rhoW M θ t (i+1))
      (rhoV M θ t (i+1) - rhoV M θ t i) with hdρ
  set S : Bool → ℕ → ℝ → ℝ := fun β i t =>
      (Tr M (fun j => r β j t) (fun j => l β j t) (gs t β) i
        - Tr M (fun j => ((j:ℝ)+1) * pz (vs M θ t) (ws M θ t) (j + c β))
            (fun j => ((M:ℝ)-j) * qz (vs M θ t) (ws M θ t) (j + c β)) (gs t β) i)
      + (src t β i - srcs t β i) - dρ t β i with hS
  have inT : ∀ t ∈ Icc 0 t0, t ∈ Icc 0 T := fun t ht => ⟨ht.1, ht.2.trans hT⟩
  have bnd : ∀ t ∈ Icc 0 t0, ∀ j, |v t j| ≤ 2 ∧ |w t j| ≤ 2 := fun t ht j => s.bound t (inT t ht) j
  have bs : ∀ t ∈ Icc 0 t0, ∀ j ≤ M, |vs M θ t j| ≤ 2 ∧ |ws M θ t j| ≤ 2 := fun t ht j hj =>
    VsWs_abs P ht (x1 j hj).1 (x1 j hj).2
  have der : ∀ β, ∀ i < M, ∀ t ∈ Icc 0 t0, HasDerivWithinAt (f β i)
      (Tr M (fun j => r β j t) (fun j => l β j t) (fun j => f β j t) i + S β i t) (Icc 0 t0) t := by
    intro β i hi t ht
    have d0 := s.deriv_on (a := 0) (b := t0) le_rfl hT (show i ≤ M by omega) ht
    have d1 := s.deriv_on (a := 0) (b := t0) le_rfl hT (show i+1 ≤ M by omega) ht
    have e0 := VsWs_dt P (x1 i (by omega)).1 (x1 i (by omega)).2 ht
    have e1 := VsWs_dt P (x1 (i+1) (by omega)).1 (x1 (i+1) (by omega)).2 ht
    have lin : ∀ (R Q g h : ℕ → ℝ), Tr M R Q (fun j => g j - h j) i = Tr M R Q g i - Tr M R Q h i := by
      intro R Q g h; unfold Tr; split_ifs <;> ring
    have rv : ∀ n : ℕ, dVs θ t ((n:ℝ)/M) = FV M (vs M θ t) (ws M θ t) n + rhoV M θ t n := fun n => by
      unfold rhoV; ring
    have rw' : ∀ n : ℕ, dWs θ t ((n:ℝ)/M) = FW M (vs M θ t) (ws M θ t) n + rhoW M θ t n := fun n => by
      unfold rhoW; ring
    cases β
    · have D := (d1.1.sub d0.1).sub (e1.1.sub e0.1)
      refine D.congr_deriv ?_
      have A := a_eq M (v t) (w t) i hi
      have As := a_eq M (vs M θ t) (ws M θ t) i hi
      have fe : (fun j => f false j t) = fun j => ga (v t) j - ga (vs M θ t) j := rfl
      rw [rv, rv, fe, lin]
      simp only [hS, hr, hl, hsrc, hsrcs, hgs, hdρ, hc, cond_false, Nat.add_zero]
      rw [show (fun j => s.V j t) = v t from rfl, show (fun j => s.W j t) = w t from rfl]
      linear_combination A - As
    · have D := (d0.2.sub d1.2).sub (e0.2.sub e1.2)
      refine D.congr_deriv ?_
      have A := b_eq M (v t) (w t) i hi
      have As := b_eq M (vs M θ t) (ws M θ t) i hi
      have fe : (fun j => f true j t) = fun j => gb (w t) j - gb (ws M θ t) j := rfl
      rw [rw', rw', fe, lin]
      simp only [hS, hr, hl, hsrc, hsrcs, hgs, hdρ, hc, cond_true]
      rw [show (fun j => s.V j t) = v t from rfl, show (fun j => s.W j t) = w t from rfl]
      linear_combination A - As
  have pz4 : ∀ t ∈ Icc 0 t0, ∀ j, 0 ≤ pz (v t) (w t) j ∧ pz (v t) (w t) j ≤ 4
      ∧ 0 ≤ qz (v t) (w t) j ∧ qz (v t) (w t) j ≤ 4 := fun t ht j =>
    ⟨pos_nonneg _, pos_le_four (bnd t ht j).2 (bnd t ht j).1, pos_nonneg _,
      pos_le_four (bnd t ht j).1 (bnd t ht j).2⟩
  -- source bound
  have source : ∀ t ∈ Icc 0 t0, ∑ β : Bool, ∑ i ∈ range M, (1:ℝ) * |S β i t|
      ≤ k * (∑ β : Bool, ∑ i ∈ range M, (1:ℝ) * |f β i t|) + σ/M := by
    intro t ht
    simp only [one_mul]
    set F := ∑ β : Bool, ∑ i ∈ range M, |f β i t| with hF
    have F0 : 0 ≤ F := sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
    have val := HV M hM T hT s t ht
    set δZ : ℕ → ℝ := fun j => (w t j - v t j) - (ws M θ t j - vs M θ t j) with hδZ
    have dZ : ∀ j ≤ M, |(w t j - v t j) - (ws M θ t j - vs M θ t j)| ≤ 2*Cv/M := by
      intro j hj
      have a := val j hj
      have e : (w t j - v t j) - (ws M θ t j - vs M θ t j)
          = (s.W j t - ws M θ t j) - (s.V j t - vs M θ t j) := by simp only [hv, hw]; ring
      rw [e]; refine (abs_sub _ _).trans ?_
      exact (add_le_add a.2 a.1).trans (le_of_eq (by ring))
    set δp : ℕ → ℝ := fun j => pz (v t) (w t) j - pz (vs M θ t) (ws M θ t) j with hδp
    set δq : ℕ → ℝ := fun j => qz (v t) (w t) j - qz (vs M θ t) (ws M θ t) j with hδq
    have dp : ∀ j ≤ M, |δp j| ≤ 2*Cv/M ∧ |δq j| ≤ 2*Cv/M := by
      intro j hj
      refine ⟨(abs_pos_sub _ _).trans (dZ j hj), (abs_pos_sub _ _).trans ?_⟩
      have e : v t j - w t j - (vs M θ t j - ws M θ t j)
          = -((w t j - v t j) - (ws M θ t j - vs M θ t j)) := by ring
      rw [e, abs_neg]; exact dZ j hj
    have Zstep : ∀ j < M, (w t (j+1) - v t (j+1)) - (w t j - v t j)
        = -(ga (v t) j + gb (w t) j) := by
      intro j _; unfold ga gb; ring
    have Zstep' : ∀ j < M, (ws M θ t (j+1) - vs M θ t (j+1)) - (ws M θ t j - vs M θ t j)
        = -(ga (vs M θ t) j + gb (ws M θ t) j) := by
      intro j _; unfold ga gb; ring
    have lip : ∀ j < M, |ga (vs M θ t) j| ≤ L/M ∧ |gb (ws M θ t) j| ≤ L/M := by
      intro j hj
      have l := lip_VsWs P ht (x1 (j+1) (by omega)).1 (x1 (j+1) (by omega)).2
        (x1 j (by omega)).1 (x1 j (by omega)).2
      have e : |(((j+1 : ℕ)):ℝ)/M - (j:ℝ)/M| = 1/M := by
        rw [show (((j+1 : ℕ)):ℝ)/M - (j:ℝ)/M = 1/M by push_cast; ring, abs_of_pos (by positivity)]
      rw [e, ← hL, mul_one_div] at l
      refine ⟨l.1, ?_⟩
      unfold gb ws; rw [abs_sub_comm]; exact l.2
    set Δ : ℕ → ℝ := fun j => |δp (j+1) - δp j| + |δq (j+1) - δq j| with hΔ
    set ΔS : ℝ := ∑ j ∈ range M, Δ j with hΔS
    -- total variation
    have TV : ΔS ≤ 2*F + E/M := by
      have one : ∀ j < M, Δ j ≤ 2*(|f false j t| + |f true j t|)
          + (if |(j:ℝ) - M*θ| ≤ N0 then 8*Cv/M else 0) := by
        intro j hj
        have nn : 0 ≤ 2*(|f false j t| + |f true j t|) := by positivity
        split_ifs with h
        · have a := dp j hj.le
          have b := dp (j+1) (by omega)
          have h1 : |δp (j+1) - δp j| ≤ 4*Cv/M :=
            (abs_sub _ _).trans ((add_le_add b.1 a.1).trans (le_of_eq (by ring)))
          have h2 : |δq (j+1) - δq j| ≤ 4*Cv/M :=
            (abs_sub _ _).trans ((add_le_add b.2 a.2).trans (le_of_eq (by ring)))
          have : Δ j ≤ 8*Cv/M := (add_le_add h1 h2).trans (le_of_eq (by ring))
          linarith
        · push Not at h
          have far : ∀ k : ℕ, k = j ∨ k = j+1 → ∀ side : ℝ, side = 1 ∨ side = -1 →
              (N0:ℝ) < side * ((j:ℝ) - M*θ) → 2*Cv/M < -side * (ws M θ t k - vs M θ t k) := by
            intro k hk side hs hN
            have kM : k ≤ M := by rcases hk with h | h <;> omega
            have dk : (N0:ℝ) - 1 < side * ((k:ℝ) - M*θ) := by
              rcases hk with h | h <;> rw [h]
              · linarith
              · push_cast; rcases hs with h | h <;> rw [h] at hN ⊢ <;> linarith
            have big : 2*Cv/M < ((N0:ℝ)-1)/(20*M) := by
              rw [div_lt_div_iff₀ M0 (by positivity)]
              have := mul_lt_mul_of_pos_right (show 40*Cv < (N0:ℝ)-1 by linarith) M0
              linarith
            have dk' : ((N0:ℝ)-1)/(20*M) < side * ((k:ℝ)/M - θ)/20 := by
              have e : side * ((k:ℝ)/M - θ)/20 = (side * ((k:ℝ) - M*θ))/(20*M) := by field_simp
              rw [e]; exact div_lt_div_of_pos_right dk (by positivity)
            have pos' : 0 < side * ((k:ℝ)/M - θ) := by
              have : 0 ≤ ((N0:ℝ)-1)/(20*M) := div_nonneg (by linarith) (by positivity)
              linarith
            rcases hs with h | h
            · rw [h] at dk' pos' ⊢
              have := Zs_right P ht (x1 k kM).2 (show θ ≤ (k:ℝ)/M by linarith)
              unfold ws vs; linarith
            · rw [h] at dk' pos' ⊢
              have := Zs_left P ht (x1 k kM).1 (show (k:ℝ)/M ≤ θ by linarith)
              unfold ws vs; linarith
          have split : (2*Cv/M < ws M θ t j - vs M θ t j ∧ 2*Cv/M < ws M θ t (j+1) - vs M θ t (j+1))
              ∨ (ws M θ t j - vs M θ t j < -(2*Cv/M) ∧ ws M θ t (j+1) - vs M θ t (j+1) < -(2*Cv/M)) := by
            rcases lt_abs.1 h with h | h
            · right
              have a := far j (Or.inl rfl) 1 (Or.inl rfl) (by linarith)
              have b := far (j+1) (Or.inr rfl) 1 (Or.inl rfl) (by linarith)
              constructor <;> linarith
            · left
              have a := far j (Or.inl rfl) (-1) (Or.inr rfl) (by linarith)
              have b := far (j+1) (Or.inr rfl) (-1) (Or.inr rfl) (by linarith)
              constructor <;> linarith
          have ss := sign_split (z := w t j - v t j) (z' := w t (j+1) - v t (j+1))
            (y := ws M θ t j - vs M θ t j) (y' := ws M θ t (j+1) - vs M θ t (j+1))
            (e := 2*Cv/M) (dZ j hj.le) (dZ (j+1) (by omega)) split
          have eZ : |(w t (j+1) - v t (j+1) - (w t j - v t j))
              - (ws M θ t (j+1) - vs M θ t (j+1) - (ws M θ t j - vs M θ t j))|
              ≤ |f false j t| + |f true j t| := by
            rw [Zstep j hj, Zstep' j hj]
            have e : -(ga (v t) j + gb (w t) j) - -(ga (vs M θ t) j + gb (ws M θ t) j)
                = -(f false j t + f true j t) := by simp only [hf, cond_false, cond_true]; ring
            rw [e, abs_neg]; exact abs_add_le _ _
          have eq : ∀ k, qz (v t) (w t) k = pos (-(w t k - v t k))
              ∧ qz (vs M θ t) (ws M θ t) k = pos (-(ws M θ t k - vs M θ t k)) := fun k => by
            unfold qz; rw [neg_sub, neg_sub]; exact ⟨rfl, rfl⟩
          have h1 : |δp (j+1) - δp j| ≤ |f false j t| + |f true j t| := ss.1.trans eZ
          have h2 : |δq (j+1) - δq j| ≤ |f false j t| + |f true j t| := by
            simp only [hδq]
            rw [(eq _).1, (eq _).1, (eq _).2, (eq _).2]
            exact ss.2.trans eZ
          rw [add_zero]
          exact (add_le_add h1 h2).trans (le_of_eq (by ring))
      refine (sum_le_sum fun j hj => one j (Finset.mem_range.1 hj)).trans ?_
      rw [sum_add_distrib]
      refine add_le_add (le_of_eq ?_) ?_
      · rw [hF, Fintype.sum_bool, ← mul_sum, sum_add_distrib]; ring
      · have := sum_near M N0 (M*θ) (8*Cv/M) 0 (by positivity) le_rfl
          (fun j => if |(j:ℝ) - M*θ| ≤ N0 then 8*Cv/M else 0)
          (fun j _ h => le_of_eq (if_pos h)) (fun j _ h => le_of_eq (if_neg h))
        rw [mul_zero, add_zero] at this
        exact this.trans (le_of_eq (by rw [hE]; ring))
    -- kappa
    set κ : ℕ → ℝ := fun i => if |(i:ℝ) - M*θ| ≤ N0 then 2*L/M else B/(M:ℝ)^2 with hκ
    have κ0 : ∀ i, 0 ≤ κ i := fun i => by
      simp only [hκ]; split_ifs
      · positivity
      · positivity
    have second : ∀ i < M, 0 < i → ∀ β, |gs t β i - gs t β (i-1)| ≤ κ i := by
      intro i hi h0 β
      have c1 : ((i-1 : ℕ):ℝ) = (i:ℝ) - 1 := by rw [Nat.cast_sub h0]; simp
      have d : i-1+1 = i := by omega
      simp only [hκ]
      split_ifs with h
      · have a := lip i hi
        have b := lip (i-1) (by omega)
        cases β
        · exact (abs_sub _ _).trans ((add_le_add a.1 b.1).trans (le_of_eq (by ring)))
        · exact (abs_sub _ _).trans ((add_le_add a.2 b.2).trans (le_of_eq (by ring)))
      · push Not at h
        have far : 2 * (1/(M:ℝ)) < |(i:ℝ)/M - θ| := by
          have e : |(i:ℝ)/M - θ| = |(i:ℝ) - M*θ|/M := by
            rw [show (i:ℝ)/M - θ = ((i:ℝ) - M*θ)/M by field_simp, abs_div, abs_of_pos M0]
          rw [e, mul_one_div]
          exact div_lt_div_of_pos_right (by linarith) M0
        have i1 : (i:ℝ) + 1 ≤ M := by exact_mod_cast hi
        have ir : (1:ℝ) ≤ i := by exact_mod_cast h0
        have hb := HB t ht ((i:ℝ)/M) (1/M) (by positivity) (div_le_div_of_nonneg_right ir M0.le)
          (by rw [← add_div, div_le_one M0]; exact i1) far
        have p1 : (i:ℝ)/M + 1/M = ((i+1 : ℕ):ℝ)/M := by push_cast; ring
        have p2 : (i:ℝ)/M - 1/M = ((i-1 : ℕ):ℝ)/M := by rw [c1]; ring
        have e : B*(1/(M:ℝ))^2 = B/(M:ℝ)^2 := by ring
        rw [p1, p2, e] at hb
        cases β
        · simp only [hgs, cond_false, ga, d]
          unfold vs
          refine le_trans (le_of_eq ?_) hb.1
          congr 1; ring
        · simp only [hgs, cond_true, gb, d]
          unfold ws
          rw [← abs_neg]
          refine le_trans (le_of_eq ?_) hb.2
          congr 1; ring
    have κsum : ∀ (c' : ℝ) (idx : ℕ → ℕ), (∀ i < M, (|((idx i : ℕ):ℝ) - M*θ| ≤ N0 ↔ |(i:ℝ) - c'| ≤ N0)) →
        ∑ i ∈ range M, (L/M + (M:ℝ) * κ (idx i)) ≤ Kκ := by
      intro c' idx h
      rw [sum_add_distrib, sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ M0.ne']
      refine add_le_add le_rfl ?_
      refine (sum_near M N0 c' (2*L) (B/M) (by positivity) (by positivity) _ (fun i hi hn => ?_)
        (fun i hi hn => ?_)).trans (le_of_eq ?_)
      · simp only [hκ, if_pos ((h i hi).2 hn)]; exact le_of_eq (by field_simp)
      · simp only [hκ, if_neg (mt (h i hi).1 hn)]; exact le_of_eq (by field_simp)
      · rw [mul_div_cancel₀ _ M0.ne']
    have κ1 : ∑ i ∈ range M, (L/M + (M:ℝ) * κ i) ≤ Kκ := κsum (M*θ) (fun i => i) (fun _ _ => Iff.rfl)
    have κ2 : ∑ i ∈ range M, (L/M + (M:ℝ) * κ (M-i)) ≤ Kκ := by
      refine κsum (M - M*θ) (fun i => M-i) (fun i hi => ?_)
      rw [Nat.cast_sub hi.le, show (M:ℝ) - i - M*θ = -((i:ℝ) - (M - M*θ)) by ring, abs_neg]
    -- the flux term, each row
    have flux : ∀ β, ∑ i ∈ range M, |Tr M (fun j => r β j t) (fun j => l β j t) (gs t β) i
        - Tr M (fun j => ((j:ℝ)+1) * pz (vs M θ t) (ws M θ t) (j + c β))
            (fun j => ((M:ℝ)-j) * qz (vs M θ t) (ws M θ t) (j + c β)) (gs t β) i|
        ≤ 4*L*ΔS + 4*Cv*Kκ*2/M := by
      intro β
      have cβ : c β ≤ 1 := by cases β <;> simp [hc]
      have gsb : ∀ i < M, |gs t β i| ≤ L/M := fun i hi => by
        cases β
        · exact (lip i hi).1
        · exact (lip i hi).2
      have T := Tr_diff_bound M Mn (fun i => δp (i + c β)) (fun i => δq (i + c β)) (gs t β) κ
        (e := 2*Cv/M) (L := L) (by positivity) L0
        (fun i hi => (dp _ (by omega)).1) (fun i hi => (dp _ (by omega)).2) gsb κ0
        (fun i hi h0 => second i hi h0 β)
      have eq : ∀ i ∈ range M, |Tr M (fun j => r β j t) (fun j => l β j t) (gs t β) i
          - Tr M (fun j => ((j:ℝ)+1) * pz (vs M θ t) (ws M θ t) (j + c β))
              (fun j => ((M:ℝ)-j) * qz (vs M θ t) (ws M θ t) (j + c β)) (gs t β) i|
          = |-(((i:ℝ)+1) * δp (i + c β) * gs t β i
                - (if 0 < i then (i:ℝ) * δp (i-1 + c β) * gs t β (i-1) else 0))
              + ((if i+1 < M then ((M:ℝ)-((i+1 : ℕ):ℝ)) * δq (i+1 + c β) * gs t β (i+1) else 0)
                  - ((M:ℝ)-i) * δq (i + c β) * gs t β i)| := by
        intro i hi
        congr 1
        exact Tr_diff M (fun j => pz (v t) (w t) (j + c β)) (fun j => qz (v t) (w t) (j + c β))
          (fun j => pz (vs M θ t) (ws M θ t) (j + c β)) (fun j => qz (vs M θ t) (ws M θ t) (j + c β))
          (gs t β) i (Finset.mem_range.1 hi)
      rw [sum_congr rfl eq]
      refine T.trans ?_
      have tv1 : ∑ i ∈ range M, (if 0 < i then |δp (i + c β) - δp (i-1 + c β)| else 0)
          ≤ ∑ j ∈ range M, |δp (j+1) - δp j| := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 cβ with h | h
        · rw [h]
          have key : ∀ n, ∑ i ∈ range (n+1), (if 0 < i then |δp (i + 0) - δp (i-1 + 0)| else 0)
              = ∑ j ∈ range n, |δp (j+1) - δp j| := by
            intro n
            rw [sum_range_succ']
            simp
          obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero Mn.ne'
          rw [hn, key, sum_range_succ]
          linarith [abs_nonneg (δp (n+1) - δp n)]
        · rw [h]
          refine sum_le_sum fun i _ => ?_
          split_ifs with h0
          · rw [show i-1+1 = i by omega]
          · exact abs_nonneg _
      have tv2 : ∑ i ∈ range M, (if i+1 < M then |δq (i+1 + c β) - δq (i + c β)| else 0)
          ≤ ∑ j ∈ range M, |δq (j+1) - δq j| := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 cβ with h | h
        · rw [h]
          refine sum_le_sum fun i _ => ?_
          split_ifs
          · exact le_rfl
          · exact abs_nonneg _
        · rw [h]
          obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero Mn.ne'
          rw [hn, sum_range_succ, sum_range_succ' (fun j => |δq (j+1) - δq j|)]
          have : ∑ i ∈ range n, (if i+1 < n.succ then |δq (i+1+1) - δq (i+1)| else 0)
              = ∑ k ∈ range n, |δq (k+1+1) - δq (k+1)| :=
            sum_congr rfl fun i hi => if_pos (by rw [Finset.mem_range] at hi; omega)
          rw [this, if_neg (by omega)]
          linarith [abs_nonneg (δq (0+1) - δq 0)]
      have split : ∑ j ∈ range M, |δp (j+1) - δp j| + ∑ j ∈ range M, |δq (j+1) - δq j| = ΔS := by
        rw [hΔS, ← sum_add_distrib]
      have L2 : 0 ≤ 2*L := by linarith
      have a := mul_le_mul_of_nonneg_left tv1 L2
      have b := mul_le_mul_of_nonneg_left tv2 L2
      have e0 : 0 ≤ 2*Cv/M := by positivity
      have d := mul_le_mul_of_nonneg_left κ1 e0
      have e := mul_le_mul_of_nonneg_left κ2 e0
      have S1 : 2*L * (∑ j ∈ range M, |δp (j+1) - δp j|) + 2*L * (∑ j ∈ range M, |δq (j+1) - δq j|)
          = 2*L*ΔS := by rw [← mul_add, split]
      have S0 : 0 ≤ ΔS := sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
      have S2 : 0 ≤ L*ΔS := mul_nonneg L0 S0
      have eK : 2*Cv/M * Kκ + 2*Cv/M * Kκ = 4*Cv*Kκ/M := by ring
      have eK2 : 4*Cv*Kκ*2/M = 2 * (4*Cv*Kκ/M) := by ring
      have nn : 0 ≤ 4*Cv*Kκ/M := by positivity
      linarith
    -- the source terms
    have srcb : ∀ β, ∑ i ∈ range M, |src t β i - srcs t β i| ≤ 4*ΔS + 4*L*Cv/M := by
      intro β
      have one : ∀ i < M, |src t β i - srcs t β i| ≤ 4*Δ i + (2*L/M) * (2*Cv/M) := by
        intro i hi
        have a := dp i hi.le
        have b := dp (i+1) (by omega)
        have Zs' : |(ws M θ t (i+1) - vs M θ t (i+1)) - (ws M θ t i - vs M θ t i)| ≤ 2*L/M := by
          rw [Zstep' i hi, abs_neg]
          exact (abs_add_le _ _).trans ((add_le_add (lip i hi).1 (lip i hi).2).trans (le_of_eq (by ring)))
        have ylip : ∀ x y : ℝ, |x - y| ≤ 2*L/M → |pos x - pos y| ≤ 2*L/M := fun x y h =>
          (abs_pos_sub _ _).trans h
        have p4 := pz4 t ht
        cases β
        · simp only [hsrc, hsrcs, cond_false]
          rw [abs_sub_comm]
          have e : ((qz (vs M θ t) (ws M θ t) i)^2 - (qz (vs M θ t) (ws M θ t) (i+1))^2)/2
              - ((qz (v t) (w t) i)^2 - (qz (v t) (w t) (i+1))^2)/2
              = ((qz (v t) (w t) (i+1))^2 - (qz (v t) (w t) i)^2)/2
                - ((qz (vs M θ t) (ws M θ t) (i+1))^2 - (qz (vs M θ t) (ws M θ t) i)^2)/2 := by ring
          rw [e]
          refine sq_diff (p4 i).2.2.1 (p4 i).2.2.2 (p4 (i+1)).2.2.1 (p4 (i+1)).2.2.2 a.2 b.2 ?_ ?_
          · refine ylip _ _ ?_
            rw [← abs_neg]; refine le_trans (le_of_eq ?_) Zs'; congr 1; ring
          · exact le_add_of_nonneg_left (abs_nonneg _)
        · simp only [hsrc, hsrcs, cond_true]
          refine sq_diff (p4 i).1 (p4 i).2.1 (p4 (i+1)).1 (p4 (i+1)).2.1 a.1 b.1 (ylip _ _ Zs') ?_
          exact le_add_of_nonneg_right (abs_nonneg _)
      refine (sum_le_sum fun i hi => one i (Finset.mem_range.1 hi)).trans (le_of_eq ?_)
      rw [sum_add_distrib, sum_const, Finset.card_range, nsmul_eq_mul, ← mul_sum, ← hΔS]
      field_simp; ring
    have rd := HR M hM t ht
    have row : ∀ β, ∑ i ∈ range M, |S β i t| ≤ (4*L+4)*ΔS + (8*Cv*Kκ + 4*L*Cv + Cr)/M := by
      intro β
      have r3 : ∑ i ∈ range M, |dρ t β i| ≤ Cr/M := by
        cases β
        · exact rd.1
        · exact rd.2
      have : ∑ i ∈ range M, |S β i t| ≤ ∑ i ∈ range M, |Tr M (fun j => r β j t) (fun j => l β j t) (gs t β) i
            - Tr M (fun j => ((j:ℝ)+1) * pz (vs M θ t) (ws M θ t) (j + c β))
              (fun j => ((M:ℝ)-j) * qz (vs M θ t) (ws M θ t) (j + c β)) (gs t β) i|
          + ∑ i ∈ range M, |src t β i - srcs t β i| + ∑ i ∈ range M, |dρ t β i| := by
        rw [← sum_add_distrib, ← sum_add_distrib]
        exact sum_le_sum fun i _ => (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      refine this.trans ((add_le_add (add_le_add (flux β) (srcb β)) r3).trans (le_of_eq ?_))
      ring
    rw [Fintype.sum_bool]
    refine (add_le_add (row true) (row false)).trans ?_
    have Lc : 0 ≤ 4*L+4 := by linarith
    have a := mul_le_mul_of_nonneg_left TV (mul_nonneg zero_le_two Lc)
    have k' : 2*(4*L+4)*(2*F) ≤ k*F := by
      have : 2*(4*L+4)*(2*F) = (16*L+16)*F := by ring
      rw [this, hk]; exact mul_le_mul_of_nonneg_right (by linarith) F0
    have s' : 2*(4*L+4)*(E/M) + 2*((8*Cv*Kκ + 4*L*Cv + Cr)/M) ≤ σ/M := by
      have e : 2*(4*L+4)*(E/M) + 2*((8*Cv*Kκ + 4*L*Cv + Cr)/M)
          = (2*(4*L+4)*E + 2*(8*Cv*Kκ + 4*L*Cv + Cr))/M := by ring
      rw [e]
      refine div_le_div_of_nonneg_right ?_ M0.le
      rw [hσ]
      have := mul_nonneg L0 E0
      have := mul_nonneg L0 Cv0
      linarith
    have e2 : (4*L+4)*ΔS + (8*Cv*Kκ + 4*L*Cv + Cr)/M + ((4*L+4)*ΔS + (8*Cv*Kκ + 4*L*Cv + Cr)/M)
        = 2*(4*L+4)*ΔS + 2*((8*Cv*Kκ + 4*L*Cv + Cr)/M) := by ring
    have e3 : 2*(4*L+4)*(2*F + E/M) = 2*(4*L+4)*(2*F) + 2*(4*L+4)*(E/M) := by ring
    linarith
  have G := tr_growth M (a := 0) (b := t0) (k := k) (σ := σ/M) (R := 4*M+4) k0 (div_nonneg σ0 M0.le) r l f S
    (fun _ => 1) (fun _ => zero_le_one) der
    (fun t ht β i hi => by
      have cβ : c β ≤ 1 := by cases β <;> simp [hc]
      have p := pz4 t ht (i + c β)
      have i1 : (i:ℝ)+1 ≤ M := by exact_mod_cast hi
      constructor
      · exact mul_nonneg (by positivity) p.1
      · exact (mul_le_mul i1 p.2.1 p.1 M0.le).trans (by linarith))
    (fun t ht β i hi => by
      have p := pz4 t ht (i + c β)
      have i1 : (i:ℝ) ≤ M := by exact_mod_cast hi.le
      have i0 : (0:ℝ) ≤ i := Nat.cast_nonneg _
      constructor
      · exact mul_nonneg (by linarith) p.2.2.1
      · exact (mul_le_mul (show (M:ℝ)-i ≤ M by linarith) p.2.2.2 p.2.2.1 M0.le).trans (by linarith))
    0 k le_rfl k0 (by linarith)
    (fun t ht β j hj => by
      have p := pz4 t ht (j + c β)
      have rn : 0 ≤ r β j t := mul_nonneg (by positivity) p.1
      have ln : 0 ≤ l β j t := by
        have i1 : (j:ℝ) ≤ M := by exact_mod_cast hj.le
        exact mul_nonneg (by linarith) p.2.2.1
      simp only [one_mul, add_zero]
      refine add_le_add ?_ ?_
      · split_ifs
        · exact le_rfl
        · exact rn
      · split_ifs
        · exact le_rfl
        · exact ln)
    source t ht
  simp only [one_mul] at G
  have init : ∑ β : Bool, ∑ i ∈ range M, |f β i 0| = 0 := by
    refine sum_eq_zero fun β _ => sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range] at hi
    have z : ∀ j ≤ M, v 0 j = vs M θ 0 j ∧ w 0 j = ws M θ 0 j := by
      intro j hj
      have a := VsWs_zero P (x1 j hj).1 (x1 j hj).2
      unfold vs ws
      exact ⟨by rw [a.1]; exact s.V0 j hj, by rw [a.2]; exact s.W0 j hj⟩
    have a := z i (by omega)
    have b := z (i+1) (by omega)
    cases β
    · simp only [hf, cond_false, ga, a.1, b.1, sub_self, abs_zero]
    · simp only [hf, cond_true, gb, a.2, b.2, sub_self, abs_zero]
  rw [init, zero_add, sub_zero] at G
  have eq : ∑ i ∈ range M, (|ga (fun j => s.V j t) i - ga (vs M θ t) i|
      + |gb (fun j => s.W j t) i - gb (ws M θ t) i|) = ∑ β : Bool, ∑ i ∈ range M, |f β i t| := by
    rw [Fintype.sum_bool, sum_add_distrib, add_comm]
    rfl
  rw [eq]
  refine G.trans ?_
  have e1 : σ/M * t ≤ σ * t0 / M := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 σ0) M0.le
  have e2 : exp (k*t) ≤ exp (k*t0) := exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 k0)
  refine (mul_le_mul e1 e2 (exp_pos _).le (div_nonneg (mul_nonneg σ0 P.t00) M0.le)).trans ?_
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_left Cv0) M0.le

end Lin

/-! ### Part 7 -/
set_option linter.all false
set_option maxHeartbeats 1000000

namespace Lin

open Set Real Finset
open scoped Topology

variable {θ t0 t T h K : ℝ} {M : ℕ}

/-- the parameters of the theorem (h0 = 10^-7) -/
structure HP (K h T : ℝ) : Prop where
  K0 : 1000000 ≤ K
  K1 : K ≤ 2000000
  h0 : 0 < h
  h1 : h ≤ 1/10000000
  T0 : 1/4 + h ≤ T
  T1 : T ≤ 1/4 + 2*h

noncomputable abbrev thK (K h : ℝ) : ℝ := 1 - K*h^2
noncomputable abbrev t0h (h : ℝ) : ℝ := 1/4 - h

lemma HP.Kh (P : HP K h T) : K*h^2 ≤ 1/1000000 ∧ 0 < K*h^2 ∧ 1000000*h^2 ≤ K*h^2 ∧ K*h^2 ≤ 2000000*h^2 := by
  have h2 : h^2 ≤ (1/10000000)^2 := pow_le_pow_left₀ P.h0.le P.h1 2
  have hp : 0 < h^2 := pow_pos P.h0 2
  have a := mul_le_mul_of_nonneg_right P.K1 hp.le
  have b := mul_le_mul_of_nonneg_right P.K0 hp.le
  refine ⟨by nlinarith, by nlinarith, b, a⟩

lemma HP.pre (P : HP K h T) : Pre (thK K h) (t0h h) := by
  have a := P.Kh
  have h1 := P.h1
  have h0 := P.h0
  exact ⟨by unfold thK; linarith, by unfold thK; linarith, by unfold t0h; linarith,
    by unfold t0h; linarith⟩

lemma HP.tT (P : HP K h T) : t0h h ≤ T := by have := P.T0; have := P.h0; unfold t0h; linarith
lemma HP.len (P : HP K h T) : T - t0h h ≤ 3*h := by have := P.T1; unfold t0h; linarith

/-! ## The barrier (section 1.3) -/

noncomputable def Dx (θ h x : ℝ) : ℝ := max (θ - x) 0 + 40000*h^2
noncomputable def Hb (θ h t x : ℝ) : ℝ := 4 * sqrt (Dx θ h x) + 100 * (t - t0h h)

lemma sqrtD_ge (θ x : ℝ) (hh : 0 < h) : 200*h ≤ sqrt (Dx θ h x) := by
  have : (200*h)^2 ≤ Dx θ h x := by
    unfold Dx; nlinarith [le_max_right (θ-x) 0]
  have := sqrt_le_sqrt this
  rwa [sqrt_sq (by linarith)] at this

lemma Dx_anti (θ h : ℝ) {x y : ℝ} (hxy : x ≤ y) : Dx θ h y ≤ Dx θ h x := by
  unfold Dx; exact add_le_add (max_le_max (by linarith) le_rfl) le_rfl

lemma Hb_anti (θ h t : ℝ) {x y : ℝ} (hxy : x ≤ y) : Hb θ h t y ≤ Hb θ h t x := by
  unfold Hb; have := sqrt_le_sqrt (Dx_anti θ h hxy); linarith

lemma d_sq_t0 (P : HP K h T) {x : ℝ} (hx : 0 ≤ x) (hxθ : x ≤ thK K h) :
    (dd (thK K h) (t0h h) x)^2 ≤ 2*(thK K h - x) := by
  have Q := P.pre
  have Pt := Q.par (t := t0h h) (right_mem_Icc.2 Q.t00)
  have e := dd_eq Pt (show -1 < x by linarith) hxθ
  have d0 := dd_nonneg Pt (show -1 < x by linarith)
  set d := dd (thK K h) (t0h h) x
  have c := cF_sub (thK K h) (t0h h) d 0
  rw [cF_zero, sub_zero, sub_zero, e] at c
  have h1 := P.h1
  have h0 := P.h0
  have c1 : 0 ≤ 1-4*t0h h*thK K h := by
    have := mul_le_mul_of_nonneg_left Q.θ1.le Q.t00
    have := Q.t01; linarith
  have c2 : 1/2 ≤ 4*t0h h-4*(t0h h)^2*thK K h := by
    have a : (t0h h)^2*thK K h ≤ (t0h h)^2 := mul_le_of_le_one_right (sq_nonneg _) Q.θ1.le
    have b : 6/25 ≤ t0h h := by unfold t0h; linarith
    have c : t0h h ≤ 1/4 := Q.t01.le
    nlinarith
  have S : (1/2) * d ≤ Sl (thK K h) (t0h h) d 0 := by
    unfold Sl
    have := mul_le_mul_of_nonneg_right c2 d0
    have : 0 ≤ 4*(t0h h)^2*(d^2+d*0+0^2) := by positivity
    linarith
  have := mul_le_mul_of_nonneg_left S d0
  nlinarith

lemma branch_under (P : HP K h T) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    |Vs (thK K h) (t0h h) x| ≤ 3 * sqrt (Dx (thK K h) h x) ∧
    |Ws (thK K h) (t0h h) x| ≤ 3 * sqrt (Dx (thK K h) h x) := by
  have Q := P.pre
  have tm : t0h h ∈ Icc 0 (t0h h) := right_mem_Icc.2 Q.t00
  have sq := sqrtD_ge (thK K h) x P.h0
  rcases le_total x (thK K h) with hl | hl
  · have a := VsWs_abs_left Q tm hx hl
    have d2 := d_sq_t0 P hx hl
    have d0 := (dd_unit Q tm hx).1
    have : 2 * dd (thK K h) (t0h h) x ≤ 3 * sqrt (Dx (thK K h) h x) := by
      have D0 : 0 ≤ Dx (thK K h) h x := by unfold Dx; positivity
      have le : (2 * dd (thK K h) (t0h h) x)^2 ≤ (3 * sqrt (Dx (thK K h) h x))^2 := by
        rw [mul_pow, mul_pow, sq_sqrt D0]
        have : thK K h - x ≤ Dx (thK K h) h x := by
          unfold Dx; nlinarith [le_max_left (thK K h - x) 0, sq_nonneg h]
        nlinarith
      exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) le
    exact ⟨a.1.trans this, a.2.trans this⟩
  · have a := VsWs_abs_left Q.flip tm (x := 1-x) (by linarith) (by linarith)
    have d1 := dd_le (Q.flip.par tm) (x := 1-x) (by linarith)
    have e : 1 - thK K h = K*h^2 := by unfold thK; ring
    have Kh := P.Kh
    have h1 := P.h1
    have h0 := P.h0
    have : 2 * dd (1 - thK K h) (t0h h) (1-x) ≤ 3 * sqrt (Dx (thK K h) h x) := by
      have h2 : h^2 ≤ 1/10000000 * h := by
        rw [pow_two]; exact mul_le_mul_of_nonneg_right h1 h0.le
      rw [e] at d1 ⊢
      linarith
    rw [Vs_sym (thK K h), Ws_sym (thK K h)]
    exact ⟨a.2.trans this, a.1.trans this⟩

lemma barrier (P : HP K h T) : ∃ M1 : ℕ, ∀ M : ℕ, M1 ≤ M → ∀ s : Sol M (thK K h) T,
    ∀ t ∈ Icc (t0h h) T, ∀ i ≤ M, |s.V i t| ≤ Hb (thK K h) h t ((i:ℝ)/M)
      ∧ |s.W i t| ≤ Hb (thK K h) h t ((i:ℝ)/M) := by
  have Q := P.pre
  have h0 := P.h0
  have h1 := P.h1
  obtain ⟨Cv, Cv0, HV⟩ := value_err Q
  refine ⟨⌈max (Cv/(100*h)) (1/h^2)⌉₊ + 8, fun M hM => ?_⟩
  set θ := thK K h with hθ
  intro s
  have M8 : 8 ≤ M := by omega
  have M0 : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have Mbig : max (Cv/(100*h)) (1/h^2) ≤ (M:ℝ) := by
    refine (Nat.le_ceil _).trans ?_
    exact_mod_cast (show ⌈max (Cv/(100*h)) (1/h^2)⌉₊ ≤ M by omega)
  have CvM : Cv/M ≤ 100*h := by
    have := (le_max_left _ _).trans Mbig
    rw [div_le_iff₀ (by positivity)] at this
    rw [div_le_iff₀ M0]; linarith
  have Mh : 1/(M:ℝ) ≤ h^2 := by
    have := (le_max_right _ _).trans Mbig
    rw [div_le_iff₀ (pow_pos h0 2)] at this
    rw [div_le_iff₀ M0]; linarith
  set e : Bool × Bool × Fin (M+1) → ℝ → ℝ := fun q t =>
    (if q.1 then 1 else -1) * (if q.2.1 then s.W q.2.2.val t else s.V q.2.2.val t) with he
  set x : ℕ → ℝ := fun i => (i:ℝ)/M with hx
  have t00 := Q.t00
  have main : ∀ q, ∀ t ∈ Icc (t0h h) T, e q t - Hb θ h t (x q.2.2.val) ≤ 0 := by
    refine vector_le_zero' (C := 100*M) (by positivity)
      (v := fun q t => e q t - Hb θ h t (x q.2.2.val))
      (v' := fun q t => (if q.1 then 1 else -1) * (if q.2.1 then
          FW M (fun j => s.V j t) (fun j => s.W j t) q.2.2.val
        else FV M (fun j => s.V j t) (fun j => s.W j t) q.2.2.val) - 100) ?_ ?_ ?_
    · intro q t ht
      have hj : q.2.2.val ≤ M := Nat.lt_succ_iff.1 q.2.2.2
      have d := s.deriv_on (a := t0h h) (b := T) t00 le_rfl hj ht
      have hH : HasDerivAt (fun t => Hb θ h t (x q.2.2.val)) 100 t := by
        unfold Hb
        have := (((hasDerivAt_id t).sub_const (t0h h)).const_mul 100).const_add (4 * sqrt (Dx θ h (x q.2.2.val)))
        simpa using this
      refine HasDerivWithinAt.sub (HasDerivWithinAt.const_mul _ ?_) hH.hasDerivWithinAt
      cases h : q.2.1
      · simp only [Bool.false_eq_true, if_false]; exact d.1
      · simp only [if_true]; exact d.2
    · intro q
      have hj : q.2.2.val ≤ M := Nat.lt_succ_iff.1 q.2.2.2
      have x0 : 0 ≤ x q.2.2.val := by simp only [hx]; positivity
      have x1 : x q.2.2.val ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hj) M0.le
      have a := HV M M8 T P.tT s (t0h h) (right_mem_Icc.2 t00) _ hj
      have b := branch_under P x0 x1
      have sq := sqrtD_ge θ (x q.2.2.val) h0
      have H0 : Hb θ h (t0h h) (x q.2.2.val) = 4 * sqrt (Dx θ h (x q.2.2.val)) := by
        unfold Hb; ring
      have key : ∀ u v : ℝ, |u - v| ≤ Cv/M → |v| ≤ 3 * sqrt (Dx θ h (x q.2.2.val)) →
          |u| ≤ 4 * sqrt (Dx θ h (x q.2.2.val)) := by
        intro u v h1 h2
        have := abs_add_le (u-v) v
        rw [sub_add_cancel] at this
        linarith
      have V := key _ _ a.1 (by unfold vs; exact b.1)
      have W := key _ _ a.2 (by unfold ws; exact b.2)
      have : |e q (t0h h)| ≤ Hb θ h (t0h h) (x q.2.2.val) := by
        rw [H0]
        simp only [he]
        rw [abs_mul]
        have s1 : |(if q.1 then (1:ℝ) else -1)| = 1 := by split <;> simp
        rw [s1, one_mul]
        split <;> assumption
      have := (le_abs_self _).trans this
      linarith
    · intro t ht q hpos
      obtain ⟨sg, b, k⟩ := q
      set i := k.val with hik
      have hi : i ≤ M := Nat.lt_succ_iff.1 k.2
      set S := ∑ q, max (e q t - Hb θ h t (x q.2.2.val)) 0 with hS
      have S0 : 0 ≤ S := sum_nonneg fun _ _ => le_max_right _ _
      have leS : ∀ q, e q t - Hb θ h t (x q.2.2.val) ≤ S := fun q =>
        (le_max_left _ _).trans (single_le_sum (f := fun q => max (e q t - Hb θ h t (x q.2.2.val)) 0)
          (fun _ _ => le_max_right _ _) (mem_univ q))
      have tin : t ∈ Icc 0 T := ⟨t00.trans ht.1, ht.2⟩
      have bnd := fun j => s.bound t tin j
      have absj : ∀ j ≤ M, |s.V j t| ≤ Hb θ h t (x j) + S ∧ |s.W j t| ≤ Hb θ h t (x j) + S := by
        intro j hj
        have one : ∀ c : Bool, |e (true, c, ⟨j, by omega⟩) t| ≤ Hb θ h t (x j) + S := by
          intro c
          have a := leS (true, c, ⟨j, by omega⟩)
          have b := leS (false, c, ⟨j, by omega⟩)
          have n : e (false, c, ⟨j, by omega⟩) t = - e (true, c, ⟨j, by omega⟩) t := by
            simp only [he, if_true, Bool.false_eq_true, if_false]; ring
          simp only [n] at b
          exact abs_le.2 ⟨by linarith, by linarith⟩
        have a := one false
        have c := one true
        simp only [he, if_true, Bool.false_eq_true, if_false, one_mul] at a c
        exact ⟨a, c⟩
      set sign : ℝ := if sg then 1 else -1 with hsign
      have sg1 : sign = 1 ∨ sign = -1 := by rw [hsign]; split <;> simp
      set H : ℕ → ℝ := fun j => Hb θ h t (x j) with hH
      have H0 : ∀ j, 0 ≤ H j := fun j => by
        simp only [hH, Hb]
        have := sqrt_nonneg (Dx θ h (x j))
        linarith [ht.1]
      have iM : (i:ℝ) ≤ M := by exact_mod_cast hi
      have i0 : (0:ℝ) ≤ i := Nat.cast_nonneg _
      -- jumps
      have jump : ∀ (Z : ℕ → ℝ), (∀ j ≤ M, |Z j| ≤ H j + S) → (∀ j, |Z j| ≤ 2) → H i < sign * Z i →
          ∀ (j : ℕ), j ≤ M → sign * (Z j - Z i) ≤ max (H j - H i) 0 + S ∧ sign * (Z j - Z i) ≤ 4 := by
        intro Z hZ hZ2 hi' j hj
        have a : sign * Z j ≤ |Z j| := by
          rcases sg1 with h | h <;> rw [h]
          · rw [one_mul]; exact le_abs_self _
          · rw [neg_one_mul]; exact neg_le_abs _
        constructor
        · have := hZ j hj
          have := le_max_left (H j - H i) 0
          rw [mul_sub]; linarith
        · have b : sign * Z i ≥ -2 := by
            have := abs_le.1 (hZ2 i)
            rcases sg1 with h | h <;> rw [h] <;> linarith
          rw [mul_sub]; linarith [hZ2 j, H0 i, hZ2 i]
      -- left jump
      have left : ∀ (Z : ℕ → ℝ), (∀ j ≤ M, |Z j| ≤ H j + S) → (∀ j, |Z j| ≤ 2) → H i < sign * Z i →
          ∀ r : ℝ, 0 ≤ r → r ≤ 4 → r ≤ 2 * H (i-1) + 2*S →
          (i:ℝ) * r * (sign * (Z (i-1) - Z i)) ≤ 23 + 40*M*S := by
        intro Z hZ hZ2 hi' r r0 r4 rH
        rcases Nat.eq_zero_or_pos i with hz | hz
        · rw [hz]; simp; positivity
        have im : i-1 ≤ M := by omega
        have j := (jump Z hZ hZ2 hi' (i-1) im).1
        have c1 : ((i-1 : ℕ):ℝ) = (i:ℝ) - 1 := by rw [Nat.cast_sub hz]; simp
        have xx : x (i-1) = x i - 1/M := by simp only [hx, c1]; ring
        have xle : x (i-1) ≤ x i := by rw [xx]; have : 0 ≤ 1/(M:ℝ) := by positivity
                                       linarith
        have Hle : H i ≤ H (i-1) := Hb_anti θ h t xle
        set ΔH := H (i-1) - H i with hΔ
        have Δ0 : 0 ≤ ΔH := by linarith
        rw [max_eq_left Δ0] at j
        set a := sqrt (Dx θ h (x i)) with ha
        set c := sqrt (Dx θ h (x (i-1))) with hc
        have a200 := sqrtD_ge θ (x i) h0
        rw [← ha] at a200
        have a0 : 0 < a := by linarith
        have Dd : Dx θ h (x (i-1)) ≤ Dx θ h (x i) + 1/M := by
          unfold Dx
          have : max (θ - x (i-1)) 0 ≤ max (θ - x i) 0 + 1/M := by
            have n : 0 ≤ 1/(M:ℝ) := by positivity
            refine max_le ?_ (add_nonneg (le_max_right _ _) n)
            rw [xx]; linarith [le_max_left (θ - x i) 0]
          linarith
        have D0 : ∀ y, 0 ≤ Dx θ h y := fun y => by unfold Dx; positivity
        have a2 : a^2 = Dx θ h (x i) := sq_sqrt (D0 _)
        have c2 : c^2 = Dx θ h (x (i-1)) := sq_sqrt (D0 _)
        have c0 : 0 ≤ c := sqrt_nonneg _
        have ac : a ≤ c := sqrt_le_sqrt (Dx_anti θ h xle)
        have diff : (c - a) * (2*a) ≤ 1/M := by
          have : (c-a)*(c+a) ≤ 1/M := by nlinarith
          exact le_trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) this
        have ca : c ≤ 1001/1000 * a := by
          have : 1/(M:ℝ) ≤ a^2/40000 := by
            refine Mh.trans ?_
            have := pow_le_pow_left₀ (by positivity) a200 2
            nlinarith
          nlinarith
        have eH : ΔH = 4*(c - a) := by
          simp only [hΔ, hH, Hb, ← ha, ← hc]; ring
        have th : 100*(t - t0h h) ≤ 3/2*a := by
          have := P.len
          linarith [ht.2]
        have Hm : H (i-1) ≤ 56/10 * a := by
          simp only [hH, Hb, ← hc]; linarith
        have main1 : (i:ℝ) * (2 * H (i-1)) * ΔH ≤ 23 := by
          have p1 : (i:ℝ) * ΔH ≤ 2/a := by
            rw [le_div_iff₀ a0, eH]
            have q := mul_le_mul_of_nonneg_left diff (show 0 ≤ 2*(i:ℝ) by positivity)
            have r' : 2*(i:ℝ)*(1/M) ≤ 2 := by
              rw [mul_one_div, div_le_iff₀ M0]; linarith
            nlinarith
          have p2 : (i:ℝ) * (2 * H (i-1)) * ΔH = (2 * H (i-1)) * ((i:ℝ) * ΔH) := by ring
          rw [p2]
          refine (mul_le_mul (mul_le_mul_of_nonneg_left Hm zero_le_two) p1
            (mul_nonneg i0 Δ0) (by positivity)).trans ?_
          rw [show 2 * (56/10 * a) * (2/a) = 224/10 by field_simp; ring]
          norm_num
        have Δ4 : ΔH ≤ 8 := by
          have : c ≤ 2 := by
            have : Dx θ h (x (i-1)) ≤ 2^2 := by
              unfold Dx
              have xm : 0 ≤ x (i-1) := by simp only [hx]; positivity
              have : max (θ - x (i-1)) 0 ≤ 1 := max_le (by linarith [Q.θ1]) zero_le_one
              have : h^2 ≤ (1/10000000)^2 := pow_le_pow_left₀ h0.le h1 2
              nlinarith
            have := sqrt_le_sqrt this
            rwa [sqrt_sq zero_le_two] at this
          rw [eH]; linarith
        have t1 : (i:ℝ) * r * (sign * (Z (i-1) - Z i)) ≤ (i:ℝ) * r * ΔH + (i:ℝ) * r * S := by
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left j (mul_nonneg i0 r0)
        have t2 : (i:ℝ) * r * S ≤ 4*M*S := by
          refine mul_le_mul_of_nonneg_right ?_ S0
          exact (mul_le_mul iM r4 r0 M0.le).trans (le_of_eq (by ring))
        have t3 : (i:ℝ) * r * ΔH ≤ (i:ℝ) * (2 * H (i-1)) * ΔH + (i:ℝ) * (2*S) * ΔH := by
          rw [← add_mul, ← mul_add]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left rH i0) Δ0
        have t4 : (i:ℝ) * (2*S) * ΔH ≤ 16*M*S := by
          have : (i:ℝ) * ΔH ≤ M*8 := mul_le_mul iM Δ4 Δ0 M0.le
          have := mul_le_mul_of_nonneg_left this (show 0 ≤ 2*S by linarith)
          nlinarith
        have : 0 ≤ (M:ℝ)*S := mul_nonneg M0.le S0
        linarith
      have right : ∀ (Z : ℕ → ℝ), (∀ j ≤ M, |Z j| ≤ H j + S) → (∀ j, |Z j| ≤ 2) → H i < sign * Z i →
          ∀ r : ℝ, 0 ≤ r → r ≤ 4 → ((M:ℝ)-i) * r * (sign * (Z (i+1) - Z i)) ≤ 4*M*S := by
        intro Z hZ hZ2 hi' r r0 r4
        rcases hi.lt_or_eq with hz | hz
        swap
        · rw [hz]; simp; positivity
        have j := (jump Z hZ hZ2 hi' (i+1) (by omega)).1
        have Hle : H (i+1) ≤ H i := by
          refine Hb_anti θ h t ?_
          simp only [hx]
          exact div_le_div_of_nonneg_right (by push_cast; linarith) M0.le
        rw [max_eq_right (by linarith), zero_add] at j
        have Mi : 0 ≤ (M:ℝ)-i := by linarith
        refine (mul_le_mul_of_nonneg_left j (mul_nonneg Mi r0)).trans (mul_le_mul_of_nonneg_right ?_ S0)
        exact (mul_le_mul (show (M:ℝ)-i ≤ M by linarith) r4 r0 M0.le).trans (le_of_eq (by ring))
      have own : H i < sign * (if b then s.W i t else s.V i t) := by
        have : e (sg, b, k) t - Hb θ h t (x k.val) > 0 := hpos
        simp only [he] at this
        rw [← hik, ← hsign] at this
        simp only [hH]; linarith
      have p4 : ∀ j l : ℕ, pos (s.W j t - s.V l t) ≤ 4 := fun j l => pos_le_four (bnd j).2 (bnd l).1
      have q4 : ∀ j l : ℕ, pos (s.V j t - s.W l t) ≤ 4 := fun j l => pos_le_four (bnd j).1 (bnd l).2
      have pH : ∀ j ≤ M, pos (s.W j t - s.V j t) ≤ 2 * H j + 2*S := by
        intro j hj
        have a := absj j hj
        refine pos_le ?_ (by have := H0 j; linarith)
        have c := abs_le.1 a.1
        have d := abs_le.1 a.2
        simp only [hH]; linarith [c.1, d.2]
      have SM : 0 ≤ (M:ℝ)*S := mul_nonneg M0.le S0
      have M1' : (1:ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
      have S1 : S ≤ M*S := le_mul_of_one_le_left S0 M1'
      show sign * (if b then FW M (fun j => s.V j t) (fun j => s.W j t) i
          else FV M (fun j => s.V j t) (fun j => s.W j t) i) - 100 ≤ 100*(M:ℝ)*S
      cases hb : b
      · rw [hb] at own
        simp only [Bool.false_eq_true, if_false] at own ⊢
        have Zb : ∀ j ≤ M, |s.V j t| ≤ H j + S := fun j hj => (absj j hj).1
        have Z2 : ∀ j, |s.V j t| ≤ 2 := fun j => (bnd j).1
        have im : i-1 ≤ M := by omega
        have rH : pos (s.W (i-1) t - s.V (i-1) t) ≤ 2 * H (i-1) + 2*S := pH _ im
        have A := left (fun j => s.V j t) Zb Z2 own _ (pos_nonneg _) (p4 _ _) rH
        have B := right (fun j => s.V j t) Zb Z2 own _ (pos_nonneg _) (q4 i i)
        have src : sign * (-(pos (s.V i t - s.W i t))^2/2) ≤ 2*S := by
          rcases sg1 with hs | hs
          · rw [hs, one_mul]
            linarith [sq_nonneg (pos (s.V i t - s.W i t))]
          · have : pos (s.V i t - s.W i t) ≤ S := by
              refine pos_le ?_ S0
              have a := abs_le.1 (absj i hi).2
              rw [hs] at own
              simp only [hH] at own
              linarith [a.1]
            have q := q4 i i
            have := mul_le_mul this q (pos_nonneg _) S0
            rw [hs]; nlinarith
        have e1 : sign * FV M (fun j => s.V j t) (fun j => s.W j t) i
            = sign * (-(pos (s.V i t - s.W i t))^2/2)
              + (i:ℝ) * pos (s.W (i-1) t - s.V (i-1) t) * (sign * (s.V (i-1) t - s.V i t))
              + ((M:ℝ)-i) * pos (s.V i t - s.W i t) * (sign * (s.V (i+1) t - s.V i t)) := by
          unfold FV; ring
        rw [e1]
        linarith
      · rw [hb] at own
        simp only [if_true] at own ⊢
        have Zb : ∀ j ≤ M, |s.W j t| ≤ H j + S := fun j hj => (absj j hj).2
        have Z2 : ∀ j, |s.W j t| ≤ 2 := fun j => (bnd j).2
        have im : i-1 ≤ M := by omega
        have Hle : H i ≤ H (i-1) := by
          refine Hb_anti θ h t ?_
          simp only [hx]
          exact div_le_div_of_nonneg_right (by exact_mod_cast (Nat.sub_le i 1)) M0.le
        have rH : pos (s.W i t - s.V i t) ≤ 2 * H (i-1) + 2*S := (pH _ hi).trans (by linarith)
        have A := left (fun j => s.W j t) Zb Z2 own _ (pos_nonneg _) (p4 _ _) rH
        have B := right (fun j => s.W j t) Zb Z2 own _ (pos_nonneg _) (q4 (i+1) (i+1))
        have src : sign * (-(pos (s.W i t - s.V i t))^2/2) ≤ 2*S := by
          rcases sg1 with hs | hs
          · rw [hs, one_mul]
            linarith [sq_nonneg (pos (s.W i t - s.V i t))]
          · have : pos (s.W i t - s.V i t) ≤ S := by
              refine pos_le ?_ S0
              have a := abs_le.1 (absj i hi).1
              rw [hs] at own
              simp only [hH] at own
              linarith [a.1]
            have q := p4 i i
            have := mul_le_mul this q (pos_nonneg _) S0
            rw [hs]; nlinarith
        have e1 : sign * FW M (fun j => s.V j t) (fun j => s.W j t) i
            = sign * (-(pos (s.W i t - s.V i t))^2/2)
              + (i:ℝ) * pos (s.W i t - s.V i t) * (sign * (s.W (i-1) t - s.W i t))
              + ((M:ℝ)-i) * pos (s.V (i+1) t - s.W (i+1) t) * (sign * (s.W (i+1) t - s.W i t)) := by
          unfold FW; ring
        rw [e1]
        linarith
  intro t ht i hi
  have j : i < M+1 := by omega
  have one : ∀ c : Bool, |e (true, c, ⟨i, j⟩) t| ≤ Hb θ h t (x i) := by
    intro c
    have a := main (true, c, ⟨i, j⟩) t ht
    have b := main (false, c, ⟨i, j⟩) t ht
    have n : e (false, c, ⟨i, j⟩) t = - e (true, c, ⟨i, j⟩) t := by
      simp only [he, if_true, Bool.false_eq_true, if_false]; ring
    simp only [n] at b
    simp only at a b
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have a := one false
  have c := one true
  simp only [he, if_true, Bool.false_eq_true, if_false, one_mul] at a c
  exact ⟨a, c⟩

/-! ## Reflection of a solution -/

def Sol.flip (s : Sol M θ T) (hM : 0 < M) : Sol M (1-θ) T where
  V := fun i t => s.W (M-i) t
  W := fun i t => s.V (M-i) t
  hV := fun i hi t ht => by
    refine (s.hW (M-i) (by omega) t ht).congr_deriv ?_
    have := FV_flip M (fun j => s.V j t) (fun j => s.W j t) (fun j => s.W (M-j) t) (fun j => s.V (M-j) t)
      i hi (fun _ _ => rfl) (fun _ _ => rfl)
    exact this.symm
  hW := fun i hi t ht => by
    refine (s.hV (M-i) (by omega) t ht).congr_deriv ?_
    have := FV_flip M (fun j => s.W (M-j) t) (fun j => s.V (M-j) t) (fun j => s.V j t) (fun j => s.W j t)
      (M-i) (by omega) (fun j hj => by rw [Nat.sub_sub_self hj]) (fun j hj => by rw [Nat.sub_sub_self hj])
    rw [Nat.sub_sub_self hi] at this
    exact this
  V0 := fun i hi => by
    rw [s.W0 (M-i) (by omega), Nat.cast_sub hi]
    have : (M:ℝ) ≠ 0 := by positivity
    field_simp; ring
  W0 := fun i hi => by
    rw [s.V0 (M-i) (by omega), Nat.cast_sub hi]
    have : (M:ℝ) ≠ 0 := by positivity
    field_simp; ring
  bound := fun t ht i => ⟨(s.bound t ht (M-i)).2, (s.bound t ht (M-i)).1⟩

/-! ## Exterior accuracy (section 1.4) -/

/-- left of theta - K h^2/8 the branch is smooth for all t ≤ T -/
lemma ext_reg (θ κ T : ℝ) (θ0 : 0 < θ) (θ1 : θ ≤ 1) (κ0 : 0 < κ) (κ1 : κ ≤ 1) (T1 : T ≤ 1/3)
    {t : ℝ} (ht : t ∈ Icc 0 T) : Reg θ t (κ/2) (θ - κ) where
  θ0 := θ0
  θ1 := θ1
  t0 := ht.1
  t1 := ht.2.trans T1
  m0 := by linarith
  m1 := by linarith
  X := by linarith
  slope := fun x h1 h2 e he => by
    have P : Par θ t := ⟨θ0, θ1, ht.1, ht.2.trans T1⟩
    refine le_trans ?_ (Sl_ge1 P h1 (by linarith) he)
    rw [div_le_div_iff₀ two_pos (by linarith)]
    nlinarith

lemma ext_dt (θ κ T : ℝ) (θ0 : 0 < θ) (θ1 : θ ≤ 1) (κ0 : 0 < κ) (κ1 : κ ≤ 1) (T1 : T ≤ 1/3)
    {c : ℝ} (c0 : 0 ≤ c) {x : ℝ} (hx : 0 ≤ x) (hxθ : x < θ - κ) {t : ℝ} (ht : t ∈ Icc c T) :
    HasDerivWithinAt (fun s => Vs θ s x) (dVs θ t x) (Icc c T) t ∧
    HasDerivWithinAt (fun s => Ws θ s x) (dWs θ t x) (Icc c T) t := by
  have h : x < θ := by linarith
  simp only [Vs, Ws, dVs, dWs, if_pos h.le]
  have tin : ∀ s ∈ Icc c T, s ∈ Icc 0 T := fun s hs => ⟨c0.trans hs.1, hs.2⟩
  have reg := ext_reg θ κ T θ0 θ1 κ0 κ1 T1 (tin t ht)
  have Pt := reg.toPar
  have hdd := dd_t_deriv θ x c T (κ/2) (by linarith) (by linarith) h
    (fun s hs => by
      have r := ext_reg θ κ T θ0 θ1 κ0 κ1 T1 (tin s hs)
      exact ⟨r.toPar, fun y hy => r.slope x (by linarith) hxθ y hy⟩) ht
  set d := dd θ t x with hd
  have d0 : 0 ≤ d := dd_nonneg Pt (by linarith)
  have S0 : Sl θ t d d ≠ 0 := by
    have := reg.slope_self (show -1 < x by linarith) hxθ
    rw [← hd] at this; intro h0; linarith
  have D : 1+2*t*d ≠ 0 := by
    have := mul_nonneg (mul_nonneg zero_le_two Pt.t0) d0; intro h0; linarith
  have xe : x = (θ - d)*(1+2*t*d)^2 := by
    have := (dd_spec Pt (show -1 < x by linarith) h).2.2
    rw [← hd] at this; unfold cF at this; linarith
  set dt := 4 * d * (θ - d) * (1+2*t*d) / Sl θ t d d with hdt
  have hdt' : dt = -(x * pf θ t x * d1 θ t x) := by
    rw [hdt]; unfold pf d1; rw [← hd]
    conv_rhs => rw [xe]
    field_simp
  have hV : HasDerivWithinAt (fun s => -2 * dd θ s x) (-2 * dt) (Icc c T) t := hdd.const_mul (-2)
  have hp : HasDerivWithinAt (fun s => pf θ s x)
      (4/(1+2*t*d)^2 * dt - (pf θ t x)^2/2) (Icc c T) t := by
    have hs : HasDerivWithinAt (fun s : ℝ => 2*s) 2 (Icc c T) t := by
      simpa using (hasDerivWithinAt_id t (Icc c T)).const_mul 2
    have := (hdd.const_mul 4).div ((hs.mul hdd).const_add 1) (by simpa [← hd] using D)
    refine this.congr_deriv ?_
    simp only [Pi.mul_apply, ← hd, ← hdt]
    unfold pf; rw [← hd]; field_simp; ring
  constructor
  · refine hV.congr_deriv ?_
    unfold dVl; rw [hdt']; ring
  · refine (hV.add hp).congr_deriv ?_
    unfold dWl q1; rw [← hd, hdt']; ring

/-- residual and Lipschitz bounds on the exterior, uniformly in t ≤ T -/
lemma ext_resid (θ κ T : ℝ) (θ0 : 0 < θ) (θ1 : θ ≤ 1) (κ0 : 0 < κ) (κ1 : κ ≤ 1) (T1 : T ≤ 1/3) :
    ∃ C L : ℝ, 0 ≤ C ∧ 0 ≤ L ∧ ∀ M : ℕ, 8 ≤ M → ∀ t ∈ Icc 0 T, ∀ i ≤ M, (i:ℝ)/M + 1/M < θ - κ →
      |dVs θ t ((i:ℝ)/M) - FV M (vs M θ t) (ws M θ t) i| ≤ C/M ∧
      |dWs θ t ((i:ℝ)/M) - FW M (vs M θ t) (ws M θ t) i| ≤ C/M ∧
      (∀ j k : ℕ, j ≤ i+1 → k ≤ i+1 → j ≤ k+1 → k ≤ j+1 →
        |vs M θ t j - vs M θ t k| ≤ L/M ∧ |ws M θ t j - ws M θ t k| ≤ L/M) ∧
      pos (vs M θ t i - ws M θ t i) = 0 := by
  set m := κ/2 with hm
  have m0 : 0 < m := by rw [hm]; linarith
  set B := 3 * Bm m with hB
  have Bm0 : 0 ≤ Bm m := by unfold Bm; positivity
  have B0 : 0 ≤ B := by rw [hB]; linarith
  refine ⟨2*B^2, 6/m, by positivity, by positivity, fun M hM t ht i hi hx => ?_⟩
  have Mr : (8:ℝ) ≤ M := by exact_mod_cast hM
  have M0 : (0:ℝ) < M := by linarith
  set δ : ℝ := 1/M with hδ
  have δ0 : 0 < δ := by rw [hδ]; positivity
  have δ4 : δ ≤ 1/4 := by rw [hδ, div_le_div_iff₀ M0 (by norm_num)]; linarith
  have reg := ext_reg θ κ T θ0 θ1 κ0 κ1 T1 ht
  rw [← hm] at reg
  have Pt := reg.toPar
  set x := (i:ℝ)/M with hxd
  have x0 : (0:ℝ) ≤ x := by positivity
  have bb : ∀ y ∈ Ioo (-1) (θ-κ), |-2 * d1 θ t y| ≤ B ∧ |-2 * d2 θ t y| ≤ B ∧ |-2 * d3 θ t y| ≤ B
      ∧ |-2 * d1 θ t y + q1 θ t y| ≤ B ∧ |-2 * d2 θ t y + q2 θ t y| ≤ B
      ∧ |-2 * d3 θ t y + q3 θ t y| ≤ B ∧ |pf θ t y| ≤ B ∧ |q1 θ t y| ≤ B ∧ |q2 θ t y| ≤ B := by
    intro y hy
    obtain ⟨a, b, c, d, e, f, g⟩ := branch_bounds reg hy.1 hy.2
    have two : ∀ z : ℝ, |z| ≤ Bm m → |-2*z| ≤ 2 * Bm m := fun z hz => by
      rw [abs_mul]; norm_num; linarith
    have sm : ∀ u v : ℝ, |u| ≤ Bm m → |v| ≤ Bm m → |-2*u + v| ≤ B := fun u v hu hv =>
      (abs_add_le _ _).trans (by rw [hB]; linarith [two u hu])
    refine ⟨(two _ e).trans (by rw [hB]; linarith), (two _ f).trans (by rw [hB]; linarith),
      (two _ g).trans (by rw [hB]; linarith), sm _ _ e b, sm _ _ f c, sm _ _ g d,
      a.trans (by rw [hB]; linarith), b.trans (by rw [hB]; linarith), c.trans (by rw [hB]; linarith)⟩
  have h0X : 0 ≤ θ - κ := by linarith
  have h1X : θ - κ ≤ 1 := by linarith
  have TV := residual_taylor (hi := θ-κ) (B := B) (δ := δ) (σ := δ)
    (f := fun y => -2 * dd θ t y) (f1 := fun y => -2 * d1 θ t y) (f2 := fun y => -2 * d2 θ t y)
    (f3 := fun y => -2 * d3 θ t y) (p := pf θ t) (p1 := q1 θ t) (p2 := q2 θ t)
    (fun y hy => (dd_deriv reg hy.1 hy.2).const_mul _) (fun y hy => (d1_deriv reg hy.1 hy.2).const_mul _)
    (fun y hy => (d2_deriv reg hy.1 hy.2).const_mul _) (fun y hy => pf_deriv reg hy.1 hy.2)
    (fun y hy => q1_deriv reg hy.1 hy.2)
    (fun y hy => by
      obtain ⟨a, b, c, -, -, -, g, h, i⟩ := bb y hy
      exact ⟨a, b, c, g, h, i⟩) δ0 δ4 (Or.inr rfl) h1X h0X
    (fun x => x * (pf θ t (x-δ) * ((-2 * dd θ t x - -2 * dd θ t (x-δ))/δ) - pf θ t x * (-2 * d1 θ t x)))
    (fun _ => rfl)
  have TW := residual_taylor (hi := θ-κ) (B := B) (δ := δ) (σ := 0)
    (f := fun y => -2 * dd θ t y + pf θ t y) (f1 := fun y => -2 * d1 θ t y + q1 θ t y)
    (f2 := fun y => -2 * d2 θ t y + q2 θ t y) (f3 := fun y => -2 * d3 θ t y + q3 θ t y)
    (p := pf θ t) (p1 := q1 θ t) (p2 := q2 θ t)
    (fun y hy => ((dd_deriv reg hy.1 hy.2).const_mul _).add (pf_deriv reg hy.1 hy.2))
    (fun y hy => ((d1_deriv reg hy.1 hy.2).const_mul _).add (q1_deriv reg hy.1 hy.2))
    (fun y hy => ((d2_deriv reg hy.1 hy.2).const_mul _).add (q2_deriv reg hy.1 hy.2))
    (fun y hy => pf_deriv reg hy.1 hy.2) (fun y hy => q1_deriv reg hy.1 hy.2)
    (fun y hy => by
      obtain ⟨-, -, -, a, b, c, g, h, i⟩ := bb y hy
      exact ⟨a, b, c, g, h, i⟩) δ0 δ4 (Or.inl rfl) h1X h0X
    (fun x => x * (pf θ t (x-0) * (((-2 * dd θ t x + pf θ t x) - (-2 * dd θ t (x-δ) + pf θ t (x-δ)))/δ)
      - pf θ t x * (-2 * d1 θ t x + q1 θ t x))) (fun _ => rfl)
  have xi : ((i-1 : ℕ):ℝ)/M = x - δ ∨ i = 0 := by
    rcases Nat.eq_zero_or_pos i with h | h
    · exact Or.inr h
    · left; rw [hxd, hδ, Nat.cast_sub h]; push_cast; ring
  have xs : ((i+1 : ℕ):ℝ)/M = x + δ := by rw [hxd, hδ]; push_cast; ring
  have left : ∀ y : ℝ, y ≤ θ → Vs θ t y = -2 * dd θ t y ∧ Ws θ t y = -2 * dd θ t y + pf θ t y :=
    fun y hy => by simp only [Vs, Ws, if_pos hy, and_self]
  have q0 : ∀ y : ℝ, -1 < y → y ≤ θ → pos (Vs θ t y - Ws θ t y) = 0 ∧ pos (Ws θ t y - Vs θ t y) = pf θ t y := by
    intro y a b
    rw [(left y b).1, (left y b).2]
    have p := (pf_bounds Pt a).1
    rw [show -2 * dd θ t y - (-2 * dd θ t y + pf θ t y) = -(pf θ t y) by ring,
      show -2 * dd θ t y + pf θ t y - -2 * dd θ t y = pf θ t y by ring]
    exact ⟨pos_of_nonpos (by linarith), pos_of_nonneg p⟩
  have xlt : x < θ - κ := by linarith
  have xθ : x ≤ θ := by linarith
  have qi : pos (vs M θ t i - ws M θ t i) = 0 := (q0 x (by linarith) xθ).1
  have qs : pos (vs M θ t (i+1) - ws M θ t (i+1)) = 0 := by
    unfold vs ws; rw [xs]; exact (q0 _ (by linarith) (by linarith)).1
  have im : (i:ℝ) * pos (ws M θ t (i-1) - vs M θ t (i-1)) * (vs M θ t (i-1) - vs M θ t i)
        = (i:ℝ) * pf θ t (x-δ) * (Vs θ t (x-δ) - Vs θ t x) ∧
      (i:ℝ) * pos (ws M θ t i - vs M θ t i) * (ws M θ t (i-1) - ws M θ t i)
        = (i:ℝ) * pf θ t x * (Ws θ t (x-δ) - Ws θ t x) := by
    rcases xi with h | h
    · have mδ : -1 < x - δ := by linarith
      constructor
      · unfold vs ws; rw [h, ← hxd, (q0 _ mδ (by linarith)).2]
      · unfold vs ws; rw [h, ← hxd, (q0 x (by linarith) xθ).2]
    · rw [h]; simp
  have iM : (i:ℝ) = x * M := by rw [hxd]; field_simp
  have dt : dVs θ t x = dVl θ t x ∧ dWs θ t x = dWl θ t x := by
    simp only [dVs, dWs, if_pos xθ, and_self]
  have m1 : x - δ ≤ θ := by linarith
  have Mδ : (M:ℝ) = 1/δ := by rw [hδ, one_div_one_div]
  have e : 2*B^2*δ = 2*B^2/M := by rw [hδ]; ring
  refine ⟨?_, ?_, ?_, qi⟩
  · have f : dVs θ t x - FV M (vs M θ t) (ws M θ t) i
        = x * (pf θ t (x-δ) * ((-2 * dd θ t x - -2 * dd θ t (x-δ))/δ) - pf θ t x * (-2 * d1 θ t x)) := by
      unfold FV
      rw [qi, im.1, dt.1, (left _ m1).1, (left _ xθ).1]
      unfold dVl
      rw [iM, Mδ]; field_simp; ring
    rw [f, ← e]
    exact TV.1 x x0 xlt
  · have pi : pos (ws M θ t i - vs M θ t i) = pf θ t x := (q0 x (by linarith) xθ).2
    have f : dWs θ t x - FW M (vs M θ t) (ws M θ t) i
        = x * (pf θ t (x-0) * (((-2 * dd θ t x + pf θ t x) - (-2 * dd θ t (x-δ) + pf θ t (x-δ)))/δ)
            - pf θ t x * (-2 * d1 θ t x + q1 θ t x)) := by
      unfold FW
      rw [qs, im.2, pi, dt.2, (left _ m1).2, (left _ xθ).2]
      unfold dWl
      rw [sub_zero, iM, Mδ]; field_simp; ring
    rw [f, ← e]
    exact TW.1 x x0 xlt
  · intro j k hj hk hjk hkj
    have inX : ∀ j ≤ i+1, (j:ℝ)/M < θ - κ := by
      intro j hj
      refine lt_of_le_of_lt (div_le_div_of_nonneg_right (show (j:ℝ) ≤ ((i+1 : ℕ):ℝ) by exact_mod_cast hj) M0.le) ?_
      rw [xs]; exact hx
    have a := inX j hj
    have b := inX k hk
    have j0 : (0:ℝ) ≤ (j:ℝ)/M := by positivity
    have k0 : (0:ℝ) ≤ (k:ℝ)/M := by positivity
    have dj := dd_nonneg Pt (show -1 < (j:ℝ)/M by linarith)
    have dk := dd_nonneg Pt (show -1 < (k:ℝ)/M by linarith)
    have S := reg.slope ((j:ℝ)/M) (by linarith) a _ dk
    have l := dd_lip Pt m0 (show -1 < (j:ℝ)/M by linarith) (by linarith : (j:ℝ)/M ≤ θ)
      (show -1 < (k:ℝ)/M by linarith) (by linarith : (k:ℝ)/M ≤ θ) S
    have dist : |(j:ℝ)/M - (k:ℝ)/M| ≤ δ := by
      rw [← sub_div, abs_div, abs_of_pos M0, hδ]
      refine div_le_div_of_nonneg_right ?_ M0.le
      have c1 : (j:ℝ) ≤ k+1 := by exact_mod_cast hjk
      have c2 : (k:ℝ) ≤ j+1 := by exact_mod_cast hkj
      rw [abs_le]; constructor <;> linarith
    have l' : |dd θ t ((j:ℝ)/M) - dd θ t ((k:ℝ)/M)| ≤ δ/m :=
      l.trans (div_le_div_of_nonneg_right dist m0.le)
    have pl : |pf θ t ((j:ℝ)/M) - pf θ t ((k:ℝ)/M)| ≤ 4 * (δ/m) := by
      have Dj := den_ge Pt (show -1 < (j:ℝ)/M by linarith)
      have Dk := den_ge Pt (show -1 < (k:ℝ)/M by linarith)
      set u := dd θ t ((j:ℝ)/M) with hu
      set v := dd θ t ((k:ℝ)/M) with hv
      have eq : pf θ t ((j:ℝ)/M) - pf θ t ((k:ℝ)/M) = 4 * (u - v) / ((1+2*t*u) * (1+2*t*v)) := by
        unfold pf; rw [← hu, ← hv, div_sub_div _ _ (by linarith) (by linarith)]; congr 1; ring
      rw [eq, abs_div, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4),
        abs_of_nonneg (show 0 ≤ (1+2*t*u) * (1+2*t*v) from mul_nonneg (by linarith) (by linarith))]
      refine (div_le_self (mul_nonneg (by norm_num) (abs_nonneg _))
        (one_le_mul_of_one_le_of_one_le Dj Dk)).trans (mul_le_mul_of_nonneg_left l' (by norm_num))
    have v2 : |-2 * dd θ t ((j:ℝ)/M) - -2 * dd θ t ((k:ℝ)/M)| ≤ 2 * (δ/m) := by
      rw [show -2 * dd θ t ((j:ℝ)/M) - -2 * dd θ t ((k:ℝ)/M)
        = -2 * (dd θ t ((j:ℝ)/M) - dd θ t ((k:ℝ)/M)) by ring, abs_mul]
      norm_num; linarith
    have eL : 6/m/M = 6 * (δ/m) := by rw [hδ]; ring
    have δm : 0 ≤ δ/m := div_nonneg δ0.le m0.le
    have lj := left ((j:ℝ)/M) (by linarith)
    have lk := left ((k:ℝ)/M) (by linarith)
    unfold vs ws
    rw [lj.1, lj.2, lk.1, lk.2, eL]
    constructor
    · linarith
    · rw [show -2 * dd θ t ((j:ℝ)/M) + pf θ t ((j:ℝ)/M) - (-2 * dd θ t ((k:ℝ)/M) + pf θ t ((k:ℝ)/M))
        = (-2 * dd θ t ((j:ℝ)/M) - -2 * dd θ t ((k:ℝ)/M))
          + (pf θ t ((j:ℝ)/M) - pf θ t ((k:ℝ)/M)) by ring]
      refine (abs_add_le _ _).trans ?_
      linarith

end Lin

/-! ### Part 8 -/
set_option linter.all false
set_option maxHeartbeats 1000000

namespace Lin

open Set Real Finset Filter
open scoped Topology

variable {θ t0 t T h K : ℝ} {M : ℕ}

/-! ## Exterior accuracy (section 1.4) -/

set_option maxHeartbeats 20000000 in
lemma ext_left (θ κ T t0 Λ lam C0 : ℝ) (θ0 : 0 < θ) (θ1 : θ ≤ 1) (κ0 : 0 < κ) (κ1 : κ ≤ 1)
    (T1 : T ≤ 1/3) (t00 : 0 ≤ t0) (t0T : t0 ≤ T) (C00 : 0 ≤ C0) (Λ0 : 0 ≤ Λ) (lam0 : 0 ≤ lam)
    (hlam : 2*Λ ≤ lam) (hsmall : lam*(T-t0) < κ) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ M : ℕ in atTop, ∀ s : Sol M θ T,
      (∀ i ≤ M, |s.V i t0 - vs M θ t0 i| ≤ C0/M ∧ |s.W i t0 - ws M θ t0 i| ≤ C0/M) →
      (∀ t ∈ Icc t0 T, ∀ i ≤ M, θ - 2*κ - 1/M ≤ (i:ℝ)/M → (i:ℝ)/M ≤ θ - κ + 1/M →
        qz (fun j => s.V j t) (fun j => s.W j t) i ≤ Λ) →
      ∀ t ∈ Icc t0 T, ∀ i ≤ M, (i:ℝ)/M ≤ θ - 2*κ →
        |s.V i t - vs M θ t i| ≤ C/M ∧ |s.W i t - ws M θ t i| ≤ C/M := by
  have κ2 : 0 < κ/2 := by linarith
  obtain ⟨Cr, L, Cr0, L0, HR⟩ := ext_resid θ (κ/2) T θ0 θ1 κ2 (by linarith) T1
  set K0 := 30 + 20*L with hK0
  set C1 := K0 + 1 with hC1
  set C2 := C0 + Cr with hC2
  have K00 : 0 ≤ K0 := by rw [hK0]; linarith
  have C10 : 0 ≤ C1 := by rw [hC1]; linarith
  have C20 : 0 ≤ C2 := by linarith
  set Ce := exp (C1*(T-t0)) * (C2 + 10) with hCe
  refine ⟨Ce, by positivity, ?_⟩
  set c := κ - lam*(T-t0) with hc
  have c0 : 0 < c := by linarith
  have decay : ∀ᶠ M : ℕ in atTop, exp ((M:ℝ) * (lam*(T-t0) - κ)) ≤ 1/M := by
    have lim := tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have : Tendsto (fun M : ℕ => c * (M:ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop c0
    have l2 := lim.comp this
    have ev := l2.eventually (gt_mem_nhds c0)
    filter_upwards [ev, eventually_gt_atTop 0] with M h hM
    have M0 : (0:ℝ) < M := by exact_mod_cast hM
    simp only [Function.comp, pow_one] at h
    have e : (M:ℝ) * (lam*(T-t0) - κ) = -(c*M) := by rw [hc]; ring
    rw [e, le_div_iff₀ M0]
    have := mul_lt_mul_of_pos_left h (show 0 < 1/c by positivity)
    have e2 : 1/c * (c * (M:ℝ) * exp (-(c*M))) = exp (-(c*M)) * M := by field_simp
    have e3 : 1/c * c = 1 := by field_simp
    rw [e2, e3] at this
    exact this.le
  have big : ∀ᶠ M : ℕ in atTop, 8 ≤ M ∧ 4/κ ≤ (M:ℝ) :=
    (eventually_ge_atTop 8).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop _)
  filter_upwards [decay, big] with M dec hb s init hq t ht i hi hx
  obtain ⟨M8, Mκ⟩ := hb
  have M0 : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have Mi : 1/(M:ℝ) ≤ κ/4 := by
    rw [div_le_iff₀ κ0] at Mκ
    rw [div_le_iff₀ M0]; nlinarith
  set x : ℕ → ℝ := fun i => (i:ℝ)/M with hxd
  set l : ℕ → ℝ := fun i => max 0 (min (θ - κ - x i) κ) with hl
  set P : ℕ → ℝ → ℝ := fun i t => exp (C1*(t-t0)) * (10 * exp ((M:ℝ)*(lam*(t-t0) - l i))) with hP
  set E : ℕ → ℝ → ℝ := fun i t => exp (C1*(t-t0)) * (C2/M) + P i t with hE
  have P0 : ∀ i t, 0 ≤ P i t := fun i t => by simp only [hP]; positivity
  have E_ge : ∀ i, ∀ t ∈ Icc t0 T, C2/M ≤ E i t := by
    intro i t ht
    have a : 1 ≤ exp (C1*(t-t0)) := one_le_exp (mul_nonneg C10 (by linarith [ht.1]))
    have := le_mul_of_one_le_left (div_nonneg C20 M0.le) a
    simp only [hE]; linarith [P0 i t]
  have E_out : ∀ i, ∀ t ∈ Icc t0 T, ¬ x i ≤ θ - κ → 10 ≤ E i t := by
    intro i t ht h
    have li : l i = 0 := by
      simp only [hl]
      exact max_eq_left ((min_le_left _ _).trans (by push Not at h; linarith))
    have a : 1 ≤ exp (C1*(t-t0)) := one_le_exp (mul_nonneg C10 (by linarith [ht.1]))
    have b : 1 ≤ exp ((M:ℝ)*(lam*(t-t0) - l i)) := by
      refine one_le_exp (mul_nonneg M0.le ?_)
      rw [li, sub_zero]; exact mul_nonneg lam0 (by linarith [ht.1])
    have c : 10 ≤ P i t := by
      simp only [hP]
      have := mul_le_mul a (mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ) ≤ 10)) (by norm_num) (exp_pos _).le
      linarith
    have d : 0 ≤ exp (C1*(t-t0)) * (C2/M) := mul_nonneg (exp_pos _).le (div_nonneg C20 M0.le)
    simp only [hE]; linarith
  -- index set
  set I := {j : Fin (M+1) // x j.val ≤ θ - κ} with hI
  set e : Bool × Bool × I → ℝ → ℝ := fun q t =>
    (if q.1 then 1 else -1) * (if q.2.1 then s.W q.2.2.val.val t - ws M θ t q.2.2.val.val
      else s.V q.2.2.val.val t - vs M θ t q.2.2.val.val) with he
  have inT : ∀ t ∈ Icc t0 T, t ∈ Icc 0 T := fun t ht => ⟨t00.trans ht.1, ht.2⟩
  have x1 : ∀ j ≤ M, (0:ℝ) ≤ x j ∧ x j ≤ 1 := fun j hj =>
    ⟨by simp only [hxd]; positivity, div_le_one_of_le₀ (by exact_mod_cast hj) M0.le⟩
  have inX : ∀ j : ℕ, x j ≤ θ - κ → (j:ℝ)/M + 1/M < θ - κ/2 := by
    intro j hj
    simp only [hxd] at hj
    linarith
  have main : ∀ q, ∀ t ∈ Icc t0 T, e q t - E q.2.2.val.val t ≤ 0 := by
    refine vector_le_zero' (C := 8*M + K0) (by positivity)
      (v := fun q t => e q t - E q.2.2.val.val t)
      (v' := fun q t => (if q.1 then 1 else -1) * (if q.2.1 then
          FW M (fun j => s.V j t) (fun j => s.W j t) q.2.2.val.val - dWs θ t (x q.2.2.val.val)
        else FV M (fun j => s.V j t) (fun j => s.W j t) q.2.2.val.val - dVs θ t (x q.2.2.val.val))
        - (C1 * E q.2.2.val.val t + M*lam * P q.2.2.val.val t)) ?_ ?_ ?_
    · intro q t ht
      have hj : q.2.2.val.val ≤ M := Nat.lt_succ_iff.1 q.2.2.val.2
      have d := s.deriv_on (a := t0) (b := T) t00 le_rfl hj ht
      have db := ext_dt θ (κ/2) T θ0 θ1 κ2 (by linarith) T1 t00 (x1 _ hj).1
        (show x q.2.2.val.val < θ - κ/2 by have := q.2.2.2; linarith) ht
      have hEd : HasDerivAt (fun t => E q.2.2.val.val t)
          (C1 * E q.2.2.val.val t + M*lam * P q.2.2.val.val t) t := by
        have a : HasDerivAt (fun t => exp (C1*(t-t0))) (exp (C1*(t-t0)) * C1) t := by
          have := (((hasDerivAt_id t).sub_const t0).const_mul C1).exp
          simpa using this
        have b : HasDerivAt (fun t => exp ((M:ℝ)*(lam*(t-t0) - l q.2.2.val.val)))
            (exp ((M:ℝ)*(lam*(t-t0) - l q.2.2.val.val)) * ((M:ℝ)*lam)) t := by
          have := ((((hasDerivAt_id t).sub_const t0).const_mul lam).sub_const (l q.2.2.val.val)).const_mul (M:ℝ)
          simpa using this.exp
        have := (a.mul_const (C2/M)).add (a.mul (b.const_mul 10))
        refine this.congr_deriv ?_
        simp only [hE, hP]; ring
      refine HasDerivWithinAt.sub (HasDerivWithinAt.const_mul _ ?_) hEd.hasDerivWithinAt
      cases h : q.2.1
      · simp only [Bool.false_eq_true, if_false]; exact d.1.sub db.1
      · simp only [if_true]; exact d.2.sub db.2
    · intro q
      have hj : q.2.2.val.val ≤ M := Nat.lt_succ_iff.1 q.2.2.val.2
      have a := init _ hj
      have : |e q t0| ≤ C0/M := by
        simp only [he]
        rw [abs_mul]
        have s1 : |(if q.1 then (1:ℝ) else -1)| = 1 := by split <;> simp
        rw [s1, one_mul]
        split
        · exact a.2
        · exact a.1
      have b := E_ge q.2.2.val.val t0 (left_mem_Icc.2 t0T)
      have c : C0/M ≤ C2/M := div_le_div_of_nonneg_right (by linarith) M0.le
      linarith [(le_abs_self _).trans this]
    · intro t ht q hpos
      obtain ⟨sg, b, k⟩ := q
      set i := k.val.val with hik
      have hi : i ≤ M := Nat.lt_succ_iff.1 k.val.2
      have iX : x i ≤ θ - κ := k.2
      set S := ∑ q, max (e q t - E q.2.2.val.val t) 0 with hS
      have S0 : 0 ≤ S := sum_nonneg fun _ _ => le_max_right _ _
      have leS : ∀ q, e q t - E q.2.2.val.val t ≤ S := fun q =>
        (le_max_left _ _).trans (single_le_sum (f := fun q => max (e q t - E q.2.2.val.val t) 0)
          (fun _ _ => le_max_right _ _) (mem_univ q))
      have tin := inT t ht
      have bnd := fun j => s.bound t tin j
      have tsm : t ∈ Icc 0 T := tin
      have vb : ∀ j ≤ M, |vs M θ t j| ≤ 2 ∧ |ws M θ t j| ≤ 2 := by
        intro j hj
        have Q : Pre θ 0 ∨ True := Or.inr trivial
        have P' : Par θ t := ⟨θ0, θ1, tsm.1, tsm.2.trans T1⟩
        have key : ∀ θ' : ℝ, 0 ≤ θ' → θ' ≤ 1 → ∀ y : ℝ, 0 ≤ y → y ≤ θ' → 0 < θ' →
            |-2 * dd θ' t y| ≤ 2 ∧ |-2 * dd θ' t y + pf θ' t y| ≤ 2 := by
          intro θ' _ h1 y y0 y1 h0
          have Pt : Par θ' t := ⟨h0, h1, tsm.1, tsm.2.trans T1⟩
          have d0 := dd_nonneg Pt (show -1 < y by linarith)
          have d1' : dd θ' t y ≤ 1 := (dd_le Pt y0).trans h1
          have p := pf_bounds Pt (show -1 < y by linarith)
          constructor <;> rw [abs_le] <;> constructor <;> linarith [p.1, p.2]
        have y := x1 j hj
        unfold vs ws
        change |Vs θ t (x j)| ≤ 2 ∧ |Ws θ t (x j)| ≤ 2
        rcases le_or_gt (x j) θ with h | h
        · simp only [Vs, Ws, if_pos h]
          exact key θ θ0.le θ1 (x j) y.1 h θ0
        · have h' : ¬ x j ≤ θ := not_le.2 h
          simp only [Vs, Ws, if_neg h']
          have := key (1-θ) (by linarith) (by linarith) (1 - x j) (by linarith [y.2]) (by linarith)
            (by linarith [y.2])
          exact ⟨this.2, this.1⟩
      have err : ∀ j ≤ M, |s.V j t - vs M θ t j| ≤ E j t + S ∧ |s.W j t - ws M θ t j| ≤ E j t + S := by
        intro j hj
        by_cases hjX : x j ≤ θ - κ
        · have one : ∀ c : Bool, |e (true, c, ⟨⟨j, by omega⟩, hjX⟩) t| ≤ E j t + S := by
            intro c
            have a := leS (true, c, ⟨⟨j, by omega⟩, hjX⟩)
            have b := leS (false, c, ⟨⟨j, by omega⟩, hjX⟩)
            have n : e (false, c, ⟨⟨j, by omega⟩, hjX⟩) t = - e (true, c, ⟨⟨j, by omega⟩, hjX⟩) t := by
              simp only [he, if_true, Bool.false_eq_true, if_false]; ring
            simp only [n] at b
            exact abs_le.2 ⟨by linarith, by linarith⟩
          have a := one false
          have c := one true
          simp only [he, if_true, Bool.false_eq_true, if_false, one_mul] at a c
          exact ⟨a, c⟩
        · have a := E_out j t ht hjX
          have b := vb j hj
          have c := bnd j
          constructor
          · exact (abs_sub _ _).trans (by linarith [b.1, c.1])
          · exact (abs_sub _ _).trans (by linarith [b.2, c.2])
      have r := HR M M8 t tsm i hi (inX i iX)
      obtain ⟨rV, rW, lipn, q0⟩ := r
      set sign : ℝ := if sg then 1 else -1 with hsign
      have sg1 : sign = 1 ∨ sign = -1 := by rw [hsign]; split <;> simp
      have asg : |sign| = 1 := by rcases sg1 with h | h <;> simp [h]
      have le_abs' : ∀ z : ℝ, sign * z ≤ |z| := fun z => by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, asg, one_mul]
      have sle : ∀ j ≤ M, sign * (s.V j t - vs M θ t j) ≤ E j t + S
          ∧ sign * (s.W j t - ws M θ t j) ≤ E j t + S := fun j hj =>
        ⟨(le_abs' _).trans (err j hj).1, (le_abs' _).trans (err j hj).2⟩
      have own : E i t < sign * (if b then s.W i t - ws M θ t i else s.V i t - vs M θ t i) := by
        have : e (sg, b, k) t - E k.val.val t > 0 := hpos
        simp only [he] at this
        rw [← hik, ← hsign] at this
        linarith
      have iM : (i:ℝ) ≤ M := by exact_mod_cast hi
      have i0 : (0:ℝ) ≤ i := Nat.cast_nonneg _
      set ip := min (i+1) M with hip
      set im := i-1 with him
      have imM : im ≤ M := by omega
      have ipM : ip ≤ M := min_le_right _ _
      have xim : x im ≤ x i := by
        simp only [hxd]
        exact div_le_div_of_nonneg_right (by exact_mod_cast (show im ≤ i by omega)) M0.le
      have xip : x i ≤ x ip ∧ x ip ≤ x i + 1/M := by
        constructor
        · simp only [hxd]
          exact div_le_div_of_nonneg_right (by exact_mod_cast (show i ≤ ip by omega)) M0.le
        · simp only [hxd]
          rw [← add_div]
          refine div_le_div_of_nonneg_right ?_ M0.le
          have : ip ≤ i+1 := min_le_left _ _
          exact_mod_cast this
      have l_im : l i ≤ l im := by
        simp only [hl]
        exact max_le_max le_rfl (min_le_min (by linarith) le_rfl)
      have l_ip : l i - 1/M ≤ l ip ∧ l ip ≤ l i := by
        have n : 0 ≤ 1/(M:ℝ) := by positivity
        constructor
        · have a : min (θ - κ - x i) κ - 1/M ≤ min (θ - κ - x ip) κ := by
            refine le_min ?_ ?_
            · linarith [min_le_left (θ - κ - x i) κ, xip.2]
            · linarith [min_le_right (θ - κ - x i) κ]
          have b : max 0 (min (θ - κ - x i) κ) - 1/M ≤ max 0 (min (θ - κ - x ip) κ) := by
            rcases le_total (min (θ - κ - x i) κ) 0 with h | h
            · rw [max_eq_left h]; linarith [le_max_left (0:ℝ) (min (θ - κ - x ip) κ)]
            · rw [max_eq_right h]; exact a.trans (le_max_right _ _)
          simpa only [hl] using b
        · simp only [hl]
          exact max_le_max le_rfl (min_le_min (by linarith [xip.1]) le_rfl)
      have E_im : E im t ≤ E i t := by
        simp only [hE, hP]
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) M0.le)) (by norm_num)) (exp_pos _).le)
      have E_ip : E ip t - E i t = P ip t - P i t := by simp only [hE]; ring
      have P_ip : P ip t ≤ 3 * P i t ∧ P i t ≤ P ip t := by
        have a : exp ((M:ℝ)*(lam*(t-t0) - l ip)) ≤ exp ((M:ℝ)*(lam*(t-t0) - l i)) * exp 1 := by
          rw [← exp_add]
          refine exp_le_exp.2 ?_
          have := mul_le_mul_of_nonneg_left l_ip.1 M0.le
          have e1 : (M:ℝ) * (l i - 1/M) = M * l i - 1 := by field_simp
          rw [e1] at this
          rw [mul_sub, mul_sub]; linarith
        have e3 : exp 1 ≤ 3 := exp_one_lt_d9.le.trans (by norm_num)
        constructor
        · simp only [hP]
          have := a.trans (mul_le_mul_of_nonneg_left e3 (exp_pos _).le)
          have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this (by norm_num : (0:ℝ) ≤ 10))
            (exp_pos (C1*(t-t0))).le
          refine this.trans (le_of_eq (by ring))
        · simp only [hP]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [l_ip.2]) M0.le)) (by norm_num))
            (exp_pos _).le
      have E_ip3 : E ip t ≤ 3 * E i t := by
        have a : 0 ≤ exp (C1*(t-t0)) * (C2/M) := mul_nonneg (exp_pos _).le (div_nonneg C20 M0.le)
        have b := P_ip.1
        simp only [hE]; linarith
      have p4 : ∀ j n : ℕ, pos (s.W j t - s.V n t) ≤ 4 := fun j n => pos_le_four (bnd j).2 (bnd n).1
      have q4 : ∀ j n : ℕ, pos (s.V j t - s.W n t) ≤ 4 := fun j n => pos_le_four (bnd j).1 (bnd n).2
      -- the right jump
      have right : ∀ (ez : ℕ → ℝ), (∀ j ≤ M, sign * ez j ≤ E j t + S) → E i t < sign * ez i →
          ∀ r : ℝ, 0 ≤ r → r ≤ 4 → (x i ≠ x ip → l ip ≠ l i → r ≤ Λ) →
          ((M:ℝ)-i) * r * (sign * ez ip - sign * ez i) ≤ M*lam * P i t + 4*M*S := by
        intro ez hez hown r r0 r4 rΛ
        have Mi0 : 0 ≤ (M:ℝ)-i := by linarith
        have MlP : 0 ≤ M*lam * P i t := mul_nonneg (mul_nonneg M0.le lam0) (P0 _ _)
        have step : sign * ez ip - sign * ez i ≤ (P ip t - P i t) + S := by
          have := hez ip ipM
          linarith
        have t1 := mul_le_mul_of_nonneg_left step (mul_nonneg Mi0 r0)
        rw [mul_add] at t1
        have t2 : ((M:ℝ)-i) * r * S ≤ 4*M*S :=
          mul_le_mul_of_nonneg_right ((mul_le_mul (show (M:ℝ)-i ≤ M by linarith) r4 r0 M0.le).trans
            (le_of_eq (by ring))) S0
        have t3 : ((M:ℝ)-i) * r * (P ip t - P i t) ≤ M*lam * P i t := by
          by_cases hc : l ip = l i
          · have : P ip t = P i t := by simp only [hP, hc]
            rw [this, sub_self, mul_zero]; exact MlP
          · have hx' : x i ≠ x ip := by
              intro h; apply hc; simp only [hl]; rw [h]
            have r1 := rΛ hx' hc
            have d0 : 0 ≤ P ip t - P i t := by linarith [P_ip.2]
            have d1' : P ip t - P i t ≤ 2 * P i t := by linarith [P_ip.1]
            have a : ((M:ℝ)-i) * r ≤ M * Λ := mul_le_mul (by linarith) r1 r0 M0.le
            refine (mul_le_mul a d1' d0 (mul_nonneg M0.le Λ0)).trans ?_
            have := mul_le_mul_of_nonneg_right hlam (mul_nonneg M0.le (P0 i t))
            linarith
        linarith
      have left : ∀ (ez : ℕ → ℝ), (∀ j ≤ M, sign * ez j ≤ E j t + S) → E i t < sign * ez i →
          ∀ r : ℝ, 0 ≤ r → r ≤ 4 → (i:ℝ) * r * (sign * ez im - sign * ez i) ≤ 4*M*S := by
        intro ez hez hown r r0 r4
        have step : sign * ez im - sign * ez i ≤ S := by
          have := hez im imM
          linarith
        refine (mul_le_mul_of_nonneg_left step (mul_nonneg i0 r0)).trans (mul_le_mul_of_nonneg_right ?_ S0)
        exact (mul_le_mul iM r4 r0 M0.le).trans (le_of_eq (by ring))
      -- size of the errors at the neighbours
      set mE := E i t + S with hmE
      have Ei0 : 0 ≤ E i t := (div_nonneg C20 M0.le).trans (E_ge i t ht)
      have mE0 : 0 ≤ mE := by linarith
      have eri := err i hi
      have erim : |s.V im t - vs M θ t im| ≤ mE ∧ |s.W im t - ws M θ t im| ≤ mE :=
        ⟨(err im imM).1.trans (by linarith), (err im imM).2.trans (by linarith)⟩
      have erip : |s.V ip t - vs M θ t ip| ≤ 3*mE ∧ |s.W ip t - ws M θ t ip| ≤ 3*mE :=
        ⟨(err ip ipM).1.trans (by linarith), (err ip ipM).2.trans (by linarith)⟩
      have lm : |vs M θ t im - vs M θ t i| ≤ L/M ∧ |ws M θ t im - ws M θ t i| ≤ L/M :=
        lipn im i (by omega) (by omega) (by omega) (by omega)
      have lp : |vs M θ t ip - vs M θ t i| ≤ L/M ∧ |ws M θ t ip - ws M θ t i| ≤ L/M :=
        lipn ip i (by omega) (by omega) (by omega) (by omega)
      have src : ∀ (n u d a : ℝ), 0 ≤ n → n ≤ M → |u| ≤ a → |d| ≤ L/M → 0 ≤ a → |n * u * d| ≤ a * L := by
        intro n u d a n0 n1 h1 h2 a0
        rw [abs_mul, abs_mul, abs_of_nonneg n0]
        refine (mul_le_mul (mul_le_mul n1 h1 (abs_nonneg _) M0.le) h2 (abs_nonneg _)
          (mul_nonneg M0.le a0)).trans (le_of_eq ?_)
        field_simp
      have cap : ∀ (F : ℕ → ℝ) (c : ℝ), ((M:ℝ)-i) * (F (i+1) - c) = ((M:ℝ)-i) * (F ip - c) := by
        intro F c
        rcases hi.lt_or_eq with h | h
        · rw [hip, min_eq_left (by omega)]
        · rw [h]; simp
      have xfar : x i ≠ x ip → l ip ≠ l i → θ - 2*κ - 1/M ≤ x i ∧ x ip ≤ θ - κ + 1/M := by
        intro _ hc
        refine ⟨?_, by linarith [xip.2]⟩
        by_contra h
        push Not at h
        apply hc
        have a : κ ≤ θ - κ - x i := by have : 0 ≤ 1/(M:ℝ) := by positivity
                                       linarith
        have b : κ ≤ θ - κ - x ip := by linarith [xip.2]
        simp only [hl, min_eq_right a, min_eq_right b]
      have CrM : Cr/M ≤ E i t := (div_le_div_of_nonneg_right (by linarith) M0.le).trans (E_ge i t ht)
      have goal_bound : sign * (if b then
            FW M (fun j => s.V j t) (fun j => s.W j t) i - dWs θ t (x i)
          else FV M (fun j => s.V j t) (fun j => s.W j t) i - dVs θ t (x i))
          ≤ 8*M*S + M*lam * P i t + K0 * mE + Cr/M := by
        cases hb : b
        · rw [hb] at own
          simp only [Bool.false_eq_true, if_false] at own ⊢
          set p := pos (s.W im t - s.V im t) with hp
          set ps := pos (ws M θ t im - vs M θ t im) with hps
          set q := pos (s.V i t - s.W i t) with hq'
          set qs := pos (vs M θ t i - ws M θ t i) with hqs
          have qs0 : qs = 0 := q0
          set ρ := dVs θ t (x i) - FV M (vs M θ t) (ws M θ t) i with hρ
          have dV : dVs θ t (x i) = FV M (vs M θ t) (ws M θ t) i + ρ := by rw [hρ]; ring
          have deco : FV M (fun j => s.V j t) (fun j => s.W j t) i - dVs θ t (x i)
              = (i:ℝ) * p * ((s.V im t - vs M θ t im) - (s.V i t - vs M θ t i))
                + ((M:ℝ)-i) * q * ((s.V ip t - vs M θ t ip) - (s.V i t - vs M θ t i))
                + (-(q^2)/2 + (i:ℝ) * (p - ps) * (vs M θ t im - vs M θ t i)
                  + ((M:ℝ)-i) * q * (vs M θ t ip - vs M θ t i) - ρ) := by
            rw [dV]
            unfold FV
            rw [← him, ← hp, ← hq', ← hps, ← hqs, qs0]
            have a := cap (fun j => s.V j t) (s.V i t)
            have c := cap (vs M θ t) (vs M θ t i)
            linear_combination q * a
          rw [deco, mul_add, mul_add]
          have J1 : sign * ((i:ℝ) * p * ((s.V im t - vs M θ t im) - (s.V i t - vs M θ t i))) ≤ 4*M*S := by
            have := left (fun j => s.V j t - vs M θ t j) (fun j hj => (sle j hj).1) own p (pos_nonneg _) (p4 _ _)
            refine le_trans (le_of_eq ?_) this
            ring
          have J2 : sign * (((M:ℝ)-i) * q * ((s.V ip t - vs M θ t ip) - (s.V i t - vs M θ t i)))
              ≤ M*lam * P i t + 4*M*S := by
            have := right (fun j => s.V j t - vs M θ t j) (fun j hj => (sle j hj).1) own q (pos_nonneg _) (q4 _ _)
              (fun h1 h2 => by
                have f := xfar h1 h2
                exact hq t ht i hi f.1 (le_trans xip.1 f.2))
            refine le_trans (le_of_eq ?_) this
            ring
          have pd : |p - ps| ≤ 2*mE := pos_diff_le erim.2 erim.1
          have qd : q ≤ 2*mE := by
            have := pos_diff_le (B := mE) (eri.1.trans (le_of_eq hmE.symm)) (eri.2.trans (le_of_eq hmE.symm))
            rw [← hq', ← hqs, qs0, sub_zero] at this
            exact (le_abs_self _).trans this
          have q0' : 0 ≤ q := pos_nonneg _
          have q4' : q ≤ 4 := q4 _ _
          have S1 : |-(q^2)/2| ≤ 4*mE := by
            rw [neg_div, abs_neg, abs_of_nonneg (by positivity)]
            have := mul_le_mul q4' qd q0' (by norm_num : (0:ℝ) ≤ 4)
            nlinarith
          have S2 := src i (p - ps) _ (2*mE) i0 iM pd lm.1 (by linarith)
          have S3 := src ((M:ℝ)-i) q _ (2*mE) (by linarith) (by linarith)
            (by rw [abs_of_nonneg q0']; exact qd) lp.1 (by linarith)
          have tot : sign * (-(q^2)/2 + (i:ℝ) * (p - ps) * (vs M θ t im - vs M θ t i)
                + ((M:ℝ)-i) * q * (vs M θ t ip - vs M θ t i) - ρ) ≤ K0 * mE + Cr/M := by
            refine (le_abs' _).trans ((abs_sub _ _).trans ?_)
            refine (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
              (add_le_add S1 S2)) S3)) rV).trans ?_
            have e1 : K0 * mE = 30*mE + 20*(L*mE) := by rw [hK0]; ring
            have : 0 ≤ L*mE := mul_nonneg L0 mE0
            nlinarith
          linarith
        · rw [hb] at own
          simp only [if_true] at own ⊢
          set p := pos (s.W i t - s.V i t) with hp
          set ps := pos (ws M θ t i - vs M θ t i) with hps
          set q := pos (s.V (i+1) t - s.W (i+1) t) with hq'
          set q' := pos (s.V ip t - s.W ip t) with hq''
          set qs := pos (vs M θ t (i+1) - ws M θ t (i+1)) with hqs
          set qs' := pos (vs M θ t ip - ws M θ t ip) with hqs'
          have cq : ((M:ℝ)-i) * q = ((M:ℝ)-i) * q' := by
            have := cap (fun j => pos (s.V j t - s.W j t)) 0
            simpa using this
          have cqs : ((M:ℝ)-i) * qs = ((M:ℝ)-i) * qs' := by
            have := cap (fun j => pos (vs M θ t j - ws M θ t j)) 0
            simpa using this
          set ρ := dWs θ t (x i) - FW M (vs M θ t) (ws M θ t) i with hρ
          have dW : dWs θ t (x i) = FW M (vs M θ t) (ws M θ t) i + ρ := by rw [hρ]; ring
          have deco : FW M (fun j => s.V j t) (fun j => s.W j t) i - dWs θ t (x i)
              = (i:ℝ) * p * ((s.W im t - ws M θ t im) - (s.W i t - ws M θ t i))
                + ((M:ℝ)-i) * q' * ((s.W ip t - ws M θ t ip) - (s.W i t - ws M θ t i))
                + ((-(p^2)/2 - -(ps^2)/2) + (i:ℝ) * (p - ps) * (ws M θ t im - ws M θ t i)
                  + ((M:ℝ)-i) * (q' - qs') * (ws M θ t ip - ws M θ t i) - ρ) := by
            rw [dW]
            unfold FW
            rw [← him, ← hp, ← hq', ← hps, ← hqs]
            have a := cap (fun j => s.W j t) (s.W i t)
            have c := cap (ws M θ t) (ws M θ t i)
            linear_combination q' * a - qs' * c + (s.W (i+1) t - s.W i t) * cq - (ws M θ t (i+1) - ws M θ t i) * cqs
          rw [deco, mul_add, mul_add]
          have J1 : sign * ((i:ℝ) * p * ((s.W im t - ws M θ t im) - (s.W i t - ws M θ t i))) ≤ 4*M*S := by
            have := left (fun j => s.W j t - ws M θ t j) (fun j hj => (sle j hj).2) own p (pos_nonneg _) (p4 _ _)
            refine le_trans (le_of_eq ?_) this
            ring
          have J2 : sign * (((M:ℝ)-i) * q' * ((s.W ip t - ws M θ t ip) - (s.W i t - ws M θ t i)))
              ≤ M*lam * P i t + 4*M*S := by
            have := right (fun j => s.W j t - ws M θ t j) (fun j hj => (sle j hj).2) own q' (pos_nonneg _) (q4 _ _)
              (fun h1 h2 => by
                have f := xfar h1 h2
                exact hq t ht ip ipM (le_trans f.1 xip.1) f.2)
            refine le_trans (le_of_eq ?_) this
            ring
          have pd : |p - ps| ≤ 2*mE := pos_diff_le (eri.2.trans (le_of_eq hmE.symm)) (eri.1.trans (le_of_eq hmE.symm))
          have qd : |q' - qs'| ≤ 2*(3*mE) := pos_diff_le erip.1 erip.2
          have p4' : p ≤ 4 := p4 _ _
          have ps4 : ps ≤ 4 := pos_le_four (vb i hi).2 (vb i hi).1
          have S1 : |-(p^2)/2 - -(ps^2)/2| ≤ 8*mE := by
            have e1 : -(p^2)/2 - -(ps^2)/2 = -((p-ps) * ((p+ps)/2)) := by ring
            have p0' : 0 ≤ p := pos_nonneg _
            have ps0 : 0 ≤ ps := pos_nonneg _
            rw [e1, abs_neg, abs_mul, abs_of_nonneg (by linarith : 0 ≤ (p+ps)/2)]
            exact (mul_le_mul pd (by linarith : (p+ps)/2 ≤ 4) (by linarith) (by linarith)).trans
              (le_of_eq (by ring))
          have S2 := src i (p - ps) _ (2*mE) i0 iM pd lm.2 (by linarith)
          have S3 := src ((M:ℝ)-i) (q' - qs') _ (2*(3*mE)) (by linarith) (by linarith) qd lp.2 (by linarith)
          have tot : sign * ((-(p^2)/2 - -(ps^2)/2) + (i:ℝ) * (p - ps) * (ws M θ t im - ws M θ t i)
                + ((M:ℝ)-i) * (q' - qs') * (ws M θ t ip - ws M θ t i) - ρ) ≤ K0 * mE + Cr/M := by
            refine (le_abs' _).trans ((abs_sub _ _).trans ?_)
            refine (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
              (add_le_add S1 S2)) S3)) rW).trans ?_
            have e1 : K0 * mE = 30*mE + 20*(L*mE) := by rw [hK0]; ring
            have : 0 ≤ L*mE := mul_nonneg L0 mE0
            nlinarith
          linarith
      have e1 : K0 * mE = K0 * E i t + K0 * S := by rw [hmE]; ring
      have e2 : C1 * E i t = K0 * E i t + E i t := by rw [hC1]; ring
      have e3 : (8*(M:ℝ) + K0) * S = 8*M*S + K0*S := by ring
      show _ - (C1 * E i t + M*lam * P i t) ≤ (8*(M:ℝ)+K0) * S
      rw [e3]
      linarith
  have iX : x i ≤ θ - κ := by simp only [hxd]; linarith
  have j : i < M+1 := by omega
  have li : l i = κ := by
    have a : κ ≤ θ - κ - x i := by simp only [hxd]; linarith
    simp only [hl, min_eq_right a, max_eq_right κ0.le]
  have Eb : E i t ≤ Ce/M := by
    have a : exp (C1*(t-t0)) ≤ exp (C1*(T-t0)) :=
      exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [ht.2]) C10)
    have b : exp ((M:ℝ)*(lam*(t-t0) - l i)) ≤ 1/M := by
      refine le_trans (exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ M0.le)) dec
      rw [li]
      have := mul_le_mul_of_nonneg_left (show t - t0 ≤ T - t0 by linarith [ht.2]) lam0
      linarith
    have c : C2/M + 10 * exp ((M:ℝ)*(lam*(t-t0) - l i)) ≤ (C2+10)/M := by
      rw [add_div C2 10 (M:ℝ)]
      refine add_le_add le_rfl ?_
      have := mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ) ≤ 10)
      exact this.trans (le_of_eq (by ring))
    have d : E i t = exp (C1*(t-t0)) * (C2/M + 10 * exp ((M:ℝ)*(lam*(t-t0) - l i))) := by
      simp only [hE, hP]; ring
    rw [d, hCe, mul_div_assoc]
    exact mul_le_mul a c (add_nonneg (div_nonneg C20 M0.le) (by positivity)) (exp_pos _).le
  have one : ∀ c : Bool, |e (true, c, ⟨⟨i, j⟩, iX⟩) t| ≤ E i t := by
    intro c
    have a := main (true, c, ⟨⟨i, j⟩, iX⟩) t ht
    have b := main (false, c, ⟨⟨i, j⟩, iX⟩) t ht
    have n : e (false, c, ⟨⟨i, j⟩, iX⟩) t = - e (true, c, ⟨⟨i, j⟩, iX⟩) t := by
      simp only [he, if_true, Bool.false_eq_true, if_false]; ring
    simp only [n] at b
    simp only at a b
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have a := one false
  have c := one true
  simp only [he, if_true, Bool.false_eq_true, if_false, one_mul] at a c
  exact ⟨a.trans Eb, c.trans Eb⟩

/-- rates from the barrier -/
lemma rate_bar (P : HP K h T) {M : ℕ} (s : Sol M (thK K h) T) {t : ℝ} (ht : t ∈ Icc (t0h h) T)
    {i : ℕ} (b : ∀ i ≤ M, |s.V i t| ≤ Hb (thK K h) h t ((i:ℝ)/M)
      ∧ |s.W i t| ≤ Hb (thK K h) h t ((i:ℝ)/M)) (hi : i ≤ M) {R : ℝ} (hR : 0 ≤ R)
    (hD : Dx (thK K h) h ((i:ℝ)/M) ≤ (R*h)^2) :
    |s.V i t| ≤ (4*R+300)*h ∧ |s.W i t| ≤ (4*R+300)*h ∧
    pz (fun j => s.V j t) (fun j => s.W j t) i ≤ (8*R+600)*h ∧
    qz (fun j => s.V j t) (fun j => s.W j t) i ≤ (8*R+600)*h := by
  have h0 := P.h0
  have H : Hb (thK K h) h t ((i:ℝ)/M) ≤ (4*R+300)*h := by
    unfold Hb
    have a : sqrt (Dx (thK K h) h ((i:ℝ)/M)) ≤ R*h := by
      have := sqrt_le_sqrt hD
      rwa [sqrt_sq (mul_nonneg hR h0.le)] at this
    have := P.len
    have : t - t0h h ≤ 3*h := by linarith [ht.2]
    linarith
  have v := (b i hi).1.trans H
  have w := (b i hi).2.trans H
  have v' := abs_le.1 v
  have w' := abs_le.1 w
  have n : 0 ≤ (8*R+600)*h := mul_nonneg (by linarith) h0.le
  exact ⟨v, w, pos_le (by linarith [w'.2, v'.1]) n, pos_le (by linarith [v'.2, w'.1]) n⟩

/-- section 1.4: the branch stays accurate at distance K h^2/2 from theta -/
theorem ext_acc (P : HP K h T) : ∃ C, 0 ≤ C ∧ ∀ᶠ M : ℕ in atTop, ∀ s : Sol M (thK K h) T,
    ∀ t ∈ Icc (t0h h) T, ∀ i ≤ M, K*h^2/2 ≤ |(i:ℝ)/M - thK K h| →
      |s.V i t - vs M (thK K h) t i| ≤ C/M ∧ |s.W i t - ws M (thK K h) t i| ≤ C/M := by
  have Q := P.pre
  have h0 := P.h0
  have h1 := P.h1
  have Kh := P.Kh
  set θ := thK K h with hθ
  set κ := K*h^2/4 with hκ
  have κ0 : 0 < κ := by rw [hκ]; linarith
  have κ1 : κ ≤ 1 := by rw [hκ]; linarith
  have T1 : T ≤ 1/3 := by have := P.T1; linarith
  have t00 : 0 ≤ t0h h := Q.t00
  have t0T := P.tT
  obtain ⟨Cv, Cv0, HV⟩ := value_err Q
  have small : 50000*h*(T - t0h h) < κ := by
    have a := P.len
    have b := mul_le_mul_of_nonneg_left a (show 0 ≤ 50000*h by linarith)
    have c : 0 < h^2 := pow_pos h0 2
    have d : 50000*h*(3*h) = 150000*h^2 := by ring
    rw [hκ]; linarith [Kh.2.2.1]
  have hlam : 2*(12000*h) ≤ 50000*h := by linarith
  have θ' : 1 - θ = K*h^2 := by rw [hθ]; unfold thK; ring
  obtain ⟨Ca, Ca0, A⟩ := ext_left θ κ T (t0h h) (12000*h) (50000*h) Cv Q.θ0 Q.θ1.le κ0 κ1 T1 t00 t0T Cv0
    (by linarith) (by linarith) hlam small
  obtain ⟨Cb, Cb0, B⟩ := ext_left (1-θ) κ T (t0h h) (12000*h) (50000*h) Cv Q.flip.θ0 Q.flip.θ1.le κ0 κ1 T1
    t00 t0T Cv0 (by linarith) (by linarith) hlam small
  obtain ⟨Mb, Hbar⟩ := barrier P
  refine ⟨Ca + Cb, add_nonneg Ca0 Cb0, ?_⟩
  have big : ∀ᶠ M : ℕ in atTop, 8 ≤ M ∧ Mb ≤ M ∧ 1/h^2 ≤ (M:ℝ) :=
    (eventually_ge_atTop 8).and ((eventually_ge_atTop Mb).and
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop _))
  filter_upwards [A, B, big] with M HA HB hbig s t ht i hi far
  obtain ⟨M8, Mbar, Mh⟩ := hbig
  have M0 : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have Mi : 1/(M:ℝ) ≤ h^2 := by
    rw [div_le_iff₀ (pow_pos h0 2)] at Mh
    rw [div_le_iff₀ M0]; linarith
  have bar := Hbar M Mbar s
  have init : ∀ j ≤ M, |s.V j (t0h h) - vs M θ (t0h h) j| ≤ Cv/M
      ∧ |s.W j (t0h h) - ws M θ (t0h h) j| ≤ Cv/M := fun j hj =>
    HV M M8 T t0T s (t0h h) (right_mem_Icc.2 t00) j hj
  have h2 : 0 < h^2 := pow_pos h0 2
  have cf : ∀ j ≤ M, ((M-j : ℕ):ℝ)/M = 1 - (j:ℝ)/M := fun j hj => by
    rw [Nat.cast_sub hj]; field_simp
  have CM : Ca/M ≤ (Ca+Cb)/M := div_le_div_of_nonneg_right (by linarith) M0.le
  have CM' : Cb/M ≤ (Ca+Cb)/M := div_le_div_of_nonneg_right (by linarith) M0.le
  have half : K*h^2/2 = 2*κ := by rw [hκ]; ring
  rw [half] at far
  rcases le_abs'.1 far with far | far
  · have := HA s init (fun u hu j hj h1' h2' => by
      have D : Dx θ h ((j:ℝ)/M) ≤ (1100*h)^2 := by
        unfold Dx
        have : max (θ - (j:ℝ)/M) 0 ≤ 2*κ + 1/M :=
          max_le (by linarith) (add_nonneg (by linarith) (by positivity))
        rw [hκ] at this
        nlinarith [Kh.2.2.2]
      have := (rate_bar P s hu (bar u hu) hj (by norm_num : (0:ℝ) ≤ 1100) D).2.2.2
      exact this.trans (by linarith)) t ht i hi (by linarith)
    exact ⟨this.1.trans CM, this.2.trans CM⟩
  · have Mn : 0 < M := by omega
    have init' : ∀ j ≤ M, |(s.flip Mn).V j (t0h h) - vs M (1-θ) (t0h h) j| ≤ Cv/M
        ∧ |(s.flip Mn).W j (t0h h) - ws M (1-θ) (t0h h) j| ≤ Cv/M := by
      intro j hj
      have a := init (M-j) (by omega)
      have f := samples_flip M Mn (1-θ) (t0h h) j hj
      rw [sub_sub_cancel (1:ℝ) θ] at f
      rw [f.1, f.2]
      exact ⟨a.2, a.1⟩
    have := HB (s.flip Mn) init' (fun u hu j hj h1' h2' => by
      have e := cf j hj
      have xl : θ ≤ ((M-j : ℕ):ℝ)/M := by
        rw [e]
        have : (j:ℝ)/M ≤ 1 - θ := by
          have : 1/(M:ℝ) ≤ κ := by
            refine Mi.trans ?_
            rw [hκ]; linarith [Kh.2.2.1]
          linarith
        linarith
      have D : Dx θ h (((M-j : ℕ):ℝ)/M) ≤ (200*h)^2 := by
        unfold Dx
        rw [max_eq_right (by linarith)]
        exact le_of_eq (by ring)
      have := (rate_bar P s hu (bar u hu) (show M-j ≤ M by omega) (by norm_num : (0:ℝ) ≤ 200) D).2.2.1
      exact this.trans (by linarith)) t ht (M-i) (by omega) (by rw [cf i hi]; linarith)
    have f := samples_flip M Mn (1-θ) t (M-i) (by omega)
    rw [sub_sub_cancel (1:ℝ) θ, Nat.sub_sub_self hi] at f
    rw [f.1, f.2] at this
    have eV : (s.flip Mn).V (M-i) t = s.W i t := by
      show s.W (M-(M-i)) t = _; rw [Nat.sub_sub_self hi]
    have eW : (s.flip Mn).W (M-i) t = s.V i t := by
      show s.V (M-(M-i)) t = _; rw [Nat.sub_sub_self hi]
    rw [eV, eW] at this
    exact ⟨this.2.trans CM', this.1.trans CM'⟩

/-! ## The sum S -/

noncomputable def Ssum (s : Sol M θ T) (t : ℝ) : ℝ := ∑ i ∈ range (M+1), (s.W i t - s.V i t)

/-- the j-th term of S' -/
noncomputable def Sterm (M : ℕ) (v w : ℕ → ℝ) (j : ℕ) : ℝ :=
  (j:ℝ) * ((ga v (j-1))^2 - (gb w (j-1))^2)/2 + (2*(j:ℝ) - M - 1) *
    ((qz v w (j-1) * ga v (j-1) + qz v w j * gb w (j-1)) + ((qz v w (j-1))^2 - (qz v w j)^2)/2)

lemma field_sum (M : ℕ) (v w : ℕ → ℝ) (hq : qz v w 0 = 0) (hp : pz v w M = 0) :
    ∑ i ∈ range (M+1), (FW M v w i - FV M v w i) = ∑ j ∈ Finset.Ico 1 (M+1), Sterm M v w j := by
  set Z : ℕ → ℝ := fun i => w i - v i with hZ
  set a : ℕ → ℝ := ga v with ha
  set b : ℕ → ℝ := fun i => w (i-1) - w i with hb
  have qqz : ∀ i, qq (Z i) = qz v w i := fun i => by unfold qq qz; rw [hZ]; simp
  have ppz : ∀ i, pos (Z i) = pz v w i := fun i => rfl
  have key := sum_prod M Z a b (by rw [qqz]; exact hq) (by rw [ppz]; exact hp) (fun _ => rfl)
  have lhs : ∑ i ∈ range (M+1), (FW M v w i - FV M v w i)
      = ∑ i ∈ range (M+1),
      ((-(pos (Z i))^2/2 + (i:ℝ) * pos (Z i) * b i - ((M:ℝ)-i) * qq (Z (i+1)) * b (i+1))
        - (-(qq (Z i))^2/2 - (i:ℝ) * pos (Z (i-1)) * a (i-1) + ((M:ℝ)-i) * qq (Z i) * a i)) := by
    refine sum_congr rfl fun i _ => ?_
    have q1' : qq (Z (i+1)) = pos (v (i+1) - w (i+1)) := by rw [qqz]; rfl
    have q2 : qq (Z i) = pos (v i - w i) := by rw [qqz]; rfl
    rw [q1', q2]
    have bi : b (i+1) = w i - w (i+1) := by simp only [hb, Nat.add_sub_cancel]
    have ai : (i:ℝ) * pos (Z (i-1)) * a (i-1) = (i:ℝ) * pos (w (i-1) - v (i-1)) * (v i - v (i-1)) := by
      rcases Nat.eq_zero_or_pos i with h | h
      · subst h; simp
      · simp only [hZ, ha, ga]; rw [show i-1+1 = i by omega]
    rw [ai, bi]
    simp only [FW, FV, hZ, ha, hb, ga]; ring
  rw [lhs, key]
  refine sum_congr rfl fun j hj => ?_
  rw [Finset.mem_Ico] at hj
  have e1 : j-1+1 = j := by omega
  have ab : Z (j-1) - Z j = a (j-1) + b j := by
    simp only [hZ, ha, hb, ga, e1]; ring
  have bj : b j = gb w (j-1) := by simp only [hb, gb, e1]
  have I := identity5 ab
  unfold Sterm
  rw [I, qqz, qqz, bj]
  simp only [ha]
  ring

lemma Ssum_deriv (s : Sol M θ T) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ T) {t : ℝ} (ht : t ∈ Icc a b)
    (hq : qz (fun j => s.V j t) (fun j => s.W j t) 0 = 0)
    (hp : pz (fun j => s.V j t) (fun j => s.W j t) M = 0) :
    HasDerivWithinAt (Ssum s)
      (∑ j ∈ Finset.Ico 1 (M+1), Sterm M (fun j => s.V j t) (fun j => s.W j t) j) (Icc a b) t := by
  rw [← field_sum M _ _ hq hp]
  have e : Ssum s = fun t => ∑ i ∈ range (M+1), (s.W i t - s.V i t) := rfl
  rw [e]
  refine HasDerivWithinAt.fun_sum fun i hi => ?_
  rw [Finset.mem_range] at hi
  have d := s.deriv_on ha hb (show i ≤ M by omega) ht
  exact d.2.sub d.1

lemma QR_bound {z0 z1 a b : ℝ} (h : z0 - z1 = a + b) :
    |qq z0 * a + qq z1 * b + ((qq z0)^2 - (qq z1)^2)/2| ≤ 4*(|a|+|b|)^2 := by
  set s := |a| + |b| with hs
  have s0 : 0 ≤ s := by positivity
  have aa : |a| ≤ s := le_add_of_nonneg_right (abs_nonneg _)
  have bb : |b| ≤ s := le_add_of_nonneg_left (abs_nonneg _)
  have dz : |z0 - z1| ≤ s := by rw [h]; exact abs_add_le _ _
  have dq : |qq z1 - qq z0| ≤ s := by
    unfold qq
    refine (abs_pos_sub _ _).trans ?_
    rw [show -z1 - -z0 = z0 - z1 by ring]; exact dz
  have key : ∀ m0 m1 : ℝ, m0 = qq z0 → m1 = qq z1 →
      qq z0 * a + qq z1 * b + ((qq z0)^2 - (qq z1)^2)/2
        = m0 * (a + b - (m1 - m0)) + (m1 - m0) * b - (m1-m0)^2/2 := by
    intro m0 m1 e0 e1; rw [e0, e1]; ring
  rw [key _ _ rfl rfl]
  have T1 : |qq z0 * (a + b - (qq z1 - qq z0))| ≤ 2*s^2 := by
    have m00 : 0 ≤ qq z0 := pos_nonneg _
    have m10 : 0 ≤ qq z1 := pos_nonneg _
    rcases eq_or_lt_of_le m00 with h0 | h0
    · rw [← h0, zero_mul, abs_zero]; positivity
    rcases eq_or_lt_of_le m10 with h1 | h1
    · have m0s : qq z0 ≤ s := by
        have := (abs_le.1 dq).1; rw [← h1] at this; linarith
      rw [abs_mul, abs_of_nonneg m00]
      have : |a + b - (qq z1 - qq z0)| ≤ 2*s := by
        refine (abs_sub _ _).trans ?_
        have := abs_add_le a b
        linarith
      exact (mul_le_mul m0s this (abs_nonneg _) s0).trans (le_of_eq (by ring))
    · have e0 : qq z0 = -z0 := by
        unfold qq at h0 ⊢
        unfold pos at h0 ⊢
        rcases le_total (-z0) 0 with c | c
        · rw [max_eq_right c] at h0; exact absurd h0 (lt_irrefl _)
        · exact max_eq_left c
      have e1 : qq z1 = -z1 := by
        unfold qq at h1 ⊢
        unfold pos at h1 ⊢
        rcases le_total (-z1) 0 with c | c
        · rw [max_eq_right c] at h1; exact absurd h1 (lt_irrefl _)
        · exact max_eq_left c
      have : a + b - (qq z1 - qq z0) = 0 := by rw [e0, e1, ← h]; ring
      rw [this, mul_zero, abs_zero]; positivity
  have T2 : |(qq z1 - qq z0) * b| ≤ s^2 := by
    rw [abs_mul, pow_two]; exact mul_le_mul dq bb (abs_nonneg _) s0
  have T3 : |(qq z1 - qq z0)^2/2| ≤ s^2 := by
    rw [abs_of_nonneg (by positivity)]
    have := pow_le_pow_left₀ (abs_nonneg _) dq 2
    rw [sq_abs] at this
    nlinarith [sq_nonneg (qq z1 - qq z0)]
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  linarith [sq_nonneg s]

/-- S(t0)/(M+1) is at least 2y - o(1) -/
theorem S_t0 (P : HP K h T) : ∀ ε > 0, ∀ᶠ M : ℕ in atTop, ∀ s : Sol M (thK K h) T,
    4*thK K h - 2 - ε ≤ Ssum s (t0h h) / (M+1) := by
  intro ε εpos
  have Q := P.pre
  set θ := thK K h with hθ
  set t0 := t0h h with ht0
  obtain ⟨C, C0, M1, G⟩ := grad_err Q
  set L := 6/(1-4*t0) with hL
  have m0 : 0 < 1-4*t0 := by linarith [Q.t01]
  have L0 : 0 ≤ L := by rw [hL]; positivity
  set D := L + C with hD
  have D0 : 0 ≤ D := by linarith
  set Cs := 17 * D^2 with hCs
  have big : ∀ᶠ M : ℕ in atTop, 8 ≤ M ∧ M1 ≤ M ∧ Cs*t0/ε ≤ (M:ℝ) ∧ 40*C/θ < M ∧ 40*C/(1-θ) < (M:ℝ) :=
    (eventually_ge_atTop 8).and ((eventually_ge_atTop M1).and
      ((tendsto_natCast_atTop_atTop.eventually_ge_atTop _).and
        ((tendsto_natCast_atTop_atTop.eventually_gt_atTop _).and
          (tendsto_natCast_atTop_atTop.eventually_gt_atTop _))))
  filter_upwards [big] with M hbig s
  obtain ⟨M8, MM1, Mε, Mθ, Mθ'⟩ := hbig
  have M0 : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have t00 : 0 ≤ t0 := Q.t00
  have t0T : t0 ≤ T := P.tT
  have H := G M MM1 T t0T s
  have der : ∀ t ∈ Icc 0 t0, HasDerivWithinAt (Ssum s)
      (∑ j ∈ Finset.Ico 1 (M+1), Sterm M (fun j => s.V j t) (fun j => s.W j t) j) (Icc 0 t0) t ∧
      |∑ j ∈ Finset.Ico 1 (M+1), Sterm M (fun j => s.V j t) (fun j => s.W j t) j| ≤ Cs := by
    intro t ht
    obtain ⟨val, grad⟩ := H t ht
    have q0 : qz (fun j => s.V j t) (fun j => s.W j t) 0 = 0 := by
      refine pos_of_nonpos ?_
      have v := val 0 (Nat.zero_le _)
      have z := Zs_left Q ht (x := 0) le_rfl Q.θ0.le
      have a := abs_le.1 v.1
      have b := abs_le.1 v.2
      have e : ((0:ℕ):ℝ)/M = 0 := by simp
      unfold vs at a
      unfold ws at b
      rw [e] at a b
      have : 2*(C/M) < θ/20 := by
        rw [div_lt_iff₀ Q.θ0] at Mθ
        rw [mul_div_assoc', div_lt_div_iff₀ M0 (by norm_num)]; nlinarith
      rw [sub_zero] at z
      linarith [a.2, b.1]
    have pM : pz (fun j => s.V j t) (fun j => s.W j t) M = 0 := by
      refine pos_of_nonpos ?_
      have v := val M le_rfl
      have z := Zs_right Q ht (x := 1) le_rfl Q.θ1.le
      have a := abs_le.1 v.1
      have b := abs_le.1 v.2
      have e : (M:ℝ)/M = 1 := by field_simp
      unfold vs at a
      unfold ws at b
      rw [e] at a b
      have : 2*(C/M) < (1-θ)/20 := by
        rw [div_lt_iff₀ Q.flip.θ0] at Mθ'
        rw [mul_div_assoc', div_lt_div_iff₀ M0 (by norm_num)]; nlinarith
      linarith [a.1, b.2]
    refine ⟨Ssum_deriv s le_rfl t0T ht q0 pM, ?_⟩
    have small : ∀ i < M, |ga (fun j => s.V j t) i| ≤ D/M ∧ |gb (fun j => s.W j t) i| ≤ D/M := by
      intro i hi
      have one := single_le_sum (f := fun i => |ga (fun j => s.V j t) i - ga (vs M θ t) i|
        + |gb (fun j => s.W j t) i - gb (ws M θ t) i|)
        (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_range.2 hi)
      have tot := one.trans grad
      have x1 : ∀ j ≤ M, (0:ℝ) ≤ (j:ℝ)/M ∧ (j:ℝ)/M ≤ 1 := fun j hj =>
        ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hj) M0.le⟩
      have l := lip_VsWs Q ht (x1 (i+1) (by omega)).1 (x1 (i+1) (by omega)).2
        (x1 i (by omega)).1 (x1 i (by omega)).2
      have e : |(((i+1 : ℕ)):ℝ)/M - (i:ℝ)/M| = 1/M := by
        rw [show (((i+1 : ℕ)):ℝ)/M - (i:ℝ)/M = 1/M by push_cast; ring, abs_of_pos (by positivity)]
      rw [e, ← hL, mul_one_div] at l
      have a : |ga (vs M θ t) i| ≤ L/M := l.1
      have b : |gb (ws M θ t) i| ≤ L/M := by unfold gb ws; rw [abs_sub_comm]; exact l.2
      have eD : D/M = L/M + C/M := by rw [hD]; ring
      have tri : ∀ u v : ℝ, |u| ≤ |u - v| + |v| := fun u v => by
        have := abs_add_le (u-v) v
        rwa [sub_add_cancel] at this
      constructor
      · have := tri (ga (fun j => s.V j t) i) (ga (vs M θ t) i)
        have n := abs_nonneg (gb (fun j => s.W j t) i - gb (ws M θ t) i)
        linarith
      · have := tri (gb (fun j => s.W j t) i) (gb (ws M θ t) i)
        have n := abs_nonneg (ga (fun j => s.V j t) i - ga (vs M θ t) i)
        linarith
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have term : ∀ j ∈ Finset.Ico 1 (M+1), |Sterm M (fun j => s.V j t) (fun j => s.W j t) j| ≤ Cs/M := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      have e1 : j-1+1 = j := by omega
      obtain ⟨a, b⟩ := small (j-1) (by omega)
      set aa := ga (fun j => s.V j t) (j-1) with haa
      set bb := gb (fun j => s.W j t) (j-1) with hbb
      have ab : (s.W (j-1) t - s.V (j-1) t) - (s.W j t - s.V j t) = aa + bb := by
        simp only [haa, hbb, ga, gb, e1]; ring
      have qr := QR_bound ab
      have qe : ∀ i, qq (s.W i t - s.V i t) = qz (fun j => s.V j t) (fun j => s.W j t) i := fun i => by
        unfold qq qz; rw [neg_sub]
      rw [qe, qe] at qr
      have jM : (j:ℝ) ≤ M := by exact_mod_cast (show j ≤ M by omega)
      have j1 : (1:ℝ) ≤ j := by exact_mod_cast hj.1
      have co : |2*(j:ℝ) - M - 1| ≤ M := by rw [abs_le]; constructor <;> linarith
      have DM : 0 ≤ D/M := div_nonneg D0 M0.le
      have a2 : aa^2 ≤ (D/M)^2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) a 2; rwa [sq_abs] at this
      have b2 : bb^2 ≤ (D/M)^2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) b 2; rwa [sq_abs] at this
      have s2 : (|aa|+|bb|)^2 ≤ (2*(D/M))^2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      have A : |(j:ℝ) * (aa^2 - bb^2)/2| ≤ M * (D/M)^2 := by
        rw [abs_div, abs_mul, abs_two, Nat.abs_cast, div_le_iff₀ two_pos]
        have : |aa^2 - bb^2| ≤ 2*(D/M)^2 := by
          refine (abs_sub _ _).trans ?_
          rw [abs_of_nonneg (sq_nonneg aa), abs_of_nonneg (sq_nonneg bb)]; linarith
        refine (mul_le_mul jM this (abs_nonneg _) M0.le).trans (le_of_eq (by ring))
      have B : |(2*(j:ℝ) - M - 1) * ((qz (fun j => s.V j t) (fun j => s.W j t) (j-1) * aa
            + qz (fun j => s.V j t) (fun j => s.W j t) j * bb)
            + ((qz (fun j => s.V j t) (fun j => s.W j t) (j-1))^2
              - (qz (fun j => s.V j t) (fun j => s.W j t) j)^2)/2)| ≤ M * (16*(D/M)^2) := by
        rw [abs_mul]
        refine mul_le_mul co (qr.trans ?_) (abs_nonneg _) M0.le
        nlinarith
      unfold Sterm
      rw [← haa, ← hbb]
      refine (abs_add_le _ _).trans ((add_le_add A B).trans (le_of_eq ?_))
      rw [hCs]; field_simp; ring
    refine (sum_le_sum term).trans ?_
    rw [sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.add_sub_cancel]
    exact le_of_eq (by field_simp)
  have lower : -(Ssum s t0) - Cs*t0 ≤ -(Ssum s 0) := by
    have := le_of_deriv_nonpos (a := 0) (b := t0) (g := fun t => -(Ssum s t) - Cs*t)
      (g' := fun t => -(∑ j ∈ Finset.Ico 1 (M+1), Sterm M (fun j => s.V j t) (fun j => s.W j t) j) - Cs)
      (fun t ht => by
        have h2 : HasDerivWithinAt (fun t : ℝ => Cs*t) Cs (Icc 0 t0) t := by
          simpa using (hasDerivWithinAt_id t (Icc 0 t0)).const_mul Cs
        exact (der t ht).1.neg.sub h2)
      (fun t ht => by
        have := (abs_le.1 (der t ht).2).1
        linarith) t0 (right_mem_Icc.2 t00)
    simpa using this
  have S0 : Ssum s 0 = (4*θ - 2) * (M+1) := by
    unfold Ssum
    have : ∀ i ∈ range (M+1), s.W i 0 - s.V i 0 = 4*θ - 4*((i:ℝ)/M) := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [s.W0 i (by omega), s.V0 i (by omega)]; ring
    rw [sum_congr rfl this, sum_sub_distrib, sum_const, Finset.card_range, ← mul_sum, ← sum_div]
    have g : ∑ i ∈ range (M+1), (i:ℝ) = (M:ℝ)*(M+1)/2 := by
      have := Finset.sum_range_id_mul_two (M+1)
      have c : (∑ i ∈ range (M+1), (i:ℝ)) * 2 = ((M:ℝ)+1) * M := by
        have := congrArg (fun n : ℕ => (n:ℝ)) this
        push_cast at this
        simpa using this
      linear_combination c/2
    rw [g, nsmul_eq_mul]; push_cast; field_simp; ring
  have M1' : (0:ℝ) < M+1 := by linarith
  rw [le_div_iff₀ M1']
  have : Cs*t0 ≤ ε*(M+1) := by
    rw [div_le_iff₀ εpos] at Mε
    linarith
  rw [S0] at lower
  linarith

end Lin

/-! ### Part 9 -/
set_option linter.all false
set_option maxHeartbeats 1000000

namespace Lin

open Set Real Finset Filter
open scoped Topology

variable {θ t0 t T h K : ℝ} {M : ℕ}

/-! ## Linear systems -/

lemma lin_exists {ι : Type*} [Fintype ι] (A : ι → ι → ℝ → ℝ) (g : ι → ℝ → ℝ) (x0 : ι → ℝ)
    {a b : ℝ} (hab : a ≤ b)
    (hA : ∀ i j, ContinuousOn (A i j) (Icc a b)) (hg : ∀ i, ContinuousOn (g i) (Icc a b)) :
    ∃ x : ι → ℝ → ℝ, (∀ i, x i a = x0 i) ∧ ∀ i, ∀ t ∈ Icc a b,
      HasDerivWithinAt (x i) (∑ j, A i j t * x j t + g i t) (Icc a b) t := by
  classical
  set S := b - a with hS
  have S0 : 0 ≤ S := by linarith
  set cl : ℝ → ℝ := fun τ => min b (max a (a+τ)) with hcl
  have clc : Continuous cl := continuous_const.min (continuous_const.max (continuous_const.add continuous_id))
  have clm : ∀ τ, cl τ ∈ Icc a b := fun τ =>
    ⟨le_min hab (le_max_left _ _), min_le_left _ _⟩
  have cle : ∀ τ ∈ Icc 0 S, cl τ = a + τ := fun τ hτ => by
    simp only [hcl]
    rw [max_eq_right (by linarith [hτ.1]), min_eq_right (by linarith [hτ.2])]
  set A' : ι → ι → ℝ → ℝ := fun i j τ => A i j (cl τ) with hA'
  set g' : ι → ℝ → ℝ := fun i τ => g i (cl τ) with hg'
  have A'c : ∀ i j, Continuous (A' i j) := fun i j => (hA i j).comp_continuous clc clm
  have g'c : ∀ i, Continuous (g' i) := fun i => (hg i).comp_continuous clc clm
  -- bounds
  have bA : ∃ B, 0 ≤ B ∧ (∀ i τ, ∑ j, |A' i j τ| ≤ B) ∧ (∀ i τ, |g' i τ| ≤ B) := by
    have cont : ContinuousOn (fun t => ∑ i, ((∑ j, |A i j t|) + |g i t|)) (Icc a b) :=
      continuousOn_finsetSum _ fun i _ =>
        (continuousOn_finsetSum _ fun j _ => (hA i j).abs).add (hg i).abs
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn cont
    have nn : ∀ i t, 0 ≤ (∑ j, |A i j t|) + |g i t| := fun i t =>
      add_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (abs_nonneg _)
    have one : ∀ i τ, (∑ j, |A' i j τ|) + |g' i τ| ≤ B := fun i τ => by
      have h1 := single_le_sum (f := fun i => (∑ j, |A i j (cl τ)|) + |g i (cl τ)|)
        (fun i _ => nn i _) (Finset.mem_univ i)
      have h2 := hB (cl τ) (clm τ)
      rw [Real.norm_eq_abs] at h2
      exact h1.trans ((le_abs_self _).trans h2)
    refine ⟨max B 0, le_max_right _ _, fun i τ => ?_, fun i τ => ?_⟩
    · exact (le_add_of_nonneg_right (abs_nonneg _)).trans ((one i τ).trans (le_max_left _ _))
    · exact (le_add_of_nonneg_left (sum_nonneg fun _ _ => abs_nonneg _)).trans
        ((one i τ).trans (le_max_left _ _))
  obtain ⟨B, B0, BA, Bg⟩ := bA
  set N0 := (∑ i, |x0 i|) + 1 with hN0
  have N00 : 1 ≤ N0 := by
    rw [hN0]; linarith [sum_nonneg (s := Finset.univ) fun i (_ : i ∈ Finset.univ) => abs_nonneg (x0 i)]
  set N := N0 * exp (2*B*S) + 1 with hN
  have N10 : 0 ≤ N := by rw [hN]; positivity
  set f : ℝ → (ι → ℝ) → (ι → ℝ) := fun τ x i => ∑ j, A' i j τ * clip N (x j) + g' i τ with hf
  have clip_le : ∀ y : ℝ, |clip N y| ≤ N ∧ |clip N y| ≤ |y| := by
    intro y
    unfold clip
    have h1 : -N ≤ max (-N) (min N y) := le_max_left _ _
    have h2 : max (-N) (min N y) ≤ N := max_le (by linarith) (min_le_left _ _)
    refine ⟨abs_le.2 ⟨h1, h2⟩, abs_le.2 ⟨?_, ?_⟩⟩
    · refine le_trans ?_ (le_max_right _ _)
      exact le_min (by linarith [abs_nonneg y]) (neg_abs_le y)
    · exact max_le (by linarith [abs_nonneg y]) ((min_le_right _ _).trans (le_abs_self _))
  have clip_lip : ∀ y z : ℝ, |clip N y - clip N z| ≤ |y - z| := by
    intro y z
    unfold clip
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) le_rfl)
  have lip : ∀ τ, LipschitzWith B.toNNReal (f τ) := by
    intro τ
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.coe_toNNReal _ B0]
    refine (dist_pi_le_iff (mul_nonneg B0 dist_nonneg)).2 fun i => ?_
    rw [Real.dist_eq]
    have e : f τ x i - f τ y i = ∑ j, A' i j τ * (clip N (x j) - clip N (y j)) := by
      simp only [hf, mul_sub, sum_sub_distrib]; ring
    rw [e]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum (g := fun j => |A' i j τ| * dist x y) fun j _ => ?_).trans ?_
    · rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ((clip_lip _ _).trans ?_) (abs_nonneg _)
      rw [← Real.dist_eq]; exact dist_le_pi_dist x y j
    · rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (BA i τ) dist_nonneg
  have fb : ∀ τ x, ‖f τ x‖ ≤ (B*N + B).toNNReal := by
    intro τ x
    have nn : 0 ≤ B*N + B := add_nonneg (mul_nonneg B0 N10) B0
    rw [Real.coe_toNNReal _ nn]
    refine (pi_norm_le_iff_of_nonneg nn).2 fun i => ?_
    rw [Real.norm_eq_abs]
    refine (abs_add_le _ _).trans (add_le_add ?_ (Bg i τ))
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum (g := fun j => |A' i j τ| * N) fun j _ => ?_).trans ?_
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (clip_le _).1 (abs_nonneg _)
    · rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (BA i τ) N10
  have cont : ∀ x, Continuous (f · x) := fun x =>
    continuous_pi fun i => (continuous_finsetSum _ fun j _ => (A'c i j).mul continuous_const).add (g'c i)
  obtain ⟨u, u0, du⟩ := exists_ode f B.toNNReal (B*N+B).toNNReal lip cont fb x0 S0
  have du' : ∀ i, ∀ τ ∈ Icc 0 S, HasDerivWithinAt (fun τ => u τ i) (f τ (u τ) i) (Icc 0 S) τ :=
    fun i τ hτ => (hasDerivWithinAt_pi.1 (du τ hτ)) i
  -- the clamp is never active
  set Z : ℝ → ℝ := fun τ => N0 * exp (2*B*τ) with hZ
  have Z1 : ∀ τ ∈ Icc 0 S, 1 ≤ Z τ := by
    intro τ hτ
    have : 1 ≤ exp (2*B*τ) := one_le_exp (mul_nonneg (by linarith) hτ.1)
    exact le_trans (by norm_num) (mul_le_mul N00 this zero_le_one (by linarith))
  have bnd : ∀ q : Bool × ι, ∀ τ ∈ Icc 0 S,
      (if q.1 then 1 else -1) * u τ q.2 - Z τ ≤ 0 := by
    refine vector_le_zero' (C := B) B0
      (v := fun (q : Bool × ι) τ => (if q.1 then 1 else -1) * u τ q.2 - Z τ)
      (v' := fun (q : Bool × ι) τ => (if q.1 then 1 else -1) * f τ (u τ) q.2 - N0 * (exp (2*B*τ) * (2*B)))
      ?_ ?_ ?_
    · intro q τ hτ
      refine ((du' q.2 τ hτ).const_mul _).sub ?_
      have := (((hasDerivAt_id τ).const_mul (2*B)).exp).const_mul N0
      simp only [mul_one, id] at this
      exact this.hasDerivWithinAt
    · intro q
      have e : u 0 q.2 = x0 q.2 := by rw [u0]
      have one := single_le_sum (f := fun i => |x0 i|) (fun i _ => abs_nonneg _) (Finset.mem_univ q.2)
      have : (if q.1 then (1:ℝ) else -1) * x0 q.2 ≤ |x0 q.2| := by
        split
        · rw [one_mul]; exact le_abs_self _
        · rw [neg_one_mul]; exact neg_le_abs _
      simp only [hZ, mul_zero, exp_zero, mul_one, e]
      rw [hN0]; linarith
    · intro τ hτ q _
      set Sm := ∑ q : Bool × ι, max ((if q.1 then 1 else -1) * u τ q.2 - Z τ) 0 with hSm
      have Sm0 : 0 ≤ Sm := sum_nonneg fun _ _ => le_max_right _ _
      have ab : ∀ j, |u τ j| ≤ Z τ + Sm := by
        intro j
        have one : ∀ c : Bool, (if c then (1:ℝ) else -1) * u τ j - Z τ ≤ Sm := fun c =>
          (le_max_left _ _).trans (single_le_sum
            (f := fun q : Bool × ι => max ((if q.1 then 1 else -1) * u τ q.2 - Z τ) 0)
            (fun _ _ => le_max_right _ _) (Finset.mem_univ (c, j)))
        have a := one true
        have c := one false
        simp only [if_true, one_mul, Bool.false_eq_true, if_false, neg_one_mul] at a c
        exact abs_le.2 ⟨by linarith, by linarith⟩
      have le1 : (if q.1 then (1:ℝ) else -1) * f τ (u τ) q.2 ≤ B * (Z τ + Sm) + B := by
        have s1 : (if q.1 then (1:ℝ) else -1) * f τ (u τ) q.2 ≤ |f τ (u τ) q.2| := by
          split
          · rw [one_mul]; exact le_abs_self _
          · rw [neg_one_mul]; exact neg_le_abs _
        refine s1.trans ((abs_add_le _ _).trans (add_le_add ?_ (Bg _ _)))
        refine (abs_sum_le_sum_abs _ _).trans ?_
        refine (sum_le_sum (g := fun j => |A' q.2 j τ| * (Z τ + Sm)) fun j _ => ?_).trans ?_
        · rw [abs_mul]
          exact mul_le_mul_of_nonneg_left ((clip_le _).2.trans (ab j)) (abs_nonneg _)
        · rw [← sum_mul]
          exact mul_le_mul_of_nonneg_right (BA _ _) (by linarith [Z1 τ hτ])
      have z := Z1 τ hτ
      have : B ≤ B * Z τ := le_mul_of_one_le_right B0 z
      have e : N0 * (exp (2*B*τ) * (2*B)) = 2*B*Z τ := by simp only [hZ]; ring
      rw [e]
      nlinarith
  have small : ∀ τ ∈ Icc 0 S, ∀ j, clip N (u τ j) = u τ j := by
    intro τ hτ j
    refine clip_of ?_
    have a := bnd (true, j) τ hτ
    have c := bnd (false, j) τ hτ
    simp only [if_true, one_mul, Bool.false_eq_true, if_false, neg_one_mul] at a c
    have : Z τ ≤ N0 * exp (2*B*S) := by
      refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by linarith)
      exact mul_le_mul_of_nonneg_left hτ.2 (by linarith)
    rw [hN]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  refine ⟨fun i t => u (t-a) i, fun i => by simp [u0], fun i t ht => ?_⟩
  have mt : t - a ∈ Icc 0 S := ⟨by linarith [ht.1], by rw [hS]; linarith [ht.2]⟩
  have d := du' i (t-a) mt
  have inner : HasDerivWithinAt (fun t => t - a) 1 (Icc a b) t :=
    ((hasDerivAt_id t).sub_const a).hasDerivWithinAt
  have maps : MapsTo (fun t => t - a) (Icc a b) (Icc 0 S) := fun x hx =>
    ⟨by simp only; linarith [hx.1], by simp only; rw [hS]; linarith [hx.2]⟩
  have c := d.comp t inner maps
  rw [mul_one] at c
  refine c.congr_deriv ?_
  have e : cl (t-a) = t := by rw [cle _ mt]; ring
  simp only [hf, small _ mt, hA', hg', e]

/-- coupling of the two rows: a_k with b_(k+1), b_k with a_(k-1) -/
def cp (n : ℕ) (u : Bool → ℕ → ℝ) (β : Bool) (k : ℕ) : ℝ :=
  if β then (if 0 < k then u false (k-1) else 0) + u true k
  else u false k + (if k+1 < n then u true (k+1) else 0)

noncomputable def Op (n : ℕ) (r l : Bool → ℕ → ℝ) (c : ℝ) (u : Bool → ℕ → ℝ) (β : Bool) (k : ℕ) : ℝ :=
  Tr n (r β) (l β) (u β) k + c * cp n u β k

lemma trx_exists (n : ℕ) (r l g : Bool → ℕ → ℝ → ℝ) (c : ℝ) (x0 : Bool → ℕ → ℝ) {a b : ℝ}
    (hab : a ≤ b) (hr : ∀ β k, k < n → ContinuousOn (r β k) (Icc a b))
    (hl : ∀ β k, k < n → ContinuousOn (l β k) (Icc a b))
    (hg : ∀ β k, k < n → ContinuousOn (g β k) (Icc a b)) :
    ∃ u : Bool → ℕ → ℝ → ℝ, (∀ β, ∀ k < n, u β k a = x0 β k) ∧ ∀ β, ∀ k < n, ∀ t ∈ Icc a b,
      HasDerivWithinAt (u β k)
        (Op n (fun β j => r β j t) (fun β j => l β j t) c (fun β j => u β j t) β k + g β k t)
        (Icc a b) t := by
  classical
  -- the matrix, as the operator applied to the basis
  set e : Bool × Fin n → Bool → ℕ → ℝ :=
    fun p β k => if β = p.1 ∧ k = p.2.val then 1 else 0 with he
  set A : Bool × Fin n → Bool × Fin n → ℝ → ℝ := fun q p t =>
    Op n (fun β j => r β j t) (fun β j => l β j t) c (e p) q.1 q.2.val with hA
  have Ac : ∀ q p, ContinuousOn (A q p) (Icc a b) := by
    intro q p
    obtain ⟨β, k⟩ := q
    have k2 := k.2
    simp only [hA, Op, Tr]
    refine ContinuousOn.add (ContinuousOn.add (ContinuousOn.add ?_ ?_) ?_) continuousOn_const
    · exact ((hr β _ k2).add (hl β _ k2)).neg.mul continuousOn_const
    · show ContinuousOn (fun t => if 0 < k.val then r β (k.val-1) t * e p β (k.val-1) else 0) (Icc a b)
      by_cases hk : 0 < k.val
      · simp only [hk, if_true]; exact (hr β _ (by omega)).mul continuousOn_const
      · simp only [hk, if_false]; exact continuousOn_const
    · show ContinuousOn (fun t => if k.val+1 < n then l β (k.val+1) t * e p β (k.val+1) else 0) (Icc a b)
      by_cases hk : k.val+1 < n
      · simp only [hk, if_true]; exact (hl β _ hk).mul continuousOn_const
      · simp only [hk, if_false]; exact continuousOn_const
  obtain ⟨x, x0', dx⟩ := lin_exists A (fun q t => g q.1 q.2.val t) (fun q => x0 q.1 q.2.val) hab Ac
    (fun q => hg _ _ q.2.2)
  set u : Bool → ℕ → ℝ → ℝ := fun β k t => if hk : k < n then x (β, ⟨k, hk⟩) t else 0 with hu
  have ux : ∀ β, ∀ k (hk : k < n), u β k = x (β, ⟨k, hk⟩) := fun β k hk => by
    funext t; simp only [hu, dif_pos hk]
  refine ⟨u, fun β k hk => by rw [ux β k hk, x0'], fun β k hk t ht => ?_⟩
  rw [ux β k hk]
  refine (dx (β, ⟨k, hk⟩) t ht).congr_deriv ?_
  congr 1
  -- linearity
  have expand : ∀ β' : Bool, ∀ j < n, u β' j t = ∑ p : Bool × Fin n, e p β' j * x p t := by
    intro β' j hj
    rw [sum_eq_single (β', (⟨j, hj⟩ : Fin n))]
    · simp only [he, and_self, if_true, one_mul]; rw [ux β' j hj]
    · intro p _ hp
      simp only [he]
      rw [if_neg, zero_mul]
      rintro ⟨h1, h2⟩
      apply hp
      obtain ⟨p1, p2⟩ := p
      simp only at h1 h2
      subst h1; subst h2; rfl
    · simp
  have lin : Op n (fun β j => r β j t) (fun β j => l β j t) c (fun β j => u β j t) β k
      = ∑ p : Bool × Fin n,
        Op n (fun β j => r β j t) (fun β j => l β j t) c (e p) β k * x p t := by
    have ite_sum : ∀ (P : Prop) [Decidable P] (a : ℝ) (β' : Bool) (j : ℕ), (P → j < n) →
        (if P then a * u β' j t else 0) = ∑ p : Bool × Fin n, (if P then a * e p β' j else 0) * x p t := by
      intro P _ a β' j hj
      split_ifs with hP
      · rw [expand β' j (hj hP), mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      · simp
    have ite_sum1 : ∀ (P : Prop) [Decidable P] (β' : Bool) (j : ℕ), (P → j < n) →
        (if P then u β' j t else 0) = ∑ p : Bool × Fin n, (if P then e p β' j else 0) * x p t := by
      intro P _ β' j hj
      simpa only [one_mul] using ite_sum P 1 β' j hj
    have plain : ∀ (a : ℝ) (β' : Bool), a * u β' k t = ∑ p : Bool × Fin n, (a * e p β' k) * x p t := by
      intro a β'
      rw [expand β' k hk, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    have T : Tr n (fun j => r β j t) (fun j => l β j t) (fun j => u β j t) k
        = ∑ p : Bool × Fin n, Tr n (fun j => r β j t) (fun j => l β j t) (e p β) k * x p t := by
      unfold Tr
      rw [plain, ite_sum (0 < k) _ β (k-1) (fun _ => by omega),
        ite_sum (k+1 < n) _ β (k+1) (fun h => h), ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    have C : cp n (fun β j => u β j t) β k = ∑ p : Bool × Fin n, cp n (e p) β k * x p t := by
      cases β
      · simp only [cp, Bool.false_eq_true, if_false]
        rw [ite_sum1 (k+1 < n) true (k+1) (fun h => h), expand false k hk, ← sum_add_distrib]
        exact sum_congr rfl fun _ _ => by ring
      · simp only [cp, if_true]
        rw [ite_sum1 (0 < k) false (k-1) (fun _ => by omega), expand true k hk, ← sum_add_distrib]
        exact sum_congr rfl fun _ _ => by ring
    unfold Op
    rw [T, C, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [lin]

/-- maximum principle for these systems -/
lemma trx_sub (n : ℕ) (r l v v' : Bool → ℕ → ℝ → ℝ) (c R : ℝ) (c0 : 0 ≤ c) (R0 : 0 ≤ R) {a b : ℝ}
    (hr : ∀ t ∈ Icc a b, ∀ β, ∀ k < n, 0 ≤ r β k t ∧ r β k t ≤ R)
    (hl : ∀ t ∈ Icc a b, ∀ β, ∀ k < n, 0 ≤ l β k t ∧ l β k t ≤ R)
    (hv : ∀ β, ∀ k < n, ∀ t ∈ Icc a b, HasDerivWithinAt (v β k) (v' β k t) (Icc a b) t)
    (h0 : ∀ β, ∀ k < n, v β k a ≤ 0)
    (h : ∀ t ∈ Icc a b, ∀ β, ∀ k < n, 0 < v β k t →
      v' β k t ≤ Op n (fun β j => r β j t) (fun β j => l β j t) c (fun β j => v β j t) β k) :
    ∀ β, ∀ k < n, ∀ t ∈ Icc a b, v β k t ≤ 0 := by
  have main : ∀ q : Bool × Fin n, ∀ t ∈ Icc a b, v q.1 q.2.val t ≤ 0 := by
    refine vector_le_zero' (C := 2*R + 2*c) (by positivity)
      (v := fun (q : Bool × Fin n) t => v q.1 q.2.val t) (v' := fun (q : Bool × Fin n) t => v' q.1 q.2.val t)
      (fun q t ht => hv _ _ q.2.2 t ht) (fun q => h0 _ _ q.2.2) (fun t ht q hpos => ?_)
    obtain ⟨β, k⟩ := q
    have k2 := k.2
    set S := ∑ q : Bool × Fin n, max (v q.1 q.2.val t) 0 with hS
    have S0 : 0 ≤ S := sum_nonneg fun _ _ => le_max_right _ _
    have leS : ∀ β', ∀ j < n, v β' j t ≤ S := fun β' j hj =>
      (le_max_left _ _).trans (single_le_sum (f := fun q : Bool × Fin n => max (v q.1 q.2.val t) 0)
        (fun _ _ => le_max_right _ _) (Finset.mem_univ (β', (⟨j, hj⟩ : Fin n))))
    refine (h t ht β k.val k2 hpos).trans ?_
    unfold Op Tr
    have a1 : -(r β k.val t + l β k.val t) * v β k.val t ≤ 0 := by
      have := mul_nonneg (add_nonneg (hr t ht β _ k2).1 (hl t ht β _ k2).1) hpos.le
      linarith [neg_mul (r β k.val t + l β k.val t) (v β k.val t)]
    have a2 : (if 0 < k.val then r β (k.val-1) t * v β (k.val-1) t else 0) ≤ R * S := by
      split_ifs with hk
      · have hj : k.val - 1 < n := by omega
        exact (mul_le_mul_of_nonneg_left (leS β _ hj) (hr t ht β _ hj).1).trans
          (mul_le_mul_of_nonneg_right (hr t ht β _ hj).2 S0)
      · exact mul_nonneg R0 S0
    have a3 : (if k.val+1 < n then l β (k.val+1) t * v β (k.val+1) t else 0) ≤ R * S := by
      split_ifs with hk
      · exact (mul_le_mul_of_nonneg_left (leS β _ hk) (hl t ht β _ hk).1).trans
          (mul_le_mul_of_nonneg_right (hl t ht β _ hk).2 S0)
      · exact mul_nonneg R0 S0
    have a4 : cp n (fun β j => v β j t) β k.val ≤ 2*S := by
      unfold cp
      cases β
      · simp only [Bool.false_eq_true, if_false]
        have x := leS false _ k2
        split_ifs with hk
        · linarith [leS true _ hk]
        · linarith
      · simp only [if_true]
        have x := leS true _ k2
        split_ifs with hk
        · linarith [leS false (k.val-1) (by omega)]
        · linarith
    have := mul_le_mul_of_nonneg_left a4 c0
    have e : (2*R+2*c)*S = R*S + R*S + c*(2*S) := by ring
    rw [e]
    linarith
  exact fun β k hk t ht => main (β, ⟨k, hk⟩) t ht

end Lin

/-! ### Part 10 -/
set_option linter.all false
set_option maxHeartbeats 1000000

namespace Lin

open Set Real Finset Filter
open scoped Topology

variable {θ t0 t T h K : ℝ} {M : ℕ}

/-! ## The branch as two monotone parts -/

/-- the branch profile W on the left of theta, as a function of d -/
noncomputable def wd (t z : ℝ) : ℝ := -2*z + 4*z/(1+2*t*z)

lemma wd_zero (t : ℝ) : wd t 0 = 0 := by simp [wd]

/-- increments of wd -/
lemma wd_sub {t y z : ℝ} (ht : 0 ≤ t) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    wd t y - wd t z = (4/((1+2*t*y)*(1+2*t*z)) - 2) * (y - z) := by
  have a : 0 < 1+2*t*y := by have := mul_nonneg ht hy; linarith
  have b : 0 < 1+2*t*z := by have := mul_nonneg ht hz; linarith
  unfold wd; field_simp; ring

/-- bounds on the slope of wd for small arguments -/
lemma wd_slope {t y z b : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1/3) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (yb : y ≤ b) (zb : z ≤ b) (hb : b ≤ 1/100) :
    2 - 6*b ≤ 4/((1+2*t*y)*(1+2*t*z)) - 2 ∧ 4/((1+2*t*y)*(1+2*t*z)) - 2 ≤ 2 := by
  have b0 : 0 ≤ b := hy.trans yb
  have a : 1 ≤ 1+2*t*y := by have := mul_nonneg ht hy; linarith
  have c : 1 ≤ 1+2*t*z := by have := mul_nonneg ht hz; linarith
  have u : 1+2*t*y ≤ 1+2/3*b := by
    have := mul_le_mul ht1 yb hy (by norm_num : (0:ℝ) ≤ 1/3)
    linarith
  have v : 1+2*t*z ≤ 1+2/3*b := by
    have := mul_le_mul ht1 zb hz (by norm_num : (0:ℝ) ≤ 1/3)
    linarith
  have P1 : 1 ≤ (1+2*t*y)*(1+2*t*z) := by
    have := mul_le_mul a c zero_le_one (by linarith)
    linarith
  have P2 : (1+2*t*y)*(1+2*t*z) ≤ (1+2/3*b)^2 := by
    rw [pow_two]; exact mul_le_mul u v (by linarith) (by linarith)
  have P0 : 0 < (1+2*t*y)*(1+2*t*z) := by linarith
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ P0]
    have := mul_le_mul_of_nonneg_left P2 (show 0 ≤ 2 - 6*b + 2 by linarith)
    refine this.trans ?_
    have : 0 ≤ b^2 := sq_nonneg _
    have : b^3 ≥ 0 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hb (sq_nonneg b)]
  · have : 4/((1+2*t*y)*(1+2*t*z)) ≤ 4 := by
      rw [div_le_iff₀ P0]; linarith
    linarith

noncomputable def dL (θ t x : ℝ) : ℝ := dd θ t x
noncomputable def dR (θ t x : ℝ) : ℝ := dd (1-θ) t (1-x)

lemma Vs_split {θ t x : ℝ} (P : Par θ t) (P' : Par (1-θ) t) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Vs θ t x = -2 * dL θ t x + wd t (dR θ t x) ∧ Ws θ t x = wd t (dL θ t x) - 2 * dR θ t x := by
  unfold dL dR
  rcases le_or_gt x θ with h | h
  · have e : dd (1-θ) t (1-x) = 0 := dd_ge (by linarith)
    simp only [Vs, Ws, if_pos h, e, wd_zero, pf]
    constructor
    · ring
    · unfold wd; ring
  · have e : dd θ t x = 0 := dd_ge h.le
    have h' : ¬ x ≤ θ := not_le.2 h
    simp only [Vs, Ws, if_neg h', e, wd_zero, pf]
    constructor
    · unfold wd; ring
    · ring

/-- dd is nonincreasing -/
lemma dd_antitone {θ t x y : ℝ} (P : Par θ t) (hs : 4*t*θ < 1) (hx : -1 < x) (hxy : x ≤ y) :
    dd θ t y ≤ dd θ t x := by
  have hy : -1 < y := hx.trans_le hxy
  rcases le_or_gt θ y with h | h
  · rw [dd_ge h]; exact dd_nonneg P hx
  · have hxθ : x ≤ θ := hxy.trans h.le
    have e := cF_sub θ t (dd θ t x) (dd θ t y)
    rw [dd_eq P hx hxθ, dd_eq P hy h.le] at e
    have S0 : 0 < Sl θ t (dd θ t x) (dd θ t y) :=
      lt_of_lt_of_le (by linarith) (Sl_ge0 P (dd_nonneg P hx) (dd_nonneg P hy))
    by_contra c
    push Not at c
    have := mul_neg_of_neg_of_pos (show dd θ t x - dd θ t y < 0 by linarith) S0
    linarith

/-! ## Section 2 -/

structure Sec2 (M : ℕ) (θ h T : ℝ) (s : Sol M θ T) (ρ : ℝ) (j1 n : ℕ)
    (As Al B : ℕ → ℝ → ℝ) : Prop where
  pos : ∀ t ∈ Icc (t0h h) T, ∀ k < n, 0 ≤ As k t ∧ 0 ≤ Al k t ∧ 0 ≤ B k t
  mass : ∀ t ∈ Icc (t0h h) T, ∑ k ∈ range n, (As k t + Al k t) ≤ 6000*h
  small : ∀ t ∈ Icc (t0h h) T, ∑ k ∈ range n, As k t ≤ 2*ρ*h + 10000000*h^2
  comp : ∀ t ∈ Icc (t0h h) T, ∀ k < n,
    B k t ≤ (1 + 10000000*h^2) * (As k t + Al k t) - ρ*h * Al k t
  diff : ∀ t ∈ Icc (t0h h) T, ∑ k ∈ range n, |As k t + Al k t - B k t| ≤ 30000000*h^2
  lem1 : ∀ t ∈ Icc (t0h h) T,
    ∑ k ∈ (range n).filter (fun k => θ - 3*(1-θ)/4 ≤ ((j1+k : ℕ):ℝ)/M),
      (|ga (fun j => s.V j t) (j1+k) * (if j1+k < M then 1 else 0) - (As k t + Al k t)|
        + |gb (fun j => s.W j t) (j1+k-1) - B k t|) ≤ 10000000000*h^3

/-! ### Objects on J = {j1, ..., M}, index k = i - j1 -/

noncomputable def incV (M : ℕ) (θ t : ℝ) (i : ℕ) : ℝ := if i < M then vs M θ t (i+1) - vs M θ t i else 0
noncomputable def incW (M : ℕ) (θ t : ℝ) (i : ℕ) : ℝ := ws M θ t (i-1) - ws M θ t i
noncomputable def pR (s : Sol M θ T) (i : ℕ) (t : ℝ) : ℝ := pz (fun j => s.V j t) (fun j => s.W j t) i
noncomputable def qR (s : Sol M θ T) (i : ℕ) (t : ℝ) : ℝ := qz (fun j => s.V j t) (fun j => s.W j t) i
noncomputable def raR (s : Sol M θ T) (j1 : ℕ) (_ : Bool) (k : ℕ) (t : ℝ) : ℝ :=
  (((j1+k : ℕ):ℝ)+1) * pR s (j1+k) t
noncomputable def laR (s : Sol M θ T) (j1 : ℕ) (_ : Bool) (k : ℕ) (t : ℝ) : ℝ :=
  ((M:ℝ) - ((j1+k : ℕ):ℝ)) * qR s (j1+k) t
noncomputable def alR (s : Sol M θ T) (j1 k : ℕ) (t : ℝ) : ℝ :=
  ga (fun j => s.V j t) (j1+k) * (if j1+k < M then 1 else 0)
noncomputable def beR (s : Sol M θ T) (j1 k : ℕ) (t : ℝ) : ℝ := gb (fun j => s.W j t) (j1+k-1)
noncomputable def rbR (s : Sol M θ T) (j1 : ℕ) (β : Bool) (k : ℕ) (t : ℝ) : ℝ :=
  if β then ((j1+k : ℕ):ℝ) * pR s (j1+k) t else raR s j1 false k t
noncomputable def lbR (s : Sol M θ T) (j1 : ℕ) (β : Bool) (k : ℕ) (t : ℝ) : ℝ :=
  if β then ((M:ℝ) - ((j1+k : ℕ):ℝ) + 1) * qR s (j1+k) t else laR s j1 false k t

lemma Tr_lin (n : ℕ) (r l f g h : ℕ → ℝ) (a b c : ℝ) (k : ℕ) :
    Tr n r l (fun j => a * f j + b * g j + c * h j) k
      = a * Tr n r l f k + b * Tr n r l g k + c * Tr n r l h k := by
  unfold Tr
  split_ifs <;> ring

end Lin

/-! ### Part 11 -/
set_option linter.all false
set_option maxHeartbeats 1000000

namespace Lin

open Set Real Finset Filter
open scoped Topology

variable {θ t0 t T h K : ℝ} {M : ℕ}

/-- the data of the three comparison solutions at t0 -/
lemma sec2_data (P : HP K h T) {M : ℕ} (M8 : 8 ≤ M) (Mi : 1/(M:ℝ) ≤ h^2) {L C2 CE : ℝ}
    (hL : L = 6/(1-4*t0h h)) (C20 : 0 ≤ C2)
    (SD : ∀ t ∈ Icc 0 (t0h h), ∀ x δ : ℝ, 0 < δ → δ ≤ x → x + δ ≤ 1 → 2*δ < |x - thK K h| →
      |Vs (thK K h) t (x+δ) - 2 * Vs (thK K h) t x + Vs (thK K h) t (x-δ)| ≤ C2*δ^2
      ∧ |Ws (thK K h) t (x+δ) - 2 * Ws (thK K h) t x + Ws (thK K h) t (x-δ)| ≤ C2*δ^2)
    (hCE : CE = 15 * L + 2 * C2) (MCE : CE/M ≤ h^5) (ML : L/M ≤ h^2)
    (ρ : ℝ) (ρ0 : 0 < ρ) (ρ1 : ρ ≤ 1) {j1 n : ℕ} (j12 : 2 ≤ j1)
    (j1ge : (M:ℝ)*(thK K h - K*h^2) ≤ j1) (j1le : (j1:ℝ) ≤ M*(thK K h - K*h^2) + 1)
    (j1M : j1 ≤ M) (jn : j1 + n = M+1) :
    ∃ as0 al0 b0 E : ℕ → ℝ, (∀ k < n, 0 ≤ as0 k) ∧ (∀ k < n, 0 ≤ al0 k) ∧ (∀ k < n, 0 ≤ b0 k)
      ∧ (∀ k < n, b0 k ≤ (1+10000000*h^2) * (as0 k + al0 k) - ρ*h * al0 k)
      ∧ ∑ k ∈ range n, (as0 k + al0 k) ≤ 4700*h
      ∧ ∑ k ∈ range n, b0 k ≤ 6000*h
      ∧ ∑ k ∈ range n, |as0 k + al0 k - b0 k| ≤ 30000000*h^2
      ∧ ∑ k ∈ range n, as0 k ≤ 2*ρ*h + 10000000*h^2
      ∧ (∀ k, 0 ≤ E k) ∧ ∑ k ∈ range n, E k ≤ 2*h^5
      ∧ (∀ k, as0 k + al0 k = incV M (thK K h) (t0h h) (j1+k) + E k)
      ∧ (∀ k, b0 k = incW M (thK K h) (t0h h) (j1+k))
      ∧ j1 < M := by
  have Q := P.pre
  have h0 := P.h0
  have h1 := P.h1
  have Kh := P.Kh
  have h2 : 0 < h^2 := pow_pos h0 2
  set θ := thK K h with hθ
  set t0 := t0h h with ht0
  set κ := K*h^2 with hκ
  have κ0 : 0 < κ := Kh.2.1
  have θκ : θ = 1 - κ := rfl
  have h1θ : 1 - θ = κ := by rw [θκ]; ring
  have t00 : 0 ≤ t0 := Q.t00
  have t0T : t0 ≤ T := P.tT
  have t0q : t0 < 1/4 := Q.t01
  have t0h' : 1/5 ≤ t0 := by rw [ht0]; unfold t0h; linarith
  have len := P.len
  have Pt : Par θ t0 := Q.par (right_mem_Icc.2 t00)
  have Pt' : Par (1-θ) t0 := Q.flip.par (right_mem_Icc.2 t00)
  have sθ : 4*t0*θ < 1 := by
    have := mul_le_mul (show 4*t0 ≤ 1 by linarith) Q.θ1.le Q.θ0.le zero_le_one
    have := mul_lt_mul_of_pos_right (show 4*t0 < 1 by linarith) Q.θ0
    linarith [Q.θ1]
  have sθ' : 4*t0*(1-θ) < 1 := by
    have := mul_lt_mul_of_pos_right (show 4*t0 < 1 by linarith) Q.flip.θ0
    linarith [Q.flip.θ1]
  have m0 : 0 < 1-4*t0 := by linarith
  have L0 : 0 ≤ L := by rw [hL]; positivity
  have CE0 : 0 ≤ CE := by rw [hCE]; positivity
  have CE0 : 0 ≤ CE := by rw [hCE]; positivity
  have M0 : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have Mne : (M:ℝ) ≠ 0 := M0.ne'
  have Mi0 : 0 < 1/(M:ℝ) := by positivity
  have h2s : h^2 ≤ h/10000000 := by
    have := mul_le_mul_of_nonneg_left h1 h0.le
    rw [pow_two]; linarith
  have θκ0 : 1/2 ≤ θ - κ := by rw [θκ]; linarith [Kh.1]
  set x : ℕ → ℝ := fun i => (i:ℝ)/M with hx
  have x0 : ∀ i, 0 ≤ x i := fun i => by simp only [hx]; positivity
  have x1 : ∀ i ≤ M, x i ≤ 1 := fun i hi =>
    div_le_one_of_le₀ (by exact_mod_cast hi) M0.le
  have xmono : ∀ i j : ℕ, i ≤ j → x i ≤ x j := fun i j hij =>
    div_le_div_of_nonneg_right (by exact_mod_cast hij) M0.le
  have xsucc : ∀ i : ℕ, x (i+1) = x i + 1/M := fun i => by simp only [hx]; push_cast; ring
  have xj : ∀ i, j1 - 1 ≤ i → θ - κ - 1/M ≤ x i := by
    intro i hi
    have a : θ - κ ≤ x j1 := by
      simp only [hx]; rw [le_div_iff₀ M0]; linarith
    have e : x (j1-1) = x j1 - 1/M := by
      have := xsucc (j1-1)
      rw [show j1-1+1 = j1 by omega] at this
      linarith
    linarith [xmono _ _ hi]
  -- d on J and next to it
  set d : ℕ → ℝ := fun i => dL θ t0 (x i) with hd
  set e : ℕ → ℝ := fun i => dR θ t0 (x i) with he
  have d0 : ∀ i, 0 ≤ d i := fun i => dd_nonneg Pt (by linarith [x0 i])
  have e0 : ∀ i ≤ M, 0 ≤ e i := fun i hi => dd_nonneg Pt' (by linarith [x1 i hi])
  have eκ : ∀ i ≤ M, e i ≤ κ := fun i hi => by
    have := dd_le Pt' (x := 1 - x i) (by linarith [x1 i hi])
    rw [h1θ] at this
    simp only [he, dR, h1θ]; exact this
  have danti : ∀ i j, i ≤ j → d j ≤ d i := fun i j hij =>
    dd_antitone Pt sθ (by linarith [x0 i]) (xmono _ _ hij)
  have emono : ∀ i j, i ≤ j → j ≤ M → e i ≤ e j := fun i j hij hj =>
    dd_antitone Pt' sθ' (by linarith [x1 j hj]) (by linarith [xmono _ _ hij])
  have dJ : ∀ i, j1 - 1 ≤ i → d i ≤ 2100*h := by
    intro i hi
    have key : d i ^ 2 ≤ (2100*h)^2 := by
      rcases le_or_gt (x i) θ with hl | hl
      · have a := d_sq_t0 P (x0 i) hl
        have b := xj i hi
        have c : θ - x i ≤ κ + h^2 := by linarith
        have : d i ^ 2 ≤ 2*(θ - x i) := a
        nlinarith [Kh.2.2.2]
      · have : d i = 0 := dd_ge hl.le
        rw [this]; nlinarith
    exact (sq_le_sq₀ (d0 i) (by linarith)).1 key
  have dsmall : ∀ i, j1 - 1 ≤ i → d i ≤ 2100*h := dJ
  have eh : ∀ i ≤ M, e i ≤ 2000000*h^2 := fun i hi => (eκ i hi).trans Kh.2.2.2
  have split : ∀ i ≤ M, vs M θ t0 i = -2 * d i + wd t0 (e i)
      ∧ ws M θ t0 i = wd t0 (d i) - 2 * e i := fun i hi => Vs_split Pt Pt' (x0 i) (x1 i hi)
  have t03 : t0 ≤ 1/3 := by linarith
  -- increments
  set as : ℕ → ℝ := fun i => if i < M then vs M θ t0 (i+1) - vs M θ t0 i else 0 with has
  set bs : ℕ → ℝ := fun i => ws M θ t0 (i-1) - ws M θ t0 i with hbs
  have inc : ∀ i, j1 - 1 < i → i ≤ M → ∃ κd κe Δd Δe : ℝ, 0 ≤ Δd ∧ 0 ≤ Δe ∧
      vs M θ t0 i - vs M θ t0 (i-1) = 2*Δd + κe*Δe ∧ bs i = κd*Δd + 2*Δe ∧
      2 - 6*(2100*h) ≤ κd ∧ κd ≤ 2 ∧ 2 - 6*(2000000*h^2) ≤ κe ∧ κe ≤ 2 ∧
      Δd = d (i-1) - d i ∧ Δe = e i - e (i-1) ∧ (0 < d i → Δe = 0) ∧
      (ρ*h ≤ d i → κd ≤ 2 - 2*(ρ*h)) := by
    intro i hij hiM
    have i1 : i - 1 ≤ M := by omega
    have imm : i - 1 ≤ i := Nat.sub_le _ _
    set κd := 4/((1+2*t0*d (i-1))*(1+2*t0*d i)) - 2 with hκd
    set κe := 4/((1+2*t0*e i)*(1+2*t0*e (i-1))) - 2 with hκe
    have Kd := wd_slope (b := 2100*h) t00 t03 (d0 (i-1)) (d0 i) (dJ (i-1) (by omega))
      (dJ i (by omega)) (by linarith)
    have Ke := wd_slope (b := 2000000*h^2) t00 t03 (e0 i hiM) (e0 _ i1) (eh i hiM) (eh _ i1)
      (by linarith)
    have wdd := wd_sub t00 (d0 (i-1)) (d0 i)
    have wde := wd_sub t00 (e0 i hiM) (e0 _ i1)
    rw [← hκd] at wdd
    rw [← hκe] at wde
    refine ⟨κd, κe, d (i-1) - d i, e i - e (i-1), by linarith [danti _ _ imm],
      by linarith [emono _ _ imm hiM], ?_, ?_, Kd.1, Kd.2, Ke.1, Ke.2, rfl, rfl, ?_, ?_⟩
    · rw [(split i hiM).1, (split _ i1).1]; linear_combination wde
    · simp only [hbs]; rw [(split i hiM).2, (split _ i1).2]; linear_combination wdd
    · intro dpos
      have xl : x i < θ := by
        by_contra c
        push Not at c
        have : d i = 0 := dd_ge c
        linarith
      have z : ∀ j, j ≤ i → e j = 0 := fun j hj => by
        show dd (1-θ) t0 (1 - x j) = 0
        exact dd_ge (by linarith [xmono _ _ hj])
      rw [z i le_rfl, z (i-1) imm, sub_self]
    · intro long
      have a : ρ*h ≤ d (i-1) := long.trans (danti _ _ imm)
      have n0 : 0 ≤ ρ*h := mul_nonneg ρ0.le h0.le
      have nh : ρ*h ≤ h := mul_le_of_le_one_left h0.le ρ1
      have u : 1 + (2/5)*(ρ*h) ≤ 1+2*t0*d (i-1) := by
        have := mul_le_mul t0h' a n0 t00
        linarith
      have v : 1 + (2/5)*(ρ*h) ≤ 1+2*t0*d i := by
        have := mul_le_mul t0h' long n0 t00
        linarith
      have t05 : 4/5 ≤ 1 := by norm_num
      -- sharper: t0 is close to 1/4
      have t04 : 6/25 ≤ t0 := by rw [ht0]; unfold t0h; linarith
      have u' : 1 + (12/25)*(ρ*h) ≤ 1+2*t0*d (i-1) := by
        have := mul_le_mul t04 a n0 t00
        linarith
      have v' : 1 + (12/25)*(ρ*h) ≤ 1+2*t0*d i := by
        have := mul_le_mul t04 long n0 t00
        linarith
      have P : (1 + (12/25)*(ρ*h))^2 ≤ (1+2*t0*d (i-1))*(1+2*t0*d i) := by
        rw [pow_two]; exact mul_le_mul u' v' (by linarith) (by linarith)
      have P0 : 0 < (1 + (12/25)*(ρ*h))^2 := by positivity
      have : 4/((1+2*t0*d (i-1))*(1+2*t0*d i)) ≤ 4 - 2*(ρ*h) := by
        refine (div_le_div_of_nonneg_left (by norm_num) P0 P).trans ?_
        rw [div_le_iff₀ P0]
        have small : ρ*h ≤ 1/10000000 := nh.trans h1
        nlinarith [mul_le_mul_of_nonneg_left small n0, sq_nonneg (ρ*h),
          mul_le_mul_of_nonneg_left small (sq_nonneg (ρ*h))]
      rw [hκd]; linarith
  have h2t : h^2 ≤ 1/100000000000000 := by
    have := pow_le_pow_left₀ h0.le h1 2
    norm_num at this ⊢; linarith
  set κ1 : ℝ := 10000000*h^2 with hκ1
  have κ10 : 0 ≤ κ1 := by rw [hκ1]; linarith
  have asnn : ∀ i, j1 - 1 ≤ i → 0 ≤ as i := by
    intro i hi
    simp only [has]
    split_ifs with hc
    · obtain ⟨κd, κe, Δd, Δe, a0, b0, ev, eb, k1, k2, k3, k4, _⟩ := inc (i+1) (by omega) (by omega)
      rw [Nat.add_sub_cancel] at ev
      rw [ev]
      have : 0 ≤ κe := by linarith
      positivity
    · exact le_rfl
  have asM : ∀ i, j1 ≤ i → i ≤ M → as (i-1) = vs M θ t0 i - vs M θ t0 (i-1) := by
    intro i hi hiM
    simp only [has]
    rw [if_pos (by omega), show i-1+1 = i by omega]
  have comp1 : ∀ i, j1 ≤ i → i ≤ M → 0 ≤ bs i ∧ bs i ≤ (1+κ1) * as (i-1)
      ∧ (ρ*h ≤ d i → bs i ≤ (1 - ρ*h) * as (i-1))
      ∧ |as (i-1) - bs i| ≤ 6300*h * as (i-1) := by
    intro i hi hiM
    obtain ⟨κd, κe, Δd, Δe, a0, b0, ev, eb, k1, k2, k3, k4, eΔd, eΔe, excl, long⟩ :=
      inc i (by omega) hiM
    have κd0 : 0 ≤ κd := by linarith
    have κe0 : 1 ≤ κe := by linarith
    have ea' : as (i-1) = 2*Δd + κe*Δe := (asM i hi hiM).trans ev
    have pd : κd*Δd ≤ 2*Δd := mul_le_mul_of_nonneg_right k2 a0
    have pe : κe*Δe ≤ 2*Δe := mul_le_mul_of_nonneg_right k4 b0
    have le2 : 2 ≤ (1+κ1)*κe := by
      have a := mul_le_mul_of_nonneg_left k3 (show 0 ≤ 1+κ1 by linarith)
      refine le_trans ?_ a
      rw [hκ1]
      nlinarith [mul_le_mul_of_nonneg_left h2t h2.le]
    have pe' : 2*Δe ≤ (1+κ1)*κe*Δe := mul_le_mul_of_nonneg_right le2 b0
    have pκ : 0 ≤ κ1*Δd := mul_nonneg κ10 a0
    refine ⟨by rw [eb]; positivity, by rw [eb, ea']; linarith, fun l => ?_, ?_⟩
    · have dpos : 0 < d i := lt_of_lt_of_le (mul_pos ρ0 h0) l
      have z := excl dpos
      have q := mul_le_mul_of_nonneg_right (long l) a0
      rw [eb, ea', z]
      linarith
    · have lo : κd*Δd ≥ (2 - 12600*h)*Δd := mul_le_mul_of_nonneg_right (by linarith) a0
      have lo' : κe*Δe ≥ (2 - 12000000*h^2)*Δe := mul_le_mul_of_nonneg_right (by linarith) b0
      have c1 : 12000000*h^2 ≤ 6300*h := by linarith
      have c2 : 12000000*h^2*Δe ≤ 6300*h*Δe := mul_le_mul_of_nonneg_right c1 b0
      have c3 : 6300*h*(κe*Δe) ≥ 6300*h*Δe :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_left b0 κe0) (by linarith)
      have c4 : 0 ≤ h*Δd := mul_nonneg h0.le a0
      rw [eb, ea', abs_le]
      constructor <;> linarith
  -- variation of the increments
  have asL : ∀ i, |as i| ≤ L/M := by
    intro i
    simp only [has]
    split_ifs with hc
    · have l := (lip_VsWs Q (right_mem_Icc.2 t00) (x0 (i+1)) (x1 (i+1) (by omega)) (x0 i)
        (x1 i (by omega))).1
      rw [xsucc, ← hL] at l
      rw [show x i + 1/M - x i = 1/M by ring, abs_of_pos Mi0, mul_one_div] at l
      simp only [vs]
      have e1 : ((((i+1 : ℕ)) : ℝ))/M = x i + 1/M := xsucc i
      rw [e1]; exact l
    · rw [abs_zero]; positivity
  have jM : j1 < M := by
    have : (j1:ℝ) < M := by
      have a : 1 < 2*κ*M := by
        have : 1/(M:ℝ) < κ := by
          refine Mi.trans_lt ?_
          linarith [Kh.2.2.1]
        rw [div_lt_iff₀ M0] at this
        linarith
      rw [θκ] at j1le
      linarith
    exact_mod_cast this
  have nM : (n:ℝ) ≤ M+1 := by exact_mod_cast (show n ≤ M+1 by omega)
  have n1 : 1 < n := by omega
  have jsum : ∀ f : ℕ → ℝ, ∑ k ∈ range n, f (j1+k) = ∑ i ∈ Finset.Ico j1 (M+1), f i := by
    intro f
    rw [Finset.sum_Ico_eq_sum_range, show M+1-j1 = n by omega]
  set D : ℕ → ℝ := fun i => |as (i-1) - as i| with hD
  have Dsum : ∑ k ∈ range n, D (j1+k) ≤ h^5 := by
    have one : ∀ k < n, D (j1+k) ≤ (if j1+k = M then L/M else 0) +
        (if |((j1+k : ℕ):ℝ) - θ*M| ≤ (3:ℕ) then 2*L/M else C2/(M:ℝ)^2) := by
      intro k hk
      set i := j1+k with hi
      have iM : i ≤ M := by omega
      have i1 : 1 ≤ i := by omega
      have nn1 : 0 ≤ (if |(i:ℝ) - θ*M| ≤ (3:ℕ) then 2*L/M else C2/(M:ℝ)^2) := by
        split_ifs <;> positivity
      rcases iM.lt_or_eq with hlt | heq
      · rw [if_neg hlt.ne, zero_add]
        split_ifs with hnear
        · simp only [hD]
          refine (abs_sub _ _).trans ((add_le_add (asL _) (asL _)).trans (le_of_eq (by ring)))
        · push Not at hnear
          have far : 2*(1/(M:ℝ)) < |x i - θ| := by
            have e3 : x i - θ = ((i:ℝ) - θ*M)/M := by simp only [hx]; field_simp
            rw [e3, abs_div, abs_of_pos M0, mul_one_div]
            refine div_lt_div_of_pos_right (lt_trans (by norm_num) hnear) M0
          have δx : 1/(M:ℝ) ≤ x i := by
            simp only [hx]
            exact div_le_div_of_nonneg_right (by exact_mod_cast i1) M0.le
          have xδ : x i + 1/M ≤ 1 := by rw [← xsucc]; exact x1 _ hlt
          have s2 := (SD t0 (right_mem_Icc.2 t00) (x i) (1/M) Mi0 δx xδ far).1
          have ex1 : ((((i+1 : ℕ)) : ℝ))/M = x i + 1/M := xsucc i
          have ex2 : ((((i-1 : ℕ)) : ℝ))/M = x i - 1/M := by
            have := xsucc (i-1)
            rw [show i-1+1 = i by omega] at this
            change x (i-1) = x i - 1/M
            linarith
          have e4 : as (i-1) - as i = -(Vs θ t0 (x i + 1/M) - 2 * Vs θ t0 (x i) + Vs θ t0 (x i - 1/M)) := by
            simp only [has]
            rw [if_pos (by omega), if_pos hlt, show i-1+1 = i by omega]
            simp only [vs]
            rw [ex1, ex2]
            simp only [hx]; ring
          simp only [hD]
          rw [e4, abs_neg]
          refine s2.trans (le_of_eq ?_)
          rw [div_pow, one_pow, mul_one_div]
      · rw [if_pos heq]
        have : D i ≤ L/M := by
          simp only [hD]
          have : as i = 0 := by simp only [has]; rw [if_neg (by omega)]
          rw [this, sub_zero]; exact asL _
        linarith
    refine (sum_le_sum fun k hk => one k (Finset.mem_range.1 hk)).trans ?_
    rw [sum_add_distrib]
    have A : ∑ k ∈ range n, (if j1+k = M then L/M else 0) ≤ L/M := by
      have : ∀ k ∈ range n, (if j1+k = M then L/(M:ℝ) else 0) = if k = M - j1 then L/M else 0 := by
        intro k _
        exact if_congr (by omega) rfl rfl
      rw [sum_congr rfl this, sum_ite_eq']
      split_ifs
      · exact le_rfl
      · positivity
    have B : ∑ k ∈ range n, (if |((j1+k : ℕ):ℝ) - θ*M| ≤ (3:ℕ) then 2*L/M else C2/(M:ℝ)^2)
        ≤ (2*3+1) * (2*L/M) + n * (C2/(M:ℝ)^2) := by
      have := sum_near n 3 (θ*M - j1) (2*L/M) (C2/(M:ℝ)^2) (by positivity) (by positivity)
        (fun k => if |((j1+k : ℕ):ℝ) - θ*M| ≤ (3:ℕ) then 2*L/M else C2/(M:ℝ)^2)
        (fun k _ hk => by
          have e5 : ((j1+k : ℕ):ℝ) - θ*M = (k:ℝ) - (θ*M - j1) := by push_cast; ring
          rw [e5, if_pos hk])
        (fun k _ hk => by
          have e5 : ((j1+k : ℕ):ℝ) - θ*M = (k:ℝ) - (θ*M - j1) := by push_cast; ring
          rw [e5, if_neg hk])
      exact_mod_cast this
    have C : (n:ℝ) * (C2/(M:ℝ)^2) ≤ 2*C2/M := by
      have : (n:ℝ) ≤ 2*M := by
        have : (1:ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
        linarith
      refine (mul_le_mul_of_nonneg_right this (by positivity)).trans (le_of_eq (by field_simp))
    have e6 : CE/M = L/M + (2*3+1) * (2*L/M) + 2*C2/M := by rw [hCE]; ring
    linarith
  set E : ℕ → ℝ := fun i => 2 * D i with hE
  have E0 : ∀ i, 0 ≤ E i := fun i => by simp only [hE, hD]; positivity
  have Esum : ∑ k ∈ range n, E (j1+k) ≤ 2*h^5 := by
    simp only [hE]; rw [← mul_sum]; linarith
  have h5 : h^5 ≤ h^2 ∧ h^5 ≤ h^3 := by
    have h11 : h ≤ 1 := by linarith
    exact ⟨pow_le_pow_of_le_one h0.le h11 (by norm_num), pow_le_pow_of_le_one h0.le h11 (by norm_num)⟩
  -- masses of the data
  have asSum : ∀ k0, j1 ≤ k0 → k0 ≤ M → ∑ i ∈ Finset.Ico k0 M, as i = vs M θ t0 M - vs M θ t0 k0 := by
    intro k0 _ hk
    rw [← Finset.sum_Ico_sub (vs M θ t0) hk]
    refine sum_congr rfl fun i hi => ?_
    rw [Finset.mem_Ico] at hi
    simp only [has, if_pos hi.2]
  have vsub : ∀ k0, j1 - 1 ≤ k0 → k0 ≤ M → vs M θ t0 M - vs M θ t0 k0 ≤ 2 * d k0 + 4000000*h^2 := by
    intro k0 hk hkM
    have K1 := wd_slope (b := 2000000*h^2) t00 t03 (e0 M le_rfl) (e0 k0 hkM) (eh M le_rfl) (eh k0 hkM)
      (by linarith)
    have w := wd_sub t00 (e0 M le_rfl) (e0 k0 hkM)
    have ee : 0 ≤ e M - e k0 := by linarith [emono _ _ hkM le_rfl]
    have le : wd t0 (e M) - wd t0 (e k0) ≤ 2*(e M - e k0) := by
      rw [w]; exact mul_le_mul_of_nonneg_right K1.2 ee
    rw [(split M le_rfl).1, (split k0 hkM).1]
    have := eh M le_rfl
    have := e0 k0 hkM
    have := d0 M
    linarith
  have asum : ∑ k ∈ range n, as (j1+k) ≤ 4600*h ∧ ∑ k ∈ range n, as (j1+k-1) ≤ 4600*h := by
    have e1 : ∑ k ∈ range n, as (j1+k-1) = vs M θ t0 M - vs M θ t0 (j1-1) := by
      have e2 : ∀ k ∈ range n, as (j1+k-1) = vs M θ t0 (j1-1+(k+1)) - vs M θ t0 (j1-1+k) := by
        intro k hk
        rw [Finset.mem_range] at hk
        have := asM (j1+k) (by omega) (by omega)
        rw [this, show j1-1+(k+1) = j1+k by omega, show j1-1+k = j1+k-1 by omega]
      rw [sum_congr rfl e2, Finset.sum_range_sub (fun k => vs M θ t0 (j1-1+k)),
        show j1-1+n = M by omega, Nat.add_zero]
    have b1 : vs M θ t0 M - vs M θ t0 (j1-1) ≤ 4600*h := by
      have a := vsub (j1-1) le_rfl (by omega)
      have b := dJ (j1-1) le_rfl
      linarith
    refine ⟨?_, by rw [e1]; exact b1⟩
    rw [jsum as, Finset.sum_Ico_succ_top j1M, asSum j1 le_rfl j1M]
    have : as M = 0 := by simp only [has, if_neg (lt_irrefl M)]
    rw [this, add_zero]
    have a := vsub j1 (by omega) j1M
    have b := dJ j1 (by omega)
    linarith
  -- data
  set long : ℕ → Prop := fun i => i < M ∧ ρ*h ≤ d (i+1) with hlong
  set as0 : ℕ → ℝ := fun k => (if long (j1+k) then 0 else as (j1+k)) + E (j1+k) with has0
  set al0 : ℕ → ℝ := fun k => if long (j1+k) then as (j1+k) else 0 with hal0
  set b0 : ℕ → ℝ := fun k => bs (j1+k) with hb0
  have as00 : ∀ k < n, 0 ≤ as0 k := by
    intro k hk
    simp only [has0]
    refine add_nonneg ?_ (E0 _)
    split_ifs
    · exact le_rfl
    · exact asnn _ (by omega)
  have al00 : ∀ k < n, 0 ≤ al0 k := by
    intro k hk
    simp only [hal0]
    split_ifs
    · exact asnn _ (by omega)
    · exact le_rfl
  have b00 : ∀ k < n, 0 ≤ b0 k := fun k hk => (comp1 (j1+k) (by omega) (by omega)).1
  have sum0 : ∀ k, as0 k + al0 k = as (j1+k) + E (j1+k) := by
    intro k
    simp only [has0, hal0]
    split_ifs <;> ring
  have comp0 : ∀ k < n, b0 k ≤ (1+κ1) * (as0 k + al0 k) - ρ*h * al0 k := by
    intro k hk
    set i := j1+k with hi
    have iM : i ≤ M := by omega
    have c := comp1 i (by omega) iM
    have Di : |as (i-1) - as i| = D i := rfl
    have le1 : as (i-1) ≤ as i + D i := by
      have := le_abs_self (as (i-1) - as i); rw [Di] at this; linarith
    have D0 : 0 ≤ D i := abs_nonneg _
    have ai := asnn i (by omega)
    rw [sum0]
    have ρh0 : 0 ≤ ρ*h := mul_nonneg ρ0.le h0.le
    have ρh1 : ρ*h ≤ 1 := (mul_le_of_le_one_left h0.le ρ1).trans (by linarith)
    simp only [hb0, hal0, ← hi]
    split_ifs with hl
    · have l : ρ*h ≤ d i := hl.2.trans (danti _ _ (Nat.le_succ _))
      refine (c.2.2.1 l).trans ?_
      have a := mul_le_mul_of_nonneg_left le1 (show 0 ≤ 1 - ρ*h by linarith)
      refine a.trans ?_
      have p1 := mul_nonneg ρh0 D0
      have p2 := mul_nonneg κ10 ai
      have p3 := mul_nonneg κ10 D0
      simp only [hE]
      linarith
    · rw [mul_zero, sub_zero]
      refine c.2.1.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
      simp only [hE]; linarith
  have masA : ∑ k ∈ range n, (as0 k + al0 k) ≤ 4700*h := by
    rw [sum_congr rfl fun k _ => sum0 k, sum_add_distrib]
    have := asum.1
    have h5h : 2*h^5 ≤ 100*h := by linarith [h5.1]
    linarith
  have masB : ∑ k ∈ range n, b0 k ≤ 6000*h := by
    have : ∀ k ∈ range n, b0 k ≤ (1+κ1) * as (j1+k-1) := by
      intro k hk
      rw [Finset.mem_range] at hk
      exact (comp1 (j1+k) (by omega) (by omega)).2.1
    refine (sum_le_sum this).trans ?_
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left asum.2 (by linarith)).trans ?_
    have : κ1 ≤ 1/10 := by rw [hκ1]; linarith
    have := mul_le_mul_of_nonneg_right this (show 0 ≤ 4600*h by linarith)
    linarith
  have dif0 : ∑ k ∈ range n, |as0 k + al0 k - b0 k| ≤ 30000000*h^2 := by
    have : ∀ k ∈ range n, |as0 k + al0 k - b0 k| ≤ 3 * D (j1+k) + 6300*h * as (j1+k-1) := by
      intro k hk
      rw [Finset.mem_range] at hk
      set i := j1+k with hi
      have c := (comp1 i (by omega) (by omega)).2.2.2
      have e1 : as0 k + al0 k - b0 k = (as i - as (i-1)) + (as (i-1) - bs i) + E i := by
        rw [sum0]; simp only [hb0, ← hi]; ring
      rw [e1]
      refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
      have a : |as i - as (i-1)| = D i := by rw [abs_sub_comm]
      rw [a, abs_of_nonneg (E0 i)]
      simp only [hE]
      linarith
    refine (sum_le_sum this).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    have a := mul_le_mul_of_nonneg_left asum.2 (show 0 ≤ 6300*h by linarith)
    have b : 6300*h*(4600*h) = 28980000*h^2 := by ring
    linarith [h5.1]
  have smallA : ∑ k ∈ range n, as0 k ≤ 2*ρ*h + 10000000*h^2 := by
    have ex : ∃ i, j1 ≤ i ∧ ¬ long i := ⟨M, j1M, fun c => lt_irrefl _ c.1⟩
    classical
    set k0 := Nat.find ex with hk0
    have k0s := Nat.find_spec ex
    have k0M : k0 ≤ M := Nat.find_min' ex ⟨j1M, fun c => lt_irrefl _ c.1⟩
    rw [← hk0] at k0s
    have first : ∑ k ∈ range n, (if long (j1+k) then 0 else as (j1+k)) ≤ ∑ i ∈ Finset.Ico k0 M, as i := by
      rw [jsum (fun i => if long i then 0 else as i), Finset.sum_Ico_succ_top j1M]
      have zM : (if long M then 0 else as M) = 0 := by
        have : as M = 0 := by simp only [has, if_neg (lt_irrefl M)]
        rw [this, ite_self]
      rw [zM, add_zero, ← Finset.sum_Ico_consecutive _ k0s.1 k0M]
      have z1 : ∑ i ∈ Finset.Ico j1 k0, (if long i then 0 else as i) = 0 := by
        refine sum_eq_zero fun i hi => ?_
        rw [Finset.mem_Ico] at hi
        have := Nat.find_min ex (show i < Nat.find ex by rw [← hk0]; exact hi.2)
        push Not at this
        rw [if_pos (this hi.1)]
      rw [z1, zero_add]
      refine sum_le_sum fun i hi => ?_
      rw [Finset.mem_Ico] at hi
      split_ifs
      · exact asnn i (by omega)
      · exact le_rfl
    have bnd : vs M θ t0 M - vs M θ t0 k0 ≤ 2*ρ*h + L/M + 4000000*h^2 := by
      rcases k0M.lt_or_eq with hlt | heq
      · have nl : d (k0+1) < ρ*h := by
          by_contra c
          push Not at c
          exact k0s.2 ⟨hlt, c⟩
        have a := vsub (k0+1) (by omega) hlt
        have b := (le_abs_self _).trans (asL k0)
        have e1 : as k0 = vs M θ t0 (k0+1) - vs M θ t0 k0 := by simp only [has, if_pos hlt]
        rw [e1] at b
        linarith
      · rw [heq, sub_self]
        have : 0 ≤ ρ*h := mul_nonneg ρ0.le h0.le
        have : 0 ≤ L/M := by positivity
        linarith
    rw [asSum k0 k0s.1 k0M] at first
    have : ∑ k ∈ range n, as0 k = ∑ k ∈ range n, (if long (j1+k) then 0 else as (j1+k))
        + ∑ k ∈ range n, E (j1+k) := by
      rw [← sum_add_distrib]
    rw [this]
    linarith [h5.1]
  exact ⟨as0, al0, b0, fun k => E (j1+k), as00, al00, b00, comp0, masA, masB, dif0, smallA,
    fun k => E0 _, Esum, sum0, fun k => rfl, jM⟩

end Lin

/-! ### Part 12 -/
set_option linter.all false
set_option maxHeartbeats 1000000

namespace Lin

open Set Real Finset Filter
open scoped Topology

variable {θ t0 t T h K : ℝ} {M : ℕ}

/-- bounds on the rates on J and next to it -/
lemma sec2_rates (P : HP K h T) {M : ℕ} (M8 : 8 ≤ M) (Mi : 1/(M:ℝ) ≤ h^2) (s : Sol M (thK K h) T)
    (Hbar : ∀ t ∈ Icc (t0h h) T, ∀ i ≤ M, |s.V i t| ≤ Hb (thK K h) h t ((i:ℝ)/M)
      ∧ |s.W i t| ≤ Hb (thK K h) h t ((i:ℝ)/M))
    {Ce : ℝ} (ea : ∀ t ∈ Icc (t0h h) T, ∀ i ≤ M, K*h^2/2 ≤ |(i:ℝ)/M - thK K h| →
      |s.V i t - vs M (thK K h) t i| ≤ Ce/M ∧ |s.W i t - ws M (thK K h) t i| ≤ Ce/M)
    (MCe : Ce/M ≤ h^2/4) {j1 n : ℕ} (j12 : 2 ≤ j1)
    (j1ge : (M:ℝ)*(thK K h - K*h^2) ≤ j1) (jn : j1 + n = M+1) :
    (∀ t ∈ Icc (t0h h) T, ∀ i, j1 - 1 ≤ i → i ≤ M → pR s i t ≤ 13000*h ∧ qR s i t ≤ 13000*h)
    ∧ (∀ t ∈ Icc (t0h h) T, pR s (M-1) t = 0 ∧ pR s M t = 0)
    ∧ (∀ i ≤ M, ContinuousOn (pR s i) (Icc (t0h h) T) ∧ ContinuousOn (qR s i) (Icc (t0h h) T))
    ∧ (∀ β k, k < n → ContinuousOn (raR s j1 β k) (Icc (t0h h) T))
    ∧ (∀ β k, k < n → ContinuousOn (laR s j1 β k) (Icc (t0h h) T))
    ∧ (∀ t ∈ Icc (t0h h) T, ∀ β : Bool, ∀ k < n, 0 ≤ raR s j1 β k t ∧ raR s j1 β k t ≤ M*(13000*h))
    ∧ (∀ t ∈ Icc (t0h h) T, ∀ β : Bool, ∀ k < n, 0 ≤ laR s j1 β k t ∧ laR s j1 β k t ≤ M*(13000*h)) := by
  revert s
  have Q := P.pre
  have h0 := P.h0
  have h1 := P.h1
  have Kh := P.Kh
  have h2 : 0 < h^2 := pow_pos h0 2
  set θ := thK K h with hθ
  set t0 := t0h h with ht0
  set κ := K*h^2 with hκ
  intro s Hbar ea
  have κ0 : 0 < κ := Kh.2.1
  have θκ : θ = 1 - κ := rfl
  have h1θ : 1 - θ = κ := by rw [θκ]; ring
  have t00 : 0 ≤ t0 := Q.t00
  have t0T : t0 ≤ T := P.tT
  have t0q : t0 < 1/4 := Q.t01
  have t0h' : 1/5 ≤ t0 := by rw [ht0]; unfold t0h; linarith
  have len := P.len
  have Pt : Par θ t0 := Q.par (right_mem_Icc.2 t00)
  have Pt' : Par (1-θ) t0 := Q.flip.par (right_mem_Icc.2 t00)
  have sθ : 4*t0*θ < 1 := by
    have := mul_le_mul (show 4*t0 ≤ 1 by linarith) Q.θ1.le Q.θ0.le zero_le_one
    have := mul_lt_mul_of_pos_right (show 4*t0 < 1 by linarith) Q.θ0
    linarith [Q.θ1]
  have sθ' : 4*t0*(1-θ) < 1 := by
    have := mul_lt_mul_of_pos_right (show 4*t0 < 1 by linarith) Q.flip.θ0
    linarith [Q.flip.θ1]
  set L := 6/(1-4*t0) with hL
  have m0 : 0 < 1-4*t0 := by linarith
  have L0 : 0 ≤ L := by rw [hL]; positivity
  have M0 : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have Mne : (M:ℝ) ≠ 0 := M0.ne'
  have Mi0 : 0 < 1/(M:ℝ) := by positivity
  have h2s : h^2 ≤ h/10000000 := by
    have := mul_le_mul_of_nonneg_left h1 h0.le
    rw [pow_two]; linarith
  have θκ0 : 1/2 ≤ θ - κ := by rw [θκ]; linarith [Kh.1]
  set x : ℕ → ℝ := fun i => (i:ℝ)/M with hx
  have x0 : ∀ i, 0 ≤ x i := fun i => by simp only [hx]; positivity
  have x1 : ∀ i ≤ M, x i ≤ 1 := fun i hi =>
    div_le_one_of_le₀ (by exact_mod_cast hi) M0.le
  have xmono : ∀ i j : ℕ, i ≤ j → x i ≤ x j := fun i j hij =>
    div_le_div_of_nonneg_right (by exact_mod_cast hij) M0.le
  have xsucc : ∀ i : ℕ, x (i+1) = x i + 1/M := fun i => by simp only [hx]; push_cast; ring
  have xj : ∀ i, j1 - 1 ≤ i → θ - κ - 1/M ≤ x i := by
    intro i hi
    have a : θ - κ ≤ x j1 := by
      simp only [hx]; rw [le_div_iff₀ M0]; linarith
    have e : x (j1-1) = x j1 - 1/M := by
      have := xsucc (j1-1)
      rw [show j1-1+1 = j1 by omega] at this
      linarith
    linarith [xmono _ _ hi]
  set Λ := 13000*h with hΛ
  have Λ0 : 0 ≤ Λ := by rw [hΛ]; linarith
  have MΛ0 : 0 ≤ (M:ℝ)*Λ := mul_nonneg M0.le Λ0
  have inT : ∀ t ∈ Icc t0 T, t ∈ Icc 0 T := fun t ht => ⟨t00.trans ht.1, ht.2⟩
  set p : ℕ → ℝ → ℝ := fun i t => pz (fun j => s.V j t) (fun j => s.W j t) i with hp
  set q : ℕ → ℝ → ℝ := fun i t => qz (fun j => s.V j t) (fun j => s.W j t) i with hq
  have p0 : ∀ i t, 0 ≤ p i t := fun i t => pos_nonneg _
  have q0 : ∀ i t, 0 ≤ q i t := fun i t => pos_nonneg _
  have pqΛ : ∀ t ∈ Icc t0 T, ∀ i, j1 - 1 ≤ i → i ≤ M → p i t ≤ Λ ∧ q i t ≤ Λ := by
    intro t ht i hi hiM
    have Dle : Dx θ h ((i:ℝ)/M) ≤ (1433*h)^2 := by
      unfold Dx
      have a := xj i hi
      have : max (θ - (i:ℝ)/M) 0 ≤ κ + h^2 := by
        refine max_le ?_ (by linarith)
        change θ - x i ≤ κ + h^2
        linarith
      nlinarith [Kh.2.2.2]
    have r := rate_bar P s ht (Hbar t ht) hiM (by norm_num : (0:ℝ) ≤ 1433) Dle
    refine ⟨r.2.2.1.trans ?_, r.2.2.2.trans ?_⟩
    all_goals (rw [hΛ]; linarith)
  have pM : ∀ t ∈ Icc t0 T, p (M-1) t = 0 ∧ p M t = 0 := by
    intro t ht
    have one : ∀ i ≤ M, M - 1 ≤ i → p i t = 0 := by
      intro i hiM hi
      refine pos_of_nonpos ?_
      have xi : 1 - 1/(M:ℝ) ≤ x i := by
        have : x (M-1) = x M - 1/M := by
          have := xsucc (M-1)
          rw [show M-1+1 = M by omega] at this
          linarith
        have xM : x M = 1 := by simp only [hx]; field_simp
        linarith [xmono _ _ hi]
      have far : κ/2 ≤ x i - θ := by
        have : 1/(M:ℝ) ≤ κ/2 := by
          refine Mi.trans ?_
          linarith [Kh.2.2.1]
        rw [θκ]; linarith
      have v := ea t ht i hiM (by
        change K*h^2/2 ≤ |x i - θ|
        rw [abs_of_nonneg (by linarith), ← hκ]; exact far)
      have tT1 : t ≤ 1/3 := by have := P.T1; linarith [ht.2]
      have Pr : Par (1-θ) t := ⟨Q.flip.θ0, Q.flip.θ1.le, t00.trans ht.1, tT1⟩
      set z := dd (1-θ) t (1 - x i) with hz
      have z0 : 0 ≤ z := dd_nonneg Pr (by linarith [x1 i hiM])
      have eqz := dd_eq Pr (x := 1 - x i) (by linarith [x1 i hiM]) (by linarith)
      have zge : x i - θ ≤ z := by
        have a := dd_le Pr (x := 1 - x i) (by linarith [x1 i hiM])
        rw [← hz] at a eqz
        have : 1 ≤ (1+2*t*z)^2 := by
          have : 0 ≤ 2*t*z := by have := t00.trans ht.1; positivity
          nlinarith
        have := le_mul_of_one_le_right (show 0 ≤ 1-θ-z by linarith) this
        unfold cF at eqz
        linarith
      have zle : z ≤ 1 := (dd_le Pr (x := 1 - x i) (by linarith [x1 i hiM])).trans Q.flip.θ1.le
      have xθ : ¬ x i ≤ θ := by push Not; linarith
      have Zs : ws M θ t i - vs M θ t i = -(4*z/(1+2*t*z)) := by
        unfold vs ws
        change Ws θ t (x i) - Vs θ t (x i) = _
        simp only [Vs, Ws, if_neg xθ, pf, ← hz]; ring
      have den : 0 < 1+2*t*z := by
        have : 0 ≤ 2*t*z := by have := t00.trans ht.1; positivity
        linarith
      have big4 : z ≤ 4*z/(1+2*t*z) := by
        rw [le_div_iff₀ den]
        have : 2*t*z ≤ 1 := by
          have := mul_le_mul tT1 zle z0 (by norm_num : (0:ℝ) ≤ 1/3)
          linarith
        have := mul_le_mul_of_nonneg_left (show 1+2*t*z ≤ 4 by linarith) z0
        linarith
      have a := abs_le.1 v.1
      have b := abs_le.1 v.2
      have : κ ≥ 1000000*h^2 := Kh.2.2.1
      linarith [a.1, b.2]
    exact ⟨one _ (by omega) le_rfl, one M le_rfl (by omega)⟩
  have pc : ∀ i ≤ M, ContinuousOn (p i) (Icc t0 T) ∧ ContinuousOn (q i) (Icc t0 T) := by
    intro i hi
    have cv : ContinuousOn (s.V i) (Icc t0 T) := fun t ht =>
      (s.deriv_on t00 le_rfl hi ht).1.continuousWithinAt
    have cw : ContinuousOn (s.W i) (Icc t0 T) := fun t ht =>
      (s.deriv_on t00 le_rfl hi ht).2.continuousWithinAt
    have mx : Continuous (fun y : ℝ => max y 0) := continuous_id.max continuous_const
    exact ⟨mx.comp_continuousOn (cw.sub cv), mx.comp_continuousOn (cv.sub cw)⟩
  set ra : Bool → ℕ → ℝ → ℝ := fun _ k t => (((j1+k : ℕ):ℝ)+1) * p (j1+k) t with hra
  set la : Bool → ℕ → ℝ → ℝ := fun _ k t => ((M:ℝ) - ((j1+k : ℕ):ℝ)) * q (j1+k) t with hla
  have kM : ∀ k < n, j1+k ≤ M := fun k hk => by omega
  have rac : ∀ β k, k < n → ContinuousOn (ra β k) (Icc t0 T) := fun β k hk =>
    continuousOn_const.mul (pc _ (kM k hk)).1
  have lac : ∀ β k, k < n → ContinuousOn (la β k) (Icc t0 T) := fun β k hk =>
    continuousOn_const.mul (pc _ (kM k hk)).2
  have rab : ∀ t ∈ Icc t0 T, ∀ β : Bool, ∀ k < n, 0 ≤ ra β k t ∧ ra β k t ≤ M*Λ := by
    intro t ht β k hk
    have hiM := kM k hk
    simp only [hra]
    refine ⟨mul_nonneg (by positivity) (p0 _ _), ?_⟩
    have iM : ((j1+k : ℕ):ℝ) ≤ M := by exact_mod_cast hiM
    rcases hiM.lt_or_eq with h' | h'
    · have : ((j1+k : ℕ):ℝ)+1 ≤ M := by exact_mod_cast h'
      exact mul_le_mul this (pqΛ t ht _ (by omega) hiM).1 (p0 _ _) M0.le
    · rw [h', (pM t ht).2, mul_zero]; exact MΛ0
  have lab : ∀ t ∈ Icc t0 T, ∀ β : Bool, ∀ k < n, 0 ≤ la β k t ∧ la β k t ≤ M*Λ := by
    intro t ht β k hk
    have hiM := kM k hk
    have iM : ((j1+k : ℕ):ℝ) ≤ M := by exact_mod_cast hiM
    have i0 : (0:ℝ) ≤ ((j1+k : ℕ):ℝ) := Nat.cast_nonneg _
    simp only [hla]
    refine ⟨mul_nonneg (by linarith) (q0 _ _), ?_⟩
    exact mul_le_mul (by linarith) (pqΛ t ht _ (by omega) hiM).2 (q0 _ _) M0.le
  exact ⟨pqΛ, pM, pc, rac, lac, rab, lab⟩

/-- the three comparison solutions and everything about them -/
lemma sec2_transport {n M : ℕ} {h ρ t0 T R : ℝ} (h0 : 0 < h) (t0T : t0 ≤ T) (R0 : 0 ≤ R)
    (ra la : Bool → ℕ → ℝ → ℝ)
    (rac : ∀ β k, k < n → ContinuousOn (ra β k) (Icc t0 T))
    (lac : ∀ β k, k < n → ContinuousOn (la β k) (Icc t0 T))
    (rab : ∀ t ∈ Icc t0 T, ∀ β : Bool, ∀ k < n, 0 ≤ ra β k t ∧ ra β k t ≤ R)
    (lab : ∀ t ∈ Icc t0 T, ∀ β : Bool, ∀ k < n, 0 ≤ la β k t ∧ la β k t ≤ R)
    (as0 al0 b0 : ℕ → ℝ) (as00 : ∀ k < n, 0 ≤ as0 k) (al00 : ∀ k < n, 0 ≤ al0 k)
    (b00 : ∀ k < n, 0 ≤ b0 k)
    (comp0 : ∀ k < n, b0 k ≤ (1+10000000*h^2) * (as0 k + al0 k) - ρ*h * al0 k)
    (masA : ∑ k ∈ range n, (as0 k + al0 k) ≤ 4700*h) (masB : ∑ k ∈ range n, b0 k ≤ 6000*h)
    (dif0 : ∑ k ∈ range n, |as0 k + al0 k - b0 k| ≤ 30000000*h^2)
    (smallA : ∑ k ∈ range n, as0 k ≤ 2*ρ*h + 10000000*h^2) :
    ∃ As Al B : ℕ → ℝ → ℝ,
      (∀ k < n, ∀ t ∈ Icc t0 T, HasDerivWithinAt (As k)
        (Tr n (fun j => ra false j t) (fun j => la false j t) (fun j => As j t) k) (Icc t0 T) t)
      ∧ (∀ k < n, ∀ t ∈ Icc t0 T, HasDerivWithinAt (Al k)
        (Tr n (fun j => ra false j t) (fun j => la false j t) (fun j => Al j t) k) (Icc t0 T) t)
      ∧ (∀ k < n, ∀ t ∈ Icc t0 T, HasDerivWithinAt (B k)
        (Tr n (fun j => ra false j t) (fun j => la false j t) (fun j => B j t) k) (Icc t0 T) t)
      ∧ (∀ k < n, As k t0 = as0 k) ∧ (∀ k < n, Al k t0 = al0 k) ∧ (∀ k < n, B k t0 = b0 k)
      ∧ (∀ k < n, ∀ t ∈ Icc t0 T, 0 ≤ As k t) ∧ (∀ k < n, ∀ t ∈ Icc t0 T, 0 ≤ Al k t)
      ∧ (∀ k < n, ∀ t ∈ Icc t0 T, 0 ≤ B k t)
      ∧ (∀ k < n, ∀ t ∈ Icc t0 T, HasDerivWithinAt (fun t => As k t + Al k t)
        (Tr n (fun j => ra false j t) (fun j => la false j t) (fun j => As j t + Al j t) k) (Icc t0 T) t)
      ∧ (∀ t ∈ Icc t0 T, ∑ k ∈ range n, (As k t + Al k t) ≤ 4700*h)
      ∧ (∀ t ∈ Icc t0 T, ∑ k ∈ range n, As k t ≤ 2*ρ*h + 10000000*h^2)
      ∧ (∀ t ∈ Icc t0 T, ∑ k ∈ range n, B k t ≤ 6000*h)
      ∧ (∀ t ∈ Icc t0 T, ∀ k < n, B k t ≤ (1+10000000*h^2) * (As k t + Al k t) - ρ*h * Al k t)
      ∧ (∀ t ∈ Icc t0 T, ∑ k ∈ range n, |As k t + Al k t - B k t| ≤ 30000000*h^2) := by
  set κ1 : ℝ := 10000000*h^2 with hκ1
  have κ10 : 0 ≤ κ1 := by rw [hκ1]; positivity
  have zg : ∀ β : Bool, ∀ k < n, ContinuousOn ((fun _ _ _ => (0:ℝ)) β k : ℝ → ℝ) (Icc t0 T) :=
    fun _ _ _ => continuousOn_const
  obtain ⟨u, ui, ud⟩ := trx_exists n (fun _ => ra false) (fun _ => la false) (fun _ _ _ => 0) 0 (fun β k => if β then al0 k else as0 k)
    t0T (fun _ => rac false) (fun _ => lac false) zg
  obtain ⟨bb, bi, bd⟩ := trx_exists n (fun _ => ra false) (fun _ => la false) (fun _ _ _ => 0) 0 (fun _ k => b0 k) t0T (fun _ => rac false) (fun _ => lac false) zg
  set As := u false with hAs
  set Al := u true with hAl
  set B := bb false with hB
  have dAs : ∀ k < n, ∀ t ∈ Icc t0 T, HasDerivWithinAt (As k)
      (Tr n (fun j => ra false j t) (fun j => la false j t) (fun j => As j t) k) (Icc t0 T) t := by
    intro k hk t ht
    refine (ud false k hk t ht).congr_deriv ?_
    simp [Op, hAs]
  have dAl : ∀ k < n, ∀ t ∈ Icc t0 T, HasDerivWithinAt (Al k)
      (Tr n (fun j => ra false j t) (fun j => la false j t) (fun j => Al j t) k) (Icc t0 T) t := by
    intro k hk t ht
    refine (ud true k hk t ht).congr_deriv ?_
    simp [Op, hAl]
  have dB : ∀ k < n, ∀ t ∈ Icc t0 T, HasDerivWithinAt (B k)
      (Tr n (fun j => ra false j t) (fun j => la false j t) (fun j => B j t) k) (Icc t0 T) t := by
    intro k hk t ht
    refine (bd false k hk t ht).congr_deriv ?_
    simp [Op, hB]
  have iAs : ∀ k < n, As k t0 = as0 k := fun k hk => by
    have := ui false k hk; simpa using this
  have iAl : ∀ k < n, Al k t0 = al0 k := fun k hk => by
    have := ui true k hk; simpa using this
  have iB : ∀ k < n, B k t0 = b0 k := fun k hk => bi false k hk
  -- transport facts
  have nonpos : ∀ f : ℕ → ℝ → ℝ, (∀ k < n, ∀ t ∈ Icc t0 T, HasDerivWithinAt (f k)
        (Tr n (fun j => ra false j t) (fun j => la false j t) (fun j => f j t) k) (Icc t0 T) t) →
      (∀ k < n, f k t0 ≤ 0) → ∀ k < n, ∀ t ∈ Icc t0 T, f k t ≤ 0 := by
    intro f df f0 k hk t ht
    have := trx_sub n (fun _ => ra false) (fun _ => la false) (fun _ => f)
      (fun _ k t => Tr n (fun j => ra false j t) (fun j => la false j t) (fun j => f j t) k)
      0 R le_rfl R0 (a := t0) (b := T)
      (fun t ht _ k hk => rab t ht false k hk) (fun t ht _ k hk => lab t ht false k hk)
      (fun _ k hk t ht => df k hk t ht) (fun _ k hk => f0 k hk)
      (fun t ht _ k hk _ => by simp [Op])
    exact this false k hk t ht
  have contract : ∀ f : ℕ → ℝ → ℝ, (∀ k < n, ∀ t ∈ Icc t0 T, HasDerivWithinAt (f k)
        (Tr n (fun j => ra false j t) (fun j => la false j t) (fun j => f j t) k) (Icc t0 T) t) →
      ∀ t ∈ Icc t0 T, ∑ k ∈ range n, |f k t| ≤ ∑ k ∈ range n, |f k t0| := by
    intro f df t ht
    have := tr_growth n (a := t0) (b := T) (k := 0) (σ := 0) (R := R) le_rfl le_rfl
      (fun _ => ra false) (fun _ => la false) (fun _ => f) (fun _ _ _ => 0) (fun _ => 1)
      (fun _ => zero_le_one) (fun _ k hk t ht => by simpa using df k hk t ht)
      (fun t ht _ k hk => rab t ht false k hk) (fun t ht _ k hk => lab t ht false k hk)
      0 0 le_rfl le_rfl (by simp)
      (fun t ht _ j hj => by
        have a := (rab t ht false j hj).1
        have b := (lab t ht false j hj).1
        simp only [one_mul, add_zero]
        split_ifs <;> linarith)
      (fun t ht => by simp) t ht
    simp only [one_mul, zero_mul, add_zero, exp_zero, mul_one, Fintype.sum_bool] at this
    linarith
  have TrL := Tr_lin n
  have nn : ∀ f : ℕ → ℝ → ℝ, (∀ k < n, ∀ t ∈ Icc t0 T, HasDerivWithinAt (f k)
        (Tr n (fun j => ra false j t) (fun j => la false j t) (fun j => f j t) k) (Icc t0 T) t) →
      (∀ k < n, 0 ≤ f k t0) → ∀ k < n, ∀ t ∈ Icc t0 T, 0 ≤ f k t := by
    intro f df f0 k hk t ht
    have := nonpos (fun k t => -f k t) (fun k hk t ht => by
      refine (df k hk t ht).neg.congr_deriv ?_
      have := TrL (fun j => ra false j t) (fun j => la false j t) (fun j => f j t) (fun _ => 0)
        (fun _ => 0) (-1) 0 0 k
      simp only [mul_zero, zero_mul, add_zero, neg_one_mul] at this
      exact this.symm) (fun k hk => by have := f0 k hk; linarith) k hk t ht
    linarith
  have As0 : ∀ k < n, ∀ t ∈ Icc t0 T, 0 ≤ As k t :=
    nn As dAs (fun k hk => by rw [iAs k hk]; exact as00 k hk)
  have Al0 : ∀ k < n, ∀ t ∈ Icc t0 T, 0 ≤ Al k t :=
    nn Al dAl (fun k hk => by rw [iAl k hk]; exact al00 k hk)
  have B0' : ∀ k < n, ∀ t ∈ Icc t0 T, 0 ≤ B k t :=
    nn B dB (fun k hk => by rw [iB k hk]; exact b00 k hk)
  have dA : ∀ k < n, ∀ t ∈ Icc t0 T, HasDerivWithinAt (fun t => As k t + Al k t)
      (Tr n (fun j => ra false j t) (fun j => la false j t) (fun j => As j t + Al j t) k) (Icc t0 T) t := by
    intro k hk t ht
    refine ((dAs k hk t ht).add (dAl k hk t ht)).congr_deriv ?_
    have := TrL (fun j => ra false j t) (fun j => la false j t) (fun j => As j t) (fun j => Al j t)
      (fun _ => 0) 1 1 0 k
    simp only [one_mul, zero_mul, mul_zero, add_zero] at this
    exact this.symm
  have SA : ∀ t ∈ Icc t0 T, ∑ k ∈ range n, (As k t + Al k t) ≤ 4700*h := by
    intro t ht
    have c := contract (fun k t => As k t + Al k t) dA t ht
    have e1 : ∑ k ∈ range n, (As k t + Al k t) = ∑ k ∈ range n, |As k t + Al k t| := by
      refine sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [abs_of_nonneg (add_nonneg (As0 k hk t ht) (Al0 k hk t ht))]
    have e2 : ∑ k ∈ range n, |As k t0 + Al k t0| = ∑ k ∈ range n, (as0 k + al0 k) := by
      refine sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [iAs k hk, iAl k hk, abs_of_nonneg (add_nonneg (as00 k hk) (al00 k hk))]
    rw [e1]; exact c.trans (e2.le.trans masA)
  have Ssm : ∀ t ∈ Icc t0 T, ∑ k ∈ range n, As k t ≤ 2*ρ*h + 10000000*h^2 := by
    intro t ht
    have c := contract As dAs t ht
    have e1 : ∑ k ∈ range n, As k t = ∑ k ∈ range n, |As k t| := by
      refine sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [abs_of_nonneg (As0 k hk t ht)]
    have e2 : ∑ k ∈ range n, |As k t0| = ∑ k ∈ range n, as0 k := by
      refine sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [iAs k hk, abs_of_nonneg (as00 k hk)]
    rw [e1]; exact c.trans (e2.le.trans smallA)
  have SB : ∀ t ∈ Icc t0 T, ∑ k ∈ range n, B k t ≤ 6000*h := by
    intro t ht
    have c := contract B dB t ht
    have e1 : ∑ k ∈ range n, B k t = ∑ k ∈ range n, |B k t| := by
      refine sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [abs_of_nonneg (B0' k hk t ht)]
    have e2 : ∑ k ∈ range n, |B k t0| = ∑ k ∈ range n, b0 k := by
      refine sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [iB k hk, abs_of_nonneg (b00 k hk)]
    rw [e1]; exact c.trans (e2.le.trans masB)
  have Comp : ∀ t ∈ Icc t0 T, ∀ k < n, B k t ≤ (1+κ1) * (As k t + Al k t) - ρ*h * Al k t := by
    intro t ht k hk
    have := nonpos (fun k t => B k t - ((1+κ1) * (As k t + Al k t) - ρ*h * Al k t))
      (fun k hk t ht => by
        refine ((dB k hk t ht).sub (((dA k hk t ht).const_mul (1+κ1)).sub
          ((dAl k hk t ht).const_mul (ρ*h)))).congr_deriv ?_
        have e1 := TrL (fun j => ra false j t) (fun j => la false j t) (fun j => B j t)
          (fun j => As j t + Al j t) (fun j => Al j t) 1 (-(1+κ1)) (ρ*h) k
        have e2 : (fun j => B j t - ((1+κ1) * (As j t + Al j t) - ρ*h * Al j t))
            = fun j => 1 * B j t + (-(1+κ1)) * (As j t + Al j t) + ρ*h * Al j t := by
          funext j; ring
        rw [e2, e1]; ring)
      (fun k hk => by
        rw [iB k hk, iAs k hk, iAl k hk]; linarith [comp0 k hk]) k hk t ht
    linarith
  have Dif : ∀ t ∈ Icc t0 T, ∑ k ∈ range n, |As k t + Al k t - B k t| ≤ 30000000*h^2 := by
    intro t ht
    have c := contract (fun k t => As k t + Al k t - B k t) (fun k hk t ht => by
      refine ((dA k hk t ht).sub (dB k hk t ht)).congr_deriv ?_
      have e1 := TrL (fun j => ra false j t) (fun j => la false j t) (fun j => As j t + Al j t)
        (fun j => B j t) (fun _ => 0) 1 (-1) 0 k
      have e2 : (fun j => As j t + Al j t - B j t)
          = fun j => 1 * (As j t + Al j t) + (-1) * B j t + 0 * (0:ℝ) := by
        funext j; ring
      rw [e2, e1]; ring) t ht
    have e2 : ∑ k ∈ range n, |As k t0 + Al k t0 - B k t0| = ∑ k ∈ range n, |as0 k + al0 k - b0 k| := by
      refine sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [iAs k hk, iAl k hk, iB k hk]
    exact c.trans (e2.le.trans dif0)
  exact ⟨As, Al, B, dAs, dAl, dB, iAs, iAl, iB, As0, Al0, B0', dA, SA, Ssm, SB, Comp, Dif⟩

end Lin

/-! ### Part 13 -/
set_option linter.all false
set_option maxHeartbeats 1000000

namespace Lin

open Set Real Finset Filter
open scoped Topology

variable {θ t0 t T h K : ℝ} {M : ℕ}

/-- the two gradient rows on J -/
lemma sec2_grad (P : HP K h T) {M : ℕ} (s : Sol M (thK K h) T) {j1 n : ℕ} (j12 : 2 ≤ j1)
    (jn : j1 + n = M+1) (jM : j1 < M) (pM' : ∀ t ∈ Icc (t0h h) T, pR s (M-1) t = 0 ∧ pR s M t = 0) :
    (∀ k < n, ∀ t ∈ Icc (t0h h) T, HasDerivWithinAt (alR s j1 k)
        (Tr n (fun j => raR s j1 false j t) (fun j => laR s j1 false j t) (fun j => alR s j1 j t) k
          + (if k = 0 then (((j1-1 : ℕ):ℝ)+1) * pR s (j1-1) t * ga (fun j => s.V j t) (j1-1) else 0)
          + (if j1+k < M then ((qR s (j1+k) t)^2 - (qR s (j1+k+1) t)^2)/2 else 0)) (Icc (t0h h) T) t)
    ∧ (∀ k < n, ∀ t ∈ Icc (t0h h) T, HasDerivWithinAt (beR s j1 k)
        (Tr n (fun j => rbR s j1 true j t) (fun j => lbR s j1 true j t) (fun j => beR s j1 j t) k
          + (if k = 0 then ((j1-1 : ℕ):ℝ) * pR s (j1-1) t * gb (fun j => s.W j t) (j1-2) else 0)
          + ((pR s (j1+k) t)^2 - (pR s (j1+k-1) t)^2)/2) (Icc (t0h h) T) t) := by
  revert s
  have Q := P.pre
  have h0 := P.h0
  have h1 := P.h1
  have Kh := P.Kh
  have h2 : 0 < h^2 := pow_pos h0 2
  set θ := thK K h with hθ
  set t0 := t0h h with ht0
  set κ := K*h^2 with hκ
  intro s pM'
  have κ0 : 0 < κ := Kh.2.1
  have θκ : θ = 1 - κ := rfl
  have h1θ : 1 - θ = κ := by rw [θκ]; ring
  have t00 : 0 ≤ t0 := Q.t00
  have t0T : t0 ≤ T := P.tT
  have t0q : t0 < 1/4 := Q.t01
  have t0h' : 1/5 ≤ t0 := by rw [ht0]; unfold t0h; linarith
  have len := P.len
  have Pt : Par θ t0 := Q.par (right_mem_Icc.2 t00)
  have Pt' : Par (1-θ) t0 := Q.flip.par (right_mem_Icc.2 t00)
  have sθ : 4*t0*θ < 1 := by
    have := mul_le_mul (show 4*t0 ≤ 1 by linarith) Q.θ1.le Q.θ0.le zero_le_one
    have := mul_lt_mul_of_pos_right (show 4*t0 < 1 by linarith) Q.θ0
    linarith [Q.θ1]
  have sθ' : 4*t0*(1-θ) < 1 := by
    have := mul_lt_mul_of_pos_right (show 4*t0 < 1 by linarith) Q.flip.θ0
    linarith [Q.flip.θ1]
  set L := 6/(1-4*t0) with hL
  have m0 : 0 < 1-4*t0 := by linarith
  have L0 : 0 ≤ L := by rw [hL]; positivity
  have M0 : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have Mne : (M:ℝ) ≠ 0 := M0.ne'
  have Mi0 : 0 < 1/(M:ℝ) := by positivity
  have h2s : h^2 ≤ h/10000000 := by
    have := mul_le_mul_of_nonneg_left h1 h0.le
    rw [pow_two]; linarith
  set p : ℕ → ℝ → ℝ := fun i t => pz (fun j => s.V j t) (fun j => s.W j t) i with hp
  set q : ℕ → ℝ → ℝ := fun i t => qz (fun j => s.V j t) (fun j => s.W j t) i with hq
  have p0 : ∀ i t, 0 ≤ p i t := fun i t => pos_nonneg _
  have q0 : ∀ i t, 0 ≤ q i t := fun i t => pos_nonneg _
  set ra : Bool → ℕ → ℝ → ℝ := fun _ k t => (((j1+k : ℕ):ℝ)+1) * p (j1+k) t with hra
  set la : Bool → ℕ → ℝ → ℝ := fun _ k t => ((M:ℝ) - ((j1+k : ℕ):ℝ)) * q (j1+k) t with hla
  set al : ℕ → ℝ → ℝ := fun k t =>
    ga (fun j => s.V j t) (j1+k) * (if j1+k < M then 1 else 0) with hal
  set be : ℕ → ℝ → ℝ := fun k t => gb (fun j => s.W j t) (j1+k-1) with hbe
  set rb : Bool → ℕ → ℝ → ℝ := fun β k t =>
    if β then ((j1+k : ℕ):ℝ) * p (j1+k) t else ra false k t with hrb
  set lb : Bool → ℕ → ℝ → ℝ := fun β k t =>
    if β then ((M:ℝ) - ((j1+k : ℕ):ℝ) + 1) * q (j1+k) t else la false k t with hlb
  have pM : ∀ t ∈ Icc t0 T, p (M-1) t = 0 ∧ p M t = 0 := pM'
  -- derivatives of the gradients
  have dal : ∀ k < n, ∀ t ∈ Icc t0 T, HasDerivWithinAt (al k)
      (Tr n (fun j => ra false j t) (fun j => la false j t) (fun j => al j t) k
        + (if k = 0 then (((j1-1 : ℕ):ℝ)+1) * p (j1-1) t * ga (fun j => s.V j t) (j1-1) else 0)
        + (if j1+k < M then ((q (j1+k) t)^2 - (q (j1+k+1) t)^2)/2 else 0)) (Icc t0 T) t := by
    intro k hk t ht
    set i := j1+k with hi
    have iM : i ≤ M := by omega
    have alk : ∀ j, al j t = ga (fun j => s.V j t) (j1+j) * (if j1+j < M then 1 else 0) := fun j => rfl
    by_cases hlt : i < M
    · have d1 := (s.deriv_on t00 le_rfl (show i+1 ≤ M by omega) ht).1
      have d2 := (s.deriv_on t00 le_rfl iM ht).1
      have fe : al k = fun t => s.V (i+1) t - s.V i t := by
        funext u; simp only [hal, ← hi, if_pos hlt, mul_one, ga]
      rw [fe]
      refine (d1.sub d2).congr_deriv ?_
      rw [a_eq M _ _ i hlt, if_pos hlt]
      change _ + ((q i t)^2 - (q (i+1) t)^2)/2 = _
      congr 1
      unfold Tr
      beta_reduce
      have own : al k t = ga (fun j => s.V j t) i := by rw [alk, ← hi, if_pos hlt, mul_one]
      have i0 : 0 < i := by omega
      rw [if_pos i0, own]
      have rr : ra false k t = ((i:ℝ)+1) * p i t := rfl
      have ll : la false k t = ((M:ℝ) - i) * q i t := rfl
      have kn : k+1 < n := by omega
      rw [if_pos kn, rr, ll]
      have up : (if i+1 < M then ((M:ℝ) - ((i+1 : ℕ):ℝ)) * q (i+1) t * ga (fun j => s.V j t) (i+1) else 0)
          = la false (k+1) t * al (k+1) t := by
        have l1 : la false (k+1) t = ((M:ℝ) - ((i+1 : ℕ):ℝ)) * q (i+1) t := by
          simp only [hla, show j1+(k+1) = i+1 by omega]
        rw [l1, alk, show j1+(k+1) = i+1 by omega]
        split_ifs <;> ring
      have low : (((i-1 : ℕ):ℝ)+1) * p (i-1) t * ga (fun j => s.V j t) (i-1)
          = (if 0 < k then ra false (k-1) t * al (k-1) t else 0)
            + (if k = 0 then (((j1-1 : ℕ):ℝ)+1) * p (j1-1) t * ga (fun j => s.V j t) (j1-1) else 0) := by
        rcases Nat.eq_zero_or_pos k with h' | h'
        · have : i-1 = j1-1 := by omega
          rw [if_neg (by omega), if_pos h', zero_add, this]
        · rw [if_pos h', if_neg (by omega), add_zero]
          have e1 : j1+(k-1) = i-1 := by omega
          have r1 : ra false (k-1) t = (((i-1 : ℕ):ℝ)+1) * p (i-1) t := by
            simp only [hra, e1]
          rw [r1, alk, e1, if_pos (show i-1 < M by omega), mul_one]
      change -((((i:ℝ)+1) * p i t) + ((M:ℝ) - i) * q i t) * ga (fun j => s.V j t) i
          + (((i-1 : ℕ):ℝ)+1) * p (i-1) t * ga (fun j => s.V j t) (i-1)
          + (if i+1 < M then ((M:ℝ) - ((i+1 : ℕ):ℝ)) * q (i+1) t * ga (fun j => s.V j t) (i+1) else 0) = _
      rw [up, low]; ring
    · have iM' : i = M := by omega
      have fe : al k = fun _ => 0 := by
        funext u; simp only [hal, ← hi, if_neg hlt, mul_zero]
      rw [fe]
      refine (hasDerivWithinAt_const t (Icc t0 T) (0:ℝ)).congr_deriv ?_
      have k0 : 0 < k := by omega
      have r1 : ra false (k-1) t = 0 := by
        have : j1+(k-1) = M-1 := by omega
        simp only [hra, this, (pM t ht).1, mul_zero]
      have own : al k t = 0 := by rw [fe]
      unfold Tr
      beta_reduce
      rw [if_neg (show ¬ k = 0 by omega), if_neg hlt, if_pos k0, if_neg (show ¬ k+1 < n by omega),
        own, r1]
      ring
  have dbe : ∀ k < n, ∀ t ∈ Icc t0 T, HasDerivWithinAt (be k)
      (Tr n (fun j => rb true j t) (fun j => lb true j t) (fun j => be j t) k
        + (if k = 0 then ((j1-1 : ℕ):ℝ) * p (j1-1) t * gb (fun j => s.W j t) (j1-2) else 0)
        + ((p (j1+k) t)^2 - (p (j1+k-1) t)^2)/2) (Icc t0 T) t := by
    intro k hk t ht
    set i := j1+k with hi
    have iM : i ≤ M := by omega
    set m := i-1 with hm
    have mM : m < M := by omega
    have mi : m+1 = i := by omega
    have bek : ∀ j, be j t = gb (fun j => s.W j t) (j1+j-1) := fun j => rfl
    have d1 := (s.deriv_on t00 le_rfl (show m ≤ M by omega) ht).2
    have d2 := (s.deriv_on t00 le_rfl (show m+1 ≤ M by omega) ht).2
    have fe : be k = fun t => s.W m t - s.W (m+1) t := by
      funext u; simp only [hbe, ← hi, ← hm, gb]
    rw [fe]
    refine (d1.sub d2).congr_deriv ?_
    rw [b_eq M _ _ m mM, mi]
    change _ + ((p i t)^2 - (p m t)^2)/2 = _
    congr 1
    unfold Tr
    beta_reduce
    have m0' : 0 < m := by omega
    have own : be k t = gb (fun j => s.W j t) m := by rw [bek, ← hi, ← hm]
    rw [if_pos m0', own]
    have rr : rb true k t = (i:ℝ) * p i t := rfl
    have ll : lb true k t = ((M:ℝ) - i + 1) * q i t := rfl
    rw [rr, ll]
    have c1 : ((m:ℝ)+1) = i := by exact_mod_cast mi
    have up : (if m+1 < M then ((M:ℝ) - ((m+1 : ℕ):ℝ)) * q (m+1+1) t * gb (fun j => s.W j t) (m+1) else 0)
        = if k+1 < n then lb true (k+1) t * be (k+1) t else 0 := by
      have cnd : (m+1 < M) ↔ (k+1 < n) := by omega
      refine if_congr cnd ?_ rfl
      have e1 : j1+(k+1) = i+1 := by omega
      have l1 : lb true (k+1) t = ((M:ℝ) - ((i+1 : ℕ):ℝ) + 1) * q (i+1) t := by
        simp only [hlb, if_true, e1]
      rw [l1, bek, e1, Nat.add_sub_cancel, mi]
      push_cast; ring
    have low : (((m-1 : ℕ):ℝ)+1) * p (m-1+1) t * gb (fun j => s.W j t) (m-1)
        = (if 0 < k then rb true (k-1) t * be (k-1) t else 0)
          + (if k = 0 then ((j1-1 : ℕ):ℝ) * p (j1-1) t * gb (fun j => s.W j t) (j1-2) else 0) := by
      have c2 : (((m-1 : ℕ):ℝ)+1) = m := by exact_mod_cast (show m-1+1 = m by omega)
      rw [show m-1+1 = m by omega, c2]
      rcases Nat.eq_zero_or_pos k with h' | h'
      · rw [if_neg (by omega), if_pos h', zero_add, show m = j1-1 by omega,
          show j1-1-1 = j1-2 by omega]
      · rw [if_pos h', if_neg (by omega), add_zero]
        have e1 : j1+(k-1) = m := by omega
        have r1 : rb true (k-1) t = (m:ℝ) * p m t := by simp only [hrb, if_true, e1]
        rw [r1, bek, e1]
    change -(((m:ℝ)+1) * p (m+1) t + ((M:ℝ) - m) * q (m+1) t) * gb (fun j => s.W j t) m
        + (((m-1 : ℕ):ℝ)+1) * p (m-1+1) t * gb (fun j => s.W j t) (m-1)
        + (if m+1 < M then ((M:ℝ) - ((m+1 : ℕ):ℝ)) * q (m+1+1) t * gb (fun j => s.W j t) (m+1) else 0) = _
    have c3 : (M:ℝ) - m = (M:ℝ) - i + 1 := by rw [← c1]; ring
    rw [up, low, mi, c1, c3]; ring
  exact ⟨dal, dbe⟩

/-- the error at t0 -/
lemma sec2_init (P : HP K h T) {M : ℕ} (s : Sol M (thK K h) T) {j1 n : ℕ} (j12 : 2 ≤ j1)
    (jn : j1 + n = M+1) (jM : j1 < M) {Cg : ℝ}
    (G0 : ∑ i ∈ range M, (|ga (fun j => s.V j (t0h h)) i - ga (vs M (thK K h) (t0h h)) i|
      + |gb (fun j => s.W j (t0h h)) i - gb (ws M (thK K h) (t0h h)) i|) ≤ Cg/M)
    (MCg : Cg/M ≤ h^3) (As Al B : ℕ → ℝ → ℝ) (as0 al0 b0 E : ℕ → ℝ)
    (iAs : ∀ k < n, As k (t0h h) = as0 k) (iAl : ∀ k < n, Al k (t0h h) = al0 k)
    (iB : ∀ k < n, B k (t0h h) = b0 k)
    (E0' : ∀ k, 0 ≤ E k) (Esum' : ∑ k ∈ range n, E k ≤ 2*h^5)
    (sum0 : ∀ k, as0 k + al0 k = incV M (thK K h) (t0h h) (j1+k) + E k)
    (hb : ∀ k, b0 k = incW M (thK K h) (t0h h) (j1+k)) :
    ∑ β : Bool, ∑ k ∈ range n, |(if β then |beR s j1 k (t0h h) - B k (t0h h)|
      else |alR s j1 k (t0h h) - (As k (t0h h) + Al k (t0h h))|)| ≤ 3*h^3 := by
  revert s
  have Q := P.pre
  have h0 := P.h0
  have h1 := P.h1
  have Kh := P.Kh
  have h2 : 0 < h^2 := pow_pos h0 2
  set θ := thK K h with hθ
  set t0 := t0h h with ht0
  set κ := K*h^2 with hκ
  intro s G0
  have κ0 : 0 < κ := Kh.2.1
  have θκ : θ = 1 - κ := rfl
  have h1θ : 1 - θ = κ := by rw [θκ]; ring
  have t00 : 0 ≤ t0 := Q.t00
  have t0T : t0 ≤ T := P.tT
  have t0q : t0 < 1/4 := Q.t01
  have t0h' : 1/5 ≤ t0 := by rw [ht0]; unfold t0h; linarith
  have len := P.len
  have Pt : Par θ t0 := Q.par (right_mem_Icc.2 t00)
  have Pt' : Par (1-θ) t0 := Q.flip.par (right_mem_Icc.2 t00)
  have sθ : 4*t0*θ < 1 := by
    have := mul_le_mul (show 4*t0 ≤ 1 by linarith) Q.θ1.le Q.θ0.le zero_le_one
    have := mul_lt_mul_of_pos_right (show 4*t0 < 1 by linarith) Q.θ0
    linarith [Q.θ1]
  have sθ' : 4*t0*(1-θ) < 1 := by
    have := mul_lt_mul_of_pos_right (show 4*t0 < 1 by linarith) Q.flip.θ0
    linarith [Q.flip.θ1]
  set L := 6/(1-4*t0) with hL
  have m0 : 0 < 1-4*t0 := by linarith
  have L0 : 0 ≤ L := by rw [hL]; positivity
  have M0 : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have Mne : (M:ℝ) ≠ 0 := M0.ne'
  have Mi0 : 0 < 1/(M:ℝ) := by positivity
  have h2s : h^2 ≤ h/10000000 := by
    have := mul_le_mul_of_nonneg_left h1 h0.le
    rw [pow_two]; linarith
  have h5 : h^5 ≤ h^2 ∧ h^5 ≤ h^3 := by
    have h11 : h ≤ 1 := by linarith
    exact ⟨pow_le_pow_of_le_one h0.le h11 (by norm_num), pow_le_pow_of_le_one h0.le h11 (by norm_num)⟩
  have jsum : ∀ f : ℕ → ℝ, ∑ k ∈ range n, f (j1+k) = ∑ i ∈ Finset.Ico j1 (M+1), f i := by
    intro f
    rw [Finset.sum_Ico_eq_sum_range, show M+1-j1 = n by omega]
  have j1M : j1 ≤ M := jM.le
  set as : ℕ → ℝ := fun i => if i < M then vs M θ t0 (i+1) - vs M θ t0 i else 0 with has
  set bs : ℕ → ℝ := fun i => ws M θ t0 (i-1) - ws M θ t0 i with hbs
  set al : ℕ → ℝ → ℝ := fun k t =>
    ga (fun j => s.V j t) (j1+k) * (if j1+k < M then 1 else 0) with hal
  set be : ℕ → ℝ → ℝ := fun k t => gb (fun j => s.W j t) (j1+k-1) with hbe
  set ea0 : Bool → ℕ → ℝ := fun β k =>
    if β then |be k t0 - B k t0| else |al k t0 - (As k t0 + Al k t0)| with hea0
  set w : Bool → ℕ → ℝ → ℝ := fun β k _ => ea0 β k with hw
  have wi : ∀ β, ∀ k < n, w β k t0 = ea0 β k := fun _ _ _ => rfl
  have init : ∑ β, ∑ k ∈ range n, |w β k t0| ≤ 3*h^3 := by
    have e1 : ∀ k ∈ range n, |w false k t0| + |w true k t0|
        ≤ (|ga (fun j => s.V j t0) (j1+k) - ga (vs M θ t0) (j1+k)| * (if j1+k < M then 1 else 0)
          + |gb (fun j => s.W j t0) (j1+k-1) - gb (ws M θ t0) (j1+k-1)|) + E k := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [wi false k hk, wi true k hk]
      simp only [hea0, Bool.false_eq_true, if_false, if_true, abs_abs]
      have a : al k t0 - (As k t0 + Al k t0)
          = (ga (fun j => s.V j t0) (j1+k) - ga (vs M θ t0) (j1+k)) * (if j1+k < M then 1 else 0)
            - E k := by
        rw [iAs k hk, iAl k hk, sum0]
        unfold incV
        simp only [hal, has, ga]
        split_ifs <;> ring
      have b : be k t0 - B k t0
          = gb (fun j => s.W j t0) (j1+k-1) - gb (ws M θ t0) (j1+k-1) := by
        rw [iB k hk, hb]
        unfold incW
        simp only [hbe, hbs, gb]
        rw [show j1+k-1+1 = j1+k by omega]
      rw [a, b]
      have c := abs_sub ((ga (fun j => s.V j t0) (j1+k) - ga (vs M θ t0) (j1+k))
        * (if j1+k < M then 1 else 0)) (E k)
      have d' : |(ga (fun j => s.V j t0) (j1+k) - ga (vs M θ t0) (j1+k)) * (if j1+k < M then (1:ℝ) else 0)|
          = |ga (fun j => s.V j t0) (j1+k) - ga (vs M θ t0) (j1+k)| * (if j1+k < M then 1 else 0) := by
        rw [abs_mul]; congr 1; split_ifs <;> simp
      rw [d', abs_of_nonneg (E0' _)] at c
      linarith
    rw [Fintype.sum_bool, add_comm, ← sum_add_distrib]
    refine (sum_le_sum e1).trans ?_
    rw [sum_add_distrib, sum_add_distrib]
    have G0 := G0
    have A : ∑ k ∈ range n, |ga (fun j => s.V j t0) (j1+k) - ga (vs M θ t0) (j1+k)|
          * (if j1+k < M then 1 else 0)
        ≤ ∑ i ∈ range M, |ga (fun j => s.V j t0) i - ga (vs M θ t0) i| := by
      set F : ℕ → ℝ := fun i => |ga (fun j => s.V j t0) i - ga (vs M θ t0) i| with hF
      have : ∑ k ∈ range n, F (j1+k) * (if j1+k < M then 1 else 0)
          = ∑ i ∈ Finset.Ico j1 M, F i := by
        rw [jsum (fun i => F i * (if i < M then 1 else 0)), Finset.sum_Ico_succ_top j1M,
          if_neg (lt_irrefl M), mul_zero, add_zero]
        refine sum_congr rfl fun i hi => ?_
        rw [Finset.mem_Ico] at hi
        rw [if_pos hi.2, mul_one]
      rw [this]
      refine sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) (fun _ _ _ => abs_nonneg _)
      rw [Finset.mem_Ico] at hi; exact Finset.mem_range.2 hi.2
    have B' : ∑ k ∈ range n, |gb (fun j => s.W j t0) (j1+k-1) - gb (ws M θ t0) (j1+k-1)|
        ≤ ∑ i ∈ range M, |gb (fun j => s.W j t0) i - gb (ws M θ t0) i| := by
      set F : ℕ → ℝ := fun i => |gb (fun j => s.W j t0) i - gb (ws M θ t0) i| with hF
      have : ∑ k ∈ range n, F (j1+k-1) = ∑ i ∈ Finset.Ico (j1-1) M, F i := by
        rw [Finset.sum_Ico_eq_sum_range, show M-(j1-1) = n by omega]
        refine sum_congr rfl fun k _ => ?_
        rw [show j1+k-1 = j1-1+k by omega]
      rw [this]
      refine sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) (fun _ _ _ => abs_nonneg _)
      rw [Finset.mem_Ico] at hi; exact Finset.mem_range.2 hi.2
    rw [sum_add_distrib] at G0
    linarith [h5.2, Esum']
  exact init

/-- the comparison solution w and its size -/
lemma sec2_w (P : HP K h T) {M : ℕ} (M8 : 8 ≤ M) (s : Sol M (thK K h) T) {j1 n : ℕ} (j12 : 2 ≤ j1)
    (jn : j1 + n = M+1) (jM : j1 < M)
    (pqΛ' : ∀ t ∈ Icc (t0h h) T, ∀ i, j1 - 1 ≤ i → i ≤ M → pR s i t ≤ 13000*h ∧ qR s i t ≤ 13000*h)
    (pc' : ∀ i ≤ M, ContinuousOn (pR s i) (Icc (t0h h) T) ∧ ContinuousOn (qR s i) (Icc (t0h h) T))
    (rac' : ∀ β k, k < n → ContinuousOn (raR s j1 β k) (Icc (t0h h) T))
    (lac' : ∀ β k, k < n → ContinuousOn (laR s j1 β k) (Icc (t0h h) T))
    (rab' : ∀ t ∈ Icc (t0h h) T, ∀ β : Bool, ∀ k < n, 0 ≤ raR s j1 β k t ∧ raR s j1 β k t ≤ M*(13000*h))
    (lab' : ∀ t ∈ Icc (t0h h) T, ∀ β : Bool, ∀ k < n, 0 ≤ laR s j1 β k t ∧ laR s j1 β k t ≤ M*(13000*h))
    (As Al B : ℕ → ℝ → ℝ)
    (cAs : ∀ k < n, ContinuousOn (As k) (Icc (t0h h) T))
    (cAl : ∀ k < n, ContinuousOn (Al k) (Icc (t0h h) T))
    (cB : ∀ k < n, ContinuousOn (B k) (Icc (t0h h) T))
    (As0 : ∀ k < n, ∀ t ∈ Icc (t0h h) T, 0 ≤ As k t) (Al0 : ∀ k < n, ∀ t ∈ Icc (t0h h) T, 0 ≤ Al k t)
    (B0' : ∀ k < n, ∀ t ∈ Icc (t0h h) T, 0 ≤ B k t)
    (SA : ∀ t ∈ Icc (t0h h) T, ∑ k ∈ range n, (As k t + Al k t) ≤ 4700*h)
    (SB : ∀ t ∈ Icc (t0h h) T, ∑ k ∈ range n, B k t ≤ 6000*h)
    (ea0 : Bool → ℕ → ℝ) (ea00 : ∀ β k, 0 ≤ ea0 β k)
    (ea0sum : ∑ β, ∑ k ∈ range n, |ea0 β k| ≤ 3*h^3) :
    ∃ w : Bool → ℕ → ℝ → ℝ,
      (∀ β, ∀ k < n, w β k (t0h h) = ea0 β k)
      ∧ (∀ β, ∀ k < n, ∀ t ∈ Icc (t0h h) T, HasDerivWithinAt (w β k)
        (Op n (fun β j => rbR s j1 β j t) (fun β j => lbR s j1 β j t) (13000*h) (fun β j => w β j t) β k
          + (if β then 13000*h * ((if 0 < k then As (k-1) t + Al (k-1) t else 0) + B k t)
              + 13000*h * (2 * B k t + (if 0 < k then B (k-1) t else 0) + (if k+1 < n then B (k+1) t else 0))
            else 13000*h * (As k t + Al k t + (if k+1 < n then B (k+1) t else 0)))) (Icc (t0h h) T) t)
      ∧ (∀ β, ∀ k < n, ∀ t ∈ Icc (t0h h) T, 0 ≤ w β k t)
      ∧ (∀ t ∈ Icc (t0h h) T, ∑ β, ∑ k ∈ range n, |w β k t| ≤ 4000000000*h^3)
      ∧ (∀ t ∈ Icc (t0h h) T, ∀ β, ∀ k < n, 0 ≤ rbR s j1 β k t ∧ rbR s j1 β k t ≤ M*(13000*h))
      ∧ (∀ t ∈ Icc (t0h h) T, ∀ β, ∀ k < n, 0 ≤ lbR s j1 β k t ∧ lbR s j1 β k t ≤ M*(13000*h)) := by
  revert s
  have Q := P.pre
  have h0 := P.h0
  have h1 := P.h1
  have Kh := P.Kh
  have h2 : 0 < h^2 := pow_pos h0 2
  set θ := thK K h with hθ
  set t0 := t0h h with ht0
  set κ := K*h^2 with hκ
  intro s pqΛ' pc' rac' lac' rab' lab'
  have κ0 : 0 < κ := Kh.2.1
  have θκ : θ = 1 - κ := rfl
  have h1θ : 1 - θ = κ := by rw [θκ]; ring
  have t00 : 0 ≤ t0 := Q.t00
  have t0T : t0 ≤ T := P.tT
  have t0q : t0 < 1/4 := Q.t01
  have t0h' : 1/5 ≤ t0 := by rw [ht0]; unfold t0h; linarith
  have len := P.len
  have Pt : Par θ t0 := Q.par (right_mem_Icc.2 t00)
  have Pt' : Par (1-θ) t0 := Q.flip.par (right_mem_Icc.2 t00)
  have sθ : 4*t0*θ < 1 := by
    have := mul_le_mul (show 4*t0 ≤ 1 by linarith) Q.θ1.le Q.θ0.le zero_le_one
    have := mul_lt_mul_of_pos_right (show 4*t0 < 1 by linarith) Q.θ0
    linarith [Q.θ1]
  have sθ' : 4*t0*(1-θ) < 1 := by
    have := mul_lt_mul_of_pos_right (show 4*t0 < 1 by linarith) Q.flip.θ0
    linarith [Q.flip.θ1]
  set L := 6/(1-4*t0) with hL
  have m0 : 0 < 1-4*t0 := by linarith
  have L0 : 0 ≤ L := by rw [hL]; positivity
  have M0 : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have Mne : (M:ℝ) ≠ 0 := M0.ne'
  have Mi0 : 0 < 1/(M:ℝ) := by positivity
  have h2s : h^2 ≤ h/10000000 := by
    have := mul_le_mul_of_nonneg_left h1 h0.le
    rw [pow_two]; linarith
  set Λ := 13000*h with hΛ
  have Λ0 : 0 ≤ Λ := by rw [hΛ]; linarith
  have MΛ0 : 0 ≤ (M:ℝ)*Λ := mul_nonneg M0.le Λ0
  have inT : ∀ t ∈ Icc t0 T, t ∈ Icc 0 T := fun t ht => ⟨t00.trans ht.1, ht.2⟩
  set p : ℕ → ℝ → ℝ := fun i t => pz (fun j => s.V j t) (fun j => s.W j t) i with hp
  set q : ℕ → ℝ → ℝ := fun i t => qz (fun j => s.V j t) (fun j => s.W j t) i with hq
  have p0 : ∀ i t, 0 ≤ p i t := fun i t => pos_nonneg _
  have q0 : ∀ i t, 0 ≤ q i t := fun i t => pos_nonneg _
  set ra : Bool → ℕ → ℝ → ℝ := fun _ k t => (((j1+k : ℕ):ℝ)+1) * p (j1+k) t with hra
  set la : Bool → ℕ → ℝ → ℝ := fun _ k t => ((M:ℝ) - ((j1+k : ℕ):ℝ)) * q (j1+k) t with hla
  have pqΛ : ∀ t ∈ Icc t0 T, ∀ i, j1 - 1 ≤ i → i ≤ M → p i t ≤ Λ ∧ q i t ≤ Λ := pqΛ'
  have pc : ∀ i ≤ M, ContinuousOn (p i) (Icc t0 T) ∧ ContinuousOn (q i) (Icc t0 T) := pc'
  have rac : ∀ β k, k < n → ContinuousOn (ra β k) (Icc t0 T) := rac'
  have lac : ∀ β k, k < n → ContinuousOn (la β k) (Icc t0 T) := lac'
  have rab : ∀ t ∈ Icc t0 T, ∀ β : Bool, ∀ k < n, 0 ≤ ra β k t ∧ ra β k t ≤ M*Λ := rab'
  have lab : ∀ t ∈ Icc t0 T, ∀ β : Bool, ∀ k < n, 0 ≤ la β k t ∧ la β k t ≤ M*Λ := lab'
  have kM : ∀ k < n, j1+k ≤ M := fun k hk => by omega
  set rb : Bool → ℕ → ℝ → ℝ := fun β k t =>
    if β then ((j1+k : ℕ):ℝ) * p (j1+k) t else ra false k t with hrb
  set lb : Bool → ℕ → ℝ → ℝ := fun β k t =>
    if β then ((M:ℝ) - ((j1+k : ℕ):ℝ) + 1) * q (j1+k) t else la false k t with hlb
  have rbc : ∀ β k, k < n → ContinuousOn (rb β k) (Icc t0 T) := by
    intro β k hk
    cases β
    · exact rac false k hk
    · exact continuousOn_const.mul (pc _ (kM k hk)).1
  have lbc : ∀ β k, k < n → ContinuousOn (lb β k) (Icc t0 T) := by
    intro β k hk
    cases β
    · exact lac false k hk
    · exact continuousOn_const.mul (pc _ (kM k hk)).2
  have rbb : ∀ t ∈ Icc t0 T, ∀ β, ∀ k < n, 0 ≤ rb β k t ∧ rb β k t ≤ M*Λ := by
    intro t ht β k hk
    cases β
    · exact rab t ht false k hk
    have hiM := kM k hk
    simp only [hrb, if_true]
    refine ⟨mul_nonneg (by positivity) (p0 _ _), ?_⟩
    have iM : ((j1+k : ℕ):ℝ) ≤ M := by exact_mod_cast hiM
    exact mul_le_mul iM (pqΛ t ht _ (by omega) hiM).1 (p0 _ _) M0.le
  have lbb : ∀ t ∈ Icc t0 T, ∀ β, ∀ k < n, 0 ≤ lb β k t ∧ lb β k t ≤ M*Λ := by
    intro t ht β k hk
    cases β
    · exact lab t ht false k hk
    have hiM := kM k hk
    have iM : ((j1+k : ℕ):ℝ) ≤ M := by exact_mod_cast hiM
    have i1 : (1:ℝ) ≤ ((j1+k : ℕ):ℝ) := by exact_mod_cast (show 1 ≤ j1+k by omega)
    simp only [hlb, if_true]
    refine ⟨mul_nonneg (by linarith) (q0 _ _), ?_⟩
    exact mul_le_mul (by linarith) (pqΛ t ht _ (by omega) hiM).2 (q0 _ _) M0.le
  set g : Bool → ℕ → ℝ → ℝ := fun β k t =>
    if β then Λ * ((if 0 < k then As (k-1) t + Al (k-1) t else 0) + B k t)
        + Λ * (2 * B k t + (if 0 < k then B (k-1) t else 0) + (if k+1 < n then B (k+1) t else 0))
    else Λ * (As k t + Al k t + (if k+1 < n then B (k+1) t else 0)) with hg
  have gc : ∀ β k, k < n → ContinuousOn (g β k) (Icc t0 T) := by
    intro β k hk
    have c1 : ContinuousOn (fun t => if 0 < k then As (k-1) t + Al (k-1) t else 0) (Icc t0 T) := by
      by_cases h : 0 < k
      · simp only [h, if_true]; exact (cAs _ (by omega)).add (cAl _ (by omega))
      · simp only [h, if_false]; exact continuousOn_const
    have c2 : ContinuousOn (fun t => if 0 < k then B (k-1) t else 0) (Icc t0 T) := by
      by_cases h : 0 < k
      · simp only [h, if_true]; exact cB _ (by omega)
      · simp only [h, if_false]; exact continuousOn_const
    have c3 : ContinuousOn (fun t => if k+1 < n then B (k+1) t else 0) (Icc t0 T) := by
      by_cases h : k+1 < n
      · simp only [h, if_true]; exact cB _ h
      · simp only [h, if_false]; exact continuousOn_const
    cases β
    · exact continuousOn_const.mul (((cAs k hk).add (cAl k hk)).add c3)
    · exact (continuousOn_const.mul (c1.add (cB k hk))).add
        (continuousOn_const.mul (((continuousOn_const.mul (cB k hk)).add c2).add c3))
  have g0 : ∀ t ∈ Icc t0 T, ∀ β, ∀ k < n, 0 ≤ g β k t := by
    intro t ht β k hk
    have a1 : 0 ≤ (if 0 < k then As (k-1) t + Al (k-1) t else 0) := by
      split_ifs
      · exact add_nonneg (As0 _ (by omega) t ht) (Al0 _ (by omega) t ht)
      · exact le_rfl
    have a2 : 0 ≤ (if 0 < k then B (k-1) t else 0) := by
      split_ifs
      · exact B0' _ (by omega) t ht
      · exact le_rfl
    have a3 : 0 ≤ (if k+1 < n then B (k+1) t else 0) := by
      split_ifs with h
      · exact B0' _ h t ht
      · exact le_rfl
    have b := B0' k hk t ht
    have c := add_nonneg (As0 k hk t ht) (Al0 k hk t ht)
    cases β
    · exact mul_nonneg Λ0 (add_nonneg c a3)
    · exact add_nonneg (mul_nonneg Λ0 (add_nonneg a1 b))
        (mul_nonneg Λ0 (add_nonneg (add_nonneg (by linarith) a2) a3))
  obtain ⟨w, wi, wd'⟩ := trx_exists n rb lb g Λ ea0 t0T rbc lbc gc
  have w0 : ∀ β, ∀ k < n, ∀ t ∈ Icc t0 T, 0 ≤ w β k t := by
    have := trx_sub n rb lb (fun β k t => -w β k t)
      (fun β k t => -(Op n (fun β j => rb β j t) (fun β j => lb β j t) Λ (fun β j => w β j t) β k + g β k t))
      Λ (M*Λ) Λ0 MΛ0 (a := t0) (b := T) rbb lbb
      (fun β k hk t ht => (wd' β k hk t ht).neg)
      (fun β k hk => by
        rw [wi β k hk]; exact neg_nonpos.2 (ea00 β k))
      (fun t ht β k hk _ => by
        have e : Op n (fun β j => rb β j t) (fun β j => lb β j t) Λ (fun β j => -w β j t) β k
            = -(Op n (fun β j => rb β j t) (fun β j => lb β j t) Λ (fun β j => w β j t) β k) := by
          unfold Op Tr cp
          split_ifs <;> ring
        rw [e]; linarith [g0 t ht β k hk])
    intro β k hk t ht
    have := this β k hk t ht
    linarith
  -- size of w
  have wsum : ∀ t ∈ Icc t0 T, ∑ β, ∑ k ∈ range n, |w β k t| ≤ 4000000000*h^3 := by
    intro t ht
    set σ := 48000*h*Λ with hσ
    have σ0 : 0 ≤ σ := by rw [hσ]; exact mul_nonneg (by linarith) Λ0
    have init : ∑ β, ∑ k ∈ range n, |w β k t0| ≤ 3*h^3 := by
      refine le_trans (le_of_eq ?_) ea0sum
      refine sum_congr rfl fun β _ => sum_congr rfl fun k hk => ?_
      rw [wi β k (Finset.mem_range.1 hk)]
    have grow := tr_growth n (a := t0) (b := T) (k := 2*Λ) (σ := σ) (R := M*Λ) (by linarith) σ0
      rb lb w (fun β k t => Λ * cp n (fun β j => w β j t) β k + g β k t) (fun _ => 1)
      (fun _ => zero_le_one)
      (fun β k hk t ht => by
        refine (wd' β k hk t ht).congr_deriv ?_
        unfold Op; ring)
      rbb lbb 0 (2*Λ) le_rfl (by linarith) (by linarith)
      (fun t ht β j hj => by
        have a := (rbb t ht β j hj).1
        have b := (lbb t ht β j hj).1
        simp only [one_mul, add_zero]
        split_ifs <;> linarith)
      (fun t ht => by
        simp only [one_mul, Fintype.sum_bool]
        have cpn : ∀ β, ∀ k < n, 0 ≤ cp n (fun β j => w β j t) β k := by
          intro β k hk
          unfold cp
          cases β
          · simp only [Bool.false_eq_true, if_false]
            refine add_nonneg (w0 _ _ hk t ht) ?_
            split_ifs with h
            · exact w0 _ _ h t ht
            · exact le_rfl
          · simp only [if_true]
            refine add_nonneg ?_ (w0 _ _ hk t ht)
            split_ifs with h
            · exact w0 _ _ (by omega) t ht
            · exact le_rfl
        have split3 : ∀ β, ∑ k ∈ range n, |Λ * cp n (fun β j => w β j t) β k + g β k t|
            = Λ * ∑ k ∈ range n, cp n (fun β j => w β j t) β k + ∑ k ∈ range n, g β k t := by
          intro β
          rw [mul_sum, ← sum_add_distrib]
          refine sum_congr rfl fun k hk => ?_
          rw [Finset.mem_range] at hk
          rw [abs_of_nonneg (add_nonneg (mul_nonneg Λ0 (cpn β k hk)) (g0 t ht β k hk))]
        have absw : ∀ β, ∑ k ∈ range n, |w β k t| = ∑ k ∈ range n, w β k t := fun β => by
          refine sum_congr rfl fun k hk => ?_
          rw [Finset.mem_range] at hk
          rw [abs_of_nonneg (w0 β k hk t ht)]
        -- shifted sums
        have up : ∀ f : ℕ → ℝ, (∀ k < n, 0 ≤ f k) →
            ∑ k ∈ range n, (if k+1 < n then f (k+1) else 0) ≤ ∑ k ∈ range n, f k := by
          intro f f0
          obtain ⟨m, hm⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
          rw [hm] at f0 ⊢
          rw [sum_range_succ, if_neg (lt_irrefl _), add_zero, sum_range_succ' f]
          have : ∑ k ∈ range m, (if k+1 < m+1 then f (k+1) else 0) = ∑ k ∈ range m, f (k+1) := by
            refine sum_congr rfl fun k hk => ?_
            rw [Finset.mem_range] at hk
            rw [if_pos (by omega)]
          rw [this]; linarith [f0 0 (by omega)]
        have down : ∀ f : ℕ → ℝ, (∀ k < n, 0 ≤ f k) →
            ∑ k ∈ range n, (if 0 < k then f (k-1) else 0) ≤ ∑ k ∈ range n, f k := by
          intro f f0
          obtain ⟨m, hm⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
          rw [hm] at f0 ⊢
          rw [sum_range_succ' (fun k => if 0 < k then f (k-1) else 0), sum_range_succ f]
          simp only [Nat.succ_pos', if_true, Nat.add_sub_cancel, lt_irrefl, if_false, add_zero]
          linarith [f0 m (by omega)]
        have c1 : ∑ k ∈ range n, cp n (fun β j => w β j t) false k
            ≤ ∑ k ∈ range n, w false k t + ∑ k ∈ range n, w true k t := by
          unfold cp
          simp only [Bool.false_eq_true, if_false]
          rw [sum_add_distrib]
          exact add_le_add le_rfl (up (fun k => w true k t) fun k hk => w0 _ _ hk t ht)
        have c2 : ∑ k ∈ range n, cp n (fun β j => w β j t) true k
            ≤ ∑ k ∈ range n, w false k t + ∑ k ∈ range n, w true k t := by
          unfold cp
          simp only [if_true]
          rw [sum_add_distrib]
          exact add_le_add (down (fun k => w false k t) fun k hk => w0 _ _ hk t ht) le_rfl
        have gs : ∑ k ∈ range n, g false k t + ∑ k ∈ range n, g true k t ≤ σ := by
          set SAt := ∑ k ∈ range n, (As k t + Al k t) with hSAt
          set SBt := ∑ k ∈ range n, B k t with hSBt
          have B1 := up (fun k => B k t) fun k hk => B0' k hk t ht
          have B2 := down (fun k => B k t) fun k hk => B0' k hk t ht
          have A2 := down (fun k => As k t + Al k t) fun k hk =>
            add_nonneg (As0 k hk t ht) (Al0 k hk t ht)
          rw [← hSBt] at B1 B2
          rw [← hSAt] at A2
          have e1 : ∑ k ∈ range n, g false k t
              = Λ * (SAt + ∑ k ∈ range n, (if k+1 < n then B (k+1) t else 0)) := by
            simp only [hg, Bool.false_eq_true, if_false]
            rw [← mul_sum, sum_add_distrib]
          have e2 : ∑ k ∈ range n, g true k t
              = Λ * ((∑ k ∈ range n, (if 0 < k then As (k-1) t + Al (k-1) t else 0)) + SBt)
                + Λ * (2 * SBt + ∑ k ∈ range n, (if 0 < k then B (k-1) t else 0)
                  + ∑ k ∈ range n, (if k+1 < n then B (k+1) t else 0)) := by
            simp only [hg, if_true]
            rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, sum_add_distrib,
              sum_add_distrib, ← mul_sum]
          have SAb := SA t ht
          have SBb := SB t ht
          rw [← hSAt] at SAb
          rw [← hSBt] at SBb
          have tot : (SAt + ∑ k ∈ range n, (if k+1 < n then B (k+1) t else 0))
              + (((∑ k ∈ range n, (if 0 < k then As (k-1) t + Al (k-1) t else 0)) + SBt)
                + (2 * SBt + ∑ k ∈ range n, (if 0 < k then B (k-1) t else 0)
                  + ∑ k ∈ range n, (if k+1 < n then B (k+1) t else 0))) ≤ 48000*h := by
            linarith
          have := mul_le_mul_of_nonneg_left tot Λ0
          rw [e1, e2, hσ]
          linarith
        rw [split3 false, split3 true, absw false, absw true]
        have m := mul_le_mul_of_nonneg_left (add_le_add c1 c2) Λ0
        linarith)
      t ht
    refine le_trans (le_of_eq (by simp only [one_mul])) (grow.trans ?_)
    have dt : t - t0 ≤ 3*h := by linarith [ht.2]
    have dt0 : 0 ≤ t - t0 := by linarith [ht.1]
    simp only [one_mul]
    have ex : exp (2*Λ*(t-t0)) ≤ 2 := by
      have a : 2*Λ*(t-t0) ≤ 78000*h^2 := by
        have := mul_le_mul_of_nonneg_left dt (show 0 ≤ 2*Λ by linarith)
        refine this.trans (le_of_eq (by rw [hΛ]; ring))
      have b : 78000*h^2 ≤ 1/2 := by linarith
      refine (exp_le_exp.2 (a.trans b)).trans ?_
      have c := exp_bound_div_one_sub_of_interval (x := 1/2) (by norm_num) (by norm_num)
      exact c.trans (by norm_num)
    have s3 : σ*(t-t0) ≤ 1872000000*h^3 := by
      have := mul_le_mul_of_nonneg_left dt σ0
      refine this.trans (le_of_eq (by rw [hσ, hΛ]; ring))
    have h30 : 0 ≤ h^3 := pow_nonneg h0.le 3
    have tot : (∑ β, ∑ k ∈ range n, |w β k t0|) + σ*(t-t0) ≤ 1872000003*h^3 := by linarith
    refine (mul_le_mul tot ex (exp_pos _).le (by positivity)).trans ?_
    linarith
  exact ⟨w, wi, wd', w0, wsum, rbb, lbb⟩

end Lin

/-! ### Part 14 -/
set_option linter.all false
set_option maxHeartbeats 1000000

namespace Lin

open Set Real Finset Filter
open scoped Topology

/-- the pointwise inequality of the barrier comparison -/
lemma sec2_step {M j1 n : ℕ} {Λ t t0 T : ℝ} (M8 : 8 ≤ M) (j12 : 2 ≤ j1) (jn : j1 + n = M+1) (jM : j1 < M)
    (Λ0 : 0 ≤ Λ) (MΛ0 : 0 ≤ (M:ℝ)*Λ) (ht : t ∈ Icc t0 T)
    (V W p q al be As Al B : ℕ → ℝ → ℝ) (ra la rb lb w g er : Bool → ℕ → ℝ → ℝ) (Φ : ℝ → ℝ → ℝ)
    (b : ∀ j, |V j t| ≤ 2 ∧ |W j t| ≤ 2)
    (hp : p = fun i t => pz (fun j => V j t) (fun j => W j t) i)
    (hq : q = fun i t => qz (fun j => V j t) (fun j => W j t) i)
    (hra : ra = fun _ k t => (((j1+k : ℕ):ℝ)+1) * p (j1+k) t)
    (hla : la = fun _ k t => ((M:ℝ) - ((j1+k : ℕ):ℝ)) * q (j1+k) t)
    (hal : al = fun k t => ga (fun j => V j t) (j1+k) * (if j1+k < M then 1 else 0))
    (hbe : be = fun k t => gb (fun j => W j t) (j1+k-1))
    (hrb : rb = fun β k t => if β then ((j1+k : ℕ):ℝ) * p (j1+k) t else ra false k t)
    (hlb : lb = fun β k t => if β then ((M:ℝ) - ((j1+k : ℕ):ℝ) + 1) * q (j1+k) t else la false k t)
    (hg : g = fun β k t =>
      if β then Λ * ((if 0 < k then As (k-1) t + Al (k-1) t else 0) + B k t)
          + Λ * (2 * B k t + (if 0 < k then B (k-1) t else 0) + (if k+1 < n then B (k+1) t else 0))
      else Λ * (As k t + Al k t + (if k+1 < n then B (k+1) t else 0)))
    (hΦ : Φ = fun m t => 10 * exp (4*M*Λ*(t-t0) - m))
    (her : er = fun β k t => if β then be k t - B k t else al k t - (As k t + Al k t))
    (pqΛ : ∀ t ∈ Icc t0 T, ∀ i, j1 - 1 ≤ i → i ≤ M → p i t ≤ Λ ∧ q i t ≤ Λ)
    (rab : ∀ t ∈ Icc t0 T, ∀ β : Bool, ∀ k < n, 0 ≤ ra β k t ∧ ra β k t ≤ M*Λ)
    (lab : ∀ t ∈ Icc t0 T, ∀ β : Bool, ∀ k < n, 0 ≤ la β k t ∧ la β k t ≤ M*Λ)
    (rbb : ∀ t ∈ Icc t0 T, ∀ β, ∀ k < n, 0 ≤ rb β k t ∧ rb β k t ≤ M*Λ)
    (lbb : ∀ t ∈ Icc t0 T, ∀ β, ∀ k < n, 0 ≤ lb β k t ∧ lb β k t ≤ M*Λ)
    (As0 : ∀ k < n, ∀ t ∈ Icc t0 T, 0 ≤ As k t) (Al0 : ∀ k < n, ∀ t ∈ Icc t0 T, 0 ≤ Al k t)
    (B0' : ∀ k < n, ∀ t ∈ Icc t0 T, 0 ≤ B k t)
    (z : Bool × Bool × Fin n)
    (hpos : 0 < (if z.1 then 1 else -1) * er z.2.1 z.2.2.val t - w z.2.1 z.2.2.val t - Φ z.2.2.val t) :
        (if z.1 then 1 else -1) *
          ((if z.2.1 then
              Tr n (fun j => rb true j t) (fun j => lb true j t) (fun j => be j t) z.2.2.val
                + (if z.2.2.val = 0 then ((j1-1 : ℕ):ℝ) * p (j1-1) t * gb (fun j => W j t) (j1-2) else 0)
                + ((p (j1+z.2.2.val) t)^2 - (p (j1+z.2.2.val-1) t)^2)/2
                - Tr n (fun j => ra false j t) (fun j => la false j t) (fun j => B j t) z.2.2.val
            else
              Tr n (fun j => ra false j t) (fun j => la false j t) (fun j => al j t) z.2.2.val
                + (if z.2.2.val = 0 then (((j1-1 : ℕ):ℝ)+1) * p (j1-1) t * ga (fun j => V j t) (j1-1) else 0)
                + (if j1+z.2.2.val < M then ((q (j1+z.2.2.val) t)^2 - (q (j1+z.2.2.val+1) t)^2)/2 else 0)
                - Tr n (fun j => ra false j t) (fun j => la false j t) (fun j => As j t + Al j t) z.2.2.val))
          - (Op n (fun β j => rb β j t) (fun β j => lb β j t) Λ (fun β j => w β j t) z.2.1 z.2.2.val
              + g z.2.1 z.2.2.val t)
          - 4*M*Λ * Φ z.2.2.val t
    ≤ 3*M*Λ * ∑ z : Bool × Bool × Fin n,
      max ((if z.1 then (1:ℝ) else -1) * er z.2.1 z.2.2.val t - w z.2.1 z.2.2.val t - Φ z.2.2.val t) 0 := by
  have p0 : ∀ i t, 0 ≤ p i t := fun i t => by rw [hp]; exact pos_nonneg _
  have q0 : ∀ i t, 0 ≤ q i t := fun i t => by rw [hq]; exact pos_nonneg _
  have Φ0 : ∀ m t, 0 < Φ m t := fun m t => by simp only [hΦ]; positivity
  have M0 : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have kM : ∀ k < n, j1+k ≤ M := fun k hk => by omega
  have TrL := Tr_lin n
  obtain ⟨sg, β, k⟩ := z
  have hk := k.2
  set kk := k.val with hkk
  simp only at hpos ⊢
  set S := ∑ z : Bool × Bool × Fin n,
    max ((if z.1 then (1:ℝ) else -1) * er z.2.1 z.2.2.val t - w z.2.1 z.2.2.val t - Φ z.2.2.val t) 0 with hS
  have S0 : 0 ≤ S := sum_nonneg fun _ _ => le_max_right _ _
  set sign : ℝ := if sg then 1 else -1 with hsign
  have sg1 : sign = 1 ∨ sign = -1 := by rw [hsign]; split <;> simp
  have asg : |sign| = 1 := by rcases sg1 with h | h <;> simp [h]
  have both : ∀ β', ∀ j < n, |er β' j t| ≤ w β' j t + Φ j t + S := by
    intro β' j hj
    have one : ∀ c : Bool, (if c then (1:ℝ) else -1) * er β' j t - w β' j t - Φ j t ≤ S := fun c =>
      (le_max_left _ _).trans (single_le_sum
        (f := fun z : Bool × Bool × Fin n =>
          max ((if z.1 then (1:ℝ) else -1) * er z.2.1 z.2.2.val t - w z.2.1 z.2.2.val t - Φ z.2.2.val t) 0)
        (fun _ _ => le_max_right _ _) (Finset.mem_univ (c, β', (⟨j, hj⟩ : Fin n))))
    have a := one true
    have c := one false
    simp only [if_true, one_mul, Bool.false_eq_true, if_false, neg_one_mul] at a c
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have le_abs' : ∀ y : ℝ, sign * y ≤ |y| := fun y => by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, asg, one_mul]
  -- neighbours
  have nb : ∀ β', ∀ j < n, sign * er β' j t - w β' j t ≤ Φ j t + S := by
    intro β' j hj
    have := (le_abs' _).trans (both β' j hj)
    linarith
  have own : Φ kk t < sign * er β kk t - w β kk t := by linarith
  have Φm : Φ ((kk:ℝ)-1) t = exp 1 * Φ kk t := by
    simp only [hΦ]
    rw [show 4*M*Λ*(t-t0) - ((kk:ℝ)-1) = (4*M*Λ*(t-t0) - kk) + 1 by ring, exp_add]; ring
  have Φp : Φ ((kk:ℝ)+1) t = exp (-1) * Φ kk t := by
    simp only [hΦ]
    rw [show 4*M*Λ*(t-t0) - ((kk:ℝ)+1) = (4*M*Λ*(t-t0) - kk) + (-1) by ring, exp_add]; ring
  have e1 : 2.7 ≤ exp 1 := by have := exp_one_gt_d9; norm_num at this ⊢; linarith
  have e2 : exp 1 ≤ 2.72 := by have := exp_one_lt_d9; norm_num at this ⊢; linarith
  have e3 : exp (-1) ≤ 0.371 := by
    have := exp_neg_one_lt_d9; norm_num at this ⊢; linarith
  have Φk := Φ0 kk t
  have Φbig : 4 ≤ Φ ((kk:ℝ)-1) t ∨ 0 < kk := by
    rcases Nat.eq_zero_or_pos kk with h' | h'
    · left
      simp only [hΦ, h', Nat.cast_zero, zero_sub, sub_neg_eq_add]
      have : 1 ≤ exp (4*M*Λ*(t-t0) + 1) := by
        refine one_le_exp ?_
        have := mul_nonneg (show 0 ≤ 4*(M:ℝ)*Λ by positivity) (show 0 ≤ t-t0 by linarith [ht.1])
        linarith
      linarith
    · exact Or.inr h'
  have outer : |ga (fun j => V j t) (j1-1)| ≤ 4 ∧ |gb (fun j => W j t) (j1-2)| ≤ 4 := by
    constructor
    · unfold ga
      exact (abs_sub _ _).trans (by linarith [(b (j1-1+1)).1, (b (j1-1)).1])
    · unfold gb
      exact (abs_sub _ _).trans (by linarith [(b (j1-2)).2, (b (j1-2+1)).2])
  have iM : j1+kk ≤ M := by omega
  have pq := pqΛ t ht (j1+kk) (by omega) iM
  -- transport part with rates r, l for the row beta
  have trans_bound : ∀ (r l f : ℕ → ℝ), (∀ j < n, 0 ≤ r j ∧ r j ≤ M*Λ) → (∀ j < n, 0 ≤ l j ∧ l j ≤ M*Λ) →
      (∀ j < n, sign * f j - w β j t ≤ Φ j t + S) → Φ kk t < sign * f kk - w β kk t →
      sign * Tr n r l f kk - Tr n r l (fun j => w β j t) kk
        ≤ (if 0 < kk then M*Λ * (Φ ((kk:ℝ)-1) t + S) else 0) + M*Λ * (Φ ((kk:ℝ)+1) t + S) := by
    intro r l f hr hl hf ho
    have a1 : -(r kk + l kk) * (sign * f kk - w β kk t) ≤ 0 := by
      have := mul_nonneg (add_nonneg (hr kk hk).1 (hl kk hk).1) (show 0 ≤ sign * f kk - w β kk t by linarith)
      linarith [neg_mul (r kk + l kk) (sign * f kk - w β kk t)]
    have a2 : (if 0 < kk then r (kk-1) * (sign * f (kk-1) - w β (kk-1) t) else 0)
        ≤ (if 0 < kk then M*Λ * (Φ ((kk:ℝ)-1) t + S) else 0) := by
      split_ifs with h'
      · have hj : kk-1 < n := by omega
        have c : (((kk-1 : ℕ)) : ℝ) = (kk:ℝ)-1 := by
          rw [Nat.cast_sub h']; simp
        have := hf _ hj
        rw [c] at this
        refine (mul_le_mul_of_nonneg_left this (hr _ hj).1).trans
          (mul_le_mul_of_nonneg_right (hr _ hj).2 (add_nonneg (Φ0 _ _).le S0))
      · exact le_rfl
    have a3 : (if kk+1 < n then l (kk+1) * (sign * f (kk+1) - w β (kk+1) t) else 0)
        ≤ M*Λ * (Φ ((kk:ℝ)+1) t + S) := by
      split_ifs with h'
      · have c : (((kk+1 : ℕ)) : ℝ) = (kk:ℝ)+1 := by push_cast; ring
        have := hf _ h'
        rw [c] at this
        refine (mul_le_mul_of_nonneg_left this (hl _ h').1).trans
          (mul_le_mul_of_nonneg_right (hl _ h').2 (add_nonneg (Φ0 _ _).le S0))
      · exact mul_nonneg MΛ0 (add_nonneg (Φ0 _ _).le S0)
    have e : sign * Tr n r l f kk - Tr n r l (fun j => w β j t) kk
        = -(r kk + l kk) * (sign * f kk - w β kk t)
          + (if 0 < kk then r (kk-1) * (sign * f (kk-1) - w β (kk-1) t) else 0)
          + (if kk+1 < n then l (kk+1) * (sign * f (kk+1) - w β (kk+1) t) else 0) := by
      unfold Tr
      split_ifs <;> ring
    rw [e]; linarith
  have Mr8 : (8:ℝ) ≤ M := by exact_mod_cast M8
  cases β
  · -- the a row
    simp only [Bool.false_eq_true, if_false]
    have alsize : ∀ j < n, |al j t| ≤ w false j t + Φ j t + S + (As j t + Al j t) := by
      intro j hj
      have a := both false j hj
      have e : al j t = er false j t + (As j t + Al j t) := by simp [her]
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg (add_nonneg (As0 j hj t ht) (Al0 j hj t ht))]
      linarith
    have besize : ∀ j < n, |be j t| ≤ w true j t + Φ j t + S + B j t := by
      intro j hj
      have a := both true j hj
      have e : be j t = er true j t + B j t := by simp [her]
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg (B0' j hj t ht)]
      linarith
    have tb := trans_bound (fun j => ra false j t) (fun j => la false j t) (fun j => er false j t)
      (fun j hj => rab t ht false j hj) (fun j hj => lab t ht false j hj)
      (fun j hj => nb false j hj) own
    have lin : Tr n (fun j => ra false j t) (fun j => la false j t) (fun j => al j t) kk
        - Tr n (fun j => ra false j t) (fun j => la false j t) (fun j => As j t + Al j t) kk
        = Tr n (fun j => ra false j t) (fun j => la false j t) (fun j => er false j t) kk := by
      have e : (fun j => er false j t) = fun j => 1 * al j t + (-1) * (As j t + Al j t) + 0 * (0:ℝ) := by
        funext j; simp only [her, Bool.false_eq_true, if_false]; ring
      rw [e, TrL _ _ (fun j => al j t) (fun j => As j t + Al j t) (fun _ => 0)]; ring
    set F := (if kk = 0 then (((j1-1 : ℕ):ℝ)+1) * p (j1-1) t * ga (fun j => V j t) (j1-1) else 0) with hF
    have Fb : sign * F ≤ (if 0 < kk then 0 else M*Λ * Φ ((kk:ℝ)-1) t) := by
      rw [hF]
      rcases Nat.eq_zero_or_pos kk with h' | h'
      · rw [if_pos h', if_neg (by omega)]
        have Φ4 : 4 ≤ Φ ((kk:ℝ)-1) t := Φbig.resolve_right (by omega)
        refine (le_abs' _).trans ?_
        have c : (((j1-1 : ℕ):ℝ)+1) ≤ M := by exact_mod_cast (show j1-1+1 ≤ M by omega)
        have pj := (pqΛ t ht (j1-1) le_rfl (by omega)).1
        rw [abs_mul, abs_of_nonneg (mul_nonneg (by positivity) (p0 _ _))]
        exact mul_le_mul (mul_le_mul c pj (p0 _ _) M0.le) (outer.1.trans Φ4) (abs_nonneg _) MΛ0
      · rw [if_neg (by omega), if_pos h', mul_zero]
    set cpl := (if j1+kk < M then ((q (j1+kk) t)^2 - (q (j1+kk+1) t)^2)/2 else 0) with hcpl
    have cplb : sign * cpl ≤ Λ * (w false kk t + Φ kk t + S + (As kk t + Al kk t)
          + (if kk+1 < n then w true (kk+1) t + Φ ((kk:ℝ)+1) t + S + B (kk+1) t else 0)) := by
      refine (le_abs' _).trans ?_
      rw [hcpl]
      split_ifs with h1' h2' h2'
      · have qq1 := (pqΛ t ht (j1+kk+1) (by omega) h1').2
        have dq : |q (j1+kk) t - q (j1+kk+1) t| ≤ |al kk t| + |be (kk+1) t| := by
          have a : al kk t = ga (fun j => V j t) (j1+kk) := by
            simp only [hal, if_pos h1', mul_one]
          have b : be (kk+1) t = gb (fun j => W j t) (j1+kk) := by
            simp only [hbe]
            rw [show j1+(kk+1)-1 = j1+kk by omega]
          rw [a, b]
          simp only [hq, qz]
          refine (abs_pos_sub _ _).trans ?_
          have e : V (j1+kk) t - W (j1+kk) t - (V (j1+kk+1) t - W (j1+kk+1) t)
              = gb (fun j => W j t) (j1+kk) * (-1) - ga (fun j => V j t) (j1+kk) * (-1) * (-1) := by
            unfold ga gb; ring
          rw [e]
          refine (abs_sub _ _).trans (le_of_eq ?_)
          simp only [abs_mul, abs_neg, abs_one, mul_one]; ring
        have fac : |((q (j1+kk) t)^2 - (q (j1+kk+1) t)^2)/2|
            ≤ Λ * |q (j1+kk) t - q (j1+kk+1) t| := by
          have e : ((q (j1+kk) t)^2 - (q (j1+kk+1) t)^2)/2
              = ((q (j1+kk) t + q (j1+kk+1) t)/2) * (q (j1+kk) t - q (j1+kk+1) t) := by ring
          have a := q0 (j1+kk) t
          have b := q0 (j1+kk+1) t
          rw [e, abs_mul, abs_of_nonneg (by linarith : 0 ≤ (q (j1+kk) t + q (j1+kk+1) t)/2)]
          exact mul_le_mul_of_nonneg_right (by linarith [pq.2]) (abs_nonneg _)
        refine fac.trans (mul_le_mul_of_nonneg_left (dq.trans ?_) Λ0)
        have c : (((kk+1 : ℕ)) : ℝ) = (kk:ℝ)+1 := by push_cast; ring
        have a := alsize kk hk
        have b := besize (kk+1) h2'
        rw [c] at b
        linarith
      · exact absurd h1' (by omega)
      · exact absurd h2' (by omega)
      · rw [abs_zero, add_zero]
        have := (abs_nonneg _).trans (alsize kk hk)
        exact mul_nonneg Λ0 this
    have Op_eq : Op n (fun β j => rb β j t) (fun β j => lb β j t) Λ (fun β j => w β j t) false kk
          + g false kk t
        = Tr n (fun j => ra false j t) (fun j => la false j t) (fun j => w false j t) kk
          + Λ * (w false kk t + (if kk+1 < n then w true (kk+1) t else 0))
          + Λ * (As kk t + Al kk t + (if kk+1 < n then B (kk+1) t else 0)) := by
      unfold Op cp
      simp only [hg, hrb, hlb, Bool.false_eq_true, if_false]
      try rfl
    have total : sign * (Tr n (fun j => ra false j t) (fun j => la false j t) (fun j => al j t) kk
          + F + cpl - Tr n (fun j => ra false j t) (fun j => la false j t) (fun j => As j t + Al j t) kk)
        = sign * Tr n (fun j => ra false j t) (fun j => la false j t) (fun j => er false j t) kk
          + sign * F + sign * cpl := by rw [← lin]; ring
    rw [total, Op_eq]
    have split2 : Λ * (w false kk t + Φ kk t + S + (As kk t + Al kk t)
          + (if kk+1 < n then w true (kk+1) t + Φ ((kk:ℝ)+1) t + S + B (kk+1) t else 0))
        ≤ Λ * (w false kk t + (if kk+1 < n then w true (kk+1) t else 0))
          + Λ * (As kk t + Al kk t + (if kk+1 < n then B (kk+1) t else 0))
          + Λ * (Φ kk t + Φ ((kk:ℝ)+1) t + 2*S) := by
      rw [← mul_add, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ Λ0
      have := Φ0 ((kk:ℝ)+1) t
      split_ifs <;> linarith
    have Fm : (if 0 < kk then M*Λ * (Φ ((kk:ℝ)-1) t + S) else 0) + (if 0 < kk then 0 else M*Λ * Φ ((kk:ℝ)-1) t)
        ≤ M*Λ * (Φ ((kk:ℝ)-1) t + S) := by
      split_ifs
      · rw [add_zero]
      · rw [zero_add]; exact mul_le_mul_of_nonneg_left (by linarith) MΛ0
    have core : M*Λ * (Φ ((kk:ℝ)-1) t + S) + M*Λ * (Φ ((kk:ℝ)+1) t + S)
          + Λ * (Φ kk t + Φ ((kk:ℝ)+1) t + 2*S) - 4*M*Λ * Φ kk t ≤ 3*M*Λ*S := by
      rw [Φm, Φp]
      have a : M * (exp 1 * Φ kk t) ≤ M * (2.72 * Φ kk t) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right e2 Φk.le) M0.le
      have b : M * (exp (-1) * Φ kk t) ≤ M * (0.371 * Φ kk t) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right e3 Φk.le) M0.le
      have c : exp (-1) * Φ kk t ≤ 0.371 * Φ kk t := mul_le_mul_of_nonneg_right e3 Φk.le
      have d' : 8 * Φ kk t ≤ M * Φ kk t := mul_le_mul_of_nonneg_right Mr8 Φk.le
      have f' : 8 * S ≤ M * S := mul_le_mul_of_nonneg_right Mr8 S0
      have key : M * (exp 1 * Φ kk t + S) + M * (exp (-1) * Φ kk t + S)
          + (Φ kk t + exp (-1) * Φ kk t + 2*S) - 4*M*Φ kk t ≤ 3*M*S := by
        have := mul_nonneg M0.le Φk.le
        linarith
      have := mul_le_mul_of_nonneg_left key Λ0
      linarith
    linarith
  · -- the b row
    simp only [if_true]
    have alsize : ∀ j < n, |al j t| ≤ w false j t + Φ j t + S + (As j t + Al j t) := by
      intro j hj
      have a := both false j hj
      have e : al j t = er false j t + (As j t + Al j t) := by simp [her]
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg (add_nonneg (As0 j hj t ht) (Al0 j hj t ht))]
      linarith
    have besize : ∀ j < n, |be j t| ≤ w true j t + Φ j t + S + B j t := by
      intro j hj
      have a := both true j hj
      have e : be j t = er true j t + B j t := by simp [her]
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg (B0' j hj t ht)]
      linarith
    have tb := trans_bound (fun j => rb true j t) (fun j => lb true j t) (fun j => er true j t)
      (fun j hj => rbb t ht true j hj) (fun j hj => lbb t ht true j hj)
      (fun j hj => nb true j hj) own
    set ratediff := Tr n (fun j => rb true j t) (fun j => lb true j t) (fun j => B j t) kk
        - Tr n (fun j => ra false j t) (fun j => la false j t) (fun j => B j t) kk with hrd
    have lin : Tr n (fun j => rb true j t) (fun j => lb true j t) (fun j => be j t) kk
        = Tr n (fun j => rb true j t) (fun j => lb true j t) (fun j => er true j t) kk
          + Tr n (fun j => rb true j t) (fun j => lb true j t) (fun j => B j t) kk := by
      have e : (fun j => be j t) = fun j => 1 * er true j t + 1 * B j t + 0 * (0:ℝ) := by
        funext j; simp only [her, if_true]; ring
      rw [e, TrL _ _ (fun j => er true j t) (fun j => B j t) (fun _ => 0)]; ring
    have rdb : sign * ratediff ≤ Λ * (2 * B kk t + (if 0 < kk then B (kk-1) t else 0)
        + (if kk+1 < n then B (kk+1) t else 0)) := by
      refine (le_abs' _).trans ?_
      have Bk := B0' kk hk t ht
      have e : ratediff = (p (j1+kk) t - q (j1+kk) t) * B kk t
          + (if 0 < kk then -(p (j1+kk-1) t) * B (kk-1) t else 0)
          + (if kk+1 < n then q (j1+kk+1) t * B (kk+1) t else 0) := by
        rw [hrd]
        unfold Tr
        beta_reduce
        have r1 : rb true kk t = ((j1+kk : ℕ):ℝ) * p (j1+kk) t := by subst_vars; rfl
        have l1 : lb true kk t = ((M:ℝ) - ((j1+kk : ℕ):ℝ) + 1) * q (j1+kk) t := by subst_vars; rfl
        have r2 : ra false kk t = (((j1+kk : ℕ):ℝ) + 1) * p (j1+kk) t := by subst_vars; rfl
        have l2 : la false kk t = ((M:ℝ) - ((j1+kk : ℕ):ℝ)) * q (j1+kk) t := by subst_vars; rfl
        have mid : (if 0 < kk then rb true (kk-1) t * B (kk-1) t else 0)
            - (if 0 < kk then ra false (kk-1) t * B (kk-1) t else 0)
            = (if 0 < kk then -(p (j1+kk-1) t) * B (kk-1) t else 0) := by
          split_ifs with h'
          · have c : j1+(kk-1) = j1+kk-1 := by omega
            have r3 : rb true (kk-1) t = ((j1+kk-1 : ℕ):ℝ) * p (j1+kk-1) t := by
              simp only [hrb, if_true, c]
            have r4 : ra false (kk-1) t = (((j1+kk-1 : ℕ):ℝ)+1) * p (j1+kk-1) t := by
              simp only [hra, c]
            rw [r3, r4]; ring
          · ring
        have top : (if kk+1 < n then lb true (kk+1) t * B (kk+1) t else 0)
            - (if kk+1 < n then la false (kk+1) t * B (kk+1) t else 0)
            = (if kk+1 < n then q (j1+kk+1) t * B (kk+1) t else 0) := by
          split_ifs with h'
          · have c : j1+(kk+1) = j1+kk+1 := by omega
            have l3 : lb true (kk+1) t = ((M:ℝ) - ((j1+kk+1 : ℕ):ℝ) + 1) * q (j1+kk+1) t := by
              simp only [hlb, if_true, c]
            have l4 : la false (kk+1) t = ((M:ℝ) - ((j1+kk+1 : ℕ):ℝ)) * q (j1+kk+1) t := by
              simp only [hla, c]
            rw [l3, l4]; ring
          · ring
        rw [r1, l1, r2, l2]
        linear_combination mid + top
      rw [e, mul_add, mul_add]
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
      · have a := p0 (j1+kk) t
        have b := q0 (j1+kk) t
        have c : |p (j1+kk) t - q (j1+kk) t| ≤ 2*Λ :=
          (abs_sub _ _).trans (by rw [abs_of_nonneg a, abs_of_nonneg b]; linarith [pq.1, pq.2])
        rw [abs_mul, abs_of_nonneg Bk]
        exact (mul_le_mul_of_nonneg_right c Bk).trans (le_of_eq (by ring))
      · split_ifs with h'
        · have pj := (pqΛ t ht (j1+kk-1) (by omega) (by omega)).1
          have Bj := B0' (kk-1) (by omega) t ht
          rw [abs_mul, abs_neg, abs_of_nonneg (p0 _ _), abs_of_nonneg Bj]
          exact mul_le_mul_of_nonneg_right pj Bj
        · rw [abs_zero, mul_zero]
      · split_ifs with h'
        · have qj := (pqΛ t ht (j1+kk+1) (by omega) (by omega)).2
          have Bj := B0' (kk+1) h' t ht
          rw [abs_mul, abs_of_nonneg (q0 _ _), abs_of_nonneg Bj]
          exact mul_le_mul_of_nonneg_right qj Bj
        · rw [abs_zero, mul_zero]
    set F := (if kk = 0 then ((j1-1 : ℕ):ℝ) * p (j1-1) t * gb (fun j => W j t) (j1-2) else 0) with hF
    have Fb : sign * F ≤ (if 0 < kk then 0 else M*Λ * Φ ((kk:ℝ)-1) t) := by
      rw [hF]
      rcases Nat.eq_zero_or_pos kk with h' | h'
      · rw [if_pos h', if_neg (by omega)]
        have Φ4 : 4 ≤ Φ ((kk:ℝ)-1) t := Φbig.resolve_right (by omega)
        refine (le_abs' _).trans ?_
        have c : ((j1-1 : ℕ):ℝ) ≤ M := by exact_mod_cast (show j1-1 ≤ M by omega)
        have pj := (pqΛ t ht (j1-1) le_rfl (by omega)).1
        rw [abs_mul, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (p0 _ _))]
        exact mul_le_mul (mul_le_mul c pj (p0 _ _) M0.le) (outer.2.trans Φ4) (abs_nonneg _) MΛ0
      · rw [if_neg (by omega), if_pos h', mul_zero]
    set cpl := ((p (j1+kk) t)^2 - (p (j1+kk-1) t)^2)/2 with hcpl
    have cplb : sign * cpl ≤ Λ * ((if 0 < kk then w false (kk-1) t + S + (As (kk-1) t + Al (kk-1) t) else 0)
          + Φ ((kk:ℝ)-1) t + (w true kk t + Φ kk t + S + B kk t)) := by
      refine (le_abs' _).trans ?_
      have pj := (pqΛ t ht (j1+kk-1) (by omega) (by omega)).1
      have fac : |cpl| ≤ Λ * |p (j1+kk) t - p (j1+kk-1) t| := by
        have e : cpl = ((p (j1+kk) t + p (j1+kk-1) t)/2) * (p (j1+kk) t - p (j1+kk-1) t) := by
          rw [hcpl]; ring
        have a := p0 (j1+kk) t
        have b := p0 (j1+kk-1) t
        rw [e, abs_mul, abs_of_nonneg (by linarith : 0 ≤ (p (j1+kk) t + p (j1+kk-1) t)/2)]
        exact mul_le_mul_of_nonneg_right (by linarith [pq.1]) (abs_nonneg _)
      have dp : |p (j1+kk) t - p (j1+kk-1) t| ≤ |be kk t| + |ga (fun j => V j t) (j1+kk-1)| := by
        have b : be kk t = gb (fun j => W j t) (j1+kk-1) := by subst_vars; rfl
        rw [b]
        simp only [hp, pz]
        refine (abs_pos_sub _ _).trans ?_
        have e : W (j1+kk) t - V (j1+kk) t - (W (j1+kk-1) t - V (j1+kk-1) t)
            = gb (fun j => W j t) (j1+kk-1) * (-1) + ga (fun j => V j t) (j1+kk-1) * (-1) := by
          unfold ga gb
          rw [show j1+kk-1+1 = j1+kk by omega]; ring
        rw [e]
        refine (abs_add_le _ _).trans (le_of_eq ?_)
        simp only [abs_mul, abs_neg, abs_one, mul_one]
      refine fac.trans (mul_le_mul_of_nonneg_left (dp.trans ?_) Λ0)
      have a := besize kk hk
      have gaa : |ga (fun j => V j t) (j1+kk-1)|
          ≤ (if 0 < kk then w false (kk-1) t + S + (As (kk-1) t + Al (kk-1) t) else 0)
            + Φ ((kk:ℝ)-1) t := by
        rcases Nat.eq_zero_or_pos kk with h' | h'
        · rw [if_neg (by omega), zero_add, show j1+kk-1 = j1-1 by omega]
          exact outer.1.trans (Φbig.resolve_right (by omega))
        · rw [if_pos h']
          have hj : kk-1 < n := by omega
          have c : (((kk-1 : ℕ)) : ℝ) = (kk:ℝ)-1 := by rw [Nat.cast_sub h']; simp
          have a := alsize (kk-1) hj
          rw [c] at a
          have e : al (kk-1) t = ga (fun j => V j t) (j1+kk-1) := by
            simp only [hal]
            rw [show j1+(kk-1) = j1+kk-1 by omega, if_pos (by omega), mul_one]
          rw [e] at a
          linarith
      linarith
    have Op_eq : Op n (fun β j => rb β j t) (fun β j => lb β j t) Λ (fun β j => w β j t) true kk
          + g true kk t
        = Tr n (fun j => rb true j t) (fun j => lb true j t) (fun j => w true j t) kk
          + Λ * ((if 0 < kk then w false (kk-1) t else 0) + w true kk t)
          + Λ * ((if 0 < kk then As (kk-1) t + Al (kk-1) t else 0) + B kk t)
          + Λ * (2 * B kk t + (if 0 < kk then B (kk-1) t else 0) + (if kk+1 < n then B (kk+1) t else 0)) := by
      unfold Op cp
      simp only [hg, if_true]
      ring
    have total : sign * (Tr n (fun j => rb true j t) (fun j => lb true j t) (fun j => be j t) kk
          + F + cpl - Tr n (fun j => ra false j t) (fun j => la false j t) (fun j => B j t) kk)
        = sign * Tr n (fun j => rb true j t) (fun j => lb true j t) (fun j => er true j t) kk
          + sign * F + sign * cpl + sign * ratediff := by rw [lin, hrd]; ring
    rw [total, Op_eq]
    have split2 : Λ * ((if 0 < kk then w false (kk-1) t + S + (As (kk-1) t + Al (kk-1) t) else 0)
          + Φ ((kk:ℝ)-1) t + (w true kk t + Φ kk t + S + B kk t))
        ≤ Λ * ((if 0 < kk then w false (kk-1) t else 0) + w true kk t)
          + Λ * ((if 0 < kk then As (kk-1) t + Al (kk-1) t else 0) + B kk t)
          + Λ * (Φ ((kk:ℝ)-1) t + Φ kk t + 2*S) := by
      rw [← mul_add, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ Λ0
      split_ifs <;> linarith
    have Fm : (if 0 < kk then M*Λ * (Φ ((kk:ℝ)-1) t + S) else 0) + (if 0 < kk then 0 else M*Λ * Φ ((kk:ℝ)-1) t)
        ≤ M*Λ * (Φ ((kk:ℝ)-1) t + S) := by
      split_ifs
      · rw [add_zero]
      · rw [zero_add]; exact mul_le_mul_of_nonneg_left (by linarith) MΛ0
    have core : M*Λ * (Φ ((kk:ℝ)-1) t + S) + M*Λ * (Φ ((kk:ℝ)+1) t + S)
          + Λ * (Φ ((kk:ℝ)-1) t + Φ kk t + 2*S) - 4*M*Λ * Φ kk t ≤ 3*M*Λ*S := by
      rw [Φm, Φp]
      have a : M * (exp 1 * Φ kk t) ≤ M * (2.72 * Φ kk t) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right e2 Φk.le) M0.le
      have b : M * (exp (-1) * Φ kk t) ≤ M * (0.371 * Φ kk t) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right e3 Φk.le) M0.le
      have c : exp 1 * Φ kk t ≤ 2.72 * Φ kk t := mul_le_mul_of_nonneg_right e2 Φk.le
      have d' : 8 * Φ kk t ≤ M * Φ kk t := mul_le_mul_of_nonneg_right Mr8 Φk.le
      have f' : 8 * S ≤ M * S := mul_le_mul_of_nonneg_right Mr8 S0
      have key : M * (exp 1 * Φ kk t + S) + M * (exp (-1) * Φ kk t + S)
          + (exp 1 * Φ kk t + Φ kk t + 2*S) - 4*M*Φ kk t ≤ 3*M*S := by
        have := mul_nonneg M0.le Φk.le
        linarith
      have := mul_le_mul_of_nonneg_left key Λ0
      linarith
    linarith

end Lin

/-! ### Part 15 -/
set_option linter.all false
set_option maxHeartbeats 1000000

namespace Lin

open Set Real Finset Filter
open scoped Topology

variable {θ t0 t T h K : ℝ} {M : ℕ}

/-- |error| is below w plus a barrier that is negligible on I+ -/
lemma sec2_barrier (P : HP K h T) {M : ℕ} (M8 : 8 ≤ M)
    (dec : ((M:ℝ)+1) * (100 * exp (-(90000*h^2) * M)) ≤ h^3)
    (s : Sol M (thK K h) T) {j1 n : ℕ} (j12 : 2 ≤ j1) (jn : j1 + n = M+1) (jM : j1 < M)
    (j1le : (j1:ℝ) ≤ M*(thK K h - K*h^2) + 1)
    (pqΛ' : ∀ t ∈ Icc (t0h h) T, ∀ i, j1 - 1 ≤ i → i ≤ M → pR s i t ≤ 13000*h ∧ qR s i t ≤ 13000*h)
    (pM' : ∀ t ∈ Icc (t0h h) T, pR s (M-1) t = 0 ∧ pR s M t = 0)
    (rab' : ∀ t ∈ Icc (t0h h) T, ∀ β : Bool, ∀ k < n, 0 ≤ raR s j1 β k t ∧ raR s j1 β k t ≤ M*(13000*h))
    (lab' : ∀ t ∈ Icc (t0h h) T, ∀ β : Bool, ∀ k < n, 0 ≤ laR s j1 β k t ∧ laR s j1 β k t ≤ M*(13000*h))
    (rbb' : ∀ t ∈ Icc (t0h h) T, ∀ β, ∀ k < n, 0 ≤ rbR s j1 β k t ∧ rbR s j1 β k t ≤ M*(13000*h))
    (lbb' : ∀ t ∈ Icc (t0h h) T, ∀ β, ∀ k < n, 0 ≤ lbR s j1 β k t ∧ lbR s j1 β k t ≤ M*(13000*h))
    (dal' : ∀ k < n, ∀ t ∈ Icc (t0h h) T, HasDerivWithinAt (alR s j1 k)
        (Tr n (fun j => raR s j1 false j t) (fun j => laR s j1 false j t) (fun j => alR s j1 j t) k
          + (if k = 0 then (((j1-1 : ℕ):ℝ)+1) * pR s (j1-1) t * ga (fun j => s.V j t) (j1-1) else 0)
          + (if j1+k < M then ((qR s (j1+k) t)^2 - (qR s (j1+k+1) t)^2)/2 else 0)) (Icc (t0h h) T) t)
    (dbe' : ∀ k < n, ∀ t ∈ Icc (t0h h) T, HasDerivWithinAt (beR s j1 k)
        (Tr n (fun j => rbR s j1 true j t) (fun j => lbR s j1 true j t) (fun j => beR s j1 j t) k
          + (if k = 0 then ((j1-1 : ℕ):ℝ) * pR s (j1-1) t * gb (fun j => s.W j t) (j1-2) else 0)
          + ((pR s (j1+k) t)^2 - (pR s (j1+k-1) t)^2)/2) (Icc (t0h h) T) t)
    (As Al B : ℕ → ℝ → ℝ) (w : Bool → ℕ → ℝ → ℝ)
    (dA : ∀ k < n, ∀ t ∈ Icc (t0h h) T, HasDerivWithinAt (fun t => As k t + Al k t)
      (Tr n (fun j => raR s j1 false j t) (fun j => laR s j1 false j t) (fun j => As j t + Al j t) k)
      (Icc (t0h h) T) t)
    (dB : ∀ k < n, ∀ t ∈ Icc (t0h h) T, HasDerivWithinAt (B k)
      (Tr n (fun j => raR s j1 false j t) (fun j => laR s j1 false j t) (fun j => B j t) k) (Icc (t0h h) T) t)
    (As0 : ∀ k < n, ∀ t ∈ Icc (t0h h) T, 0 ≤ As k t) (Al0 : ∀ k < n, ∀ t ∈ Icc (t0h h) T, 0 ≤ Al k t)
    (B0' : ∀ k < n, ∀ t ∈ Icc (t0h h) T, 0 ≤ B k t)
    (wi' : ∀ β, ∀ k < n, w β k (t0h h) = if β then |beR s j1 k (t0h h) - B k (t0h h)|
      else |alR s j1 k (t0h h) - (As k (t0h h) + Al k (t0h h))|)
    (wd' : ∀ β, ∀ k < n, ∀ t ∈ Icc (t0h h) T, HasDerivWithinAt (w β k)
      (Op n (fun β j => rbR s j1 β j t) (fun β j => lbR s j1 β j t) (13000*h) (fun β j => w β j t) β k
        + (if β then 13000*h * ((if 0 < k then As (k-1) t + Al (k-1) t else 0) + B k t)
            + 13000*h * (2 * B k t + (if 0 < k then B (k-1) t else 0) + (if k+1 < n then B (k+1) t else 0))
          else 13000*h * (As k t + Al k t + (if k+1 < n then B (k+1) t else 0)))) (Icc (t0h h) T) t)
    (w0 : ∀ β, ∀ k < n, ∀ t ∈ Icc (t0h h) T, 0 ≤ w β k t)
    (wsum : ∀ t ∈ Icc (t0h h) T, ∑ β, ∑ k ∈ range n, |w β k t| ≤ 4000000000*h^3) :
    ∀ t ∈ Icc (t0h h) T,
      ∑ k ∈ (range n).filter (fun k => thK K h - 3*(1-thK K h)/4 ≤ ((j1+k : ℕ):ℝ)/M),
        (|alR s j1 k t - (As k t + Al k t)| + |beR s j1 k t - B k t|) ≤ 10000000000*h^3 := by
  revert s
  have Q := P.pre
  have h0 := P.h0
  have h1 := P.h1
  have Kh := P.Kh
  have h2 : 0 < h^2 := pow_pos h0 2
  set θ := thK K h with hθ
  set t0 := t0h h with ht0
  set κ := K*h^2 with hκ
  intro s pqΛ' pM' rab' lab' rbb' lbb' dal' dbe' dA dB wi' wd'
  have κ0 : 0 < κ := Kh.2.1
  have θκ : θ = 1 - κ := rfl
  have h1θ : 1 - θ = κ := by rw [θκ]; ring
  have t00 : 0 ≤ t0 := Q.t00
  have t0T : t0 ≤ T := P.tT
  have t0q : t0 < 1/4 := Q.t01
  have t0h' : 1/5 ≤ t0 := by rw [ht0]; unfold t0h; linarith
  have len := P.len
  have Pt : Par θ t0 := Q.par (right_mem_Icc.2 t00)
  have Pt' : Par (1-θ) t0 := Q.flip.par (right_mem_Icc.2 t00)
  have sθ : 4*t0*θ < 1 := by
    have := mul_le_mul (show 4*t0 ≤ 1 by linarith) Q.θ1.le Q.θ0.le zero_le_one
    have := mul_lt_mul_of_pos_right (show 4*t0 < 1 by linarith) Q.θ0
    linarith [Q.θ1]
  have sθ' : 4*t0*(1-θ) < 1 := by
    have := mul_lt_mul_of_pos_right (show 4*t0 < 1 by linarith) Q.flip.θ0
    linarith [Q.flip.θ1]
  set L := 6/(1-4*t0) with hL
  have m0 : 0 < 1-4*t0 := by linarith
  have L0 : 0 ≤ L := by rw [hL]; positivity
  have M0 : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have Mne : (M:ℝ) ≠ 0 := M0.ne'
  have Mi0 : 0 < 1/(M:ℝ) := by positivity
  have h2s : h^2 ≤ h/10000000 := by
    have := mul_le_mul_of_nonneg_left h1 h0.le
    rw [pow_two]; linarith
  set Λ := 13000*h with hΛ
  have Λ0 : 0 ≤ Λ := by rw [hΛ]; linarith
  have MΛ0 : 0 ≤ (M:ℝ)*Λ := mul_nonneg M0.le Λ0
  have inT : ∀ t ∈ Icc t0 T, t ∈ Icc 0 T := fun t ht => ⟨t00.trans ht.1, ht.2⟩
  set p : ℕ → ℝ → ℝ := fun i t => pz (fun j => s.V j t) (fun j => s.W j t) i with hp
  set q : ℕ → ℝ → ℝ := fun i t => qz (fun j => s.V j t) (fun j => s.W j t) i with hq
  have p0 : ∀ i t, 0 ≤ p i t := fun i t => pos_nonneg _
  have q0 : ∀ i t, 0 ≤ q i t := fun i t => pos_nonneg _
  set ra : Bool → ℕ → ℝ → ℝ := fun _ k t => (((j1+k : ℕ):ℝ)+1) * p (j1+k) t with hra
  set la : Bool → ℕ → ℝ → ℝ := fun _ k t => ((M:ℝ) - ((j1+k : ℕ):ℝ)) * q (j1+k) t with hla
  have pqΛ : ∀ t ∈ Icc t0 T, ∀ i, j1 - 1 ≤ i → i ≤ M → p i t ≤ Λ ∧ q i t ≤ Λ := pqΛ'
  have pM : ∀ t ∈ Icc t0 T, p (M-1) t = 0 ∧ p M t = 0 := pM'
  have rab : ∀ t ∈ Icc t0 T, ∀ β : Bool, ∀ k < n, 0 ≤ ra β k t ∧ ra β k t ≤ M*Λ := rab'
  have lab : ∀ t ∈ Icc t0 T, ∀ β : Bool, ∀ k < n, 0 ≤ la β k t ∧ la β k t ≤ M*Λ := lab'
  have kM : ∀ k < n, j1+k ≤ M := fun k hk => by omega
  have TrL := Tr_lin n
  set al : ℕ → ℝ → ℝ := fun k t =>
    ga (fun j => s.V j t) (j1+k) * (if j1+k < M then 1 else 0) with hal
  set be : ℕ → ℝ → ℝ := fun k t => gb (fun j => s.W j t) (j1+k-1) with hbe
  set rb : Bool → ℕ → ℝ → ℝ := fun β k t =>
    if β then ((j1+k : ℕ):ℝ) * p (j1+k) t else ra false k t with hrb
  set lb : Bool → ℕ → ℝ → ℝ := fun β k t =>
    if β then ((M:ℝ) - ((j1+k : ℕ):ℝ) + 1) * q (j1+k) t else la false k t with hlb
  have rbb : ∀ t ∈ Icc t0 T, ∀ β, ∀ k < n, 0 ≤ rb β k t ∧ rb β k t ≤ M*Λ := rbb'
  have lbb : ∀ t ∈ Icc t0 T, ∀ β, ∀ k < n, 0 ≤ lb β k t ∧ lb β k t ≤ M*Λ := lbb'
  set g : Bool → ℕ → ℝ → ℝ := fun β k t =>
    if β then Λ * ((if 0 < k then As (k-1) t + Al (k-1) t else 0) + B k t)
        + Λ * (2 * B k t + (if 0 < k then B (k-1) t else 0) + (if k+1 < n then B (k+1) t else 0))
    else Λ * (As k t + Al k t + (if k+1 < n then B (k+1) t else 0)) with hg
  set ea0 : Bool → ℕ → ℝ := fun β k =>
    if β then |be k t0 - B k t0| else |al k t0 - (As k t0 + Al k t0)| with hea0
  have wi : ∀ β, ∀ k < n, w β k t0 = ea0 β k := wi'
  have dal : ∀ k < n, ∀ t ∈ Icc t0 T, HasDerivWithinAt (al k)
        (Tr n (fun j => ra false j t) (fun j => la false j t) (fun j => al j t) k
          + (if k = 0 then (((j1-1 : ℕ):ℝ)+1) * p (j1-1) t * ga (fun j => s.V j t) (j1-1) else 0)
          + (if j1+k < M then ((q (j1+k) t)^2 - (q (j1+k+1) t)^2)/2 else 0)) (Icc t0 T) t := dal'
  have dbe : ∀ k < n, ∀ t ∈ Icc t0 T, HasDerivWithinAt (be k)
        (Tr n (fun j => rb true j t) (fun j => lb true j t) (fun j => be j t) k
          + (if k = 0 then ((j1-1 : ℕ):ℝ) * p (j1-1) t * gb (fun j => s.W j t) (j1-2) else 0)
          + ((p (j1+k) t)^2 - (p (j1+k-1) t)^2)/2) (Icc t0 T) t := dbe'
  -- the barrier
  set Φ : ℝ → ℝ → ℝ := fun m t => 10 * exp (4*M*Λ*(t-t0) - m) with hΦ
  have Φ0 : ∀ m t, 0 < Φ m t := fun m t => by simp only [hΦ]; positivity
  set er : Bool → ℕ → ℝ → ℝ := fun β k t =>
    if β then be k t - B k t else al k t - (As k t + Al k t) with her
  have comp2 : ∀ q : Bool × Bool × Fin n, ∀ t ∈ Icc t0 T,
      (if q.1 then 1 else -1) * er q.2.1 q.2.2.val t - w q.2.1 q.2.2.val t - Φ q.2.2.val t ≤ 0 := by
    refine vector_le_zero' (C := 3*M*Λ) (by positivity)
      (v := fun (z : Bool × Bool × Fin n) t =>
        (if z.1 then 1 else -1) * er z.2.1 z.2.2.val t - w z.2.1 z.2.2.val t - Φ z.2.2.val t)
      (v' := fun (z : Bool × Bool × Fin n) t =>
        (if z.1 then 1 else -1) *
          ((if z.2.1 then
              Tr n (fun j => rb true j t) (fun j => lb true j t) (fun j => be j t) z.2.2.val
                + (if z.2.2.val = 0 then ((j1-1 : ℕ):ℝ) * p (j1-1) t * gb (fun j => s.W j t) (j1-2) else 0)
                + ((p (j1+z.2.2.val) t)^2 - (p (j1+z.2.2.val-1) t)^2)/2
                - Tr n (fun j => ra false j t) (fun j => la false j t) (fun j => B j t) z.2.2.val
            else
              Tr n (fun j => ra false j t) (fun j => la false j t) (fun j => al j t) z.2.2.val
                + (if z.2.2.val = 0 then (((j1-1 : ℕ):ℝ)+1) * p (j1-1) t * ga (fun j => s.V j t) (j1-1) else 0)
                + (if j1+z.2.2.val < M then ((q (j1+z.2.2.val) t)^2 - (q (j1+z.2.2.val+1) t)^2)/2 else 0)
                - Tr n (fun j => ra false j t) (fun j => la false j t) (fun j => As j t + Al j t) z.2.2.val))
          - (Op n (fun β j => rb β j t) (fun β j => lb β j t) Λ (fun β j => w β j t) z.2.1 z.2.2.val
              + g z.2.1 z.2.2.val t)
          - 4*M*Λ * Φ z.2.2.val t) ?_ ?_ ?_
    · rintro ⟨sg, β, k⟩ t ht
      have hk := k.2
      have dΦ : HasDerivWithinAt (fun t => Φ k.val t) (4*M*Λ * Φ k.val t) (Icc t0 T) t := by
        have := ((((hasDerivAt_id t).sub_const t0).const_mul (4*M*Λ)).sub_const (k.val:ℝ)).exp.const_mul 10
        simp only [mul_one, id] at this
        refine this.hasDerivWithinAt.congr_deriv ?_
        simp only [hΦ]; ring
      have de : HasDerivWithinAt (er β k.val)
          (if β then
              Tr n (fun j => rb true j t) (fun j => lb true j t) (fun j => be j t) k.val
                + (if k.val = 0 then ((j1-1 : ℕ):ℝ) * p (j1-1) t * gb (fun j => s.W j t) (j1-2) else 0)
                + ((p (j1+k.val) t)^2 - (p (j1+k.val-1) t)^2)/2
                - Tr n (fun j => ra false j t) (fun j => la false j t) (fun j => B j t) k.val
            else
              Tr n (fun j => ra false j t) (fun j => la false j t) (fun j => al j t) k.val
                + (if k.val = 0 then (((j1-1 : ℕ):ℝ)+1) * p (j1-1) t * ga (fun j => s.V j t) (j1-1) else 0)
                + (if j1+k.val < M then ((q (j1+k.val) t)^2 - (q (j1+k.val+1) t)^2)/2 else 0)
                - Tr n (fun j => ra false j t) (fun j => la false j t) (fun j => As j t + Al j t) k.val)
          (Icc t0 T) t := by
        cases β
        · exact (dal _ hk t ht).sub (dA _ hk t ht)
        · exact (dbe _ hk t ht).sub (dB _ hk t ht)
      exact ((de.const_mul _).sub (wd' β _ hk t ht)).sub dΦ
    · rintro ⟨sg, β, k⟩
      have hk := k.2
      have e : w β k.val t0 = |er β k.val t0| := by
        rw [wi β _ hk]
        cases β <;> rfl
      have le : (if sg then (1:ℝ) else -1) * er β k.val t0 ≤ |er β k.val t0| := by
        split
        · rw [one_mul]; exact le_abs_self _
        · rw [neg_one_mul]; exact neg_le_abs _
      have := Φ0 k.val t0
      simp only
      linarith
    · intro t ht z hpos
      refine sec2_step M8 j12 jn jM Λ0 MΛ0 ht (fun j t => s.V j t) (fun j t => s.W j t) p q al be As Al B
        ra la rb lb w g er Φ (fun j => s.bound t (inT t ht) j) hp hq hra hla hal hbe hrb hlb hg hΦ her
        pqΛ rab lab rbb lbb As0 Al0 B0' z hpos
  intro t ht
  have erle : ∀ β, ∀ k < n, |er β k t| ≤ |w β k t| + Φ k t := by
    intro β k hk
    have a := comp2 (true, β, ⟨k, hk⟩) t ht
    have c := comp2 (false, β, ⟨k, hk⟩) t ht
    simp only [if_true, one_mul, Bool.false_eq_true, if_false, neg_one_mul] at a c
    have := le_abs_self (w β k t)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  set F := (range n).filter (fun k => θ - 3*(1-θ)/4 ≤ ((j1+k : ℕ):ℝ)/M) with hF
  have small : ∀ k ∈ F, Φ k t ≤ 50 * exp (-(90000*h^2) * M) := by
    intro k hk
    rw [hF, Finset.mem_filter, Finset.mem_range] at hk
    obtain ⟨hk, xk⟩ := hk
    rw [h1θ, le_div_iff₀ M0] at xk
    have j1le' : (j1:ℝ) ≤ M*(θ - κ) + 1 := j1le
    have kge : κ*M/4 - 1 ≤ (k:ℝ) := by
      push_cast at xk
      linarith
    have a : 4*M*Λ*(t-t0) ≤ 156000*h^2*M := by
      have := mul_le_mul_of_nonneg_left (show t - t0 ≤ 3*h by linarith [ht.2])
        (show 0 ≤ 4*(M:ℝ)*Λ by positivity)
      refine this.trans (le_of_eq (by rw [hΛ]; ring))
    have b : 250000*h^2*M ≤ κ*M/4 := by
      have := mul_le_mul_of_nonneg_right Kh.2.2.1 M0.le
      linarith
    have c : 4*M*Λ*(t-t0) - (k:ℝ) ≤ -(90000*h^2) * M + 1 := by
      have : 0 ≤ h^2*M := mul_nonneg h2.le M0.le
      linarith
    have e2 : exp 1 ≤ 5 := by have := exp_one_lt_d9; norm_num at this ⊢; linarith
    simp only [hΦ]
    refine (mul_le_mul_of_nonneg_left (exp_le_exp.2 c) (by norm_num : (0:ℝ) ≤ 10)).trans ?_
    rw [exp_add]
    have := mul_le_mul_of_nonneg_left e2 (exp_pos (-(90000*h^2) * M)).le
    linarith
  have sum1 : ∑ k ∈ F, (|er false k t| + |er true k t|)
      ≤ (∑ β, ∑ k ∈ range n, |w β k t|) + ∑ k ∈ F, 2 * Φ k t := by
    have : ∑ k ∈ F, (|er false k t| + |er true k t|)
        ≤ ∑ k ∈ F, ((|w false k t| + |w true k t|) + 2 * Φ k t) := by
      refine sum_le_sum fun k hk => ?_
      rw [hF, Finset.mem_filter, Finset.mem_range] at hk
      linarith [erle false k hk.1, erle true k hk.1]
    refine this.trans ?_
    rw [sum_add_distrib]
    refine add_le_add ?_ le_rfl
    rw [Fintype.sum_bool, add_comm (∑ k ∈ range n, |w true k t|), ← sum_add_distrib]
    exact sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
  have sum2 : ∑ k ∈ F, 2 * Φ k t ≤ h^3 := by
    refine le_trans ?_ dec
    refine (sum_le_card_nsmul F _ (100 * exp (-(90000*h^2) * M)) fun k hk => ?_).trans ?_
    · have := small k hk; linarith
    · rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have : F.card ≤ n := (Finset.card_filter_le _ _).trans (Finset.card_range n).le
      have : (F.card:ℝ) ≤ n := by exact_mod_cast this
      have : (n:ℝ) ≤ M+1 := by exact_mod_cast (show n ≤ M+1 by omega)
      linarith
  have fin := wsum t ht
  have h30 : 0 ≤ h^3 := pow_nonneg h0.le 3
  change ∑ k ∈ F, (|er false k t| + |er true k t|) ≤ 10000000000*h^3
  linarith

set_option maxHeartbeats 4000000 in
theorem sec2 (P : HP K h T) : ∀ᶠ M : ℕ in atTop, ∀ s : Sol M (thK K h) T, ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
    ∃ j1 n : ℕ, j1 + n = M+1 ∧ 2 ≤ j1 ∧ (M:ℝ)*(thK K h - K*h^2) ≤ j1
      ∧ (j1:ℝ) ≤ M*(thK K h - K*h^2) + 1 ∧
    ∃ As Al B : ℕ → ℝ → ℝ, Sec2 M (thK K h) h T s ρ j1 n As Al B := by
  have Q := P.pre
  have h0 := P.h0
  have h1 := P.h1
  have Kh := P.Kh
  have h2 : 0 < h^2 := pow_pos h0 2
  set θ := thK K h with hθ
  set t0 := t0h h with ht0
  set κ := K*h^2 with hκ
  have κ0 : 0 < κ := Kh.2.1
  have θκ : θ = 1 - κ := rfl
  have h1θ : 1 - θ = κ := by rw [θκ]; ring
  have t00 : 0 ≤ t0 := Q.t00
  have t0T : t0 ≤ T := P.tT
  have t0q : t0 < 1/4 := Q.t01
  have t0h' : 1/5 ≤ t0 := by rw [ht0]; unfold t0h; linarith
  have len := P.len
  have Pt : Par θ t0 := Q.par (right_mem_Icc.2 t00)
  have Pt' : Par (1-θ) t0 := Q.flip.par (right_mem_Icc.2 t00)
  have sθ : 4*t0*θ < 1 := by
    have := mul_le_mul (show 4*t0 ≤ 1 by linarith) Q.θ1.le Q.θ0.le zero_le_one
    have := mul_lt_mul_of_pos_right (show 4*t0 < 1 by linarith) Q.θ0
    linarith [Q.θ1]
  have sθ' : 4*t0*(1-θ) < 1 := by
    have := mul_lt_mul_of_pos_right (show 4*t0 < 1 by linarith) Q.flip.θ0
    linarith [Q.flip.θ1]
  set L := 6/(1-4*t0) with hL
  have m0 : 0 < 1-4*t0 := by linarith
  have L0 : 0 ≤ L := by rw [hL]; positivity

  obtain ⟨Cg, Cg0, M1, G⟩ := grad_err Q
  obtain ⟨Ce, Ce0, EA⟩ := ext_acc P
  obtain ⟨Mb, Hbar⟩ := barrier P
  obtain ⟨C2, C20, SD⟩ := second_diff Q
  set CE := 15 * L + 2 * C2 with hCE
  have CE0 : 0 ≤ CE := by rw [hCE]; positivity
  have ev1 : ∀ C : ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ M : ℕ in atTop, C/M ≤ ε := by
    intro C ε εpos
    filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat C).eventually (gt_mem_nhds εpos)] with M hM
    exact hM.le
  have decay : ∀ᶠ M : ℕ in atTop, ((M:ℝ)+1) * (100 * exp (-(90000*h^2) * M)) ≤ h^3 := by
    have c0 : 0 < 90000*h^2 := by linarith
    have a := tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have b := tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
    have tc : Tendsto (fun M : ℕ => 90000*h^2 * (M:ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop c0
    have d := ((a.comp tc).const_mul (100/(90000*h^2))).add ((b.comp tc).const_mul 100)
    rw [mul_zero, mul_zero, add_zero] at d
    filter_upwards [d.eventually (gt_mem_nhds (pow_pos h0 3))] with M hM
    simp only [Function.comp, pow_one, pow_zero, one_mul] at hM
    refine le_trans (le_of_eq ?_) hM.le
    rw [neg_mul]; field_simp
  have big : ∀ᶠ M : ℕ in atTop, 8 ≤ M ∧ M1 ≤ M ∧ Mb ≤ M ∧ 1/h^2 ≤ (M:ℝ) ∧ Cg/M ≤ h^3
      ∧ Ce/M ≤ h^2/4 ∧ CE/M ≤ h^5 ∧ L/M ≤ h^2 :=
    (eventually_ge_atTop 8).and ((eventually_ge_atTop M1).and ((eventually_ge_atTop Mb).and
      ((tendsto_natCast_atTop_atTop.eventually_ge_atTop _).and ((ev1 Cg _ (pow_pos h0 3)).and
      ((ev1 Ce _ (by positivity)).and ((ev1 CE _ (pow_pos h0 5)).and (ev1 L _ h2)))))))
  filter_upwards [big, EA, decay] with M hbig ea dec s ρ ρ0 ρ1
  obtain ⟨M8, MM1, MMb, Mh, MCg, MCe, MCE, ML⟩ := hbig
  have M0 : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have Mne : (M:ℝ) ≠ 0 := M0.ne'
  have Mi : 1/(M:ℝ) ≤ h^2 := by
    rw [div_le_iff₀ h2] at Mh
    rw [div_le_iff₀ M0]; linarith
  have Mi0 : 0 < 1/(M:ℝ) := by positivity
  have h2s : h^2 ≤ h/10000000 := by
    have := mul_le_mul_of_nonneg_left h1 h0.le
    rw [pow_two]; linarith
  -- the index set J
  set j1 := ⌈(M:ℝ)*(θ - κ)⌉₊ with hj1
  have θκ0 : 1/2 ≤ θ - κ := by rw [θκ]; linarith [Kh.1]
  have j1ge : (M:ℝ)*(θ - κ) ≤ j1 := Nat.le_ceil _
  have j1le : (j1:ℝ) ≤ M*(θ - κ) + 1 :=
    (Nat.ceil_lt_add_one (mul_nonneg M0.le (by linarith))).le
  have j12 : 2 ≤ j1 := by
    have a : (2:ℝ) ≤ j1 := by
      refine le_trans ?_ j1ge
      have : (8:ℝ) ≤ M := by exact_mod_cast M8
      nlinarith
    exact_mod_cast a
  have j1M : j1 ≤ M := by
    rw [hj1, Nat.ceil_le]
    have : θ - κ ≤ 1 := by linarith [Q.θ1]
    exact mul_le_of_le_one_right M0.le this
  set n := M+1-j1 with hn
  have jn : j1 + n = M+1 := by omega
  refine ⟨j1, n, jn, j12, j1ge, j1le, ?_⟩
  obtain ⟨as0, al0, b0, E, as00, al00, b00, comp0, masA, masB, dif0, smallA, E0, Esum, sum0, hb, jM⟩ :=
    sec2_data P M8 Mi hL C20 SD hCE MCE ML ρ ρ0 ρ1 j12 j1ge j1le j1M jn
  obtain ⟨pqΛ, pM, pc, rac, lac, rab, lab⟩ :=
    sec2_rates P M8 Mi s (Hbar M MMb s) (ea s) MCe j12 j1ge jn
  have MΛ0 : 0 ≤ (M:ℝ)*(13000*h) := mul_nonneg M0.le (by linarith)
  obtain ⟨As, Al, B, dAs, dAl, dB, iAs, iAl, iB, As0, Al0, B0', dA, SA, Ssm, SB, Comp, Dif⟩ :=
    sec2_transport (M := M) (ρ := ρ) h0 t0T MΛ0 (raR s j1) (laR s j1) rac lac rab lab as0 al0 b0 as00 al00 b00
      comp0 masA masB dif0 smallA
  obtain ⟨dal, dbe⟩ := sec2_grad P s j12 jn jM pM
  set ea0 : Bool → ℕ → ℝ := fun β k => if β then |beR s j1 k t0 - B k t0|
    else |alR s j1 k t0 - (As k t0 + Al k t0)| with hea0
  have ea00 : ∀ β k, 0 ≤ ea0 β k := fun β k => by
    simp only [hea0]; split_ifs <;> exact abs_nonneg _
  have ea0sum : ∑ β, ∑ k ∈ range n, |ea0 β k| ≤ 3*h^3 :=
    sec2_init P s j12 jn jM (G M MM1 T t0T s t0 (right_mem_Icc.2 t00)).2 MCg As Al B as0 al0 b0 E
      iAs iAl iB E0 Esum sum0 hb
  have cAs : ∀ k < n, ContinuousOn (As k) (Icc t0 T) := fun k hk t ht => (dAs k hk t ht).continuousWithinAt
  have cAl : ∀ k < n, ContinuousOn (Al k) (Icc t0 T) := fun k hk t ht => (dAl k hk t ht).continuousWithinAt
  have cB : ∀ k < n, ContinuousOn (B k) (Icc t0 T) := fun k hk t ht => (dB k hk t ht).continuousWithinAt
  obtain ⟨w, wi, wd', w0, wsum, rbb, lbb⟩ :=
    sec2_w P M8 s j12 jn jM pqΛ pc rac lac rab lab As Al B cAs cAl cB As0 Al0 B0' SA SB ea0 ea00 ea0sum
  have lem := sec2_barrier P M8 dec s j12 jn jM j1le pqΛ pM rab lab rbb lbb dal dbe As Al B w dA dB
    As0 Al0 B0' wi wd' w0 wsum
  exact ⟨As, Al, B, ⟨fun t ht k hk => ⟨As0 k hk t ht, Al0 k hk t ht, B0' k hk t ht⟩,
    fun t ht => (SA t ht).trans (by linarith), Ssm, Comp, Dif, lem⟩⟩

end Lin

/-! ### Part 16 -/
set_option linter.all false
set_option maxHeartbeats 1000000

namespace Lin

open Set Real Finset Filter
open scoped Topology

/-! ## Sections 2 (Lemma 2), 3 and 4 at one time -/

/-- the facts at one time on the sites j0-1..M; rho = 1e-11 -/
structure Snap (h θ : ℝ) (M j0 : ℕ) (v w a b As Al B : ℕ → ℝ) : Prop where
  h0 : 0 < h
  h1 : h ≤ 1/100000000
  κ0 : 1000000*h^2 ≤ 1-θ
  κ1 : 1-θ ≤ 2000000*h^2
  j2 : 2 ≤ j0
  jM : j0 < M
  jx : (M:ℝ)*(θ - (1-θ)/2) ≤ j0
  Mh : 1/(M:ℝ) ≤ h^3
  ha : ∀ i, a i = if i < M then v (i+1) - v i else 0
  hb : ∀ i, b i = w (i-1) - w i
  As0 : ∀ i ∈ Finset.Ico (j0-1) (M+1), 0 ≤ As i
  Al0 : ∀ i ∈ Finset.Ico (j0-1) (M+1), 0 ≤ Al i
  B0 : ∀ i ∈ Finset.Ico (j0-1) (M+1), 0 ≤ B i
  mass : ∑ i ∈ Finset.Ico (j0-1) (M+1), (As i + Al i) ≤ 6000*h
  small : ∑ i ∈ Finset.Ico (j0-1) (M+1), As i ≤ 2*(1/100000000000)*h + 10000000*h^2
  comp : ∀ i ∈ Finset.Ico (j0-1) (M+1),
    B i ≤ (1 + 10000000*h^2) * (As i + Al i) - (1/100000000000)*h * Al i
  diff : ∑ i ∈ Finset.Ico (j0-1) (M+1), |As i + Al i - B i| ≤ 30000000*h^2
  lem1 : ∑ i ∈ Finset.Ico (j0-1) (M+1), (|a i - (As i + Al i)| + |b i - B i|) ≤ 10000000000*h^3
  bnd : ∀ i, j0 - 1 ≤ i → i ≤ M → |v i| ≤ 4400*h
  vM : v M ≤ 5000000*h^2
  SM : |v M + w M| ≤ 2*h^2

namespace Snap

variable {h θ : ℝ} {M j0 : ℕ} {v w a b As Al B : ℕ → ℝ}

lemma h2 (S : Snap h θ M j0 v w a b As Al B) : h^2 ≤ h/100000000 := by
  have := mul_le_mul_of_nonneg_left S.h1 S.h0.le
  rw [pow_two]; linarith

lemma h3 (S : Snap h θ M j0 v w a b As Al B) : h^3 ≤ h^2/100000000 := by
  have := mul_le_mul_of_nonneg_left S.h1 (sq_nonneg h)
  rw [pow_succ]; linarith

lemma aM (S : Snap h θ M j0 v w a b As Al B) : a M = 0 := by rw [S.ha, if_neg (lt_irrefl _)]

lemma sum_a (S : Snap h θ M j0 v w a b As Al B) :
    ∑ i ∈ Finset.Ico (j0-1) (M+1), |a i - (As i + Al i)| ≤ 10000000000*h^3 :=
  (sum_le_sum fun i _ => le_add_of_nonneg_right (abs_nonneg _)).trans S.lem1

lemma sum_b (S : Snap h θ M j0 v w a b As Al B) :
    ∑ i ∈ Finset.Ico (j0-1) (M+1), |b i - B i| ≤ 10000000000*h^3 :=
  (sum_le_sum fun i _ => le_add_of_nonneg_left (abs_nonneg _)).trans S.lem1

lemma A0 (S : Snap h θ M j0 v w a b As Al B) : ∀ i ∈ Finset.Ico (j0-1) (M+1), 0 ≤ As i + Al i :=
  fun i hi => add_nonneg (S.As0 i hi) (S.Al0 i hi)

lemma abs_a (S : Snap h θ M j0 v w a b As Al B) :
    ∑ i ∈ Finset.Ico (j0-1) (M+1), |a i| ≤ 7000*h := by
  have one : ∀ i ∈ Finset.Ico (j0-1) (M+1), |a i| ≤ (As i + Al i) + |a i - (As i + Al i)| := by
    intro i hi
    have := abs_add_le (As i + Al i) (a i - (As i + Al i))
    rw [abs_of_nonneg (S.A0 i hi)] at this
    have e : As i + Al i + (a i - (As i + Al i)) = a i := by ring
    rwa [e] at this
  refine (sum_le_sum one).trans ?_
  rw [sum_add_distrib]
  have := S.mass; have := S.sum_a; have := S.h2; have := S.h3; have := S.h0
  linarith

lemma sum_B (S : Snap h θ M j0 v w a b As Al B) :
    ∑ i ∈ Finset.Ico (j0-1) (M+1), B i ≤ 6500*h := by
  have one : ∀ i ∈ Finset.Ico (j0-1) (M+1), B i ≤ (As i + Al i) + |As i + Al i - B i| := by
    intro i hi
    have := neg_le_abs (As i + Al i - B i); linarith
  refine (sum_le_sum one).trans ?_
  rw [sum_add_distrib]
  have := S.mass; have := S.diff; have := S.h2; have := S.h0
  linarith

lemma abs_b (S : Snap h θ M j0 v w a b As Al B) :
    ∑ i ∈ Finset.Ico (j0-1) (M+1), |b i| ≤ 7000*h := by
  have one : ∀ i ∈ Finset.Ico (j0-1) (M+1), |b i| ≤ B i + |b i - B i| := by
    intro i hi
    have := abs_add_le (B i) (b i - B i)
    rw [abs_of_nonneg (S.B0 i hi)] at this
    have e : B i + (b i - B i) = b i := by ring
    rwa [e] at this
  refine (sum_le_sum one).trans ?_
  rw [sum_add_distrib]
  have := S.sum_B; have := S.sum_b; have := S.h2; have := S.h3; have := S.h0
  linarith

/-- Lemma 2 -/
lemma lemma2 (S : Snap h θ M j0 v w a b As Al B) : ∀ i, j0 - 1 ≤ i → i ≤ M →
    qz v w i ≤ 70000000*h^2 ∧ |pz v w i + 2 * v i + a i| ≤ 120000000*h^2 := by
  intro i hi hiM
  have h0 := S.h0
  have h2 := S.h2
  have h3 := S.h3
  have hh : 0 < h^2 := pow_pos h0 2
  set Sg : ℕ → ℝ := fun j => v j + w j + a j with hSg
  have step : ∀ j, i < j → j ≤ M → Sg j - Sg (j-1) = a j - b j := by
    intro j hj hjM
    have j1 : j - 1 < M := by omega
    have e : j-1+1 = j := by omega
    simp only [hSg]
    rw [S.hb j, S.ha (j-1), if_pos j1, e]
    rcases hjM.lt_or_eq with hlt | heq
    · rw [S.ha j, if_pos hlt]; ring
    · rw [heq, S.aM]; ring
  have tele : ∀ m, i ≤ m → m ≤ M → Sg m - Sg i = ∑ j ∈ Finset.Ico (i+1) (m+1), (a j - b j) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => intro _; simp
    | succ m hm ih =>
      intro hmM
      rw [sum_Ico_succ_top (by omega), ← ih (by omega), ← step (m+1) (by omega) hmM,
        Nat.add_sub_cancel]
      ring
  have sumab : ∑ j ∈ Finset.Ico (j0-1) (M+1), |a j - b j| ≤ 40000000*h^2 := by
    have one : ∀ j ∈ Finset.Ico (j0-1) (M+1), |a j - b j|
        ≤ (|a j - (As j + Al j)| + |b j - B j|) + |As j + Al j - B j| := by
      intro j _
      have e : a j - b j = (a j - (As j + Al j)) - (b j - B j) + (As j + Al j - B j) := by ring
      rw [e]
      exact (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    refine (sum_le_sum one).trans ?_
    rw [sum_add_distrib]
    have := S.lem1; have := S.diff
    linarith
  have Sbound : |Sg i| ≤ 50000000*h^2 := by
    have t := tele M hiM le_rfl
    have le : |∑ j ∈ Finset.Ico (i+1) (M+1), (a j - b j)| ≤ 40000000*h^2 :=
      (abs_sum_le_sum_abs _ _).trans ((sum_le_sum_of_subset_of_nonneg
        (Finset.Ico_subset_Ico (by omega) le_rfl) (fun _ _ _ => abs_nonneg _)).trans sumab)
    have SgM : Sg M = v M + w M := by simp only [hSg, S.aM, add_zero]
    have e : Sg i = (v M + w M) - ∑ j ∈ Finset.Ico (i+1) (M+1), (a j - b j) := by
      rw [← t, SgM]; ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    have := S.SM
    linarith
  -- a is almost nonnegative
  have neg : ∀ F : Finset ℕ, F ⊆ Finset.Ico (j0-1) (M+1) → -(10000000000*h^3) ≤ ∑ j ∈ F, a j := by
    intro F hF
    have one : ∀ j ∈ F, -|a j - (As j + Al j)| ≤ a j := by
      intro j hj
      have := neg_abs_le (a j - (As j + Al j))
      have := S.A0 j (hF hj)
      linarith
    refine le_trans ?_ (sum_le_sum one)
    rw [sum_neg_distrib]
    refine neg_le_neg ?_
    exact (sum_le_sum_of_subset_of_nonneg hF (fun _ _ _ => abs_nonneg _)).trans S.sum_a
  have ai : -(10000000000*h^3) ≤ a i := by
    have := neg {i} (by
      intro j hj
      rw [Finset.mem_singleton] at hj
      rw [Finset.mem_Ico]; omega)
    simpa using this
  have vtele : ∀ m, i ≤ m → m ≤ M → v m - v i = ∑ j ∈ Finset.Ico i m, a j := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => intro _; simp
    | succ m hm ih =>
      intro hmM
      rw [sum_Ico_succ_top hm, ← ih (by omega), S.ha m, if_pos (by omega : m < M)]
      ring
  have vup : ∀ m, j0 - 1 ≤ m → m ≤ M → v m ≤ 5000000*h^2 + 10000000000*h^3 := by
    intro m hm hmM
    have t : v M - v m = ∑ j ∈ Finset.Ico m M, a j := by
      induction hmM using Nat.decreasingInduction with
      | self => simp
      | of_succ k hk ih =>
        have := ih (by omega)
        rw [sum_eq_sum_Ico_succ_bot hk, ← this, S.ha k, if_pos hk]
        ring
    have := neg (Finset.Ico m M) (Finset.Ico_subset_Ico hm (by omega))
    have := S.vM
    linarith
  have Z : -(70000000*h^2) ≤ w i - v i := by
    have e : w i - v i = Sg i - 2 * v (min (i+1) M) + a i := by
      rcases hiM.lt_or_eq with hlt | heq
      · rw [min_eq_left (by omega)]
        simp only [hSg]
        rw [S.ha i, if_pos hlt]; ring
      · rw [heq, min_eq_right (by omega)]
        simp only [hSg, S.aM]; ring
    have v' := vup (min (i+1) M) (le_min (by omega) (by omega)) (min_le_right _ _)
    have s := (abs_le.1 Sbound).1
    rw [e]
    linarith
  have q : qz v w i ≤ 70000000*h^2 := by
    unfold qz
    exact pos_le (by linarith) (by positivity)
  refine ⟨q, ?_⟩
  have pq : pz v w i = (w i - v i) + qz v w i := by
    unfold pz qz pos
    rcases le_total (w i - v i) 0 with c | c
    · rw [max_eq_right c, max_eq_left (by linarith : (0:ℝ) ≤ v i - w i)]; ring
    · rw [max_eq_left c, max_eq_right (by linarith : v i - w i ≤ (0:ℝ))]; ring
  have e : pz v w i + 2 * v i + a i = Sg i + qz v w i := by
    rw [pq]; simp only [hSg]; ring
  have q0 : 0 ≤ qz v w i := pos_nonneg _
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg q0]
  linarith

lemma far_right (S : Snap h θ M j0 v w a b As Al B) {i : ℕ} (hi : j0 ≤ i) (hiM : i ≤ M) :
    (M:ℝ) - i ≤ 3000000*h^2*M := by
  have M0 : (0:ℝ) ≤ M := Nat.cast_nonneg _
  have c : (j0:ℝ) ≤ i := by exact_mod_cast hi
  have := S.jx
  have := mul_le_mul_of_nonneg_left S.κ1 M0
  linarith

/-- the defect of the equation V' = M (V_i^2 - V_(i-1)^2) -/
lemma defect (S : Snap h θ M j0 v w a b As Al B) :
    ∑ i ∈ Finset.Ico j0 (M+1), |FV M v w i - (M:ℝ) * ((v i)^2 - (v (i-1))^2)|
      ≤ 1000000000000*h^3*M := by
  have h0 := S.h0
  have h1 := S.h1
  have j2 := S.j2
  have M0 : (0:ℝ) ≤ M := Nat.cast_nonneg _
  have L2 := S.lemma2
  set c1 : ℝ := (70000000*h^2)^2/2 with hc1
  set c2 : ℝ := 3000000*h^2*M * (70000000*h^2) with hc2
  set c3 : ℝ := 3000000*h^2*M * (8800*h) + M * (120000000*h^2) with hc3
  have c20 : 0 ≤ c2 := by rw [hc2]; positivity
  have c30 : 0 ≤ c3 := by rw [hc3]; positivity
  have one : ∀ i ∈ Finset.Ico j0 (M+1), |FV M v w i - (M:ℝ) * ((v i)^2 - (v (i-1))^2)|
      ≤ c1 + c2 * |a i| + c3 * |a (i-1)| := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    have iM : i ≤ M := by omega
    have iMr : (i:ℝ) ≤ M := by exact_mod_cast iM
    have i0 : (0:ℝ) ≤ i := Nat.cast_nonneg _
    have far := S.far_right hi.1 iM
    have q := (L2 i (by omega) iM).1
    have q0 : 0 ≤ qz v w i := pos_nonneg _
    have dl := (L2 (i-1) (by omega) (by omega)).2
    have am : a (i-1) = v i - v (i-1) := by
      rw [S.ha, if_pos (by omega : i-1 < M), show i-1+1 = i by omega]
    have ai : ((M:ℝ)-i) * (v (i+1) - v i) = ((M:ℝ)-i) * a i := by
      rcases iM.lt_or_eq with hlt | heq
      · rw [S.ha, if_pos hlt]
      · rw [heq]; simp
    set δ := pz v w (i-1) + 2 * v (i-1) + a (i-1) with hδ
    have e : FV M v w i - (M:ℝ) * ((v i)^2 - (v (i-1))^2)
        = -((qz v w i)^2/2) + ((M:ℝ)-i) * qz v w i * a i
          - ((M:ℝ)-i) * (v i + v (i-1)) * a (i-1) - (i:ℝ) * δ * a (i-1) := by
      have f : FV M v w i = -((qz v w i)^2)/2 + (i:ℝ) * pz v w (i-1) * (v (i-1) - v i)
          + ((M:ℝ)-i) * qz v w i * (v (i+1) - v i) := rfl
      rw [f, hδ, am]
      linear_combination (qz v w i) * ai
    rw [e]
    have vs : |v i + v (i-1)| ≤ 8800*h := by
      refine (abs_add_le _ _).trans ?_
      have := S.bnd i (by omega) iM
      have := S.bnd (i-1) (by omega) (by omega)
      linarith
    have Mi : 0 ≤ (M:ℝ) - i := by linarith
    have T1 : |-((qz v w i)^2/2)| ≤ c1 := by
      rw [abs_neg, abs_of_nonneg (by positivity), hc1]
      have := pow_le_pow_left₀ q0 q 2
      linarith
    have T2 : |((M:ℝ)-i) * qz v w i * a i| ≤ c2 * |a i| := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg Mi q0), hc2]
      exact mul_le_mul_of_nonneg_right (mul_le_mul far q q0 (by positivity)) (abs_nonneg _)
    have T3 : |((M:ℝ)-i) * (v i + v (i-1)) * a (i-1)| ≤ 3000000*h^2*M * (8800*h) * |a (i-1)| := by
      rw [abs_mul, abs_mul, abs_of_nonneg Mi]
      exact mul_le_mul_of_nonneg_right (mul_le_mul far vs (abs_nonneg _) (by positivity))
        (abs_nonneg _)
    have T4 : |(i:ℝ) * δ * a (i-1)| ≤ M * (120000000*h^2) * |a (i-1)| := by
      rw [abs_mul, abs_mul, abs_of_nonneg i0]
      exact mul_le_mul_of_nonneg_right (mul_le_mul iMr dl (abs_nonneg _) M0) (abs_nonneg _)
    refine (abs_sub _ _).trans (le_trans (add_le_add ((abs_sub _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add T1 T2)) T3)) T4) (le_of_eq ?_))
    rw [hc3]; ring
  refine (sum_le_sum one).trans ?_
  rw [sum_add_distrib, sum_add_distrib, sum_const, Nat.card_Ico, nsmul_eq_mul, ← mul_sum, ← mul_sum]
  have card : ((M+1-j0 : ℕ):ℝ) ≤ M := by exact_mod_cast (show M+1-j0 ≤ M by omega)
  have s1 : ∑ i ∈ Finset.Ico j0 (M+1), |a i| ≤ 7000*h :=
    (sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico (by omega) le_rfl)
      (fun _ _ _ => abs_nonneg _)).trans S.abs_a
  have s2 : ∑ i ∈ Finset.Ico j0 (M+1), |a (i-1)| ≤ 7000*h := by
    have e : ∑ i ∈ Finset.Ico j0 (M+1), |a (i-1)| = ∑ i ∈ Finset.Ico (j0-1) M, |a i| := by
      rw [sum_Ico_eq_sum_range, sum_Ico_eq_sum_range, show M+1-j0 = M-(j0-1) by omega]
      refine sum_congr rfl fun k _ => ?_
      rw [show j0+k-1 = j0-1+k by omega]
    rw [e]
    exact (sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico le_rfl (by omega))
      (fun _ _ _ => abs_nonneg _)).trans S.abs_a
  have c10 : 0 ≤ c1 := by rw [hc1]; positivity
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_right card c10)
    (mul_le_mul_of_nonneg_left s1 c20)) (mul_le_mul_of_nonneg_left s2 c30)).trans ?_
  have p4 : h^4 ≤ h^3/100000000 := by
    have := mul_le_mul_of_nonneg_left h1 (pow_nonneg h0.le 3)
    rw [pow_succ]; linarith
  have p5 : h^5 ≤ h^3/10000000000000000 := by
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0.le h1 2) (pow_nonneg h0.le 3)
    have e : h^5 = h^3 * h^2 := by ring
    rw [e]; norm_num at this ⊢; linarith
  have e : (M:ℝ) * c1 + c2 * (7000*h) + c3 * (7000*h)
      = M * (2450000000000000 * h^4 + 1470000000000000000 * h^5 + 184800000000000 * h^4
        + 840000000000 * h^3) := by
    rw [hc1, hc2, hc3]; ring
  rw [e]
  have h30 : 0 ≤ h^3 := pow_nonneg h0.le 3
  have : 2450000000000000 * h^4 + 1470000000000000000 * h^5 + 184800000000000 * h^4
      + 840000000000 * h^3 ≤ 1000000000000 * h^3 := by linarith
  have := mul_le_mul_of_nonneg_left this M0
  linarith

lemma abel (w g : ℕ → ℝ) (j0 m : ℕ) (j1 : 1 ≤ j0) (hm : j0 ≤ m)
    (mono : ∀ j, j0 ≤ j → w j ≤ w (j+1)) (w0 : 0 ≤ w j0) (g0 : ∀ j, 0 ≤ g j) :
    -(w m * g m) ≤ ∑ j ∈ Finset.Ico j0 (m+1), w j * (g (j-1) - g j) := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [sum_Ico_succ_top le_rfl, Finset.Ico_self, sum_empty, zero_add]
    have := mul_nonneg w0 (g0 (j0-1))
    linarith
  | succ m hm ih =>
    rw [sum_Ico_succ_top (by omega), Nat.add_sub_cancel]
    have := mul_le_mul_of_nonneg_right (mono m hm) (g0 m)
    linarith

/-- section 4: the lower bound for the inner part of S' -/
lemma production (S : Snap h θ M j0 v w a b As Al B) :
    (M:ℝ) * ((1/100000000000)*h/2 * (∑ j ∈ Finset.Ico j0 (M+1), (a (j-1))^2)
        - 6000*(1/100000000000)^2*h^3 - 5000000000000000*h^4)
      ≤ ∑ j ∈ Finset.Ico j0 (M+1), Sterm M v w j := by
  have h0 := S.h0
  have h1 := S.h1
  have h2 := S.h2
  have h3 := S.h3
  have j2 := S.j2
  have jM := S.jM
  have M0 : (0:ℝ) ≤ M := Nat.cast_nonneg _
  have L2 := S.lemma2
  set ρ : ℝ := 1/100000000000 with hρ
  have ρ0 : 0 < ρ := by rw [hρ]; norm_num
  have ρ1 : ρ ≤ 1 := by rw [hρ]; norm_num
  have ρh0 : 0 ≤ ρ*h := mul_nonneg ρ0.le h0.le
  have ρh1 : ρ*h ≤ 1 := (mul_le_of_le_one_left h0.le ρ1).trans (by linarith)
  have sub : Finset.Ico j0 (M+1) ⊆ Finset.Ico (j0-1) (M+1) :=
    Finset.Ico_subset_Ico (by omega) le_rfl
  have h40 : 0 ≤ h^4 := pow_nonneg h0.le 4
  have p5 : h^5 ≤ h^4/100000000 := by
    have := mul_le_mul_of_nonneg_left h1 h40
    rw [pow_succ]; linarith
  -- the three parts of a term
  set α : ℕ → ℝ := fun j => a (j-1) with hα
  set q : ℕ → ℝ := fun j => qz v w j with hq
  have q0 : ∀ j, 0 ≤ q j := fun j => pos_nonneg _
  set W : ℕ → ℝ := fun j => 2*(j:ℝ) - M - 1 with hW
  have term : ∀ j ∈ Finset.Ico j0 (M+1), Sterm M v w j
      = (j:ℝ) * ((α j)^2 - (b j)^2)/2 + W j * (q (j-1) * α j + q j * b j)
        + W j * ((q (j-1))^2 - (q j)^2)/2 := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have e1 : ga v (j-1) = α j := by
      simp only [hα, ga]
      rw [S.ha, if_pos (by omega : j-1 < M)]
    have e2 : gb w (j-1) = b j := by
      rw [S.hb]; unfold gb; rw [show j-1+1 = j by omega]
    unfold Sterm
    rw [e1, e2]
    simp only [hq, hW]; ring
  rw [sum_congr rfl term, sum_add_distrib, sum_add_distrib]
  -- masses
  have abs1 : ∑ j ∈ Finset.Ico j0 (M+1), |α j| ≤ 7000*h ∧
      ∑ j ∈ Finset.Ico j0 (M+1), |α j - (As (j-1) + Al (j-1))| ≤ 10000000000*h^3 := by
    have shift : ∀ f : ℕ → ℝ, (∀ i, 0 ≤ f i) →
        ∑ j ∈ Finset.Ico j0 (M+1), f (j-1) ≤ ∑ i ∈ Finset.Ico (j0-1) (M+1), f i := by
      intro f f0
      have e : ∑ j ∈ Finset.Ico j0 (M+1), f (j-1) = ∑ i ∈ Finset.Ico (j0-1) M, f i := by
        rw [sum_Ico_eq_sum_range, sum_Ico_eq_sum_range, show M+1-j0 = M-(j0-1) by omega]
        refine sum_congr rfl fun k _ => ?_
        rw [show j0+k-1 = j0-1+k by omega]
      rw [e]
      exact sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico le_rfl (by omega))
        (fun i _ _ => f0 i)
    exact ⟨(shift (fun i => |a i|) fun _ => abs_nonneg _).trans S.abs_a,
      (shift (fun i => |a i - (As i + Al i)|) fun _ => abs_nonneg _).trans S.sum_a⟩
  have bsum : ∑ j ∈ Finset.Ico j0 (M+1), |b j| ≤ 7000*h :=
    (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => abs_nonneg _)).trans S.abs_b
  have sq_le : ∀ f : ℕ → ℝ, ∑ j ∈ Finset.Ico j0 (M+1), |f j| ≤ 7000*h →
      ∑ j ∈ Finset.Ico j0 (M+1), (f j)^2 ≤ 49000000*h^2 := by
    intro f hf
    have one : ∀ j ∈ Finset.Ico j0 (M+1), (f j)^2 ≤ (7000*h) * |f j| := by
      intro j hj
      have le : |f j| ≤ 7000*h :=
        (single_le_sum (f := fun j => |f j|) (fun _ _ => abs_nonneg _) hj).trans hf
      rw [← sq_abs, pow_two]
      exact mul_le_mul_of_nonneg_right le (abs_nonneg _)
    refine (sum_le_sum one).trans ?_
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left hf (by linarith)).trans (le_of_eq (by ring))
  have sqa := sq_le α abs1.1
  have sqb := sq_le b bsum
  -- part 1: replace j by M
  have P1 : (M:ℝ)/2 * (∑ j ∈ Finset.Ico j0 (M+1), ((α j)^2 - (b j)^2)) - 147000000000000*h^4*M
      ≤ ∑ j ∈ Finset.Ico j0 (M+1), (j:ℝ) * ((α j)^2 - (b j)^2)/2 := by
    have one : ∀ j ∈ Finset.Ico j0 (M+1),
        (M:ℝ)/2 * ((α j)^2 - (b j)^2) - 1500000*h^2*M * (α j)^2
          ≤ (j:ℝ) * ((α j)^2 - (b j)^2)/2 := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      have far := S.far_right hj.1 (by omega : j ≤ M)
      have jMr : (j:ℝ) ≤ M := by exact_mod_cast (show j ≤ M by omega)
      have a1 := mul_le_mul_of_nonneg_right far (sq_nonneg (α j))
      have a2 := mul_le_mul_of_nonneg_right jMr (sq_nonneg (b j))
      linarith
    refine le_trans ?_ (sum_le_sum one)
    rw [show (∑ j ∈ Finset.Ico j0 (M+1), ((M:ℝ)/2 * ((α j)^2 - (b j)^2) - 1500000*h^2*M * (α j)^2))
        = (M:ℝ)/2 * (∑ j ∈ Finset.Ico j0 (M+1), ((α j)^2 - (b j)^2))
          - 1500000*h^2*M * ∑ j ∈ Finset.Ico j0 (M+1), (α j)^2 by
      rw [sum_sub_distrib, ← mul_sum, ← mul_sum]]
    have := mul_le_mul_of_nonneg_left sqa (show 0 ≤ 1500000*h^2*M by positivity)
    have e : 1500000*h^2*M * (49000000*h^2) = 73500000000000*h^4*M := by ring
    have : 0 ≤ h^4*M := mul_nonneg h40 M0
    linarith
  -- part 2: the squares
  have P2 : ρ*h * (∑ j ∈ Finset.Ico j0 (M+1), (α j)^2) - 12000*ρ^2*h^3 - 2000000000000000*h^4
      ≤ ∑ j ∈ Finset.Ico j0 (M+1), ((α j)^2 - (b j)^2) := by
    set I := Finset.Ico j0 (M+1) with hI
    set A : ℕ → ℝ := fun i => As i + Al i with hA
    have shift : ∑ j ∈ I, (α j)^2 = (a (j0-1))^2 + ∑ j ∈ I, (a j)^2 := by
      have e : ∑ j ∈ I, (α j)^2 = ∑ i ∈ Finset.Ico (j0-1) M, (a i)^2 := by
        rw [hI, sum_Ico_eq_sum_range, sum_Ico_eq_sum_range, show M+1-j0 = M-(j0-1) by omega]
        refine sum_congr rfl fun k _ => ?_
        simp only [hα]
        rw [show j0+k-1 = j0-1+k by omega]
      have e2 : ∑ j ∈ I, (a j)^2 = ∑ i ∈ Finset.Ico j0 M, (a i)^2 := by
        rw [hI, sum_Ico_succ_top (by omega : j0 ≤ M), S.aM]; ring
      rw [e, e2, sum_eq_sum_Ico_succ_bot (by omega : j0-1 < M), show j0-1+1 = j0 by omega]
    have A0 : ∀ i ∈ I, 0 ≤ A i := fun i hi => S.A0 i (sub hi)
    have Ale : ∀ i ∈ I, A i ≤ 6000*h := fun i hi =>
      (single_le_sum (f := A) S.A0 (sub hi)).trans S.mass
    have aa : ∀ i ∈ I, |a i| ≤ 7000*h := fun i hi =>
      (single_le_sum (f := fun i => |a i|) (fun _ _ => abs_nonneg _) (sub hi)).trans S.abs_a
    have bb : ∀ i ∈ I, |b i| ≤ 7000*h := fun i hi =>
      (single_le_sum (f := fun i => |b i|) (fun _ _ => abs_nonneg _) (sub hi)).trans S.abs_b
    have Ble : ∀ i ∈ I, B i ≤ 6500*h := fun i hi =>
      (single_le_sum (f := B) S.B0 (sub hi)).trans S.sum_B
    have sqd : ∀ x y c : ℝ, |x| ≤ c → |y| ≤ c → |x^2 - y^2| ≤ (2*c) * |x-y| := by
      intro x y c hx hy
      have e : x^2 - y^2 = (x+y) * (x-y) := by ring
      rw [e, abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      exact (abs_add_le _ _).trans (by linarith)
    have each : ∀ i ∈ I, (A i^2 - B i^2) - 14000*h * (|a i - A i| + |b i - B i|)
        ≤ (a i)^2 - (b i)^2 ∧ (a i)^2 - 14000*h * |a i - A i| ≤ A i^2 := by
      intro i hi
      have Aa : |A i| ≤ 7000*h := by
        rw [abs_of_nonneg (A0 i hi)]; have := Ale i hi; linarith
      have Ba : |B i| ≤ 7000*h := by
        rw [abs_of_nonneg (S.B0 i (sub hi))]; have := Ble i hi; linarith
      have x := abs_le.1 (sqd (a i) (A i) (7000*h) (aa i hi) Aa)
      have y := abs_le.1 (sqd (b i) (B i) (7000*h) (bb i hi) Ba)
      have e : 2*(7000*h) = 14000*h := by ring
      rw [e] at x y
      constructor <;> linarith [x.1, x.2, y.1, y.2]
    have s1 : ∑ i ∈ I, |a i - A i| ≤ 10000000000*h^3 :=
      (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => abs_nonneg _)).trans S.sum_a
    have s2 : ∑ i ∈ I, (|a i - A i| + |b i - B i|) ≤ 10000000000*h^3 :=
      (sum_le_sum_of_subset_of_nonneg sub
        (fun _ _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _))).trans S.lem1
    have E1 : ∑ i ∈ I, (A i^2 - B i^2) - 14000*h*(10000000000*h^3)
        ≤ ∑ i ∈ I, ((a i)^2 - (b i)^2) := by
      have := sum_le_sum fun i hi => (each i hi).1
      rw [sum_sub_distrib, ← mul_sum] at this
      have := mul_le_mul_of_nonneg_left s2 (show 0 ≤ 14000*h by linarith)
      linarith
    have E2 : ∑ i ∈ I, (a i)^2 - 14000*h*(10000000000*h^3) ≤ ∑ i ∈ I, A i^2 := by
      have := sum_le_sum fun i hi => (each i hi).2
      rw [sum_sub_distrib, ← mul_sum] at this
      have := mul_le_mul_of_nonneg_left s1 (show 0 ≤ 14000*h by linarith)
      linarith
    have sqA : ∑ i ∈ I, A i^2 ≤ 36000000*h^2 := by
      have one : ∀ i ∈ I, A i^2 ≤ (6000*h) * A i := fun i hi => by
        rw [pow_two]; exact mul_le_mul_of_nonneg_right (Ale i hi) (A0 i hi)
      refine (sum_le_sum one).trans ?_
      rw [← mul_sum]
      have := (sum_le_sum_of_subset_of_nonneg sub fun i hi _ => S.A0 i hi).trans S.mass
      refine (mul_le_mul_of_nonneg_left this (by linarith)).trans (le_of_eq (by ring))
    have AAs : ∑ i ∈ I, A i * As i ≤ 6000*h * (2*ρ*h + 10000000*h^2) := by
      have one : ∀ i ∈ I, A i * As i ≤ (6000*h) * As i := fun i hi =>
        mul_le_mul_of_nonneg_right (Ale i hi) (S.As0 i (sub hi))
      refine (sum_le_sum one).trans ?_
      rw [← mul_sum]
      have := (sum_le_sum_of_subset_of_nonneg sub fun i hi _ => S.As0 i hi).trans S.small
      rw [← hρ] at this
      exact mul_le_mul_of_nonneg_left this (by linarith)
    set k := 10000000*h^2 with hk
    have k0 : 0 ≤ k := by rw [hk]; positivity
    have k1 : k ≤ 1 := by rw [hk]; linarith
    have gain : ∀ i ∈ I, ρ*h * (A i^2 - A i * As i) - 3*k * A i^2 ≤ A i^2 - B i^2 := by
      intro i hi
      have c := S.comp i (sub hi)
      rw [← hρ, ← hk] at c
      have B0 := S.B0 i (sub hi)
      have As0 := S.As0 i (sub hi)
      have Al0 := S.Al0 i (sub hi)
      have AlA : Al i ≤ A i := by simp only [hA]; linarith
      have sq := pow_le_pow_left₀ B0 c 2
      have e : ρ*h * (A i^2 - A i * As i) = ρ*h * (A i * Al i) := by simp only [hA]; ring
      rw [e]
      have A00 := A0 i hi
      have t1 : (ρ*h)^2 * (Al i)^2 ≤ ρ*h * (A i * Al i) := by
        have a1 : (ρ*h)^2 ≤ ρ*h := by rw [pow_two]; exact mul_le_of_le_one_left ρh0 ρh1
        have a2 : (Al i)^2 ≤ A i * Al i := by
          rw [pow_two]; exact mul_le_mul_of_nonneg_right AlA Al0
        exact mul_le_mul a1 a2 (sq_nonneg _) ρh0
      have t2 : 0 ≤ k * (ρ*h) * (A i * Al i) := mul_nonneg (mul_nonneg k0 ρh0) (mul_nonneg A00 Al0)
      have t3 : k^2 * A i^2 ≤ k * A i^2 :=
        mul_le_mul_of_nonneg_right (by rw [pow_two]; exact mul_le_of_le_one_left k0 k1) (sq_nonneg _)
      have ex : ((1+k) * (As i + Al i) - ρ*h * Al i)^2
          = A i^2 + 2*k*A i^2 + k^2 * A i^2 - 2*(ρ*h*(A i * Al i)) - 2*(k*(ρ*h)*(A i * Al i))
            + (ρ*h)^2 * (Al i)^2 := by simp only [hA]; ring
      rw [ex] at sq
      linarith
    have E3 : ρ*h * (∑ i ∈ I, A i^2 - ∑ i ∈ I, A i * As i) - 3*k * ∑ i ∈ I, A i^2
        ≤ ∑ i ∈ I, (A i^2 - B i^2) := by
      have := sum_le_sum gain
      rwa [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib] at this
    have split : ∑ j ∈ I, ((α j)^2 - (b j)^2)
        = (a (j0-1))^2 + ∑ i ∈ I, ((a i)^2 - (b i)^2) := by
      rw [sum_sub_distrib, sum_sub_distrib, shift]; ring
    rw [split, shift]
    have first : ρ*h * (a (j0-1))^2 ≤ (a (j0-1))^2 := mul_le_of_le_one_left (sq_nonneg _) ρh1
    have m1 := mul_le_mul_of_nonneg_left E2 ρh0
    have m2 := mul_le_mul_of_nonneg_left AAs ρh0
    have m3 := mul_le_mul_of_nonneg_left sqA (show 0 ≤ 3*k by linarith)
    have r1 : ρ*h*(14000*h*(10000000000*h^3)) ≤ 140000000000000*h^4 := by
      have : 0 ≤ 14000*h*(10000000000*h^3) := by positivity
      refine (mul_le_of_le_one_left this ρh1).trans (le_of_eq (by ring))
    have r2 : ρ*h*(6000*h * (2*ρ*h + 10000000*h^2)) ≤ 12000*ρ^2*h^3 + 60000000000*h^4 := by
      have e : ρ*h*(6000*h * (2*ρ*h + 10000000*h^2)) = 12000*ρ^2*h^3 + ρ*(60000000000*h^4) := by
        ring
      rw [e]
      exact add_le_add le_rfl (mul_le_of_le_one_left (by positivity) ρ1)
    have r3 : 3*k*(36000000*h^2) = 1080000000000000*h^4 := by rw [hk]; ring
    have r4 : 14000*h*(10000000000*h^3) = 140000000000000*h^4 := by ring
    linarith
  -- part 3: the cross terms
  have P3 : -(14000000000*h^4*M)
      ≤ ∑ j ∈ Finset.Ico j0 (M+1), W j * (q (j-1) * α j + q j * b j) := by
    set Q := 70000000*h^2 with hQ
    have Q0 : 0 ≤ Q := by rw [hQ]; positivity
    have one : ∀ j ∈ Finset.Ico j0 (M+1),
        -(M*Q * (|α j - (As (j-1) + Al (j-1))| + |b j - B j|))
          ≤ W j * (q (j-1) * α j + q j * b j) := by
      intro j hj
      have hj' := hj
      rw [Finset.mem_Ico] at hj
      have jMr : (j:ℝ) ≤ M := by exact_mod_cast (show j ≤ M by omega)
      have j0r : (j0:ℝ) ≤ j := by exact_mod_cast hj.1
      have W0 : 0 ≤ W j := by
        have := S.jx
        have k1 := S.κ1
        have : (M:ℝ)*(3/4) ≤ (M:ℝ)*(θ - (1-θ)/2) :=
          mul_le_mul_of_nonneg_left (by linarith) M0
        have : (8:ℝ) ≤ M := by
          have mh := S.Mh
          have Mpos : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
          rw [div_le_iff₀ Mpos] at mh
          have : h^3 ≤ 1/8 := by linarith
          have := mul_le_mul_of_nonneg_right this Mpos.le
          linarith
        simp only [hW]; linarith
      have WM : W j ≤ M := by simp only [hW]; linarith
      have A1 := S.A0 (j-1) (by rw [Finset.mem_Ico]; omega)
      have B1 := S.B0 j (sub hj')
      have na : -|α j - (As (j-1) + Al (j-1))| ≤ α j := by
        have := neg_abs_le (α j - (As (j-1) + Al (j-1))); linarith
      have nb : -|b j - B j| ≤ b j := by
        have := neg_abs_le (b j - B j); linarith
      have qa : q (j-1) ≤ Q := (L2 (j-1) (by omega) (by omega)).1
      have qb : q j ≤ Q := (L2 j (by omega) (by omega)).1
      have low : ∀ x y e : ℝ, 0 ≤ x → x ≤ Q → 0 ≤ e → -e ≤ y → -(Q*e) ≤ x*y := by
        intro x y e x0 xQ e0 ey
        have a1 := mul_le_mul_of_nonneg_left ey x0
        have a2 := mul_le_mul_of_nonneg_right xQ e0
        linarith
      have l1 := low _ _ _ (q0 (j-1)) qa (abs_nonneg _) na
      have l2 := low _ _ _ (q0 j) qb (abs_nonneg _) nb
      have s : -(Q * (|α j - (As (j-1) + Al (j-1))| + |b j - B j|)) ≤ q (j-1) * α j + q j * b j := by
        linarith
      have m := mul_le_mul_of_nonneg_left s W0
      refine le_trans ?_ m
      have : W j * (Q * (|α j - (As (j-1) + Al (j-1))| + |b j - B j|))
          ≤ M * (Q * (|α j - (As (j-1) + Al (j-1))| + |b j - B j|)) :=
        mul_le_mul_of_nonneg_right WM (mul_nonneg Q0 (add_nonneg (abs_nonneg _) (abs_nonneg _)))
      linarith
    refine le_trans ?_ (sum_le_sum one)
    rw [sum_neg_distrib, ← mul_sum, sum_add_distrib]
    refine neg_le_neg ?_
    have s2 : ∑ j ∈ Finset.Ico j0 (M+1), |b j - B j| ≤ 10000000000*h^3 :=
      (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => abs_nonneg _)).trans S.sum_b
    refine (mul_le_mul_of_nonneg_left (add_le_add abs1.2 s2) (mul_nonneg M0 Q0)).trans ?_
    have e : (M:ℝ)*Q * (10000000000*h^3 + 10000000000*h^3) = 1400000000000000000*h^5*M := by
      rw [hQ]; ring
    rw [e]
    have := mul_le_mul_of_nonneg_right p5 M0
    linarith
  -- part 4: Abel summation
  have P4 : -(100000000*h^4*M)*25000000 ≤ ∑ j ∈ Finset.Ico j0 (M+1), W j * ((q (j-1))^2 - (q j)^2)/2 := by
    have W0 : 0 ≤ W j0 := by
      have := S.jx
      have k1 := S.κ1
      have : (M:ℝ)*(3/4) ≤ (M:ℝ)*(θ - (1-θ)/2) := mul_le_mul_of_nonneg_left (by linarith) M0
      have : (8:ℝ) ≤ M := by
        have mh := S.Mh
        have Mpos : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
        rw [div_le_iff₀ Mpos] at mh
        have : h^3 ≤ 1/8 := by linarith
        have := mul_le_mul_of_nonneg_right this Mpos.le
        linarith
      simp only [hW]; linarith
    have mono : ∀ j, j0 ≤ j → W j ≤ W (j+1) := fun j _ => by
      simp only [hW]; push_cast; linarith
    have ab := abel W (fun j => (q j)^2) j0 M (by omega) (by omega) mono W0 (fun j => sq_nonneg _)
    have e : ∑ j ∈ Finset.Ico j0 (M+1), W j * ((q (j-1))^2 - (q j)^2)/2
        = (∑ j ∈ Finset.Ico j0 (M+1), W j * ((q (j-1))^2 - (q j)^2))/2 := by rw [sum_div]
    rw [e]
    have qM : q M ≤ 70000000*h^2 := (L2 M (by omega) le_rfl).1
    have WM : W M ≤ M := by simp only [hW]; linarith
    have sq := pow_le_pow_left₀ (q0 M) qM 2
    have : W M * (q M)^2 ≤ M * (70000000*h^2)^2 := mul_le_mul WM sq (sq_nonneg _) M0
    have e2 : (M:ℝ) * (70000000*h^2)^2 = 4900000000000000*h^4*M := by ring
    have : 0 ≤ h^4*M := mul_nonneg h40 M0
    linarith
  have m := mul_le_mul_of_nonneg_left P2 (show 0 ≤ (M:ℝ)/2 by positivity)
  have : 0 ≤ h^4*M := mul_nonneg h40 M0
  have e : (M:ℝ) * (ρ*h/2 * (∑ j ∈ Finset.Ico j0 (M+1), (a (j-1))^2)
        - 6000*ρ^2*h^3 - 5000000000000000*h^4)
      = (M:ℝ)/2 * (ρ*h * (∑ j ∈ Finset.Ico j0 (M+1), (α j)^2) - 12000*ρ^2*h^3
          - 2000000000000000*h^4) - 4000000000000000*(h^4*M) := by
    simp only [hα]; ring
  rw [e]
  linarith

end Snap

end Lin

/-! ### Part 17 -/
set_option linter.all false
set_option maxHeartbeats 1000000

namespace Lin

open Set Real Finset Filter
open scoped Topology

variable {K h T : ℝ}

/-! ## The facts of section 2 applied to the solution -/

lemma reindex {j1 M a : ℕ} (ha : j1 ≤ a) (g : ℕ → ℝ) (F : Finset ℕ) (g0 : ∀ k ∈ F, 0 ≤ g k)
    (sub : ∀ i, a ≤ i → i < M+1 → i - j1 ∈ F) :
    ∑ i ∈ Finset.Ico a (M+1), g (i - j1) ≤ ∑ k ∈ F, g k := by
  rw [← sum_image (f := g) (g := fun i => i - j1) (s := Finset.Ico a (M+1))]
  · refine sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun k hk _ => g0 k hk)
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hk
    rw [Finset.mem_Ico] at hi
    exact sub i hi.1 hi.2
  · intro x hx y hy e
    rw [Finset.coe_Ico] at hx hy
    have := hx.1; have := hy.1
    simp only at e
    omega

lemma cF_expand (θ t d : ℝ) : cF θ t d = d*(1-4*t*θ) + d^2*(4*t-4*t^2*θ) + 4*t^2*d^3 := by
  unfold cF; ring

/-- an upper bound for cF at the times t0 ≤ t ≤ T -/
lemma cF_le {θ t d L : ℝ} (hθ0 : 0 ≤ θ) (ht0 : 0 ≤ t) (ht1 : t ≤ 26/100) (hd : 0 ≤ d)
    (hL : 1-4*t*θ ≤ L) : cF θ t d ≤ d*L + d^2*(11/10) + (3/10)*d^3 := by
  rw [cF_expand]
  have a := mul_le_mul_of_nonneg_left hL hd
  have c : 4*t-4*t^2*θ ≤ 11/10 := by
    have := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (sq_nonneg t)) hθ0
    linarith
  have b := mul_le_mul_of_nonneg_left c (sq_nonneg d)
  have e : 4*t^2 ≤ 3/10 := by
    have := pow_le_pow_left₀ ht0 ht1 2
    linarith
  have f := mul_le_mul_of_nonneg_right e (pow_nonneg hd 3)
  linarith

structure Link (M : ℕ) (K h T : ℝ) (s : Sol M (thK K h) T) (j0 : ℕ) (CL : ℝ) : Prop where
  snap : ∀ t ∈ Icc (t0h h) T, ∃ a b As Al B : ℕ → ℝ,
    Snap h (thK K h) M j0 (fun j => s.V j t) (fun j => s.W j t) a b As Al B
  uL : ∀ t ∈ Icc (t0h h) T, 13/4 ≤ -2 * s.V (j0-1) t / h
  uR : ∀ t ∈ Icc (t0h h) T, -2 * s.V M t / h ≤ 3/4
  q0 : ∀ t ∈ Icc (t0h h) T, ∀ j < j0, qz (fun j => s.V j t) (fun j => s.W j t) j = 0
  pM : ∀ t ∈ Icc (t0h h) T, pz (fun j => s.V j t) (fun j => s.W j t) M = 0
  bL : ∀ t ∈ Icc (t0h h) T, ∀ j, 1 ≤ j → j < j0 → |s.W (j-1) t - s.W j t| ≤ CL/M
  count : ∀ i, j0 ≤ i → i ≤ M → 3/4 < -2 * s.V i (t0h h) / h → -2 * s.V i (t0h h) / h < 13/4 →
    thK K h - (39/10)*h^2 ≤ (i:ℝ)/M ∧ (i:ℝ)/M ≤ thK K h - (74/100)*h^2

theorem link (P : HP K h T) (hsm : h ≤ 1/100000000) : ∃ CL, 0 ≤ CL ∧ ∀ᶠ M : ℕ in atTop,
    ∀ s : Sol M (thK K h) T, ∃ j0 : ℕ, Link M K h T s j0 CL := by
  have Q := P.pre
  have h0 := P.h0
  have Kh := P.Kh
  obtain ⟨Ce, Ce0, He⟩ := ext_acc P
  obtain ⟨Mb, Hbar⟩ := barrier P
  obtain ⟨Cv, Cv0, HV⟩ := value_err Q
  set θ := thK K h with hθ
  set κ := K*h^2/4 with hκ
  have κ0 : 0 < κ := by rw [hκ]; linarith
  have κ1 : κ ≤ 1 := by rw [hκ]; linarith
  have h2 : 0 < h^2 := pow_pos h0 2
  have h3 : 0 < h^3 := pow_pos h0 3
  have hh2 : h^2 ≤ h/100000000 := by
    have := mul_le_mul_of_nonneg_left hsm h0.le
    rw [pow_two]; linarith
  have hh3 : h^3 ≤ h^2/100000000 := by
    have := mul_le_mul_of_nonneg_left hsm h2.le
    rw [pow_succ]; linarith
  have θ' : 1 - θ = K*h^2 := by rw [hθ]; unfold thK; ring
  have Kb : K*h^2 ≤ 2000000*h^2 := Kh.2.2.2
  have Ka : 1000000*h^2 ≤ K*h^2 := Kh.2.2.1
  have θ1 : θ ≤ 1 := by linarith [Kh.2.1]
  have θ9 : 9/10 ≤ θ := by linarith [Kh.1]
  have T1 : T ≤ 26/100 := by have := P.T1; linarith
  refine ⟨12/κ + 2*Ce, by positivity, ?_⟩
  have Msmall : ∀ᶠ M : ℕ in atTop, 100*(Ce+Cv+1)/h^3 ≤ (M:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [He, sec2 P, Msmall, eventually_ge_atTop (max Mb 8)] with M HE HS Mb' MM s
  have M8 : 8 ≤ M := le_trans (le_max_right _ _) MM
  have MMb : Mb ≤ M := le_trans (le_max_left _ _) MM
  have M0 : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have Mb1 : 100*(Ce+Cv+1) ≤ (M:ℝ)*h^3 := by
    rwa [div_le_iff₀ h3] at Mb'
  have Ceh : Ce/M ≤ h^3/100 := by
    rw [div_le_iff₀ M0]; linarith
  have Cvh : Cv/M ≤ h^3/100 := by
    rw [div_le_iff₀ M0]; linarith
  have Mh : 1/(M:ℝ) ≤ h^3 := by
    rw [div_le_iff₀ M0]; linarith
  have Mh' : 1/(M:ℝ) ≤ h^2/100000000 := Mh.trans hh3
  have Ch : Ce/M ≤ h^2/10000000000 := by
    refine Ceh.trans ?_
    linarith
  set x0 := θ - (K*h^2)/2 with hx0
  have x00 : 0 ≤ x0 := by rw [hx0]; linarith [Kh.1]
  have x01 : x0 ≤ 1 := by rw [hx0]; linarith [Kh.2.1]
  set j0 := ⌊(M:ℝ)*x0⌋₊ + 1 with hj0
  have fl1 : (⌊(M:ℝ)*x0⌋₊:ℝ) ≤ M*x0 := Nat.floor_le (mul_nonneg M0.le x00)
  have fl2 : (M:ℝ)*x0 < ⌊(M:ℝ)*x0⌋₊ + 1 := Nat.lt_floor_add_one _
  have j0r : (j0:ℝ) = ⌊(M:ℝ)*x0⌋₊ + 1 := by rw [hj0]; push_cast; ring
  have big : 100 ≤ (M:ℝ)*h^2 := by
    have := mul_le_mul_of_nonneg_left Mh' M0.le
    rw [mul_one_div_cancel M0.ne'] at this
    linarith
  have MK : 100000000 ≤ (M:ℝ)*(K*h^2) := by
    have := mul_le_mul_of_nonneg_left Ka M0.le
    linarith
  have x02 : (M:ℝ)*x0 = M*θ - (M*(K*h^2))/2 := by rw [hx0]; ring
  have x09 : (M:ℝ)*(8/10) ≤ M*x0 :=
    mul_le_mul_of_nonneg_left (by rw [hx0]; linarith [Kh.1]) M0.le
  have j2 : 2 ≤ j0 := by
    have : (1:ℝ) < j0 := by
      have : (8:ℝ) ≤ M := by exact_mod_cast M8
      linarith
    have : 1 < j0 := by exact_mod_cast this
    omega
  have jM : j0 < M := by
    have : (j0:ℝ) < M := by
      have e : (M:ℝ)*θ = M - M*(K*h^2) := by
        have : θ = 1 - K*h^2 := by linarith
        rw [this]; ring
      linarith
    exact_mod_cast this
  have j01 : j0 - 1 = ⌊(M:ℝ)*x0⌋₊ := by omega
  -- sites left of j0 are in the exterior
  have left : ∀ i < j0, i ≤ M ∧ (i:ℝ)/M ≤ x0 := by
    intro i hi
    refine ⟨by omega, ?_⟩
    rw [div_le_iff₀ M0]
    have : i ≤ ⌊(M:ℝ)*x0⌋₊ := by omega
    have : (i:ℝ) ≤ ⌊(M:ℝ)*x0⌋₊ := by exact_mod_cast this
    linarith
  have acc : ∀ t ∈ Icc (t0h h) T, ∀ i ≤ M, K*h^2/2 ≤ |(i:ℝ)/M - θ| →
      |s.V i t - Vs θ t (i/M)| ≤ Ce/M ∧ |s.W i t - Ws θ t (i/M)| ≤ Ce/M := HE s
  have accL : ∀ t ∈ Icc (t0h h) T, ∀ i < j0,
      |s.V i t - Vs θ t (i/M)| ≤ Ce/M ∧ |s.W i t - Ws θ t (i/M)| ≤ Ce/M := by
    intro t ht i hi
    have l := left i hi
    refine acc t ht i l.1 ?_
    rw [abs_sub_comm]
    refine le_trans ?_ (le_abs_self _)
    have := l.2; rw [hx0] at this; linarith
  have accM : ∀ t ∈ Icc (t0h h) T,
      |s.V M t - Vs θ t 1| ≤ Ce/M ∧ |s.W M t - Ws θ t 1| ≤ Ce/M := by
    intro t ht
    have := acc t ht M le_rfl (by
      rw [div_self M0.ne']
      refine le_trans ?_ (le_abs_self _)
      linarith [Kh.2.1])
    rwa [div_self M0.ne'] at this
  have tfacts : ∀ t ∈ Icc (t0h h) T, 0 ≤ t ∧ t ≤ 26/100 ∧ 1-4*t*θ ≤ 5*h ∧ Par θ t ∧ Par (1-θ) t := by
    intro t ht
    have t0' : 24/100 ≤ t := by have := ht.1; unfold t0h at this; linarith
    have t1 : t ≤ 26/100 := ht.2.trans T1
    have s5 : 1-4*t*θ ≤ 5*h := by
      have a := mul_le_mul_of_nonneg_right ht.1 (show 0 ≤ 4*θ by linarith)
      have e : t0h h * (4*θ) = 1 - 4*h - K*h^2 + 4*h*(K*h^2) := by
        have : θ = 1 - K*h^2 := by linarith
        rw [this]; unfold t0h; ring
      have : 0 ≤ 4*h*(K*h^2) := mul_nonneg (by linarith) Kh.2.1.le
      linarith
    exact ⟨by linarith, t1, s5, ⟨by linarith, θ1, by linarith, by linarith⟩,
      ⟨by linarith [Kh.2.1], by linarith, by linarith, by linarith⟩⟩
  -- the branch left of x0
  have dL : ∀ t ∈ Icc (t0h h) T, ∀ x, 0 ≤ x → x ≤ x0 →
      2*h < dd θ t x ∧ dd θ t x ≤ 1 := by
    intro t ht x hx hxx
    obtain ⟨t00, t1, s5, Pa, _⟩ := tfacts t ht
    have xθ : x ≤ θ := by rw [hx0] at hxx; linarith [Kh.2.1]
    have d0 := dd_nonneg Pa (show -1 < x by linarith)
    refine ⟨?_, (dd_le Pa hx).trans θ1⟩
    by_contra hc
    push Not at hc
    have e := dd_eq Pa (show -1 < x by linarith) xθ
    have up := cF_le (θ := θ) (L := 5*h) (by linarith) t00 t1 d0 s5
    rw [e] at up
    set d := dd θ t x
    have a := mul_le_mul_of_nonneg_right hc (show 0 ≤ 5*h by linarith)
    have b := pow_le_pow_left₀ d0 hc 2
    have c := pow_le_pow_left₀ d0 hc 3
    have c3 : (2*h)^3 = 8*h^3 := by ring
    have c2 : (2*h)^2 = 4*h^2 := by ring
    have c1 : 2*h*(5*h) = 10*h^2 := by ring
    rw [hx0] at hxx
    linarith
  -- the branch at the right end
  have eR : ∀ t ∈ Icc (t0h h) T, (K*h^2)/3 ≤ dd (1-θ) t 0 ∧ dd (1-θ) t 0 ≤ K*h^2 := by
    intro t ht
    obtain ⟨t00, t1, _, _, Pa⟩ := tfacts t ht
    have le : dd (1-θ) t 0 ≤ K*h^2 := by
      rw [← θ']; exact dd_le Pa le_rfl
    refine ⟨?_, le⟩
    by_contra hc
    push Not at hc
    have d0 := dd_nonneg Pa (show (-1:ℝ) < 0 by norm_num)
    have e := dd_eq Pa (show (-1:ℝ) < 0 by norm_num) (by linarith [Kh.2.1])
    have up := cF_le (θ := 1-θ) (L := 1) (by linarith [Kh.2.1]) t00 t1 d0 (by
      have := mul_nonneg (show 0 ≤ 4*t by linarith) Pa.θ0.le
      linarith)
    rw [e, sub_zero] at up
    set d := dd (1-θ) t 0
    have d1 : d ≤ 1/100000 := le.trans (by linarith [Kh.1])
    have b : d^2 ≤ d * (1/100000) := by rw [pow_two]; exact mul_le_mul_of_nonneg_left d1 d0
    have c : d^3 ≤ d^2 := by
      rw [pow_succ]; exact mul_le_of_le_one_right (sq_nonneg _) (by linarith)
    linarith [Kh.2.1]
  have right : ∀ t ∈ Icc (t0h h) T, ∀ x, θ < x → x ≤ 1 →
      |Vs θ t x| ≤ 2*(K*h^2) := by
    intro t ht x hx hx1
    obtain ⟨t00, t1, _, _, Pa⟩ := tfacts t ht
    have p := pf_bounds Pa (x := 1-x) (by linarith)
    have d0 := dd_nonneg Pa (x := 1-x) (by linarith)
    have d1 := dd_le Pa (x := 1-x) (by linarith)
    rw [θ'] at p d0 d1 Pa
    unfold Vs
    rw [if_neg (not_le.2 hx), θ']
    exact abs_le.2 ⟨by linarith [p.1], by linarith [p.2]⟩
  have vR : ∀ t ∈ Icc (t0h h) T, |s.V M t| ≤ 5000000*h^2 := by
    intro t ht
    have a := (accM t ht).1
    have b := right t ht 1 (by linarith [Kh.2.1]) le_rfl
    have := abs_add_le (s.V M t - Vs θ t 1) (Vs θ t 1)
    rw [sub_add_cancel] at this
    linarith
  have uR : ∀ t ∈ Icc (t0h h) T, -2 * s.V M t / h ≤ 3/4 := by
    intro t ht
    have := (abs_le.1 (vR t ht)).1
    rw [div_le_iff₀ h0]; linarith
  have vL : ∀ t ∈ Icc (t0h h) T, s.V (j0-1) t ≤ -(3*h) := by
    intro t ht
    have i : j0 - 1 < j0 := by omega
    have l := left _ i
    have d := (dL t ht _ (by positivity) l.2).1
    have a := (abs_le.1 (accL t ht _ i).1).2
    have e : Vs θ t ((j0-1 : ℕ)/M) = -2 * dd θ t ((j0-1 : ℕ)/M) := by
      unfold Vs
      rw [if_pos (l.2.trans (by rw [hx0]; linarith [Kh.2.1]))]
    rw [e] at a
    linarith
  have uL : ∀ t ∈ Icc (t0h h) T, 13/4 ≤ -2 * s.V (j0-1) t / h := by
    intro t ht
    have := vL t ht
    rw [le_div_iff₀ h0]; linarith
  have q0 : ∀ t ∈ Icc (t0h h) T, ∀ j < j0, qz (fun j => s.V j t) (fun j => s.W j t) j = 0 := by
    intro t ht j hj
    have l := left j hj
    obtain ⟨t00, t1, _, Pa, _⟩ := tfacts t ht
    have d := dL t ht _ (by positivity) l.2
    have a := accL t ht j hj
    have xθ : (j:ℝ)/M ≤ θ := l.2.trans (by rw [hx0]; linarith [Kh.2.1])
    have e : Ws θ t ((j:ℝ)/M) - Vs θ t ((j:ℝ)/M) = pf θ t ((j:ℝ)/M) := by
      unfold Vs Ws; rw [if_pos xθ, if_pos xθ]; ring
    have pl : h ≤ pf θ t ((j:ℝ)/M) := by
      unfold pf
      set dv := dd θ t ((j:ℝ)/M)
      have d0 : 0 ≤ dv := by linarith [d.1]
      have den : 0 < 1 + 2*t*dv := by
        have := mul_nonneg (show 0 ≤ 2*t by linarith) d0; linarith
      rw [le_div_iff₀ den]
      have a1 : 2*t*dv ≤ 1 := by
        have := mul_le_mul (show 2*t ≤ 52/100 by linarith) d.2 d0 (by norm_num)
        linarith
      have := mul_le_mul_of_nonneg_left a1 h0.le
      linarith [d.1]
    have v := (abs_le.1 a.1)
    have w := (abs_le.1 a.2)
    unfold qz
    exact pos_of_nonpos (by linarith [v.2, w.1])
  have pM : ∀ t ∈ Icc (t0h h) T, pz (fun j => s.V j t) (fun j => s.W j t) M = 0 := by
    intro t ht
    obtain ⟨t00, t1, _, _, Pa⟩ := tfacts t ht
    have a := accM t ht
    have e1 := (eR t ht).1
    have e2 := (eR t ht).2
    have x1 : ¬ (1:ℝ) ≤ θ := by linarith [Kh.2.1]
    have e : Vs θ t 1 - Ws θ t 1 = pf (1-θ) t 0 := by
      unfold Vs Ws; rw [if_neg x1, if_neg x1, sub_self]; ring
    have pl : K*h^2/4 ≤ pf (1-θ) t 0 := by
      unfold pf
      set dv := dd (1-θ) t 0
      have d0 : 0 ≤ dv := by linarith [Kh.2.1]
      have den : 0 < 1 + 2*t*dv := by
        have := mul_nonneg (show 0 ≤ 2*t by linarith) d0; linarith
      rw [le_div_iff₀ den]
      have a1 : 2*t*dv ≤ 1 := by
        have := mul_le_mul (show 2*t ≤ 52/100 by linarith) (e2.trans (show K*h^2 ≤ 1 by linarith [Kh.1]))
          d0 (by norm_num)
        linarith
      have := mul_le_mul_of_nonneg_left a1 (show 0 ≤ K*h^2/4 by linarith [Kh.2.1])
      linarith
    have v := (abs_le.1 a.1)
    have w := (abs_le.1 a.2)
    unfold pz
    exact pos_of_nonpos (by linarith [v.1, w.2, Kh.2.1])
  have bL : ∀ t ∈ Icc (t0h h) T, ∀ j, 1 ≤ j → j < j0 →
      |s.W (j-1) t - s.W j t| ≤ (12/κ + 2*Ce)/M := by
    intro t ht j j1 hj
    obtain ⟨t00, t1, _, Pa, _⟩ := tfacts t ht
    have l := left j hj
    have l' := left (j-1) (by omega)
    have a := (abs_le.1 (accL t ht j hj).2)
    have a' := (abs_le.1 (accL t ht (j-1) (by omega)).2)
    set x := ((j-1 : ℕ):ℝ)/M with hx
    set y := (j:ℝ)/M with hy
    have x0' : 0 ≤ x := by positivity
    have y0' : 0 ≤ y := by positivity
    have xy : |x - y| = 1/M := by
      have : x - y = -(1/M) := by
        rw [hx, hy, Nat.cast_sub j1]; push_cast; ring
      rw [this, abs_neg, abs_of_nonneg (by positivity)]
    have xθ : x ≤ θ := l'.2.trans (by rw [hx0]; linarith [Kh.2.1])
    have yθ : y ≤ θ := l.2.trans (by rw [hx0]; linarith [Kh.2.1])
    have xk : x < θ - κ := by
      refine lt_of_le_of_lt l'.2 ?_
      rw [hx0, hκ]; linarith [Kh.2.1]
    have yk : y < θ - κ := by
      refine lt_of_le_of_lt l.2 ?_
      rw [hx0, hκ]; linarith [Kh.2.1]
    have reg := ext_reg θ κ (26/100) Pa.θ0 θ1 κ0 κ1 (by norm_num) (t := t) ⟨t00, t1⟩
    have dy0 := dd_nonneg Pa (show -1 < y by linarith)
    have dx0 := dd_nonneg Pa (show -1 < x by linarith)
    have lip := dd_lip Pa (x := x) (y := y) (m := κ/2) (by linarith) (by linarith) xθ (by linarith) yθ
      (reg.slope x (by linarith) xk _ dy0)
    rw [xy] at lip
    have pfl : |pf θ t x - pf θ t y| ≤ 4 * |dd θ t x - dd θ t y| := by
      unfold pf
      set d := dd θ t x
      set e := dd θ t y
      have D : 1 ≤ 1+2*t*d := by
        have := mul_nonneg (show 0 ≤ 2*t by linarith) dx0; linarith
      have E : 1 ≤ 1+2*t*e := by
        have := mul_nonneg (show 0 ≤ 2*t by linarith) dy0; linarith
      have DE : 1 ≤ (1+2*t*d)*(1+2*t*e) := one_le_mul_of_one_le_of_one_le D E
      have eq : 4*d/(1+2*t*d) - 4*e/(1+2*t*e) = 4*(d-e)/((1+2*t*d)*(1+2*t*e)) := by
        rw [div_sub_div _ _ (by positivity) (by positivity)]; congr 1; ring
      rw [eq, abs_div, abs_of_nonneg (show 0 ≤ (1+2*t*d)*(1+2*t*e) by positivity), abs_mul,
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
      exact div_le_self (by positivity) DE
    have ew : Ws θ t x - Ws θ t y = -2*(dd θ t x - dd θ t y) + (pf θ t x - pf θ t y) := by
      unfold Ws; rw [if_pos xθ, if_pos yθ]; ring
    have wl : |Ws θ t x - Ws θ t y| ≤ 6 * |dd θ t x - dd θ t y| := by
      rw [ew]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, show |(-2:ℝ)| = 2 by norm_num]
      linarith
    have wl' : |Ws θ t x - Ws θ t y| ≤ (12/κ)/M := by
      refine wl.trans ((mul_le_mul_of_nonneg_left lip (by norm_num : (0:ℝ) ≤ 6)).trans (le_of_eq ?_))
      field_simp
      ring
    have w := abs_le.1 wl'
    have e : (12/κ + 2*Ce)/M = (12/κ)/M + 2*(Ce/M) := by ring
    rw [e]
    exact abs_le.2 ⟨by linarith [w.1, a.2, a'.1], by linarith [w.2, a.1, a'.2]⟩
  refine ⟨j0, ⟨?_, uL, uR, q0, pM, bL, ?_⟩⟩
  swap
  · -- level counts at t0
    intro i hi hiM u1 u2
    have tm : t0h h ∈ Icc (t0h h) T := left_mem_Icc.2 P.tT
    obtain ⟨t00, t1, s5, Pa, _⟩ := tfacts _ tm
    set x := (i:ℝ)/M with hx
    have x00' : 0 ≤ x := by positivity
    have x1 : x ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hiM) M0.le
    have err : Cv/M ≤ h/100 := by
      refine Cvh.trans ?_
      linarith
    have a := abs_le.1 ((HV M M8 T P.tT s (t0h h) (right_mem_Icc.2 Q.t00) i hiM).1)
    have ev : vs M θ (t0h h) i = Vs θ (t0h h) x := rfl
    rw [ev] at a
    rw [lt_div_iff₀ h0] at u1
    rw [div_lt_iff₀ h0] at u2
    have xθ : x ≤ θ := by
      by_contra hc
      push Not at hc
      have b := abs_le.1 (right _ tm x hc x1)
      linarith [a.1, b.1]
    have e : Vs θ (t0h h) x = -2 * dd θ (t0h h) x := by
      unfold Vs; rw [if_pos xθ]
    rw [e] at a
    have E := dd_eq Pa (show -1 < x by linarith) xθ
    have d0 := dd_nonneg Pa (show -1 < x by linarith)
    set d := dd θ (t0h h) x
    have dlo : (18/100)*h ≤ d := by linarith [a.1, a.2]
    have dhi : d ≤ (82/100)*h := by linarith [a.1, a.2]
    set t := t0h h with htt
    have tl : 1/4 - 1/100000000 ≤ t := by rw [htt]; unfold t0h; linarith
    have tu : t ≤ 1/4 := by rw [htt]; unfold t0h; linarith
    have L : 1-4*t*θ = 4*h + K*h^2 - 4*h*(K*h^2) := by
      have : θ = 1 - K*h^2 := by linarith
      rw [this, htt]; unfold t0h; ring
    have L1 : 4*h ≤ 1-4*t*θ := by
      have := mul_nonneg Kh.2.1.le (show 0 ≤ 1-4*h by linarith)
      linarith
    have L2 : 1-4*t*θ ≤ (402/100)*h := by
      have := mul_nonneg h0.le Kh.2.1.le
      linarith
    have tθ1 : t^2*θ ≤ 1/16 := by
      have a1 := pow_le_pow_left₀ t00 tu 2
      have a2 := mul_le_of_le_one_right (sq_nonneg t) θ1
      linarith
    have tθ2 : 624/10000 ≤ t^2*θ := by
      have a1 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/4 - 1/100000000) tl 2
      have a2 := mul_le_mul a1 (show 1 - 1/100000 ≤ θ by linarith [Kh.1]) (by norm_num) (sq_nonneg t)
      refine le_trans ?_ a2
      norm_num
    have c1 : 749/1000 ≤ 4*t-4*t^2*θ := by linarith
    have c2 : 4*t-4*t^2*θ ≤ 751/1000 := by linarith
    have low : (74/100)*h^2 ≤ cF θ t d := by
      rw [cF_expand]
      have a1 := mul_le_mul dlo L1 (by linarith : 0 ≤ 4*h) d0
      have a2 := mul_le_mul (pow_le_pow_left₀ (by linarith : 0 ≤ (18/100)*h) dlo 2) c1
        (by norm_num) (sq_nonneg d)
      have a3 : 0 ≤ 4*t^2*d^3 := mul_nonneg (by positivity) (pow_nonneg d0 3)
      have e1 : (18/100)*h*(4*h) = (72/100)*h^2 := by ring
      have e2 : ((18/100)*h)^2*(749/1000) = (242676/10000000)*h^2 := by ring
      linarith
    have up : cF θ t d ≤ (39/10)*h^2 := by
      rw [cF_expand]
      have a1 := mul_le_mul dhi L2 (by linarith : 0 ≤ 1-4*t*θ) (by linarith : 0 ≤ (82/100)*h)
      have a2 := mul_le_mul (pow_le_pow_left₀ d0 dhi 2) c2 (by linarith : 0 ≤ 4*t-4*t^2*θ) (sq_nonneg _)
      have a3 : 4*t^2*d^3 ≤ (1/4)*(h^3) := by
        have b1 : 4*t^2 ≤ 1/4 := by
          have := pow_le_pow_left₀ t00 tu 2
          linarith
        have b2 := pow_le_pow_left₀ d0 (show d ≤ h by linarith) 3
        exact mul_le_mul b1 b2 (pow_nonneg d0 3) (by norm_num)
      have e1 : (82/100)*h*((402/100)*h) = (32964/10000)*h^2 := by ring
      have e2 : ((82/100)*h)^2*(751/1000) = (5049724/10000000)*h^2 := by ring
      linarith
    rw [E] at low up
    exact ⟨by linarith, by linarith⟩
  · intro t ht
    obtain ⟨t00, t1, _, Pa, Pa'⟩ := tfacts t ht
    obtain ⟨j1, n, jn, j12, j1ge, j1le, As, Al, B, S⟩ := HS s (1/100000000000) (by norm_num) (by norm_num)
    have j1j : j1 ≤ j0 - 1 := by
      have a : (M:ℝ)*(θ - K*h^2) = M*θ - M*(K*h^2) := by ring
      have : (j1:ℝ) < j0 := by linarith
      have : j1 < j0 := by exact_mod_cast this
      omega
    refine ⟨fun i => if i < M then s.V (i+1) t - s.V i t else 0, fun i => s.W (i-1) t - s.W i t,
      fun i => As (i-j1) t, fun i => Al (i-j1) t, fun i => B (i-j1) t, ?_⟩
    have mem : ∀ i ∈ Finset.Ico (j0-1) (M+1), i - j1 < n ∧ j1 + (i - j1) = i := by
      intro i hi
      rw [Finset.mem_Ico] at hi
      omega
    have mono : ∀ g : ℕ → ℝ, (∀ k < n, 0 ≤ g k) →
        ∑ i ∈ Finset.Ico (j0-1) (M+1), g (i-j1) ≤ ∑ k ∈ range n, g k := fun g g0 =>
      reindex j1j g (range n) (fun k hk => g0 k (Finset.mem_range.1 hk))
        (fun i hi hiM => Finset.mem_range.2 (by omega))
    refine
      { h0 := h0, h1 := hsm, κ0 := by linarith, κ1 := by linarith, j2 := j2, jM := jM,
        jx := ?_, Mh := Mh, ha := fun i => rfl, hb := fun i => rfl,
        As0 := fun i hi => (S.pos t ht _ (mem i hi).1).1,
        Al0 := fun i hi => (S.pos t ht _ (mem i hi).1).2.1,
        B0 := fun i hi => (S.pos t ht _ (mem i hi).1).2.2,
        mass := ?_, small := ?_, comp := fun i hi => S.comp t ht _ (mem i hi).1,
        diff := ?_, lem1 := ?_, bnd := ?_, vM := ?_, SM := ?_ }
    · rw [θ']
      have : (M:ℝ)*(θ - (K*h^2)/2) = M*x0 := by rw [hx0]
      linarith
    · exact (mono (fun k => As k t + Al k t) fun k hk =>
        add_nonneg (S.pos t ht k hk).1 (S.pos t ht k hk).2.1).trans (S.mass t ht)
    · exact (mono (fun k => As k t) fun k hk => (S.pos t ht k hk).1).trans (S.small t ht)
    · exact (mono (fun k => |As k t + Al k t - B k t|) fun k _ => abs_nonneg _).trans (S.diff t ht)
    · refine le_trans ?_ (S.lem1 t ht)
      set g : ℕ → ℝ := fun k =>
        |ga (fun j => s.V j t) (j1+k) * (if j1+k < M then 1 else 0) - (As k t + Al k t)|
          + |gb (fun j => s.W j t) (j1+k-1) - B k t| with hg
      have e : ∀ i ∈ Finset.Ico (j0-1) (M+1),
          |(if i < M then s.V (i+1) t - s.V i t else 0) - (As (i-j1) t + Al (i-j1) t)|
            + |(s.W (i-1) t - s.W i t) - B (i-j1) t| = g (i-j1) := by
        intro i hi
        have m := (mem i hi).2
        rw [Finset.mem_Ico] at hi
        simp only [hg, m, ga, gb]
        rw [show i-1+1 = i by omega]
        congr 3
        split_ifs <;> ring
      rw [sum_congr rfl e]
      refine reindex j1j g _ (fun k _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) ?_
      intro i hi hiM
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      rw [show j1 + (i-j1) = i by omega, θ', le_div_iff₀ M0]
      have : (⌊(M:ℝ)*x0⌋₊:ℝ) ≤ i := by exact_mod_cast (show ⌊(M:ℝ)*x0⌋₊ ≤ i by omega)
      have e2 : (θ - 3*(K*h^2)/4) * M = M*x0 - (M*(K*h^2))/4 := by rw [hx0]; ring
      linarith
    · intro i hi hiM
      have D : Dx θ h ((i:ℝ)/M) ≤ (1025*h)^2 := by
        unfold Dx
        have : (⌊(M:ℝ)*x0⌋₊:ℝ) ≤ i := by exact_mod_cast (show ⌊(M:ℝ)*x0⌋₊ ≤ i by omega)
        have low : x0 - 1/M ≤ (i:ℝ)/M := by
          rw [le_div_iff₀ M0]
          have e : (x0 - 1/(M:ℝ)) * M = M*x0 - 1 := by
            field_simp
          linarith
        have : max (θ - (i:ℝ)/M) 0 ≤ (K*h^2)/2 + 1/M :=
          max_le (by rw [hx0] at low; linarith) (add_nonneg (by linarith [Kh.2.1]) (by positivity))
        nlinarith
      have := (rate_bar P s ht (Hbar M MMb s t ht) hiM (by norm_num : (0:ℝ) ≤ 1025) D).1
      exact this.trans (by linarith)
    · exact (le_abs_self _).trans (vR t ht)
    · have a := accM t ht
      have x1 : ¬ (1:ℝ) ≤ θ := by linarith [Kh.2.1]
      set e := dd (1-θ) t 0 with he
      have e1 := (eR t ht).1
      have e2 := (eR t ht).2
      have e0 : 0 ≤ e := by linarith [Kh.2.1]
      have den : 0 < 1+2*t*e := by
        have := mul_nonneg (show 0 ≤ 2*t by linarith) e0; linarith
      have sum : Vs θ t 1 + Ws θ t 1 = -(8*t*e^2/(1+2*t*e)) := by
        unfold Vs Ws; rw [if_neg x1, if_neg x1, sub_self]
        unfold pf
        rw [← he]
        field_simp
        ring
      have small : 8*t*e^2/(1+2*t*e) ≤ h^2 := by
        have a1 : 8*t*e^2/(1+2*t*e) ≤ 8*t*e^2 :=
          div_le_self (mul_nonneg (by linarith) (sq_nonneg _)) (by
            have := mul_nonneg (show 0 ≤ 2*t by linarith) e0; linarith)
        have a2 : e^2 ≤ (2000000*h^2)^2 := pow_le_pow_left₀ e0 (by linarith) 2
        have a3 : 8*t*e^2 ≤ 3*e^2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        have a4 : h^4 ≤ h^2/10000000000000000 := by
          have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0.le hsm 2) h2.le
          have e4 : h^4 = h^2*h^2 := by ring
          rw [e4]; norm_num at this ⊢; linarith
        have e5 : (2000000*h^2)^2 = 4000000000000*h^4 := by ring
        linarith
      have nn : 0 ≤ 8*t*e^2/(1+2*t*e) := div_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) den.le
      have v := abs_le.1 a.1
      have w := abs_le.1 a.2
      exact abs_le.2 ⟨by linarith [v.1, w.1], by linarith [v.2, w.2]⟩

end Lin

/-! ### Part 18 -/
set_option linter.all false
set_option maxHeartbeats 1000000

namespace Lin

open Set Real Finset Filter
open scoped Topology

variable {K h T : ℝ}

/-! ## The entropy step and the lower bound for S(T) -/

noncomputable def Gent (M j0 : ℕ) (h : ℝ) (V : ℕ → ℝ) : ℝ :=
  Fent M j0 h (11/4) V - Fent M j0 h (3/4) V

lemma Gent_eq (M j0 : ℕ) (h : ℝ) (V : ℕ → ℝ) : Gent M j0 h V
    = 1/((M:ℝ)*h^2) * ∑ i ∈ Finset.Ico j0 (M+1), (eta (11/4) (-2 * V i / h) - eta (3/4) (-2 * V i / h)) := by
  unfold Gent Fent
  rw [sum_sub_distrib]; ring

lemma Gent_nonpos (M j0 : ℕ) (h : ℝ) (V : ℕ → ℝ) : Gent M j0 h V ≤ 0 := by
  rw [Gent_eq]
  refine mul_nonpos_of_nonneg_of_nonpos (div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))) ?_
  refine sum_nonpos fun i _ => ?_
  have := eta_order (-2 * V i / h); linarith

/-- at time t0 -/
lemma Gent_low {M j0 : ℕ} {h θ : ℝ} (V : ℕ → ℝ) (h0 : 0 < h) (M0 : 0 < M) (Mh : 1/(M:ℝ) ≤ h^3)
    (hs : h ≤ 1/100) (θh : (39/10)*h^2 ≤ θ)
    (cnt : ∀ i, j0 ≤ i → i ≤ M → 3/4 < -2 * V i / h → -2 * V i / h < 13/4 →
      θ - (39/10)*h^2 ≤ (i:ℝ)/M ∧ (i:ℝ)/M ≤ θ - (74/100)*h^2) :
    -(32/10) ≤ Gent M j0 h V := by
  have Mr : (0:ℝ) < M := by exact_mod_cast M0
  have h2 : 0 < h^2 := pow_pos h0 2
  set D : ℕ → ℝ := fun i => eta (11/4) (-2 * V i / h) - eta (3/4) (-2 * V i / h) with hD
  set lo := (M:ℝ)*(θ - (39/10)*h^2) with hlo
  set hi := (M:ℝ)*(θ - (74/100)*h^2) with hhi
  set F := (Finset.Ico j0 (M+1)).filter (fun i => 3/4 < -2 * V i / h ∧ -2 * V i / h < 13/4) with hF
  have outside : ∀ i ∈ Finset.Ico j0 (M+1), i ∉ F → D i = 0 := by
    intro i hi' n
    rw [hF, Finset.mem_filter, not_and] at n
    have n' := n hi'
    simp only [hD]
    rcases le_or_gt (-2 * V i / h) (3/4) with c | c
    · rw [eta_low c, eta_low (by linarith : -2 * V i / h ≤ 11/4), sub_self]
    · have c' : 13/4 ≤ -2 * V i / h := by
        by_contra hc
        exact n' ⟨c, not_le.1 hc⟩
      rw [eta_high (by linarith : (11/4:ℝ) + 1/2 ≤ -2 * V i / h),
        eta_high (by linarith : (3/4:ℝ) + 1/2 ≤ -2 * V i / h), sub_self]
  have low : -(F.card : ℝ) ≤ ∑ i ∈ Finset.Ico j0 (M+1), D i := by
    rw [← sum_subset (filter_subset _ _ : F ⊆ _) outside]
    have : ∑ i ∈ F, (-1:ℝ) ≤ ∑ i ∈ F, D i := by
      refine sum_le_sum fun i _ => ?_
      have a := (eta_bounds (11/4) (-2 * V i / h)).1
      have b := (eta_bounds (3/4) (-2 * V i / h)).2
      simp only [hD]; linarith
    refine le_trans (le_of_eq ?_) this
    rw [sum_const, nsmul_eq_mul]; ring
  have card : (F.card : ℝ) ≤ hi - lo + 1 := by
    have lo0 : 0 ≤ lo := mul_nonneg Mr.le (by linarith)
    have lh : lo ≤ hi := mul_le_mul_of_nonneg_left (by linarith) Mr.le
    have sub : F ⊆ Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊ := by
      intro i hi'
      rw [hF, Finset.mem_filter, Finset.mem_Ico] at hi'
      have c := cnt i hi'.1.1 (by omega) hi'.2.1 hi'.2.2
      rw [le_div_iff₀ Mr, div_le_iff₀ Mr] at c
      rw [Finset.mem_Icc]
      refine ⟨Nat.ceil_le.2 ?_, Nat.le_floor ?_⟩
      · rw [hlo]; linarith [c.1]
      · rw [hhi]; linarith [c.2]
    have le := Finset.card_le_card sub
    rw [Nat.card_Icc] at le
    have f := Nat.floor_le (lo0.trans lh)
    have c := Nat.le_ceil lo
    rcases le_total (⌊hi⌋₊ + 1) ⌈lo⌉₊ with x | x
    · rw [Nat.sub_eq_zero_of_le x] at le
      have : F.card = 0 := by omega
      rw [this]; push_cast; linarith
    · have : (F.card : ℝ) ≤ ((⌊hi⌋₊ + 1 - ⌈lo⌉₊ : ℕ) : ℝ) := by exact_mod_cast le
      rw [Nat.cast_sub x] at this
      push_cast at this
      linarith
  have Mh2 : 1 ≤ (M:ℝ)*h^2 * (1/100) := by
    have a := mul_le_mul_of_nonneg_left Mh Mr.le
    rw [mul_one_div_cancel Mr.ne'] at a
    have b := mul_le_mul_of_nonneg_left hs (mul_nonneg Mr.le h2.le)
    have e : (M:ℝ)*h^3 = M*h^2*h := by ring
    linarith
  have w : hi - lo = (316/100) * ((M:ℝ)*h^2) := by rw [hhi, hlo]; ring
  have tot : -((32/10) * ((M:ℝ)*h^2)) ≤ ∑ i ∈ Finset.Ico j0 (M+1), D i := by
    have : 0 ≤ (M:ℝ)*h^2 := mul_nonneg Mr.le h2.le
    linarith
  rw [Gent_eq]
  have pos : 0 < (M:ℝ)*h^2 := mul_pos Mr h2
  rw [one_div_mul_eq_div, le_div_iff₀ pos]
  linarith

/-- derivative of G and the bound by the dissipation -/
lemma Gent_deriv {M j0 : ℕ} {T : ℝ} {θ : ℝ} (s : Sol M θ T) {t0 t CL : ℝ} {a b As Al B : ℕ → ℝ}
    (S : Snap h θ M j0 (fun j => s.V j t) (fun j => s.W j t) a b As Al B)
    (t00 : 0 ≤ t0) (ht : t ∈ Icc t0 T)
    (uL : 13/4 ≤ -2 * s.V (j0-1) t / h) (uR : -2 * s.V M t / h ≤ 3/4) :
    ∃ G', HasDerivWithinAt (fun r => Gent M j0 h (fun i => s.V i r)) G' (Icc t0 T) t ∧
      2/h - 16000000000000 - 1126400/h^3 * (∑ j ∈ Finset.Ico j0 (M+1), (a (j-1))^2) ≤ G' := by
  have h0 := S.h0
  have j2 := S.j2
  have jM := S.jM
  have M0 : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  set v : ℕ → ℝ := fun j => s.V j t with hv
  set w : ℕ → ℝ := fun j => s.W j t with hw
  set ε : ℕ → ℝ := fun i => FV M v w i - (M:ℝ) * ((v i)^2 - (v (i-1))^2) with hε
  have hV : ∀ i ∈ Finset.Ico j0 (M+1), HasDerivWithinAt (s.V i)
      ((M:ℝ) * ((s.V i t)^2 - (s.V (i-1) t)^2) + ε i) (Icc t0 T) t := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    refine (s.deriv_on (a := t0) (b := T) t00 le_rfl (by omega) ht).1.congr_deriv ?_
    simp only [hε, hv, hw]; ring
  have hu : ∀ i, j0 - 1 ≤ i → i ≤ M → |-2 * s.V i t / h| ≤ 8800 := by
    intro i hi hiM
    have := S.bnd i hi hiM
    rw [abs_div, abs_of_pos h0, div_le_iff₀ h0, abs_mul, show |(-2:ℝ)| = 2 by norm_num]
    linarith
  obtain ⟨F1, d1, e1⟩ := Fent_deriv (j0 := j0) (M := M) (by omega) jM.le (h := h) (B := 8800)
    (a := 11/4) (b := t0) (c := T) h0 (by norm_num) s.V ε t hV hu (by linarith) (by linarith)
  obtain ⟨F2, d2, e2⟩ := Fent_deriv (j0 := j0) (M := M) (by omega) jM.le (h := h) (B := 8800)
    (a := 3/4) (b := t0) (c := T) h0 (by norm_num) s.V ε t hV hu (by linarith) uR
  refine ⟨F1 - F2, d1.sub d2, ?_⟩
  have h30 : 0 < h^3 := pow_pos h0 3
  have dis : ∑ i ∈ Finset.Ico j0 (M+1), (s.V i t - s.V (i-1) t)^2
      = ∑ j ∈ Finset.Ico j0 (M+1), (a (j-1))^2 := by
    refine sum_congr rfl fun i hi => ?_
    rw [Finset.mem_Ico] at hi
    rw [S.ha, if_pos (by omega : i-1 < M), show i-1+1 = i by omega]
  have err : 8/((M:ℝ)*h^3) * ∑ i ∈ Finset.Ico j0 (M+1), |ε i| ≤ 8000000000000 := by
    have := S.defect
    refine (mul_le_mul_of_nonneg_left this (div_nonneg (by norm_num) (mul_pos M0 h30).le)).trans
      (le_of_eq ?_)
    have h1 : h ≠ 0 := h0.ne'
    have h2 : (M:ℝ) ≠ 0 := M0.ne'
    field_simp
    ring
  rw [dis] at e1 e2
  set D := ∑ j ∈ Finset.Ico j0 (M+1), (a (j-1))^2
  have x1 := (abs_le.1 e1).1
  have x2 := (abs_le.1 e2).2
  have k1 : 64*8800/h^3 * D = 563200/h^3 * D := by ring
  have k2 : 1126400/h^3 * D = 2 * (563200/h^3 * D) := by ring
  have k3 : ((11/4:ℝ) + 1/4)/h - ((3/4:ℝ)+1/4)/h = 2/h := by ring
  linarith

end Lin

/-! ### Part 19 -/
set_option linter.all false
set_option maxHeartbeats 1000000

namespace Lin

open Set Real Finset Filter
open scoped Topology

variable {K h T : ℝ}

/-- the lower bound for the sum at the final time -/
theorem lower (P : HP K h T) (hsm : h ≤ 1/10^36) : ∀ᶠ M : ℕ in atTop, ∀ s : Sol M (thK K h) T,
    4*thK K h - 2 + (1/10^18)*h^4 ≤ Ssum s T / (M+1) := by
  have h0 := P.h0
  have h8 : h ≤ 1/100000000 := hsm.trans (by norm_num)
  have h4 : 0 < h^4 := pow_pos h0 4
  have h3 : 0 < h^3 := pow_pos h0 3
  obtain ⟨CL, CL0, HL⟩ := link P h8
  have St := S_t0 P ((4/10^19)*h^4) (mul_pos (by norm_num) h4)
  have Msmall : ∀ᶠ M : ℕ in atTop, (CL^2+1)/h^5 ≤ (M:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [HL, St, Msmall, eventually_ge_atTop 8] with M HL HS Mb M8 s
  have M0 : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have h5 : 0 < h^5 := pow_pos h0 5
  have CLM : CL^2/M ≤ h^5 := by
    rw [div_le_iff₀ h5] at Mb
    rw [div_le_iff₀ M0]; linarith
  have Mh : 1/(M:ℝ) ≤ h^3 := by
    have e : h^5 = h^3*h^2 := by ring
    have h21 : h^2 ≤ 1 := by
      have := pow_le_pow_left₀ h0.le (h8.trans (by norm_num : (1:ℝ)/100000000 ≤ 1)) 2
      simpa using this
    have a : (M:ℝ)*h^5 ≤ M*h^3 := by
      rw [e]; exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right h3.le h21) M0.le
    rw [div_le_iff₀ h5] at Mb
    rw [div_le_iff₀ M0]
    linarith [sq_nonneg CL]
  obtain ⟨j0, L⟩ := HL s
  have t00 : 0 ≤ (t0h h) := P.pre.t00
  have t0T : (t0h h) ≤ T := P.tT
  have len : 2*h ≤ T - (t0h h) := by
    have := P.T0; unfold t0h; linarith
  have tm : (t0h h) ∈ Icc (t0h h) T := left_mem_Icc.2 t0T
  have tM : T ∈ Icc (t0h h) T := right_mem_Icc.2 t0T
  obtain ⟨a0, b0, As0, Al0, B0, S0⟩ := L.snap (t0h h) tm
  have j2 := S0.j2
  have jM := S0.jM
  set c1 : ℝ := (1/100000000000)/2252800 with hc1
  have c10 : 0 < c1 := by rw [hc1]; norm_num
  set D : ℝ := (8/10^18)*h^3 with hD
  set G : ℝ → ℝ := fun r => Gent M j0 h (fun i => s.V i r) with hG
  have der : ∀ t ∈ Icc (t0h h) T, ∃ S' G', HasDerivWithinAt (Ssum s) S' (Icc (t0h h) T) t ∧
      HasDerivWithinAt G G' (Icc (t0h h) T) t ∧ D ≤ S'/M + c1*h^4*G' := by
    intro t ht
    obtain ⟨a, b, As, Al, B, S⟩ := L.snap t ht
    have q0 := L.q0 t ht
    have dS := Ssum_deriv s (a := (t0h h)) (b := T) t00 le_rfl ht (q0 0 (by omega)) (L.pM t ht)
    obtain ⟨G', dG, lG⟩ := Gent_deriv (CL := CL) s S t00 ht (L.uL t ht) (L.uR t ht)
    refine ⟨_, G', dS, dG, ?_⟩
    have inner := S.production
    have left : -(CL^2/2) ≤ ∑ j ∈ Finset.Ico 1 j0,
        Sterm M (fun j => s.V j t) (fun j => s.W j t) j := by
      have one : ∀ j ∈ Finset.Ico 1 j0, -(CL^2/(2*M))
          ≤ Sterm M (fun j => s.V j t) (fun j => s.W j t) j := by
        intro j hj
        rw [Finset.mem_Ico] at hj
        have bl := L.bL t ht j hj.1 hj.2
        have jMr : (j:ℝ) ≤ M := by exact_mod_cast (show j ≤ M by omega)
        unfold Sterm
        rw [q0 j hj.2, q0 (j-1) (by omega)]
        have e : gb (fun j => s.W j t) (j-1) = s.W (j-1) t - s.W j t := by
          unfold gb; rw [show j-1+1 = j by omega]
        rw [e]
        have sq : (s.W (j-1) t - s.W j t)^2 ≤ (CL/M)^2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) bl 2
        have m := mul_le_mul jMr sq (sq_nonneg _) M0.le
        have e2 : (M:ℝ)*(CL/M)^2 = CL^2/M := by field_simp
        have e3 : CL^2/(2*M) = (CL^2/M)/2 := by ring
        have nn : 0 ≤ (j:ℝ) * (ga (fun j => s.V j t) (j-1))^2 :=
          mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
        linarith
      refine le_trans ?_ (sum_le_sum one)
      rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
      have c : ((j0-1 : ℕ):ℝ) ≤ M := by exact_mod_cast (show j0-1 ≤ M by omega)
      have nn : 0 ≤ CL^2/(2*M) := div_nonneg (sq_nonneg _) (by linarith)
      have m := mul_le_mul_of_nonneg_right c nn
      have e : (M:ℝ)*(CL^2/(2*M)) = CL^2/2 := by field_simp
      linarith
    have split := sum_Ico_consecutive (fun j => Sterm M (fun j => s.V j t) (fun j => s.W j t) j)
      (show 1 ≤ j0 by omega) (show j0 ≤ M+1 by omega)
    rw [← split]
    set Dis := ∑ j ∈ Finset.Ico j0 (M+1), (a (j-1))^2 with hDis
    set L1 := ∑ j ∈ Finset.Ico 1 j0, Sterm M (fun j => s.V j t) (fun j => s.W j t) j
    set L2 := ∑ j ∈ Finset.Ico j0 (M+1), Sterm M (fun j => s.V j t) (fun j => s.W j t) j
    have q1 : (1/100000000000)*h/2*Dis - 6000*(1/100000000000)^2*h^3 - 5000000000000000*h^4
        ≤ L2/M := by
      rw [le_div_iff₀ M0, mul_comm]; exact inner
    have q2 : -(h^5) ≤ L1/M := by
      rw [le_div_iff₀ M0]
      have e : CL^2/M * M = CL^2 := by field_simp
      have := mul_le_mul_of_nonneg_right CLM M0.le
      linarith [sq_nonneg CL]
    have q3 : c1*h^4*(2/h - 16000000000000 - 1126400/h^3 * Dis) ≤ c1*h^4*G' :=
      mul_le_mul_of_nonneg_left lG (mul_nonneg c10.le h4.le)
    have q4 : c1*h^4*(2/h - 16000000000000 - 1126400/h^3 * Dis)
        = 2*c1*h^3 - 16000000000000*c1*h^4 - (1/100000000000)*h/2*Dis := by
      have hne : h ≠ 0 := h0.ne'
      rw [hc1]; field_simp; ring
    have p4 : h^4 ≤ h^3/10^36 := by
      have := mul_le_mul_of_nonneg_left hsm h3.le
      rw [pow_succ]; linarith
    have p5 : h^5 ≤ h^4 := by
      have := mul_le_mul_of_nonneg_left (hsm.trans (by norm_num : (1:ℝ)/10^36 ≤ 1)) h4.le
      rw [pow_succ]; linarith
    rw [add_div, hD]
    rw [q4] at q3
    have n1 : 2*c1 = (1/100000000000)/1126400 := by rw [hc1]; ring
    have n2 : 16000000000000*c1 ≤ 1 := by rw [hc1]; norm_num
    have n3 := mul_le_mul_of_nonneg_right n2 h4.le
    rw [n1] at q3
    linarith
  -- monotonicity
  set Φ : ℝ → ℝ := fun t => Ssum s t / M + c1*h^4*G t - D*t with hΦ
  have mono : Φ (t0h h) ≤ Φ T := by
    choose! S' G' dS dG low using der
    have := le_of_deriv_nonpos (a := (t0h h)) (b := T) (g := fun t => -(Φ t))
      (g' := fun t => -(S' t / M + c1*h^4*G' t - D)) (fun t ht => by
        have d := (((dS t ht).div_const (M:ℝ)).add ((dG t ht).const_mul (c1*h^4))).sub
          ((hasDerivWithinAt_id t (Icc (t0h h) T)).const_mul D)
        rw [mul_one] at d
        exact d.neg) (fun t ht => by
        have := low t ht; linarith) T tM
    linarith
  have G1 : G T ≤ 0 := Gent_nonpos M j0 h _
  have G0 : -(32/10) ≤ G (t0h h) := by
    refine Gent_low (θ := thK K h) _ h0 (by omega) Mh (h8.trans (by norm_num)) ?_ L.count
    have Kh := P.Kh
    have : 9/10 ≤ (thK K h) := by unfold thK; linarith [Kh.1]
    have := pow_le_pow_left₀ h0.le (h8.trans (by norm_num : (1:ℝ)/100000000 ≤ 1/10)) 2
    linarith
  have gain : (17/10^19)*h^4 ≤ Ssum s T / M - Ssum s (t0h h) / M := by
    have e : D*T - D*(t0h h) = D*(T-(t0h h)) := by ring
    have a := mul_le_mul_of_nonneg_left len (show 0 ≤ D by rw [hD]; exact mul_nonneg (by norm_num) h3.le)
    have b : c1*h^4*(G T - G (t0h h)) ≤ c1*h^4*(32/10) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg c10.le h4.le)
    have e2 : D*(2*h) = (16/10^18)*h^4 := by rw [hD]; ring
    have n : c1*(32/10) ≤ 143/10^19 := by rw [hc1]; norm_num
    have n' := mul_le_mul_of_nonneg_right n h4.le
    have e3 : c1*h^4*(32/10) = c1*(32/10)*h^4 := by ring
    have e4 : c1*h^4*(G T - G (t0h h)) = c1*h^4*G T - c1*h^4*G (t0h h) := by ring
    simp only [hΦ] at mono
    linarith
  have S0' := HS s
  have N0 : (0:ℝ) < (M:ℝ)+1 := by positivity
  rw [le_div_iff₀ N0] at S0' ⊢
  have g : (17/10^19)*h^4*M ≤ Ssum s T - Ssum s (t0h h) := by
    rw [div_sub_div_same, le_div_iff₀ M0] at gain
    exact gain
  have M8r : (8:ℝ) ≤ M := by exact_mod_cast M8
  have m : h^4*8 ≤ h^4*M := mul_le_mul_of_nonneg_left M8r h4.le
  linarith

end Lin

/-! ### Part 20 -/
set_option linter.all false
set_option maxHeartbeats 1000000

namespace Lin

open Set Real Finset Filter MeasureTheory intervalIntegral
open scoped NNReal Topology ContDiff

/-! ## Section 5: the potential problem -/

/-- Admissible controlled paths on [0,T] from n0: n is the integral of its velocity, the
controls a0, a1 are nonnegative and square integrable, n is a share. -/
structure Adm (T n0 : ℝ) (n a0 a1 : ℝ → ℝ) : Prop where
  a0_nonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ a0 t
  a1_nonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ a1 t
  int0 : IntervalIntegrable a0 volume 0 T
  int1 : IntervalIntegrable a1 volume 0 T
  sq0 : IntervalIntegrable (fun t => (a0 t)^2) volume 0 T
  sq1 : IntervalIntegrable (fun t => (a1 t)^2) volume 0 T
  cont : ContinuousOn n (Set.Icc 0 T)
  share : ∀ t ∈ Set.Icc 0 T, 0 ≤ n t ∧ n t ≤ 1
  state : ∀ t ∈ Set.Icc 0 T, n t = n0 + ∫ s in (0:ℝ)..t, ((1 - n s) * a0 s - n s * a1 s)

/-- the potential Phi(n) = 2(1+y) n - 2 n^2, so that Phi' n = 2 f(1-2n) with f m = m + y -/
def Phi (y n : ℝ) : ℝ := 2*(1+y)*n - 2*n^2

/-- the cost of the potential problem -/
noncomputable def potCost (y T : ℝ) (n a0 a1 : ℝ → ℝ) : ℝ :=
  (∫ t in (0:ℝ)..T, (n t * (a1 t)^2 + (1 - n t) * (a0 t)^2)/2) + Phi y (n T)

/-- the costs of all admissible paths from n0 -/
def costs (y T n0 : ℝ) : Set ℝ :=
  {c | ∃ n a0 a1 : ℝ → ℝ, Adm T n0 n a0 a1 ∧ c = potCost y T n a0 a1}

noncomputable def pp (T a t : ℝ) : ℝ := a / (1 + a*(T-t)/2)

lemma pp_den {T a t : ℝ} (ha : 0 ≤ a) (ht : t ∈ Set.Icc 0 T) : 0 < 1 + a*(T-t)/2 := by
  have := mul_nonneg ha (sub_nonneg.2 ht.2)
  linarith

lemma pp_deriv {T a t : ℝ} (ha : 0 ≤ a) (ht : t ∈ Set.Icc 0 T) :
    HasDerivAt (pp T a) ((pp T a t)^2/2) t := by
  have h := pp_den ha ht
  have d : HasDerivAt (fun t => 1 + a*(T-t)/2) (a * (-1)/2) t :=
    ((((hasDerivAt_id t).const_sub T).const_mul a).div_const 2).const_add 1
  have := (hasDerivAt_const t a).div d h.ne'
  refine this.congr_deriv ?_
  unfold pp; field_simp; ring

/-- verification for the terminal cost a n: the running cost is at least
a n0/(1 + a T/2) - a n(T) -/
lemma verif {T n0 : ℝ} (T0 : 0 ≤ T) {n a0 a1 : ℝ → ℝ} (h : Adm T n0 n a0 a1) {a : ℝ} (ha : 0 ≤ a) :
    a / (1 + a*T/2) * n0
      ≤ (∫ t in (0:ℝ)..T, (n t * (a1 t)^2 + (1 - n t) * (a0 t)^2)/2) + a * n T := by
  have uI : Set.uIcc (0:ℝ) T = Set.Icc 0 T := Set.uIcc_of_le T0
  set v : ℝ → ℝ := fun s => (1 - n s) * a0 s - n s * a1 s with hv
  have ncont : ContinuousOn n (Set.uIcc 0 T) := by rw [uI]; exact h.cont
  have vint : IntervalIntegrable v volume 0 T :=
    (h.int0.continuousOn_mul (continuousOn_const.sub ncont)).sub (h.int1.continuousOn_mul ncont)
  set N : ℝ → ℝ := fun t => n0 + ∫ s in (0:ℝ)..t, v s with hN
  have Nn : ∀ t ∈ Set.Icc 0 T, N t = n t := fun t ht => (h.state t ht).symm
  have Nac : AbsolutelyContinuousOnInterval N 0 T := by
    have h1 := vint.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (Set.left_mem_uIcc)
    have h2 : AbsolutelyContinuousOnInterval (fun _ : ℝ => n0) 0 T :=
      (LipschitzWith.const n0).lipschitzOnWith.absolutelyContinuousOnInterval
    exact h2.fun_add h1
  have pC : ContDiffOn ℝ 1 (pp T a) (Set.uIcc 0 T) := by
    rw [uI]
    refine contDiffOn_const.div ?_ (fun t ht => (pp_den ha ht).ne')
    exact contDiffOn_const.add ((contDiffOn_const.mul (contDiffOn_const.sub contDiffOn_id)).div_const 2)
  have pac : AbsolutelyContinuousOnInterval (pp T a) 0 T := by
    obtain ⟨K, hK⟩ := pC.exists_lipschitzOnWith (by norm_num) (by rw [uI]; exact convex_Icc _ _) isCompact_uIcc
    exact hK.absolutelyContinuousOnInterval
  have parts := pac.integral_deriv_mul_eq_sub Nac
  have ae : ∀ᵐ t, t ∈ Set.uIoc 0 T → deriv (pp T a) t * N t + pp T a t * deriv N t
      = (pp T a t)^2/2 * n t + pp T a t * v t := by
    filter_upwards [vint.ae_hasDerivAt_integral] with t ht htm
    have htu : t ∈ Set.uIcc 0 T := Set.uIoc_subset_uIcc htm
    have htI : t ∈ Set.Icc 0 T := by rwa [uI] at htu
    have d1 := (pp_deriv ha htI).deriv
    have d2 := ((ht htu 0 Set.left_mem_uIcc).const_add n0).deriv
    rw [d1, show deriv N t = v t from d2, Nn t htI]
  rw [intervalIntegral.integral_congr_ae ae] at parts
  have pcont : ContinuousOn (pp T a) (Set.uIcc 0 T) := pC.continuousOn
  have i1 : IntervalIntegrable (fun t => (pp T a t)^2/2 * n t + pp T a t * v t) volume 0 T :=
    ((((pcont.pow 2).div_const 2).mul ncont).intervalIntegrable).add (vint.continuousOn_mul pcont)
  have i2 : IntervalIntegrable (fun t => (n t * (a1 t)^2 + (1 - n t) * (a0 t)^2)/2) volume 0 T :=
    ((h.sq1.continuousOn_mul ncont).add (h.sq0.continuousOn_mul (continuousOn_const.sub ncont))).div_const 2
  have nn : 0 ≤ ∫ t in (0:ℝ)..T, ((n t * (a1 t)^2 + (1 - n t) * (a0 t)^2)/2
      + ((pp T a t)^2/2 * n t + pp T a t * v t)) := by
    refine intervalIntegral.integral_nonneg T0 fun t ht => ?_
    have s := h.share t ht
    have p : 0 ≤ pp T a t := div_nonneg ha (pp_den ha ht).le
    have c := h.a0_nonneg t ht
    have e : (n t * (a1 t)^2 + (1 - n t) * (a0 t)^2)/2 + ((pp T a t)^2/2 * n t + pp T a t * v t)
        = n t * (a1 t - pp T a t)^2/2 + (1 - n t) * ((a0 t)^2/2 + pp T a t * a0 t) := by
      simp only [hv]; ring
    rw [e]
    exact add_nonneg (div_nonneg (mul_nonneg s.1 (sq_nonneg _)) (by norm_num))
      (mul_nonneg (by linarith) (add_nonneg (div_nonneg (sq_nonneg _) (by norm_num)) (mul_nonneg p c)))
  rw [intervalIntegral.integral_add i2 i1, parts] at nn
  have pT : pp T a T = a := by unfold pp; simp
  have N0 : N 0 = n0 := by simp [hN]
  have p0 : pp T a 0 = a/(1+a*T/2) := by unfold pp; rw [sub_zero]
  rw [pT, N0, Nn T ⟨T0, le_rfl⟩, p0] at nn
  linarith

/-- the constant path -/
lemma adm_const {T c : ℝ} (c0 : 0 ≤ c) (c1 : c ≤ 1) :
    Adm T c (fun _ => c) (fun _ => 0) (fun _ => 0) :=
  { a0_nonneg := fun _ _ => le_rfl, a1_nonneg := fun _ _ => le_rfl,
    int0 := intervalIntegrable_const, int1 := intervalIntegrable_const,
    sq0 := by simp, sq1 := by simp, cont := continuousOn_const,
    share := fun _ _ => ⟨c0, c1⟩, state := fun _ _ => by simp }

lemma const_cost (y T c : ℝ) : potCost y T (fun _ => c) (fun _ => 0) (fun _ => 0) = Phi y c := by
  unfold potCost; simp

/-- u(0,T) = 0 -/
theorem pot_zero {y T : ℝ} (T0 : 0 ≤ T) (y0 : 0 ≤ y) : IsLeast (costs y T 0) 0 := by
  refine ⟨⟨_, _, _, adm_const le_rfl zero_le_one, ?_⟩, ?_⟩
  · rw [const_cost]; simp [Phi]
  · rintro c ⟨n, a0, a1, h, rfl⟩
    have r : 0 ≤ ∫ t in (0:ℝ)..T, (n t * (a1 t)^2 + (1 - n t) * (a0 t)^2)/2 := by
      refine intervalIntegral.integral_nonneg T0 fun t ht => ?_
      have s := h.share t ht
      exact div_nonneg (add_nonneg (mul_nonneg s.1 (sq_nonneg _))
        (mul_nonneg (by linarith) (sq_nonneg _))) (by norm_num)
    have s := h.share T ⟨T0, le_rfl⟩
    have P : 0 ≤ Phi y (n T) := by
      have e : Phi y (n T) = 2 * n T * (1 + y - n T) := by unfold Phi; ring
      rw [e]; exact mul_nonneg (by linarith) (by linarith)
    unfold potCost; linarith

/-- u(1,T) = 2 y -/
theorem pot_one {K h y T : ℝ} (hK : 1000000 ≤ K) (hK' : K ≤ 2000000) (h0 : 0 < h)
    (hs : h ≤ 1/10000000) (hy : y = 1 - 2*K*h^2) (T0 : 1/4 ≤ T) (T1 : T ≤ 1/4 + 2*h) :
    IsLeast (costs y T 1) (2*y) := by
  have Tp : 0 < T := by linarith
  have h2 : 0 < h^2 := pow_pos h0 2
  have Kh2 : 1000000*h^2 ≤ K*h^2 := mul_le_mul_of_nonneg_right hK h2.le
  have Kh2' : K*h^2 ≤ 2000000*h^2 := mul_le_mul_of_nonneg_right hK' h2.le
  have hh : h^2 ≤ (1/10000000)^2 := pow_le_pow_left₀ h0.le hs 2
  have y1 : y ≤ 1 := by rw [hy]; linarith
  have y9 : 9/10 ≤ y := by rw [hy]; norm_num at hh; linarith
  refine ⟨⟨_, _, _, adm_const zero_le_one le_rfl, ?_⟩, ?_⟩
  · rw [const_cost]; unfold Phi; ring
  rintro c ⟨n, a0, a1, hp, rfl⟩
  have s := hp.share T ⟨Tp.le, le_rfl⟩
  unfold potCost
  set m := n T with hm
  set R := ∫ t in (0:ℝ)..T, (n t * (a1 t)^2 + (1 - n t) * (a0 t)^2)/2 with hR
  have e : Phi y m = 2*y - 2*(1-m)*(y-m) := by unfold Phi; ring
  rw [e]
  suffices 2*(1-m)*(y-m) ≤ R by linarith
  set z := sqrt m with hz
  have z0 : 0 ≤ z := sqrt_nonneg _
  have zz : z^2 = m := sq_sqrt s.1
  have z1 : z ≤ 1 := by
    rw [hz]; exact sqrt_le_one.2 s.2
  have invT : 4 - 32*h ≤ 1/T := by
    rw [le_div_iff₀ Tp]
    rcases le_total (4 - 32*h) 0 with c | c
    · have := mul_nonpos_of_nonpos_of_nonneg c Tp.le; linarith
    · have := mul_le_mul_of_nonneg_left T1 c
      have e : (4 - 32*h) * (1/4 + 2*h) = 1 - 64*h^2 := by ring
      linarith
  rcases z0.lt_or_eq with zp | zq
  · set a := 2*(1-z)/(T*z) with ha
    have a0' : 0 ≤ a := div_nonneg (by linarith) (mul_nonneg Tp.le z0)
    have V := verif Tp.le hp a0'
    have val : a/(1+a*T/2) = a*z := by
      have d : 1 + a*T/2 = 1/z := by rw [ha]; field_simp; ring
      rw [d]; field_simp
    rw [val, mul_one, ← hR, ← hm] at V
    have az : a*z - a*m = 2*(1-z)^2 * (1/T) := by
      rw [← zz, ha]; field_simp
    have key : 0 ≤ (1-z)*(1/T - (1+z)^2) + 2*(K*h^2)*(1+z) := by
      set w := 1-z with hw
      have w0 : 0 ≤ w := by linarith
      have w1 : w ≤ 1 := by linarith
      have ez : z = 1 - w := by linarith
      rw [ez]
      have a1' := mul_le_mul_of_nonneg_left invT w0
      have q : -(86*h^2) ≤ w*(3*w - 32*h) := by
        nlinarith [sq_nonneg (w - 16*h/3)]
      have cube : 0 ≤ w^2 * (1 - w) := mul_nonneg (sq_nonneg _) (by linarith)
      have k := mul_le_mul_of_nonneg_right (show (1000000*h^2) ≤ K*h^2 from Kh2)
        (show 0 ≤ 1 + (1-w) by linarith)
      have k' : 1000000*h^2 ≤ 1000000*h^2 * (1 + (1-w)) :=
        le_mul_of_one_le_right (by positivity) (by linarith)
      nlinarith
    have prod := mul_nonneg (show 0 ≤ 2*(1-z) by linarith) key
    have id : 2*(1-z)^2 * (1/T) - 2*(1-m)*(y-m)
        = 2*(1-z) * ((1-z)*(1/T - (1+z)^2) + 2*(K*h^2)*(1+z)) := by
      rw [← zz, hy]; ring
    linarith
  · have m0 : m = 0 := by rw [← zz, ← zq]; ring
    have a0' : (0:ℝ) ≤ 4/T := div_nonneg (by norm_num) Tp.le
    have V := verif Tp.le hp a0'
    have val : (4/T)/(1+(4/T)*T/2) = (4/3) * (1/T) := by
      field_simp; ring
    rw [val, mul_one, ← hR, ← hm, m0, mul_zero, add_zero] at V
    have T3 : 3 ≤ 1/T := by linarith
    rw [m0]
    linarith

end Lin

/-! ### Part 21 -/
set_option linter.all false
set_option maxHeartbeats 1000000

namespace Lin

open Set Real Finset Filter
open scoped NNReal Topology

/-! ## The N-player game on state vectors -/

/-- x i = true: player i is in state -1. -/
def flip' {N : ℕ} (x : Fin N → Bool) (i : Fin N) : Fin N → Bool := Function.update x i (!x i)

noncomputable def spin (b : Bool) : ℝ := if b then -1 else 1

/-- mean state of the other players -/
noncomputable def mbar {N : ℕ} (x : Fin N → Bool) (i : Fin N) : ℝ :=
  (∑ j ∈ univ.erase i, spin (x j)) / ((N:ℝ) - 1)

/-- terminal cost of player i: - x_i f(mbar_i) -/
noncomputable def term (f : ℝ → ℝ) {N : ℕ} (i : Fin N) (x : Fin N → Bool) : ℝ :=
  -(spin (x i)) * f (mbar x i)

/-- equilibrium rate of player j (tau = time to go) -/
noncomputable def rate {N : ℕ} (v : Fin N → (Fin N → Bool) → ℝ → ℝ) (j : Fin N) (x : Fin N → Bool) (τ : ℝ) : ℝ :=
  max (v j x τ - v j (flip' x j) τ) 0

/-- The Nash system of the N-player game, in time to go tau on [0,T]. -/
structure NashSys (f : ℝ → ℝ) (T : ℝ) (N : ℕ) (v : Fin N → (Fin N → Bool) → ℝ → ℝ) : Prop where
  eq : ∀ i x, ∀ τ ∈ Set.Icc 0 T, HasDerivWithinAt (v i x)
    (-(rate v i x τ)^2/2 + ∑ j ∈ univ.erase i, rate v j x τ * (v i (flip' x j) τ - v i x τ))
    (Set.Icc 0 T) τ
  init : ∀ i x, v i x 0 = term f i x

/-- number of players in -1 -/
def count {N : ℕ} (x : Fin N → Bool) : ℕ := (univ.filter fun j => x j = true).card
/-- number of other players in -1 -/
def oth {N : ℕ} (x : Fin N → Bool) (i : Fin N) : ℕ := ((univ.erase i).filter fun j => x j = true).card

/-- uniqueness for an autonomous system whose clamped form is bounded Lipschitz -/
lemma unique_sys {ι : Type*} [Fintype ι] (F : ℝ → (ι → ℝ) → (ι → ℝ)) (K : ℝ≥0) {T : ℝ}
    (hK : ∀ t, LipschitzWith K (F t)) (u v : ℝ → ι → ℝ)
    (hu : ∀ i, ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt (fun t => u t i) (F t (u t) i) (Set.Icc 0 T) t)
    (hv : ∀ i, ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt (fun t => v t i) (F t (v t) i) (Set.Icc 0 T) t)
    (h0 : u 0 = v 0) : ∀ t ∈ Set.Icc 0 T, u t = v t := by
  have d : ∀ u : ℝ → ι → ℝ, (∀ i, ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun t => u t i) (F t (u t) i) (Set.Icc 0 T) t) →
      ContinuousOn u (Set.Icc 0 T) ∧ ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt u (F t (u t)) (Set.Ici t) t := by
    intro u hu
    have h1 : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt u (F t (u t)) (Set.Icc 0 T) t := fun t ht =>
      hasDerivWithinAt_pi.2 fun i => hu i t ht
    exact ⟨fun t ht => (h1 t ht).continuousWithinAt, fun t ht =>
      (h1 t (Set.Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)⟩
  have := ODE_solution_unique_of_mem_Icc_right (v := F) (s := fun _ => Set.univ) (K := K)
    (a := 0) (b := T) (fun t _ => (hK t).lipschitzOnWith)
    (d u hu).1 (d u hu).2 (fun _ _ => Set.mem_univ _) (d v hv).1 (d v hv).2 (fun _ _ => Set.mem_univ _) h0
  exact fun t ht => this ht

variable {N : ℕ}

lemma oth_le (x : Fin N → Bool) (i : Fin N) : oth x i ≤ N-1 := by
  unfold oth
  refine (card_filter_le _ _).trans (le_of_eq ?_)
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]

lemma oth_flip_self (x : Fin N → Bool) (i : Fin N) : oth (flip' x i) i = oth x i := by
  unfold oth flip'
  congr 1
  refine filter_congr fun j hj => ?_
  rw [Function.update_of_ne (ne_of_mem_erase hj)]

lemma oth_flip {x : Fin N → Bool} {i j : Fin N} (h : j ≠ i) :
    oth (flip' x j) i = if x j then oth x i - 1 else oth x i + 1 := by
  unfold oth flip'
  have hj : j ∈ univ.erase i := mem_erase.2 ⟨h, mem_univ _⟩
  cases hx : x j
  · have e : ((univ.erase i).filter fun k => Function.update x j (!false) k = true)
        = insert j ((univ.erase i).filter fun k => x k = true) := by
      ext k
      by_cases hk : k = j
      · subst hk; simp [h, Function.update_self]
      · simp [hk, Function.update_of_ne hk]
    rw [e, card_insert_of_notMem (by simp [hx])]; simp
  · have e : ((univ.erase i).filter fun k => Function.update x j (!true) k = true)
        = ((univ.erase i).filter fun k => x k = true).erase j := by
      ext k
      by_cases hk : k = j
      · subst hk; simp [Function.update_self]
      · simp [hk, Function.update_of_ne hk]
    rw [e, card_erase_of_mem (by simp [h, hx])]; simp

lemma oth_split (x : Fin N → Bool) (i j : Fin N) (h : j ≠ i) :
    oth x j + (if x j then 1 else 0) = oth x i + (if x i then 1 else 0) := by
  have key : ∀ k : Fin N, oth x k + (if x k then 1 else 0) = count x := by
    intro k
    unfold oth count
    rw [show univ.filter (fun j => x j = true) = (insert k (univ.erase k)).filter (fun j => x j = true) by
      rw [insert_erase (mem_univ k)], filter_insert]
    split
    · rw [card_insert_of_notMem (by simp)]
    · simp
  rw [key, key]

lemma count_oth (x : Fin N → Bool) (i : Fin N) : oth x i + (if x i then 1 else 0) = count x := by
  unfold oth count
  rw [show univ.filter (fun j => x j = true) = (insert i (univ.erase i)).filter (fun j => x j = true) by
    rw [insert_erase (mem_univ i)], filter_insert]
  split
  · rw [card_insert_of_notMem (by simp)]
  · simp

/-- the others of i split into those in -1 and those in +1 -/
lemma sum_others (x : Fin N → Bool) (i : Fin N) (g : Fin N → ℝ) (A B : ℝ)
    (hA : ∀ j, j ≠ i → x j = true → g j = A) (hB : ∀ j, j ≠ i → x j = false → g j = B) :
    ∑ j ∈ univ.erase i, g j = (oth x i : ℝ) * A + (((N-1 : ℕ):ℝ) - oth x i) * B := by
  have h1 := sum_filter_add_sum_filter_not (univ.erase i) (fun j => x j = true) g
  have c1 : ∑ j ∈ (univ.erase i).filter (fun j => x j = true), g j = (oth x i : ℝ) * A := by
    rw [sum_congr rfl (g := fun _ => A) (fun j hj => ?_), sum_const, nsmul_eq_mul]
    · rfl
    rw [mem_filter] at hj
    exact hA j (ne_of_mem_erase hj.1) hj.2
  have c2 : ∑ j ∈ (univ.erase i).filter (fun j => ¬ x j = true), g j
      = (((N-1 : ℕ):ℝ) - oth x i) * B := by
    rw [sum_congr rfl (g := fun _ => B) (fun j hj => ?_), sum_const, nsmul_eq_mul]
    · have h2 := card_filter_add_card_filter_not (s := univ.erase i) (fun j => x j = true)
      rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at h2
      have h3 : ((univ.erase i).filter (fun j => ¬ x j = true)).card = (N-1) - oth x i := by
        unfold oth; omega
      rw [h3, Nat.cast_sub (oth_le x i)]
    rw [mem_filter] at hj
    exact hB j (ne_of_mem_erase hj.1) (by simpa using hj.2)
  rw [← h1, c1, c2]

lemma mbar_eq (hN : 2 ≤ N) (x : Fin N → Bool) (i : Fin N) :
    mbar x i = 1 - 2 * ((oth x i : ℝ) / ((N-1 : ℕ):ℝ)) := by
  unfold mbar
  rw [sum_others x i (fun j => spin (x j)) (-1) 1 (fun j _ h => by simp [spin, h])
    (fun j _ h => by simp [spin, h])]
  have e : ((N-1 : ℕ):ℝ) = (N:ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have : (N:ℝ) - 1 ≠ 0 := by
    have : (2:ℝ) ≤ N := by exact_mod_cast hN
    intro h; linarith
  rw [e]; field_simp; ring

/-- the symmetric solution built from the (V, W) system -/
noncomputable def symv {θ T : ℝ} (p : Sol (N-1) θ T) :
    Fin N → (Fin N → Bool) → ℝ → ℝ :=
  fun i x τ => if x i then p.W (oth x i) τ else p.V (oth x i) τ

lemma rate_symv {θ T : ℝ} (p : Sol (N-1) θ T) (j : Fin N) (x : Fin N → Bool) (τ : ℝ) :
    rate (symv p) j x τ = if x j then max ((p.W (oth x j) τ - p.V (oth x j) τ)) 0 else max (-((p.W (oth x j) τ - p.V (oth x j) τ))) 0 := by
  unfold rate symv
  rw [oth_flip_self]
  have : flip' x j j = !x j := Function.update_self _ _ _
  rw [this]
  cases x j <;> simp [neg_sub]

/-- the symmetric values solve the Nash system of the N-player game -/
lemma symv_nash {θ T y : ℝ} (hy : y = 2*θ - 1) (hN : 2 ≤ N) (p : Sol (N-1) θ T) : NashSys (fun m => m + y) T N (symv p) := by
  constructor
  · intro i x τ hτ
    set k := oth x i with hk
    have hkM : k ≤ N-1 := oth_le x i
    set Zm : ℕ → ℝ := fun n => max (-(p.W n τ - p.V n τ)) 0 with hZm
    set Zp : ℕ → ℝ := fun n => max (p.W n τ - p.V n τ) 0 with hZp
    cases hx : x i
    · have e1 : symv p i x = p.V k := by
        funext t; simp only [symv, hx, Bool.false_eq_true, if_false, ← hk]
      rw [e1]
      refine (p.hV k hkM τ hτ).congr_deriv ?_
      have sum := sum_others x i
        (fun j => rate (symv p) j x τ * (symv p i (flip' x j) τ - symv p i x τ))
        (Zp (k-1) * (p.V (k-1) τ - p.V k τ)) (Zm k * (p.V (k+1) τ - p.V k τ))
        (fun j hj hxj => by
          have o := oth_split x i j hj
          rw [hx, hxj, ← hk] at o
          simp only [if_true, Bool.false_eq_true, if_false, add_zero] at o
          have oj : oth x j = k - 1 := by omega
          have f1 : flip' x j i = false := by rw [flip', Function.update_of_ne hj.symm, hx]
          rw [rate_symv, hxj, oj]
          simp only [if_true, symv, f1, hx, Bool.false_eq_true, if_false, oth_flip hj, hxj, ← hk, hZp])
        (fun j hj hxj => by
          have o := oth_split x i j hj
          rw [hx, hxj, ← hk] at o
          simp only [Bool.false_eq_true, if_false, add_zero] at o
          have f1 : flip' x j i = false := by rw [flip', Function.update_of_ne hj.symm, hx]
          rw [rate_symv, hxj, o]
          simp only [symv, f1, hx, Bool.false_eq_true, if_false, oth_flip hj, hxj, ← hk, hZm])
      have own : rate (symv p) i x τ = max (p.V k τ - p.W k τ) 0 := by
        rw [rate_symv, hx, ← hk]; simp [neg_sub]
      have ex : symv p i x τ = p.V k τ := congrFun e1 τ
      rw [ex] at sum
      rw [sum, own]
      simp only [FV, FW, pos]
      simp only [hZm, hZp, neg_sub]; ring
    · have e1 : symv p i x = p.W k := by
        funext t; simp only [symv, hx, if_true, ← hk]
      rw [e1]
      refine (p.hW k hkM τ hτ).congr_deriv ?_
      have sum := sum_others x i
        (fun j => rate (symv p) j x τ * (symv p i (flip' x j) τ - symv p i x τ))
        (Zp k * (p.W (k-1) τ - p.W k τ)) (Zm (k+1) * (p.W (k+1) τ - p.W k τ))
        (fun j hj hxj => by
          have o := oth_split x i j hj
          rw [hx, hxj, ← hk] at o
          simp only [if_true] at o
          have oj : oth x j = k := by omega
          have f1 : flip' x j i = true := by rw [flip', Function.update_of_ne hj.symm, hx]
          rw [rate_symv, hxj, oj]
          simp only [if_true, symv, f1, hx, oth_flip hj, hxj, ← hk, hZp])
        (fun j hj hxj => by
          have o := oth_split x i j hj
          rw [hx, hxj, ← hk] at o
          simp only [Bool.false_eq_true, if_false, if_true, add_zero] at o
          have f1 : flip' x j i = true := by rw [flip', Function.update_of_ne hj.symm, hx]
          rw [rate_symv, hxj, o]
          simp only [symv, f1, hx, Bool.false_eq_true, if_false, if_true, oth_flip hj, hxj, ← hk, hZm])
      have own : rate (symv p) i x τ = max (p.W k τ - p.V k τ) 0 := by
        rw [rate_symv, hx, ← hk]; simp
      have ex : symv p i x τ = p.W k τ := congrFun e1 τ
      rw [ex] at sum
      rw [sum, own]
      simp only [FV, FW, pos]
      simp only [hZm, hZp, neg_sub]; ring
  · intro i x
    have hk : oth x i ≤ N-1 := oth_le x i
    unfold symv term
    rw [mbar_eq hN]
    cases x i
    · simp only [Bool.false_eq_true, if_false, p.V0 _ hk, spin, hy]; ring
    · simp only [if_true, p.W0 _ hk, spin, hy]; ring

/-- uniqueness of the solution of the Nash system -/
lemma nash_unique {f : ℝ → ℝ} {T : ℝ} {v v' : Fin N → (Fin N → Bool) → ℝ → ℝ}
    (h : NashSys f T N v) (h' : NashSys f T N v') : ∀ i x, ∀ τ ∈ Set.Icc 0 T, v i x τ = v' i x τ := by
  have bnd : ∀ v : Fin N → (Fin N → Bool) → ℝ → ℝ, NashSys f T N v →
      ∃ B, 0 ≤ B ∧ ∀ i x, ∀ τ ∈ Set.Icc 0 T, |v i x τ| ≤ B := by
    intro v h
    have c : ∀ q : Fin N × (Fin N → Bool), ∃ C, ∀ τ ∈ Set.Icc 0 T, ‖v q.1 q.2 τ‖ ≤ C := fun q =>
      isCompact_Icc.exists_bound_of_continuousOn
        (fun τ hτ => (h.eq q.1 q.2 τ hτ).continuousWithinAt)
    choose C hC using c
    refine ⟨∑ q, |C q|, sum_nonneg fun _ _ => abs_nonneg _, fun i x τ hτ => ?_⟩
    rw [← Real.norm_eq_abs]
    refine (hC (i,x) τ hτ).trans ((le_abs_self _).trans ?_)
    exact single_le_sum (f := fun q => |C q|) (fun _ _ => abs_nonneg _) (mem_univ (i,x))
  obtain ⟨B, hB0, hB⟩ := bnd v h
  obtain ⟨B', hB0', hB'⟩ := bnd v' h'
  set b := B + B' with hb
  have hb0 : 0 ≤ b := by rw [hb]; linarith
  set F : (Fin N × (Fin N → Bool) → ℝ) → (Fin N × (Fin N → Bool) → ℝ) := fun y q =>
    -(max (clip b (y (q.1, q.2)) - clip b (y (q.1, flip' q.2 q.1))) 0)^2/2
      + ∑ j ∈ univ.erase q.1, max (clip b (y (j, q.2)) - clip b (y (j, flip' q.2 j))) 0
        * (clip b (y (q.1, flip' q.2 j)) - clip b (y (q.1, q.2))) with hF
  have hBL : ∀ q, BL (fun y => F y q) := by
    intro q
    have c : ∀ j : Fin N × (Fin N → Bool), BL (fun y : Fin N × (Fin N → Bool) → ℝ => clip b (y j)) :=
      fun j => BL.coord j hb0
    exact (((c _).sub (c _)).max0.sq.neg.div 2).add
      (BL.sum _ fun j _ => ((c _).sub (c _)).max0.mul ((c _).sub (c _)))
  obtain ⟨K, C, hK, _⟩ := BL.pi hBL
  have sol : ∀ v : Fin N → (Fin N → Bool) → ℝ → ℝ, NashSys f T N v →
      (∀ i x, ∀ τ ∈ Set.Icc 0 T, |v i x τ| ≤ b) → ∀ q : Fin N × (Fin N → Bool), ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun t => v q.1 q.2 t) (F (fun q => v q.1 q.2 t) q) (Set.Icc 0 T) t := by
    intro v h hv q t ht
    refine (h.eq q.1 q.2 t ht).congr_deriv ?_
    have c : ∀ i x, clip b (v i x t) = v i x t := fun i x => clip_of (hv i x t ht)
    simp only [hF, rate, c]
  have main := unique_sys (fun _ => F) K (fun _ => hK) (fun t q => v q.1 q.2 t) (fun t q => v' q.1 q.2 t)
    (sol v h (fun i x τ hτ => (hB i x τ hτ).trans (by rw [hb]; linarith)))
    (sol v' h' (fun i x τ hτ => (hB' i x τ hτ).trans (by rw [hb]; linarith)))
    (by funext q; rw [h.init, h'.init])
  intro i x τ hτ
  exact congrFun (main τ hτ) (i, x)
end Lin

/-! ### Part 22 -/
set_option linter.all false
set_option maxHeartbeats 1000000

namespace Lin

open Set Real Finset Filter
open scoped Topology

/-- the states used to read off S_N exist: for every player j and k < N there is a state in
which exactly k of the other players are in -1 -/
lemma exists_state {N : ℕ} (j : Fin N) {k : ℕ} (hk : k < N) : ∃ x : Fin N → Bool, oth x j = k := by
  have c : (univ.erase j : Finset (Fin N)).card = N-1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  obtain ⟨S, sub, card⟩ := exists_subset_card_eq (s := univ.erase j) (n := k) (by omega)
  refine ⟨fun l => decide (l ∈ S), ?_⟩
  unfold oth
  have e : (univ.erase j).filter (fun l => decide (l ∈ S) = true) = S := by
    ext l
    simp only [mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨sub h, h⟩⟩
  rw [e, card]

/-- Theorem 1.
Reward f(m) = m + y, y = 1 - 2 K h^2, horizon T = 1/4 + kappa h.
(a) the value of the potential problem is 2y from n = 1 and 0 from n = 0 (both attained);
(b) for all large N the Nash system of the N-player game has a solution, only one, and
S_N(T)/N >= 2y + c h^4, where S_N adds, over k = 0..N-1, the difference between the values of
a player in -1 and in +1 when k of the others are in -1. -/
theorem lin_main : ∃ h0 > (0:ℝ), ∃ c > (0:ℝ), ∀ K κ h : ℝ,
    1000000 ≤ K → K ≤ 2000000 → 1 ≤ κ → κ ≤ 2 → 0 < h → h ≤ h0 →
    ∀ y T : ℝ, y = 1 - 2*K*h^2 → T = 1/4 + κ*h →
      IsLeast (costs y T 1) (2*y) ∧ IsLeast (costs y T 0) 0 ∧
      ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
        (∃ v : Fin N → (Fin N → Bool) → ℝ → ℝ, NashSys (fun m => m + y) T N v) ∧
        (∀ v v' : Fin N → (Fin N → Bool) → ℝ → ℝ,
          NashSys (fun m => m + y) T N v → NashSys (fun m => m + y) T N v' →
          ∀ i x, ∀ τ ∈ Set.Icc 0 T, v i x τ = v' i x τ) ∧
        ∀ v : Fin N → (Fin N → Bool) → ℝ → ℝ, NashSys (fun m => m + y) T N v →
          ∀ (j : Fin N) (x : ℕ → Fin N → Bool), (∀ k < N, oth (x k) j = k) →
            2*y + c*h^4
              ≤ (∑ k ∈ range N, (v j (Function.update (x k) j true) T
                  - v j (Function.update (x k) j false) T)) / N := by
  refine ⟨1/10^36, by norm_num, 1/10^18, by norm_num, ?_⟩
  intro K κ h K0 K1 κ1 κ2 h0 hsm y T hy hT
  have h7 : h ≤ 1/10000000 := hsm.trans (by norm_num)
  have P : HP K h T := by
    refine ⟨K0, K1, h0, h7, ?_, ?_⟩
    · rw [hT]
      have := mul_le_mul_of_nonneg_right κ1 h0.le
      linarith
    · rw [hT]
      have := mul_le_mul_of_nonneg_right κ2 h0.le
      linarith
  have Kh := P.Kh
  have θ0 : 0 ≤ thK K h := by unfold thK; linarith [Kh.1]
  have θ1 : thK K h ≤ 1 := by unfold thK; linarith [Kh.2.1]
  have T0 : 0 ≤ T := by linarith [P.T0]
  have yθ : y = 2*thK K h - 1 := by rw [hy]; unfold thK; ring
  have y0 : 0 ≤ y := by rw [hy]; linarith [Kh.1]
  have T14 : 1/4 ≤ T := by linarith [P.T0]
  refine ⟨pot_one K0 K1 h0 h7 hy T14 P.T1, pot_zero T0 y0, ?_⟩
  obtain ⟨M0, H⟩ := eventually_atTop.1 (lower P hsm)
  refine ⟨M0 + 2, fun N hN => ?_⟩
  have N2 : 2 ≤ N := by omega
  obtain ⟨p, _⟩ : ∃ p : Sol (N-1) (thK K h) T, True := by
    obtain ⟨p⟩ := exists_Sol (N-1) θ0 θ1 T0
    exact ⟨p, trivial⟩
  have sv := symv_nash yθ N2 p
  refine ⟨⟨_, sv⟩, fun v v' a b => nash_unique a b, ?_⟩
  intro v hv j x hx
  have eqv := nash_unique hv sv
  have TT : T ∈ Set.Icc 0 T := ⟨T0, le_rfl⟩
  have term : ∀ k ∈ range N, v j (Function.update (x k) j true) T
      - v j (Function.update (x k) j false) T = p.W k T - p.V k T := by
    intro k hk
    rw [Finset.mem_range] at hk
    have o : ∀ b : Bool, oth (Function.update (x k) j b) j = k := by
      intro b
      have : oth (Function.update (x k) j b) j = oth (x k) j := by
        unfold oth
        congr 1
        refine filter_congr fun l hl => ?_
        rw [Function.update_of_ne (ne_of_mem_erase hl)]
      rw [this]; exact hx k hk
    rw [eqv j _ T TT, eqv j _ T TT]
    unfold symv
    rw [Function.update_self, Function.update_self, o, o]
    simp
  rw [sum_congr rfl term]
  have low := H (N-1) (by omega) p
  unfold Ssum at low
  have e : N-1+1 = N := by omega
  have e' : ((N-1 : ℕ):ℝ) + 1 = N := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [e, e'] at low
  rw [show 2*y = 4*thK K h - 2 by rw [yθ]; ring]
  exact low

end Lin

/-! ### Part 23 -/
set_option linter.all false
set_option maxHeartbeats 1000000

namespace Lin

open Set Real Finset Filter
open scoped Topology

/-! ## Theorem 2: the open set of parameters -/

/-- every (y,T) of Omega is of the form used in Theorem 1 -/
lemma reparam {y T h0 : ℝ} (h00 : 0 < h0) (h01 : h0 ≤ 1) (y1 : 0 < 1 - y) (yη : 1 - y ≤ h0^2)
    (lo : 1/2000 ≤ (T - 1/4)/sqrt (1-y)) (hi : (T - 1/4)/sqrt (1-y) ≤ sqrt 2/1000) :
    ∃ K κ h : ℝ, 1000000 ≤ K ∧ K ≤ 2000000 ∧ 1 ≤ κ ∧ κ ≤ 2 ∧ 0 < h ∧ h ≤ h0 ∧
      y = 1 - 2*K*h^2 ∧ T = 1/4 + κ*h ∧ (1-y)^2 ≤ 16000000000000 * h^4 := by
  set r := sqrt (1-y) with hr
  have r0 : 0 < r := sqrt_pos.2 y1
  have rr : r^2 = 1-y := sq_sqrt y1.le
  set ρ := (T - 1/4)/r with hρ
  have ρ0 : 0 < ρ := lt_of_lt_of_le (by norm_num) lo
  have s2 : sqrt 2^2 = 2 := sq_sqrt (by norm_num)
  have s20 : 0 ≤ sqrt 2 := sqrt_nonneg _
  have s2l : 14/10 ≤ sqrt 2 := by
    by_contra hc
    push Not at hc
    have := pow_lt_pow_left₀ hc s20 two_ne_zero
    rw [s2] at this; norm_num at this
  have s2u : sqrt 2 ≤ 2 := by
    by_contra hc
    push Not at hc
    have := pow_lt_pow_left₀ hc (by norm_num) two_ne_zero
    rw [s2] at this; norm_num at this
  set σ := max (1000 * sqrt 2) (1/ρ) with hσ
  have σlo : 1000 * sqrt 2 ≤ σ := le_max_left _ _
  have σ0 : 0 < σ := lt_of_lt_of_le (by linarith) σlo
  have σhi : σ ≤ 2000 := by
    refine max_le (by linarith) ?_
    rw [div_le_iff₀ ρ0]; linarith
  have κ1 : 1 ≤ ρ*σ := by
    have := mul_le_mul_of_nonneg_left (le_max_right (1000 * sqrt 2) (1/ρ)) ρ0.le
    rwa [mul_one_div_cancel ρ0.ne', ← hσ] at this
  have κ2 : ρ*σ ≤ 2 := by
    rw [hσ, mul_max_of_nonneg _ _ ρ0.le, mul_one_div_cancel ρ0.ne']
    refine max_le ?_ (by norm_num)
    have := mul_le_mul_of_nonneg_right hi (show 0 ≤ 1000 * sqrt 2 by positivity)
    have e : sqrt 2/1000 * (1000 * sqrt 2) = sqrt 2^2 := by ring
    rw [e, s2] at this
    exact this
  refine ⟨σ^2/2, ρ*σ, r/σ, ?_, ?_, κ1, κ2, div_pos r0 σ0, ?_, ?_, ?_, ?_⟩
  · have := pow_le_pow_left₀ (show 0 ≤ 1000 * sqrt 2 by positivity) σlo 2
    rw [mul_pow, s2] at this
    linarith
  · have := pow_le_pow_left₀ σ0.le σhi 2
    linarith
  · have rh : r ≤ h0 := by
      have := sqrt_le_sqrt yη
      rwa [sqrt_sq h00.le] at this
    rw [div_le_iff₀ σ0]
    have : 1 ≤ σ := le_trans (by linarith) σlo
    have := mul_le_mul_of_nonneg_left this h00.le
    linarith
  · have e : 2*(σ^2/2)*(r/σ)^2 = r^2 := by field_simp
    rw [e, rr]; ring
  · have e : ρ*σ*(r/σ) = ρ*r := by field_simp
    have e2 : ρ*r = T - 1/4 := by rw [hρ]; field_simp
    rw [e, e2]; ring
  · rw [← rr]
    have p := pow_le_pow_left₀ σ0.le σhi 4
    have e : (r/σ)^4 = r^4/σ^4 := div_pow _ _ _
    rw [e, ← pow_mul, show 2*2 = 4 by norm_num, ← mul_div_assoc, le_div_iff₀ (pow_pos σ0 4)]
    have := mul_le_mul_of_nonneg_left p (pow_nonneg r0.le 4)
    norm_num at this
    linarith

/-- swapping the two states turns the game with reward m + y into the game with reward m - y -/
lemma nash_swap {y T : ℝ} {N : ℕ} {v : Fin N → (Fin N → Bool) → ℝ → ℝ}
    (h : NashSys (fun m => m + y) T N v) :
    NashSys (fun m => m - y) T N (fun i x τ => v i (fun l => !x l) τ) := by
  have fl : ∀ (x : Fin N → Bool) (j : Fin N),
      (fun l => !(flip' x j) l) = flip' (fun l => !x l) j := by
    intro x j
    funext l
    unfold flip'
    by_cases hl : l = j
    · subst hl; simp
    · simp [Function.update_of_ne hl]
  constructor
  · intro i x τ hτ
    refine (h.eq i (fun l => !x l) τ hτ).congr_deriv ?_
    unfold rate
    simp only [fl]
  · intro i x
    rw [h.init]
    unfold term
    have s : ∀ b : Bool, spin (!b) = -spin b := fun b => by cases b <;> simp [spin]
    have m : mbar (fun l => !x l) i = -mbar x i := by
      unfold mbar
      simp only [s, sum_neg_distrib, neg_div]
    rw [s, m]; ring

/-- Theorem 2, both signs of the reward. -/
theorem lin_open : ∃ η0 > (0:ℝ), ∃ c > (0:ℝ), ∀ y T : ℝ, 0 < 1 - y → 1 - y ≤ η0 →
    1/2000 ≤ (T - 1/4)/sqrt (1-y) → (T - 1/4)/sqrt (1-y) ≤ sqrt 2/1000 →
    IsLeast (costs y T 1) (2*y) ∧ IsLeast (costs y T 0) 0 ∧
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      ((∃ v : Fin N → (Fin N → Bool) → ℝ → ℝ, NashSys (fun m => m + y) T N v) ∧
        (∀ v v' : Fin N → (Fin N → Bool) → ℝ → ℝ,
          NashSys (fun m => m + y) T N v → NashSys (fun m => m + y) T N v' →
          ∀ i x, ∀ τ ∈ Set.Icc 0 T, v i x τ = v' i x τ) ∧
        ∀ v : Fin N → (Fin N → Bool) → ℝ → ℝ, NashSys (fun m => m + y) T N v →
          ∀ (j : Fin N) (x : ℕ → Fin N → Bool), (∀ k < N, oth (x k) j = k) →
            2*y + c*(1-y)^2
              ≤ (∑ k ∈ range N, (v j (Function.update (x k) j true) T
                  - v j (Function.update (x k) j false) T)) / N) ∧
      ((∃ v : Fin N → (Fin N → Bool) → ℝ → ℝ, NashSys (fun m => m - y) T N v) ∧
        (∀ v v' : Fin N → (Fin N → Bool) → ℝ → ℝ,
          NashSys (fun m => m - y) T N v → NashSys (fun m => m - y) T N v' →
          ∀ i x, ∀ τ ∈ Set.Icc 0 T, v i x τ = v' i x τ) ∧
        ∀ v : Fin N → (Fin N → Bool) → ℝ → ℝ, NashSys (fun m => m - y) T N v →
          ∀ (j : Fin N) (x : ℕ → Fin N → Bool), (∀ k < N, oth (x k) j = k) →
            (∑ k ∈ range N, (v j (Function.update (x k) j true) T
                  - v j (Function.update (x k) j false) T)) / N + 2*y
              ≤ -(c*(1-y)^2)) := by
  obtain ⟨h0, h00, c, c0, H⟩ := lin_main
  set h1 := min h0 1 with hh1
  have h10 : 0 < h1 := lt_min h00 one_pos
  refine ⟨h1^2, pow_pos h10 2, c/16000000000000, div_pos c0 (by norm_num), ?_⟩
  intro y T y1 yη lo hi
  obtain ⟨K, κ, h, K0, K1, k1, k2, hp, hle, ey, eT, q⟩ := reparam h10 (min_le_right _ _) y1 yη lo hi
  obtain ⟨one, zero, N0, G⟩ := H K κ h K0 K1 k1 k2 hp (hle.trans (min_le_left _ _)) y T ey eT
  have cq : c/16000000000000*(1-y)^2 ≤ c*h^4 := by
    have := mul_le_mul_of_nonneg_left q c0.le
    rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num : (0:ℝ) < 16000000000000)]
    linarith
  refine ⟨one, zero, N0, fun N hN => ?_⟩
  obtain ⟨ex, un, low⟩ := G N hN
  have low' : ∀ v : Fin N → (Fin N → Bool) → ℝ → ℝ, NashSys (fun m => m + y) T N v →
      ∀ (j : Fin N) (x : ℕ → Fin N → Bool), (∀ k < N, oth (x k) j = k) →
        2*y + c/16000000000000*(1-y)^2
          ≤ (∑ k ∈ range N, (v j (Function.update (x k) j true) T
              - v j (Function.update (x k) j false) T)) / N := fun v hv j x hx =>
    le_trans (by linarith) (low v hv j x hx)
  refine ⟨⟨ex, un, low'⟩, ?_, ?_, ?_⟩
  · obtain ⟨v, hv⟩ := ex
    have := nash_swap hv
    exact ⟨_, this⟩
  · intro v v' a b i x τ hτ
    exact nash_unique a b i x τ hτ
  · intro v hv j x hx
    obtain ⟨u, hu⟩ := ex
    have sw := nash_swap hu
    have eqv := nash_unique hv sw
    have T0 : 0 ≤ T := by
      have r0 : 0 < sqrt (1-y) := sqrt_pos.2 y1
      rw [le_div_iff₀ r0] at lo
      linarith
    have TT : T ∈ Set.Icc 0 T := ⟨T0, le_rfl⟩
    -- the states with all signs swapped
    set x' : ℕ → Fin N → Bool := fun k l => !(x (N-1-k)) l with hx'
    have o' : ∀ k < N, oth (x' k) j = k := by
      intro k hk
      have m : N-1-k < N := by omega
      have o := hx (N-1-k) m
      unfold oth at o ⊢
      have s := card_filter_add_card_filter_not (s := univ.erase j)
        (fun l => x (N-1-k) l = true)
      rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, o] at s
      have e : (univ.erase j).filter (fun l => x' k l = true)
          = (univ.erase j).filter (fun l => ¬ x (N-1-k) l = true) :=
        filter_congr fun l _ => by simp [hx']
      rw [e]; omega
    have low2 := low' u hu j x' o'
    have term : ∀ k ∈ range N, v j (Function.update (x k) j true) T
        - v j (Function.update (x k) j false) T
          = -(u j (Function.update (x' (N-1-k)) j true) T
              - u j (Function.update (x' (N-1-k)) j false) T) := by
      intro k hk
      rw [Finset.mem_range] at hk
      have e : ∀ b : Bool, (fun l => !(Function.update (x k) j b) l)
          = Function.update (x' (N-1-k)) j (!b) := by
        intro b
        funext l
        by_cases hl : l = j
        · subst hl; simp
        · rw [Function.update_of_ne hl, Function.update_of_ne hl]
          simp only [hx']
          rw [show N-1-(N-1-k) = k by omega]
      rw [eqv j _ T TT, eqv j _ T TT, e, e]
      simp only [Bool.not_true, Bool.not_false]
      ring
    rw [sum_congr rfl term, sum_neg_distrib,
      sum_range_reflect (fun k => u j (Function.update (x' k) j true) T
        - u j (Function.update (x' k) j false) T) N, neg_div]
    linarith

end Lin

#print axioms Lin.lin_main
#print axioms Lin.lin_open
