import Mathlib

/-!
# Global Pointwise Inequality and Survival Theorem (EHS Endogenous Dividends)

Formalisation of Section 7 of `swarm6/ehs-endogenous/REPORT.md`:

1. Core algebraic lemma: for `u > 0`, `1 - u + u * Real.log u ≥ 0`, with strict
   inequality for `u ≠ 1`.
2. Endpoint bound: for `α > 0`, `x > 0`, and `t` between `1` and `1 / x`,
   `t * (1 - α * x) + α * x ≥ 2 * Real.sqrt α - α`, with strict inequality
   when `α = 1`, `x ≠ 1`, `t ≠ 1` (and also when `α ≠ 1` and `t ≠ 1 / x`,
   or `α * x ^ 2 ≠ 1`).
3. Main pointwise inequality: for finite `K`, `d k ≥ 0` summing to `1`,
   `x k > 0`, `t k` between `1` and `1 / x k`, `z = ∑ k, d k * x k`,
   `Real.log ((∑ k, d k * t k) / (∑ k, d k * t k * x k)) ≥ 1 - z`,
   with strict inequality when some `d k > 0` has `x k ≠ 1` and `t k ≠ 1`.
4. Concave dividend corollary: derive `t k` strictly away from `1` and
   between `1` and `1 / x k` from `D s k` strictly positive, monotone, and
   concave on `[0, 1]`, and deduce `E[log R₀] > 0` on a finite probability
   space `S` for any `b ≠ λ*` with `b k > 0`.
5. Concrete non-vacuous state-dependent example on `Fin 2 × Fin 2`.
-/

namespace EhsGlobal

open Finset BigOperators

/-! ### 1. Core algebraic lemma -/

lemma core_log_ineq {u : ℝ} (hu : 0 < u) : 0 ≤ 1 - u + u * Real.log u := by
  have h1 : Real.log (1 / u) ≤ 1 / u - 1 :=
    Real.log_le_sub_one_of_pos (one_div_pos.mpr hu)
  rw [one_div, Real.log_inv] at h1
  have h2 : u * (-Real.log u) ≤ u * (u⁻¹ - 1) :=
    mul_le_mul_of_nonneg_left h1 hu.le
  rw [mul_sub, mul_inv_cancel₀ hu.ne', mul_one] at h2
  linarith

lemma core_log_ineq_strict {u : ℝ} (hu : 0 < u) (hne : u ≠ 1) :
    0 < 1 - u + u * Real.log u := by
  have hne_inv : 1 / u ≠ 1 := by
    intro h
    apply hne
    have := congr_arg (fun y => y * u) h
    field_simp [hu.ne'] at this
    linarith
  have h1 : Real.log (1 / u) < 1 / u - 1 :=
    Real.log_lt_sub_one_of_pos (one_div_pos.mpr hu) hne_inv
  rw [one_div, Real.log_inv] at h1
  have h2 : u * (-Real.log u) < u * (u⁻¹ - 1) :=
    mul_lt_mul_of_pos_left h1 hu
  rw [mul_sub, mul_inv_cancel₀ hu.ne', mul_one] at h2
  linarith

/-! ### 2. Endpoint bound -/

private lemma endpoint_at_one {α x : ℝ} (hα : 0 < α) :
    2 * Real.sqrt α - α ≤ 1 * (1 - α * x) + α * x := by
  have hsq : 0 ≤ (1 - Real.sqrt α) ^ 2 := sq_nonneg _
  have hmul : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα.le
  nlinarith

private lemma endpoint_at_inv {α x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    2 * Real.sqrt α - α ≤ (1 / x) * (1 - α * x) + α * x := by
  have hsq : 0 ≤ (1 - Real.sqrt α * x) ^ 2 := sq_nonneg _
  have hmul : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα.le
  have h_diff : (1 / x) * (1 - α * x) + α * x - (2 * Real.sqrt α - α) =
      (1 - Real.sqrt α * x) ^ 2 / x := by
    field_simp [hx.ne']
    nlinarith
  linarith [div_nonneg hsq hx.le]

lemma endpoint_bound {α x t : ℝ} (hα : 0 < α) (hx : 0 < x)
    (ht_lo : min 1 (1 / x) ≤ t) (ht_hi : t ≤ max 1 (1 / x)) :
    2 * Real.sqrt α - α ≤ t * (1 - α * x) + α * x := by
  have h1 : 2 * Real.sqrt α - α ≤ 1 * (1 - α * x) + α * x := endpoint_at_one hα
  have h2 : 2 * Real.sqrt α - α ≤ (1 / x) * (1 - α * x) + α * x := endpoint_at_inv hα hx
  by_cases hslope : 0 ≤ 1 - α * x
  · have ht1 : min 1 (1 / x) * (1 - α * x) + α * x ≤ t * (1 - α * x) + α * x := by
      nlinarith
    rcases min_choice 1 (1 / x) with hm | hm
    · rw [hm] at ht1; linarith
    · rw [hm] at ht1; linarith
  · push Not at hslope
    have ht2 : max 1 (1 / x) * (1 - α * x) + α * x ≤ t * (1 - α * x) + α * x := by
      nlinarith
    rcases max_choice 1 (1 / x) with hm | hm
    · rw [hm] at ht2; linarith
    · rw [hm] at ht2; linarith

lemma endpoint_bound_strict_of_alpha_eq_one {x t : ℝ} (hx : 0 < x) (hx_ne : x ≠ 1)
    (ht_lo : min 1 (1 / x) ≤ t) (ht_hi : t ≤ max 1 (1 / x)) (ht_ne : t ≠ 1) :
    1 < t * (1 - 1 * x) + 1 * x := by
  rcases lt_or_gt_of_ne hx_ne with hlt | hgt
  · have hinv : 1 < 1 / x := (one_lt_div hx).mpr hlt
    have hmin : min 1 (1 / x) = 1 := min_eq_left hinv.le
    rw [hmin] at ht_lo
    have ht_gt : 1 < t := lt_of_le_of_ne ht_lo ht_ne.symm
    nlinarith
  · have hinv : 1 / x < 1 := (div_lt_one hx).mpr hgt
    have hmax : max 1 (1 / x) = 1 := max_eq_left hinv.le
    rw [hmax] at ht_hi
    have ht_lt : t < 1 := lt_of_le_of_ne ht_hi ht_ne
    nlinarith

lemma endpoint_bound_strict_of_alpha_ne_one {α x t : ℝ} (hα : 0 < α) (hα_ne : α ≠ 1)
    (hx : 0 < x) (hax_ne : α * x ^ 2 ≠ 1)
    (ht_lo : min 1 (1 / x) ≤ t) (ht_hi : t ≤ max 1 (1 / x)) :
    2 * Real.sqrt α - α < t * (1 - α * x) + α * x := by
  have h1 : 2 * Real.sqrt α - α < 1 * (1 - α * x) + α * x := by
    have hsqrt_ne : 1 - Real.sqrt α ≠ 0 := by
      intro h
      apply hα_ne
      have : Real.sqrt α = 1 := by linarith
      calc α = Real.sqrt α ^ 2 := (Real.sq_sqrt hα.le).symm
        _ = 1 ^ 2 := by rw [this]
        _ = 1 := one_pow 2
    have hsq : 0 < (1 - Real.sqrt α) ^ 2 := sq_pos_of_ne_zero hsqrt_ne
    have hmul : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα.le
    nlinarith
  have h2 : 2 * Real.sqrt α - α < (1 / x) * (1 - α * x) + α * x := by
    have hne : 1 - Real.sqrt α * x ≠ 0 := by
      intro h
      apply hax_ne
      have hmul : Real.sqrt α * x = 1 := by linarith
      calc α * x ^ 2 = (Real.sqrt α * x) ^ 2 := by rw [mul_pow, Real.sq_sqrt hα.le]
        _ = 1 ^ 2 := by rw [hmul]
        _ = 1 := one_pow 2
    have hsq : 0 < (1 - Real.sqrt α * x) ^ 2 := sq_pos_of_ne_zero hne
    have hmul : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα.le
    have h_diff : (1 / x) * (1 - α * x) + α * x - (2 * Real.sqrt α - α) =
        (1 - Real.sqrt α * x) ^ 2 / x := by
      field_simp [hx.ne']
      nlinarith
    linarith [div_pos hsq hx]
  by_cases hslope : 0 ≤ 1 - α * x
  · have ht1 : min 1 (1 / x) * (1 - α * x) + α * x ≤ t * (1 - α * x) + α * x := by
      nlinarith
    rcases min_choice 1 (1 / x) with hm | hm
    · rw [hm] at ht1; linarith
    · rw [hm] at ht1; linarith
  · push Not at hslope
    have ht2 : max 1 (1 / x) * (1 - α * x) + α * x ≤ t * (1 - α * x) + α * x := by
      nlinarith
    rcases max_choice 1 (1 / x) with hm | hm
    · rw [hm] at ht2; linarith
    · rw [hm] at ht2; linarith

/-! ### 3. Main pointwise inequality -/

private lemma sum_weighted_pos {ι : Type*} [Fintype ι] {d w : ι → ℝ}
    (hd_nonneg : ∀ k, 0 ≤ d k) (hd_sum : ∑ k, d k = 1) (hw_pos : ∀ k, 0 < w k) :
    0 < ∑ k, d k * w k := by
  have hex : ∃ k, 0 < d k := by
    by_contra h
    push Not at h
    have hz : ∑ k, d k = 0 := sum_eq_zero (fun k _ => le_antisymm (h k) (hd_nonneg k))
    linarith
  obtain ⟨k₀, hk₀⟩ := hex
  exact sum_pos' (fun k _ => mul_nonneg (hd_nonneg k) (hw_pos k).le)
    ⟨k₀, mem_univ k₀, mul_pos hk₀ (hw_pos k₀)⟩

private lemma aux_exp_identity (z : ℝ) :
    let α := Real.exp (1 - z)
    let u := Real.sqrt α
    2 * Real.sqrt α - α - α * z = 2 * u * (1 - u + u * Real.log u) := by
  intro α u
  have hα_pos : 0 < α := Real.exp_pos (1 - z)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr hα_pos
  have hu_sq : u ^ 2 = α := Real.sq_sqrt hα_pos.le
  have hlog_α : Real.log α = 1 - z := Real.log_exp (1 - z)
  have hlog_u : Real.log u = (1 - z) / 2 := by
    rw [Real.log_sqrt hα_pos.le, hlog_α]
  rw [hlog_u]
  change 2 * u - α - α * z = 2 * u * (1 - u + u * ((1 - z) / 2))
  rw [← hu_sq]
  ring

lemma pointwise_ineq {ι : Type*} [Fintype ι] {d x t : ι → ℝ}
    (hd_nonneg : ∀ k, 0 ≤ d k) (hd_sum : ∑ k, d k = 1)
    (hx_pos : ∀ k, 0 < x k)
    (ht_lo : ∀ k, min 1 (1 / x k) ≤ t k)
    (ht_hi : ∀ k, t k ≤ max 1 (1 / x k)) :
    1 - ∑ k, d k * x k ≤ Real.log ((∑ k, d k * t k) / (∑ k, d k * t k * x k)) := by
  set z : ℝ := ∑ k, d k * x k
  set α : ℝ := Real.exp (1 - z)
  set u : ℝ := Real.sqrt α
  have hα_pos : 0 < α := Real.exp_pos (1 - z)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr hα_pos
  have ht_pos : ∀ k, 0 < t k := fun k =>
    lt_of_lt_of_le (lt_min one_pos (one_div_pos.mpr (hx_pos k))) (ht_lo k)
  have hden_pos : 0 < ∑ k, d k * t k * x k := by
    have := sum_weighted_pos hd_nonneg hd_sum (fun k => mul_pos (ht_pos k) (hx_pos k))
    convert this using 2 with k
    ring
  have hsum_le : ∑ k, d k * (2 * Real.sqrt α - α) ≤
      ∑ k, d k * (t k * (1 - α * x k) + α * x k) := by
    refine sum_le_sum fun k _ => ?_
    exact mul_le_mul_of_nonneg_left
      (endpoint_bound hα_pos (hx_pos k) (ht_lo k) (ht_hi k)) (hd_nonneg k)
  have hlhs : ∑ k, d k * (2 * Real.sqrt α - α) = 2 * Real.sqrt α - α := by
    rw [← sum_mul, hd_sum, one_mul]
  have hrhs : ∑ k, d k * (t k * (1 - α * x k) + α * x k) =
      (∑ k, d k * t k) - α * (∑ k, d k * t k * x k) + α * z := by
    calc ∑ k, d k * (t k * (1 - α * x k) + α * x k)
        = ∑ k, (d k * t k - α * (d k * t k * x k) + α * (d k * x k)) := by
            refine sum_congr rfl fun k _ => ?_; ring
      _ = (∑ k, d k * t k) - α * (∑ k, d k * t k * x k) + α * z := by
            rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum]
  rw [hlhs, hrhs] at hsum_le
  have hcore : 0 ≤ 2 * u * (1 - u + u * Real.log u) :=
    mul_nonneg (by positivity) (core_log_ineq hu_pos)
  have hid : 2 * Real.sqrt α - α - α * z = 2 * u * (1 - u + u * Real.log u) :=
    aux_exp_identity z
  have hdiff_nonneg : 0 ≤ (∑ k, d k * t k) - α * (∑ k, d k * t k * x k) := by
    linarith
  have hratio : α ≤ (∑ k, d k * t k) / (∑ k, d k * t k * x k) :=
    (le_div_iff₀ hden_pos).mpr (by linarith)
  calc 1 - z = Real.log α := (Real.log_exp (1 - z)).symm
    _ ≤ Real.log ((∑ k, d k * t k) / (∑ k, d k * t k * x k)) :=
        Real.log_le_log hα_pos hratio

lemma pointwise_ineq_strict {ι : Type*} [Fintype ι] {d x t : ι → ℝ}
    (hd_nonneg : ∀ k, 0 ≤ d k) (hd_sum : ∑ k, d k = 1)
    (hx_pos : ∀ k, 0 < x k)
    (ht_lo : ∀ k, min 1 (1 / x k) ≤ t k)
    (ht_hi : ∀ k, t k ≤ max 1 (1 / x k))
    (hstrict : ∃ k, 0 < d k ∧ x k ≠ 1 ∧ t k ≠ 1) :
    1 - ∑ k, d k * x k < Real.log ((∑ k, d k * t k) / (∑ k, d k * t k * x k)) := by
  set z : ℝ := ∑ k, d k * x k
  set α : ℝ := Real.exp (1 - z)
  set u : ℝ := Real.sqrt α
  have hα_pos : 0 < α := Real.exp_pos (1 - z)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr hα_pos
  have ht_pos : ∀ k, 0 < t k := fun k =>
    lt_of_lt_of_le (lt_min one_pos (one_div_pos.mpr (hx_pos k))) (ht_lo k)
  have hden_pos : 0 < ∑ k, d k * t k * x k := by
    have := sum_weighted_pos hd_nonneg hd_sum (fun k => mul_pos (ht_pos k) (hx_pos k))
    convert this using 2 with k
    ring
  have hdiff_pos : 0 < (∑ k, d k * t k) - α * (∑ k, d k * t k * x k) := by
    by_cases hz : z = 1
    · have hα1 : α = 1 := by simp [α, hz]
      obtain ⟨k₀, hd₀, hx₀, ht₀⟩ := hstrict
      have hsum_lt : ∑ k, d k * 1 < ∑ k, d k * (t k * (1 - 1 * x k) + 1 * x k) := by
        refine sum_lt_sum (fun k _ => ?_) ⟨k₀, mem_univ k₀, ?_⟩
        · have he := endpoint_bound one_pos (hx_pos k) (ht_lo k) (ht_hi k)
          rw [Real.sqrt_one] at he
          have : 1 ≤ t k * (1 - 1 * x k) + 1 * x k := by linarith
          exact mul_le_mul_of_nonneg_left this (hd_nonneg k)
        · exact mul_lt_mul_of_pos_left
            (endpoint_bound_strict_of_alpha_eq_one (hx_pos k₀) hx₀ (ht_lo k₀) (ht_hi k₀) ht₀) hd₀
      have hlhs : ∑ k, d k * 1 = 1 := by rw [← sum_mul, hd_sum, one_mul]
      have hrhs : ∑ k, d k * (t k * (1 - 1 * x k) + 1 * x k) =
          (∑ k, d k * t k) - 1 * (∑ k, d k * t k * x k) + 1 * z := by
        calc ∑ k, d k * (t k * (1 - 1 * x k) + 1 * x k)
            = ∑ k, (d k * t k - 1 * (d k * t k * x k) + 1 * (d k * x k)) := by
                refine sum_congr rfl fun k _ => ?_; ring
          _ = (∑ k, d k * t k) - 1 * (∑ k, d k * t k * x k) + 1 * z := by
                rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum]
      rw [hlhs, hrhs, hz] at hsum_lt
      rw [hα1]
      linarith
    · have hu_ne : u ≠ 1 := by
        intro hu1
        apply hz
        have hα1 : α = 1 := by
          calc α = u ^ 2 := (Real.sq_sqrt hα_pos.le).symm
            _ = 1 ^ 2 := by rw [hu1]
            _ = 1 := one_pow 2
        have : Real.log α = 0 := by rw [hα1, Real.log_one]
        rw [show Real.log α = 1 - z from Real.log_exp (1 - z)] at this
        linarith
      have hsum_le : ∑ k, d k * (2 * Real.sqrt α - α) ≤
          ∑ k, d k * (t k * (1 - α * x k) + α * x k) := by
        refine sum_le_sum fun k _ => ?_
        exact mul_le_mul_of_nonneg_left
          (endpoint_bound hα_pos (hx_pos k) (ht_lo k) (ht_hi k)) (hd_nonneg k)
      have hlhs : ∑ k, d k * (2 * Real.sqrt α - α) = 2 * Real.sqrt α - α := by
        rw [← sum_mul, hd_sum, one_mul]
      have hrhs : ∑ k, d k * (t k * (1 - α * x k) + α * x k) =
          (∑ k, d k * t k) - α * (∑ k, d k * t k * x k) + α * z := by
        calc ∑ k, d k * (t k * (1 - α * x k) + α * x k)
            = ∑ k, (d k * t k - α * (d k * t k * x k) + α * (d k * x k)) := by
                refine sum_congr rfl fun k _ => ?_; ring
          _ = (∑ k, d k * t k) - α * (∑ k, d k * t k * x k) + α * z := by
                rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum]
      rw [hlhs, hrhs] at hsum_le
      have hcore : 0 < 2 * u * (1 - u + u * Real.log u) :=
        mul_pos (by positivity) (core_log_ineq_strict hu_pos hu_ne)
      have hid : 2 * Real.sqrt α - α - α * z = 2 * u * (1 - u + u * Real.log u) :=
        aux_exp_identity z
      linarith
  have hratio : α < (∑ k, d k * t k) / (∑ k, d k * t k * x k) :=
    (lt_div_iff₀ hden_pos).mpr (by linarith)
  calc 1 - z = Real.log α := (Real.log_exp (1 - z)).symm
    _ < Real.log ((∑ k, d k * t k) / (∑ k, d k * t k * x k)) :=
        Real.log_lt_log hα_pos hratio

/-! ### 4. Concave dividend corollary -/

/-- Relative dividend share `d_rel_k(s, b) = D_k(s, b_k) / ∑ j, D_j(s, b_j)`. -/
noncomputable def dRel {S ι : Type*} [Fintype ι] (D : S → ι → ℝ → ℝ)
    (b : ι → ℝ) (s : S) (k : ι) : ℝ :=
  D s k (b k) / ∑ j, D s j (b j)

/-- Short-lived gross return of `λ*` against aggregate portfolio `b` in state `s`. -/
noncomputable def R0 {S ι : Type*} [Fintype ι] (D : S → ι → ℝ → ℝ)
    (lam b : ι → ℝ) (s : S) : ℝ :=
  ∑ k, (lam k / b k) * dRel D b s k

/-- Dividend-per-unit-capital ratio `t_k(s) = (λ*_k / b_k) * (D_k(s, b_k) / D_k(s, λ*_k))`. -/
noncomputable def tRatio {S ι : Type*} (D : S → ι → ℝ → ℝ)
    (lam b : ι → ℝ) (s : S) (k : ι) : ℝ :=
  (lam k / b k) * (D s k (b k) / D s k (lam k))

lemma concave_tRatio_bounds {f : ℝ → ℝ}
    (hf_pos : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 < f y)
    (hf_mono : MonotoneOn f (Set.Icc 0 1))
    (hf_conc : ConcaveOn ℝ (Set.Icc 0 1) f)
    {lam b : ℝ} (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1)
    (hb_pos : 0 < b) (hb_le : b ≤ 1) :
    let x := b / lam
    let t := (lam / b) * (f b / f lam)
    min 1 (1 / x) ≤ t ∧ t ≤ max 1 (1 / x) ∧ (x ≠ 1 → t ≠ 1) := by
  intro x t
  have hlam_mem : lam ∈ Set.Icc (0 : ℝ) 1 := ⟨hlam_pos.le, hlam_le⟩
  have hb_mem : b ∈ Set.Icc (0 : ℝ) 1 := ⟨hb_pos.le, hb_le⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hf_lam_pos : 0 < f lam := hf_pos lam hlam_mem
  have hf_b_pos : 0 < f b := hf_pos b hb_mem
  have hf_0_pos : 0 < f 0 := hf_pos 0 h0_mem
  have hinv_x : 1 / x = lam / b := by
    simp only [x]
    field_simp [hlam_pos.ne', hb_pos.ne']
  rcases lt_trichotomy b lam with hbl | hbe | hbg
  · -- b < lam: x < 1, 1 < t ≤ 1 / x
    have hx_lt : x < 1 := (div_lt_one hlam_pos).mpr hbl
    have hinv_gt : 1 < 1 / x := (one_lt_div (div_pos hb_pos hlam_pos)).mpr hx_lt
    have hw_pos : 0 < b / lam := div_pos hb_pos hlam_pos
    have hw1_pos : 0 < 1 - b / lam := sub_pos.mpr hx_lt
    have hc := hf_conc.2 h0_mem hlam_mem hw1_pos.le hw_pos.le (by ring)
    have hpt : (1 - b / lam) • (0 : ℝ) + (b / lam) • lam = b := by
      simp only [smul_eq_mul, mul_zero, zero_add]
      field_simp [hlam_pos.ne']
    rw [hpt] at hc
    simp only [smul_eq_mul] at hc
    have hstrict_f : (b / lam) * f lam < f b := by
      have : 0 < (1 - b / lam) * f 0 := mul_pos hw1_pos hf_0_pos
      linarith
    have ht_gt : 1 < t := by
      have : (lam / b) * (f b / f lam) > (lam / b) * (((b / lam) * f lam) / f lam) := by
        apply mul_lt_mul_of_pos_left _ (div_pos hlam_pos hb_pos)
        exact div_lt_div_of_pos_right hstrict_f hf_lam_pos
      have heq : (lam / b) * (((b / lam) * f lam) / f lam) = 1 := by
        field_simp [hlam_pos.ne', hb_pos.ne', hf_lam_pos.ne']
      linarith
    have hmono : f b ≤ f lam := hf_mono hb_mem hlam_mem hbl.le
    have ht_le : t ≤ 1 / x := by
      rw [hinv_x]
      have : f b / f lam ≤ 1 := (div_le_one hf_lam_pos).mpr hmono
      calc t = (lam / b) * (f b / f lam) := rfl
        _ ≤ (lam / b) * 1 := mul_le_mul_of_nonneg_left this (div_pos hlam_pos hb_pos).le
        _ = lam / b := mul_one _
    refine ⟨?_, ?_, fun _ => ht_gt.ne'⟩
    · exact le_trans (min_le_left _ _) ht_gt.le
    · exact le_trans ht_le (le_max_right _ _)
  · -- b = lam: x = 1, t = 1
    have hx_eq : x = 1 := by simp [x, hbe, div_self hlam_pos.ne']
    have ht_eq : t = 1 := by
      simp [t, hbe, div_self hlam_pos.ne', div_self hf_lam_pos.ne']
    refine ⟨?_, ?_, fun h => (h hx_eq).elim⟩
    · simp [hx_eq, ht_eq]
    · simp [hx_eq, ht_eq]
  · -- b > lam: x > 1, 1 / x ≤ t < 1
    have hx_gt : 1 < x := (one_lt_div hlam_pos).mpr hbg
    have hinv_lt : 1 / x < 1 := (div_lt_one (div_pos hb_pos hlam_pos)).mpr hx_gt
    have hw_pos : 0 < lam / b := div_pos hlam_pos hb_pos
    have hw_lt : lam / b < 1 := (div_lt_one hb_pos).mpr hbg
    have hw1_pos : 0 < 1 - lam / b := sub_pos.mpr hw_lt
    have hc := hf_conc.2 h0_mem hb_mem hw1_pos.le hw_pos.le (by ring)
    have hpt : (1 - lam / b) • (0 : ℝ) + (lam / b) • b = lam := by
      simp only [smul_eq_mul, mul_zero, zero_add]
      field_simp [hb_pos.ne']
    rw [hpt] at hc
    simp only [smul_eq_mul] at hc
    have hstrict_f : (lam / b) * f b < f lam := by
      have : 0 < (1 - lam / b) * f 0 := mul_pos hw1_pos hf_0_pos
      linarith
    have ht_lt : t < 1 := by
      have : (lam / b) * f b / f lam < 1 := (div_lt_one hf_lam_pos).mpr hstrict_f
      calc t = (lam / b) * f b / f lam := by simp only [t]; ring
        _ < 1 := this
    have hmono : f lam ≤ f b := hf_mono hlam_mem hb_mem hbg.le
    have ht_ge : 1 / x ≤ t := by
      rw [hinv_x]
      have : 1 ≤ f b / f lam := (one_le_div hf_lam_pos).mpr hmono
      calc lam / b = (lam / b) * 1 := (mul_one _).symm
        _ ≤ (lam / b) * (f b / f lam) := mul_le_mul_of_nonneg_left this hw_pos.le
    refine ⟨?_, ?_, fun _ => ht_lt.ne⟩
    · exact le_trans (min_le_right _ _) ht_ge
    · exact le_trans ht_lt.le (le_max_left _ _)

lemma R0_eq_ratio {S ι : Type*} [Fintype ι] [Nonempty ι]
    (D : S → ι → ℝ → ℝ) (lam b : ι → ℝ) (s : S)
    (hlam_pos : ∀ k, 0 < lam k) (hb_pos : ∀ k, 0 < b k)
    (hD_lam_pos : ∀ k, 0 < D s k (lam k))
    (hD_b_pos : ∀ k, 0 < D s k (b k)) :
    R0 D lam b s =
      (∑ k, dRel D lam s k * tRatio D lam b s k) /
      (∑ k, dRel D lam s k * tRatio D lam b s k * (b k / lam k)) := by
  have hS_lam_pos : 0 < ∑ j, D s j (lam j) := sum_pos (fun j _ => hD_lam_pos j) univ_nonempty
  have hS_b_pos : 0 < ∑ j, D s j (b j) := sum_pos (fun j _ => hD_b_pos j) univ_nonempty
  have hnum : ∑ k, dRel D lam s k * tRatio D lam b s k =
      (∑ k, (lam k / b k) * D s k (b k)) / ∑ j, D s j (lam j) := by
    rw [sum_div]
    refine sum_congr rfl fun k _ => ?_
    simp only [dRel, tRatio]
    field_simp [hS_lam_pos.ne', (hb_pos k).ne', (hD_lam_pos k).ne']
  have hden : ∑ k, dRel D lam s k * tRatio D lam b s k * (b k / lam k) =
      (∑ k, D s k (b k)) / ∑ j, D s j (lam j) := by
    rw [sum_div]
    refine sum_congr rfl fun k _ => ?_
    simp only [dRel, tRatio]
    field_simp [hS_lam_pos.ne', (hlam_pos k).ne', (hb_pos k).ne', (hD_lam_pos k).ne']
  rw [hnum, hden, div_div_div_cancel_right₀ hS_lam_pos.ne']
  simp only [R0, dRel, sum_div]
  refine sum_congr rfl fun k _ => ?_
  ring

lemma concave_pointwise_strict {S ι : Type*} [Fintype ι] [Nonempty ι]
    (D : S → ι → ℝ → ℝ) (lam b : ι → ℝ) (s : S)
    (hD_pos : ∀ k, ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 < D s k y)
    (hD_mono : ∀ k, MonotoneOn (D s k) (Set.Icc 0 1))
    (hD_conc : ∀ k, ConcaveOn ℝ (Set.Icc 0 1) (D s k))
    (hlam_pos : ∀ k, 0 < lam k) (hlam_le : ∀ k, lam k ≤ 1)
    (hb_pos : ∀ k, 0 < b k) (hb_le : ∀ k, b k ≤ 1)
    (hne : b ≠ lam) :
    1 - ∑ k, dRel D lam s k * (b k / lam k) < Real.log (R0 D lam b s) := by
  have hD_lam_pos : ∀ k, 0 < D s k (lam k) := fun k => hD_pos k (lam k) ⟨(hlam_pos k).le, hlam_le k⟩
  have hD_b_pos : ∀ k, 0 < D s k (b k) := fun k => hD_pos k (b k) ⟨(hb_pos k).le, hb_le k⟩
  have hS_lam_pos : 0 < ∑ j, D s j (lam j) := sum_pos (fun j _ => hD_lam_pos j) univ_nonempty
  have hd_pos : ∀ k, 0 < dRel D lam s k := fun k => div_pos (hD_lam_pos k) hS_lam_pos
  have hd_sum : ∑ k, dRel D lam s k = 1 := by
    simp only [dRel, ← sum_div]
    exact div_self hS_lam_pos.ne'
  have hx_pos : ∀ k, 0 < b k / lam k := fun k => div_pos (hb_pos k) (hlam_pos k)
  have htb := fun k => concave_tRatio_bounds (hD_pos k) (hD_mono k) (hD_conc k)
    (hlam_pos k) (hlam_le k) (hb_pos k) (hb_le k)
  have hex : ∃ k, 0 < dRel D lam s k ∧ b k / lam k ≠ 1 ∧ tRatio D lam b s k ≠ 1 := by
    have : ∃ k, b k ≠ lam k := by
      by_contra h
      push Not at h
      exact hne (funext h)
    obtain ⟨k₀, hk₀⟩ := this
    have hx_ne : b k₀ / lam k₀ ≠ 1 := by
      intro h
      apply hk₀
      exact (div_eq_one_iff_eq (hlam_pos k₀).ne').mp h
    exact ⟨k₀, hd_pos k₀, hx_ne, (htb k₀).2.2 hx_ne⟩
  rw [R0_eq_ratio D lam b s hlam_pos hb_pos hD_lam_pos hD_b_pos]
  exact pointwise_ineq_strict (fun k => (hd_pos k).le) hd_sum hx_pos
    (fun k => (htb k).1) (fun k => (htb k).2.1) hex

theorem concave_expected_log_drift_pos {S ι : Type*} [Fintype S] [Fintype ι] [Nonempty ι]
    (p : S → ℝ) (hp_nonneg : ∀ s, 0 ≤ p s) (hp_sum : ∑ s, p s = 1)
    (D : S → ι → ℝ → ℝ)
    (hD_pos : ∀ s k, ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 < D s k y)
    (hD_mono : ∀ s k, MonotoneOn (D s k) (Set.Icc 0 1))
    (hD_conc : ∀ s k, ConcaveOn ℝ (Set.Icc 0 1) (D s k))
    (lam b : ι → ℝ)
    (hlam_pos : ∀ k, 0 < lam k) (hlam_le : ∀ k, lam k ≤ 1)
    (hlam_fp : ∀ k, lam k = ∑ s, p s * dRel D lam s k)
    (hb_pos : ∀ k, 0 < b k) (hb_sum : ∑ k, b k = 1)
    (hne : b ≠ lam) :
    0 < ∑ s, p s * Real.log (R0 D lam b s) := by
  have hb_le : ∀ k, b k ≤ 1 := fun k => by
    have := single_le_sum (fun j _ => (hb_pos j).le) (mem_univ k)
    linarith
  have hex_s : ∃ s, 0 < p s := by
    by_contra h
    push Not at h
    have hz : ∑ s, p s = 0 := sum_eq_zero (fun s _ => le_antisymm (h s) (hp_nonneg s))
    linarith
  obtain ⟨s₀, hs₀⟩ := hex_s
  have hstrict_sum : ∑ s, p s * (1 - ∑ k, dRel D lam s k * (b k / lam k)) <
      ∑ s, p s * Real.log (R0 D lam b s) := by
    refine sum_lt_sum (fun s _ => ?_) ⟨s₀, mem_univ s₀, ?_⟩
    · exact mul_le_mul_of_nonneg_left
        (concave_pointwise_strict D lam b s (hD_pos s) (hD_mono s) (hD_conc s)
          hlam_pos hlam_le hb_pos hb_le hne).le (hp_nonneg s)
    · exact mul_lt_mul_of_pos_left
        (concave_pointwise_strict D lam b s₀ (hD_pos s₀) (hD_mono s₀) (hD_conc s₀)
          hlam_pos hlam_le hb_pos hb_le hne) hs₀
  have hlhs : ∑ s, p s * (1 - ∑ k, dRel D lam s k * (b k / lam k)) = 0 := by
    have h1 : ∑ s, p s * (1 - ∑ k, dRel D lam s k * (b k / lam k)) =
        (∑ s, p s) - ∑ s, ∑ k, p s * (dRel D lam s k * (b k / lam k)) := by
      calc ∑ s, p s * (1 - ∑ k, dRel D lam s k * (b k / lam k))
          = ∑ s, (p s - p s * ∑ k, dRel D lam s k * (b k / lam k)) := by
              refine sum_congr rfl fun s _ => ?_; ring
        _ = (∑ s, p s) - ∑ s, ∑ k, p s * (dRel D lam s k * (b k / lam k)) := by
              rw [sum_sub_distrib]
              congr 1
              refine sum_congr rfl fun s _ => mul_sum _ _ _
    rw [h1, hp_sum, sum_comm]
    have h2 : ∑ k, ∑ s, p s * (dRel D lam s k * (b k / lam k)) = ∑ k, b k := by
      refine sum_congr rfl fun k _ => ?_
      have : ∑ s, p s * (dRel D lam s k * (b k / lam k)) =
          (∑ s, p s * dRel D lam s k) * (b k / lam k) := by
        rw [sum_mul]
        refine sum_congr rfl fun s _ => ?_; ring
      rw [this, ← hlam_fp k]
      field_simp [(hlam_pos k).ne']
    rw [h2, hb_sum, sub_self]
  linarith

/-! ### 5. Concrete non-vacuous example (`K = 2`, `S = 2`, state-dependent dividends) -/

private noncomputable def exP : Fin 2 → ℝ := fun _ => 1 / 2
private noncomputable def exD : Fin 2 → Fin 2 → ℝ → ℝ :=
  fun s k y => (if s = k then 2 else 1) + y
private noncomputable def exLam : Fin 2 → ℝ := fun _ => 1 / 2
private noncomputable def exB : Fin 2 → ℝ := fun k => if k = 0 then 3 / 4 else 1 / 4

theorem example_expected_log_drift_pos :
    0 < ∑ s : Fin 2, exP s * Real.log (R0 exD exLam exB s) := by
  refine concave_expected_log_drift_pos exP ?_ ?_ exD ?_ ?_ ?_ exLam exB ?_ ?_ ?_ ?_ ?_ ?_
  · intro s; norm_num [exP]
  · simp [exP]
  · intro s k y hy
    simp only [exD]
    split_ifs <;> linarith [hy.1]
  · intro s k y₁ _ y₂ _ hle
    simp only [exD]
    linarith
  · intro s k
    refine ⟨convex_Icc 0 1, ?_⟩
    intro x _ y _ a b _ _ hab
    simp only [exD, smul_eq_mul]
    split_ifs <;> nlinarith
  · intro k; norm_num [exLam]
  · intro k; norm_num [exLam]
  · intro k
    fin_cases k <;> simp [exLam, exP, dRel, exD, Fin.sum_univ_two] <;> norm_num
  · intro k; fin_cases k <;> norm_num [exB]
  · simp [exB, Fin.sum_univ_two]; norm_num
  · intro h
    have h0 := congr_fun h 0
    norm_num [exB, exLam] at h0

#print axioms core_log_ineq
#print axioms core_log_ineq_strict
#print axioms endpoint_bound
#print axioms endpoint_bound_strict_of_alpha_eq_one
#print axioms endpoint_bound_strict_of_alpha_ne_one
#print axioms pointwise_ineq
#print axioms pointwise_ineq_strict
#print axioms concave_tRatio_bounds
#print axioms R0_eq_ratio
#print axioms concave_pointwise_strict
#print axioms concave_expected_log_drift_pos
#print axioms example_expected_log_drift_pos

end EhsGlobal
