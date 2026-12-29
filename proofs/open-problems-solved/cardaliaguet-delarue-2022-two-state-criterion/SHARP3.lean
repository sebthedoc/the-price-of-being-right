/- SHARP3.lean: section 3 of SHARP.md (failure of convergence at a jump of z).
From the finite identity (2) and its cubic companion, the sign of Lemma 3 and p_N -> z in L^1 on a window, to a
contradiction when z has two different one-sided values along a Lipschitz curve.  No functions of bounded variation,
no distributions, no chain rule of Vol'pert: both limit balances are tested on a thin tube around the curve. -/
import Mathlib

set_option linter.all false
set_option maxHeartbeats 1600000

namespace SHARP

open Set Real Finset MeasureTheory Filter
open scoped Topology ContDiff NNReal Interval

/-! ## the profile of the tube -/

/-- (max 0 u)^2 -/
lemma max0sq_der (u : ℝ) : HasDerivAt (fun u : ℝ => (max 0 u)^2) (2 * max 0 u) u := by
  rcases lt_trichotomy u 0 with c | c | c
  · have e : (fun u : ℝ => (max 0 u)^2) =ᶠ[𝓝 u] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds c] with v hv
      rw [max_eq_left (le_of_lt hv)]; ring
    rw [max_eq_left c.le, mul_zero]
    exact (hasDerivAt_const u (0:ℝ)).congr_of_eventuallyEq e
  · subst c
    rw [max_self, mul_zero, hasDerivAt_iff_tendsto_slope]
    have b : ∀ v : ℝ, ‖slope (fun u : ℝ => (max 0 u)^2) 0 v‖ ≤ |v| := by
      intro v
      rw [slope_def_field, max_self, Real.norm_eq_abs]
      have e : ((0:ℝ))^2 = 0 := by norm_num
      rw [e, sub_zero, sub_zero, abs_div, abs_pow, abs_of_nonneg (le_max_left 0 v)]
      have h : max 0 v ≤ |v| := max_le (abs_nonneg _) (le_abs_self _)
      have h2 := pow_le_pow_left₀ (le_max_left 0 v) h 2
      rcases eq_or_ne v 0 with q | q
      · simp [q]
      · rw [div_le_iff₀ (abs_pos.2 q)]; nlinarith
    refine squeeze_zero_norm b ?_
    have : Tendsto (fun v : ℝ => |v|) (𝓝 0) (𝓝 0) := by
      have := (continuous_abs.tendsto (0:ℝ)); rwa [abs_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  · have e : (fun u : ℝ => (max 0 u)^2) =ᶠ[𝓝 u] fun v => v^2 := by
      filter_upwards [Ioi_mem_nhds c] with v hv
      rw [max_eq_right (le_of_lt hv)]
    rw [max_eq_right c.le]
    have := (hasDerivAt_pow 2 u).congr_of_eventuallyEq e
    refine this.congr_deriv ?_
    norm_num

def chi (y : ℝ) : ℝ := (max 0 (1 - y^2))^2
def chi' (y : ℝ) : ℝ := -4 * y * max 0 (1 - y^2)

lemma chi_der (y : ℝ) : HasDerivAt chi (chi' y) y := by
  have h : HasDerivAt (fun y : ℝ => 1 - y^2) (-(2*y)) y := by
    have := (hasDerivAt_pow 2 y).const_sub 1
    refine this.congr_deriv ?_
    norm_num
  have := (max0sq_der (1 - y^2)).comp y h
  refine this.congr_deriv ?_
  unfold chi'; ring

lemma chi_cont : Continuous chi := continuous_iff_continuousAt.2 fun y => (chi_der y).continuousAt
lemma chi'_cont : Continuous chi' := by unfold chi'; fun_prop

lemma chi_out {y : ℝ} (h : 1 ≤ |y|) : chi y = 0 ∧ chi' y = 0 := by
  have : 1 ≤ y^2 := by
    have := pow_le_pow_left₀ zero_le_one h 2
    rwa [one_pow, sq_abs] at this
  have e : max 0 (1 - y^2) = 0 := max_eq_left (by linarith)
  unfold chi chi'; rw [e]; simp

lemma chi_bd (y : ℝ) : 0 ≤ chi y ∧ chi y ≤ 1 := by
  have a : max 0 (1 - y^2) ≤ 1 := max_le zero_le_one (by nlinarith [sq_nonneg y])
  refine ⟨sq_nonneg _, ?_⟩
  unfold chi
  exact pow_le_one₀ (le_max_left _ _) a

lemma chi'_bd (y : ℝ) : |chi' y| ≤ 4 := by
  rcases le_or_gt 1 |y| with c | c
  · rw [(chi_out c).2]; norm_num
  · have a : max 0 (1 - y^2) ≤ 1 := max_le zero_le_one (by nlinarith [sq_nonneg y])
    unfold chi'
    have h0 : 0 ≤ max 0 (1 - y^2) := le_max_left _ _
    rw [abs_mul, abs_mul, abs_of_nonneg h0]
    have : |(-4 : ℝ)| = 4 := by norm_num
    rw [this]
    have := mul_le_mul c.le a (le_max_left _ _) zero_le_one
    nlinarith

lemma chi_lip (a b : ℝ) : |chi a - chi b| ≤ 4 * |a - b| := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := univ) (f := chi) (f' := chi') (C := 4)
    (fun x _ => (chi_der x).hasDerivWithinAt) (fun x _ => by rw [Real.norm_eq_abs]; exact chi'_bd x)
    convex_univ (mem_univ b) (mem_univ a)
  simpa [Real.norm_eq_abs] using this

lemma chi'_lip (a b : ℝ) : |chi' a - chi' b| ≤ 8 * |a - b| := by
  set cl : ℝ → ℝ := fun y => max (-1) (min 1 y) with hcl
  have rg : ∀ y, -1 ≤ cl y ∧ cl y ≤ 1 := fun y => ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have rep : ∀ y, chi' y = -4 * (cl y * (1 - (cl y)^2)) := by
    intro y
    rcases le_or_gt 1 |y| with c | c
    · rw [(chi_out c).2]
      have : cl y = 1 ∨ cl y = -1 := by
        rcases le_abs.1 c with d | d
        · left; simp only [hcl]; rw [min_eq_left d, max_eq_right (by norm_num)]
        · right; simp only [hcl]; rw [max_eq_left]; exact (min_le_right _ _).trans (by linarith)
      rcases this with e | e <;> rw [e] <;> norm_num
    · have := abs_lt.1 c
      have e : cl y = y := by simp only [hcl]; rw [min_eq_right this.2.le, max_eq_right this.1.le]
      have p : 0 ≤ 1 - y^2 := by nlinarith
      unfold chi'; rw [e, max_eq_right p]; ring
  have clip : |cl a - cl b| ≤ |a - b| := by
    have h1 := abs_max_sub_max_le_abs (min 1 a) (min 1 b) (-1 : ℝ)
    have h2 := abs_min_sub_min_le_max 1 a 1 b
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg (a - b))] at h2
    simp only [hcl]
    rw [max_comm (-1) (min 1 a), max_comm (-1) (min 1 b)]
    exact h1.trans h2
  have key : ∀ u v : ℝ, -1 ≤ u → u ≤ 1 → -1 ≤ v → v ≤ 1 →
      |u * (1 - u^2) - v * (1 - v^2)| ≤ 2 * |u - v| := by
    intro u v u1 u2 v1 v2
    have e : u * (1 - u^2) - v * (1 - v^2) = (u - v) * (1 - (u^2 + u*v + v^2)) := by ring
    rw [e, abs_mul, mul_comm 2]
    refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) (abs_nonneg _)
    · have a1 : u^2 ≤ 1 := by nlinarith
      have a2 : v^2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg (u - v)]
    · nlinarith [sq_nonneg (u + v), sq_nonneg u, sq_nonneg v]
  rw [rep, rep]
  have k := key (cl a) (cl b) (rg a).1 (rg a).2 (rg b).1 (rg b).2
  rw [← mul_sub, abs_mul]
  have : |(-4 : ℝ)| = 4 := by norm_num
  rw [this]
  linarith

/-! ## cells and summation by parts -/

/-- the site of the share x -/
noncomputable def idx (M : ℕ) (x : ℝ) : ℕ := min ⌊x * M⌋₊ (M-1)

lemma idx_lt {M : ℕ} (M0 : 0 < M) (x : ℝ) : idx M x < M := lt_of_le_of_lt (min_le_right _ _) (by omega)

lemma idx_meas (M : ℕ) : Measurable (idx M) :=
  (Nat.measurable_floor.comp (measurable_id.mul_const _)).min measurable_const

lemma idx_cell {M i : ℕ} (M0 : 0 < M) (hi : i < M) {x : ℝ} (hx : x ∈ Ioo ((i:ℝ)/M) (((i:ℝ)+1)/M)) :
    idx M x = i := by
  have Mr : (0:ℝ) < M := by exact_mod_cast M0
  have a : (i:ℝ) < x * M := (div_lt_iff₀ Mr).1 hx.1
  have b : x * M < (i:ℝ)+1 := (lt_div_iff₀ Mr).1 hx.2
  have f : ⌊x * M⌋₊ = i := (Nat.floor_eq_iff ((Nat.cast_nonneg i).trans a.le)).2 ⟨a.le, b⟩
  unfold idx; rw [f]; exact min_eq_left (by omega)

/-- the integral over (0,1) of a function of the site and of x, cell by cell -/
lemma cells {M : ℕ} (M0 : 0 < M) (w : ℕ → ℝ) (F : ℝ → ℝ) (F_ : Continuous F) :
    ∫ x in (0:ℝ)..1, w (idx M x) * F x = ∑ i ∈ range M, w i * ∫ x in ((i:ℝ)/M)..(((i:ℝ)+1)/M), F x := by
  have Mr : (0:ℝ) < M := by exact_mod_cast M0
  set a : ℕ → ℝ := fun i => (i:ℝ)/M with ha
  have ae : ∀ i < M, ∀ᵐ x ∂volume, x ∈ uIoc (a i) (a (i+1)) → w i * F x = w (idx M x) * F x := by
    intro i hi
    have n : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ a (i+1) := by
      rw [ae_iff]; simp
    filter_upwards [n] with x hx mem
    have le : a i ≤ a (i+1) := div_le_div_of_nonneg_right (by push_cast; linarith) Mr.le
    rw [uIoc_of_le le] at mem
    have lt : x < a (i+1) := lt_of_le_of_ne mem.2 hx
    have : idx M x = i := idx_cell M0 hi ⟨mem.1, by simpa [ha] using lt⟩
    rw [this]
  have int : ∀ i < M, IntervalIntegrable (fun x => w (idx M x) * F x) volume (a i) (a (i+1)) := by
    intro i hi
    have j : IntervalIntegrable (fun x => w i * F x) volume (a i) (a (i+1)) :=
      (continuous_const.mul F_).intervalIntegrable _ _
    exact j.congr_ae ((ae_restrict_iff' measurableSet_uIoc).2 (ae i hi))
  have s := intervalIntegral.sum_integral_adjacent_intervals (a := a) (n := M) int
  have e0 : a 0 = 0 := by simp [ha]
  have eM : a M = 1 := by simp only [ha]; exact div_self Mr.ne'
  rw [e0, eM] at s
  rw [← s]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.1 hi
  rw [← intervalIntegral.integral_congr_ae (ae i hi'), intervalIntegral.integral_const_mul]
  simp only [ha, Nat.cast_add, Nat.cast_one]

/-- a Riemann sum with values at the left ends of the cells -/
lemma cell_err {M : ℕ} (M0 : 0 < M) (w : ℕ → ℝ) (F : ℝ → ℝ) (F_ : Continuous F) {B L : ℝ} (B0 : 0 ≤ B)
    (L0 : 0 ≤ L) (wb : ∀ i < M, |w i| ≤ B) (lip : ∀ x y, |F x - F y| ≤ L * |x - y|) :
    |(1/(M:ℝ)) * ∑ i ∈ range M, w i * F ((i:ℝ)/M) - ∫ x in (0:ℝ)..1, w (idx M x) * F x| ≤ B * L / M := by
  have Mr : (0:ℝ) < M := by exact_mod_cast M0
  rw [cells M0 w F F_, mul_sum, ← sum_sub_distrib]
  have each : ∀ i ∈ range M, |1/(M:ℝ) * (w i * F ((i:ℝ)/M))
      - w i * ∫ x in ((i:ℝ)/M)..(((i:ℝ)+1)/M), F x| ≤ B * L / M / M := by
    intro i hi
    have len : ((i:ℝ)+1)/M - (i:ℝ)/M = 1/M := by ring
    have le : (i:ℝ)/M ≤ ((i:ℝ)+1)/M := by
      have : 0 ≤ 1/(M:ℝ) := by positivity
      linarith
    have e : 1/(M:ℝ) * (w i * F ((i:ℝ)/M)) - w i * ∫ x in ((i:ℝ)/M)..(((i:ℝ)+1)/M), F x
        = w i * ∫ x in ((i:ℝ)/M)..(((i:ℝ)+1)/M), (F ((i:ℝ)/M) - F x) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const (F_.intervalIntegrable _ _),
        intervalIntegral.integral_const, len, smul_eq_mul]
      ring
    have bd : ‖∫ x in ((i:ℝ)/M)..(((i:ℝ)+1)/M), (F ((i:ℝ)/M) - F x)‖ ≤ (L/M) * |((i:ℝ)+1)/M - (i:ℝ)/M| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
      rw [uIoc_of_le le] at hx
      have h : |(i:ℝ)/M - x| ≤ 1/M := abs_le.2 ⟨by linarith [hx.2], by
        have : 0 ≤ 1/(M:ℝ) := by positivity
        linarith [hx.1]⟩
      refine (lip _ _).trans ?_
      have := mul_le_mul_of_nonneg_left h L0
      rwa [mul_one_div] at this
    rw [len, abs_of_nonneg (by positivity : (0:ℝ) ≤ 1/M), Real.norm_eq_abs] at bd
    rw [e, abs_mul]
    refine (mul_le_mul (wb i (mem_range.1 hi)) bd (abs_nonneg _) B0).trans (le_of_eq ?_)
    ring
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum each).trans (le_of_eq ?_))
  rw [sum_const, card_range, nsmul_eq_mul]
  field_simp

/-- summation by parts for the transport term -/
lemma parts (M : ℕ) (φ w : ℕ → ℝ) (top : φ M = 0) :
    ∑ i ∈ range M, φ i * i * (w (i-1) - w i) = ∑ i ∈ range M, w i * (((i:ℝ)+1) * φ (i+1) - i * φ i) := by
  set f : ℕ → ℝ := fun i => (i:ℝ) * φ i * w (i-1) with hf
  have t := sum_range_sub f M
  have z : f M - f 0 = 0 := by simp [hf, top]
  rw [z] at t
  have e : ∀ i ∈ range M, w i * (((i:ℝ)+1) * φ (i+1) - i * φ i) - φ i * i * (w (i-1) - w i) = f (i+1) - f i := by
    intro i _
    simp only [hf, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    ring
  rw [← sum_congr rfl e, sum_sub_distrib] at t
  linarith

/-! ## the data -/

/-- the finite identities on the window [t1,t2] for one number M of other players; r_i = W_i - V_{i+1},
a_i = V_{i+1} - V_i, e_i = r_{i-1} - r_i, c_i = 2 a_i - e_i -/
structure Fin2 (t1 t2 K : ℝ) (M : ℕ) (r a : ℕ → ℝ → ℝ) : Prop where
  M0 : 0 < M
  rc : ∀ i, Continuous (r i)
  ac : ∀ i, Continuous (a i)
  eq2 : ∀ i, 1 ≤ i → i < M → ∀ t ∈ Icc t1 t2, HasDerivAt (r i)
    ((i:ℝ)/2 * ((r (i-1) t)^2 - (r i t)^2)
      + (i:ℝ)/2 * (2 * a i t - (r (i-1) t - r i t)) * (r (i-1) t - r i t) + ((a i t)^2 - (r i t)^2)/2) t
  rb : ∀ i < M, ∀ t ∈ Icc t1 t2, |r i t| ≤ K
  ab : ∀ i < M, ∀ t ∈ Icc t1 t2, 0 ≤ a i t ∧ a i t ≤ K
  asum : ∀ t ∈ Icc t1 t2, ∑ i ∈ range M, a i t ≤ K

/-- the sign given by Lemma 3, with s = 1 (beta >= 1/2) or s = -1 (beta = 0) -/
def Sign (t1 t2 : ℝ) (M : ℕ → ℕ) (r a : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∃ s k : ℝ, |s| = 1 ∧ 0 < k ∧ ∃ d : ℕ → ℝ, Tendsto d atTop (𝓝 0) ∧
    ∃ err : ℕ → ℕ → ℝ → ℝ, (∀ n i t, 0 ≤ err n i t) ∧ (∀ n, ∀ t ∈ Icc t1 t2, ∑ i ∈ range (M n), err n i t ≤ d n) ∧
      ∀ n i, 1 ≤ i → i < M n → ∀ t ∈ Icc t1 t2,
        k * (r n (i-1) t - r n i t)^2 - err n i t
          ≤ s * ((2 * a n i t - (r n (i-1) t - r n i t)) * (r n (i-1) t - r n i t))

/-- Lemma 3 (i) (beta >= 1/2) or (ii) (beta = 0) gives the sign -/
lemma sign_of_lemma3 {t1 t2 K : ℝ} {M : ℕ → ℕ} {r a : ℕ → ℕ → ℝ → ℝ} (K0 : 0 ≤ K)
    (F : ∀ n, Fin2 t1 t2 K (M n) (r n) (a n))
    (L3 : (∃ k : ℝ, 0 < k ∧ ∃ μ ν : ℕ → ℕ → ℝ → ℝ, ∃ d : ℕ → ℝ, Tendsto d atTop (𝓝 0) ∧
        (∀ n i t, 0 ≤ μ n i t ∧ 0 ≤ ν n i t) ∧
        (∀ n, ∀ t ∈ Icc t1 t2, ∑ i ∈ range (M n), (μ n i t + ν n i t) ≤ d n) ∧
        ∀ n i, 1 ≤ i → i < M n → ∀ t ∈ Icc t1 t2,
          k * (r n (i-1) t - r n i t) - 2 * μ n i t ≤ 2 * a n i t - (r n (i-1) t - r n i t) ∧
          -ν n i t ≤ r n (i-1) t - r n i t) ∨
      (∀ n i, 1 ≤ i → i < M n → ∀ t ∈ Icc t1 t2, a n i t = 0 ∧ 0 ≤ r n (i-1) t - r n i t)) :
    Sign t1 t2 M r a := by
  rcases L3 with ⟨k, k0, μ, ν, d, dl, pos, ds, h⟩ | h
  · set C : ℝ := 4*K + 2*K*k with hC
    have C0 : 0 ≤ C := by have := mul_nonneg K0 k0.le; rw [hC]; linarith
    refine ⟨1, k, abs_one, k0, fun n => C * d n, by simpa using dl.const_mul C,
      fun n i t => C * (μ n i t + ν n i t), fun n i t => mul_nonneg C0 (add_nonneg (pos n i t).1 (pos n i t).2),
      fun n t ht => ?_, fun n i i1 iM t ht => ?_⟩
    · rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (ds n t ht) C0
    · obtain ⟨hc, he⟩ := h n i i1 iM t ht
      set e := r n (i-1) t - r n i t with hee
      have eK : |e| ≤ 2*K := by
        have p := abs_le.1 ((F n).rb (i-1) (by omega) t ht)
        have q := abs_le.1 ((F n).rb i iM t ht)
        exact abs_le.2 ⟨by linarith [p.1, q.2], by linarith [p.2, q.1]⟩
      have eb := abs_le.1 eK
      have aa := (F n).ab i iM t ht
      have m0 := (pos n i t).1
      have n0 := (pos n i t).2
      rw [one_mul]
      have Kk := mul_nonneg K0 k0.le
      rcases le_or_gt 0 e with c0 | c0
      · have p1 := mul_le_mul_of_nonneg_right hc c0
        have p2 := mul_le_mul_of_nonneg_left eb.2 m0
        have p3 := mul_nonneg C0 n0
        have p4 := mul_nonneg Kk m0
        rw [hC] at p3 ⊢
        nlinarith
      · have en : -e ≤ ν n i t := by linarith
        have cb : |2 * a n i t - e| ≤ 4*K := abs_le.2 ⟨by linarith [aa.1, eb.2], by linarith [aa.2, eb.1]⟩
        have p1 : -(4*K * ν n i t) ≤ (2 * a n i t - e) * e := by
          have : |(2 * a n i t - e) * e| ≤ 4*K * ν n i t := by
            rw [abs_mul, abs_of_neg c0]
            exact mul_le_mul cb en (by linarith) (by linarith)
          exact (abs_le.1 this).1
        have p2 : e^2 ≤ 2*K * ν n i t := by
          have : (-e) * (-e) ≤ (2*K) * ν n i t := mul_le_mul (by linarith [eb.1]) en (by linarith) (by linarith)
          nlinarith
        have p3 := mul_le_mul_of_nonneg_left p2 k0.le
        have p4 := mul_nonneg C0 m0
        rw [hC] at p4 ⊢
        nlinarith
  · refine ⟨-1, 1, by norm_num, one_pos, fun _ => 0, tendsto_const_nhds, fun _ _ _ => 0, fun _ _ _ => le_rfl,
      fun n t _ => by simp, fun n i i1 iM t ht => ?_⟩
    rw [(h n i i1 iM t ht).1]
    apply le_of_eq; ring

/-! ## test functions on a tube -/

/-- a test function of time on (t1,t2), with its derivative -/
structure Cut (t1 t2 B : ℝ) (ψ ψd : ℝ → ℝ) : Prop where
  der : ∀ t, HasDerivAt ψ (ψd t) t
  dc : Continuous ψd
  b : ∀ t, |ψ t| ≤ B
  bd : ∀ t, |ψd t| ≤ B
  left : ψ t1 = 0
  right : ψ t2 = 0

lemma Cut.cont {t1 t2 B : ℝ} {ψ ψd : ℝ → ℝ} (h : Cut t1 t2 B ψ ψd) : Continuous ψ :=
  continuous_iff_continuousAt.2 fun t => (h.der t).continuousAt

lemma Cut.B0 {t1 t2 B : ℝ} {ψ ψd : ℝ → ℝ} (h : Cut t1 t2 B ψ ψd) : 0 ≤ B := (abs_nonneg _).trans (h.b 0)

noncomputable def Phi (σ ψ : ℝ → ℝ) (ε t x : ℝ) : ℝ := ψ t * chi ((x - σ t)/ε)
noncomputable def Phit (σ ψ ψd : ℝ → ℝ) (ε t x : ℝ) : ℝ :=
  ψd t * chi ((x - σ t)/ε) - ψ t * chi' ((x - σ t)/ε) * (deriv σ t / ε)
noncomputable def Phix (σ ψ : ℝ → ℝ) (ε t x : ℝ) : ℝ := ψ t * chi' ((x - σ t)/ε) / ε

/-- the curve, the window and the width of the tube -/
structure Tube (t1 t2 c0 ε : ℝ) (Ks : ℝ≥0) (σ : ℝ → ℝ) : Prop where
  lip : LipschitzWith Ks σ
  rg : ∀ t ∈ Icc t1 t2, σ t ∈ Icc c0 (1 - c0)
  e0 : 0 < ε
  ec : ε ≤ c0/2

section
variable {t1 t2 c0 ε B : ℝ} {Ks : ℝ≥0} {σ ψ ψd : ℝ → ℝ}

lemma Tube.dσ (T : Tube t1 t2 c0 ε Ks σ) (t : ℝ) : |deriv σ t| ≤ Ks := by
  have := norm_deriv_le_of_lipschitz (x₀ := t) T.lip
  rwa [Real.norm_eq_abs] at this

lemma Tube.out (T : Tube t1 t2 c0 ε Ks σ) {t x : ℝ} (ht : t ∈ Icc t1 t2) (hx : x ≤ 0 ∨ 1 ≤ x) :
    1 ≤ |(x - σ t)/ε| := by
  have r := T.rg t ht
  have e0 := T.e0
  have ec := T.ec
  rw [abs_div, abs_of_pos e0, one_le_div e0]
  rcases hx with c | c
  · exact le_abs.2 (Or.inr (by linarith [r.1]))
  · exact le_abs.2 (Or.inl (by linarith [r.2]))

lemma Phi_zero (T : Tube t1 t2 c0 ε Ks σ) {t x : ℝ} (ht : t ∈ Icc t1 t2) (hx : x ≤ 0 ∨ 1 ≤ x) :
    Phi σ ψ ε t x = 0 ∧ Phit σ ψ ψd ε t x = 0 ∧ Phix σ ψ ε t x = 0 := by
  have h := chi_out (T.out ht hx)
  unfold Phi Phit Phix; rw [h.1, h.2]; simp

lemma Phi_bd (T : Tube t1 t2 c0 ε Ks σ) (C : Cut t1 t2 B ψ ψd) (t x : ℝ) :
    |Phi σ ψ ε t x| ≤ B ∧ |Phit σ ψ ψd ε t x| ≤ B + B * 4 * (Ks/ε) ∧ |Phix σ ψ ε t x| ≤ B * 4 / ε := by
  have B0 := C.B0
  have e0 := T.e0
  have c := chi_bd ((x - σ t)/ε)
  have c' := chi'_bd ((x - σ t)/ε)
  have ca : |chi ((x - σ t)/ε)| ≤ 1 := by rw [abs_of_nonneg c.1]; exact c.2
  refine ⟨?_, ?_, ?_⟩
  · unfold Phi; rw [abs_mul]
    simpa using mul_le_mul (C.b t) ca (abs_nonneg _) B0
  · unfold Phit
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; simpa using mul_le_mul (C.bd t) ca (abs_nonneg _) B0
    · rw [abs_mul, abs_mul]
      refine mul_le_mul (mul_le_mul (C.b t) c' (abs_nonneg _) B0) ?_ (abs_nonneg _) (by positivity)
      rw [abs_div, abs_of_pos e0]; exact div_le_div_of_nonneg_right (T.dσ t) e0.le
  · unfold Phix
    rw [abs_div, abs_of_pos e0, abs_mul]
    exact div_le_div_of_nonneg_right (mul_le_mul (C.b t) c' (abs_nonneg _) B0) e0.le

lemma Phi_x (T : Tube t1 t2 c0 ε Ks σ) (t x : ℝ) : HasDerivAt (Phi σ ψ ε t) (Phix σ ψ ε t x) x := by
  have a : HasDerivAt (fun y => (y - σ t)/ε) (1/ε) x := ((hasDerivAt_id x).sub_const (σ t)).div_const ε
  have := ((chi_der ((x - σ t)/ε)).comp x a).const_mul (ψ t)
  refine this.congr_deriv ?_
  unfold Phix; ring

lemma arg_dist (e0 : 0 < ε) (s x y : ℝ) : |(x - s)/ε - (y - s)/ε| = |x - y|/ε := by
  have : (x - s)/ε - (y - s)/ε = (x - y)/ε := by ring
  rw [this, abs_div, abs_of_pos e0]

lemma Phi_lips (T : Tube t1 t2 c0 ε Ks σ) (C : Cut t1 t2 B ψ ψd) (t x y : ℝ) :
    |Phi σ ψ ε t x - Phi σ ψ ε t y| ≤ (B * 4 / ε) * |x - y| ∧
    |Phit σ ψ ψd ε t x - Phit σ ψ ψd ε t y| ≤ (B * 4 / ε + B * (8/ε) * (Ks/ε)) * |x - y| := by
  have B0 := C.B0
  have e0 := T.e0
  have l := chi_lip ((x - σ t)/ε) ((y - σ t)/ε)
  have l' := chi'_lip ((x - σ t)/ε) ((y - σ t)/ε)
  rw [arg_dist e0] at l l'
  have first : ∀ u : ℝ, |u| ≤ B → |u * chi ((x - σ t)/ε) - u * chi ((y - σ t)/ε)| ≤ (B * 4 / ε) * |x - y| := by
    intro u hu
    rw [← mul_sub, abs_mul]
    exact (mul_le_mul hu l (abs_nonneg _) B0).trans (le_of_eq (by ring))
  refine ⟨first _ (C.b t), ?_⟩
  have e : Phit σ ψ ψd ε t x - Phit σ ψ ψd ε t y
      = (ψd t * chi ((x - σ t)/ε) - ψd t * chi ((y - σ t)/ε))
        - ψ t * (chi' ((x - σ t)/ε) - chi' ((y - σ t)/ε)) * (deriv σ t/ε) := by
    unfold Phit; ring
  rw [e, add_mul]
  refine (abs_sub _ _).trans (add_le_add (first _ (C.bd t)) ?_)
  rw [abs_mul, abs_mul]
  have a := mul_le_mul (C.b t) l' (abs_nonneg _) B0
  have b : |deriv σ t/ε| ≤ Ks/ε := by
    rw [abs_div, abs_of_pos e0]; exact div_le_div_of_nonneg_right (T.dσ t) e0.le
  exact (mul_le_mul a b (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))

lemma Phi_cont (C : Cut t1 t2 B ψ ψd) (T : Tube t1 t2 c0 ε Ks σ) (t : ℝ) :
    Continuous (Phi σ ψ ε t) ∧ Continuous (Phit σ ψ ψd ε t) ∧ Continuous (Phix σ ψ ε t) := by
  have a : Continuous fun x : ℝ => (x - σ t)/ε := by fun_prop
  have b := chi_cont.comp a
  have c := chi'_cont.comp a
  exact ⟨continuous_const.mul b, (continuous_const.mul b).sub ((continuous_const.mul c).mul continuous_const),
    (continuous_const.mul c).div_const _⟩

lemma Phi_meas (C : Cut t1 t2 B ψ ψd) (T : Tube t1 t2 c0 ε Ks σ) :
    Measurable (fun q : ℝ × ℝ => Phi σ ψ ε q.1 q.2) ∧ Measurable (fun q : ℝ × ℝ => Phit σ ψ ψd ε q.1 q.2) ∧
    Measurable (fun q : ℝ × ℝ => Phix σ ψ ε q.1 q.2) := by
  have s := T.lip.continuous
  have a : Continuous fun q : ℝ × ℝ => (q.2 - σ q.1)/ε := (continuous_snd.sub (s.comp continuous_fst)).div_const _
  have b := (chi_cont.comp a).measurable
  have c := (chi'_cont.comp a).measurable
  have p := (C.cont.comp continuous_fst).measurable (α := ℝ × ℝ)
  have pd := (C.dc.comp continuous_fst).measurable (α := ℝ × ℝ)
  have d : Measurable fun q : ℝ × ℝ => deriv σ q.1 / ε := ((measurable_deriv σ).comp measurable_fst).div_const _
  exact ⟨p.mul b, (pd.mul b).sub ((p.mul c).mul d), (p.mul c).div_const _⟩

/-- in time: where σ is differentiable -/
lemma Phi_t (C : Cut t1 t2 B ψ ψd) (T : Tube t1 t2 c0 ε Ks σ) (x : ℝ) {t : ℝ} (d : DifferentiableAt ℝ σ t) :
    HasDerivAt (fun u => Phi σ ψ ε u x) (Phit σ ψ ψd ε t x) t := by
  have a : HasDerivAt (fun u => (x - σ u)/ε) (-(deriv σ t)/ε) t := (d.hasDerivAt.const_sub x).div_const ε
  have := (C.der t).mul ((chi_der ((x - σ t)/ε)).comp t a)
  refine this.congr_deriv ?_
  unfold Phit; simp only [Function.comp]; ring

lemma Phi_ac (C : Cut t1 t2 B ψ ψd) (T : Tube t1 t2 c0 ε Ks σ) (x : ℝ) :
    AbsolutelyContinuousOnInterval (fun u => Phi σ ψ ε u x) t1 t2 := by
  have e0 := T.e0
  have B0 := C.B0
  have l1 : LipschitzWith B.toNNReal ψ := by
    refine lipschitzWith_of_nnnorm_deriv_le (fun t => (C.der t).differentiableAt) fun t => ?_
    rw [(C.der t).deriv, ← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs, Real.coe_toNNReal _ B0]
    exact C.bd t
  have l2 : LipschitzWith (4/ε * Ks).toNNReal (fun u => chi ((x - σ u)/ε)) := by
    refine LipschitzWith.of_dist_le_mul fun u v => ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
    refine (chi_lip _ _).trans ?_
    have h : |(x - σ u)/ε - (x - σ v)/ε| = |σ u - σ v|/ε := by
      have : (x - σ u)/ε - (x - σ v)/ε = -(σ u - σ v)/ε := by ring
      rw [this, abs_div, abs_neg, abs_of_pos e0]
    rw [h]
    have := T.lip.dist_le_mul u v
    rw [Real.dist_eq, Real.dist_eq] at this
    have := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right this e0.le) (show (0:ℝ) ≤ 4 by norm_num)
    refine this.trans (le_of_eq (by ring))
  exact (l1.lipschitzOnWith.absolutelyContinuousOnInterval).mul (l2.lipschitzOnWith.absolutelyContinuousOnInterval)

end

/-! ## test functions -/

/-- a test function Phi(t,x) on the window, vanishing for x outside (lo,hi), with its derivatives -/
structure Test (t1 t2 lo hi B L : ℝ) (Φ Φt Φx : ℝ → ℝ → ℝ) : Prop where
  lo0 : 0 < lo
  hi1 : hi < 1
  B0 : 0 ≤ B
  L0 : 0 ≤ L
  m : Measurable (fun q : ℝ × ℝ => Φ q.1 q.2)
  mt : Measurable (fun q : ℝ × ℝ => Φt q.1 q.2)
  mx : Measurable (fun q : ℝ × ℝ => Φx q.1 q.2)
  ct : ∀ x, Continuous fun t => Φ t x
  cx : ∀ t, Continuous (Φ t) ∧ Continuous (Φt t) ∧ Continuous (Φx t)
  b : ∀ t x, |Φ t x| ≤ B ∧ |Φt t x| ≤ B ∧ |Φx t x| ≤ B
  lx : ∀ t x y, |Φ t x - Φ t y| ≤ L * |x - y| ∧ |Φt t x - Φt t y| ≤ L * |x - y|
  dx : ∀ t x, HasDerivAt (Φ t) (Φx t x) x
  dt : ∀ᵐ t, ∀ x, HasDerivAt (fun u => Φ u x) (Φt t x) t
  ac : ∀ x, AbsolutelyContinuousOnInterval (fun u => Φ u x) t1 t2
  ends : ∀ x, Φ t1 x = 0 ∧ Φ t2 x = 0
  out : ∀ t ∈ Icc t1 t2, ∀ x, x ∉ Ioo lo hi → Φ t x = 0 ∧ Φt t x = 0 ∧ Φx t x = 0

lemma Test.zero0 {t1 t2 lo hi B L : ℝ} {Φ Φt Φx : ℝ → ℝ → ℝ} (T : Test t1 t2 lo hi B L Φ Φt Φx) {t : ℝ}
    (ht : t ∈ Icc t1 t2) {x : ℝ} (hx : x ≤ 0 ∨ 1 ≤ x) : Φ t x = 0 ∧ Φt t x = 0 ∧ Φx t x = 0 := by
  refine T.out t ht x fun h => ?_
  rcases hx with c | c
  · linarith [h.1, T.lo0]
  · linarith [h.2, T.hi1]

/-- the thin tube is a test function -/
lemma tube_test {t1 t2 c0 ε B : ℝ} {Ks : ℝ≥0} {σ ψ ψd : ℝ → ℝ} (c00 : 0 < c0) (C : Cut t1 t2 B ψ ψd)
    (T : Tube t1 t2 c0 ε Ks σ) : ∃ B' L', Test t1 t2 (c0/2) (1 - c0/2) B' L'
      (Phi σ ψ ε) (Phit σ ψ ψd ε) (Phix σ ψ ε) := by
  have B0 := C.B0
  have e0 := T.e0
  set B' := max B (max (B + B * 4 * (Ks/ε)) (B * 4 / ε)) with hB'
  set L' := max (B * 4 / ε) (B * 4 / ε + B * (8/ε) * (Ks/ε)) with hL'
  have B'0 : 0 ≤ B' := B0.trans (le_max_left _ _)
  have L'0 : 0 ≤ L' := le_trans (by positivity) (le_max_left _ _)
  obtain ⟨p, pt, px⟩ := Phi_meas C T
  refine ⟨B', L', half_pos c00, by linarith, B'0, L'0, p, pt, px, fun x => ?_, fun t => Phi_cont C T t,
    fun t x => ?_, fun t x y => ?_, fun t x => Phi_x T t x, ?_, fun x => Phi_ac C T x, fun x => ?_,
    fun t ht x hx => ?_⟩
  · exact C.cont.mul (chi_cont.comp ((continuous_const.sub T.lip.continuous).div_const _))
  · obtain ⟨a, b, c⟩ := Phi_bd T C t x
    exact ⟨a.trans (le_max_left _ _), b.trans ((le_max_left _ _).trans (le_max_right _ _)),
      c.trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  · obtain ⟨a, b⟩ := Phi_lips (ψ := ψ) (ψd := ψd) T C t x y
    exact ⟨a.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)),
      b.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))⟩
  · filter_upwards [T.lip.ae_differentiableAt_real] with t d x
    exact Phi_t C T x d
  · unfold Phi; rw [C.left, C.right]; simp
  · have r := T.rg t ht
    have ec := T.ec
    have big : 1 ≤ |(x - σ t)/ε| := by
      rw [abs_div, abs_of_pos e0, one_le_div e0]
      rcases le_or_gt x (c0/2) with c | c
      · exact le_abs.2 (Or.inr (by linarith [r.1]))
      · have : 1 - c0/2 ≤ x := not_lt.1 fun d => hx ⟨c, d⟩
        exact le_abs.2 (Or.inl (by linarith [r.2]))
    have h := chi_out big
    unfold Phi Phit Phix; rw [h.1, h.2]; simp

/-! ## the finite balance -/

lemma ac_sum {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (h : ∀ i ∈ S, AbsolutelyContinuousOnInterval (f i) a b) :
    AbsolutelyContinuousOnInterval (fun t => ∑ i ∈ S, f i t) a b := by
  classical
  induction S using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact (LipschitzWith.const (0:ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

section
variable {t1 t2 K lo hi B L : ℝ} {Φ Φt Φx : ℝ → ℝ → ℝ} {M : ℕ} {r a : ℕ → ℝ → ℝ}

/-- (1/M) sum Phi(t,x_i) q(r_i) is absolutely continuous, vanishes at both ends, so its derivative integrates to 0 -/
lemma balance (t12 : t1 ≤ t2) (F : Fin2 t1 t2 K M r a) (T : Test t1 t2 lo hi B L Φ Φt Φx)
    (q q' : ℝ → ℝ) (qd : ∀ v, HasDerivAt q (q' v) v) (q'c : Continuous q') (G : ℝ → ℝ)
    (hG : ∀ᵐ t, t ∈ Icc t1 t2 → G t = (1/(M:ℝ)) * ∑ i ∈ range M,
      (Φt t ((i:ℝ)/M) * q (r i t) + Φ t ((i:ℝ)/M) * (q' (r i t) * deriv (r i) t))) :
    ∫ t in t1..t2, G t = 0 := by
  have Mr : (0:ℝ) < M := by exact_mod_cast F.M0
  set W : ℝ → ℝ := fun t => (1/(M:ℝ)) * ∑ i ∈ range M, Φ t ((i:ℝ)/M) * q (r i t) with hW
  have qc : Continuous q := continuous_iff_continuousAt.2 fun v => (qd v).continuousAt
  have zero : ∀ t ∈ Icc t1 t2, Φ t ((0:ℕ)/M) = 0 ∧ Φt t ((0:ℕ)/M) = 0 := by
    intro t ht
    have h := T.zero0 ht (x := ((0:ℕ):ℝ)/M) (Or.inl (by simp))
    exact ⟨h.1, h.2.1⟩
  have acW : AbsolutelyContinuousOnInterval W t1 t2 := by
    refine (ac_sum _ _ _ _ fun i hi => ?_).const_mul (1/(M:ℝ))
    have iM := mem_range.1 hi
    rcases Nat.eq_zero_or_pos i with i0 | ip
    · subst i0
      have l : LipschitzOnWith 0 (fun t => Φ t ((0:ℕ)/M) * q (r 0 t)) (uIcc t1 t2) := by
        refine LipschitzOnWith.of_dist_le_mul fun u hu v hv => ?_
        rw [Set.uIcc_of_le t12] at hu hv
        rw [(zero u hu).1, (zero v hv).1]; simp
      exact l.absolutelyContinuousOnInterval
    · refine (T.ac _).mul ?_
      set D : ℝ → ℝ := fun t => q' (r i t) * ((i:ℝ)/2 * ((r (i-1) t)^2 - (r i t)^2)
        + (i:ℝ)/2 * (2 * a i t - (r (i-1) t - r i t)) * (r (i-1) t - r i t) + ((a i t)^2 - (r i t)^2)/2) with hD
      have Dc : Continuous D := by
        have c1 := F.rc i
        have c2 := F.rc (i-1)
        have c3 := F.ac i
        refine (q'c.comp c1).mul ?_
        fun_prop
      obtain ⟨L, hL⟩ := (isCompact_Icc (a := t1) (b := t2)).exists_bound_of_continuousOn Dc.continuousOn
      have l : LipschitzOnWith L.toNNReal (fun t => q (r i t)) (Icc t1 t2) := by
        refine Convex.lipschitzOnWith_of_nnnorm_hasDerivWithin_le (f' := D) (convex_Icc _ _)
          (fun t ht => ((qd (r i t)).comp t (F.eq2 i ip iM t ht)).hasDerivWithinAt) fun t ht => ?_
        rw [← NNReal.coe_le_coe, coe_nnnorm]
        exact (hL t ht).trans (Real.le_coe_toNNReal L)
      rw [← Set.uIcc_of_le t12] at l
      exact l.absolutelyContinuousOnInterval
  have W1 : W t1 = 0 := by
    have : ∀ i : ℕ, Φ t1 ((i:ℝ)/M) = 0 := fun i => (T.ends _).1
    simp only [hW, this, zero_mul, sum_const_zero, mul_zero]
  have W2 : W t2 = 0 := by
    have : ∀ i : ℕ, Φ t2 ((i:ℝ)/M) = 0 := fun i => (T.ends _).2
    simp only [hW, this, zero_mul, sum_const_zero, mul_zero]
  have ftc := acW.integral_deriv_eq_sub
  rw [W1, W2, sub_self] at ftc
  rw [← ftc]
  refine intervalIntegral.integral_congr_ae ?_
  have diff := T.dt
  have ends : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ t2 := by rw [ae_iff]; simp
  filter_upwards [hG, diff, ends] with t h d ne mem
  rw [uIoc_of_le t12] at mem
  have tI : t ∈ Icc t1 t2 := Ioc_subset_Icc_self mem
  rw [h tI]
  refine (HasDerivAt.deriv ?_).symm
  refine HasDerivAt.const_mul (1/(M:ℝ)) (HasDerivAt.fun_sum fun i hi => ?_)
  have iM := mem_range.1 hi
  rcases Nat.eq_zero_or_pos i with i0 | ip
  · subst i0
    have z := zero t tI
    have inner : t ∈ Ioo t1 t2 := ⟨mem.1, lt_of_le_of_ne mem.2 ne⟩
    have e : (fun u => Φ u ((0:ℕ)/M) * q (r 0 u)) =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [Ioo_mem_nhds inner.1 inner.2] with u hu
      rw [(zero u (Ioo_subset_Icc_self hu)).1, zero_mul]
    rw [z.1, z.2]
    simp only [zero_mul, add_zero]
    exact (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq e
  · have dr := F.eq2 i ip iM t tI
    have := (d ((i:ℝ)/M)).mul ((qd (r i t)).comp t dr)
    rw [dr.deriv]
    exact this

end

/-! ## the window as a product -/

/-- the measure on the window (t1,t2) x (0,1) -/
noncomputable def mu (t1 t2 : ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioc t1 t2)).prod (volume.restrict (Ioc (0:ℝ) 1))

instance (t1 t2 : ℝ) : IsFiniteMeasure (mu t1 t2) := by unfold mu; infer_instance

lemma mu_ae (t1 t2 : ℝ) : ∀ᵐ q ∂(mu t1 t2), q.1 ∈ Icc t1 t2 ∧ q.2 ∈ Ioc (0:ℝ) 1 := by
  have e : mu t1 t2 = (volume.prod volume).restrict (Ioc t1 t2 ×ˢ Ioc (0:ℝ) 1) := Measure.prod_restrict _ _
  rw [e]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with q hq
  exact ⟨Ioc_subset_Icc_self hq.1, hq.2⟩

/-- a measurable function which is bounded on the window is integrable there -/
lemma mu_int {t1 t2 C : ℝ} {f : ℝ × ℝ → ℝ} (m : Measurable f)
    (b : ∀ q : ℝ × ℝ, q.1 ∈ Icc t1 t2 → q.2 ∈ Ioc (0:ℝ) 1 → |f q| ≤ C) : Integrable f (mu t1 t2) := by
  refine Integrable.of_bound m.aestronglyMeasurable C ?_
  filter_upwards [mu_ae t1 t2] with q hq
  exact b q hq.1 hq.2

lemma mu_iter {t1 t2 : ℝ} (t12 : t1 ≤ t2) {f : ℝ × ℝ → ℝ} (i : Integrable f (mu t1 t2)) :
    ∫ q, f q ∂(mu t1 t2) = ∫ t in t1..t2, ∫ x in (0:ℝ)..1, f (t, x) := by
  unfold mu at i ⊢
  rw [integral_prod _ i, intervalIntegral.integral_of_le t12]
  simp only [intervalIntegral.integral_of_le (zero_le_one' ℝ)]

/-- the value of r at the site of x -/
noncomputable def hat (M : ℕ) (r : ℕ → ℝ → ℝ) (q : ℝ × ℝ) : ℝ := r (idx M q.2) q.1

lemma hat_meas {M : ℕ} {r : ℕ → ℝ → ℝ} (rc : ∀ i, Continuous (r i)) : Measurable (hat M r) := by
  have h : Measurable (fun p : ℝ × ℕ => r p.2 p.1) :=
    measurable_from_prod_countable_left fun i => (rc i).measurable
  exact h.comp (measurable_fst.prodMk ((idx_meas M).comp measurable_snd))

/-! ## the two finite identities -/

/-- the production of (2) -/
noncomputable def Pn (Φ : ℝ → ℝ → ℝ) (M : ℕ) (r a : ℕ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ range M, Φ t ((i:ℝ)/M) * ((i:ℝ)/M)
    * ((2 * a i t - (r (i-1) t - r i t)) * (r (i-1) t - r i t)) / 2
/-- the dissipation of the cubic identity -/
noncomputable def Dn (Φ : ℝ → ℝ → ℝ) (M : ℕ) (r a : ℕ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ range M, Φ t ((i:ℝ)/M) * ((i:ℝ)/M)
    * (r i t * ((2 * a i t - (r (i-1) t - r i t)) * (r (i-1) t - r i t)) / 2
      - r i t * (r (i-1) t - r i t)^2 / 2 - (r (i-1) t - r i t)^3 / 3)

section
variable {t1 t2 K lo hi B L : ℝ} {Φ Φt Φx : ℝ → ℝ → ℝ} {M : ℕ} {r a : ℕ → ℝ → ℝ}

lemma Pn_cont (F : Fin2 t1 t2 K M r a) (T : Test t1 t2 lo hi B L Φ Φt Φx) :
    Continuous (Pn Φ M r a) ∧ Continuous (Dn Φ M r a) := by
  have P := T.ct
  constructor
  · refine continuous_finsetSum _ fun i _ => ?_
    have c1 := F.rc i
    have c2 := F.rc (i-1)
    have c3 := F.ac i
    have c4 := P ((i:ℝ)/M)
    fun_prop
  · refine continuous_finsetSum _ fun i _ => ?_
    have c1 := F.rc i
    have c2 := F.rc (i-1)
    have c3 := F.ac i
    have c4 := P ((i:ℝ)/M)
    fun_prop

/-- the integrand of the limit of (2) -/
noncomputable def g2 (Φ Φt Φx : ℝ → ℝ → ℝ) (M : ℕ) (r a : ℕ → ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  hat M r q * Φt q.1 q.2 + q.2 * (hat M r q)^2 / 2 * Φx q.1 q.2
    + (hat M a q)^2 / 2 * Φ q.1 q.2
/-- the integrand of the limit of the cubic identity -/
noncomputable def g3 (Φ Φt Φx : ℝ → ℝ → ℝ) (M : ℕ) (r a : ℕ → ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  (hat M r q)^2 / 2 * Φt q.1 q.2 + q.2 * (hat M r q)^3 / 3 * Φx q.1 q.2
    - (hat M r q)^3 / 6 * Φ q.1 q.2 + hat M r q * (hat M a q)^2 / 2 * Φ q.1 q.2

lemma g_int (F : Fin2 t1 t2 K M r a) (T : Test t1 t2 lo hi B L Φ Φt Φx) :
    Integrable (g2 Φ Φt Φx M r a) (mu t1 t2) ∧ Integrable (g3 Φ Φt Φx M r a) (mu t1 t2) := by
  have hr := hat_meas (M := M) F.rc
  have ha := hat_meas (M := M) F.ac
  have p := T.m
  have pt := T.mt
  have px := T.mx
  have m2 : Measurable (g2 Φ Φt Φx M r a) := by unfold g2; fun_prop
  have m3 : Measurable (g3 Φ Φt Φx M r a) := by unfold g3; fun_prop
  have bds : ∀ q : ℝ × ℝ, q.1 ∈ Icc t1 t2 → q.2 ∈ Ioc (0:ℝ) 1 →
      |hat M r q| ≤ K ∧ |hat M a q| ≤ K ∧ |q.2| ≤ 1 := by
    intro q h1 h2
    have i := idx_lt F.M0 q.2
    have aa := F.ab _ i _ h1
    exact ⟨F.rb _ i _ h1, abs_le.2 ⟨by unfold hat; linarith [aa.1, aa.2], aa.2⟩,
      abs_le.2 ⟨by linarith [h2.1], h2.2⟩⟩
  refine ⟨mu_int (C := K * B + 1 * K^2/2 * B + K^2/2 * B) m2 fun q h1 h2 => ?_,
    mu_int (C := K^2/2 * B + 1 * K^3/3 * B + K^3/6 * B + K * K^2/2 * B) m3 fun q h1 h2 => ?_⟩
  all_goals
    obtain ⟨br, ba, bx⟩ := bds q h1 h2
    obtain ⟨b0, bt, bxx⟩ := T.b q.1 q.2
    have K0 : 0 ≤ K := (abs_nonneg _).trans br
    have br2 : |(hat M r q)^2| ≤ K^2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) br 2
    have br3 : |(hat M r q)^3| ≤ K^3 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) br 3
    have ba2 : |(hat M a q)^2| ≤ K^2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) ba 2
    have mm : ∀ {u v U V : ℝ}, |u| ≤ U → |v| ≤ V → |u * v| ≤ U * V := fun hu hv => by
      rw [abs_mul]; exact mul_le_mul hu hv (abs_nonneg _) ((abs_nonneg _).trans hu)
    have dv : ∀ {u U d : ℝ}, 0 < d → |u| ≤ U → |u / d| ≤ U / d := fun hd hu => by
      rw [abs_div, abs_of_pos hd]; exact div_le_div_of_nonneg_right hu hd.le
  · unfold g2
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (mm br bt) ?_)) ?_)
    · exact mm (dv two_pos (mm bx br2)) bxx
    · exact mm (dv two_pos ba2) b0
  · unfold g3
    refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)
    · exact mm (dv two_pos br2) bt
    · exact mm (dv three_pos (mm bx br3)) bxx
    · exact mm (dv (by norm_num) br3) b0
    · exact mm (dv two_pos (mm br ba2)) b0

/-- the derivative of x Phi -/
lemma xPhi (T : Test t1 t2 lo hi B L Φ Φt Φx) {t : ℝ} (ht : t ∈ Icc t1 t2) (i : ℕ) (M0 : 0 < M) :
    ∫ x in ((i:ℝ)/M)..(((i:ℝ)+1)/M), (Φ t x + x * Φx t x)
      = (((i:ℝ)+1) * Φ t ((((i+1 : ℕ)) : ℝ)/M) - (i:ℝ) * Φ t ((i:ℝ)/M)) / M := by
  have c := T.cx t
  have d : ∀ x : ℝ, HasDerivAt (fun x => x * Φ t x) (Φ t x + x * Φx t x) x := by
    intro x
    have := (hasDerivAt_id x).mul (T.dx t x)
    refine this.congr_deriv ?_
    simp
  have cc : Continuous fun x => Φ t x + x * Φx t x := c.1.add (continuous_id.mul c.2.2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => d x) (cc.intervalIntegrable _ _)]
  push_cast; ring

/-- the transport term, exactly: (1/M) sum Phi_i i (w_{i-1} - w_i) = int w_M d_x (x Phi) -/
lemma transport (T : Test t1 t2 lo hi B L Φ Φt Φx) {t : ℝ} (ht : t ∈ Icc t1 t2) (M0 : 0 < M)
    (w : ℕ → ℝ) :
    (1/(M:ℝ)) * ∑ i ∈ range M, Φ t ((i:ℝ)/M) * i * (w (i-1) - w i)
      = ∫ x in (0:ℝ)..1, w (idx M x) * (Φ t x + x * Φx t x) := by
  have c := T.cx t
  have cc : Continuous fun x => Φ t x + x * Φx t x := c.1.add (continuous_id.mul c.2.2)
  have Mr : (M:ℝ) ≠ 0 := by exact_mod_cast M0.ne'
  have top : Φ t ((M:ℝ)/M) = 0 := (T.zero0 ht (Or.inr (by rw [div_self Mr]))).1
  rw [cells M0 w _ cc, parts M (fun i => Φ t ((i:ℝ)/M)) w top, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [xPhi T ht i M0]; ring

/-- both finite identities, up to O(1/M) -/
lemma finite_bal (t12 : t1 ≤ t2) (F : Fin2 t1 t2 K M r a) (T : Test t1 t2 lo hi B L Φ Φt Φx) :
    ∃ C : ℝ, C = (K * L + K^2 * L + K^2/2 * L + K^3 * L) ∧
      |(∫ q, g2 Φ Φt Φx M r a q ∂(mu t1 t2)) + ∫ t in t1..t2, Pn Φ M r a t| ≤ (t2 - t1) * (C / M) ∧
      |(∫ q, g3 Φ Φt Φx M r a q ∂(mu t1 t2)) + ∫ t in t1..t2, Dn Φ M r a t| ≤ (t2 - t1) * (C / M) := by
  refine ⟨_, rfl, ?_⟩
  set CL := K * L + K^2 * L + K^2/2 * L + K^3 * L with hCL
  have M0 := F.M0
  have Mr : (0:ℝ) < M := by exact_mod_cast M0
  have B0 := T.B0
  have L0 := T.L0
  have K0 : 0 ≤ K := (abs_nonneg _).trans (F.rb 0 M0 t1 ⟨le_rfl, t12⟩)
  have Pc := Pn_cont F T
  have gi := g_int F T
  -- one identity at a time: q = id and q = v^2/2
  have main : ∀ (q q' : ℝ → ℝ), (∀ v, HasDerivAt q (q' v) v) → Continuous q' →
      ∀ (g : ℝ × ℝ → ℝ) (P : ℝ → ℝ), Integrable g (mu t1 t2) → Continuous P →
      (∀ t ∈ Icc t1 t2, |(1/(M:ℝ)) * ∑ i ∈ range M,
          (Φt t ((i:ℝ)/M) * q (r i t) + Φ t ((i:ℝ)/M) * (q' (r i t) * deriv (r i) t))
          - ((∫ x in (0:ℝ)..1, g (t, x)) + P t)| ≤ CL / M) →
      |(∫ z, g z ∂(mu t1 t2)) + ∫ t in t1..t2, P t| ≤ (t2 - t1) * (CL / M) := by
    intro q q' qd q'c g P gint Pco close
    have inner : IntervalIntegrable (fun t => ∫ x in (0:ℝ)..1, g (t, x)) volume t1 t2 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le t12]
      have h := gint
      unfold mu at h
      have := h.integral_prod_left
      simp only [intervalIntegral.integral_of_le (zero_le_one' ℝ)]
      exact this
    set H : ℝ → ℝ := fun t => (∫ x in (0:ℝ)..1, g (t, x)) + P t with hH
    have Hi : IntervalIntegrable H volume t1 t2 := inner.add (Pco.intervalIntegrable _ _)
    classical
    set S : ℝ → ℝ := fun t => (1/(M:ℝ)) * ∑ i ∈ range M,
          (Φt t ((i:ℝ)/M) * q (r i t) + Φ t ((i:ℝ)/M) * (q' (r i t) * deriv (r i) t)) with hS
    have bal : ∫ t in t1..t2, S t = 0 :=
      balance t12 F T q q' qd q'c S (Filter.Eventually.of_forall fun t _ => rfl)
    have Sm : Measurable S := by
      have qc : Continuous q := continuous_iff_continuousAt.2 fun v => (qd v).continuousAt
      rw [hS]
      refine Measurable.const_mul ?_ _
      refine Finset.measurable_sum _ fun i _ => ?_
      have m1 : Measurable fun t => Φt t ((i:ℝ)/M) :=
        Measurable.comp (g := fun q : ℝ × ℝ => Φt q.1 q.2) (f := fun t : ℝ => (t, (i:ℝ)/M)) T.mt
          (measurable_id.prodMk measurable_const)
      have m2 : Measurable fun t => Φ t ((i:ℝ)/M) :=
        Measurable.comp (g := fun q : ℝ × ℝ => Φ q.1 q.2) (f := fun t : ℝ => (t, (i:ℝ)/M)) T.m
          (measurable_id.prodMk measurable_const)
      have m3 : Measurable fun t => q (r i t) := qc.measurable.comp (F.rc i).measurable
      have m4 : Measurable fun t => q' (r i t) * deriv (r i) t :=
        (q'c.measurable.comp (F.rc i).measurable).mul (measurable_deriv (r i))
      exact (m1.mul m3).add (m2.mul m4)
    have dif : ∀ t ∈ Ι t1 t2, ‖S t - H t‖ ≤ CL / M := by
      intro t ht
      rw [uIoc_of_le t12] at ht
      rw [Real.norm_eq_abs]
      exact close t (Ioc_subset_Icc_self ht)
    have Di : IntervalIntegrable (fun t => S t - H t) volume t1 t2 := by
      refine (intervalIntegrable_const (c := CL / M)).mono_fun' ?_ ?_
      · exact Sm.aestronglyMeasurable.sub Hi.def'.aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht using dif t ht
    have Si : IntervalIntegrable S volume t1 t2 := by
      have := Di.add Hi
      simpa using this
    have b := intervalIntegral.norm_integral_le_of_norm_le_const dif
    rw [intervalIntegral.integral_sub Si Hi, bal, zero_sub, norm_neg, Real.norm_eq_abs,
      abs_of_nonneg (by linarith : (0:ℝ) ≤ t2 - t1), mul_comm] at b
    have e : ∫ t in t1..t2, H t = (∫ z, g z ∂(mu t1 t2)) + ∫ t in t1..t2, P t := by
      rw [mu_iter t12 gint]
      exact intervalIntegral.integral_add inner (Pco.intervalIntegrable _ _)
    rwa [e] at b
  -- the pointwise estimates
  have point : ∀ t ∈ Icc t1 t2,
      (|(1/(M:ℝ)) * ∑ i ∈ range M, (Φt t ((i:ℝ)/M) * r i t
          + Φ t ((i:ℝ)/M) * (1 * deriv (r i) t))
          - ((∫ x in (0:ℝ)..1, g2 Φ Φt Φx M r a (t, x)) + Pn Φ M r a t)| ≤ CL / M) ∧
      (|(1/(M:ℝ)) * ∑ i ∈ range M, (Φt t ((i:ℝ)/M) * ((r i t)^2/2)
          + Φ t ((i:ℝ)/M) * (r i t * deriv (r i) t))
          - ((∫ x in (0:ℝ)..1, g3 Φ Φt Φx M r a (t, x)) + Dn Φ M r a t)| ≤ CL / M) := by
    intro t ht
    have c := T.cx t
    have rb : ∀ i < M, |r i t| ≤ K := fun i hi => F.rb i hi t ht
    have ab : ∀ i < M, |a i t| ≤ K := fun i hi => by
      have h := F.ab i hi t ht
      exact abs_le.2 ⟨by linarith [h.1, h.2], h.2⟩
    have pw : ∀ (n : ℕ) (u : ℝ), |u| ≤ K → |u^n| ≤ K^n := fun n u h => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h n
    have lt := fun x y => (T.lx t x y).2
    have lp := fun x y => (T.lx t x y).1
    have cc : Continuous fun x => Φ t x + x * Φx t x := c.1.add (continuous_id.mul c.2.2)
    -- integrability in x of a function of the site times a continuous function
    have ii : ∀ (w : ℕ → ℝ) (f : ℝ → ℝ), Continuous f →
        IntervalIntegrable (fun x => w (idx M x) * f x) volume 0 1 := by
      intro w f fc
      have wm : Measurable fun x => w (idx M x) := (measurable_of_countable w).comp (idx_meas M)
      obtain ⟨Cf, hCf⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn fc.continuousOn
      set Cw := ∑ i ∈ range M, |w i| with hCw
      refine (intervalIntegrable_const (c := Cw * Cf)).mono_fun' (wm.mul fc.measurable).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
      rw [uIoc_of_le zero_le_one] at hx
      rw [norm_mul, Real.norm_eq_abs]
      have h1 : |w (idx M x)| ≤ Cw :=
        single_le_sum (f := fun i => |w i|) (fun _ _ => abs_nonneg _) (mem_range.2 (idx_lt M0 x))
      exact mul_le_mul h1 (hCf x (Ioc_subset_Icc_self hx)) (norm_nonneg _) ((abs_nonneg _).trans h1)
    constructor
    · set w1 : ℕ → ℝ := fun i => r i t with hw1
      set w2 : ℕ → ℝ := fun i => (r i t)^2/2 with hw2
      set w3 : ℕ → ℝ := fun i => (a i t)^2/2 - (r i t)^2/2 with hw3
      have E1 := cell_err M0 w1 (Φt t) c.2.1 K0 L0 rb lt
      have E3 := cell_err M0 w3 (Φ t) c.1 (B := K^2) (sq_nonneg _) L0 (fun i hi => by
        have p := abs_le.1 (pw 2 _ (rb i hi))
        have q := abs_le.1 (pw 2 _ (ab i hi))
        have p0 := sq_nonneg (r i t)
        have q0 := sq_nonneg (a i t)
        simp only [hw3]
        exact abs_le.2 ⟨by linarith [p.2, sq_nonneg K], by linarith [q.2, sq_nonneg K]⟩) lp
      have Tr := transport T ht M0 w2
      have int : ∫ x in (0:ℝ)..1, g2 Φ Φt Φx M r a (t, x)
          = (∫ x in (0:ℝ)..1, w1 (idx M x) * Φt t x)
          + (∫ x in (0:ℝ)..1, w2 (idx M x) * (Φ t x + x * Φx t x))
          + (∫ x in (0:ℝ)..1, w3 (idx M x) * Φ t x) := by
        rw [← intervalIntegral.integral_add (ii w1 _ c.2.1) (ii w2 _ cc),
          ← intervalIntegral.integral_add ((ii w1 _ c.2.1).add (ii w2 _ cc)) (ii w3 _ c.1)]
        refine intervalIntegral.integral_congr fun x _ => ?_
        simp only [g2, hat, hw1, hw2, hw3]; ring
      have sum : (1/(M:ℝ)) * ∑ i ∈ range M, (Φt t ((i:ℝ)/M) * r i t
            + Φ t ((i:ℝ)/M) * (1 * deriv (r i) t))
          = (1/(M:ℝ)) * ∑ i ∈ range M, w1 i * Φt t ((i:ℝ)/M)
          + (1/(M:ℝ)) * ∑ i ∈ range M, Φ t ((i:ℝ)/M) * i * (w2 (i-1) - w2 i)
          + (1/(M:ℝ)) * ∑ i ∈ range M, w3 i * Φ t ((i:ℝ)/M)
          + Pn Φ M r a t := by
        unfold Pn
        rw [mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun i hi => ?_
        have iM := mem_range.1 hi
        rcases Nat.eq_zero_or_pos i with i0 | ip
        · have z := T.zero0 ht (x := ((i:ℕ):ℝ)/M) (Or.inl (by rw [i0]; simp))
          rw [z.1, z.2.1]; ring
        · rw [(F.eq2 i ip iM t ht).deriv]
          simp only [hw1, hw2, hw3]
          field_simp
          ring
      rw [sum, Tr, int]
      have bound : K * L / M + K^2 * L / M ≤ CL / M := by
        rw [← add_div]
        refine div_le_div_of_nonneg_right ?_ Mr.le
        rw [hCL]
        have p1 : 0 ≤ K^2/2 * L := by positivity
        have p2 : 0 ≤ K^3 * L := by positivity
        linarith
      refine le_trans ?_ bound
      have := (abs_add_le _ _).trans (add_le_add E1 E3)
      refine le_trans (le_of_eq (congrArg abs ?_)) this
      ring
    · set w1 : ℕ → ℝ := fun i => (r i t)^2/2 with hw1
      set w2 : ℕ → ℝ := fun i => (r i t)^3/3 with hw2
      set w3 : ℕ → ℝ := fun i => r i t * (a i t)^2/2 - (r i t)^3/2 with hw3
      have E1 := cell_err M0 w1 (Φt t) c.2.1 (B := K^2/2) (by positivity) L0 (fun i hi => by
        simp only [hw1]; rw [abs_div, abs_two]; exact div_le_div_of_nonneg_right (pw 2 _ (rb i hi)) two_pos.le) lt
      have E3 := cell_err M0 w3 (Φ t) c.1 (B := K^3) (pow_nonneg K0 3) L0 (fun i hi => by
        simp only [hw3]
        refine (abs_sub _ _).trans ?_
        have p : |r i t * (a i t)^2| ≤ K^3 := by
          rw [abs_mul]
          have := mul_le_mul (rb i hi) (pw 2 _ (ab i hi)) (abs_nonneg _) K0
          exact this.trans (le_of_eq (by ring))
        rw [abs_div, abs_div, abs_two]
        have := pw 3 _ (rb i hi)
        linarith) lp
      have Tr := transport T ht M0 w2
      have int : ∫ x in (0:ℝ)..1, g3 Φ Φt Φx M r a (t, x)
          = (∫ x in (0:ℝ)..1, w1 (idx M x) * Φt t x)
          + (∫ x in (0:ℝ)..1, w2 (idx M x) * (Φ t x + x * Φx t x))
          + (∫ x in (0:ℝ)..1, w3 (idx M x) * Φ t x) := by
        rw [← intervalIntegral.integral_add (ii w1 _ c.2.1) (ii w2 _ cc),
          ← intervalIntegral.integral_add ((ii w1 _ c.2.1).add (ii w2 _ cc)) (ii w3 _ c.1)]
        refine intervalIntegral.integral_congr fun x _ => ?_
        simp only [g3, hat, hw1, hw2, hw3]; ring
      have sum : (1/(M:ℝ)) * ∑ i ∈ range M, (Φt t ((i:ℝ)/M) * ((r i t)^2/2)
            + Φ t ((i:ℝ)/M) * (r i t * deriv (r i) t))
          = (1/(M:ℝ)) * ∑ i ∈ range M, w1 i * Φt t ((i:ℝ)/M)
          + (1/(M:ℝ)) * ∑ i ∈ range M, Φ t ((i:ℝ)/M) * i * (w2 (i-1) - w2 i)
          + (1/(M:ℝ)) * ∑ i ∈ range M, w3 i * Φ t ((i:ℝ)/M)
          + Dn Φ M r a t := by
        unfold Dn
        rw [mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun i hi => ?_
        have iM := mem_range.1 hi
        rcases Nat.eq_zero_or_pos i with i0 | ip
        · have z := T.zero0 ht (x := ((i:ℕ):ℝ)/M) (Or.inl (by rw [i0]; simp))
          rw [z.1, z.2.1]; ring
        · rw [(F.eq2 i ip iM t ht).deriv]
          simp only [hw1, hw2, hw3]
          field_simp
          ring
      rw [sum, Tr, int]
      have bound : K^2/2 * L / M + K^3 * L / M ≤ CL / M := by
        rw [← add_div]
        refine div_le_div_of_nonneg_right ?_ Mr.le
        rw [hCL]
        have p1 : 0 ≤ K * L := mul_nonneg K0 L0
        have p2 : 0 ≤ K^2 * L := by positivity
        linarith
      refine le_trans ?_ bound
      have := (abs_add_le _ _).trans (add_le_add E1 E3)
      refine le_trans (le_of_eq (congrArg abs ?_)) this
      ring
  refine ⟨main id (fun _ => 1) (fun v => hasDerivAt_id v) continuous_const _ _ gi.1 Pc.1
      (fun t ht => (point t ht).1),
    main (fun v => v^2/2) (fun v => v) (fun v => ?_) continuous_id _ _ gi.2 Pc.2 (fun t ht => (point t ht).2)⟩
  have := (hasDerivAt_pow 2 v).div_const 2
  refine this.congr_deriv ?_
  norm_num

end

/-! ## the limit M -> infinity -/

/-- the weak form of d_t A(z) + d_x (x B(z)) + S(z) = 0 against a test function -/
noncomputable def wk (t1 t2 : ℝ) (Φ Φt Φx : ℝ → ℝ → ℝ) (z : ℝ → ℝ → ℝ) (A B S : ℝ → ℝ) : ℝ :=
  ∫ q, (A (z q.1 q.2) * Φt q.1 q.2 + q.2 * B (z q.1 q.2) * Φx q.1 q.2
    - S (z q.1 q.2) * Φ q.1 q.2) ∂(mu t1 t2)

/-- ... against the tube test functions -/
noncomputable def weak (t1 t2 : ℝ) (σ ψ ψd : ℝ → ℝ) (ε : ℝ) (z : ℝ → ℝ → ℝ) (A B S : ℝ → ℝ) : ℝ :=
  wk t1 t2 (Phi σ ψ ε) (Phit σ ψ ψd ε) (Phix σ ψ ε) z A B S

section
variable {t1 t2 K lo hi B L : ℝ} {Φ Φt Φx : ℝ → ℝ → ℝ} {M : ℕ → ℕ} {r a : ℕ → ℕ → ℝ → ℝ}
  {z : ℝ → ℝ → ℝ}

/-- |f| on the shares (lo,hi] only -/
noncomputable def on (lo hi : ℝ) (f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := Set.indicator {q | q.2 ∈ Ioc lo hi} f

/-- the data for the limit: finite identities, p = r + a -> z in L^1 of (t1,t2) x (lo,hi) -/
structure Data (t1 t2 lo hi K : ℝ) (M : ℕ → ℕ) (r a : ℕ → ℕ → ℝ → ℝ) (z : ℝ → ℝ → ℝ) : Prop where
  t12 : t1 < t2
  K0 : 0 ≤ K
  fin : ∀ n, Fin2 t1 t2 K (M n) (r n) (a n)
  Mlim : Tendsto M atTop atTop
  zm : Measurable (Function.uncurry z)
  zb : ∀ t x, |z t x| ≤ K
  conv : Tendsto (fun n => ∫ q, on lo hi (fun q => |hat (M n) (r n) q + hat (M n) (a n) q - z q.1 q.2|) q
    ∂(mu t1 t2)) atTop (𝓝 0)

lemma on_int {t1 t2 lo hi : ℝ} {f : ℝ × ℝ → ℝ} (h : Integrable f (mu t1 t2)) : Integrable (on lo hi f) (mu t1 t2) :=
  h.indicator (measurable_snd measurableSet_Ioc)

lemma inv_lim (D : Data t1 t2 lo hi K M r a z) : Tendsto (fun n => 1/(M n : ℝ)) atTop (𝓝 0) :=
  (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp D.Mlim

/-- the integral of a_N over the window tends to 0, and r_N -> z -/
lemma small (D : Data t1 t2 lo hi K M r a z) :
    Tendsto (fun n => ∫ q, |hat (M n) (a n) q| ∂(mu t1 t2)) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ q, on lo hi (fun q => |hat (M n) (r n) q - z q.1 q.2|) q ∂(mu t1 t2)) atTop (𝓝 0) := by
  have t12 := D.t12.le
  have ha : ∀ n, Integrable (fun q => |hat (M n) (a n) q|) (mu t1 t2) := fun n => by
    refine mu_int (C := K) (hat_meas (D.fin n).ac).abs fun q h1 _ => ?_
    rw [abs_abs]
    have h := (D.fin n).ab _ (idx_lt (D.fin n).M0 q.2) _ h1
    exact abs_le.2 ⟨by unfold hat; linarith [h.1, h.2], h.2⟩
  have A : Tendsto (fun n => ∫ q, |hat (M n) (a n) q| ∂(mu t1 t2)) atTop (𝓝 0) := by
    have up : ∀ n, ∫ q, |hat (M n) (a n) q| ∂(mu t1 t2) ≤ (t2 - t1) * (K * (1/(M n : ℝ))) := by
      intro n
      have F := D.fin n
      rw [mu_iter t12 (ha n)]
      have each : ∀ t ∈ Ι t1 t2, ‖∫ x in (0:ℝ)..1, |hat (M n) (a n) (t, x)|‖ ≤ K * (1/(M n : ℝ)) := by
        intro t ht
        rw [uIoc_of_le t12] at ht
        have tI : t ∈ Icc t1 t2 := Ioc_subset_Icc_self ht
        have e := cells F.M0 (fun i => |a n i t|) (fun _ => (1:ℝ)) continuous_const
        simp only [mul_one, intervalIntegral.integral_const, smul_eq_mul] at e
        have len : ∀ i : ℕ, ((i:ℝ)+1)/(M n) - (i:ℝ)/(M n) = 1/(M n : ℝ) := fun i => by ring
        simp only [hat]
        rw [e, Real.norm_eq_abs]
        simp only [len]
        rw [← sum_mul, abs_of_nonneg (mul_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by positivity))]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [sum_congr rfl fun i hi => abs_of_nonneg (F.ab i (mem_range.1 hi) t tI).1]
        exact F.asum t tI
      have b := intervalIntegral.norm_integral_le_of_norm_le_const each
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : (0:ℝ) ≤ t2 - t1), mul_comm] at b
      exact (le_abs_self _).trans b
    refine squeeze_zero (fun n => integral_nonneg fun _ => abs_nonneg _) up ?_
    simpa using ((inv_lim D).const_mul K).const_mul (t2 - t1)
  have nn : ∀ (f : ℝ × ℝ → ℝ), (∀ q, 0 ≤ f q) → ∀ q, 0 ≤ on lo hi f q := fun f h q =>
    Set.indicator_nonneg (fun q _ => h q) q
  refine ⟨A, squeeze_zero (fun n => integral_nonneg fun q => nn _ (fun _ => abs_nonneg _) q) (fun n => ?_)
    (by simpa using D.conv.add A)⟩
  have zi : Integrable (fun q : ℝ × ℝ => |hat (M n) (r n) q + hat (M n) (a n) q - z q.1 q.2|) (mu t1 t2) := by
    have m : Measurable fun q : ℝ × ℝ => z q.1 q.2 := D.zm
    refine mu_int (C := K + K + K) (((hat_meas (D.fin n).rc).add (hat_meas (D.fin n).ac)).sub m).abs
      fun q h1 _ => ?_
    rw [abs_abs]
    have h := (D.fin n).ab _ (idx_lt (D.fin n).M0 q.2) _ h1
    have rb := (D.fin n).rb _ (idx_lt (D.fin n).M0 q.2) _ h1
    refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add rb ?_)) (D.zb _ _))
    exact abs_le.2 ⟨by unfold hat; linarith [h.1, h.2], h.2⟩
  rw [← integral_add (on_int zi) (ha n)]
  refine integral_mono_of_nonneg (Eventually.of_forall fun q => nn _ (fun _ => abs_nonneg _) q)
    ((on_int zi).add (ha n)) (Eventually.of_forall fun q => ?_)
  unfold on
  dsimp only
  by_cases m : q ∈ {q : ℝ × ℝ | q.2 ∈ Ioc lo hi}
  · rw [Set.indicator_of_mem m, Set.indicator_of_mem m]
    have := abs_sub (hat (M n) (r n) q + hat (M n) (a n) q - z q.1 q.2) (hat (M n) (a n) q)
    have e : hat (M n) (r n) q + hat (M n) (a n) q - z q.1 q.2 - hat (M n) (a n) q
        = hat (M n) (r n) q - z q.1 q.2 := by ring
    rw [e] at this
    exact this
  · rw [Set.indicator_of_notMem m, Set.indicator_of_notMem m, zero_add]
    exact abs_nonneg _

/-- the limits of the two integrands -/
lemma g_lim (D : Data t1 t2 lo hi K M r a z) (T : Test t1 t2 lo hi B L Φ Φt Φx) :
    Tendsto (fun n => ∫ q, g2 Φ Φt Φx (M n) (r n) (a n) q ∂(mu t1 t2)) atTop
      (𝓝 (wk t1 t2 Φ Φt Φx z (fun v => v) (fun v => v^2/2) (fun _ => 0))) ∧
    Tendsto (fun n => ∫ q, g3 Φ Φt Φx (M n) (r n) (a n) q ∂(mu t1 t2)) atTop
      (𝓝 (wk t1 t2 Φ Φt Φx z (fun v => v^2/2) (fun v => v^3/3) (fun v => v^3/6))) := by
  have K0 := D.K0
  have B0 := T.B0
  have sm := small D
  have zm : Measurable fun q : ℝ × ℝ => z q.1 q.2 := D.zm
  have p := T.m
  have pt := T.mt
  have px := T.mx
  have mm : ∀ {u v U V : ℝ}, |u| ≤ U → |v| ≤ V → |u * v| ≤ U * V := fun hu hv => by
    rw [abs_mul]; exact mul_le_mul hu hv (abs_nonneg _) ((abs_nonneg _).trans hu)
  have pw : ∀ (n : ℕ) (u : ℝ), |u| ≤ K → |u^n| ≤ K^n := fun n u h => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h n
  have dr : ∀ n : ℕ, Integrable (fun q : ℝ × ℝ => |hat (M n) (r n) q - z q.1 q.2|) (mu t1 t2) := fun n => by
    refine mu_int (C := K + K) ((hat_meas (D.fin n).rc).sub zm).abs fun q h1 _ => ?_
    rw [abs_abs]
    exact (abs_sub _ _).trans (add_le_add ((D.fin n).rb _ (idx_lt (D.fin n).M0 q.2) _ h1) (D.zb _ _))
  have da : ∀ n : ℕ, Integrable (fun q : ℝ × ℝ => |hat (M n) (a n) q|) (mu t1 t2) := fun n => by
    refine mu_int (C := K) (hat_meas (D.fin n).ac).abs fun q h1 _ => ?_
    rw [abs_abs]
    have h := (D.fin n).ab _ (idx_lt (D.fin n).M0 q.2) _ h1
    exact abs_le.2 ⟨by unfold hat; linarith [h.1, h.2], h.2⟩
  have dro : ∀ n : ℕ, Integrable (on lo hi fun q : ℝ × ℝ => |hat (M n) (r n) q - z q.1 q.2|) (mu t1 t2) :=
    fun n => on_int (dr n)
  -- a common argument
  have main : ∀ (g : ℕ → ℝ × ℝ → ℝ) (h : ℝ × ℝ → ℝ) (c1 c2 : ℝ), (∀ n, Integrable (g n) (mu t1 t2)) →
      Integrable h (mu t1 t2) →
      (∀ n, ∀ q : ℝ × ℝ, q.1 ∈ Icc t1 t2 → q.2 ∈ Ioc (0:ℝ) 1 →
        |g n q - h q| ≤ c1 * on lo hi (fun q => |hat (M n) (r n) q - z q.1 q.2|) q + c2 * |hat (M n) (a n) q|) →
      Tendsto (fun n => ∫ q, g n q ∂(mu t1 t2)) atTop (𝓝 (∫ q, h q ∂(mu t1 t2))) := by
    intro g h c1 c2 gi hint le
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have up : ∀ n, ‖(∫ q, g n q ∂(mu t1 t2)) - ∫ q, h q ∂(mu t1 t2)‖
        ≤ c1 * (∫ q, on lo hi (fun q => |hat (M n) (r n) q - z q.1 q.2|) q ∂(mu t1 t2))
          + c2 * ∫ q, |hat (M n) (a n) q| ∂(mu t1 t2) := by
      intro n
      rw [← integral_sub (gi n) hint, ← integral_const_mul, ← integral_const_mul,
        ← integral_add ((dro n).const_mul c1) ((da n).const_mul c2)]
      refine norm_integral_le_of_norm_le (((dro n).const_mul c1).add ((da n).const_mul c2)) ?_
      filter_upwards [mu_ae t1 t2] with q hq
      rw [Real.norm_eq_abs]
      exact le n q hq.1 hq.2
    refine squeeze_zero (fun _ => norm_nonneg _) up ?_
    simpa using (sm.2.const_mul c1).add (sm.1.const_mul c2)
  have zbd : ∀ q : ℝ × ℝ, |z q.1 q.2| ≤ K := fun q => D.zb _ _
  -- integrability of the limit integrands
  have wi : ∀ (A Bf S : ℝ → ℝ), Continuous A → Continuous Bf → Continuous S →
      Integrable (fun q : ℝ × ℝ => A (z q.1 q.2) * Φt q.1 q.2
        + q.2 * Bf (z q.1 q.2) * Φx q.1 q.2 - S (z q.1 q.2) * Φ q.1 q.2) (mu t1 t2) := by
    intro A Bf S Ac Bc Sc
    obtain ⟨CA, hA⟩ := (isCompact_Icc (a := -K) (b := K)).exists_bound_of_continuousOn Ac.continuousOn
    obtain ⟨CB, hBf⟩ := (isCompact_Icc (a := -K) (b := K)).exists_bound_of_continuousOn Bc.continuousOn
    obtain ⟨CS, hS⟩ := (isCompact_Icc (a := -K) (b := K)).exists_bound_of_continuousOn Sc.continuousOn
    have m : Measurable fun q : ℝ × ℝ => A (z q.1 q.2) * Φt q.1 q.2
        + q.2 * Bf (z q.1 q.2) * Φx q.1 q.2 - S (z q.1 q.2) * Φ q.1 q.2 :=
      (((Ac.measurable.comp zm).mul pt).add ((measurable_snd.mul (Bc.measurable.comp zm)).mul px)).sub
        ((Sc.measurable.comp zm).mul p)
    refine mu_int (C := CA * B + 1 * CB * B + CS * B) m fun q _ h2 => ?_
    have zi : z q.1 q.2 ∈ Icc (-K) K := abs_le.1 (zbd q)
    obtain ⟨b0, bt, bx⟩ := T.b q.1 q.2
    have q2 : |q.2| ≤ 1 := abs_le.2 ⟨by linarith [h2.1], h2.2⟩
    exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (mm (hA _ zi) bt)
      (mm (mm q2 (hBf _ zi)) bx))) (mm (hS _ zi) b0))
  have common : ∀ n : ℕ, ∀ q : ℝ × ℝ, q.1 ∈ Icc t1 t2 → q.2 ∈ Ioc (0:ℝ) 1 →
      |hat (M n) (r n) q| ≤ K ∧ |hat (M n) (a n) q| ≤ K := by
    intro n q h1 _
    have i := idx_lt (D.fin n).M0 q.2
    have h := (D.fin n).ab _ i _ h1
    exact ⟨(D.fin n).rb _ i _ h1, abs_le.2 ⟨by unfold hat; linarith [h.1, h.2], h.2⟩⟩
  have sq : ∀ u v : ℝ, |u| ≤ K → |v| ≤ K → |u^2 - v^2| ≤ 2*K * |u - v| := by
    intro u v hu hv
    have e : u^2 - v^2 = (u + v) * (u - v) := by ring
    rw [e]
    exact mm ((abs_add_le _ _).trans (by linarith)) le_rfl
  have cb : ∀ u v : ℝ, |u| ≤ K → |v| ≤ K → |u^3 - v^3| ≤ 3*K^2 * |u - v| := by
    intro u v hu hv
    have e : u^3 - v^3 = (u^2 + u*v + v^2) * (u - v) := by ring
    rw [e]
    have uv : |u * v| ≤ K * K := mm hu hv
    refine mm ((abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add (pw 2 _ hu) uv))
      (pw 2 _ hv)).trans (le_of_eq (by ring)))) le_rfl
  have tri : ∀ x1 x2 x3 : ℝ, |x1 + x2 + x3| ≤ |x1| + |x2| + |x3| := fun x1 x2 x3 =>
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have tri4 : ∀ x1 x2 x3 x4 : ℝ, |x1 + x2 + x3 + x4| ≤ |x1| + |x2| + |x3| + |x4| := fun x1 x2 x3 x4 =>
    (abs_add_le _ _).trans (add_le_add (tri _ _ _) le_rfl)
  constructor
  · unfold wk
    refine main (fun n => g2 Φ Φt Φx (M n) (r n) (a n))
      (fun q => z q.1 q.2 * Φt q.1 q.2 + q.2 * ((z q.1 q.2)^2/2) * Φx q.1 q.2
        - 0 * Φ q.1 q.2) (B + K * B) (K/2 * B) (fun n => (g_int (D.fin n) T).1)
      (wi (fun v => v) (fun v => v^2/2) (fun _ => 0) continuous_id (by fun_prop) continuous_const)
      fun n q h1 h2 => ?_
    by_cases mem : q.2 ∈ Ioc lo hi
    swap
    · have out := T.out q.1 h1 q.2 fun c => mem ⟨c.1, c.2.le⟩
      have z0 : on lo hi (fun q => |hat (M n) (r n) q - z q.1 q.2|) q = 0 := Set.indicator_of_notMem (by exact mem) _
      simp only [g2, g3, out.1, out.2.1, out.2.2, z0, mul_zero, add_zero, sub_self, abs_zero, zero_add]
      positivity
    have ind : on lo hi (fun q => |hat (M n) (r n) q - z q.1 q.2|) q = |hat (M n) (r n) q - z q.1 q.2| :=
      Set.indicator_of_mem (by exact mem) _
    rw [ind]
    obtain ⟨br, ba⟩ := common n q h1 h2
    obtain ⟨b0, bt, bx⟩ := T.b q.1 q.2
    have q2 : |q.2| ≤ 1 := abs_le.2 ⟨by linarith [h2.1], h2.2⟩
    have zq := zbd q
    set u := hat (M n) (r n) q with hu
    set w := hat (M n) (a n) q with hw
    set v := z q.1 q.2 with hv
    set d := |u - v| with hd
    have d0 : 0 ≤ d := abs_nonneg _
    have e : g2 Φ Φt Φx (M n) (r n) (a n) q - (v * Φt q.1 q.2
          + q.2 * (v^2/2) * Φx q.1 q.2 - 0 * Φ q.1 q.2)
        = (u - v) * Φt q.1 q.2 + q.2 * ((u^2 - v^2)/2) * Φx q.1 q.2
          + w^2/2 * Φ q.1 q.2 := by
      simp only [g2, ← hu, ← hw]; ring
    rw [e]
    have t1' : |(u - v) * Φt q.1 q.2| ≤ d * B := mm le_rfl bt
    have h2' : |(u^2 - v^2)/2| ≤ K * d := by
      rw [abs_div, abs_two]
      have := sq u v br zq
      linarith
    have t2' : |q.2 * ((u^2 - v^2)/2) * Φx q.1 q.2| ≤ 1 * (K * d) * B := mm (mm q2 h2') bx
    have h3' : |w^2/2| ≤ K/2 * |w| := by
      rw [abs_div, abs_two, abs_pow]
      have := mul_le_mul_of_nonneg_right ba (abs_nonneg w)
      rw [pow_two]; linarith
    have t3' : |w^2/2 * Φ q.1 q.2| ≤ K/2 * |w| * B := mm h3' b0
    exact (tri _ _ _).trans ((add_le_add (add_le_add t1' t2') t3').trans (le_of_eq (by ring)))
  · unfold wk
    refine main (fun n => g3 Φ Φt Φx (M n) (r n) (a n))
      (fun q => (z q.1 q.2)^2/2 * Φt q.1 q.2 + q.2 * ((z q.1 q.2)^3/3) * Φx q.1 q.2
        - (z q.1 q.2)^3/6 * Φ q.1 q.2) (K * B + K^2 * B + K^2/2 * B) (K^2/2 * B)
      (fun n => (g_int (D.fin n) T).2)
      (wi (fun v => v^2/2) (fun v => v^3/3) (fun v => v^3/6) (by fun_prop) (by fun_prop) (by fun_prop))
      fun n q h1 h2 => ?_
    by_cases mem : q.2 ∈ Ioc lo hi
    swap
    · have out := T.out q.1 h1 q.2 fun c => mem ⟨c.1, c.2.le⟩
      have z0 : on lo hi (fun q => |hat (M n) (r n) q - z q.1 q.2|) q = 0 := Set.indicator_of_notMem (by exact mem) _
      simp only [g2, g3, out.1, out.2.1, out.2.2, z0, mul_zero, add_zero, sub_self, abs_zero, zero_add]
      positivity
    have ind : on lo hi (fun q => |hat (M n) (r n) q - z q.1 q.2|) q = |hat (M n) (r n) q - z q.1 q.2| :=
      Set.indicator_of_mem (by exact mem) _
    rw [ind]
    obtain ⟨br, ba⟩ := common n q h1 h2
    obtain ⟨b0, bt, bx⟩ := T.b q.1 q.2
    have q2 : |q.2| ≤ 1 := abs_le.2 ⟨by linarith [h2.1], h2.2⟩
    have zq := zbd q
    set u := hat (M n) (r n) q with hu
    set w := hat (M n) (a n) q with hw
    set v := z q.1 q.2 with hv
    set d := |u - v| with hd
    have d0 : 0 ≤ d := abs_nonneg _
    have e : g3 Φ Φt Φx (M n) (r n) (a n) q - (v^2/2 * Φt q.1 q.2
          + q.2 * (v^3/3) * Φx q.1 q.2 - v^3/6 * Φ q.1 q.2)
        = (u^2 - v^2)/2 * Φt q.1 q.2 + q.2 * ((u^3 - v^3)/3) * Φx q.1 q.2
          + (-((u^3 - v^3)/6)) * Φ q.1 q.2 + u * w^2/2 * Φ q.1 q.2 := by
      simp only [g3, ← hu, ← hw]; ring
    rw [e]
    have h1' : |(u^2 - v^2)/2| ≤ K * d := by
      rw [abs_div, abs_two]
      have := sq u v br zq
      linarith
    have h2' : |(u^3 - v^3)/3| ≤ K^2 * d := by
      rw [abs_div, abs_of_pos (three_pos : (0:ℝ) < 3)]
      have := cb u v br zq
      linarith
    have h3' : |-((u^3 - v^3)/6)| ≤ K^2/2 * d := by
      rw [abs_neg, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 6)]
      have := cb u v br zq
      linarith
    have h4' : |u * w^2/2| ≤ K^2/2 * |w| := by
      rw [abs_div, abs_two, abs_mul, abs_pow, pow_two]
      have p := mul_le_mul br ba (abs_nonneg w) K0
      have := mul_le_mul_of_nonneg_right p (abs_nonneg w)
      nlinarith
    exact (tri4 _ _ _ _).trans ((add_le_add (add_le_add (add_le_add (mm h1' bt) (mm (mm q2 h2') bx))
      (mm h3' b0)) (mm h4' b0)).trans (le_of_eq (by ring)))

/-- both identities in the limit, with the finite errors gone -/
lemma prod_lim (D : Data t1 t2 lo hi K M r a z) (T : Test t1 t2 lo hi B L Φ Φt Φx) :
    Tendsto (fun n => ∫ t in t1..t2, Pn Φ (M n) (r n) (a n) t) atTop
      (𝓝 (-wk t1 t2 Φ Φt Φx z (fun v => v) (fun v => v^2/2) (fun _ => 0))) ∧
    Tendsto (fun n => (∫ q, g3 Φ Φt Φx (M n) (r n) (a n) q ∂(mu t1 t2))
      + ∫ t in t1..t2, Dn Φ (M n) (r n) (a n) t) atTop (𝓝 0) := by
  have G := g_lim D T
  set CL := K * L + K^2 * L + K^2/2 * L + K^3 * L with hL
  have fb : ∀ n, |(∫ q, g2 Φ Φt Φx (M n) (r n) (a n) q ∂(mu t1 t2))
        + ∫ t in t1..t2, Pn Φ (M n) (r n) (a n) t| ≤ (t2 - t1) * (CL * (1/(M n : ℝ))) ∧
      |(∫ q, g3 Φ Φt Φx (M n) (r n) (a n) q ∂(mu t1 t2))
        + ∫ t in t1..t2, Dn Φ (M n) (r n) (a n) t| ≤ (t2 - t1) * (CL * (1/(M n : ℝ))) := by
    intro n
    obtain ⟨C', e, h⟩ := finite_bal D.t12.le (D.fin n) T
    rw [e, ← hL, div_eq_mul_one_div CL] at h
    exact h
  have lim0 : Tendsto (fun n => (t2 - t1) * (CL * (1/(M n : ℝ)))) atTop (𝓝 0) := by
    simpa using ((inv_lim D).const_mul CL).const_mul (t2 - t1)
  constructor
  · have s : Tendsto (fun n => (∫ q, g2 Φ Φt Φx (M n) (r n) (a n) q ∂(mu t1 t2))
        + ∫ t in t1..t2, Pn Φ (M n) (r n) (a n) t) atTop (𝓝 0) :=
      squeeze_zero_norm (fun n => (fb n).1) lim0
    have := s.sub G.1
    rw [zero_sub] at this
    exact this.congr fun n => by ring
  · exact squeeze_zero_norm (fun n => (fb n).2) lim0

/-- **no dissipation in the limit**: with the sign of Lemma 3 and the planner's balance, the cubic balance holds -/
theorem cubic (D : Data t1 t2 lo hi K M r a z) (S : Sign t1 t2 M r a) (T : Test t1 t2 lo hi B L Φ Φt Φx)
    {B0 L0 : ℝ} {Φ0 Φ0t Φ0x : ℝ → ℝ → ℝ} (T0 : Test t1 t2 lo hi B0 L0 Φ0 Φ0t Φ0x) (dom : ∀ t x, |Φ t x| ≤ Φ0 t x)
    (planner : wk t1 t2 Φ0 Φ0t Φ0x z (fun v => v) (fun v => v^2/2) (fun _ => 0) = 0) :
    wk t1 t2 Φ Φt Φx z (fun v => v^2/2) (fun v => v^3/3) (fun v => v^3/6) = 0 := by
  have t12 := D.t12.le
  have K0 := D.K0
  obtain ⟨s, k, s1, k0, d, dl, err, err0, errsum, sign⟩ := S
  have B00 := T0.B0
  have p0 : ∀ t x, 0 ≤ Φ0 t x := fun t x => (abs_nonneg _).trans (dom t x)
  have p1 := dom
  -- the weight of site i
  set w : ℕ → ℕ → ℝ → ℝ := fun n i t => Φ0 t ((i:ℝ)/(M n)) * ((i:ℝ)/(M n)) with hw
  set e : ℕ → ℕ → ℝ → ℝ := fun n i t => r n (i-1) t - r n i t with he
  set ce : ℕ → ℕ → ℝ → ℝ := fun n i t => (2 * a n i t - e n i t) * e n i t with hce
  set E : ℕ → ℝ → ℝ := fun n t => ∑ i ∈ range (M n), w n i t * (e n i t)^2 with hE
  set A : ℕ → ℝ → ℝ := fun n t => ∑ i ∈ range (M n), w n i t * |ce n i t| with hA
  have w01 : ∀ n, ∀ i < M n, ∀ t, 0 ≤ w n i t ∧ w n i t ≤ B0 := by
    intro n i hi t
    have Mr : (0:ℝ) < M n := by exact_mod_cast (D.fin n).M0
    have x0 : (0:ℝ) ≤ (i:ℝ)/(M n) := by positivity
    have x1 : (i:ℝ)/(M n) ≤ 1 := (div_le_one Mr).2 (by exact_mod_cast hi.le)
    have b := (abs_le.1 (T0.b t ((i:ℝ)/(M n))).1).2
    exact ⟨mul_nonneg (p0 _ _) x0,
      (mul_le_mul b x1 x0 B00).trans (le_of_eq (mul_one _))⟩
  have wz : ∀ n t, w n 0 t = 0 := fun n t => by simp [hw]
  have ec : ∀ n i, Continuous (e n i) := fun n i => ((D.fin n).rc (i-1)).sub ((D.fin n).rc i)
  have cec : ∀ n i, Continuous (ce n i) := fun n i => (((D.fin n).ac i).const_mul 2 |>.sub (ec n i)).mul (ec n i)
  have wc : ∀ n i, Continuous (w n i) := fun n i => (T0.ct _).mul continuous_const
  have Ec : ∀ n, Continuous (E n) := fun n => continuous_finsetSum _ fun i _ => (wc n i).mul ((ec n i).pow 2)
  have Ac : ∀ n, Continuous (A n) := fun n => continuous_finsetSum _ fun i _ => (wc n i).mul (cec n i).abs
  have Pc : ∀ n, Continuous (Pn Φ0 (M n) (r n) (a n)) := fun n => (Pn_cont (D.fin n) T0).1
  have Pe : ∀ n t, Pn Φ0 (M n) (r n) (a n) t = (∑ i ∈ range (M n), w n i t * ce n i t)/2 := by
    intro n t
    rw [sum_div]; rfl
  -- at each time
  have at_t : ∀ n, ∀ t ∈ Icc t1 t2,
      k * E n t ≤ 2*s * Pn Φ0 (M n) (r n) (a n) t + B0 * d n ∧
      A n t ≤ 2*s * Pn Φ0 (M n) (r n) (a n) t + 2 * (B0 * d n) := by
    intro n t ht
    have esum : ∑ i ∈ range (M n), w n i t * err n i t ≤ B0 * d n := by
      have : ∑ i ∈ range (M n), w n i t * err n i t ≤ ∑ i ∈ range (M n), B0 * err n i t :=
        sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (w01 n i (mem_range.1 hi) t).2 (err0 _ _ _)
      rw [← mul_sum] at this
      exact this.trans (mul_le_mul_of_nonneg_left (errsum n t ht) B00)
    have rhs : 2*s * Pn Φ0 (M n) (r n) (a n) t = ∑ i ∈ range (M n), w n i t * (s * ce n i t) := by
      rw [Pe, show 2*s * ((∑ i ∈ range (M n), w n i t * ce n i t)/2)
        = s * ∑ i ∈ range (M n), w n i t * ce n i t by ring, mul_sum]
      exact sum_congr rfl fun i _ => by ring
    have each : ∀ i ∈ range (M n), k * (w n i t * (e n i t)^2) ≤ w n i t * (s * ce n i t) + w n i t * err n i t ∧
        w n i t * |ce n i t| ≤ w n i t * (s * ce n i t) + 2 * (w n i t * err n i t) := by
      intro i hi
      have iM := mem_range.1 hi
      rcases Nat.eq_zero_or_pos i with i0 | ip
      · subst i0; simp only [wz, zero_mul, mul_zero, add_zero, le_refl, and_self]
      · have h : k * (e n i t)^2 - err n i t ≤ s * ce n i t := sign n i ip iM t ht
        have w0 := (w01 n i iM t).1
        have h1 : k * (e n i t)^2 ≤ s * ce n i t + err n i t := by linarith
        have h2 : |ce n i t| ≤ s * ce n i t + 2 * err n i t := by
          have a1 : |ce n i t| = |s * ce n i t| := by rw [abs_mul s, s1, one_mul]
          have a2 := err0 n i t
          have a3 := mul_nonneg k0.le (sq_nonneg (e n i t))
          rw [a1]
          exact abs_le.2 ⟨by linarith, by linarith⟩
        have m1 := mul_le_mul_of_nonneg_left h1 w0
        have m2 := mul_le_mul_of_nonneg_left h2 w0
        constructor
        · calc k * (w n i t * (e n i t)^2) = w n i t * (k * (e n i t)^2) := by ring
            _ ≤ _ := m1
            _ = _ := by ring
        · exact m2.trans (le_of_eq (by ring))
    constructor
    · have := sum_le_sum fun i hi => (each i hi).1
      rw [sum_add_distrib, ← mul_sum] at this
      rw [rhs]
      exact this.trans (add_le_add le_rfl esum)
    · have := sum_le_sum fun i hi => (each i hi).2
      rw [sum_add_distrib, ← mul_sum] at this
      rw [rhs]
      exact this.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left esum two_pos.le))
  -- the production vanishes
  have Plim : Tendsto (fun n => ∫ t in t1..t2, Pn Φ0 (M n) (r n) (a n) t) atTop (𝓝 0) := by
    have := (prod_lim D T0).1
    rwa [planner, neg_zero] at this
  have upper : ∀ c : ℝ, Tendsto (fun n => 2*s * (∫ t in t1..t2, Pn Φ0 (M n) (r n) (a n) t)
      + (t2 - t1) * (c * (B0 * d n))) atTop (𝓝 0) := by
    intro c
    have := (Plim.const_mul (2*s)).add (((dl.const_mul B0).const_mul c).const_mul (t2 - t1))
    simpa using this
  have integ : ∀ (n : ℕ) (c : ℝ), ∫ t in t1..t2, (2*s * Pn Φ0 (M n) (r n) (a n) t + c * (B0 * d n))
      = 2*s * (∫ t in t1..t2, Pn Φ0 (M n) (r n) (a n) t) + (t2 - t1) * (c * (B0 * d n)) := by
    intro n c
    rw [intervalIntegral.integral_add (((Pc n).const_mul _).intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
  have nonneg : ∀ (n : ℕ) (f : ℕ → ℝ → ℝ), (∀ i t, 0 ≤ f i t) → ∀ t,
      0 ≤ ∑ i ∈ range (M n), w n i t * f i t := fun n f f0 t =>
    sum_nonneg fun i hi => mul_nonneg (w01 n i (mem_range.1 hi) t).1 (f0 i t)
  have Elim : Tendsto (fun n => k * ∫ t in t1..t2, E n t) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => mul_nonneg k0.le (intervalIntegral.integral_nonneg t12 fun t _ =>
      nonneg n _ (fun i t => sq_nonneg _) t)) (fun n => ?_) (upper 1)
    rw [← integ, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on t12 (((Ec n).const_mul _).intervalIntegrable _ _)
      ((((Pc n).const_mul _).add continuous_const).intervalIntegrable _ _) fun t ht => ?_
    rw [one_mul]; exact (at_t n t ht).1
  have Alim : Tendsto (fun n => ∫ t in t1..t2, A n t) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => intervalIntegral.integral_nonneg t12 fun t _ =>
      nonneg n _ (fun i t => abs_nonneg _) t) (fun n => ?_) (upper 2)
    rw [← integ]
    exact intervalIntegral.integral_mono_on t12 ((Ac n).intervalIntegrable _ _)
      ((((Pc n).const_mul _).add continuous_const).intervalIntegrable _ _) fun t ht => (at_t n t ht).2
  have E0 : Tendsto (fun n => ∫ t in t1..t2, E n t) atTop (𝓝 0) := by
    have := Elim.const_mul (1/k)
    rw [mul_zero] at this
    exact this.congr fun n => by field_simp
  -- so the dissipation of the cubic identity vanishes
  have Dlim : Tendsto (fun n => ∫ t in t1..t2, Dn Φ (M n) (r n) (a n) t) atTop (𝓝 0) := by
    have bd : ∀ n, ‖∫ t in t1..t2, Dn Φ (M n) (r n) (a n) t‖
        ≤ (K/2) * (∫ t in t1..t2, A n t) + (2*K) * ∫ t in t1..t2, E n t := by
      intro n
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (((Ac n).const_mul _).intervalIntegrable _ _)
          (((Ec n).const_mul _).intervalIntegrable _ _)]
      refine intervalIntegral.norm_integral_le_of_norm_le t12 (Eventually.of_forall fun t ht => ?_)
        ((((Ac n).const_mul _).add ((Ec n).const_mul _)).intervalIntegrable _ _)
      have tI : t ∈ Icc t1 t2 := Ioc_subset_Icc_self ht
      rw [Real.norm_eq_abs]
      unfold Dn
      simp only [hA, hE]
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
      have iM := mem_range.1 hi
      rcases Nat.eq_zero_or_pos i with i0 | ip
      · subst i0; simp [wz]
      · have F := D.fin n
        have rb := F.rb i iM t tI
        have rb' := F.rb (i-1) (by omega) t tI
        have eK : |e n i t| ≤ 2*K := by
          have p := abs_le.1 rb'
          have q := abs_le.1 rb
          exact abs_le.2 ⟨by simp only [he]; linarith [p.1, q.2], by simp only [he]; linarith [p.2, q.1]⟩
        have x0 : (0:ℝ) ≤ (i:ℝ)/(M n) := by positivity
        have ph : |Φ t ((i:ℝ)/(M n)) * ((i:ℝ)/(M n))| ≤ w n i t := by
          rw [abs_mul, abs_of_nonneg x0]
          exact mul_le_mul_of_nonneg_right (p1 _ _) x0
        change |Φ t ((i:ℝ)/(M n)) * ((i:ℝ)/(M n))
          * (r n i t * ce n i t / 2 - r n i t * (e n i t)^2 / 2 - (e n i t)^3 / 3)| ≤ _
        have inner : |r n i t * ce n i t / 2 - r n i t * (e n i t)^2 / 2 - (e n i t)^3 / 3|
            ≤ K/2 * |ce n i t| + 2*K * (e n i t)^2 := by
          have a1 : |r n i t * ce n i t / 2| ≤ K/2 * |ce n i t| := by
            rw [abs_div, abs_two, abs_mul]
            have := mul_le_mul_of_nonneg_right rb (abs_nonneg (ce n i t))
            linarith
          have a2 : |r n i t * (e n i t)^2 / 2| ≤ K/2 * (e n i t)^2 := by
            rw [abs_div, abs_two, abs_mul, abs_of_nonneg (sq_nonneg (e n i t))]
            have := mul_le_mul_of_nonneg_right rb (sq_nonneg (e n i t))
            linarith
          have a3 : |(e n i t)^3 / 3| ≤ 2*K/3 * (e n i t)^2 := by
            rw [abs_div, abs_of_pos (three_pos : (0:ℝ) < 3), abs_pow]
            have h : |e n i t|^3 = |e n i t| * (e n i t)^2 := by rw [← sq_abs (e n i t)]; ring
            rw [h]
            have := mul_le_mul_of_nonneg_right eK (sq_nonneg (e n i t))
            linarith
          refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
          have := mul_nonneg K0 (sq_nonneg (e n i t))
          linarith
        rw [abs_mul]
        refine (mul_le_mul ph inner (abs_nonneg _) (w01 n i iM t).1).trans (le_of_eq ?_)
        ring
    refine squeeze_zero_norm bd ?_
    simpa using (Alim.const_mul (K/2)).add (E0.const_mul (2*K))
  have g := (g_lim D T).2
  have s0 := (prod_lim D T).2
  have := g.add Dlim
  rw [add_zero] at this
  exact tendsto_nhds_unique this s0

/-- **Lemma 13** of MAIN5.md (= (6) and (7)): p_N -> z in L^1 on (t1,t2) x (lo,hi), a test function supported there,
and the planner's equation for it.  No sign of c is used. -/
theorem lemma13 (D : Data t1 t2 lo hi K M r a z) (T : Test t1 t2 lo hi B L Φ Φt Φx)
    (planner : wk t1 t2 Φ Φt Φx z (fun v => v) (fun v => v^2/2) (fun _ => 0) = 0) :
    Tendsto (fun n => ∫ t in t1..t2, ∑ i ∈ range (M n), Φ t ((i:ℝ)/(M n)) * ((i:ℝ)/(M n))
        * ((2 * a n i t - (r n (i-1) t - r n i t)) * (r n (i-1) t - r n i t))) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ t in t1..t2, ∑ i ∈ range (M n), Φ t ((i:ℝ)/(M n)) * ((i:ℝ)/(M n))
        * (r n i t * (r n (i-1) t - r n i t)^2 / 2 + (r n (i-1) t - r n i t)^3 / 3
          - r n i t * ((2 * a n i t - (r n (i-1) t - r n i t)) * (r n (i-1) t - r n i t)) / 2)) atTop
      (𝓝 (wk t1 t2 Φ Φt Φx z (fun v => v^2/2) (fun v => v^3/3) (fun v => v^3/6))) := by
  have P := (prod_lim D T).1
  have Q := (prod_lim D T).2
  have G := (g_lim D T).2
  rw [planner, neg_zero] at P
  constructor
  · have := P.const_mul 2
    rw [mul_zero] at this
    refine this.congr fun n => ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [Pn, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  · have := G.sub Q
    rw [sub_zero] at this
    refine this.congr fun n => ?_
    rw [sub_add_cancel_left, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [Dn, ← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by ring

end

/-! ## the thin tube -/

/-- the inner integral over x, in the variable y = (x - sigma)/eps -/
lemma shrink {f : ℝ → ℝ} {s ε : ℝ} (e0 : 0 < ε) (l : 0 ≤ s - ε) (h : s + ε ≤ 1)
    (out : ∀ x, ε ≤ |x - s| → f x = 0) (fi : IntervalIntegrable f volume 0 1) :
    ∫ x in (0:ℝ)..1, f x = ∫ y in (-1:ℝ)..1, ε * f (s + ε*y) := by
  have sub : uIcc (s - ε) (s + ε) ⊆ uIcc (0:ℝ) 1 := by
    rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le zero_le_one]
    exact Icc_subset_Icc l h
  have mid : IntervalIntegrable f volume (s - ε) (s + ε) := fi.mono_set sub
  have left : IntervalIntegrable f volume 0 (s - ε) := fi.mono_set (by
    rw [Set.uIcc_of_le l, Set.uIcc_of_le zero_le_one]; exact Icc_subset_Icc le_rfl (by linarith))
  have right : IntervalIntegrable f volume (s + ε) 1 := fi.mono_set (by
    rw [Set.uIcc_of_le h, Set.uIcc_of_le zero_le_one]; exact Icc_subset_Icc (by linarith) le_rfl)
  have z1 : ∫ x in (0:ℝ)..(s - ε), f x = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)), intervalIntegral.integral_zero]
    intro x hx
    rw [Set.uIcc_of_le l] at hx
    exact out x (le_abs.2 (Or.inr (by linarith [hx.2])))
  have z2 : ∫ x in (s + ε)..1, f x = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)), intervalIntegral.integral_zero]
    intro x hx
    rw [Set.uIcc_of_le h] at hx
    exact out x (le_abs.2 (Or.inl (by linarith [hx.1])))
  have split : ∫ x in (0:ℝ)..1, f x = ∫ x in (s - ε)..(s + ε), f x := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (left.trans mid) right,
      ← intervalIntegral.integral_add_adjacent_intervals left mid, z1, z2, zero_add, add_zero]
  rw [split, intervalIntegral.integral_const_mul]
  have c := intervalIntegral.smul_integral_comp_add_mul (a := -1) (b := 1) f ε s
  rw [smul_eq_mul] at c
  rw [c]
  congr 1 <;> ring

/-- **the jump condition**: a weak balance on tubes around sigma gives, at almost every time,
sigma' (A(z_l) - A(z_r)) = sigma (B(z_l) - B(z_r)) -/
theorem jump {t1 t2 K c0 : ℝ} {Ks : ℝ≥0} {σ : ℝ → ℝ} {z : ℝ → ℝ → ℝ} {zl zr : ℝ → ℝ} {A Bf S : ℝ → ℝ}
    (t12 : t1 < t2) (c00 : 0 < c0) (lip : LipschitzWith Ks σ) (rg : ∀ t ∈ Icc t1 t2, σ t ∈ Icc c0 (1 - c0))
    (zm : Measurable (Function.uncurry z)) (zb : ∀ t x, |z t x| ≤ K)
    (hl : ∀ t ∈ Ioo t1 t2, Tendsto (z t) (𝓝[<] σ t) (𝓝 (zl t)))
    (hr : ∀ t ∈ Ioo t1 t2, Tendsto (z t) (𝓝[>] σ t) (𝓝 (zr t)))
    (Ac : Continuous A) (Bc : Continuous Bf) (Sc : Continuous S)
    {B : ℝ} {ψ ψd : ℝ → ℝ} (C : Cut t1 t2 B ψ ψd)
    (bal : ∀ ε, 0 < ε → ε ≤ c0/2 → weak t1 t2 σ ψ ψd ε z A Bf S = 0) :
    ∫ t in t1..t2, ψ t * (σ t * (Bf (zl t) - Bf (zr t)) - deriv σ t * (A (zl t) - A (zr t))) = 0 := by
  have K0 : 0 ≤ K := (abs_nonneg _).trans (zb 0 0)
  have B0 := C.B0
  obtain ⟨CA, hA⟩ := (isCompact_Icc (a := -K) (b := K)).exists_bound_of_continuousOn Ac.continuousOn
  obtain ⟨CB, hB⟩ := (isCompact_Icc (a := -K) (b := K)).exists_bound_of_continuousOn Bc.continuousOn
  obtain ⟨CS, hS⟩ := (isCompact_Icc (a := -K) (b := K)).exists_bound_of_continuousOn Sc.continuousOn
  have zi : ∀ t x, z t x ∈ Icc (-K) K := fun t x => abs_le.1 (zb t x)
  have CA0 : 0 ≤ CA := (norm_nonneg _).trans (hA _ (zi 0 0))
  have CB0 : 0 ≤ CB := (norm_nonneg _).trans (hB _ (zi 0 0))
  have CS0 : 0 ≤ CS := (norm_nonneg _).trans (hS _ (zi 0 0))
  set ε : ℕ → ℝ := fun n => c0/2 * (1/((n:ℝ)+1)) with hε
  have ε0 : ∀ n, 0 < ε n := fun n => mul_pos (half_pos c00) (by positivity)
  have εc : ∀ n, ε n ≤ c0/2 := fun n => by
    refine mul_le_of_le_one_right (half_pos c00).le ?_
    rw [div_le_one (by positivity)]
    have := Nat.cast_nonneg (α := ℝ) n
    linarith
  have εl : Tendsto ε atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (c0/2)
    simpa [hε] using this
  have T : ∀ n, Tube t1 t2 c0 (ε n) Ks σ := fun n => ⟨lip, rg, ε0 n, εc n⟩
  -- the integrand after the change of variables
  set H : ℕ → ℝ → ℝ → ℝ := fun n t y =>
    A (z t (σ t + ε n * y)) * (ψd t * chi y * ε n - ψ t * chi' y * deriv σ t)
      + (σ t + ε n * y) * Bf (z t (σ t + ε n * y)) * (ψ t * chi' y)
      - S (z t (σ t + ε n * y)) * (ψ t * chi y) * ε n with hH
  set G : ℕ → ℝ × ℝ → ℝ := fun n q => A (z q.1 q.2) * Phit σ ψ ψd (ε n) q.1 q.2
      + q.2 * Bf (z q.1 q.2) * Phix σ ψ (ε n) q.1 q.2 - S (z q.1 q.2) * Phi σ ψ (ε n) q.1 q.2 with hG
  have zmm : Measurable fun q : ℝ × ℝ => z q.1 q.2 := zm
  have Gm : ∀ n, Measurable (G n) := fun n => by
    obtain ⟨p, pt, px⟩ := Phi_meas C (T n)
    exact (((Ac.measurable.comp zmm).mul pt).add ((measurable_snd.mul (Bc.measurable.comp zmm)).mul px)).sub
      ((Sc.measurable.comp zmm).mul p)
  have mm : ∀ {u v U V : ℝ}, |u| ≤ U → |v| ≤ V → |u * v| ≤ U * V := fun hu hv => by
    rw [abs_mul]; exact mul_le_mul hu hv (abs_nonneg _) ((abs_nonneg _).trans hu)
  have Gb : ∀ n, ∀ q : ℝ × ℝ, q.2 ∈ Ioc (0:ℝ) 1 →
      |G n q| ≤ CA * (B + B * 4 * (Ks/(ε n))) + 1 * CB * (B * 4/(ε n)) + CS * B := by
    intro n q h2
    obtain ⟨b0, bt, bx⟩ := Phi_bd (T n) C q.1 q.2
    have q2 : |q.2| ≤ 1 := abs_le.2 ⟨by linarith [h2.1], h2.2⟩
    exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (mm (hA _ (zi _ _)) bt)
      (mm (mm q2 (hB _ (zi _ _))) bx))) (mm (hS _ (zi _ _)) b0))
  have Gi : ∀ n, Integrable (G n) (mu t1 t2) := fun n => mu_int (Gm n) fun q _ h2 => Gb n q h2
  -- the inner integral
  have change : ∀ n, ∀ t ∈ Icc t1 t2, ∫ x in (0:ℝ)..1, G n (t, x) = ∫ y in (-1:ℝ)..1, H n t y := by
    intro n t ht
    have rgt := rg t ht
    have e0 := ε0 n
    have ec := εc n
    have fi : IntervalIntegrable (fun x => G n (t, x)) volume 0 1 := by
      refine (intervalIntegrable_const (c := CA * (B + B * 4 * (Ks/(ε n))) + 1 * CB * (B * 4/(ε n)) + CS * B)).mono_fun'
        ((Gm n).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
      rw [uIoc_of_le zero_le_one] at hx
      exact Gb n (t, x) hx
    rw [shrink (s := σ t) e0 (by linarith [rgt.1]) (by linarith [rgt.2]) (fun x hx => ?_) fi]
    · refine intervalIntegral.integral_congr fun y _ => ?_
      have arg : (σ t + ε n * y - σ t)/(ε n) = y := by rw [add_sub_cancel_left, mul_div_cancel_left₀ _ e0.ne']
      have ne := e0.ne'
      simp only [hG, hH, Phi, Phit, Phix, arg]
      field_simp
    · have big : 1 ≤ |(x - σ t)/(ε n)| := by
        rw [abs_div, abs_of_pos e0, one_le_div e0]; exact hx
      have c := chi_out big
      simp only [hG, Phi, Phit, Phix, c.1, c.2]
      ring
  set I : ℕ → ℝ → ℝ := fun n t => ∫ y in (-1:ℝ)..1, H n t y with hI
  have zero : ∀ n, ∫ t in t1..t2, I n t = 0 := by
    intro n
    have w := bal (ε n) (ε0 n) (εc n)
    unfold weak at w
    change ∫ q, G n q ∂(mu t1 t2) = 0 at w
    rw [mu_iter t12.le (Gi n)] at w
    rw [← w]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le t12.le] at ht
    exact (change n t ht).symm
  -- the bound, uniform in n
  set c1 : ℝ := c0/2 with hc1
  set bd : ℝ := CA * (B * 1 * c1 + B * 4 * Ks) + (1 + c1) * CB * (B * 4) + CS * (B * 1) * c1 with hbd
  have Hb : ∀ n, ∀ t ∈ Icc t1 t2, ∀ y ∈ Icc (-1:ℝ) 1, |H n t y| ≤ bd := by
    intro n t ht y hy
    have rgt := rg t ht
    have c := chi_bd y
    have ca : |chi y| ≤ 1 := by rw [abs_of_nonneg c.1]; exact c.2
    have eb : |ε n| ≤ c1 := by rw [abs_of_pos (ε0 n)]; exact εc n
    have sb : |deriv σ t| ≤ Ks := (T n).dσ t
    have xb : |σ t + ε n * y| ≤ 1 + c1 := by
      refine (abs_add_le _ _).trans (add_le_add (abs_le.2 ⟨by linarith [rgt.1], by linarith [rgt.2]⟩) ?_)
      have := mm eb (abs_le.2 ⟨hy.1, hy.2⟩)
      rwa [mul_one] at this
    have p1 : |ψd t * chi y * ε n - ψ t * chi' y * deriv σ t| ≤ B * 1 * c1 + B * 4 * Ks :=
      (abs_sub _ _).trans (add_le_add (mm (mm (C.bd t) ca) eb) (mm (mm (C.b t) (chi'_bd y)) sb))
    simp only [hH]
    exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (mm (hA _ (zi _ _)) p1)
      (mm (mm xb (hB _ (zi _ _))) (mm (C.b t) (chi'_bd y))))) (mm (mm (hS _ (zi _ _)) (mm (C.b t) ca)) eb))
  have Hm : ∀ n, Measurable fun q : ℝ × ℝ => H n q.1 q.2 := by
    intro n
    have pos : Measurable fun q : ℝ × ℝ => σ q.1 + ε n * q.2 :=
      (lip.continuous.measurable.comp measurable_fst).add (measurable_const.mul measurable_snd)
    have zz : Measurable fun q : ℝ × ℝ => z q.1 (σ q.1 + ε n * q.2) := zm.comp (measurable_fst.prodMk pos)
    have p := (C.cont.measurable.comp measurable_fst : Measurable fun q : ℝ × ℝ => ψ q.1)
    have pd := (C.dc.measurable.comp measurable_fst : Measurable fun q : ℝ × ℝ => ψd q.1)
    have c := (chi_cont.measurable.comp measurable_snd : Measurable fun q : ℝ × ℝ => chi q.2)
    have c' := (chi'_cont.measurable.comp measurable_snd : Measurable fun q : ℝ × ℝ => chi' q.2)
    have d : Measurable fun q : ℝ × ℝ => deriv σ q.1 := (measurable_deriv σ).comp measurable_fst
    exact (((Ac.measurable.comp zz).mul (((pd.mul c).mul measurable_const).sub ((p.mul c').mul d))).add
      ((pos.mul (Bc.measurable.comp zz)).mul (p.mul c'))).sub
      (((Sc.measurable.comp zz).mul (p.mul c)).mul measurable_const)
  -- the limit at a fixed time
  set J : ℝ → ℝ := fun t => ψ t * (σ t * (Bf (zl t) - Bf (zr t)) - deriv σ t * (A (zl t) - A (zr t))) with hJ
  have inner : ∀ t ∈ Ioo t1 t2, Tendsto (fun n => I n t) atTop (𝓝 (J t)) := by
    intro t ht
    have tI : t ∈ Icc t1 t2 := Ioo_subset_Icc_self ht
    set Lm : ℝ → ℝ := fun w => ψ t * (σ t * Bf w - deriv σ t * A w) with hLm
    set h : ℝ → ℝ := fun y => if y < 0 then Lm (zl t) * chi' y else Lm (zr t) * chi' y with hh
    have lim : Tendsto (fun n => I n t) atTop (𝓝 (∫ y in (-1:ℝ)..1, h y)) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => bd)
        (Eventually.of_forall fun n => ((Hm n).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
        (Eventually.of_forall fun n => Eventually.of_forall fun y hy => ?_) intervalIntegrable_const ?_
      · rw [uIoc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hy
        exact Hb n t tI y (Ioc_subset_Icc_self hy)
      · have n0 : ∀ᵐ y ∂(volume : Measure ℝ), y ≠ 0 := by rw [ae_iff]; simp
        filter_upwards [n0] with y y0 _
        have posl : Tendsto (fun n => σ t + ε n * y) atTop (𝓝 (σ t)) := by
          have := (εl.mul_const y).const_add (σ t)
          simpa using this
        have val : ∀ w : ℝ, Tendsto (fun n => z t (σ t + ε n * y)) atTop (𝓝 w) →
            Tendsto (fun n => H n t y) atTop (𝓝 (Lm w * chi' y)) := by
          intro w hw
          have a := (Ac.tendsto w).comp hw
          have b := (Bc.tendsto w).comp hw
          have s := (Sc.tendsto w).comp hw
          have p1 : Tendsto (fun n => ψd t * chi y * ε n - ψ t * chi' y * deriv σ t) atTop
              (𝓝 (ψd t * chi y * 0 - ψ t * chi' y * deriv σ t)) := (εl.const_mul _).sub_const _
          have := ((a.mul p1).add ((posl.mul b).mul_const (ψ t * chi' y))).sub ((s.mul_const (ψ t * chi y)).mul εl)
          have e : Lm w * chi' y = A w * (ψd t * chi y * 0 - ψ t * chi' y * deriv σ t)
              + σ t * Bf w * (ψ t * chi' y) - S w * (ψ t * chi y) * 0 := by
            simp only [hLm]; ring
          rw [e]
          exact this
        rcases lt_or_gt_of_ne y0 with c | c
        · have : h y = Lm (zl t) * chi' y := if_pos c
          rw [this]
          refine val _ ((hl t ht).comp (tendsto_nhdsWithin_iff.2 ⟨posl, Eventually.of_forall fun n => ?_⟩))
          have := mul_neg_of_pos_of_neg (ε0 n) c
          exact mem_Iio.2 (by linarith)
        · have : h y = Lm (zr t) * chi' y := if_neg (not_lt.2 c.le)
          rw [this]
          refine val _ ((hr t ht).comp (tendsto_nhdsWithin_iff.2 ⟨posl, Eventually.of_forall fun n => ?_⟩))
          have := mul_pos (ε0 n) c
          exact mem_Ioi.2 (by linarith)
    have value : ∫ y in (-1:ℝ)..1, h y = J t := by
      have part : ∀ (u v w : ℝ), (∀ᵐ y ∂volume, y ∈ uIoc u v → w * chi' y = h y) →
          IntervalIntegrable h volume u v ∧ ∫ y in u..v, h y = w * (chi v - chi u) := by
        intro u v w ae
        have ci : IntervalIntegrable (fun y => w * chi' y) volume u v :=
          (continuous_const.mul chi'_cont).intervalIntegrable _ _
        refine ⟨ci.congr_ae ((ae_restrict_iff' measurableSet_uIoc).2 ae), ?_⟩
        rw [← intervalIntegral.integral_congr_ae ae, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => chi_der y) (chi'_cont.intervalIntegrable _ _)]
      have left := part (-1) 0 (Lm (zl t)) (by
        have n0 : ∀ᵐ y ∂(volume : Measure ℝ), y ≠ 0 := by rw [ae_iff]; simp
        filter_upwards [n0] with y y0 hy
        rw [uIoc_of_le (by norm_num : (-1:ℝ) ≤ 0)] at hy
        exact (if_pos (lt_of_le_of_ne hy.2 y0)).symm)
      have right := part 0 1 (Lm (zr t)) (Eventually.of_forall fun y hy => by
        rw [uIoc_of_le zero_le_one] at hy
        exact (if_neg (not_lt.2 hy.1.le)).symm)
      rw [← intervalIntegral.integral_add_adjacent_intervals left.1 right.1, left.2, right.2]
      have c0' : chi 0 = 1 := by simp [chi]
      have c1' : chi 1 = 0 := (chi_out (by rw [abs_one])).1
      have c2' : chi (-1) = 0 := (chi_out (by rw [abs_neg, abs_one])).1
      rw [c0', c1', c2']
      simp only [hLm, hJ]; ring
    rwa [value] at lim
  have outer : Tendsto (fun n => ∫ t in t1..t2, I n t) atTop (𝓝 (∫ t in t1..t2, J t)) := by
    have m : ∀ n, AEStronglyMeasurable (I n) (volume.restrict (Ι t1 t2)) := by
      intro n
      have s : StronglyMeasurable fun t => ∫ y, H n t y ∂(volume.restrict (Ioc (-1:ℝ) 1)) :=
        (Hm n).stronglyMeasurable.integral_prod_right'
      have e : I n = fun t => ∫ y, H n t y ∂(volume.restrict (Ioc (-1:ℝ) 1)) := by
        funext t
        exact intervalIntegral.integral_of_le (by norm_num)
      rw [e]; exact s.aestronglyMeasurable
    have ends : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ t2 := by rw [ae_iff]; simp
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => bd * 2)
      (Eventually.of_forall m) (Eventually.of_forall fun n => Eventually.of_forall fun t ht => ?_)
      intervalIntegrable_const ?_
    · rw [uIoc_of_le t12.le] at ht
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := -1) (b := 1) (f := H n t) (C := bd)
        (fun y hy => by
          rw [uIoc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hy
          rw [Real.norm_eq_abs]
          exact Hb n t (Ioc_subset_Icc_self ht) y (Ioc_subset_Icc_self hy))
      have two : |(1:ℝ) - -1| = 2 := by norm_num
      rw [two] at this
      exact this
    · filter_upwards [ends] with t ne ht
      rw [uIoc_of_le t12.le] at ht
      exact inner t ⟨ht.1, lt_of_le_of_ne ht.2 ne⟩
  have : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 (∫ t in t1..t2, J t)) := outer.congr zero
  exact tendsto_nhds_unique this tendsto_const_nhds

/-! ## the contradiction -/

/-- a smooth function with compact support in (t1,t2) as a Cut -/
lemma cut_of_smooth {t1 t2 : ℝ} {g : ℝ → ℝ} (gd : ContDiff ℝ ∞ g) (gs : HasCompactSupport g)
    (sub : tsupport g ⊆ Ioo t1 t2) : ∃ B, Cut t1 t2 B g (deriv g) := by
  have dc : Continuous (deriv g) := gd.continuous_deriv (by exact_mod_cast le_top)
  obtain ⟨B1, h1⟩ := gs.exists_bound_of_continuous gd.continuous
  obtain ⟨B2, h2⟩ := gs.deriv.exists_bound_of_continuous dc
  have z : ∀ t, t ∉ Ioo t1 t2 → g t = 0 := fun t ht => image_eq_zero_of_notMem_tsupport fun c => ht (sub c)
  refine ⟨max B1 B2, fun t => (gd.differentiable (by simp) t).hasDerivAt, dc,
    fun t => ?_, fun t => ?_, z _ (fun c => lt_irrefl _ c.1), z _ (fun c => lt_irrefl _ c.2)⟩
  · rw [← Real.norm_eq_abs]; exact (h1 t).trans (le_max_left _ _)
  · rw [← Real.norm_eq_abs]; exact (h2 t).trans (le_max_right _ _)

/-- a nonnegative smooth function with compact support in (t1,t2) which dominates a given one -/
lemma dominate {t1 t2 B : ℝ} {g : ℝ → ℝ} (t12 : t1 < t2) (gs : HasCompactSupport g)
    (sub : tsupport g ⊆ Ioo t1 t2) (gb : ∀ t, |g t| ≤ B) :
    ∃ B0 ψ0 ψ0d, Cut t1 t2 B0 ψ0 ψ0d ∧ ∀ t, |g t| ≤ ψ0 t := by
  have B0 : 0 ≤ B := (abs_nonneg _).trans (gb 0)
  set c := (t1 + t2)/2 with hc
  set h := (t2 - t1)/2 with hh
  have h0 : 0 < h := by rw [hh]; linarith
  have ball : Ioo t1 t2 = Metric.ball c h := by
    rw [Real.ball_eq_Ioo]; congr 1 <;> (rw [hc, hh]; ring)
  have K : IsCompact (tsupport g) := gs
  obtain ⟨ρ, ρ0, hρ⟩ : ∃ ρ ∈ Ioo (0:ℝ) h, tsupport g ⊆ Metric.closedBall c ρ := by
    rw [ball] at sub
    obtain ⟨ρ, ρ1, ρ2⟩ := exists_pos_lt_subset_ball h0 (isClosed_tsupport g) sub
    exact ⟨ρ, ρ1, ρ2.trans Metric.ball_subset_closedBall⟩
  let b : ContDiffBump c := ⟨ρ, (ρ + h)/2, ρ0.1, by linarith [ρ0.2]⟩
  have bs : ContDiff ℝ ∞ fun t => B * b t := contDiff_const.mul b.contDiff
  have bc : HasCompactSupport fun t => B * b t := b.hasCompactSupport.mul_left
  have bsub : tsupport (fun t => B * b t) ⊆ Ioo t1 t2 := by
    refine (tsupport_mul_subset_right (f := fun _ => B) (g := fun t => b t)).trans ?_
    rw [b.tsupport_eq, ball]
    exact Metric.closedBall_subset_ball (show (ρ + h)/2 < h by linarith [ρ0.2])
  obtain ⟨B1, cut⟩ := cut_of_smooth bs bc bsub
  refine ⟨B1, _, _, cut, fun t => ?_⟩
  by_cases m : t ∈ tsupport g
  · rw [b.one_of_mem_closedBall (hρ m), mul_one]; exact gb t
  · rw [image_eq_zero_of_notMem_tsupport m, abs_zero]
    exact mul_nonneg B0 b.nonneg

/-- **SHARP.md, section 3.**  The finite identities (2), the sign of Lemma 3, a Lipschitz curve sigma inside
(0,1) across which z has two different one-sided values, and the planner's weak equation z_t + (x z^2/2)_x = 0 on
tubes around sigma: then p_N = r + a cannot converge to z in L^1 of the window. -/
theorem no_convergence {t1 t2 K c0 : ℝ} {Ks : ℝ≥0} {σ zl zr : ℝ → ℝ} {M : ℕ → ℕ} {r a : ℕ → ℕ → ℝ → ℝ}
    {z : ℝ → ℝ → ℝ} (D : Data t1 t2 0 1 K M r a z) (S : Sign t1 t2 M r a)
    (c00 : 0 < c0) (lip : LipschitzWith Ks σ) (rg : ∀ t ∈ Icc t1 t2, σ t ∈ Icc c0 (1 - c0))
    (hl : ∀ t ∈ Ioo t1 t2, Tendsto (z t) (𝓝[<] σ t) (𝓝 (zl t)))
    (hr : ∀ t ∈ Ioo t1 t2, Tendsto (z t) (𝓝[>] σ t) (𝓝 (zr t)))
    (ne : ∀ t ∈ Ioo t1 t2, zl t ≠ zr t)
    (planner : ∀ B ψ ψd, Cut t1 t2 B ψ ψd → ∀ ε, 0 < ε → ε ≤ c0/2 →
      weak t1 t2 σ ψ ψd ε z (fun v => v) (fun v => v^2/2) (fun _ => 0) = 0) : False := by
  have t12 := D.t12
  -- the one-sided values are measurable
  have meas : ∀ (w : ℝ → ℝ) (side : ℝ), (∀ t ∈ Ioo t1 t2,
      Tendsto (fun n : ℕ => z t (σ t + side * (1/((n:ℝ)+1)))) atTop (𝓝 (w t))) →
      AEStronglyMeasurable w (volume.restrict (Ioo t1 t2)) := by
    intro w side h
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun (n : ℕ) t => z t (σ t + side * (1/((n:ℝ)+1)))) (fun n => ?_) ?_
    · exact (D.zm.comp (measurable_id.prodMk (lip.continuous.measurable.add measurable_const))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using h t ht
  have seq : ∀ (t side : ℝ), Tendsto (fun n : ℕ => σ t + side * (1/((n:ℝ)+1))) atTop (𝓝 (σ t)) := by
    intro t side
    have := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul side).const_add (σ t)
    simpa using this
  have ml : AEStronglyMeasurable zl (volume.restrict (Ioo t1 t2)) := by
    refine meas zl (-1) fun t ht => (hl t ht).comp (tendsto_nhdsWithin_iff.2 ⟨seq t _, Eventually.of_forall fun n => ?_⟩)
    have : (0:ℝ) < 1/((n:ℝ)+1) := by positivity
    exact mem_Iio.2 (by linarith)
  have mr : AEStronglyMeasurable zr (volume.restrict (Ioo t1 t2)) := by
    refine meas zr 1 fun t ht => (hr t ht).comp (tendsto_nhdsWithin_iff.2 ⟨seq t _, Eventually.of_forall fun n => ?_⟩)
    have : (0:ℝ) < 1/((n:ℝ)+1) := by positivity
    exact mem_Ioi.2 (by linarith)
  have zlb : ∀ t ∈ Ioo t1 t2, zl t ∈ Icc (-K) K := fun t ht =>
    isClosed_Icc.mem_of_tendsto (hl t ht) (Eventually.of_forall fun x => abs_le.1 (D.zb t x))
  have zrb : ∀ t ∈ Ioo t1 t2, zr t ∈ Icc (-K) K := fun t ht =>
    isClosed_Icc.mem_of_tendsto (hr t ht) (Eventually.of_forall fun x => abs_le.1 (D.zb t x))
  -- the two jump conditions
  have vanish : ∀ (A Bf : ℝ → ℝ), Continuous A → Continuous Bf →
      (∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ Ioo t1 t2 →
        ∫ t in t1..t2, g t * (σ t * (Bf (zl t) - Bf (zr t)) - deriv σ t * (A (zl t) - A (zr t))) = 0) →
      ∀ᵐ t, t ∈ Ioo t1 t2 → σ t * (Bf (zl t) - Bf (zr t)) - deriv σ t * (A (zl t) - A (zr t)) = 0 := by
    intro A Bf Ac Bc h
    set F : ℝ → ℝ := fun t => σ t * (Bf (zl t) - Bf (zr t)) - deriv σ t * (A (zl t) - A (zr t)) with hF
    have Fm : AEStronglyMeasurable F (volume.restrict (Ioo t1 t2)) := by
      have s : AEStronglyMeasurable σ (volume.restrict (Ioo t1 t2)) := lip.continuous.aestronglyMeasurable
      have d : AEStronglyMeasurable (deriv σ) (volume.restrict (Ioo t1 t2)) :=
        (measurable_deriv σ).aestronglyMeasurable
      exact (s.mul ((Bc.comp_aestronglyMeasurable ml).sub (Bc.comp_aestronglyMeasurable mr))).sub
        (d.mul ((Ac.comp_aestronglyMeasurable ml).sub (Ac.comp_aestronglyMeasurable mr)))
    obtain ⟨CA, hA⟩ := (isCompact_Icc (a := -K) (b := K)).exists_bound_of_continuousOn Ac.continuousOn
    obtain ⟨CB, hB⟩ := (isCompact_Icc (a := -K) (b := K)).exists_bound_of_continuousOn Bc.continuousOn
    have Fi : IntegrableOn F (Ioo t1 t2) := by
      have : IsFiniteMeasure (volume.restrict (Ioo t1 t2)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
      refine Integrable.of_bound Fm (1 * (CB + CB) + Ks * (CA + CA)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have rgt := rg t (Ioo_subset_Icc_self ht)
      have s1 : ‖σ t‖ ≤ 1 := by
        rw [Real.norm_eq_abs]; exact abs_le.2 ⟨by linarith [rgt.1], by linarith [rgt.2]⟩
      have s2 : ‖deriv σ t‖ ≤ Ks := norm_deriv_le_of_lipschitz lip
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul]
        exact mul_le_mul s1 ((norm_sub_le _ _).trans (add_le_add (hB _ (zlb t ht)) (hB _ (zrb t ht))))
          (norm_nonneg _) zero_le_one
      · rw [norm_mul]
        exact mul_le_mul s2 ((norm_sub_le _ _).trans (add_le_add (hA _ (zlb t ht)) (hA _ (zrb t ht))))
          (norm_nonneg _) Ks.coe_nonneg
    refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero Fi.locallyIntegrableOn fun g gd gs sub => ?_
    have out : ∀ t, t ∉ Ioc t1 t2 → g t • F t = 0 := fun t ht => by
      have : g t = 0 := image_eq_zero_of_notMem_tsupport fun c => ht (Ioo_subset_Ioc_self (sub c))
      rw [this, zero_smul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero out, ← intervalIntegral.integral_of_le t12.le]
    exact h g gd gs sub
  have J1 : ∀ᵐ t, t ∈ Ioo t1 t2 →
      σ t * ((zl t)^2/2 - (zr t)^2/2) - deriv σ t * (zl t - zr t) = 0 := by
    refine vanish (fun v => v) (fun v => v^2/2) continuous_id (by fun_prop) fun g gd gs sub => ?_
    obtain ⟨B, C⟩ := cut_of_smooth gd gs sub
    exact jump (A := fun v => v) (Bf := fun v => v^2/2) (S := fun _ => 0) t12 c00 lip rg D.zm D.zb hl hr
      continuous_id (by fun_prop) continuous_const C (planner B _ _ C)
  have J2 : ∀ᵐ t, t ∈ Ioo t1 t2 →
      σ t * ((zl t)^3/3 - (zr t)^3/3) - deriv σ t * ((zl t)^2/2 - (zr t)^2/2) = 0 := by
    refine vanish (fun v => v^2/2) (fun v => v^3/3) (by fun_prop) (by fun_prop) fun g gd gs sub => ?_
    obtain ⟨B, C⟩ := cut_of_smooth gd gs sub
    obtain ⟨B0, ψ0, ψ0d, C0, dom⟩ := dominate t12 gs sub C.b
    refine jump (A := fun v => v^2/2) (Bf := fun v => v^3/3) (S := fun v => v^3/6) t12 c00 lip rg D.zm D.zb hl hr
      (by fun_prop) (by fun_prop) (by fun_prop) C
      (fun ε e0 ec => ?_)
    have D' : Data t1 t2 (c0/2) (1 - c0/2) K M r a z := by
      refine ⟨D.t12, D.K0, D.fin, D.Mlim, D.zm, D.zb, ?_⟩
      refine squeeze_zero (fun n => integral_nonneg fun q => Set.indicator_nonneg (fun _ _ => abs_nonneg _) q)
        (fun n => ?_) D.conv
      have zi : Integrable (fun q : ℝ × ℝ => |hat (M n) (r n) q + hat (M n) (a n) q - z q.1 q.2|) (mu t1 t2) := by
        have m : Measurable fun q : ℝ × ℝ => z q.1 q.2 := D.zm
        refine mu_int (C := K + K + K) (((hat_meas (D.fin n).rc).add (hat_meas (D.fin n).ac)).sub m).abs
          fun q h1 _ => ?_
        rw [abs_abs]
        have h := (D.fin n).ab _ (idx_lt (D.fin n).M0 q.2) _ h1
        have rb := (D.fin n).rb _ (idx_lt (D.fin n).M0 q.2) _ h1
        refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add rb ?_)) (D.zb _ _))
        exact abs_le.2 ⟨by unfold hat; linarith [h.1, h.2], h.2⟩
      refine integral_mono (on_int zi) (on_int zi) fun q => ?_
      have sub : {q : ℝ × ℝ | q.2 ∈ Ioc (c0/2) (1 - c0/2)} ⊆ {q : ℝ × ℝ | q.2 ∈ Ioc (0:ℝ) 1} :=
        fun p hp => ⟨lt_trans (half_pos c00) hp.1, le_trans hp.2 (by linarith)⟩
      exact Set.indicator_le_indicator_of_subset sub (fun _ => abs_nonneg _) q
    obtain ⟨B1, L1, T1⟩ := tube_test c00 C ⟨lip, rg, e0, ec⟩
    obtain ⟨B2, L2, T2⟩ := tube_test c00 C0 ⟨lip, rg, e0, ec⟩
    refine cubic D' S T1 T2 (fun t x => ?_) (planner B0 _ _ C0 ε e0 ec)
    unfold Phi; rw [abs_mul, abs_of_nonneg (chi_bd _).1]
    exact mul_le_mul_of_nonneg_right (dom t) (chi_bd _).1
  -- and they are incompatible
  have no : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ Ioo t1 t2 := by
    filter_upwards [J1, J2] with t h1 h2 ht
    have a := h1 ht
    have b := h2 ht
    have s0 : 0 < σ t := lt_of_lt_of_le c00 (rg t (Ioo_subset_Icc_self ht)).1
    have j : zl t - zr t ≠ 0 := sub_ne_zero.2 (ne t ht)
    have v : deriv σ t = σ t * (zl t + zr t)/2 := by
      have e : (zl t - zr t) * (σ t * (zl t + zr t)/2 - deriv σ t) = 0 := by linear_combination a
      have := (mul_eq_zero.1 e).resolve_left j
      linarith
    rw [v] at b
    have e : σ t * (zl t - zr t)^3 = 0 := by linear_combination 12 * b
    rcases mul_eq_zero.1 e with c | c
    · exact s0.ne' c
    · exact j (pow_eq_zero_iff (n := 3) (by norm_num) |>.1 c)
  have m0 : volume (Ioo t1 t2) = 0 := by
    have := ae_iff.1 no
    simpa only [not_not, setOf_mem_eq] using this
  rw [volume_Ioo, ENNReal.ofReal_eq_zero] at m0
  linarith

/-! ## the planner's equation in the form of L9's PLAN.jump_window: every Lipschitz test function -/

lemma tube_of_lip {t1 t2 c0 ε B : ℝ} {Ks : ℝ≥0} {σ ψ ψd : ℝ → ℝ} {z : ℝ → ℝ → ℝ} (t12 : t1 < t2) (c00 : 0 < c0)
    (C : Cut t1 t2 B ψ ψd) (T : Tube t1 t2 c0 ε Ks σ)
    (planner : ∀ (Φ : ℝ × ℝ → ℝ) (L : ℝ≥0) (c : ℝ), 0 < c → c ≤ 1/2 → LipschitzWith L Φ →
      (∀ q, q ∉ Icc t1 t2 ×ˢ Icc c (1 - c) → Φ q = 0) →
      ∫ q, (z q.1 q.2 * fderiv ℝ Φ q (1,0) + q.2 * (z q.1 q.2)^2/2 * fderiv ℝ Φ q (0,1)) ∂(mu t1 t2) = 0) :
    weak t1 t2 σ ψ ψd ε z (fun v => v) (fun v => v^2/2) (fun _ => 0) = 0 := by
  have B0 := C.B0
  have e0 := T.e0
  have ec := T.ec
  have r1 := T.rg t1 ⟨le_rfl, t12.le⟩
  have c01 : c0 ≤ 1/2 := by linarith [r1.1, r1.2]
  set cl : ℝ → ℝ := fun t => max t1 (min t t2) with hcl
  set Φ : ℝ × ℝ → ℝ := fun q => ψ (cl q.1) * chi ((q.2 - σ q.1)/ε) with hΦ
  have inside : ∀ t ∈ Icc t1 t2, cl t = t := fun t ht => by
    simp only [hcl]; rw [min_eq_left ht.2, max_eq_right ht.1]
  have ψl : LipschitzWith B.toNNReal ψ := by
    refine lipschitzWith_of_nnnorm_deriv_le (fun t => (C.der t).differentiableAt) fun t => ?_
    rw [(C.der t).deriv, ← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs, Real.coe_toNNReal _ B0]
    exact C.bd t
  have al : LipschitzWith 1 fun q : ℝ × ℝ => cl q.1 := (LipschitzWith.prod_fst.min_const t2).const_max t1
  set L : ℝ := B * (4/ε * (1 + Ks)) + B with hL
  have L0 : 0 ≤ L := by rw [hL]; positivity
  have lip : LipschitzWith L.toNNReal Φ := by
    refine LipschitzWith.of_dist_le_mul fun p q => ?_
    rw [Real.coe_toNNReal _ L0]
    have d0 : 0 ≤ dist p q := dist_nonneg
    have d1 : |p.1 - q.1| ≤ dist p q := by rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_left _ _
    have d2 : |p.2 - q.2| ≤ dist p q := by rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_right _ _
    have f : |ψ (cl p.1) - ψ (cl q.1)| ≤ B * dist p q := by
      have a := ψl.dist_le_mul (cl p.1) (cl q.1)
      have b := al.dist_le_mul p q
      rw [Real.coe_toNNReal _ B0] at a
      rw [NNReal.coe_one, one_mul] at b
      rw [← Real.dist_eq]
      exact a.trans (mul_le_mul_of_nonneg_left b B0)
    have g : |chi ((p.2 - σ p.1)/ε) - chi ((q.2 - σ q.1)/ε)| ≤ 4/ε * (1 + Ks) * dist p q := by
      refine (chi_lip _ _).trans ?_
      have e : (p.2 - σ p.1)/ε - (q.2 - σ q.1)/ε = ((p.2 - q.2) - (σ p.1 - σ q.1))/ε := by ring
      rw [e, abs_div, abs_of_pos e0]
      have s := T.lip.dist_le_mul p.1 q.1
      rw [Real.dist_eq, Real.dist_eq] at s
      have h : |(p.2 - q.2) - (σ p.1 - σ q.1)| ≤ (1 + Ks) * dist p q := by
        refine (abs_sub _ _).trans ?_
        have := s.trans (mul_le_mul_of_nonneg_left d1 Ks.coe_nonneg)
        linarith
      have := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h e0.le) (show (0:ℝ) ≤ 4 by norm_num)
      exact this.trans (le_of_eq (by ring))
    have e : Φ p - Φ q = ψ (cl p.1) * (chi ((p.2 - σ p.1)/ε) - chi ((q.2 - σ q.1)/ε))
        + (ψ (cl p.1) - ψ (cl q.1)) * chi ((q.2 - σ q.1)/ε) := by simp only [hΦ]; ring
    rw [Real.dist_eq, e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have c := chi_bd ((q.2 - σ q.1)/ε)
    have h1 := mul_le_mul (C.b (cl p.1)) g (abs_nonneg _) B0
    have h2 := mul_le_mul f (show |chi ((q.2 - σ q.1)/ε)| ≤ 1 by rw [abs_of_nonneg c.1]; exact c.2)
      (abs_nonneg _) (mul_nonneg B0 d0)
    refine (add_le_add h1 h2).trans (le_of_eq ?_)
    rw [hL]; ring
  have out : ∀ q, q ∉ Icc t1 t2 ×ˢ Icc (c0/2) (1 - c0/2) → Φ q = 0 := by
    intro q hq
    by_cases ht : q.1 ∈ Icc t1 t2
    swap
    · have : ψ (cl q.1) = 0 := by
        rcases le_total q.1 t1 with c | c
        · have : cl q.1 = t1 := by simp only [hcl]; rw [max_eq_left ((min_le_left _ _).trans c)]
          rw [this, C.left]
        · have c2 : t2 ≤ q.1 := le_of_not_ge fun d => ht ⟨c, d⟩
          have : cl q.1 = t2 := by simp only [hcl]; rw [min_eq_right c2, max_eq_right t12.le]
          rw [this, C.right]
      simp only [hΦ, this, zero_mul]
    · have hx : q.2 ∉ Icc (c0/2) (1 - c0/2) := fun h => hq ⟨ht, h⟩
      have r := T.rg q.1 ht
      have big : 1 ≤ |(q.2 - σ q.1)/ε| := by
        rw [abs_div, abs_of_pos e0, one_le_div e0]
        rcases lt_or_ge q.2 (c0/2) with c | c
        · exact le_abs.2 (Or.inr (by linarith [r.1]))
        · have : 1 - c0/2 < q.2 := not_le.1 fun d => hx ⟨c, d⟩
          exact le_abs.2 (Or.inl (by linarith [r.2]))
      simp only [hΦ, (chi_out big).1, mul_zero]
  have key := planner Φ L.toNNReal (c0/2) (half_pos c00) (by linarith) lip out
  refine Eq.trans ?_ key
  unfold weak wk
  refine integral_congr_ae ?_
  have good : ∀ᵐ t ∂(volume.restrict (Ioc t1 t2)), DifferentiableAt ℝ σ t ∧ t ∈ Ioo t1 t2 := by
    have d : ∀ᵐ t ∂(volume : Measure ℝ), DifferentiableAt ℝ σ t := T.lip.ae_differentiableAt_real
    have n : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ t2 := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_of_ae d, ae_restrict_of_ae n, ae_restrict_mem measurableSet_Ioc] with t a b c
    exact ⟨a, c.1, lt_of_le_of_ne c.2 b⟩
  have good' : ∀ᵐ q ∂(mu t1 t2), DifferentiableAt ℝ σ q.1 ∧ q.1 ∈ Ioo t1 t2 := by
    unfold mu
    exact Measure.quasiMeasurePreserving_fst.ae good
  filter_upwards [good'] with q hq
  obtain ⟨d, tI⟩ := hq
  set F : ℝ × ℝ → ℝ := fun p => ψ p.1 * chi ((p.2 - σ p.1)/ε) with hF
  have eq : Φ =ᶠ[𝓝 q] F := by
    have : ∀ᶠ p : ℝ × ℝ in 𝓝 q, p.1 ∈ Ioo t1 t2 :=
      continuous_fst.continuousAt.preimage_mem_nhds (Ioo_mem_nhds tI.1 tI.2)
    filter_upwards [this] with p hp
    simp only [hΦ, hF, inside p.1 (Ioo_subset_Icc_self hp)]
  have Fd : DifferentiableAt ℝ F q := by
    have a : DifferentiableAt ℝ (fun p : ℝ × ℝ => ψ p.1) q :=
      DifferentiableAt.comp (g := ψ) (f := Prod.fst) q (C.der q.1).differentiableAt differentiableAt_fst
    have s : DifferentiableAt ℝ (fun p : ℝ × ℝ => σ p.1) q :=
      DifferentiableAt.comp (g := σ) (f := Prod.fst) q d differentiableAt_fst
    have arg : DifferentiableAt ℝ (fun p : ℝ × ℝ => (p.2 - σ p.1)/ε) q := by
      simp only [div_eq_mul_inv]
      exact (differentiableAt_snd.sub s).mul_const _
    have b : DifferentiableAt ℝ (fun p : ℝ × ℝ => chi ((p.2 - σ p.1)/ε)) q :=
      DifferentiableAt.comp (g := chi) (f := fun p : ℝ × ℝ => (p.2 - σ p.1)/ε) q (chi_der _).differentiableAt arg
    exact a.mul b
  have dt : fderiv ℝ Φ q (1,0) = Phit σ ψ ψd ε q.1 q.2 := by
    rw [eq.fderiv_eq]
    have h : HasDerivAt (fun s => F (s, q.2)) (fderiv ℝ F q (1,0)) q.1 := by
      have := HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, q.2)) q.1 Fd.hasFDerivAt
        ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))
      exact this
    exact h.unique (Phi_t C T q.2 d)
  have dx : fderiv ℝ Φ q (0,1) = Phix σ ψ ε q.1 q.2 := by
    rw [eq.fderiv_eq]
    have h : HasDerivAt (fun x => F (q.1, x)) (fderiv ℝ F q (0,1)) q.2 := by
      have := HasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => (q.1, x)) q.2 Fd.hasFDerivAt
        ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))
      exact this
    exact h.unique (Phi_x T q.1 q.2)
  rw [dt, dx]
  ring

/-- **MAIN5.md 5.7**, with the planner's hypotheses exactly as L9's PLAN.jump_window states them. -/
theorem no_convergence_lip {t1 t2 K c0 : ℝ} {Ks : ℝ≥0} {σ zl zr : ℝ → ℝ} {M : ℕ → ℕ} {r a : ℕ → ℕ → ℝ → ℝ}
    {z : ℝ → ℝ → ℝ} (D : Data t1 t2 0 1 K M r a z) (S : Sign t1 t2 M r a)
    (c00 : 0 < c0) (lip : LipschitzWith Ks σ) (rg : ∀ t ∈ Icc t1 t2, σ t ∈ Icc c0 (1 - c0))
    (jumps : ∀ t ∈ Icc t1 t2, Tendsto (z t) (𝓝[<] σ t) (𝓝 (zl t)) ∧ Tendsto (z t) (𝓝[>] σ t) (𝓝 (zr t))
      ∧ zr t < zl t)
    (planner : ∀ (Φ : ℝ × ℝ → ℝ) (L : ℝ≥0) (c : ℝ), 0 < c → c ≤ 1/2 → LipschitzWith L Φ →
      (∀ q, q ∉ Icc t1 t2 ×ˢ Icc c (1 - c) → Φ q = 0) →
      ∫ q, (z q.1 q.2 * fderiv ℝ Φ q (1,0) + q.2 * (z q.1 q.2)^2/2 * fderiv ℝ Φ q (0,1)) ∂(mu t1 t2) = 0) :
    False :=
  no_convergence D S c00 lip rg (fun t ht => (jumps t (Ioo_subset_Icc_self ht)).1)
    (fun t ht => (jumps t (Ioo_subset_Icc_self ht)).2.1)
    (fun t ht => (jumps t (Ioo_subset_Icc_self ht)).2.2.ne')
    (fun B ψ ψd C ε e0 ec => tube_of_lip D.t12 c00 C ⟨lip, rg, e0, ec⟩ planner)

end SHARP

#print axioms SHARP.sign_of_lemma3
#print axioms SHARP.no_convergence
#print axioms SHARP.lemma13
#print axioms SHARP.no_convergence_lip
