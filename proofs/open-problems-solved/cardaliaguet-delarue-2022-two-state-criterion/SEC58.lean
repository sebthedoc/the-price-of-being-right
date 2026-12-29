/- SEC58.lean: package 23 (CRITERION.md), section 5.8 (failure of convergence when 0 < beta < 1/2).
Joins PLAN3.lean (birth_window, diss_curve, weak_eq) and SHARP3.lean (lemma13, Sign, Data, Test).
No dependency on FIN.lean or L12B.lean (both not yet on M4): the finite-side inputs appear as explicit
hypotheses matching FIN.lean's equations and Lemma 2 / Lemma 12 (ii). -/
import PLAN3
import SHARP3

set_option linter.all false
set_option maxHeartbeats 1200000

namespace SEC58

open Set Real Finset MeasureTheory Filter
open scoped Topology NNReal

private lemma cont_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have := (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact this.congr fun t => by simp [Finset.sum_insert ha]

/-! ## 1. C^1 transition and plateau functions -/

/-- C^1 transition with Lipschitz derivative from 0 on (-∞,0] to 1 on [1,∞). -/
noncomputable def step01 (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else if 1 ≤ x then 1 else 3 * x^2 - 2 * x^3

/-- Derivative of `step01`. -/
noncomputable def step01' (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else if 1 ≤ x then 0 else 6 * x * (1 - x)

lemma step01_nonneg (x : ℝ) : 0 ≤ step01 x := by
  unfold step01
  split_ifs with h1 h2
  · exact le_rfl
  · exact zero_le_one
  · push Not at h1 h2
    have : 3 * x^2 - 2 * x^3 = x^2 * (3 - 2 * x) := by ring
    rw [this]
    exact mul_nonneg (sq_nonneg x) (by linarith)

lemma step01_le_one (x : ℝ) : step01 x ≤ 1 := by
  unfold step01
  split_ifs with h1 h2
  · exact zero_le_one
  · exact le_rfl
  · push Not at h1 h2
    have : 1 - (3 * x^2 - 2 * x^3) = (1 - x)^2 * (1 + 2 * x) := by ring
    have : 0 ≤ (1 - x)^2 * (1 + 2 * x) := mul_nonneg (sq_nonneg _) (by linarith)
    linarith

lemma step01_of_le_zero {x : ℝ} (h : x ≤ 0) : step01 x = 0 := by simp [step01, h]
lemma step01_of_one_le {x : ℝ} (h : 1 ≤ x) : step01 x = 1 := by
  unfold step01
  rw [if_neg (by linarith), if_pos h]

lemma step01'_nonneg (x : ℝ) : 0 ≤ step01' x := by
  unfold step01'
  split_ifs with h1 h2
  · exact le_rfl
  · exact le_rfl
  · push Not at h1 h2; nlinarith

lemma step01'_le (x : ℝ) : step01' x ≤ 3/2 := by
  unfold step01'
  split_ifs with h1 h2
  · norm_num
  · norm_num
  · nlinarith [sq_nonneg (x - 1/2)]

lemma step01'_abs_le (x : ℝ) : |step01' x| ≤ 3/2 := by
  rw [abs_of_nonneg (step01'_nonneg x)]
  exact step01'_le x

lemma step01'_of_le_zero {x : ℝ} (h : x ≤ 0) : step01' x = 0 := by simp [step01', h]
lemma step01'_of_one_le {x : ℝ} (h : 1 ≤ x) : step01' x = 0 := by
  unfold step01'
  rw [if_neg (by linarith), if_pos h]

lemma step01'_cont : Continuous step01' := by
  have h0 : ContinuousAt step01' 0 := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨min 1 (ε / 6), lt_min one_pos (by linarith), fun y hy => ?_⟩
    rw [Real.dist_eq, step01'_of_le_zero le_rfl, sub_zero]
    rw [Real.dist_eq, sub_zero] at hy
    have y1 : y < 1 := by linarith [(abs_lt.1 hy).2, min_le_left (1:ℝ) (ε / 6)]
    have yε : y < ε / 6 := by linarith [(abs_lt.1 hy).2, min_le_right (1:ℝ) (ε / 6)]
    rw [abs_of_nonneg (step01'_nonneg y)]
    unfold step01'
    split_ifs with h1 h2
    · exact hε
    · exact hε
    · push Not at h1 h2; nlinarith
  have h1 : ContinuousAt step01' 1 := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨min 1 (ε / 6), lt_min one_pos (by linarith), fun y hy => ?_⟩
    rw [Real.dist_eq, step01'_of_one_le le_rfl, sub_zero]
    rw [Real.dist_eq] at hy
    have y0 : 0 < y := by linarith [(abs_lt.1 hy).1, min_le_left (1:ℝ) (ε / 6)]
    have yε : 1 - y < ε / 6 := by linarith [(abs_lt.1 hy).1, min_le_right (1:ℝ) (ε / 6)]
    rw [abs_of_nonneg (step01'_nonneg y)]
    unfold step01'
    split_ifs with h1 h2
    · exact hε
    · exact hε
    · push Not at h1 h2; nlinarith
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have e : step01' =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hx] with y hy using step01'_of_le_zero hy.le
    exact continuousAt_const.congr e.symm
  · exact h0
  · rcases lt_trichotomy x 1 with hx1 | rfl | hx1
    · have e : step01' =ᶠ[𝓝 x] fun y => 6 * y * (1 - y) := by
        filter_upwards [Ioo_mem_nhds hx hx1] with y hy
        unfold step01'
        rw [if_neg (not_le.2 hy.1), if_neg (not_le.2 hy.2)]
      exact (by fun_prop : ContinuousAt (fun y : ℝ => 6 * y * (1 - y)) x).congr e.symm
    · exact h1
    · have e : step01' =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [Ioi_mem_nhds hx1] with y hy using step01'_of_one_le hy.le
      exact continuousAt_const.congr e.symm

lemma step01_hasDerivAt (x : ℝ) : HasDerivAt step01 (step01' x) x := by
  have hp : ∀ y : ℝ, HasDerivAt (fun t : ℝ => 3 * t^2 - 2 * t^3) (6 * y * (1 - y)) y := fun y => by
    have := ((hasDerivAt_pow 2 y).const_mul 3).sub ((hasDerivAt_pow 3 y).const_mul 2)
    exact this.congr_deriv (by ring)
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have e : step01 =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hx] with y hy using step01_of_le_zero hy.le
    rw [step01'_of_le_zero hx.le]
    exact (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq e
  · rw [step01'_of_le_zero le_rfl, hasDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) (lt_min one_pos (show 0 < c / 3 by linarith))] with h hh
    simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    rw [step01_of_le_zero le_rfl, sub_zero, zero_add, smul_eq_mul, mul_zero, sub_zero]
    have h1 : |h| < 1 := lt_of_lt_of_le hh (min_le_left _ _)
    have h2 : |h| < c / 3 := lt_of_lt_of_le hh (min_le_right _ _)
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    unfold step01
    split_ifs with ha hb
    · rw [abs_zero]; exact mul_nonneg hc.le (abs_nonneg h)
    · linarith [(abs_lt.1 h1).2]
    · push Not at ha hb
      rw [abs_of_pos ha]
      rw [abs_of_nonneg (by nlinarith : 0 ≤ 3 * h^2 - 2 * h^3)]
      nlinarith [sq_nonneg h, (abs_lt.1 h2).2]
  · rcases lt_trichotomy x 1 with hx1 | rfl | hx1
    · have e : step01 =ᶠ[𝓝 x] fun y => 3 * y^2 - 2 * y^3 := by
        filter_upwards [Ioo_mem_nhds hx hx1] with y hy
        unfold step01
        rw [if_neg (not_le.2 hy.1), if_neg (not_le.2 hy.2)]
      have d : step01' x = 6 * x * (1 - x) := by
        unfold step01'
        rw [if_neg (not_le.2 hx), if_neg (not_le.2 hx1)]
      rw [d]
      exact (hp x).congr_of_eventuallyEq e
    · rw [step01'_of_one_le le_rfl, hasDerivAt_iff_isLittleO_nhds_zero]
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      filter_upwards [Metric.ball_mem_nhds (0:ℝ) (lt_min one_pos (show 0 < c / 3 by linarith))] with h hh
      simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
      rw [step01_of_one_le le_rfl, smul_eq_mul, mul_zero, sub_zero]
      have h1 : |h| < 1 := lt_of_lt_of_le hh (min_le_left _ _)
      have h2 : |h| < c / 3 := lt_of_lt_of_le hh (min_le_right _ _)
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      unfold step01
      split_ifs with ha hb
      · linarith [(abs_lt.1 h1).1]
      · rw [sub_self, abs_zero]; exact mul_nonneg hc.le (abs_nonneg h)
      · push Not at ha hb
        have hn : h < 0 := by linarith
        rw [abs_of_neg hn]
        have : 3 * (1 + h)^2 - 2 * (1 + h)^3 - 1 = -(h^2 * (3 + 2 * h)) := by ring
        rw [this, abs_neg, abs_of_nonneg (mul_nonneg (sq_nonneg h) (by linarith))]
        nlinarith [sq_nonneg h, (abs_lt.1 h2).1]
    · have e : step01 =ᶠ[𝓝 x] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds hx1] with y hy using step01_of_one_le hy.le
      rw [step01'_of_one_le hx1.le]
      exact (hasDerivAt_const x (1:ℝ)).congr_of_eventuallyEq e

lemma step01_lip : LipschitzWith (3/2 : ℝ≥0) step01 := by
  refine lipschitzWith_of_nnnorm_deriv_le (fun x => (step01_hasDerivAt x).differentiableAt) fun x => ?_
  rw [(step01_hasDerivAt x).deriv, ← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs]
  exact step01'_abs_le x

lemma step01'_lip : LipschitzWith 6 step01' := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have clamp : ∀ u : ℝ, step01' u = step01' (max 0 (min 1 u)) := fun u => by
    rcases le_or_gt u 0 with h | h
    · rw [min_eq_right (h.trans zero_le_one), max_eq_left h, step01'_of_le_zero h, step01'_of_le_zero le_rfl]
    · rcases le_or_gt 1 u with h1 | h1
      · rw [min_eq_left h1, max_eq_right zero_le_one, step01'_of_one_le h1, step01'_of_one_le le_rfl]
      · rw [min_eq_right h1.le, max_eq_right h.le]
  have val : ∀ u ∈ Icc (0:ℝ) 1, step01' u = 6 * u * (1 - u) := fun u hu => by
    rcases eq_or_lt_of_le hu.1 with rfl | h0
    · simp [step01'_of_le_zero le_rfl]
    · rcases eq_or_lt_of_le hu.2 with rfl | h1
      · simp [step01'_of_one_le le_rfl]
      · unfold step01'; rw [if_neg (not_le.2 h0), if_neg (not_le.2 h1)]
  set cx := max 0 (min 1 x)
  set cy := max 0 (min 1 y)
  have hcx : cx ∈ Icc (0:ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hcy : cy ∈ Icc (0:ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  rw [Real.dist_eq, Real.dist_eq, clamp x, clamp y, val cx hcx, val cy hcy]
  have e : 6 * cx * (1 - cx) - 6 * cy * (1 - cy) = 6 * (1 - cx - cy) * (cx - cy) := by ring
  rw [e, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 6)]
  have b1 : |1 - cx - cy| ≤ 1 := abs_le.2 ⟨by linarith [hcx.2, hcy.2], by linarith [hcx.1, hcy.1]⟩
  have b2 : |cx - cy| ≤ |x - y| := by
    have hmin : ∀ a b : ℝ, |min 1 a - min 1 b| ≤ |a - b| := fun a b => by
      rcases le_total 1 a with ha | ha <;> rcases le_total 1 b with hb | hb
      · simp [min_eq_left ha, min_eq_left hb]
      · rw [min_eq_left ha, min_eq_right hb, abs_of_nonneg (by linarith)]
        exact (show 1 - b ≤ a - b by linarith).trans (le_abs_self (a - b))
      · rw [min_eq_right ha, min_eq_left hb, abs_of_nonpos (by linarith)]
        exact (show -(a - 1) ≤ -(a - b) by linarith).trans (neg_le_abs (a - b))
      · simp [min_eq_right ha, min_eq_right hb]
    have hmax : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := fun a b => by
      rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
      · simp [max_eq_right ha, max_eq_right hb]
      · rw [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha]
        exact (show a ≤ a - b by linarith).trans (le_abs_self (a - b))
      · rw [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb]
        exact (show b ≤ -(a - b) by linarith).trans (neg_le_abs (a - b))
      · simp [max_eq_left ha, max_eq_left hb]
    exact (hmax _ _).trans (hmin x y)
  calc 6 * |1 - cx - cy| * |cx - cy|
      ≤ 6 * 1 * |x - y| := mul_le_mul (mul_le_mul_of_nonneg_left b1 (by norm_num)) b2 (abs_nonneg _) (by norm_num)
    _ = (6 : ℝ≥0) * |x - y| := by norm_num

/-- A C^1 plateau function: 0 outside (a, d), 1 on [b, c], values in [0, 1]. -/
noncomputable def plat (a b c d x : ℝ) : ℝ :=
  step01 ((x - a) / (b - a)) * step01 ((d - x) / (d - c))

noncomputable def plat' (a b c d x : ℝ) : ℝ :=
  step01' ((x - a) / (b - a)) / (b - a) * step01 ((d - x) / (d - c))
    - step01 ((x - a) / (b - a)) * (step01' ((d - x) / (d - c)) / (d - c))

lemma plat_nonneg (a b c d x : ℝ) : 0 ≤ plat a b c d x :=
  mul_nonneg (step01_nonneg _) (step01_nonneg _)

lemma plat_le_one (a b c d x : ℝ) : plat a b c d x ≤ 1 := by
  unfold plat
  calc step01 _ * step01 _ ≤ 1 * 1 :=
      mul_le_mul (step01_le_one _) (step01_le_one _) (step01_nonneg _) zero_le_one
    _ = 1 := one_mul 1

lemma plat_abs_le_one (a b c d x : ℝ) : |plat a b c d x| ≤ 1 := by
  rw [abs_of_nonneg (plat_nonneg a b c d x)]
  exact plat_le_one a b c d x

lemma plat_eq_zero_of_out {a b c d x : ℝ} (hab : a < b) (hcd : c < d) (hx : x ∉ Ioo a d) :
    plat a b c d x = 0 := by
  unfold plat
  have h1 : x ≤ a ∨ d ≤ x := by
    by_contra h; push Not at h; exact hx h
  rcases h1 with h | h
  · rw [step01_of_le_zero (div_nonpos_of_nonpos_of_nonneg (by linarith : x - a ≤ 0) (by linarith : 0 ≤ b - a)), zero_mul]
  · rw [step01_of_le_zero (div_nonpos_of_nonpos_of_nonneg (by linarith : d - x ≤ 0) (by linarith : 0 ≤ d - c)), mul_zero]

lemma plat_eq_one {a b c d x : ℝ} (hab : a < b) (hcd : c < d) (hx : x ∈ Icc b c) :
    plat a b c d x = 1 := by
  unfold plat
  rw [step01_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith [hx.1]),
    step01_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith [hx.2]), mul_one]

lemma plat_hasDerivAt {a b c d : ℝ} (hab : a < b) (hcd : c < d) (x : ℝ) :
    HasDerivAt (plat a b c d) (plat' a b c d x) x := by
  have d1 : HasDerivAt (fun t => step01 ((t - a) / (b - a))) (step01' ((x - a) / (b - a)) / (b - a)) x := by
    have := (step01_hasDerivAt ((x - a) / (b - a))).comp x (((hasDerivAt_id x).sub_const a).div_const (b - a))
    exact this.congr_deriv (by ring)
  have d2 : HasDerivAt (fun t => step01 ((d - t) / (d - c))) (-(step01' ((d - x) / (d - c)) / (d - c))) x := by
    have := (step01_hasDerivAt ((d - x) / (d - c))).comp x (((hasDerivAt_const x d).sub (hasDerivAt_id x)).div_const (d - c))
    exact this.congr_deriv (by ring)
  exact (d1.mul d2).congr_deriv (by unfold plat'; ring)

lemma plat_cont {a b c d : ℝ} (hab : a < b) (hcd : c < d) : Continuous (plat a b c d) :=
  continuous_iff_continuousAt.2 fun x => (plat_hasDerivAt hab hcd x).continuousAt

lemma plat'_cont {a b c d : ℝ} : Continuous (plat' a b c d) := by
  unfold plat'
  have hs : Continuous step01 := step01_lip.continuous
  have hs' : Continuous step01' := step01'_cont
  fun_prop

lemma plat'_eq_zero_of_out {a b c d x : ℝ} (hab : a < b) (hcd : c < d) (hx : x ∉ Ioo a d) :
    plat' a b c d x = 0 := by
  unfold plat'
  have h1 : x ≤ a ∨ d ≤ x := by
    by_contra h; push Not at h; exact hx h
  rcases h1 with h | h
  · have h' : (x - a) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    rw [step01'_of_le_zero h', step01_of_le_zero h']; ring
  · have h' : (d - x) / (d - c) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    rw [step01'_of_le_zero h', step01_of_le_zero h']; ring

lemma plat'_abs_le {a b c d : ℝ} (hab : a < b) (hcd : c < d) (x : ℝ) :
    |plat' a b c d x| ≤ 3/2 * (1/(b - a) + 1/(d - c)) := by
  unfold plat'
  have p1 : 0 < b - a := sub_pos.2 hab
  have p2 : 0 < d - c := sub_pos.2 hcd
  have b1 : |step01' ((x - a) / (b - a)) / (b - a) * step01 ((d - x) / (d - c))| ≤ 3/2 * (1/(b - a)) := by
    rw [abs_mul, abs_div, abs_of_pos p1, abs_of_nonneg (step01_nonneg _)]
    calc |step01' _| / (b - a) * step01 _
        ≤ (3/2) / (b - a) * 1 :=
          mul_le_mul (div_le_div_of_nonneg_right (step01'_abs_le _) p1.le)
            (step01_le_one _) (step01_nonneg _) (by positivity)
      _ = 3/2 * (1/(b - a)) := by ring
  have b2 : |step01 ((x - a) / (b - a)) * (step01' ((d - x) / (d - c)) / (d - c))| ≤ 3/2 * (1/(d - c)) := by
    rw [abs_mul, abs_div, abs_of_pos p2, abs_of_nonneg (step01_nonneg _)]
    calc step01 _ * (|step01' _| / (d - c))
        ≤ 1 * ((3/2) / (d - c)) :=
          mul_le_mul (step01_le_one _)
            (div_le_div_of_nonneg_right (step01'_abs_le _) p2.le)
            (div_nonneg (abs_nonneg _) p2.le) zero_le_one
      _ = 3/2 * (1/(d - c)) := by ring
  calc |step01' _ / (b - a) * step01 _ - step01 _ * (step01' _ / (d - c))|
      ≤ |step01' _ / (b - a) * step01 _| + |step01 _ * (step01' _ / (d - c))| := abs_sub _ _
    _ ≤ 3/2 * (1/(b - a)) + 3/2 * (1/(d - c)) := add_le_add b1 b2
    _ = 3/2 * (1/(b - a) + 1/(d - c)) := by ring

/-- Product test function ψ(t) φ(x) gives `SHARP.Test` and `PLAN.Test`. -/
lemma prod_test {t1 t2 lo hi B L : ℝ} {ψ ψd φ φd : ℝ → ℝ}
    (t10 : 0 < t1) (t12 : t1 < t2) (lo0 : 0 < lo) (lohi : lo < hi) (hi1 : hi < 1)
    (B0 : 0 ≤ B) (L0 : 0 ≤ L) (BL : B ≤ L)
    (hψ : ∀ t, HasDerivAt ψ (ψd t) t) (hψd : Continuous ψd)
    (hφ : ∀ x, HasDerivAt φ (φd x) x) (hφd : Continuous φd)
    (bψ : ∀ t, |ψ t| ≤ B ∧ |ψd t| ≤ B) (bφ : ∀ x, |φ x| ≤ B ∧ |φd x| ≤ B)
    (oψ : ∀ t, t ∉ Ioo t1 t2 → ψ t = 0 ∧ ψd t = 0)
    (oφ : ∀ x, x ∉ Ioo lo hi → φ x = 0 ∧ φd x = 0) :
    let Φ : ℝ → ℝ → ℝ := fun t x => ψ t * φ x
    let Φt : ℝ → ℝ → ℝ := fun t x => ψd t * φ x
    let Φx : ℝ → ℝ → ℝ := fun t x => ψ t * φd x
    SHARP.Test t1 t2 lo hi (B^2) (B * L) Φ Φt Φx ∧
    (∃ Lp : ℝ≥0, PLAN.Test (fun q => Φ q.1 q.2) Lp t1 t2 (min lo (1 - hi))) := by
  have cψ : Continuous ψ := continuous_iff_continuousAt.2 fun t => (hψ t).continuousAt
  have cφ : Continuous φ := continuous_iff_continuousAt.2 fun x => (hφ x).continuousAt
  have lφ_lip : LipschitzWith B.toNNReal φ := by
    refine lipschitzWith_of_nnnorm_deriv_le (fun u => (hφ u).differentiableAt) fun u => ?_
    rw [(hφ u).deriv, ← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs, Real.coe_toNNReal _ B0]; exact (bφ u).2
  have lψ_lip : LipschitzWith B.toNNReal ψ := by
    refine lipschitzWith_of_nnnorm_deriv_le (fun v => (hψ v).differentiableAt) fun v => ?_
    rw [(hψ v).deriv, ← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs, Real.coe_toNNReal _ B0]; exact (bψ v).2
  have lφ : ∀ x y, |φ x - φ y| ≤ B * |x - y| := fun x y => by
    simpa [Real.dist_eq, Real.coe_toNNReal _ B0] using lφ_lip.dist_le_mul x y
  have lψ : ∀ t u, |ψ t - ψ u| ≤ B * |t - u| := fun t u => by
    simpa [Real.dist_eq, Real.coe_toNNReal _ B0] using lψ_lip.dist_le_mul t u
  have sTest : SHARP.Test t1 t2 lo hi (B^2) (B * L)
      (fun t x => ψ t * φ x) (fun t x => ψd t * φ x) (fun t x => ψ t * φd x) := by
    refine ⟨lo0, hi1, sq_nonneg B, mul_nonneg B0 L0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ((cψ.comp continuous_fst).mul (cφ.comp continuous_snd)).measurable
    · exact ((hψd.comp continuous_fst).mul (cφ.comp continuous_snd)).measurable
    · exact ((cψ.comp continuous_fst).mul (hφd.comp continuous_snd)).measurable
    · intro x; exact cψ.mul continuous_const
    · intro t; exact ⟨continuous_const.mul cφ, continuous_const.mul cφ, continuous_const.mul hφd⟩
    · intro t x
      refine ⟨?_, ?_, ?_⟩
      · rw [abs_mul, pow_two]; exact mul_le_mul (bψ t).1 (bφ x).1 (abs_nonneg _) B0
      · rw [abs_mul, pow_two]; exact mul_le_mul (bψ t).2 (bφ x).1 (abs_nonneg _) B0
      · rw [abs_mul, pow_two]; exact mul_le_mul (bψ t).1 (bφ x).2 (abs_nonneg _) B0
    · intro t x y
      constructor
      · rw [← mul_sub, abs_mul]
        calc |ψ t| * |φ x - φ y| ≤ B * (B * |x - y|) := mul_le_mul (bψ t).1 (lφ x y) (abs_nonneg _) B0
          _ ≤ B * (L * |x - y|) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right BL (abs_nonneg _)) B0
          _ = B * L * |x - y| := by ring
      · rw [← mul_sub, abs_mul]
        calc |ψd t| * |φ x - φ y| ≤ B * (B * |x - y|) := mul_le_mul (bψ t).2 (lφ x y) (abs_nonneg _) B0
          _ ≤ B * (L * |x - y|) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right BL (abs_nonneg _)) B0
          _ = B * L * |x - y| := by ring
    · intro t x; exact (hφ x).const_mul (ψ t)
    · exact Filter.Eventually.of_forall fun t x => (hψ t).mul_const (φ x)
    · intro x
      have lip : LipschitzWith (B^2).toNNReal (fun u => ψ u * φ x) :=
        LipschitzWith.of_dist_le_mul fun u v => by
          rw [Real.dist_eq, Real.dist_eq, ← sub_mul, abs_mul, Real.coe_toNNReal _ (sq_nonneg B)]
          calc |ψ u - ψ v| * |φ x| ≤ (B * |u - v|) * B :=
              mul_le_mul (lψ u v) (bφ x).1 (abs_nonneg _) (mul_nonneg B0 (abs_nonneg _))
            _ = B^2 * |u - v| := by ring
      exact lip.lipschitzOnWith.absolutelyContinuousOnInterval
    · intro x
      exact ⟨by rw [(oψ t1 (by simp)).1, zero_mul], by rw [(oψ t2 (by simp)).1, zero_mul]⟩
    · intro t _ x hx
      rw [(oφ x hx).1, (oφ x hx).2]; simp
  refine ⟨sTest, ?_⟩
  set c := min lo (1 - hi)
  have cpos : 0 < c := lt_min lo0 (by linarith)
  have chalf : c ≤ 1/2 := by
    have h1 : c ≤ lo := min_le_left _ _
    have h2 : c ≤ 1 - hi := min_le_right _ _
    linarith
  have lΦ : LipschitzWith (2 * B^2).toNNReal (fun q : ℝ × ℝ => ψ q.1 * φ q.2) := by
    refine LipschitzWith.of_dist_le_mul fun p q => ?_
    rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
    have h1 : |ψ p.1 * φ p.2 - ψ q.1 * φ q.2|
        ≤ |ψ p.1 - ψ q.1| * |φ p.2| + |ψ q.1| * |φ p.2 - φ q.2| := by
      have : ψ p.1 * φ p.2 - ψ q.1 * φ q.2 = (ψ p.1 - ψ q.1) * φ p.2 + ψ q.1 * (φ p.2 - φ q.2) := by ring
      rw [this]
      calc _ ≤ |(ψ p.1 - ψ q.1) * φ p.2| + |ψ q.1 * (φ p.2 - φ q.2)| := abs_add_le _ _
        _ = |ψ p.1 - ψ q.1| * |φ p.2| + |ψ q.1| * |φ p.2 - φ q.2| := by rw [abs_mul, abs_mul]
    have hd1 : |p.1 - q.1| ≤ dist p q := by rw [Prod.dist_eq]; exact le_max_left _ _
    have hd2 : |p.2 - q.2| ≤ dist p q := by rw [Prod.dist_eq]; exact le_max_right _ _
    calc |ψ p.1 * φ p.2 - ψ q.1 * φ q.2|
        ≤ |ψ p.1 - ψ q.1| * |φ p.2| + |ψ q.1| * |φ p.2 - φ q.2| := h1
      _ ≤ (B * |p.1 - q.1|) * B + B * (B * |p.2 - q.2|) :=
          add_le_add (mul_le_mul (lψ _ _) (bφ _).1 (abs_nonneg _) (mul_nonneg B0 (abs_nonneg _)))
            (mul_le_mul (bψ _).1 (lφ _ _) (abs_nonneg _) B0)
      _ ≤ (B * dist p q) * B + B * (B * dist p q) := by
          have := sq_nonneg B; nlinarith
      _ = (2 * B^2) * dist p q := by ring
  refine ⟨(2 * B^2).toNNReal, lΦ, ?_, t10, t12.le, cpos, chalf⟩
  intro q hq
  change ψ q.1 * φ q.2 = 0
  by_cases ht : q.1 ∈ Icc t1 t2
  · have hx : q.2 ∉ Icc c (1 - c) := fun h => hq ⟨ht, h⟩
    have hx' : q.2 ∉ Ioo lo hi := fun h => hx
      ⟨(min_le_left lo (1 - hi)).trans h.1.le, by linarith [h.2, min_le_right lo (1 - hi)]⟩
    rw [(oφ q.2 hx').1, mul_zero]
  · have ht' : q.1 ∉ Ioo t1 t2 := fun h => ht ⟨h.1.le, h.2.le⟩
    rw [(oψ q.1 ht').1, zero_mul]

/-- For a product test function `ψ(t) φ(x)`, `PLAN.weak_eq` yields the planner hypothesis of `SHARP.lemma13`,
and `PLAN.diss_curve` yields the lower bound on `SHARP.wk` for the dissipation. -/
lemma prod_planner_and_diss {g : ℝ → ℝ} (C : PLAN.Cost g)
    {t1 t2 lo hi : ℝ} {ψ ψd φ φd : ℝ → ℝ}
    (t10 : 0 < t1) (t12 : t1 < t2) (lo0 : 0 < lo) (lohi : lo < hi) (hi1 : hi < 1)
    (hψ : ∀ t, HasDerivAt ψ (ψd t) t) (hφ : ∀ x, HasDerivAt φ (φd x) x)
    (ψnn : ∀ t, 0 ≤ ψ t) (φnn : ∀ x, 0 ≤ φ x)
    (oψ : ∀ t, t ∉ Ioo t1 t2 → ψ t = 0 ∧ ψd t = 0)
    (oφ : ∀ x, x ∉ Ioo lo hi → φ x = 0 ∧ φd x = 0)
    {Lp : ℝ≥0} (pT : PLAN.Test (fun q => ψ q.1 * φ q.2) Lp t1 t2 (min lo (1 - hi)))
    {σ : ℝ → ℝ} {Kσ : ℝ≥0} (σl : LipschitzWith Kσ σ)
    (σm : ∀ t ∈ Icc t1 t2, σ t ∈ Ioo (0:ℝ) 1) :
    SHARP.wk t1 t2 (fun t x => ψ t * φ x) (fun t x => ψd t * φ x) (fun t x => ψ t * φd x)
      (PLAN.zval g) (fun v => v) (fun v => v^2/2) (fun _ => 0) = 0 ∧
    ∫ t in Ioc t1 t2, ψ t * φ (σ t) * σ t * (PLAN.jump g σ t)^3/12 ≤
      SHARP.wk t1 t2 (fun t x => ψ t * φ x) (fun t x => ψd t * φ x) (fun t x => ψ t * φd x)
        (PLAN.zval g) (fun v => v^2/2) (fun v => v^3/3) (fun v => v^3/6) := by
  have fder : ∀ q : ℝ × ℝ, fderiv ℝ (fun p : ℝ × ℝ => ψ p.1 * φ p.2) q (1, 0) = ψd q.1 * φ q.2 ∧
      fderiv ℝ (fun p : ℝ × ℝ => ψ p.1 * φ p.2) q (0, 1) = ψ q.1 * φd q.2 := by
    intro q
    have d1 : HasFDerivAt (fun p : ℝ × ℝ => ψ p.1)
        (ψd q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) q := by
      have := (hψ q.1).hasFDerivAt.comp q (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
      exact this.congr_fderiv (by apply ContinuousLinearMap.ext; rintro ⟨u, v⟩; simp [mul_comm])
    have d2 : HasFDerivAt (fun p : ℝ × ℝ => φ p.2)
        (φd q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
      have := (hφ q.2).hasFDerivAt.comp q (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
      exact this.congr_fderiv (by apply ContinuousLinearMap.ext; rintro ⟨u, v⟩; simp [mul_comm])
    have hd : fderiv ℝ (fun p : ℝ × ℝ => ψ p.1 * φ p.2) q = _ := (d1.mul d2).fderiv
    constructor
    · rw [hd]; simp [mul_comm]
    · rw [hd]; simp [mul_comm]
  constructor
  · have w := PLAN.weak_eq C t10 t12.le pT.cpos pT.chalf pT.lip pT.out
    unfold SHARP.wk
    rw [show SHARP.mu t1 t2 = (volume.restrict (Ioc t1 t2)).prod (volume.restrict (Ioc (0:ℝ) 1)) from rfl]
    refine (integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)).trans w
    rw [(fder q).1, (fder q).2]; ring
  · have dc := PLAN.diss_curve C pT (fun q => mul_nonneg (ψnn q.1) (φnn q.2)) σl σm
    refine dc.trans_eq ?_
    unfold PLAN.Diss SHARP.wk
    have hsupp : ∀ q : ℝ × ℝ, q ∉ Ioc t1 t2 ×ˢ Ioc (0:ℝ) 1 → PLAN.dint g (fun p => ψ p.1 * φ p.2) q = 0 := by
      intro q hq
      unfold PLAN.dint
      rw [(fder q).1, (fder q).2]
      by_cases ht : q.1 ∈ Ioo t1 t2
      · have hx : q.2 ∉ Ioo lo hi := fun h => hq ⟨⟨ht.1, ht.2.le⟩, ⟨lo0.trans h.1, (h.2.trans hi1).le⟩⟩
        have h1 := (oφ q.2 hx).1; have h2 := (oφ q.2 hx).2; dsimp only; rw [h1, h2]; ring
      · have h1 := (oψ q.1 ht).1; have h2 := (oψ q.1 ht).2; dsimp only; rw [h1, h2]; ring
    have heq : ∫ q, PLAN.dint g (fun p => ψ p.1 * φ p.2) q =
        ∫ q, PLAN.dint g (fun p => ψ p.1 * φ p.2) q ∂(SHARP.mu t1 t2) := by
      unfold SHARP.mu
      rw [Measure.prod_restrict]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero hsupp).symm
    rw [heq]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    unfold PLAN.dint
    rw [(fder q).1, (fder q).2]; ring

/-! ## 2. Moving-window bound (8) for Case B (pure finite-ODE lemma) -/

private lemma sum_parts_transport (w q : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range (n + 1), w i * ((if i = 0 then 0 else q (i - 1)) - q i)
      = (∑ i ∈ range n, (w (i + 1) - w i) * q i) - w n * q n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ (fun i => w i * ((if i = 0 then 0 else q (i - 1)) - q i)) (k + 1)]
    rw [ih, Finset.sum_range_succ (fun i => (w (i + 1) - w i) * q i) k]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    ring

/-- Equation (8) of CRITERION.md section 5.8: for `h_i ≥ 0` satisfying the differential inequality of Lemma 2
on `[tb, tb + 3τ]` for `i ≤ I1`, with `h_i ≤ a_i`, `∑ a_i ≤ K`, `0 ≤ p_i ≤ v`, `i p_i ≤ M v`, `∑ S_i ≤ C0`,
the moving window `w_i(t) = step01((i/M - x_a - 2v(t - tb))/τ)` gives
`∑_{i ≤ I1, x0 - τ ≤ i/M} h_i(t) ≤ ∑_{i ≤ I1} w_i(tb) h_i(tb) + 3 C0 τ + 18 v K / (M τ)`. -/
theorem moving_window_bound {M I1 : ℕ} {tb τ x_a x0 v K C0 : ℝ}
    {h hd a p pb S : ℕ → ℝ → ℝ}
    (M0 : 0 < M) (τ0 : 0 < τ) (v0 : 0 ≤ v) (K0 : 0 ≤ K) (C00 : 0 ≤ C0)
    (hxa : x_a + 6 * v * τ + τ ≤ x0 - τ)
    (hc : ∀ i ≤ I1, ∀ t ∈ Icc tb (tb + 3 * τ), HasDerivAt (h i) (hd i t) t)
    (hnn : ∀ i ≤ I1, ∀ t ∈ Icc tb (tb + 3 * τ), 0 ≤ h i t)
    (ha : ∀ i ≤ I1, ∀ t ∈ Icc tb (tb + 3 * τ), h i t ≤ a i t)
    (hasum : ∀ t ∈ Icc tb (tb + 3 * τ), ∑ i ∈ range (I1 + 1), a i t ≤ K)
    (hp : ∀ i ≤ I1, ∀ t ∈ Icc tb (tb + 3 * τ), 0 ≤ p i t ∧ (i:ℝ) * p i t ≤ (M:ℝ) * v)
    (hpb : ∀ i ≤ I1, ∀ t ∈ Icc tb (tb + 3 * τ), 0 ≤ pb i t)
    (hSnn : ∀ i ≤ I1, ∀ t ∈ Icc tb (tb + 3 * τ), 0 ≤ S i t)
    (hSsum : ∀ t ∈ Icc tb (tb + 3 * τ), ∑ i ∈ range (I1 + 1), S i t ≤ C0)
    (hode : ∀ i ≤ I1, ∀ t ∈ Icc tb (tb + 3 * τ),
      hd i t ≤ (if i = 0 then 0 else ((i - 1 : ℕ):ℝ) * p (i - 1) t * h (i - 1) t)
        - ((i:ℝ) * p i t + pb i t) * h i t + S i t) :
    ∀ t ∈ Icc tb (tb + 3 * τ),
      ∑ i ∈ Finset.filter (fun i : ℕ => x0 - τ ≤ (i:ℝ) / (M:ℝ)) (Finset.range (I1 + 1)), h i t
        ≤ ∑ i ∈ range (I1 + 1), step01 (((i:ℝ) / (M:ℝ) - x_a) / τ) * h i tb
          + 3 * C0 * τ + 18 * v * K / ((M:ℝ) * τ) := by
  have Mr : 0 < (M:ℝ) := Nat.cast_pos.2 M0
  set w : ℕ → ℝ → ℝ := fun i t => step01 (((i:ℝ) / (M:ℝ) - x_a - 2 * v * (t - tb)) / τ)
  set wd : ℕ → ℝ → ℝ := fun i t => step01' (((i:ℝ) / (M:ℝ) - x_a - 2 * v * (t - tb)) / τ) * (-2 * v / τ)
  set E : ℝ → ℝ := fun t => ∑ i ∈ range (I1 + 1), w i t * h i t
  set Ed : ℝ → ℝ := fun t => ∑ i ∈ range (I1 + 1), (wd i t * h i t + w i t * hd i t)
  have hw_der : ∀ i t, HasDerivAt (w i) (wd i t) t := fun i t => by
    have inner : HasDerivAt (fun u => ((i:ℝ) / (M:ℝ) - x_a - 2 * v * (u - tb)) / τ) (-2 * v / τ) t := by
      have := (((hasDerivAt_const t ((i:ℝ) / (M:ℝ) - x_a)).sub
        (((hasDerivAt_id t).sub_const tb).const_mul (2 * v))).div_const τ)
      exact this.congr_deriv (by ring)
    exact (step01_hasDerivAt _).comp t inner
  have hE_der : ∀ t ∈ Icc tb (tb + 3 * τ), HasDerivAt E (Ed t) t := fun t ht => by
    exact HasDerivAt.fun_sum fun i hi =>
      (hw_der i t).mul (hc i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) t ht)
  have hE_bound : ∀ t ∈ Icc tb (tb + 3 * τ), Ed t ≤ C0 + 6 * v * K / ((M:ℝ) * τ^2) := by
    intro t ht
    have hsp := sum_parts_transport (fun i => w i t) (fun i => (i:ℝ) * p i t * h i t) I1
    have hstep1 : Ed t ≤ ∑ i ∈ range (I1 + 1), wd i t * h i t
        + (∑ i ∈ range I1, (w (i + 1) t - w i t) * ((i:ℝ) * p i t * h i t))
        + ∑ i ∈ range (I1 + 1), w i t * S i t := by
      have hterm : ∀ i ∈ range (I1 + 1),
          wd i t * h i t + w i t * hd i t
            ≤ wd i t * h i t
              + w i t * ((if i = 0 then 0 else ((i - 1 : ℕ):ℝ) * p (i - 1) t * h (i - 1) t) - (i:ℝ) * p i t * h i t)
              + w i t * S i t := by
        intro i hi
        have hi' := Nat.lt_succ_iff.1 (mem_range.1 hi)
        have hwnn : 0 ≤ w i t := step01_nonneg _
        have hpbnn : 0 ≤ pb i t * h i t := mul_nonneg (hpb i hi' t ht) (hnn i hi' t ht)
        have hode' := hode i hi' t ht
        nlinarith
      calc Ed t ≤ ∑ i ∈ range (I1 + 1), (wd i t * h i t
              + w i t * ((if i = 0 then 0 else ((i - 1 : ℕ):ℝ) * p (i - 1) t * h (i - 1) t) - (i:ℝ) * p i t * h i t)
              + w i t * S i t) := Finset.sum_le_sum hterm
        _ = ∑ i ∈ range (I1 + 1), wd i t * h i t
            + ∑ i ∈ range (I1 + 1), w i t * ((if i = 0 then 0 else ((i - 1 : ℕ):ℝ) * p (i - 1) t * h (i - 1) t) - (i:ℝ) * p i t * h i t)
            + ∑ i ∈ range (I1 + 1), w i t * S i t := by simp only [Finset.sum_add_distrib]
        _ ≤ _ := by
            rw [hsp]
            have hdrop : 0 ≤ w I1 t * ((I1:ℝ) * p I1 t * h I1 t) :=
              mul_nonneg (step01_nonneg _) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hp I1 le_rfl t ht).1) (hnn I1 le_rfl t ht))
            linarith
    have hcoeff : ∀ i ∈ range I1,
        (w (i + 1) t - w i t) * ((i:ℝ) * p i t) + wd i t ≤ 6 * v / ((M:ℝ) * τ^2) := by
      intro i hi
      have hi' : i ≤ I1 := (mem_range.1 hi).le
      set y := ((i:ℝ) / (M:ℝ) - x_a - 2 * v * (t - tb)) / τ
      set y' := (((i + 1 : ℕ):ℝ) / (M:ℝ) - x_a - 2 * v * (t - tb)) / τ
      have hy_diff : y' - y = 1 / ((M:ℝ) * τ) := by
        dsimp only [y, y']; push_cast; field_simp; ring
      have hylt : y < y' := by rw [← sub_pos, hy_diff]; positivity
      obtain ⟨ξ, hξ, hmv⟩ := exists_deriv_eq_slope step01 hylt
        step01_lip.continuous.continuousOn (fun u _ => (step01_hasDerivAt u).differentiableAt.differentiableWithinAt)
      rw [(step01_hasDerivAt ξ).deriv] at hmv
      have hwdiff : w (i + 1) t - w i t = step01' ξ / ((M:ℝ) * τ) := by
        change step01 y' - step01 y = _
        have := (eq_div_iff (sub_pos.2 hylt).ne').1 hmv
        rw [← this, hy_diff]; ring
      have hξy : |ξ - y| ≤ 1 / ((M:ℝ) * τ) := by
        rw [abs_of_nonneg (by linarith [hξ.1])]
        linarith [hξ.2, hy_diff]
      have hstep_lip : |step01' ξ - step01' y| ≤ 6 / ((M:ℝ) * τ) := by
        have := step01'_lip.dist_le_mul ξ y
        rw [Real.dist_eq, Real.dist_eq] at this
        calc |step01' ξ - step01' y| ≤ (6 : ℝ) * |ξ - y| := by simpa using this
          _ ≤ 6 * (1 / ((M:ℝ) * τ)) := mul_le_mul_of_nonneg_left hξy (by norm_num)
          _ = 6 / ((M:ℝ) * τ) := by ring
      have hip_nn : 0 ≤ (i:ℝ) * p i t / (M:ℝ) :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hp i hi' t ht).1) Mr.le
      have hip_le : (i:ℝ) * p i t / (M:ℝ) ≤ v := by
        rw [div_le_iff₀ Mr]; linarith [(hp i hi' t ht).2]
      have hrew : (w (i + 1) t - w i t) * ((i:ℝ) * p i t) + wd i t
          = ((i:ℝ) * p i t / (M:ℝ) - 2 * v) * step01' y / τ
            + ((i:ℝ) * p i t / (M:ℝ)) * (step01' ξ - step01' y) / τ := by
        rw [hwdiff]; dsimp only [wd]; ring
      rw [hrew]
      have h1 : ((i:ℝ) * p i t / (M:ℝ) - 2 * v) * step01' y / τ ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) (step01'_nonneg y)) τ0.le
      have h2 : ((i:ℝ) * p i t / (M:ℝ)) * (step01' ξ - step01' y) / τ ≤ 6 * v / ((M:ℝ) * τ^2) := by
        have hs' : step01' ξ - step01' y ≤ 6 / ((M:ℝ) * τ) := (le_abs_self _).trans hstep_lip
        calc ((i:ℝ) * p i t / (M:ℝ)) * (step01' ξ - step01' y) / τ
            ≤ v * (6 / ((M:ℝ) * τ)) / τ := by
              refine div_le_div_of_nonneg_right ?_ τ0.le
              by_cases hs0 : 0 ≤ step01' ξ - step01' y
              · exact mul_le_mul hip_le hs' hs0 v0
              · exact (mul_nonpos_of_nonneg_of_nonpos hip_nn (le_of_not_ge hs0)).trans (by positivity)
          _ = 6 * v / ((M:ℝ) * τ^2) := by ring
      linarith
    have hwdI1 : wd I1 t * h I1 t ≤ 0 := by
      refine mul_nonpos_of_nonpos_of_nonneg ?_ (hnn I1 le_rfl t ht)
      dsimp only [wd]
      exact mul_nonpos_of_nonneg_of_nonpos (step01'_nonneg _) (div_nonpos_of_nonpos_of_nonneg (by linarith) τ0.le)
    have htrans : ∑ i ∈ range (I1 + 1), wd i t * h i t
          + ∑ i ∈ range I1, (w (i + 1) t - w i t) * ((i:ℝ) * p i t * h i t)
        ≤ 6 * v * K / ((M:ℝ) * τ^2) := by
      rw [Finset.sum_range_succ, add_assoc]
      calc ∑ i ∈ range I1, wd i t * h i t
              + (wd I1 t * h I1 t + ∑ i ∈ range I1, (w (i + 1) t - w i t) * ((i:ℝ) * p i t * h i t))
          ≤ ∑ i ∈ range I1, ((w (i + 1) t - w i t) * ((i:ℝ) * p i t) + wd i t) * h i t := by
              have e : ∑ i ∈ range I1, ((w (i + 1) t - w i t) * ((i:ℝ) * p i t) + wd i t) * h i t
                  = ∑ i ∈ range I1, (w (i + 1) t - w i t) * ((i:ℝ) * p i t * h i t)
                    + ∑ i ∈ range I1, wd i t * h i t := by
                rw [← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun i _ => by ring
              linarith
        _ ≤ ∑ i ∈ range I1, (6 * v / ((M:ℝ) * τ^2)) * a i t := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hi' : i ≤ I1 := (mem_range.1 hi).le
              have hnn_c : 0 ≤ 6 * v / ((M:ℝ) * τ^2) := by positivity
              calc _ ≤ (6 * v / ((M:ℝ) * τ^2)) * h i t :=
                    mul_le_mul_of_nonneg_right (hcoeff i hi) (hnn i hi' t ht)
                _ ≤ (6 * v / ((M:ℝ) * τ^2)) * a i t :=
                    mul_le_mul_of_nonneg_left (ha i hi' t ht) hnn_c
        _ = (6 * v / ((M:ℝ) * τ^2)) * ∑ i ∈ range I1, a i t := by rw [← Finset.mul_sum]
        _ ≤ (6 * v / ((M:ℝ) * τ^2)) * K := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ I1)) ?_).trans (hasum t ht)
              intro i hi _
              exact (hnn i (Nat.lt_succ_iff.1 (mem_range.1 hi)) t ht).trans (ha i (Nat.lt_succ_iff.1 (mem_range.1 hi)) t ht)
        _ = 6 * v * K / ((M:ℝ) * τ^2) := by ring
    have hSbd : ∑ i ∈ range (I1 + 1), w i t * S i t ≤ C0 := by
      calc ∑ i ∈ range (I1 + 1), w i t * S i t
          ≤ ∑ i ∈ range (I1 + 1), 1 * S i t := Finset.sum_le_sum fun i hi =>
              mul_le_mul_of_nonneg_right (step01_le_one _) (hSnn i (Nat.lt_succ_iff.1 (mem_range.1 hi)) t ht)
        _ = ∑ i ∈ range (I1 + 1), S i t := by simp
        _ ≤ C0 := hSsum t ht
    linarith
  intro t ht
  have hE_le : E t ≤ E tb + (C0 + 6 * v * K / ((M:ℝ) * τ^2)) * (t - tb) := by
    rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · simp
    · have hcont : ContinuousOn E (Icc tb t) := fun u hu =>
        (hE_der u ⟨hu.1, hu.2.trans ht.2⟩).continuousAt.continuousWithinAt
      have hdiff : DifferentiableOn ℝ E (Ioo tb t) := fun u hu =>
        (hE_der u ⟨hu.1.le, hu.2.le.trans ht.2⟩).differentiableAt.differentiableWithinAt
      obtain ⟨ξ, hξ, hmv⟩ := exists_deriv_eq_slope E hlt hcont hdiff
      rw [(hE_der ξ ⟨hξ.1.le, hξ.2.le.trans ht.2⟩).deriv] at hmv
      have hb := hE_bound ξ ⟨hξ.1.le, hξ.2.le.trans ht.2⟩
      have := (eq_div_iff (sub_pos.2 hlt).ne').1 hmv
      nlinarith
  have hlhs : ∑ i ∈ Finset.filter (fun i : ℕ => x0 - τ ≤ (i:ℝ) / (M:ℝ)) (Finset.range (I1 + 1)), h i t ≤ E t := by
    calc ∑ i ∈ Finset.filter (fun i : ℕ => x0 - τ ≤ (i:ℝ) / (M:ℝ)) (Finset.range (I1 + 1)), h i t
        = ∑ i ∈ Finset.filter (fun i : ℕ => x0 - τ ≤ (i:ℝ) / (M:ℝ)) (Finset.range (I1 + 1)), w i t * h i t := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hf := (Finset.mem_filter.1 hi).2
          have hw1 : w i t = 1 := by
            apply step01_of_one_le
            rw [le_div_iff₀ τ0]
            have : t - tb ≤ 3 * τ := by linarith [ht.2]
            nlinarith
          rw [hw1, one_mul]
      _ ≤ E t := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i hi _ =>
          mul_nonneg (step01_nonneg _) (hnn i (Nat.lt_succ_iff.1 (mem_range.1 hi)) t ht)
  have hEtb : E tb = ∑ i ∈ range (I1 + 1), step01 (((i:ℝ) / (M:ℝ) - x_a) / τ) * h i tb := by
    simp [E, w]
  have hadd : (C0 + 6 * v * K / ((M:ℝ) * τ^2)) * (t - tb) ≤ 3 * C0 * τ + 18 * v * K / ((M:ℝ) * τ) := by
    have : t - tb ≤ 3 * τ := by linarith [ht.2]
    have hnn_b : 0 ≤ C0 + 6 * v * K / ((M:ℝ) * τ^2) := by positivity
    calc (C0 + 6 * v * K / ((M:ℝ) * τ^2)) * (t - tb)
        ≤ (C0 + 6 * v * K / ((M:ℝ) * τ^2)) * (3 * τ) := mul_le_mul_of_nonneg_left this hnn_b
      _ = 3 * C0 * τ + 18 * v * K / ((M:ℝ) * τ) := by field_simp; ring
  linarith

/-! ## Helper: lower bound on the dissipation integral along a birth curve -/

private lemma diss_birth_lower {g : ℝ → ℝ} (Cc : PLAN.Cost g)
    {a1 b1 c1' d1 lo xlo xhi hi t0 x0 c1 : ℝ} {σ : ℝ → ℝ} {Kσ : ℝ≥0}
    (ha1_pos : 0 < a1) (habψ : a1 < b1) (hbcψ : b1 < c1') (hcdψ : c1' < d1)
    (habφ : lo < xlo) (hcdφ : xhi < hi)
    (ht0b1 : t0 < b1) (hx0p : 0 < x0) (hc10 : 0 < c1)
    (σl : LipschitzWith Kσ σ)
    (σ_in : ∀ t ∈ Icc a1 d1, σ t ∈ Icc xlo xhi)
    (σ_x0 : ∀ t ∈ Icc a1 d1, x0 ≤ σ t)
    (σ_ioo : ∀ t ∈ Icc a1 d1, σ t ∈ Ioo (0:ℝ) 1)
    (σ_jmp : ∀ t ∈ Ioc b1 c1', c1 * sqrt (b1 - t0) ≤ PLAN.jump g σ t) :
    (c1' - b1) * (x0 * (c1 * sqrt (b1 - t0))^3 / 12)
      ≤ ∫ t in Ioc a1 d1, plat a1 b1 c1' d1 t * plat lo xlo xhi hi (σ t) * σ t
          * (PLAN.jump g σ t)^3 / 12 := by
  set ψ := plat a1 b1 c1' d1
  set φ := plat lo xlo xhi hi
  set J0 := c1 * sqrt (b1 - t0)
  have J0p : 0 < J0 := mul_pos hc10 (sqrt_pos.2 (sub_pos.2 ht0b1))
  have hj_meas : AEStronglyMeasurable (fun t => PLAN.jump g σ t) (volume.restrict (Ioc a1 d1)) := by
    set ε : ℕ → ℝ := fun k => 1 / ((k:ℝ) + 1)
    have εp : ∀ k, 0 < ε k := fun k => by positivity
    have εlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hm_seq : ∀ k, AEStronglyMeasurable (fun t => PLAN.zval g t (σ t - ε k) - PLAN.zval g t (σ t + ε k))
        (volume.restrict (Ioc a1 d1)) := fun k => by
      have hzm := PLAN.zval_meas Cc
      exact ((hzm.comp (measurable_id.prodMk (σl.continuous.measurable.sub measurable_const))).sub
        (hzm.comp (measurable_id.prodMk (σl.continuous.measurable.add measurable_const)))).aestronglyMeasurable
    refine aestronglyMeasurable_of_tendsto_ae atTop hm_seq ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have htpos : 0 < t := ha1_pos.trans ht.1
    have hioo := σ_ioo t ⟨ht.1.le, ht.2⟩
    have hl : Tendsto (fun k => σ t - ε k) atTop (𝓝[<] σ t) :=
      tendsto_nhdsWithin_iff.2 ⟨by simpa using εlim.const_sub (σ t),
        Filter.Eventually.of_forall fun k => by change σ t - ε k < σ t; linarith [εp k]⟩
    have hr : Tendsto (fun k => σ t + ε k) atTop (𝓝[>] σ t) :=
      tendsto_nhdsWithin_iff.2 ⟨by simpa using εlim.const_add (σ t),
        Filter.Eventually.of_forall fun k => by change σ t < σ t + ε k; linarith [εp k]⟩
    exact ((PLAN.Z_left Cc htpos hioo.1 hioo.2).comp hl).sub ((PLAN.Z_right Cc htpos hioo.1 hioo.2).comp hr)
  have hint : Integrable (fun t => ψ t * φ (σ t) * σ t * (PLAN.jump g σ t)^3/12) (volume.restrict (Ioc a1 d1)) := by
    have hm : AEStronglyMeasurable (fun t => ψ t * φ (σ t) * σ t * (PLAN.jump g σ t)^3/12)
        (volume.restrict (Ioc a1 d1)) := by
      have hc1' : Continuous (fun t => ψ t * φ (σ t) * σ t) :=
        ((plat_cont habψ hcdψ).mul ((plat_cont habφ hcdφ).comp σl.continuous)).mul σl.continuous
      exact ((hc1'.aestronglyMeasurable.mul (hj_meas.pow 3)).mul_const (12:ℝ)⁻¹).congr (Filter.Eventually.of_forall fun t => (div_eq_mul_inv _ _).symm)
    refine Integrable.of_bound hm ((g 0)^3 / 12) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hioo := σ_ioo t ⟨ht.1.le, ht.2⟩
    have hjp : 0 ≤ PLAN.jump g σ t := PLAN.jump_nonneg Cc (ha1_pos.trans ht.1)
    have hjl : PLAN.jump g σ t ≤ g 0 := by
      unfold PLAN.jump
      have a1' := PLAN.Pv_range Cc (ha1_pos.trans ht.1).le (PLAN.ymin g t (σ t))
      have a2' := PLAN.Pv_range Cc (ha1_pos.trans ht.1).le (PLAN.ymax g t (σ t))
      linarith [a1'.2, a2'.1]
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg (plat_nonneg _ _ _ _ t) (plat_nonneg _ _ _ _ _)) hioo.1.le) (pow_nonneg hjp 3)) (by norm_num))]
    have h1 : ψ t * φ (σ t) * σ t ≤ 1 := by
      calc ψ t * φ (σ t) * σ t ≤ 1 * 1 * 1 :=
          mul_le_mul (mul_le_mul (plat_le_one _ _ _ _ t) (plat_le_one _ _ _ _ _)
            (plat_nonneg _ _ _ _ _) zero_le_one) hioo.2.le hioo.1.le (by norm_num)
        _ = 1 := by ring
    calc ψ t * φ (σ t) * σ t * (PLAN.jump g σ t)^3 / 12 ≤ 1 * (g 0)^3 / 12 :=
        div_le_div_of_nonneg_right (mul_le_mul h1 (pow_le_pow_left₀ hjp hjl 3) (pow_nonneg hjp 3) zero_le_one) (by norm_num)
      _ = (g 0)^3 / 12 := by ring
  have hlow : ∀ t ∈ Ioc b1 c1', x0 * J0^3 / 12 ≤ ψ t * φ (σ t) * σ t * (PLAN.jump g σ t)^3 / 12 := by
    intro t ht
    have hψ1 : ψ t = 1 := plat_eq_one habψ hcdψ ⟨ht.1.le, ht.2⟩
    have hta : t ∈ Icc a1 d1 := ⟨(habψ.trans ht.1).le, ht.2.trans hcdψ.le⟩
    have hφ1 : φ (σ t) = 1 := plat_eq_one habφ hcdφ (σ_in t hta)
    have hJ : J0 ≤ PLAN.jump g σ t := σ_jmp t ht
    rw [hψ1, hφ1, one_mul, one_mul]
    have := mul_le_mul (σ_x0 t hta) (pow_le_pow_left₀ J0p.le hJ 3) (pow_nonneg J0p.le 3) (hx0p.le.trans (σ_x0 t hta))
    linarith
  have hnn_int : ∀ᵐ t ∂(volume.restrict (Ioc a1 d1)), 0 ≤ ψ t * φ (σ t) * σ t * (PLAN.jump g σ t)^3 / 12 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (plat_nonneg _ _ _ _ t)
      (plat_nonneg _ _ _ _ _)) (σ_ioo t ⟨ht.1.le, ht.2⟩).1.le)
      (pow_nonneg (PLAN.jump_nonneg Cc (ha1_pos.trans ht.1)) 3)) (by norm_num)
  have hsub_int := setIntegral_mono_set hint hnn_int (Filter.Eventually.of_forall fun _ h => Ioc_subset_Ioc habψ.le hcdψ.le h)
  have hconst_le := setIntegral_mono_on (integrableOn_const (by simp))
    (hint.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc habψ.le hcdψ.le) le_rfl)) measurableSet_Ioc hlow
  calc (c1' - b1) * (x0 * J0^3 / 12)
      = ∫ _ in Ioc b1 c1', x0 * J0^3 / 12 := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hbcψ.le]
    _ ≤ ∫ t in Ioc b1 c1', ψ t * φ (σ t) * σ t * (PLAN.jump g σ t)^3 / 12 := hconst_le
    _ ≤ ∫ t in Ioc a1 d1, ψ t * φ (σ t) * σ t * (PLAN.jump g σ t)^3 / 12 := hsub_int

/-! ## 3. Section 5.8, Case A: beta m^2 > 1/2 on the fibre -/

/-- **Section 5.8, Case A** (CRITERION.md): at a birth `(y0, t0, x0)` of a `C^3` cost `g`, if for some `x1`
in `(x0, 1)` the sign condition `SHARP.Sign` holds on `(t0, t2) × (x0/2, x1)` (from Lemmas 2, 3 and 12 (ii) when
`beta m^2 > 1/2` on the fibre), then `SHARP.Data` cannot hold on that window. -/
theorem caseA_no_convergence {g g1 g2 g3 : ℝ → ℝ} (C : PLAN.C3 g g1 g2 g3)
    {y0 t0 x0 d : ℝ} (B : PLAN.Birth g g1 y0 t0 x0 d)
    {K x1 t2 : ℝ} {M : ℕ → ℕ} {r a : ℕ → ℕ → ℝ → ℝ}
    (t02 : t0 < t2) (hx01 : x0 < x1) (hx11 : x1 < 1)
    (D : SHARP.Data t0 t2 (x0 / 2) x1 K M r a (PLAN.zval g))
    (S : SHARP.Sign t0 t2 M r a) : False := by
  have Cc := C.toCost
  have C2' := C.toC2
  have tp := B.t_pos
  have v0 := PLAN.v_pos Cc
  have x0p := B.x_pos C2'
  obtain ⟨t2', c0, c1, σ, t02', c00, c10, σl, σ0, σrng, σge, σjmp⟩ := PLAN.birth_window C B
  set δt := min (min (t2 - t0) (t2' - t0)) ((x1 - x0) / (2 * g 0))
  have δt0 : 0 < δt := lt_min (lt_min (sub_pos.2 t02) (sub_pos.2 t02')) (div_pos (sub_pos.2 hx01) (by linarith))
  set a1 := t0 + δt / 4
  set b1 := t0 + δt / 2
  set c1' := t0 + 3 * δt / 4
  set d1 := t0 + δt
  have t1_lt : a1 < d1 := by dsimp [a1, d1]; linarith
  have ha1_pos : 0 < a1 := by dsimp [a1]; linarith
  have habψ : a1 < b1 := by dsimp [a1, b1]; linarith
  have hbcψ : b1 < c1' := by dsimp [b1, c1']; linarith
  have hcdψ : c1' < d1 := by dsimp [c1', d1]; linarith
  have hd1_le : d1 ≤ t2 := by
    have : δt ≤ t2 - t0 := (min_le_left _ _).trans (min_le_left _ _)
    dsimp [d1]; linarith
  have hd1_le' : d1 ≤ t2' := by
    have : δt ≤ t2' - t0 := (min_le_left _ _).trans (min_le_right _ _)
    dsimp [d1]; linarith
  set lo := x0 / 2
  set xmid := (x0 + x1) / 2
  have lo0 : 0 < lo := by dsimp [lo]; linarith
  have lo_x0 : lo < x0 := by dsimp [lo]; linarith
  have x0_mid : x0 < xmid := by dsimp [xmid]; linarith
  have mid_x1 : xmid < x1 := by dsimp [xmid]; linarith
  have σ_in : ∀ t ∈ Icc t0 d1, σ t ∈ Icc x0 xmid := fun t ht => by
    refine ⟨σge t, ?_⟩
    have dl := σl.dist_le_mul t t0
    rw [Real.dist_eq, Real.dist_eq, σ0, Real.coe_toNNReal _ v0.le, abs_of_nonneg (sub_nonneg.2 ht.1)] at dl
    have hdt : δt ≤ (x1 - x0) / (2 * g 0) := min_le_right _ _
    have ht1 : t - t0 ≤ δt := by dsimp [d1] at ht; linarith [ht.2]
    have hmul : g 0 * (t - t0) ≤ (x1 - x0) / 2 := by
      calc g 0 * (t - t0) ≤ g 0 * ((x1 - x0) / (2 * g 0)) := mul_le_mul_of_nonneg_left (ht1.trans hdt) v0.le
        _ = (x1 - x0) / 2 := by field_simp
    have := (le_abs_self (σ t - x0)).trans dl
    dsimp [xmid]; linarith
  have σ_ioo : ∀ t ∈ Icc a1 d1, σ t ∈ Ioo (0:ℝ) 1 := fun t ht => by
    have hm := σ_in t ⟨by dsimp [a1] at ht; linarith [ht.1], ht.2⟩
    exact ⟨x0p.trans_le hm.1, hm.2.trans_lt (mid_x1.trans hx11)⟩
  set ψ := plat a1 b1 c1' d1
  set ψd := plat' a1 b1 c1' d1
  set φ := plat lo x0 xmid x1
  set φd := plat' lo x0 xmid x1
  set Btot : ℝ := max (max 1 (3/2 * (1/(b1 - a1) + 1/(d1 - c1'))))
    (max 1 (3/2 * (1/(x0 - lo) + 1/(x1 - xmid))))
  have B0 : 0 ≤ Btot := le_trans zero_le_one ((le_max_left _ _).trans (le_max_left _ _))
  have ⟨sT, Lp, pT⟩ := prod_test ha1_pos t1_lt lo0 (lo_x0.trans (x0_mid.trans mid_x1)) hx11
    B0 B0 le_rfl (plat_hasDerivAt habψ hcdψ) plat'_cont (plat_hasDerivAt lo_x0 mid_x1) plat'_cont
    (fun t => ⟨(plat_abs_le_one _ _ _ _ t).trans ((le_max_left _ _).trans (le_max_left _ _)),
      (plat'_abs_le habψ hcdψ t).trans ((le_max_right _ _).trans (le_max_left _ _))⟩)
    (fun x => ⟨(plat_abs_le_one _ _ _ _ x).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (plat'_abs_le lo_x0 mid_x1 x).trans ((le_max_right _ _).trans (le_max_right _ _))⟩)
    (fun t ht => ⟨plat_eq_zero_of_out habψ hcdψ ht, plat'_eq_zero_of_out habψ hcdψ ht⟩)
    (fun x hx => ⟨plat_eq_zero_of_out lo_x0 mid_x1 hx, plat'_eq_zero_of_out lo_x0 mid_x1 hx⟩)
  have ⟨hweak, hdiss⟩ := prod_planner_and_diss Cc ha1_pos t1_lt lo0 (lo_x0.trans (x0_mid.trans mid_x1)) hx11
    (plat_hasDerivAt habψ hcdψ) (plat_hasDerivAt lo_x0 mid_x1)
    (plat_nonneg a1 b1 c1' d1) (plat_nonneg lo x0 xmid x1)
    (fun t ht => ⟨plat_eq_zero_of_out habψ hcdψ ht, plat'_eq_zero_of_out habψ hcdψ ht⟩)
    (fun x hx => ⟨plat_eq_zero_of_out lo_x0 mid_x1 hx, plat'_eq_zero_of_out lo_x0 mid_x1 hx⟩)
    pT σl σ_ioo
  have sub_t : Icc a1 d1 ⊆ Icc t0 t2 := fun t ht => ⟨by dsimp [a1] at ht; linarith [ht.1], ht.2.trans hd1_le⟩
  have Dsub : SHARP.Data a1 d1 lo x1 K M r a (PLAN.zval g) := by
    refine ⟨t1_lt, D.K0, fun n => ?_, D.Mlim, D.zm, D.zb, ?_⟩
    · have F := D.fin n
      exact ⟨F.M0, F.rc, F.ac, fun i i1 iM t ht => F.eq2 i i1 iM t (sub_t ht),
        fun i iM t ht => F.rb i iM t (sub_t ht), fun i iM t ht => F.ab i iM t (sub_t ht),
        fun t ht => F.asum t (sub_t ht)⟩
    · refine squeeze_zero (fun n => integral_nonneg fun q => by
        unfold SHARP.on; exact Set.indicator_nonneg (fun _ _ => abs_nonneg _) _) (fun n => ?_) D.conv
      have hsub_m : SHARP.mu a1 d1 ≤ SHARP.mu t0 t2 := by
        unfold SHARP.mu
        exact Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc (by dsimp [a1]; linarith) hd1_le) le_rfl) le_rfl
      refine integral_mono_measure hsub_m (Filter.Eventually.of_forall fun q => by
        unfold SHARP.on; exact Set.indicator_nonneg (fun _ _ => abs_nonneg _) _) ?_
      refine SHARP.mu_int (C := 3 * K) (by
        unfold SHARP.on
        exact (((SHARP.hat_meas (D.fin n).rc).add (SHARP.hat_meas (D.fin n).ac)).sub D.zm).abs.indicator
          (measurable_snd measurableSet_Ioc)) fun q h1 _ => ?_
      unfold SHARP.on
      by_cases hq : q.2 ∈ Ioc lo x1
      · rw [Set.indicator_of_mem (show q ∈ {p : ℝ × ℝ | p.2 ∈ Ioc lo x1} from hq)]
        have hr := abs_le.1 ((D.fin n).rb _ (SHARP.idx_lt (D.fin n).M0 q.2) _ h1)
        have ha := (D.fin n).ab _ (SHARP.idx_lt (D.fin n).M0 q.2) _ h1
        have hz := abs_le.1 (D.zb q.1 q.2)
        rw [abs_abs]
        unfold SHARP.hat
        exact abs_le.2 ⟨by linarith [hr.1, ha.1, hz.2], by linarith [hr.2, ha.2, hz.1]⟩
      · rw [Set.indicator_of_notMem (show q ∉ {p : ℝ × ℝ | p.2 ∈ Ioc lo x1} from hq), abs_zero]
        linarith [D.K0]
  obtain ⟨h6, h7⟩ := SHARP.lemma13 Dsub sT hweak
  obtain ⟨s, k, hs1, hk0, dseq, dlim, err, errnn, errsum, hsign⟩ := S
  have hψc : Continuous ψ := plat_cont habψ hcdψ
  have hw_cont : ∀ n i, Continuous fun t => ψ t * φ ((i:ℝ)/(M n)) * ((i:ℝ)/(M n)) := fun n i =>
    (hψc.mul continuous_const).mul continuous_const
  have hE2_lim : Tendsto (fun n => ∫ t in a1..d1, ∑ i ∈ range (M n), ψ t * φ ((i:ℝ)/(M n)) * ((i:ℝ)/(M n))
      * (r n (i-1) t - r n i t)^2) atTop (𝓝 0) := by
    have hlo : ∀ n, 0 ≤ ∫ t in a1..d1, ∑ i ∈ range (M n), ψ t * φ ((i:ℝ)/(M n)) * ((i:ℝ)/(M n))
        * (r n (i-1) t - r n i t)^2 := fun n =>
      intervalIntegral.integral_nonneg t1_lt.le fun t _ =>
        Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (mul_nonneg (plat_nonneg _ _ _ _ t)
          (plat_nonneg _ _ _ _ _)) (by positivity)) (sq_nonneg _)
    have hup : ∀ n, k * (∫ t in a1..d1, ∑ i ∈ range (M n), ψ t * φ ((i:ℝ)/(M n)) * ((i:ℝ)/(M n))
          * (r n (i-1) t - r n i t)^2)
        ≤ s * (∫ t in a1..d1, ∑ i ∈ range (M n), ψ t * φ ((i:ℝ)/(M n)) * ((i:ℝ)/(M n))
            * ((2 * a n i t - (r n (i-1) t - r n i t)) * (r n (i-1) t - r n i t)))
          + (d1 - a1) * Btot^2 * dseq n := by
      intro n
      have hpoint : ∀ t ∈ Icc a1 d1,
          k * ∑ i ∈ range (M n), ψ t * φ ((i:ℝ)/(M n)) * ((i:ℝ)/(M n)) * (r n (i-1) t - r n i t)^2
          ≤ s * ∑ i ∈ range (M n), ψ t * φ ((i:ℝ)/(M n)) * ((i:ℝ)/(M n))
              * ((2 * a n i t - (r n (i-1) t - r n i t)) * (r n (i-1) t - r n i t))
            + Btot^2 * dseq n := by
        intro t ht
        rw [Finset.mul_sum, Finset.mul_sum]
        have hterm : ∀ i ∈ range (M n),
            k * (ψ t * φ ((i:ℝ)/(M n)) * ((i:ℝ)/(M n)) * (r n (i-1) t - r n i t)^2)
            ≤ s * (ψ t * φ ((i:ℝ)/(M n)) * ((i:ℝ)/(M n))
                * ((2 * a n i t - (r n (i-1) t - r n i t)) * (r n (i-1) t - r n i t)))
              + Btot^2 * err n i t := by
          intro i hi
          have iM := mem_range.1 hi
          by_cases i0 : i = 0
          · subst i0; simp [mul_nonneg (sq_nonneg Btot) (errnn n 0 t)]
          · have i1 : 1 ≤ i := Nat.one_le_iff_ne_zero.2 i0
            have hw : 0 ≤ ψ t * φ ((i:ℝ)/(M n)) * ((i:ℝ)/(M n)) :=
              mul_nonneg (mul_nonneg (plat_nonneg _ _ _ _ t) (plat_nonneg _ _ _ _ _)) (by positivity)
            have hwb : ψ t * φ ((i:ℝ)/(M n)) * ((i:ℝ)/(M n)) ≤ Btot^2 := by
              have hxi : (i:ℝ)/(M n) ≤ 1 := div_le_one_of_le₀ (Nat.cast_le.2 iM.le) (Nat.cast_nonneg _)
              have hB1 : (1:ℝ) ≤ Btot := (le_max_left _ _).trans (le_max_left _ _)
              calc _ ≤ 1 * 1 * 1 := mul_le_mul (mul_le_mul (plat_le_one _ _ _ _ t)
                    (plat_le_one _ _ _ _ _) (plat_nonneg _ _ _ _ _) zero_le_one) hxi (by positivity) (by norm_num)
                _ ≤ Btot^2 := by nlinarith
            have hm := mul_le_mul_of_nonneg_left (hsign n i i1 iM t (sub_t ht)) hw
            have herr := mul_le_mul_of_nonneg_right hwb (errnn n i t)
            linarith
        calc ∑ i ∈ range (M n), k * _ ≤ ∑ i ∈ range (M n), (s * _ + Btot^2 * err n i t) := Finset.sum_le_sum hterm
          _ = ∑ i ∈ range (M n), s * _ + Btot^2 * ∑ i ∈ range (M n), err n i t := by
              rw [Finset.sum_add_distrib]; congr 1; rw [← Finset.mul_sum]
          _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left (errsum n t (sub_t ht)) (sq_nonneg Btot)]
      have hi1 : IntervalIntegrable (fun t => k * ∑ i ∈ range (M n), ψ t * φ ((i:ℝ)/(M n)) * ((i:ℝ)/(M n))
          * (r n (i-1) t - r n i t)^2) volume a1 d1 :=
        (continuous_const.mul (cont_sum (Finset.range (M n)) fun i _ =>
          (hw_cont n i).mul (((((D.fin n).rc (i-1)).sub ((D.fin n).rc i)).pow 2)))).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun t => s * ∑ i ∈ range (M n), ψ t * φ ((i:ℝ)/(M n)) * ((i:ℝ)/(M n))
          * ((2 * a n i t - (r n (i-1) t - r n i t)) * (r n (i-1) t - r n i t))) volume a1 d1 :=
        (continuous_const.mul (cont_sum (Finset.range (M n)) fun i _ =>
          (hw_cont n i).mul (((continuous_const.mul ((D.fin n).ac i)).sub
            (((D.fin n).rc (i-1)).sub ((D.fin n).rc i))).mul
            (((D.fin n).rc (i-1)).sub ((D.fin n).rc i))))).intervalIntegrable _ _
      have hmo := intervalIntegral.integral_mono_on t1_lt.le hi1 (hi2.add intervalIntegrable_const) hpoint
      rw [intervalIntegral.integral_add hi2 intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmo
      linarith [show (d1 - a1) * (Btot^2 * dseq n) = (d1 - a1) * Btot^2 * dseq n by ring]
    have hrhs : Tendsto (fun n => (s * (∫ t in a1..d1, ∑ i ∈ range (M n), ψ t * φ ((i:ℝ)/(M n)) * ((i:ℝ)/(M n))
          * ((2 * a n i t - (r n (i-1) t - r n i t)) * (r n (i-1) t - r n i t)))
        + (d1 - a1) * Btot^2 * dseq n) / k) atTop (𝓝 0) := by
      have t1 := h6.const_mul s; rw [mul_zero] at t1
      have t2 := dlim.const_mul ((d1 - a1) * Btot^2); rw [mul_zero] at t2
      have t12 := (t1.add t2).div_const k; rw [add_zero, zero_div] at t12; exact t12.congr fun n => by ring
    exact squeeze_zero hlo (fun n => (le_div_iff₀' hk0).2 (hup n)) hrhs
  have hce_lim : Tendsto (fun n => ∫ t in a1..d1, ∑ i ∈ range (M n), ψ t * φ ((i:ℝ)/(M n)) * ((i:ℝ)/(M n))
      * |(2 * a n i t - (r n (i-1) t - r n i t)) * (r n (i-1) t - r n i t)|) atTop (𝓝 0) := by
    have hlo : ∀ n, 0 ≤ ∫ t in a1..d1, ∑ i ∈ range (M n), ψ t * φ ((i:ℝ)/(M n)) * ((i:ℝ)/(M n))
        * |(2 * a n i t - (r n (i-1) t - r n i t)) * (r n (i-1) t - r n i t)| := fun n =>
      intervalIntegral.integral_nonneg t1_lt.le fun t _ =>
        Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (mul_nonneg (plat_nonneg _ _ _ _ t)
          (plat_nonneg _ _ _ _ _)) (by positivity)) (abs_nonneg _)
    have hup : ∀ n, (∫ t in a1..d1, ∑ i ∈ range (M n), ψ t * φ ((i:ℝ)/(M n)) * ((i:ℝ)/(M n))
          * |(2 * a n i t - (r n (i-1) t - r n i t)) * (r n (i-1) t - r n i t)|)
        ≤ s * (∫ t in a1..d1, ∑ i ∈ range (M n), ψ t * φ ((i:ℝ)/(M n)) * ((i:ℝ)/(M n))
            * ((2 * a n i t - (r n (i-1) t - r n i t)) * (r n (i-1) t - r n i t)))
          + 2 * (d1 - a1) * Btot^2 * dseq n := by
      intro n
      have hpoint : ∀ t ∈ Icc a1 d1,
          ∑ i ∈ range (M n), ψ t * φ ((i:ℝ)/(M n)) * ((i:ℝ)/(M n))
            * |(2 * a n i t - (r n (i-1) t - r n i t)) * (r n (i-1) t - r n i t)|
          ≤ s * ∑ i ∈ range (M n), ψ t * φ ((i:ℝ)/(M n)) * ((i:ℝ)/(M n))
              * ((2 * a n i t - (r n (i-1) t - r n i t)) * (r n (i-1) t - r n i t))
            + 2 * Btot^2 * dseq n := by
        intro t ht
        rw [Finset.mul_sum]
        have hterm : ∀ i ∈ range (M n),
            ψ t * φ ((i:ℝ)/(M n)) * ((i:ℝ)/(M n))
              * |(2 * a n i t - (r n (i-1) t - r n i t)) * (r n (i-1) t - r n i t)|
            ≤ s * (ψ t * φ ((i:ℝ)/(M n)) * ((i:ℝ)/(M n))
                * ((2 * a n i t - (r n (i-1) t - r n i t)) * (r n (i-1) t - r n i t)))
              + 2 * Btot^2 * err n i t := by
          intro i hi
          have iM := mem_range.1 hi
          by_cases i0 : i = 0
          · subst i0; have : 0 ≤ 2 * Btot^2 * err n 0 t := mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg Btot)) (errnn n 0 t)
            simp [this]
          · have i1 : 1 ≤ i := Nat.one_le_iff_ne_zero.2 i0
            have hw : 0 ≤ ψ t * φ ((i:ℝ)/(M n)) * ((i:ℝ)/(M n)) :=
              mul_nonneg (mul_nonneg (plat_nonneg _ _ _ _ t) (plat_nonneg _ _ _ _ _)) (by positivity)
            have hwb : ψ t * φ ((i:ℝ)/(M n)) * ((i:ℝ)/(M n)) ≤ Btot^2 := by
              have hxi : (i:ℝ)/(M n) ≤ 1 := div_le_one_of_le₀ (Nat.cast_le.2 iM.le) (Nat.cast_nonneg _)
              have hB1 : (1:ℝ) ≤ Btot := (le_max_left _ _).trans (le_max_left _ _)
              calc _ ≤ 1 * 1 * 1 := mul_le_mul (mul_le_mul (plat_le_one _ _ _ _ t)
                    (plat_le_one _ _ _ _ _) (plat_nonneg _ _ _ _ _) zero_le_one) hxi (by positivity) (by norm_num)
                _ ≤ Btot^2 := by nlinarith
            set u := s * ((2 * a n i t - (r n (i-1) t - r n i t)) * (r n (i-1) t - r n i t))
            have hsu : |u| = |(2 * a n i t - (r n (i-1) t - r n i t)) * (r n (i-1) t - r n i t)| := by
              rw [abs_mul, hs1, one_mul]
            have hs' : -err n i t ≤ u := by
              have := hsign n i i1 iM t (sub_t ht)
              nlinarith [sq_nonneg (r n (i-1) t - r n i t)]
            have habs : |u| ≤ u + 2 * err n i t := abs_le.2 ⟨by linarith [errnn n i t], by linarith [errnn n i t]⟩
            rw [← hsu]
            have := mul_le_mul_of_nonneg_left habs hw
            have := mul_le_mul_of_nonneg_right hwb (errnn n i t)
            linarith
        calc ∑ i ∈ range (M n), _ ≤ ∑ i ∈ range (M n), (s * _ + 2 * Btot^2 * err n i t) := Finset.sum_le_sum hterm
          _ = ∑ i ∈ range (M n), s * _ + 2 * Btot^2 * ∑ i ∈ range (M n), err n i t := by
              rw [Finset.sum_add_distrib]; congr 1; rw [← Finset.mul_sum]
          _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left (errsum n t (sub_t ht)) (by positivity : 0 ≤ 2 * Btot^2)]
      have hi1 : IntervalIntegrable (fun t => ∑ i ∈ range (M n), ψ t * φ ((i:ℝ)/(M n)) * ((i:ℝ)/(M n))
          * |(2 * a n i t - (r n (i-1) t - r n i t)) * (r n (i-1) t - r n i t)|) volume a1 d1 :=
        (cont_sum (Finset.range (M n)) fun i _ =>
          (hw_cont n i).mul ((((continuous_const.mul ((D.fin n).ac i)).sub
            (((D.fin n).rc (i-1)).sub ((D.fin n).rc i))).mul
            (((D.fin n).rc (i-1)).sub ((D.fin n).rc i))).abs)).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun t => s * ∑ i ∈ range (M n), ψ t * φ ((i:ℝ)/(M n)) * ((i:ℝ)/(M n))
          * ((2 * a n i t - (r n (i-1) t - r n i t)) * (r n (i-1) t - r n i t))) volume a1 d1 :=
        (continuous_const.mul (cont_sum (Finset.range (M n)) fun i _ =>
          (hw_cont n i).mul (((continuous_const.mul ((D.fin n).ac i)).sub
            (((D.fin n).rc (i-1)).sub ((D.fin n).rc i))).mul
            (((D.fin n).rc (i-1)).sub ((D.fin n).rc i))))).intervalIntegrable _ _
      have hmo := intervalIntegral.integral_mono_on t1_lt.le hi1 (hi2.add intervalIntegrable_const) hpoint
      rw [intervalIntegral.integral_add hi2 intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul,
        intervalIntegral.integral_const_mul] at hmo
      linarith [show (d1 - a1) * (2 * Btot^2 * dseq n) = 2 * (d1 - a1) * Btot^2 * dseq n by ring]
    have hrhs : Tendsto (fun n => s * (∫ t in a1..d1, ∑ i ∈ range (M n), ψ t * φ ((i:ℝ)/(M n)) * ((i:ℝ)/(M n))
          * ((2 * a n i t - (r n (i-1) t - r n i t)) * (r n (i-1) t - r n i t)))
        + 2 * (d1 - a1) * Btot^2 * dseq n) atTop (𝓝 0) := by
      have t1 := h6.const_mul s; rw [mul_zero] at t1
      have t2 := dlim.const_mul (2 * (d1 - a1) * Btot^2); rw [mul_zero] at t2
      have t12 := t1.add t2; rw [add_zero] at t12; exact t12.congr fun n => by ring
    exact squeeze_zero hlo hup hrhs
  have hwk_nonpos : SHARP.wk a1 d1 (fun t x => ψ t * φ x) (fun t x => ψd t * φ x) (fun t x => ψ t * φd x)
      (PLAN.zval g) (fun v => v^2/2) (fun v => v^3/3) (fun v => v^3/6) ≤ 0 := by
    have hup_lim : Tendsto (fun n => (7 * K / 6) * (∫ t in a1..d1, ∑ i ∈ range (M n),
          ψ t * φ ((i:ℝ)/(M n)) * ((i:ℝ)/(M n)) * (r n (i-1) t - r n i t)^2)
        + (K / 2) * (∫ t in a1..d1, ∑ i ∈ range (M n),
          ψ t * φ ((i:ℝ)/(M n)) * ((i:ℝ)/(M n))
            * |(2 * a n i t - (r n (i-1) t - r n i t)) * (r n (i-1) t - r n i t)|)) atTop (𝓝 0) := by
      have t1 := hE2_lim.const_mul (7 * K / 6); rw [mul_zero] at t1
      have t2 := hce_lim.const_mul (K / 2); rw [mul_zero] at t2
      have t12 := t1.add t2; rw [add_zero] at t12; exact t12.congr fun n => by ring
    refine le_of_tendsto_of_tendsto h7 hup_lim (Filter.Eventually.of_forall fun n => ?_)
    dsimp only
    have hi1 : IntervalIntegrable (fun t => ∑ i ∈ range (M n), ψ t * φ ((i:ℝ)/(M n)) * ((i:ℝ)/(M n))
        * (r n i t * (r n (i-1) t - r n i t)^2 / 2 + (r n (i-1) t - r n i t)^3 / 3
          - r n i t * ((2 * a n i t - (r n (i-1) t - r n i t)) * (r n (i-1) t - r n i t)) / 2)) volume a1 d1 :=
      (cont_sum (Finset.range (M n)) fun i _ =>
        (hw_cont n i).mul (by
          have hr1 := (D.fin n).rc i; have hr0 := (D.fin n).rc (i-1); have ha1' := (D.fin n).ac i
          fun_prop)).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun t => (7 * K / 6) * ∑ i ∈ range (M n), ψ t * φ ((i:ℝ)/(M n)) * ((i:ℝ)/(M n))
        * (r n (i-1) t - r n i t)^2) volume a1 d1 :=
      (continuous_const.mul (cont_sum (Finset.range (M n)) fun i _ =>
        (hw_cont n i).mul (((((D.fin n).rc (i-1)).sub ((D.fin n).rc i)).pow 2)))).intervalIntegrable _ _
    have hi3 : IntervalIntegrable (fun t => (K / 2) * ∑ i ∈ range (M n), ψ t * φ ((i:ℝ)/(M n)) * ((i:ℝ)/(M n))
        * |(2 * a n i t - (r n (i-1) t - r n i t)) * (r n (i-1) t - r n i t)|) volume a1 d1 :=
      (continuous_const.mul (cont_sum (Finset.range (M n)) fun i _ =>
        (hw_cont n i).mul ((((continuous_const.mul ((D.fin n).ac i)).sub
          (((D.fin n).rc (i-1)).sub ((D.fin n).rc i))).mul
          (((D.fin n).rc (i-1)).sub ((D.fin n).rc i))).abs))).intervalIntegrable _ _
    have hmo := intervalIntegral.integral_mono_on t1_lt.le hi1 (hi2.add hi3) fun t ht => by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i hi => ?_
      have iM := mem_range.1 hi
      by_cases i0 : i = 0
      · subst i0; simp
      · have hw : 0 ≤ ψ t * φ ((i:ℝ)/(M n)) * ((i:ℝ)/(M n)) :=
          mul_nonneg (mul_nonneg (plat_nonneg _ _ _ _ t) (plat_nonneg _ _ _ _ _)) (by positivity)
        have hri := abs_le.1 ((D.fin n).rb i iM t (sub_t ht))
        have hr0 := abs_le.1 ((D.fin n).rb (i-1) (by omega) t (sub_t ht))
        set e := r n (i-1) t - r n i t
        set c := 2 * a n i t - e
        have he : e ≤ 2 * K := by linarith [hr0.2, hri.1]
        have h1 : r n i t * e^2 / 2 ≤ K / 2 * e^2 := by nlinarith [hri.2, sq_nonneg e]
        have h2 : e^3 / 3 ≤ 2 * K / 3 * e^2 := by nlinarith [he, sq_nonneg e]
        have h3 : -(r n i t * (c * e) / 2) ≤ K / 2 * |c * e| := by
          have : |r n i t * (c * e)| ≤ K * |c * e| := by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_right ((D.fin n).rb i iM t (sub_t ht)) (abs_nonneg _)
          linarith [(abs_le.1 this).1]
        nlinarith
    rw [intervalIntegral.integral_add hi2 hi3, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hmo
    exact hmo
  have hge := diss_birth_lower Cc ha1_pos habψ hbcψ hcdψ lo_x0 mid_x1 (show t0 < b1 by dsimp [b1]; linarith) x0p c10
    σl (fun t ht => σ_in t ⟨by dsimp [a1] at ht; linarith [ht.1], ht.2⟩)
    (fun t ht => σge t) σ_ioo
    (fun t ht => le_trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by linarith [ht.1])) c10.le)
      (σjmp t ⟨by dsimp [b1] at ht; linarith [ht.1], (ht.2.trans hcdψ.le).trans hd1_le'⟩).1)
  have hpos : 0 < (c1' - b1) * (x0 * (c1 * sqrt (b1 - t0))^3 / 12) := by
    have hbp : 0 < b1 - t0 := by dsimp [b1]; linarith
    have hjp : 0 < c1 * sqrt (b1 - t0) := mul_pos c10 (sqrt_pos.2 hbp)
    exact mul_pos (sub_pos.2 hbcψ) (by positivity)
  linarith

/-! ## 4. Section 5.8, Case B: beta m^2 < 1/2 on the fibre -/

/-- **Section 5.8, Case B** (CRITERION.md): at a birth `(y0, t0, x0)` of a `C^3` cost `g`, suppose
`θ ∈ (0, 1/2)`, `C0 ≥ 0`, `K ≥ 0`, and for every sufficiently small `τ > 0` there is a sequence `M_n → ∞`
with `SHARP.Data` on `(t0 + τ, t0 + 2τ) × (x0 - τ, x0 + (2v+1)τ)`, `e_i ≥ 0`, and the moving-window bound (8)
`∑_{x0 - τ ≤ i/M_n ≤ x0 + (2v+1)τ} (a_i - θ e_i)^+ ≤ 3 C0 τ + δ_n` (`δ_n → 0`).
Comparing `Diss ≥ c' τ^{5/2}` (from `PLAN.birth_window` + `PLAN.diss_curve`) with `Diss ≤ C τ^3`
(from `SHARP.lemma13`) yields `False`. -/
theorem caseB_no_convergence {g g1 g2 g3 : ℝ → ℝ} (C : PLAN.C3 g g1 g2 g3)
    {y0 t0 x0 d : ℝ} (B : PLAN.Birth g g1 y0 t0 x0 d)
    {θ C0 K τmax : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1/2) (hC0 : 0 ≤ C0) (hK : 0 ≤ K) (hτmax : 0 < τmax)
    (hdata : ∀ τ : ℝ, 0 < τ → τ < τmax →
      ∃ (M : ℕ → ℕ) (r a : ℕ → ℕ → ℝ → ℝ) (δ : ℕ → ℝ),
        Tendsto δ atTop (𝓝 0) ∧ (∀ n, 0 ≤ δ n) ∧
        SHARP.Data (t0 + τ) (t0 + 2 * τ) (x0 - τ) (x0 + (2 * g 0 + 1) * τ) K M r a (PLAN.zval g) ∧
        (∀ n i, 1 ≤ i → i < M n → ∀ t ∈ Icc (t0 + τ) (t0 + 2 * τ),
          0 ≤ r n (i - 1) t - r n i t) ∧
        (∀ n, ∀ t ∈ Icc (t0 + τ) (t0 + 2 * τ),
          ∑ i ∈ Finset.filter (fun i : ℕ => x0 - τ ≤ (i:ℝ) / (M n : ℝ) ∧ (i:ℝ) / (M n : ℝ) ≤ x0 + (2 * g 0 + 1) * τ) (Finset.range (M n)),
            max (a n i t - θ * (r n (i - 1) t - r n i t)) 0 ≤ 3 * C0 * τ + δ n)) : False := by
  have Cc := C.toCost
  have C2' := C.toC2
  have tp := B.t_pos
  have v0 := PLAN.v_pos Cc
  have x0p := B.x_pos C2'
  have x01 := B.x_lt C2'
  obtain ⟨t2', c0, c1, σ, t02', c00, c10, σl, σ0, σrng, σge, σjmp⟩ := PLAN.birth_window C B
  set α : ℝ := 1 - 2 * θ
  have α0 : 0 < α := by dsimp [α]; linarith
  set C1 : ℝ := (7 * K / 6 + K / 2) * (2 / α)^2 + K * (2 / α)
  have C10 : 0 ≤ C1 := by positivity
  set clow : ℝ := x0 * c1^3 / 24
  have clow0 : 0 < clow := by positivity
  set τbd := min (min (min τmax ((t2' - t0) / 2)) (x0 / 2)) ((1 - x0) / (2 * g 0 + 1))
  have τbd0 : 0 < τbd :=
    lt_min (lt_min (lt_min hτmax (by linarith)) (by linarith)) (div_pos (by linarith) (by linarith))
  set τ_alg := (clow / (9 * C1 * C0^2 + 1))^2
  have τ_alg0 : 0 < τ_alg := by positivity
  set τ := min (τbd / 2) (τ_alg / 2)
  have τ0 : 0 < τ := lt_min (by linarith) (by linarith)
  have hτ_max : τ < τmax := by
    have : τ < τbd := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    exact this.trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have hτ_le_bd : τ ≤ τbd := le_trans (show τ ≤ τbd / 2 from min_le_left _ _) (by linarith [τbd0])
  have hτ_t2' : t0 + 2 * τ ≤ t2' := by
    have h1 : τbd ≤ (t2' - t0) / 2 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
    linarith
  have hτ_lo : 0 < x0 - τ := by
    have h1 : τbd ≤ x0 / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have h2 : τ < τbd := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    linarith
  have hτ_hi : x0 + (2 * g 0 + 1) * τ < 1 := by
    have hlt_bd : τ < τbd := lt_of_le_of_lt (show τ ≤ τbd / 2 from min_le_left _ _) (by linarith [τbd0])
    have : τ < (1 - x0) / (2 * g 0 + 1) := lt_of_lt_of_le hlt_bd (min_le_right _ _)
    have := mul_lt_mul_of_pos_left this (show 0 < 2 * g 0 + 1 by linarith)
    rw [mul_div_cancel₀ _ (by linarith)] at this
    linarith
  have hτ_alg : 9 * C1 * C0^2 * sqrt τ < clow := by
    have hlt : τ < τ_alg := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hsq : sqrt τ < clow / (9 * C1 * C0^2 + 1) := by
      have := sqrt_lt_sqrt τ0.le hlt
      rwa [sqrt_sq (by positivity)] at this
    have h1 : 9 * C1 * C0^2 * sqrt τ ≤ (9 * C1 * C0^2 + 1) * sqrt τ := by nlinarith [sqrt_nonneg τ]
    have h2 : (9 * C1 * C0^2 + 1) * sqrt τ < clow := by
      have := mul_lt_mul_of_pos_left hsq (by positivity : 0 < 9 * C1 * C0^2 + 1)
      rwa [mul_div_cancel₀ _ (by positivity)] at this
    linarith
  obtain ⟨M, r, a, δ, δlim, δnn, D, he_nn, hH_bd⟩ := hdata τ τ0 hτ_max
  set a1 := t0 + τ
  set b1 := t0 + 5 * τ / 4
  set c1' := t0 + 7 * τ / 4
  set d1 := t0 + 2 * τ
  set lo := x0 - τ
  set xlo := x0
  set xhi := x0 + 2 * g 0 * τ
  set hi := x0 + (2 * g 0 + 1) * τ
  have ha1_pos : 0 < a1 := by dsimp [a1]; linarith
  have t1_lt : a1 < d1 := by dsimp [a1, d1]; linarith
  have habψ : a1 < b1 := by dsimp [a1, b1]; linarith
  have hbcψ : b1 < c1' := by dsimp [b1, c1']; linarith
  have hcdψ : c1' < d1 := by dsimp [c1', d1]; linarith
  have habφ : lo < xlo := by dsimp [lo, xlo]; linarith
  have hcdφ : xhi < hi := by dsimp [xhi, hi]; linarith
  have lo_lt_hi : lo < hi := by dsimp [lo, hi]; nlinarith [τ0, v0]
  set ψ := plat a1 b1 c1' d1
  set ψd := plat' a1 b1 c1' d1
  set φ := plat lo xlo xhi hi
  set φd := plat' lo xlo xhi hi
  set Btot : ℝ := max (max 1 (3/2 * (1/(b1 - a1) + 1/(d1 - c1'))))
    (max 1 (3/2 * (1/(xlo - lo) + 1/(hi - xhi))))
  have B0 : 0 ≤ Btot := le_trans zero_le_one ((le_max_left _ _).trans (le_max_left _ _))
  have ⟨sT, Lp, pT⟩ := prod_test ha1_pos t1_lt hτ_lo lo_lt_hi hτ_hi
    B0 B0 le_rfl (plat_hasDerivAt habψ hcdψ) plat'_cont (plat_hasDerivAt habφ hcdφ) plat'_cont
    (fun t => ⟨(plat_abs_le_one _ _ _ _ t).trans ((le_max_left _ _).trans (le_max_left _ _)),
      (plat'_abs_le habψ hcdψ t).trans ((le_max_right _ _).trans (le_max_left _ _))⟩)
    (fun x => ⟨(plat_abs_le_one _ _ _ _ x).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (plat'_abs_le habφ hcdφ x).trans ((le_max_right _ _).trans (le_max_right _ _))⟩)
    (fun t ht => ⟨plat_eq_zero_of_out habψ hcdψ ht, plat'_eq_zero_of_out habψ hcdψ ht⟩)
    (fun x hx => ⟨plat_eq_zero_of_out habφ hcdφ hx, plat'_eq_zero_of_out habφ hcdφ hx⟩)
  have σ_in : ∀ t ∈ Icc a1 d1, σ t ∈ Icc xlo xhi := fun t ht => by
    refine ⟨σge t, ?_⟩
    have dl := σl.dist_le_mul t t0
    rw [Real.dist_eq, Real.dist_eq, σ0, Real.coe_toNNReal _ v0.le,
      abs_of_nonneg (show 0 ≤ t - t0 by dsimp [a1] at ht; linarith [ht.1])] at dl
    have ht1 : t - t0 ≤ 2 * τ := by dsimp [d1] at ht; linarith [ht.2]
    have hle := (abs_le.1 dl).2
    dsimp [xlo, xhi] at *; nlinarith [hle, ht1, v0]
  have σ_ioo : ∀ t ∈ Icc a1 d1, σ t ∈ Ioo (0:ℝ) 1 := fun t ht => by
    have hm := σ_in t ht
    exact ⟨x0p.trans_le hm.1, hm.2.trans_lt (hcdφ.trans hτ_hi)⟩
  have ⟨hweak, hdiss⟩ := prod_planner_and_diss Cc ha1_pos t1_lt hτ_lo lo_lt_hi hτ_hi
    (plat_hasDerivAt habψ hcdψ) (plat_hasDerivAt habφ hcdφ)
    (plat_nonneg a1 b1 c1' d1) (plat_nonneg lo xlo xhi hi)
    (fun t ht => ⟨plat_eq_zero_of_out habψ hcdψ ht, plat'_eq_zero_of_out habψ hcdψ ht⟩)
    (fun x hx => ⟨plat_eq_zero_of_out habφ hcdφ hx, plat'_eq_zero_of_out habφ hcdφ hx⟩)
    pT σl σ_ioo
  obtain ⟨h6, h7⟩ := SHARP.lemma13 D sT hweak
  set w : ℕ → ℕ → ℝ → ℝ := fun n i t => ψ t * φ ((i:ℝ)/(M n)) * ((i:ℝ)/(M n))
  set e : ℕ → ℕ → ℝ → ℝ := fun n i t => r n (i - 1) t - r n i t
  set h : ℕ → ℕ → ℝ → ℝ := fun n i t => max (a n i t - θ * e n i t) 0
  set E2 : ℕ → ℝ := fun n => ∫ t in a1..d1, ∑ i ∈ range (M n), w n i t * (e n i t)^2
  set H2 : ℕ → ℝ := fun n => ∫ t in a1..d1, ∑ i ∈ range (M n), w n i t * (h n i t)^2
  set HE : ℕ → ℝ := fun n => ∫ t in a1..d1, ∑ i ∈ range (M n), w n i t * (h n i t * e n i t)
  set CE : ℕ → ℝ := fun n => ∫ t in a1..d1, ∑ i ∈ range (M n), w n i t * ((2 * a n i t - e n i t) * e n i t)
  have hw_cont : ∀ n i, Continuous (w n i) := fun n i =>
    ((plat_cont habψ hcdψ).mul continuous_const).mul continuous_const
  have hw_nn : ∀ n i t, 0 ≤ w n i t := fun n i t =>
    mul_nonneg (mul_nonneg (plat_nonneg _ _ _ _ t) (plat_nonneg _ _ _ _ _)) (by positivity)
  have hw_le1 : ∀ n i, i < M n → ∀ t, w n i t ≤ 1 := fun n i iM t => by
    have hxi : (i:ℝ)/(M n) ≤ 1 := div_le_one_of_le₀ (Nat.cast_le.2 iM.le) (Nat.cast_nonneg _)
    calc w n i t ≤ 1 * 1 * 1 := mul_le_mul (mul_le_mul (plat_le_one _ _ _ _ t)
          (plat_le_one _ _ _ _ _) (plat_nonneg _ _ _ _ _) zero_le_one) hxi (by positivity) (by norm_num)
      _ = 1 := by ring
  have hE2_nn : ∀ n, 0 ≤ E2 n := fun n =>
    intervalIntegral.integral_nonneg t1_lt.le fun t _ =>
      Finset.sum_nonneg fun i _ => mul_nonneg (hw_nn n i t) (sq_nonneg _)
  have hH2_nn : ∀ n, 0 ≤ H2 n := fun n =>
    intervalIntegral.integral_nonneg t1_lt.le fun t _ =>
      Finset.sum_nonneg fun i _ => mul_nonneg (hw_nn n i t) (sq_nonneg _)
  have hH2_bd : ∀ n, H2 n ≤ τ * (3 * C0 * τ + δ n)^2 := fun n => by
    have hint_h : IntervalIntegrable (fun t => ∑ i ∈ Finset.range (M n), w n i t * (h n i t)^2) volume a1 d1 :=
      (cont_sum (Finset.range (M n)) fun i _ =>
        (hw_cont n i).mul (((((D.fin n).ac i).sub (continuous_const.mul
          (((D.fin n).rc (i-1)).sub ((D.fin n).rc i)))).max continuous_const).pow 2)).intervalIntegrable _ _
    calc H2 n ≤ ∫ _ in a1..d1, (3 * C0 * τ + δ n)^2 := by
          refine intervalIntegral.integral_mono_on t1_lt.le hint_h intervalIntegrable_const fun t ht => ?_
          set F := Finset.filter (fun i : ℕ => lo ≤ (i:ℝ)/(M n : ℝ) ∧ (i:ℝ)/(M n : ℝ) ≤ hi) (Finset.range (M n))
          have hsub : ∑ i ∈ range (M n), w n i t * (h n i t)^2 = ∑ i ∈ F, w n i t * (h n i t)^2 := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi_r hi_f => ?_
            have hout : (i:ℝ)/(M n) ∉ Ioo lo hi := fun hioo =>
              hi_f (Finset.mem_filter.2 ⟨hi_r, hioo.1.le, hioo.2.le⟩)
            simp [w, φ, plat_eq_zero_of_out habφ hcdφ hout]
          rw [hsub]
          calc ∑ i ∈ F, w n i t * (h n i t)^2
              ≤ ∑ i ∈ F, (h n i t)^2 := Finset.sum_le_sum fun i hi_f => by
                have := mul_le_mul_of_nonneg_right (hw_le1 n i (mem_range.1 (Finset.mem_filter.1 hi_f).1) t)
                  (sq_nonneg (h n i t))
                linarith
            _ ≤ (∑ i ∈ F, h n i t)^2 := by
                have hnn_h : ∀ i ∈ F, 0 ≤ h n i t := fun i _ => le_max_right _ _
                calc ∑ i ∈ F, (h n i t)^2 ≤ ∑ i ∈ F, h n i t * ∑ j ∈ F, h n j t :=
                    Finset.sum_le_sum fun i hi_f => by
                      rw [pow_two]; exact mul_le_mul_of_nonneg_left (Finset.single_le_sum hnn_h hi_f) (hnn_h i hi_f)
                  _ = (∑ i ∈ F, h n i t)^2 := by rw [← Finset.sum_mul, pow_two]
            _ ≤ (3 * C0 * τ + δ n)^2 := pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => le_max_right _ _)
                (hH_bd n t ht) 2
      _ = τ * (3 * C0 * τ + δ n)^2 := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; dsimp [a1, d1]; ring
  have hCS : ∀ n, HE n ≤ sqrt (E2 n) * sqrt (H2 n) := fun n => by
    have hAM : ∀ ε : ℝ, 0 < ε → HE n ≤ (ε / 2) * E2 n + (1 / (2 * ε)) * H2 n := fun ε hε => by
      have hi1 : IntervalIntegrable (fun t => ∑ i ∈ range (M n), w n i t * (h n i t * e n i t)) volume a1 d1 :=
        (cont_sum (Finset.range (M n)) fun i _ =>
          (hw_cont n i).mul (((((D.fin n).ac i).sub (continuous_const.mul
            (((D.fin n).rc (i-1)).sub ((D.fin n).rc i)))).max continuous_const).mul
            (((D.fin n).rc (i-1)).sub ((D.fin n).rc i)))).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun t => ∑ i ∈ range (M n), w n i t * (e n i t)^2) volume a1 d1 :=
        (cont_sum (Finset.range (M n)) fun i _ =>
          (hw_cont n i).mul (((((D.fin n).rc (i-1)).sub ((D.fin n).rc i)).pow 2))).intervalIntegrable _ _
      have hi3 : IntervalIntegrable (fun t => ∑ i ∈ range (M n), w n i t * (h n i t)^2) volume a1 d1 :=
        (cont_sum (Finset.range (M n)) fun i _ =>
          (hw_cont n i).mul (((((D.fin n).ac i).sub (continuous_const.mul
            (((D.fin n).rc (i-1)).sub ((D.fin n).rc i)))).max continuous_const).pow 2)).intervalIntegrable _ _
      dsimp only [HE, E2, H2]
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hi2.const_mul _) (hi3.const_mul _)]
      refine intervalIntegral.integral_mono_on t1_lt.le hi1 ((hi2.const_mul _).add (hi3.const_mul _)) fun t _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have : h n i t * e n i t ≤ (ε / 2) * (e n i t)^2 + (1 / (2 * ε)) * (h n i t)^2 := by
        rw [show (ε / 2) * (e n i t)^2 + (1 / (2 * ε)) * (h n i t)^2
          = ((ε * e n i t)^2 + (h n i t)^2) / (2 * ε) by field_simp]
        rw [le_div_iff₀ (by linarith)]
        nlinarith [sq_nonneg (ε * e n i t - h n i t)]
      exact (mul_le_mul_of_nonneg_left this (hw_nn n i t)).trans_eq (by ring)
    by_cases hE0 : E2 n = 0
    · rw [hE0, sqrt_zero, zero_mul]
      by_contra hlt; push Not at hlt
      have h1 := hAM ((H2 n + 1) / HE n) (div_pos (by linarith [hH2_nn n]) hlt)
      rw [hE0, mul_zero, zero_add] at h1
      have h2 : 1 / (2 * ((H2 n + 1) / HE n)) * H2 n = HE n * H2 n / (2 * (H2 n + 1)) := by field_simp
      rw [h2, le_div_iff₀ (by linarith [hH2_nn n])] at h1
      nlinarith [hH2_nn n]
    · by_cases hH0 : H2 n = 0
      · rw [hH0, sqrt_zero, mul_zero]
        by_contra hlt; push Not at hlt
        have h1 := hAM (HE n / E2 n) (div_pos hlt (lt_of_le_of_ne (hE2_nn n) (Ne.symm hE0)))
        rw [hH0, mul_zero, add_zero] at h1
        have e1 : HE n / E2 n / 2 * E2 n = HE n / 2 := by field_simp
        linarith
      · have hEp : 0 < E2 n := lt_of_le_of_ne (hE2_nn n) (Ne.symm hE0)
        have hHp : 0 < H2 n := lt_of_le_of_ne (hH2_nn n) (Ne.symm hH0)
        have h1 := hAM (sqrt (H2 n) / sqrt (E2 n)) (div_pos (sqrt_pos.2 hHp) (sqrt_pos.2 hEp))
        have e1 : sqrt (H2 n) / sqrt (E2 n) / 2 * E2 n = sqrt (E2 n) * sqrt (H2 n) / 2 := by
          have := sq_sqrt hEp.le; field_simp; nlinarith
        have e2 : 1 / (2 * (sqrt (H2 n) / sqrt (E2 n))) * H2 n = sqrt (E2 n) * sqrt (H2 n) / 2 := by
          have := sq_sqrt hHp.le; field_simp; nlinarith
        linarith
  have hE2_from_6 : ∀ n, α * E2 n ≤ 2 * HE n - CE n := fun n => by
    have hi1 : IntervalIntegrable (fun t => ∑ i ∈ range (M n), w n i t * (e n i t)^2) volume a1 d1 :=
      (cont_sum (Finset.range (M n)) fun i _ =>
        (hw_cont n i).mul (((((D.fin n).rc (i-1)).sub ((D.fin n).rc i)).pow 2))).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun t => ∑ i ∈ range (M n), w n i t * (h n i t * e n i t)) volume a1 d1 :=
      (cont_sum (Finset.range (M n)) fun i _ =>
        (hw_cont n i).mul (((((D.fin n).ac i).sub (continuous_const.mul
          (((D.fin n).rc (i-1)).sub ((D.fin n).rc i)))).max continuous_const).mul
          (((D.fin n).rc (i-1)).sub ((D.fin n).rc i)))).intervalIntegrable _ _
    have hi3 : IntervalIntegrable (fun t => ∑ i ∈ range (M n), w n i t * ((2 * a n i t - e n i t) * e n i t)) volume a1 d1 :=
      (cont_sum (Finset.range (M n)) fun i _ =>
        (hw_cont n i).mul (((continuous_const.mul ((D.fin n).ac i)).sub
          (((D.fin n).rc (i-1)).sub ((D.fin n).rc i))).mul
          (((D.fin n).rc (i-1)).sub ((D.fin n).rc i)))).intervalIntegrable _ _
    dsimp only [E2, HE, CE]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hi2.const_mul 2) hi3]
    refine intervalIntegral.integral_mono_on t1_lt.le (hi1.const_mul α) ((hi2.const_mul 2).sub hi3) fun t ht => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i hi_r => ?_
    by_cases i0 : i = 0
    · subst i0; simp [w]
    · have i1 : 1 ≤ i := Nat.one_le_iff_ne_zero.2 i0
      have iM : i < M n := mem_range.1 hi_r
      have he0 : 0 ≤ e n i t := he_nn n i i1 iM t ht
      have ha_le : a n i t ≤ θ * e n i t + h n i t := by
        have := le_max_left (a n i t - θ * e n i t) 0; dsimp [h]; linarith
      have hc_le : 2 * a n i t - e n i t ≤ -α * e n i t + 2 * h n i t := by dsimp [α]; linarith
      have := mul_le_mul_of_nonneg_left (show α * (e n i t)^2 ≤ 2 * (h n i t * e n i t)
        - (2 * a n i t - e n i t) * e n i t by nlinarith) (hw_nn n i t)
      linarith
  have hE2_bd : ∀ n, E2 n ≤ (2 / α)^2 * H2 n - (2 / α) * CE n := fun n => by
    have h1 := hE2_from_6 n
    have h2 := hCS n
    have hAM : 2 * (sqrt (E2 n) * sqrt (H2 n)) ≤ (α / 2) * E2 n + (2 / α) * H2 n := by
      have s1 := sq_sqrt (hE2_nn n)
      have s2 := sq_sqrt (hH2_nn n)
      have : α * (2 * (sqrt (E2 n) * sqrt (H2 n))) ≤ (α^2 / 2) * E2 n + 2 * H2 n := by
        nlinarith [sq_nonneg (α * sqrt (E2 n) - 2 * sqrt (H2 n))]
      rw [show (α / 2) * E2 n + (2 / α) * H2 n = ((α^2 / 2) * E2 n + 2 * H2 n) / α by field_simp [α0.ne']]
      rw [le_div_iff₀ α0]; linarith
    have h3 : (α / 2) * E2 n ≤ (2 / α) * H2 n - CE n := by linarith
    have := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 / α)
    have e1 : (2 / α) * (α / 2 * E2 n) = E2 n := by field_simp
    have e2 : (2 / α) * ((2 / α) * H2 n - CE n) = (2 / α)^2 * H2 n - (2 / α) * CE n := by ring
    linarith
  have hwk_le : SHARP.wk a1 d1 (fun t x => ψ t * φ x) (fun t x => ψd t * φ x) (fun t x => ψ t * φd x)
      (PLAN.zval g) (fun v => v^2/2) (fun v => v^3/3) (fun v => v^3/6)
      ≤ 9 * C1 * C0^2 * τ^3 := by
    have hH2_lim : Tendsto (fun n => τ * (3 * C0 * τ + δ n)^2) atTop (𝓝 (9 * C0^2 * τ^3)) := by
      have := ((δlim.const_add (3 * C0 * τ)).pow 2).const_mul τ
      convert this using 1; ring
    have hE2_rhs_lim : Tendsto (fun n => (2 / α)^2 * (τ * (3 * C0 * τ + δ n)^2) - (2 / α) * CE n)
        atTop (𝓝 ((2 / α)^2 * (9 * C0^2 * τ^3))) := by
      have t1 := hH2_lim.const_mul ((2 / α)^2)
      have t2 := h6.const_mul (2 / α); rw [mul_zero] at t2
      simpa using t1.sub t2
    have hHE_rhs_lim : Tendsto (fun n => sqrt ((2 / α)^2 * (τ * (3 * C0 * τ + δ n)^2) - (2 / α) * CE n)
        * sqrt (τ * (3 * C0 * τ + δ n)^2)) atTop (𝓝 ((2 / α) * (9 * C0^2 * τ^3))) := by
      have t := hE2_rhs_lim.sqrt.mul hH2_lim.sqrt
      have hlim_eq : sqrt ((2 / α)^2 * (9 * C0^2 * τ^3)) * sqrt (9 * C0^2 * τ^3) = (2 / α) * (9 * C0^2 * τ^3) := by
        have hnn : 0 ≤ 9 * C0^2 * τ^3 := by positivity
        rw [sqrt_mul (by positivity), sqrt_sq (by positivity), mul_assoc, mul_self_sqrt hnn]
      rwa [hlim_eq] at t
    have htot_lim : Tendsto (fun n => (7 * K / 6 + K / 2) * ((2 / α)^2 * (τ * (3 * C0 * τ + δ n)^2) - (2 / α) * CE n)
        + K * (sqrt ((2 / α)^2 * (τ * (3 * C0 * τ + δ n)^2) - (2 / α) * CE n)
          * sqrt (τ * (3 * C0 * τ + δ n)^2))) atTop (𝓝 (9 * C1 * C0^2 * τ^3)) := by
      have t := (hE2_rhs_lim.const_mul (7 * K / 6 + K / 2)).add (hHE_rhs_lim.const_mul K)
      convert t using 1; dsimp [C1]; ring
    refine le_of_tendsto_of_tendsto h7 htot_lim (Filter.Eventually.of_forall fun n => ?_)
    have hE2_le' : E2 n ≤ (2 / α)^2 * (τ * (3 * C0 * τ + δ n)^2) - (2 / α) * CE n := by
      have := mul_le_mul_of_nonneg_left (hH2_bd n) (by positivity : 0 ≤ (2 / α)^2)
      linarith [hE2_bd n]
    have hHEn : HE n ≤ sqrt ((2 / α)^2 * (τ * (3 * C0 * τ + δ n)^2) - (2 / α) * CE n)
        * sqrt (τ * (3 * C0 * τ + δ n)^2) :=
      (hCS n).trans (mul_le_mul (sqrt_le_sqrt hE2_le') (sqrt_le_sqrt (hH2_bd n)) (sqrt_nonneg _) (sqrt_nonneg _))
    have hpt : ∫ t in a1..d1, ∑ i ∈ range (M n), w n i t
          * (r n i t * (e n i t)^2 / 2 + (e n i t)^3 / 3 - r n i t * ((2 * a n i t - e n i t) * e n i t) / 2)
        ≤ (7 * K / 6 + K / 2) * E2 n + K * HE n := by
      have hi1 : IntervalIntegrable (fun t => ∑ i ∈ range (M n), w n i t
          * (r n i t * (e n i t)^2 / 2 + (e n i t)^3 / 3 - r n i t * ((2 * a n i t - e n i t) * e n i t) / 2)) volume a1 d1 :=
        (cont_sum (Finset.range (M n)) fun i _ =>
          (hw_cont n i).mul (by
            have hr1 := (D.fin n).rc i; have hr0 := (D.fin n).rc (i-1); have ha1' := (D.fin n).ac i
            fun_prop)).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun t => ∑ i ∈ range (M n), w n i t * (e n i t)^2) volume a1 d1 :=
        (cont_sum (Finset.range (M n)) fun i _ =>
          (hw_cont n i).mul (((((D.fin n).rc (i-1)).sub ((D.fin n).rc i)).pow 2))).intervalIntegrable _ _
      have hi3 : IntervalIntegrable (fun t => ∑ i ∈ range (M n), w n i t * (h n i t * e n i t)) volume a1 d1 :=
        (cont_sum (Finset.range (M n)) fun i _ =>
          (hw_cont n i).mul (((((D.fin n).ac i).sub (continuous_const.mul
            (((D.fin n).rc (i-1)).sub ((D.fin n).rc i)))).max continuous_const).mul
            (((D.fin n).rc (i-1)).sub ((D.fin n).rc i)))).intervalIntegrable _ _
      dsimp only [E2, HE]
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hi2.const_mul _) (hi3.const_mul _)]
      refine intervalIntegral.integral_mono_on t1_lt.le hi1 ((hi2.const_mul _).add (hi3.const_mul _)) fun t ht => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i hi_r => ?_
      by_cases i0 : i = 0
      · subst i0; simp [w]
      · have i1 : 1 ≤ i := Nat.one_le_iff_ne_zero.2 i0
        have iM : i < M n := mem_range.1 hi_r
        have he0 : 0 ≤ e n i t := he_nn n i i1 iM t ht
        have hri := abs_le.1 ((D.fin n).rb i iM t ht)
        have hr0 := abs_le.1 ((D.fin n).rb (i-1) (by omega) t ht)
        have ha0 := ((D.fin n).ab i iM t ht).1
        have he_le : e n i t ≤ 2 * K := by dsimp [e]; linarith [hr0.2, hri.1]
        have ha_le : a n i t ≤ θ * e n i t + h n i t := by
          have := le_max_left (a n i t - θ * e n i t) 0; dsimp [h]; linarith
        have hc_abs : |2 * a n i t - e n i t| ≤ e n i t + 2 * h n i t := by
          have hhh : 0 ≤ h n i t := le_max_right _ _
          exact abs_le.2 ⟨by linarith, by nlinarith⟩
        have h1 : r n i t * (e n i t)^2 / 2 ≤ K / 2 * (e n i t)^2 := by nlinarith [hri.2, sq_nonneg (e n i t)]
        have h2 : (e n i t)^3 / 3 ≤ 2 * K / 3 * (e n i t)^2 := by nlinarith [he_le, sq_nonneg (e n i t)]
        have h3 : -(r n i t * ((2 * a n i t - e n i t) * e n i t) / 2)
            ≤ (K / 2) * (e n i t)^2 + K * (h n i t * e n i t) := by
          have habs : |r n i t * ((2 * a n i t - e n i t) * e n i t)| ≤ K * ((e n i t + 2 * h n i t) * e n i t) := by
            rw [abs_mul, abs_mul, abs_of_nonneg he0]
            exact mul_le_mul ((D.fin n).rb i iM t ht) (mul_le_mul_of_nonneg_right hc_abs he0)
              (mul_nonneg (abs_nonneg _) he0) hK
          linarith [(abs_le.1 habs).1]
        have := mul_le_mul_of_nonneg_left (show r n i t * (e n i t)^2 / 2 + (e n i t)^3 / 3
            - r n i t * ((2 * a n i t - e n i t) * e n i t) / 2
            ≤ (7 * K / 6 + K / 2) * (e n i t)^2 + K * (h n i t * e n i t) by linarith) (hw_nn n i t)
        linarith
    calc _ ≤ (7 * K / 6 + K / 2) * E2 n + K * HE n := hpt
      _ ≤ (7 * K / 6 + K / 2) * ((2 / α)^2 * (τ * (3 * C0 * τ + δ n)^2) - (2 / α) * CE n)
          + K * (sqrt ((2 / α)^2 * (τ * (3 * C0 * τ + δ n)^2) - (2 / α) * CE n)
            * sqrt (τ * (3 * C0 * τ + δ n)^2)) :=
        add_le_add (mul_le_mul_of_nonneg_left hE2_le' (by positivity))
          (mul_le_mul_of_nonneg_left hHEn hK)
  have hwk_ge : clow * (τ^2 * sqrt τ)
      ≤ ∫ t in Ioc a1 d1, ψ t * φ (σ t) * σ t * (PLAN.jump g σ t)^3 / 12 := by
    have hge := diss_birth_lower Cc ha1_pos habψ hbcψ hcdψ habφ hcdφ (show t0 < b1 by dsimp [b1]; linarith) x0p c10
      σl σ_in (fun t ht => σge t) σ_ioo
      (fun t ht => le_trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (show b1 - t0 ≤ t - t0 by linarith [ht.1])) c10.le)
        (σjmp t ⟨by dsimp [b1] at ht; linarith [ht.1], (ht.2.trans hcdψ.le).trans hτ_t2'⟩).1)
    refine le_trans ?_ hge
    dsimp [clow, b1, c1']
    rw [show t0 + 5 * τ / 4 - t0 = 5 * τ / 4 by ring]
    have hp3 : (sqrt τ)^3 ≤ (sqrt (5 * τ / 4))^3 := pow_le_pow_left₀ (sqrt_nonneg τ) (sqrt_le_sqrt (by linarith)) 3
    have hsq3 : (sqrt τ)^3 = τ * sqrt τ := by rw [pow_succ, pow_two, mul_self_sqrt τ0.le]
    rw [mul_pow]
    have hsub : t0 + 7 * τ / 4 - (t0 + 5 * τ / 4) = τ / 2 := by ring
    rw [hsub]
    have hmul := mul_le_mul_of_nonneg_left hp3 (show 0 ≤ (τ / 2) * (x0 * c1^3 / 12) by positivity)
    dsimp [xlo]
    rw [hsq3] at hmul
    linarith
  have hcontra : clow * (τ^2 * sqrt τ) ≤ 9 * C1 * C0^2 * τ^3 := hwk_ge.trans (hdiss.trans hwk_le)
  have hτ2p : 0 < τ^2 := sq_pos_of_pos τ0
  have h1 : clow * sqrt τ ≤ 9 * C1 * C0^2 * τ :=
    le_of_mul_le_mul_left (by linarith : τ^2 * (clow * sqrt τ) ≤ τ^2 * (9 * C1 * C0^2 * τ)) hτ2p
  have h2 : clow ≤ 9 * C1 * C0^2 * sqrt τ := by
    have s := mul_self_sqrt τ0.le
    have hstep : sqrt τ * clow ≤ sqrt τ * (9 * C1 * C0^2 * sqrt τ) := calc
      sqrt τ * clow = clow * sqrt τ := by ring
      _ ≤ 9 * C1 * C0^2 * τ := h1
      _ = 9 * C1 * C0^2 * (sqrt τ * sqrt τ) := by rw [s]
      _ = sqrt τ * (9 * C1 * C0^2 * sqrt τ) := by ring
    exact le_of_mul_le_mul_left hstep (sqrt_pos.2 τ0)
  linarith

end SEC58

#print axioms SEC58.moving_window_bound
#print axioms SEC58.caseA_no_convergence
#print axioms SEC58.caseB_no_convergence
