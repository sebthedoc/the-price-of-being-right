import LIN
import LINNEW

/- TILT.lean: Theorem T (lin_tilt), on top of LIN.lean and LINNEW.lean.
   Main statements: Lin.Tilt.lin_tilt, Lin.Tilt.lin_tilt_uniform, Lin.Tilt.lin_tilt_neg. -/

/-! ### Part 1 -/
set_option linter.all false
set_option maxHeartbeats 1000000

namespace Lin.Tilt

open Set Real Finset Filter
open scoped Topology

/-- the slope of the smooth branch is bounded below by this up to time t0 -/
noncomputable def mm (θ t0 : ℝ) : ℝ := 1 - 4*t0*max θ (1-θ)

set_option linter.all false

open Set Real
/-- standing assumptions on the parameters -/
structure Par (θ t : ℝ) : Prop where
  θ0 : 0 < θ
  θ1 : θ ≤ 1
  t0 : 0 ≤ t
  t1 : t ≤ 1/2

lemma Par.c2 {θ t : ℝ} (P : Par θ t) : 0 ≤ 4*t-4*t^2*θ := by
  have : t*θ ≤ 1 := by
    have := mul_le_mul P.t1 P.θ1 P.θ0.le (by norm_num : (0:ℝ) ≤ 1/2)
    linarith
  have := mul_nonneg P.t0 (sub_nonneg.2 this)
  nlinarith

lemma Sl_ge0 {θ t d e : ℝ} (P : Par θ t) (hd : 0 ≤ d) (he : 0 ≤ e) : 1-4*t*θ ≤ Sl θ t d e := by
  unfold Sl
  have := mul_nonneg P.c2 (add_nonneg hd he)
  have : 0 ≤ 4*t^2*(d^2+d*e+e^2) := by positivity
  linarith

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

lemma d1_deriv (R : Reg θ t m X1) {x : ℝ} (h1 : -1 < x) (h2 : x < X1) :
    HasDerivAt (d1 θ t) (d2 θ t x) x := by
  have S0 : Sl θ t (dd θ t x) (dd θ t x) ≠ 0 := (lt_of_lt_of_le R.m0 (R.slope_self h1 h2)).ne'
  have hS := Sl_diag_deriv θ t _ _ _ (dd_deriv R h1 h2)
  have := (hasDerivAt_const x (-1:ℝ)).div hS S0
  refine this.congr_deriv ?_
  unfold d2 d1; field_simp; ring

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
  have F2b : |F2 θ t (dd θ t x)| ≤ 16 := by
    have c2 := P.c2
    have a : 4*t-4*t^2*θ ≤ 2 := by
      have := mul_nonneg (sq_nonneg t) P.θ0.le
      nlinarith
    have b : t^2 ≤ 1/4 := by nlinarith
    have c : t^2 * dd θ t x ≤ 1/4 * 2 := mul_le_mul b dle d0 (by norm_num)
    have : 0 ≤ t^2 * dd θ t x := mul_nonneg (sq_nonneg _) d0
    rw [F2, abs_of_nonneg (by nlinarith)]
    nlinarith
  have b1 : |d1 θ t x| ≤ k := by
    have := inv 1
    rw [pow_one, pow_one] at this
    unfold d1
    rw [neg_div, abs_neg]; exact this
  have b2 : |d2 θ t x| ≤ 16 * k^3 := by
    have e : d2 θ t x = -(F2 θ t (dd θ t x)) * (1/(Sl θ t (dd θ t x) (dd θ t x))^3) := by
      unfold d2; ring
    rw [e, abs_mul, abs_neg]
    exact mul_le_mul F2b (inv 3) (abs_nonneg _) (by norm_num)
  have Sub : Sl θ t (dd θ t x) (dd θ t x) ≤ 24 := by
    have c2 := P.c2
    have a : 4*t-4*t^2*θ ≤ 2 := by
      have := mul_nonneg (sq_nonneg t) P.θ0.le
      nlinarith
    have b : t^2 ≤ 1/4 := by nlinarith
    have dd2 : (dd θ t x)^2 ≤ 4 := by nlinarith
    have c : t^2 * (dd θ t x)^2 ≤ 1/4 * 4 := mul_le_mul b dd2 (sq_nonneg _) (by norm_num)
    have e : (4*t-4*t^2*θ) * (dd θ t x + dd θ t x) ≤ 2 * 4 :=
      mul_le_mul a (by linarith) (by linarith) (by norm_num)
    have : 0 ≤ t*θ := mul_nonneg t0 P.θ0.le
    unfold Sl; nlinarith
  have b3 : |d3 θ t x| ≤ 1000 * k^5 := by
    have e : d3 θ t x = (24*t^2 * Sl θ t (dd θ t x) (dd θ t x) - 3 * (F2 θ t (dd θ t x))^2)
        * (1/(Sl θ t (dd θ t x) (dd θ t x))^5) := by unfold d3; ring
    rw [e, abs_mul]
    refine mul_le_mul ?_ (inv 5) (abs_nonneg _) (by norm_num)
    have a : 0 ≤ 24*t^2 * Sl θ t (dd θ t x) (dd θ t x) := mul_nonneg (by positivity) (m0.le.trans S)
    have b : 24*t^2 * Sl θ t (dd θ t x) (dd θ t x) ≤ 24*(1/4) * 24 :=
      mul_le_mul (by nlinarith) Sub (m0.le.trans S) (by norm_num)
    have c : (F2 θ t (dd θ t x))^2 ≤ 256 := by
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
    have c : |-(16*t)| ≤ 8 := by rw [abs_neg, abs_of_nonneg (by linarith)]; linarith
    rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)] at b
    have a' := a.trans (mul_le_mul_of_nonneg_right c (pk 2))
    have k2 : k^2 ≤ k^3 := pow_le_pow_right₀ k1 (by norm_num)
    exact (add_le_add a' b).trans (le_trans (by linarith [pk 3]) (le1 72 (k^3) (by norm_num) (by norm_num) (pk 3) k3))
  · unfold q3
    refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
    rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_mul (4 / (1 + 2 * t * dd θ t x) ^ 2)]
    have c1 : |96*t^2| ≤ 24 := by rw [abs_of_nonneg (by positivity)]; nlinarith
    have c2 : |48*t| ≤ 24 := by rw [abs_of_nonneg (by positivity)]; linarith
    have a := mul_le_mul ((Dn (96*t^2) 4).trans c1) (pow_le_pow_left₀ (abs_nonneg _) b1 3)
      (pow_nonneg (abs_nonneg _) _) (by norm_num : (0:ℝ) ≤ 24)
    have b := mul_le_mul ((Dn (48*t) 3).trans c2) (mul_le_mul b1 b2 (abs_nonneg _) k0)
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num : (0:ℝ) ≤ 24)
    have c := mul_le_mul (Dn 4 2) b3 (abs_nonneg _) (abs_nonneg _)
    rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)] at c
    have e : k * (16*k^3) = 16*k^4 := by ring
    rw [e] at b
    have k4 : k^4 ≤ k^5 := pow_le_pow_right₀ k1 (by norm_num)
    have k35 : k^3 ≤ k^5 := pow_le_pow_right₀ k1 (by norm_num)
    exact (add_le_add (add_le_add a b) c).trans
      (le_trans (by linarith [pk 5]) (le1 5000 (k^5) (by norm_num) (by norm_num) (pk 5) k5))
  · exact b1.trans (le_trans (by linarith) (le1 1 k zero_le_one (by norm_num) k0 k1'))
  · exact b2.trans (le1 16 (k^3) (by norm_num) (by norm_num) (pk 3) k3)
  · exact b3.trans (le1 1000 (k^5) (by norm_num) (by norm_num) (pk 5) k5)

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

set_option linter.all false
set_option maxHeartbeats 1000000

open Set Real Finset
/-- the data of the region before the shock -/
structure Pre (θ t0 : ℝ) : Prop where
  θ0 : 0 < θ
  θ1 : θ < 1
  t00 : 0 ≤ t0
  t01 : 4*t0*θ < 1
  t02 : 4*t0*(1-θ) < 1

variable {θ t0 t : ℝ}

lemma mm_flip (θ t0 : ℝ) : mm (1-θ) t0 = mm θ t0 := by
  unfold mm; rw [sub_sub_cancel, max_comm]

lemma Pre.mm0 (P : Pre θ t0) : 0 < mm θ t0 := by
  unfold mm
  rcases max_cases θ (1-θ) with h | h <;> rw [h.1]
  · linarith [P.t01]
  · linarith [P.t02]

lemma Pre.mm1 (P : Pre θ t0) : mm θ t0 ≤ 1 := by
  unfold mm
  have := mul_nonneg (show 0 ≤ 4*t0 by linarith [P.t00]) (le_trans P.θ0.le (le_max_left θ (1-θ)))
  linarith

lemma Pre.half (P : Pre θ t0) : t0 < 1/2 := by
  have := P.t01; have := P.t02
  have e : 4*t0*θ + 4*t0*(1-θ) = 4*t0 := by ring
  linarith

lemma Pre.flip (P : Pre θ t0) : Pre (1-θ) t0 :=
  ⟨by linarith [P.θ1], by linarith [P.θ0], P.t00, P.t02, by rw [sub_sub_cancel]; exact P.t01⟩

lemma Pre.par (P : Pre θ t0) (ht : t ∈ Icc 0 t0) : Par θ t :=
  ⟨P.θ0, P.θ1.le, ht.1, by linarith [ht.2, P.half]⟩

lemma Pre.slope (P : Pre θ t0) (ht : t ∈ Icc 0 t0) {d e : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e) :
    mm θ t0 ≤ Sl θ t d e := by
  refine le_trans ?_ (Sl_ge0 (P.par ht) hd he)
  unfold mm
  have a := mul_le_mul_of_nonneg_left (le_max_left θ (1-θ)) (show 0 ≤ 4*t0 by linarith [P.t00])
  have b := mul_le_mul_of_nonneg_right ht.2 (show 0 ≤ 4*θ by linarith [P.θ0])
  linarith

lemma Pre.reg (P : Pre θ t0) (ht : t ∈ Icc 0 t0) : Reg θ t (mm θ t0) θ where
  toPar := P.par ht
  m0 := P.mm0
  m1 := P.mm1
  X := le_rfl
  slope := fun x h1 _ e he => P.slope ht (dd_nonneg (P.par ht) h1) he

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
  have hdd := dd_t_deriv θ x 0 t0 (mm θ t0) P.mm0 (by linarith) h
    (fun s hs => ⟨P.par hs, fun y hy => P.slope hs (dd_nonneg (P.par hs) (by linarith)) hy⟩) ht
  set d := dd θ t x with hd
  have d0 : 0 ≤ d := dd_nonneg Pt (by linarith)
  have S0 : Sl θ t d d ≠ 0 := by
    have := P.slope ht d0 d0; have := P.mm0; intro h0; linarith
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
    |Vs θ t x - Vs θ t y| ≤ 6/(mm θ t0) * |x-y| ∧ |Ws θ t x - Ws θ t y| ≤ 6/(mm θ t0) * |x-y| := by
  have m0 : 0 < mm θ t0 := P.mm0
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
  have e : 6/(mm θ t0) * |x-y| = 6 * (|x-y|/(mm θ t0)) := by ring
  have A0 : 0 ≤ |x-y|/(mm θ t0) := div_nonneg (abs_nonneg _) m0.le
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
    |Vs θ t x - Vs θ t y| ≤ 6/(mm θ t0) * |x-y| ∧ |Ws θ t x - Ws θ t y| ≤ 6/(mm θ t0) * |x-y| := by
  have key : ∀ x y : ℝ, 0 ≤ x → y ≤ 1 → x ≤ y →
      |Vs θ t x - Vs θ t y| ≤ 6/(mm θ t0) * |x-y| ∧ |Ws θ t x - Ws θ t y| ≤ 6/(mm θ t0) * |x-y| := by
    intro x y hx hy1 hxy
    have right : ∀ x y : ℝ, θ ≤ x → x ≤ 1 → θ ≤ y → y ≤ 1 →
        |Vs θ t x - Vs θ t y| ≤ 6/(mm θ t0) * |x-y| ∧ |Ws θ t x - Ws θ t y| ≤ 6/(mm θ t0) * |x-y| := by
      intro x y a b c d
      have h := lip_left P.flip ht (x := 1-x) (y := 1-y) (by linarith) (by linarith) (by linarith)
        (by linarith)
      have e : |(1-x) - (1-y)| = |x-y| := by rw [← abs_neg]; congr 1; ring
      rw [e, mm_flip] at h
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
  have kθ : k ≤ θ := by rw [hk]; exact dd_le Pt hx
  have tk : t * k ≤ 1/4 := by
    have := mul_le_mul ht.2 kθ d.1 P.t00
    have := P.t01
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
    have t4 : t ≤ 1/2 := Pt.t1
    have a : 4*t-4*t^2*θ ≤ 2 := by
      have := mul_nonneg (sq_nonneg t) P.θ0.le
      linarith
    have b : t^2 ≤ 1/4 := by nlinarith [Pt.t0]
    have k2 : k^2 ≤ 1 := by nlinarith [d.1, d.2]
    have c : t^2 * k^2 ≤ 1/4 * 1 := mul_le_mul b k2 (sq_nonneg _) (by norm_num)
    have e : (4*t-4*t^2*θ) * (k+0) ≤ 2 * 1 := mul_le_mul a (by linarith [d.2]) (by linarith [d.1]) zero_le_two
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

/-- residual on the sites left of theta -/
lemma resid_left (θ t0 : ℝ) (P : Pre θ t0) : ∃ C, 0 ≤ C ∧ ∀ M : ℕ, 8 ≤ M → ∀ t ∈ Icc 0 t0,
    (∀ i ≤ M, (i:ℝ)/M ≤ θ → |rhoV M θ t i| ≤ C/M ∧ |rhoW M θ t i| ≤ C/M) ∧
    (∀ i : ℕ, i+1 ≤ M → (i:ℝ)/M + 3/M ≤ θ →
      |rhoV M θ t (i+1) - rhoV M θ t i| ≤ C/(M:ℝ)^2 ∧ |rhoW M θ t (i+1) - rhoW M θ t i| ≤ C/(M:ℝ)^2) := by
  set m := mm θ t0 with hm
  have m0 : 0 < m := by rw [hm]; exact P.mm0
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

set_option linter.all false
set_option maxHeartbeats 1000000

open Set Real Finset
variable {θ t0 t : ℝ}

lemma second_left (P : Pre θ t0) : ∃ C, 0 ≤ C ∧ ∀ t ∈ Icc 0 t0, ∀ x δ : ℝ, 0 < δ → δ ≤ x → x + δ < θ →
    |Vs θ t (x+δ) - 2 * Vs θ t x + Vs θ t (x-δ)| ≤ C*δ^2
    ∧ |Ws θ t (x+δ) - 2 * Ws θ t x + Ws θ t (x-δ)| ≤ C*δ^2 := by
  have m0 : 0 < mm θ t0 := P.mm0
  have Bm0 : 0 ≤ Bm (mm θ t0) := by unfold Bm; positivity
  refine ⟨3 * Bm (mm θ t0), by linarith, fun t ht x δ δ0 h1 h2 => ?_⟩
  have reg := P.reg ht
  set B := 3 * Bm (mm θ t0) with hB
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
  have two : ∀ z : ℝ, |z| ≤ Bm (mm θ t0) → |-2*z| ≤ 2 * Bm (mm θ t0) := fun z hz => by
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

variable {M : ℕ} {T : ℝ}

lemma value_err (P : Pre θ t0) : ∃ C, 0 ≤ C ∧ ∀ M : ℕ, 8 ≤ M → ∀ T : ℝ, t0 ≤ T → ∀ s : Sol M θ T,
    ∀ t ∈ Icc 0 t0, ∀ i ≤ M, |s.V i t - vs M θ t i| ≤ C/M ∧ |s.W i t - ws M θ t i| ≤ C/M := by
  obtain ⟨C1, C10, H1⟩ := resid_left θ t0 P
  obtain ⟨C2, C20, H2⟩ := resid_left (1-θ) t0 P.flip
  set L := 6/(mm θ t0) with hL
  have m0 : 0 < mm θ t0 := P.mm0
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

set_option linter.all false
set_option maxHeartbeats 1000000

open Set Real Finset
variable {θ t0 t T : ℝ} {M : ℕ}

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
  set L := 6/(mm θ t0) with hL
  have m0 : 0 < mm θ t0 := P.mm0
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


end Lin.Tilt

/-! ### Part 2 -/
set_option linter.all false
set_option maxHeartbeats 1000000

namespace Lin.Tilt

open Set Real Finset Filter
open scoped Topology

/-- left of theta - K h^2/8 the branch is smooth for all t ≤ T -/
lemma ext_reg (θ κ T : ℝ) (θ0 : 0 < θ) (θ1 : θ ≤ 1) (κ0 : 0 < κ) (κ1 : κ ≤ 1) (T1 : T ≤ 1/2)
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

lemma ext_dt (θ κ T : ℝ) (θ0 : 0 < θ) (θ1 : θ ≤ 1) (κ0 : 0 < κ) (κ1 : κ ≤ 1) (T1 : T ≤ 1/2)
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
lemma ext_resid (θ κ T : ℝ) (θ0 : 0 < θ) (θ1 : θ ≤ 1) (κ0 : 0 < κ) (κ1 : κ ≤ 1) (T1 : T ≤ 1/2) :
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

set_option maxHeartbeats 20000000 in
lemma ext_left (θ κ T t0 Λ lam C0 : ℝ) (θ0 : 0 < θ) (θ1 : θ ≤ 1) (κ0 : 0 < κ) (κ1 : κ ≤ 1)
    (T1 : T ≤ 1/2) (t00 : 0 ≤ t0) (t0T : t0 ≤ T) (C00 : 0 ≤ C0) (Λ0 : 0 ≤ Λ) (lam0 : 0 ≤ lam)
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


end Lin.Tilt

/-! ### Part 3 -/
set_option linter.all false
set_option maxHeartbeats 1000000

namespace Lin.Tilt

open Set Real Finset Filter
open scoped Topology

/-! ## Parameters of Theorem T -/

noncomputable def Lc (θ : ℝ) : ℝ := max 4 (2*θ/(2*θ-1))
noncomputable def Kc (θ : ℝ) : ℝ := (200*Lc θ)^2
noncomputable def T1 (θ : ℝ) : ℝ := 1/(4*θ)
noncomputable def t0 (θ h : ℝ) : ℝ := T1 θ - h
noncomputable def T2 (θ h : ℝ) : ℝ := T1 θ + h

/-- theta = (1+y)/2 in (1/2,1) and h small -/
structure HT (θ h : ℝ) : Prop where
  θl : 1/2 < θ
  θ1 : θ < 1
  h0 : 0 < h
  hs : h ≤ (1-θ)/(10^20 * (Lc θ)^10)

lemma Lc_ge (θ : ℝ) : 4 ≤ Lc θ := le_max_left _ _

namespace HT
variable {θ h : ℝ}

lemma L4 (P : HT θ h) : 4 ≤ Lc θ := Lc_ge θ

lemma sm (P : HT θ h) : 10^20 * (Lc θ)^10 * h ≤ 1 - θ := by
  have L := P.L4
  have p : 0 < 10^20 * (Lc θ)^10 := mul_pos (by norm_num) (pow_pos (by linarith) 10)
  have := P.hs
  rw [le_div_iff₀ p] at this
  linarith

/-- L^k h is small for every k up to 10 -/
lemma smk (P : HT θ h) {k : ℕ} (hk : k ≤ 10) : 10^20 * (Lc θ)^k * h ≤ 1 - θ := by
  have L := P.L4
  refine le_trans ?_ P.sm
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by linarith) hk) (by norm_num)) P.h0.le

lemma h20 (P : HT θ h) : h ≤ 1/10^20 := by
  have := P.smk (k := 0) (by norm_num)
  have := P.θl
  rw [pow_zero, mul_one] at *
  linarith

lemma Lh (P : HT θ h) : Lc θ * h ≤ 1/10^20 := by
  have := P.smk (k := 1) (by norm_num)
  have := P.θl
  rw [pow_one] at *
  linarith

lemma L2h (P : HT θ h) : (Lc θ)^2 * h ≤ 1/10^20 := by
  have := P.smk (k := 2) (by norm_num)
  have := P.θl
  linarith

/-- 2 theta - 1 is at least 1/L -/
lemma gap (P : HT θ h) : 1 ≤ Lc θ * (2*θ-1) := by
  have g : 0 < 2*θ-1 := by have := P.θl; linarith
  have a : 2*θ/(2*θ-1) ≤ Lc θ := le_max_right _ _
  rw [div_le_iff₀ g] at a
  have := P.θl
  linarith

lemma T1l (P : HT θ h) : 1/4 ≤ T1 θ := by
  unfold T1
  have := P.θl; have := P.θ1
  rw [le_div_iff₀ (by linarith)]; linarith

lemma T1u (P : HT θ h) : T1 θ ≤ 1/2 := by
  unfold T1
  have := P.θl
  rw [div_le_iff₀ (by linarith)]; linarith

lemma T1θ (P : HT θ h) : 4 * T1 θ * θ = 1 := by
  unfold T1
  have : θ ≠ 0 := by have := P.θl; linarith
  field_simp

lemma pre (P : HT θ h) : Pre θ (t0 θ h) := by
  have a := P.T1l
  have b := P.h20
  have e := P.T1θ
  have l := P.θl
  have u := P.θ1
  have h0 := P.h0
  have e1 : 4*(t0 θ h)*θ = 1 - 4*h*θ := by
    unfold t0
    linear_combination e
  have e2 : 4*(t0 θ h)*(1-θ) ≤ 4*(t0 θ h)*θ :=
    mul_le_mul_of_nonneg_left (by linarith) (by unfold t0; linarith)
  have p : 0 < 4*h*θ := by
    have : 0 < θ := by linarith
    positivity
  refine ⟨by linarith, u, by unfold t0; linarith, by linarith, by linarith⟩

lemma t0T (P : HT θ h) : t0 θ h ≤ T2 θ h := by
  have := P.h0; unfold t0 T2; linarith

lemma T2u (P : HT θ h) : T2 θ h ≤ 1/2 + 1/10^20 := by
  have := P.T1u; have := P.h20; unfold T2; linarith

/-- the second order of T1 is not at 1/2: theta > 1/2 leaves room for h -/
lemma T2h (P : HT θ h) : T2 θ h ≤ 1/2 := by
  have g := P.gap
  have m := P.smk (k := 3) (by norm_num)
  have L := P.L4
  have h0 := P.h0
  have l := P.θl
  have u := P.θ1
  have Lh : 4 * h ≤ 2*θ-1 := by
    have L3 : 64 ≤ (Lc θ)^3 := by
      have := pow_le_pow_left₀ (by norm_num) L 3
      norm_num at this ⊢; linarith
    have a : 10^20 * 4 * h ≤ 10^20 * (Lc θ)^3 * h := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by norm_num)) h0.le
    have b : 4 * (Lc θ * h) ≤ 1/10^19 := by
      have := P.Lh; linarith
    have c : Lc θ * (4*h) ≤ Lc θ * (2*θ-1) := by
      have e : Lc θ * (4*h) = 4*(Lc θ * h) := by ring
      linarith
    exact le_of_mul_le_mul_left c (by linarith)
  unfold T2 T1
  rw [← le_sub_iff_add_le, div_le_iff₀ (by linarith)]
  have a := mul_le_mul_of_nonneg_left u.le h0.le
  have e : (1/2 - h)*(4*θ) = 2*θ - 4*(h*θ) := by ring
  linarith

end HT

/-! ## R1: the two-sided barrier -/

noncomputable def Dt (θ h x : ℝ) : ℝ := |x - θ| + (36*Lc θ)^2*h^2
noncomputable def Ht (θ h t x : ℝ) : ℝ := Lc θ * sqrt (Dt θ h x) + 12*(Lc θ)^2 * (t - t0 θ h)

variable {θ h : ℝ}

lemma Dt0 (P : HT θ h) (x : ℝ) : 0 < Dt θ h x := by
  have L := P.L4
  have h0 := P.h0
  unfold Dt
  have : 0 < (36*Lc θ)^2*h^2 := mul_pos (pow_pos (by linarith) 2) (pow_pos h0 2)
  linarith [abs_nonneg (x-θ)]

lemma sqrtDt_ge (P : HT θ h) (x : ℝ) : 36*Lc θ*h ≤ sqrt (Dt θ h x) := by
  have L := P.L4
  have h0 := P.h0
  refine le_sqrt_of_sq_le ?_
  unfold Dt
  have e : (36*Lc θ*h)^2 = (36*Lc θ)^2*h^2 := by ring
  rw [e]; linarith [abs_nonneg (x-θ)]

/-- the branch values at time t0 are below three quarters of the barrier -/
lemma branch_under (P : HT θ h) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    |Vs θ (t0 θ h) x| ≤ 3/4*Lc θ * sqrt (Dt θ h x) ∧
    |Ws θ (t0 θ h) x| ≤ 3/4*Lc θ * sqrt (Dt θ h x) := by
  have Q := P.pre
  have L := P.L4
  have tm : t0 θ h ∈ Icc 0 (t0 θ h) := right_mem_Icc.2 Q.t00
  have sq0 := sqrt_nonneg (Dt θ h x)
  have far : sqrt |x - θ| ≤ sqrt (Dt θ h x) := by
    refine sqrt_le_sqrt ?_
    unfold Dt
    have : 0 ≤ (36*Lc θ)^2*h^2 := by positivity
    linarith
  have s0 := sqrt_nonneg |x - θ|
  have s2 := sq_sqrt (abs_nonneg (x - θ))
  have Ls : 3 * sqrt |x - θ| ≤ 3/4*Lc θ * sqrt (Dt θ h x) :=
    mul_le_mul (by linarith) far s0 (by linarith)
  rcases le_total x θ with hl | hl
  · have a := VsWs_abs_left Q tm hx hl
    have d0 := (dd_unit Q tm hx).1
    have d2 : 2 * dd θ (t0 θ h) x ≤ 3 * sqrt |x - θ| := by
      have Pt := Q.par tm
      have e := dd_eq Pt (show -1 < x by linarith) hl
      set d := dd θ (t0 θ h) x
      have c := cF_expand θ (t0 θ h) d
      rw [e] at c
      have tl : 24/100 ≤ t0 θ h := by
        have := P.T1l; have := P.h20; unfold t0; linarith
      have tu : t0 θ h ≤ 1/2 := by
        have := P.T1u; have := P.h0; unfold t0; linarith
      have a1 : 0 ≤ d*(1-4*(t0 θ h)*θ) := mul_nonneg d0 (by linarith [Q.t01])
      have a2 : 0 ≤ 4*(t0 θ h)^2*d^3 := mul_nonneg (by positivity) (pow_nonneg d0 3)
      have c2 : 7/10 ≤ 4*(t0 θ h)-4*(t0 θ h)^2*θ := by
        have k : (t0 θ h)*θ ≤ 1/4 := by linarith [Q.t01]
        have := mul_le_mul_of_nonneg_left k Q.t00
        linarith
      have a3 := mul_le_mul_of_nonneg_left c2 (sq_nonneg d)
      have low : 7/10*d^2 ≤ |x-θ| := by
        rw [abs_of_nonpos (by linarith)]; linarith
      have le : (2*d)^2 ≤ (3 * sqrt |x - θ|)^2 := by
        rw [mul_pow, mul_pow, s2]
        linarith [sq_nonneg d]
      exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) le
    exact ⟨(a.1.trans d2).trans Ls, (a.2.trans d2).trans Ls⟩
  · have a := VsWs_abs_left Q.flip tm (x := 1-x) (by linarith) (by linarith)
    have d0 := (dd_unit Q.flip tm (x := 1-x) (by linarith)).1
    have d2 : 2 * dd (1-θ) (t0 θ h) (1-x) ≤ 3/4*Lc θ * sqrt (Dt θ h x) := by
      have Pt := Q.flip.par tm
      have e := dd_eq Pt (show -1 < 1-x by linarith) (by linarith : 1-x ≤ 1-θ)
      set d := dd (1-θ) (t0 θ h) (1-x)
      have c := cF_expand (1-θ) (t0 θ h) d
      rw [e] at c
      have g : 0 < 2*θ-1 := by have := P.θl; linarith
      have θ0 : 0 < θ := Q.θ0
      have k : 4*(t0 θ h)*(1-θ) ≤ (1-θ)/θ := by
        rw [le_div_iff₀ θ0]
        have := mul_le_mul_of_nonneg_right Q.t01.le (show 0 ≤ 1-θ by linarith [Q.θ1])
        linarith
      have a1 : d * ((2*θ-1)/θ) ≤ d*(1-4*(t0 θ h)*(1-θ)) := by
        refine mul_le_mul_of_nonneg_left ?_ d0
        have e2 : (2*θ-1)/θ = 1 - (1-θ)/θ := by field_simp; ring
        rw [e2]; linarith
      have a2 : 0 ≤ 4*(t0 θ h)^2*d^3 := mul_nonneg (by positivity) (pow_nonneg d0 3)
      have a3 : 0 ≤ d^2*(4*(t0 θ h)-4*(t0 θ h)^2*(1-θ)) := mul_nonneg (sq_nonneg d) Pt.c2
      have low : d * ((2*θ-1)/θ) ≤ x - θ := by linarith
      have h2 : 2*d ≤ (2*θ/(2*θ-1)) * (x-θ) := by
        have m := mul_le_mul_of_nonneg_left low (show 0 ≤ 2*θ/(2*θ-1) from
          div_nonneg (by linarith) g.le)
        have e2 : 2*θ/(2*θ-1) * (d * ((2*θ-1)/θ)) = 2*d := by
          have := g.ne'
          have := θ0.ne'
          field_simp
        linarith
      have h3 : 2*d ≤ Lc θ * (x-θ) :=
        h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith))
      have ax : |x - θ| = x - θ := abs_of_nonneg (by linarith)
      have half : x - θ ≤ 1/2 := by linarith [P.θl]
      have q : x - θ ≤ 3/4 * sqrt |x-θ| := by
        rw [ax] at s0 s2 ⊢
        have : sqrt (x-θ) ≤ 3/4 := by
          rw [sqrt_le_left (by norm_num)]; linarith
        have m := mul_le_mul_of_nonneg_left this s0
        have e3 : sqrt (x-θ) * sqrt (x-θ) = x - θ := by rw [← pow_two]; exact s2
        linarith
      have m := mul_le_mul_of_nonneg_left q (show 0 ≤ Lc θ by linarith)
      have m2 := mul_le_mul_of_nonneg_left far (show 0 ≤ 3/4*Lc θ by linarith)
      linarith
    rw [Vs_sym θ, Ws_sym θ]
    exact ⟨a.2.trans d2, a.1.trans d2⟩

/-- R1: |V_i|, |W_i| stay below the barrier on [t0,T] -/
theorem barrier (P : HT θ h) : ∃ M1 : ℕ, ∀ M : ℕ, M1 ≤ M → ∀ s : Sol M θ (T2 θ h),
    ∀ t ∈ Icc (t0 θ h) (T2 θ h), ∀ i ≤ M, |s.V i t| ≤ Ht θ h t ((i:ℝ)/M)
      ∧ |s.W i t| ≤ Ht θ h t ((i:ℝ)/M) := by
  have Q := P.pre
  have h0 := P.h0
  have L4 := P.L4
  set L := Lc θ with hLd
  have L0 : 0 < L := by linarith
  obtain ⟨Cv, Cv0, HV⟩ := value_err Q
  refine ⟨⌈max (Cv/(9*L^2*h)) (1/h^2)⌉₊ + 8, fun M hM s => ?_⟩
  have M8 : 8 ≤ M := by omega
  have M0 : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have Mbig : max (Cv/(9*L^2*h)) (1/h^2) ≤ (M:ℝ) := by
    refine (Nat.le_ceil _).trans ?_
    exact_mod_cast (show ⌈max (Cv/(9*L^2*h)) (1/h^2)⌉₊ ≤ M by omega)
  have p9 : 0 < 9*L^2*h := mul_pos (mul_pos (by norm_num) (pow_pos L0 2)) h0
  have CvM : Cv/M ≤ 9*L^2*h := by
    have := (le_max_left _ _).trans Mbig
    rw [div_le_iff₀ p9] at this
    rw [div_le_iff₀ M0]; linarith
  have Mh : 1/(M:ℝ) ≤ h^2 := by
    have := (le_max_right _ _).trans Mbig
    rw [div_le_iff₀ (pow_pos h0 2)] at this
    rw [div_le_iff₀ M0]; linarith
  set e : Bool × Bool × Fin (M+1) → ℝ → ℝ := fun q t =>
    (if q.1 then 1 else -1) * (if q.2.1 then s.W q.2.2.val t else s.V q.2.2.val t) with he
  set x : ℕ → ℝ := fun i => (i:ℝ)/M with hx
  have t00 := Q.t00
  have x01 : ∀ j ≤ M, 0 ≤ x j ∧ x j ≤ 1 := fun j hj =>
    ⟨by simp only [hx]; positivity, div_le_one_of_le₀ (by exact_mod_cast hj) M0.le⟩
  have main : ∀ q, ∀ t ∈ Icc (t0 θ h) (T2 θ h), e q t - Ht θ h t (x q.2.2.val) ≤ 0 := by
    refine vector_le_zero' (C := 100*L*M) (mul_nonneg (by positivity) M0.le)
      (v := fun q t => e q t - Ht θ h t (x q.2.2.val))
      (v' := fun q t => (if q.1 then 1 else -1) * (if q.2.1 then
          FW M (fun j => s.V j t) (fun j => s.W j t) q.2.2.val
        else FV M (fun j => s.V j t) (fun j => s.W j t) q.2.2.val) - 12*L^2) ?_ ?_ ?_
    · intro q t ht
      have hj : q.2.2.val ≤ M := Nat.lt_succ_iff.1 q.2.2.2
      have d := s.deriv_on (a := t0 θ h) (b := T2 θ h) t00 le_rfl hj ht
      have hH : HasDerivAt (fun t => Ht θ h t (x q.2.2.val)) (12*L^2) t := by
        unfold Ht
        have := (((hasDerivAt_id t).sub_const (t0 θ h)).const_mul (12*(Lc θ)^2)).const_add
          (Lc θ * sqrt (Dt θ h (x q.2.2.val)))
        rw [← hLd] at this ⊢
        simpa using this
      refine HasDerivWithinAt.sub (HasDerivWithinAt.const_mul _ ?_) hH.hasDerivWithinAt
      cases h : q.2.1
      · simp only [Bool.false_eq_true, if_false]; exact d.1
      · simp only [if_true]; exact d.2
    · intro q
      have hj : q.2.2.val ≤ M := Nat.lt_succ_iff.1 q.2.2.2
      have a := HV M M8 (T2 θ h) P.t0T s (t0 θ h) (right_mem_Icc.2 t00) _ hj
      have b := branch_under P (x01 _ hj).1 (x01 _ hj).2
      have sq := sqrtDt_ge P (x q.2.2.val)
      rw [← hLd] at b sq
      have H0 : Ht θ h (t0 θ h) (x q.2.2.val) = L * sqrt (Dt θ h (x q.2.2.val)) := by
        unfold Ht; rw [← hLd]; ring
      have key : ∀ u v : ℝ, |u - v| ≤ Cv/M → |v| ≤ 3/4*L * sqrt (Dt θ h (x q.2.2.val)) →
          |u| ≤ L * sqrt (Dt θ h (x q.2.2.val)) := by
        intro u v h1 h2
        have := abs_add_le (u-v) v
        rw [sub_add_cancel] at this
        have m := mul_le_mul_of_nonneg_left sq (show 0 ≤ L/4 by linarith)
        have e9 : L/4*(36*L*h) = 9*L^2*h := by ring
        linarith
      have V := key _ _ a.1 (by unfold vs; exact b.1)
      have W := key _ _ a.2 (by unfold ws; exact b.2)
      have : |e q (t0 θ h)| ≤ Ht θ h (t0 θ h) (x q.2.2.val) := by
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
      set S := ∑ q, max (e q t - Ht θ h t (x q.2.2.val)) 0 with hS
      have S0 : 0 ≤ S := sum_nonneg fun _ _ => le_max_right _ _
      have leS : ∀ q, e q t - Ht θ h t (x q.2.2.val) ≤ S := fun q =>
        (le_max_left _ _).trans (single_le_sum (f := fun q => max (e q t - Ht θ h t (x q.2.2.val)) 0)
          (fun _ _ => le_max_right _ _) (mem_univ q))
      have tin : t ∈ Icc 0 (T2 θ h) := ⟨t00.trans ht.1, ht.2⟩
      have bnd := fun j => s.bound t tin j
      have absj : ∀ j ≤ M, |s.V j t| ≤ Ht θ h t (x j) + S ∧ |s.W j t| ≤ Ht θ h t (x j) + S := by
        intro j hj
        have one : ∀ c : Bool, |e (true, c, ⟨j, by omega⟩) t| ≤ Ht θ h t (x j) + S := by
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
      set H : ℕ → ℝ := fun j => Ht θ h t (x j) with hH
      have tt : 0 ≤ t - t0 θ h := by linarith [ht.1]
      have len : t - t0 θ h ≤ 2*h := by
        have := ht.2; unfold T2 at this; unfold t0; linarith
      have H0 : ∀ j, 0 ≤ H j := fun j => by
        simp only [hH, Ht]; rw [← hLd]
        exact add_nonneg (mul_nonneg L0.le (sqrt_nonneg _)) (mul_nonneg (by positivity) tt)
      have Hup : ∀ j, H j ≤ 2*L*sqrt (Dt θ h (x j)) := by
        intro j
        simp only [hH, Ht]; rw [← hLd]
        have sq := sqrtDt_ge P (x j)
        rw [← hLd] at sq
        have a := mul_le_mul_of_nonneg_left len (show 0 ≤ 12*L^2 by positivity)
        have b := mul_le_mul_of_nonneg_left sq L0.le
        have : 0 ≤ L^2*h := mul_nonneg (sq_nonneg _) h0.le
        have e1 : 12*L^2*(2*h) = 24*(L^2*h) := by ring
        have e2 : L*(36*L*h) = 36*(L^2*h) := by ring
        linarith
      have D2 : ∀ j ≤ M, Dt θ h (x j) ≤ 2 := by
        intro j hj
        have xx := x01 j hj
        have a : |x j - θ| ≤ 1 := abs_le.2 ⟨by linarith [P.θ1], by linarith [P.θl]⟩
        have Lh := P.Lh
        rw [← hLd] at Lh
        have b : (36*L*h)^2 ≤ 1 := by
          have c : 36*L*h ≤ 1 := by
            have e1 : 36*L*h = 36*(L*h) := by ring
            linarith
          exact pow_le_one₀ (mul_nonneg (by positivity) h0.le) c
        have e2 : (36*L*h)^2 = (36*L)^2*h^2 := by ring
        unfold Dt; rw [← hLd]; linarith
      have sD2 : ∀ j ≤ M, sqrt (Dt θ h (x j)) ≤ 3/2 := by
        intro j hj
        rw [sqrt_le_left (by norm_num)]; linarith [D2 j hj]
      have H3 : ∀ j ≤ M, H j ≤ 3*L := by
        intro j hj
        refine (Hup j).trans ?_
        have := mul_le_mul_of_nonneg_left (sD2 j hj) (show 0 ≤ 2*L by linarith)
        linarith
      have SM : 0 ≤ (M:ℝ)*S := mul_nonneg M0.le S0
      have M1' : (1:ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
      have S1 : S ≤ M*S := le_mul_of_one_le_left S0 M1'
      -- one jump, to a neighbour j of i
      have jump : ∀ (Z : ℕ → ℝ), (∀ j ≤ M, |Z j| ≤ H j + S) → (∀ j, |Z j| ≤ 2) → H i < sign * Z i →
          ∀ (j : ℕ), j ≤ M → |x j - x i| ≤ 1/M → ∀ m r : ℝ, 0 ≤ m → m ≤ M → 0 ≤ r → r ≤ 4 →
          r ≤ 2 * max (H i) (H j) + 2*S →
          m * r * (sign * (Z j - Z i)) ≤ 3*L^2*(m/M) + (6*L+4)*(M*S) := by
        intro Z hZ hZ2 hi' j hj near m r m0 mM r0 r4 rH
        set Δ := max (H j - H i) 0 with hΔ
        have Δ0 : 0 ≤ Δ := le_max_right _ _
        have a : sign * Z j ≤ |Z j| := by
          rcases sg1 with h | h <;> rw [h]
          · rw [one_mul]; exact le_abs_self _
          · rw [neg_one_mul]; exact neg_le_abs _
        have step : sign * (Z j - Z i) ≤ Δ + S := by
          have := hZ j hj
          have := le_max_left (H j - H i) 0
          rw [mul_sub]; linarith
        have mr0 : 0 ≤ m*r := mul_nonneg m0 r0
        have s1 : m * r * (sign * (Z j - Z i)) ≤ m*r*Δ + m*r*S := by
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left step mr0
        have s2 : m*r*S ≤ 4*(M*S) := by
          have := mul_le_mul_of_nonneg_right (mul_le_mul mM r4 r0 M0.le) S0
          linarith
        have Δ3 : Δ ≤ 3*L := max_le (by linarith [H3 j hj, H0 i]) (by linarith)
        have main1 : m*r*Δ ≤ 3*L^2*(m/M) + 6*L*(M*S) := by
          have nn : 0 ≤ 3*L^2*(m/M) := mul_nonneg (by positivity) (div_nonneg m0 M0.le)
          rcases le_or_gt (H j) (H i) with c | c
          · have : Δ = 0 := by rw [hΔ, max_eq_right (by linarith)]
            rw [this, mul_zero]
            have := mul_nonneg (show 0 ≤ 6*L by linarith) SM
            linarith
          · have Δe : Δ = H j - H i := max_eq_left (by linarith)
            rw [max_eq_right c.le] at rH
            set a := sqrt (Dt θ h (x i)) with ha
            set c' := sqrt (Dt θ h (x j)) with hc
            have eH : Δ = L*(c' - a) := by
              rw [Δe]; simp only [hH, Ht]; rw [← hLd, ← ha, ← hc]; ring
            have a36 := sqrtDt_ge P (x i)
            rw [← ha, ← hLd] at a36
            have a0 : 0 < a := lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) L0) h0) a36
            have a2 : a^2 = Dt θ h (x i) := sq_sqrt (Dt0 P _).le
            have c2 : c'^2 = Dt θ h (x j) := sq_sqrt (Dt0 P _).le
            have c0 : 0 ≤ c' := sqrt_nonneg _
            have ac : a ≤ c' := by
              have : 0 ≤ L*(c'-a) := by rw [← eH]; exact Δ0
              have := nonneg_of_mul_nonneg_right this L0
              linarith
            have Dd : Dt θ h (x j) ≤ Dt θ h (x i) + 1/M := by
              unfold Dt
              have t1 := abs_add_le (x j - x i) (x i - θ)
              rw [sub_add_sub_cancel] at t1
              linarith
            have diff : (c' - a) * (2*a) ≤ 1/M := by
              have s : (c'-a)*(c'+a) ≤ 1/M := by
                have e1 : (c'-a)*(c'+a) = c'^2 - a^2 := by ring
                rw [e1, a2, c2]; linarith
              exact le_trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) s
            have ca : c' ≤ 101/100 * a := by
              have s : 1/(M:ℝ) ≤ a^2/20000 := by
                refine Mh.trans ?_
                have h144 : 144*h ≤ a := by
                  have := mul_le_mul_of_nonneg_right L4 h0.le
                  have e1 : 36*L*h = 36*(L*h) := by ring
                  linarith
                have := pow_le_pow_left₀ (by positivity) h144 2
                have e2 : (144*h)^2 = 20736*h^2 := by ring
                linarith [sq_nonneg h]
              have s2' : c'^2 ≤ (101/100*a)^2 := by
                rw [c2]
                have e1 : (101/100*a)^2 = a^2 + (201/10000)*a^2 := by ring
                rw [e1, a2]
                rw [a2] at s
                linarith [Dt0 P (x i)]
              exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) s2'
            have Hm : H j ≤ 2*L*(101/100*a) :=
              (Hup j).trans (mul_le_mul_of_nonneg_left (by rw [← hc]; exact ca) (by linarith))
            have m1 : m*r*Δ ≤ m*(2*H j)*Δ + m*(2*S)*Δ := by
              have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left rH m0) Δ0
              linarith
            have m2 : m*(2*S)*Δ ≤ 6*L*(M*S) := by
              have := mul_le_mul mM Δ3 Δ0 M0.le
              have := mul_le_mul_of_nonneg_left this (show 0 ≤ 2*S by linarith)
              linarith
            have m3 : m*(2*H j)*Δ ≤ 3*L^2*(m/M) := by
              have q : Δ * a ≤ L/(2*M) := by
                have := mul_le_mul_of_nonneg_left diff (show 0 ≤ L/2 by linarith)
                rw [eH]
                have e1 : L/2*((c'-a)*(2*a)) = L*(c'-a)*a := by ring
                have e2 : L/2*(1/(M:ℝ)) = L/(2*M) := by ring
                linarith
              have h1 : m*(2*H j)*Δ ≤ m*(2*(2*L*(101/100*a)))*Δ :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) m0) Δ0
              have h2 : m*(2*(2*L*(101/100*a)))*Δ = (m*L*(404/100))*(Δ*a) := by ring
              have h3 := mul_le_mul_of_nonneg_left q (show 0 ≤ m*L*(404/100) from
                mul_nonneg (mul_nonneg m0 L0.le) (by norm_num))
              have h4 : m*L*(404/100)*(L/(2*M)) = (202/100)*L^2*(m/M) := by ring
              have : 0 ≤ L^2*(m/M) := mul_nonneg (sq_nonneg _) (div_nonneg m0 M0.le)
              linarith
            linarith
        have e3 : (6*L+4)*(M*S) = 6*L*(M*S) + 4*(M*S) := by ring
        linarith
      have own : H i < sign * (if b then s.W i t else s.V i t) := by
        have : e (sg, b, k) t - Ht θ h t (x k.val) > 0 := hpos
        simp only [he] at this
        rw [← hik, ← hsign] at this
        simp only [hH]; linarith
      have p4 : ∀ j l : ℕ, pos (s.W j t - s.V l t) ≤ 4 := fun j l => pos_le_four (bnd j).2 (bnd l).1
      have q4 : ∀ j l : ℕ, pos (s.V j t - s.W l t) ≤ 4 := fun j l => pos_le_four (bnd j).1 (bnd l).2
      have pH : ∀ j ≤ M, pos (s.W j t - s.V j t) ≤ 2 * H j + 2*S ∧
          pos (s.V j t - s.W j t) ≤ 2 * H j + 2*S := by
        intro j hj
        have a := absj j hj
        have c := abs_le.1 a.1
        have d := abs_le.1 a.2
        have := H0 j
        refine ⟨pos_le ?_ (by linarith), pos_le ?_ (by linarith)⟩ <;>
          (simp only [hH]; linarith [c.1, c.2, d.1, d.2])
      have left : ∀ (Z : ℕ → ℝ), (∀ j ≤ M, |Z j| ≤ H j + S) → (∀ j, |Z j| ≤ 2) → H i < sign * Z i →
          ∀ r : ℝ, 0 ≤ r → r ≤ 4 → r ≤ 2 * H (i-1) + 2*S →
          (i:ℝ) * r * (sign * (Z (i-1) - Z i)) ≤ 3*L^2*((i:ℝ)/M) + (6*L+4)*(M*S) := by
        intro Z hZ hZ2 hi' r r0 r4 rH
        rcases Nat.eq_zero_or_pos i with hz | hz
        · rw [hz]; simp
          exact mul_nonneg (by linarith) SM
        have c1 : ((i-1 : ℕ):ℝ) = (i:ℝ) - 1 := by rw [Nat.cast_sub hz]; simp
        have near : |x (i-1) - x i| ≤ 1/M := by
          have : x (i-1) - x i = -(1/M) := by simp only [hx, c1]; ring
          rw [this, abs_neg, abs_of_nonneg (by positivity)]
        refine jump Z hZ hZ2 hi' (i-1) (by omega) near i r (Nat.cast_nonneg _)
          (by exact_mod_cast hi) r0 r4 (rH.trans ?_)
        have := le_max_right (H i) (H (i-1))
        linarith
      have right : ∀ (Z : ℕ → ℝ), (∀ j ≤ M, |Z j| ≤ H j + S) → (∀ j, |Z j| ≤ 2) → H i < sign * Z i →
          ∀ r : ℝ, 0 ≤ r → r ≤ 4 → r ≤ 2 * max (H i) (H (i+1)) + 2*S →
          ((M:ℝ)-i) * r * (sign * (Z (i+1) - Z i)) ≤ 3*L^2*(((M:ℝ)-i)/M) + (6*L+4)*(M*S) := by
        intro Z hZ hZ2 hi' r r0 r4 rH
        rcases hi.lt_or_eq with hz | hz
        swap
        · rw [hz]; simp
          exact mul_nonneg (by linarith) SM
        have near : |x (i+1) - x i| ≤ 1/M := by
          have : x (i+1) - x i = 1/M := by simp only [hx]; push_cast; ring
          rw [this, abs_of_nonneg (by positivity)]
        have iM : (i:ℝ) ≤ M := by exact_mod_cast hi
        exact jump Z hZ hZ2 hi' (i+1) (by omega) near ((M:ℝ)-i) r (by linarith)
          (by have : (0:ℝ) ≤ i := Nat.cast_nonneg _; linarith) r0 r4 rH
      have total : 3*L^2*((i:ℝ)/M) + 3*L^2*(((M:ℝ)-i)/M) = 3*L^2 := by
        have := M0.ne'
        field_simp
        ring
      have fin : 3*L^2 + 2*((6*L+4)*(M*S)) + 2*S - 12*L^2 ≤ 100*L*M*S := by
        have L2 : 0 ≤ L^2 := sq_nonneg _
        have e1 : 100*L*M*S = 100*(L*(M*S)) := by ring
        have e2 : 2*((6*L+4)*(M*S)) = 12*(L*(M*S)) + 8*(M*S) := by ring
        have m := mul_le_mul_of_nonneg_right L4 SM
        linarith
      show sign * (if b then FW M (fun j => s.V j t) (fun j => s.W j t) i
          else FV M (fun j => s.V j t) (fun j => s.W j t) i) - 12*L^2 ≤ 100*L*(M:ℝ)*S
      have im : i-1 ≤ M := by omega
      cases hb : b
      · rw [hb] at own
        simp only [Bool.false_eq_true, if_false] at own ⊢
        have Zb : ∀ j ≤ M, |s.V j t| ≤ H j + S := fun j hj => (absj j hj).1
        have Z2 : ∀ j, |s.V j t| ≤ 2 := fun j => (bnd j).1
        have A := left (fun j => s.V j t) Zb Z2 own _ (pos_nonneg _) (p4 _ _) (pH _ im).1
        have B := right (fun j => s.V j t) Zb Z2 own _ (pos_nonneg _) (q4 i i) ((pH i hi).2.trans
          (by have := le_max_left (H i) (H (i+1)); linarith))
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
        have A : (i:ℝ) * pos (s.W i t - s.V i t) * (sign * (s.W (i-1) t - s.W i t))
            ≤ 3*L^2*((i:ℝ)/M) + (6*L+4)*(M*S) := by
          rcases Nat.eq_zero_or_pos i with hz | hz
          · rw [hz]; simp
            exact mul_nonneg (by linarith) SM
          have c1 : ((i-1 : ℕ):ℝ) = (i:ℝ) - 1 := by rw [Nat.cast_sub hz]; simp
          have near : |x (i-1) - x i| ≤ 1/M := by
            have : x (i-1) - x i = -(1/M) := by simp only [hx, c1]; ring
            rw [this, abs_neg, abs_of_nonneg (by positivity)]
          refine jump (fun j => s.W j t) Zb Z2 own (i-1) im near i _ (Nat.cast_nonneg _)
            (by exact_mod_cast hi) (pos_nonneg _) (p4 _ _) ((pH i hi).1.trans ?_)
          have := le_max_left (H i) (H (i-1))
          linarith
        have B : ((M:ℝ)-i) * pos (s.V (i+1) t - s.W (i+1) t) * (sign * (s.W (i+1) t - s.W i t))
            ≤ 3*L^2*(((M:ℝ)-i)/M) + (6*L+4)*(M*S) := by
          rcases hi.lt_or_eq with hz | hz
          swap
          · rw [hz]; simp
            exact mul_nonneg (by linarith) SM
          exact right (fun j => s.W j t) Zb Z2 own _ (pos_nonneg _) (q4 (i+1) (i+1))
            ((pH (i+1) (by omega)).2.trans (by have := le_max_right (H i) (H (i+1)); linarith))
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
  have one : ∀ c : Bool, |e (true, c, ⟨i, j⟩) t| ≤ Ht θ h t (x i) := by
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

end Lin.Tilt

/-! ### Part 4 -/
set_option linter.all false
set_option maxHeartbeats 1000000

namespace Lin.Tilt

open Set Real Finset Filter MeasureTheory intervalIntegral
open scoped Topology

variable {θ h : ℝ}

/-! ## R7: the potential side -/

/-- R7: u(1,T) = 2y for T just above T1 = 1/(2(1+y)) -/
theorem pot_one (P : HT θ h) {y : ℝ} (hy : y = 2*θ-1) : IsLeast (costs y (T2 θ h) 1) (2*y) := by
  have h0 := P.h0
  have l := P.θl
  have u := P.θ1
  have h20 := P.h20
  have y0 : 0 ≤ y := by rw [hy]; linarith
  have y1 : y ≤ 1 := by rw [hy]; linarith
  have hsm : 10^6 * h ≤ 1-y := by
    have a := P.smk (k := 3) (by norm_num)
    have L := P.L4
    have L3 : 64 ≤ (Lc θ)^3 := by
      have := pow_le_pow_left₀ (by norm_num) L 3
      norm_num at this ⊢; linarith
    have b : 10^20 * 64 * h ≤ 10^20 * (Lc θ)^3 * h :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left L3 (by norm_num)) h0.le
    rw [hy]; linarith
  set T := T2 θ h with hT
  have Tp : 0 < T := by have := P.T1l; rw [hT]; unfold T2; linarith
  have Tu : T ≤ 1/2 := P.T2h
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
  have invT : 4*θ - 16*h ≤ 1/T := by
    have a : 4*θ - 16*θ^2*h ≤ 1/T := by
      rw [le_div_iff₀ Tp]
      have θ0 : θ ≠ 0 := by linarith
      have e : (4*θ - 16*θ^2*h) * T = 1 - 16*(θ^2*h^2) := by
        rw [hT]; unfold T2 T1; field_simp; ring
      have : 0 ≤ θ^2*h^2 := by positivity
      linarith
    have b : θ^2*h ≤ h := mul_le_of_le_one_left h0.le (pow_le_one₀ (by linarith) u.le)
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
    have key : 0 ≤ (1-z)*(1/T - (1+z)^2) + (1-y)*(1+z) := by
      set w := 1-z with hw
      have w0 : 0 ≤ w := by linarith
      have w1 : w ≤ 1 := by linarith
      have ez : z = 1 - w := by linarith
      rw [ez]
      have a1' := mul_le_mul_of_nonneg_left invT w0
      have e1 : w*(4*θ - 16*h - (1+(1-w))^2) + (1-y)*(1+(1-w))
          = (1-y)*(2-3*w) + (4*w^2 - w^3) - 16*(h*w) := by rw [hy]; ring
      have main : 0 ≤ (1-y)*(2-3*w) + (4*w^2 - w^3) - 16*(h*w) := by
        have cube : w^3 ≤ w^2 := by
          rw [pow_succ]; exact mul_le_of_le_one_right (sq_nonneg _) w1
        have y1' : 0 ≤ 1-y := by linarith
        rcases le_total w (1/2) with c | c
        · have a := mul_le_mul_of_nonneg_left (show 1/2 ≤ 2-3*w by linarith) y1'
          have s := sq_nonneg (w - 8*h/3)
          have : 22*h^2 ≤ (1-y)*(1/2) := by
            have m := mul_le_mul_of_nonneg_left (show h ≤ (1-y)/10^6 by linarith) h0.le
            have m2 := mul_le_mul_of_nonneg_left (show h ≤ 1/10^6 by linarith) y1'
            have e2 : h^2 = h*h := by ring
            linarith
          have e3 : (w - 8*h/3)^2 = w^2 - 16*(h*w)/3 + 64*h^2/9 := by ring
          linarith [sq_nonneg h]
        · have hw' : h*w ≤ h := mul_le_of_le_one_right h0.le w1
          have w2 : 1/4 ≤ w^2 := by
            have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) c 2
            norm_num at this ⊢; linarith
          rcases le_total w (2/3) with d | d
          · have a := mul_nonneg y1' (show 0 ≤ 2-3*w by linarith)
            linarith
          · have a := mul_le_mul_of_nonneg_left (show -1 ≤ 2-3*w by linarith) y1'
            have w4 : 4/9 ≤ w^2 := by
              have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2/3) d 2
              norm_num at this ⊢; linarith
            linarith
      rw [← e1] at main
      refine main.trans ?_
      have m := mul_le_mul_of_nonneg_left (show 4*θ - 16*h - (1+(1-w))^2 ≤ 1/T - (1+(1-w))^2 by linarith) w0
      linarith
    have prod := mul_nonneg (show 0 ≤ 2*(1-z) by linarith) key
    have id : 2*(1-z)^2 * (1/T) - 2*(1-m)*(y-m)
        = 2*(1-z) * ((1-z)*(1/T - (1+z)^2) + (1-y)*(1+z)) := by
      rw [← zz]; ring
    linarith
  · have m0 : m = 0 := by rw [← zz, ← zq]; ring
    have a0' : (0:ℝ) ≤ 4/T := div_nonneg (by norm_num) Tp.le
    have V := verif Tp.le hp a0'
    have val : (4/T)/(1+(4/T)*T/2) = (4/3) * (1/T) := by
      field_simp; ring
    rw [val, mul_one, ← hR, ← hm, m0, mul_zero, add_zero] at V
    have T3 : (19/10:ℝ) ≤ 1/T := by linarith
    rw [m0]
    linarith


/-! ## Rates near theta -/

/-- on the window (and one site beyond) the values are O(h) and the rates at most 600 L^2 h -/
lemma rate_bar (P : HT θ h) {M : ℕ} (s : Sol M θ (T2 θ h)) {t : ℝ} (ht : t ∈ Icc (t0 θ h) (T2 θ h))
    (b : ∀ i ≤ M, |s.V i t| ≤ Ht θ h t ((i:ℝ)/M) ∧ |s.W i t| ≤ Ht θ h t ((i:ℝ)/M))
    {i : ℕ} (hi : i ≤ M) (hx : |(i:ℝ)/M - θ| ≤ Kc θ*h^2 + h^2) :
    |s.V i t| ≤ 300*(Lc θ)^2*h ∧ |s.W i t| ≤ 300*(Lc θ)^2*h ∧
    pz (fun j => s.V j t) (fun j => s.W j t) i ≤ 600*(Lc θ)^2*h ∧
    qz (fun j => s.V j t) (fun j => s.W j t) i ≤ 600*(Lc θ)^2*h := by
  have h0 := P.h0
  have L4 := P.L4
  set L := Lc θ with hLd
  have L0 : 0 < L := by linarith
  have H : Ht θ h t ((i:ℝ)/M) ≤ 300*L^2*h := by
    unfold Ht; rw [← hLd]
    have D : Dt θ h ((i:ℝ)/M) ≤ (204*L*h)^2 := by
      have hx' : |(i:ℝ)/M - θ| ≤ (200*L)^2*h^2 + h^2 := by
        rw [hLd]; exact hx
      have d : Dt θ h ((i:ℝ)/M) = |(i:ℝ)/M - θ| + (36*L)^2*h^2 := by rw [hLd]; rfl
      have L2 : 1 ≤ L^2 := one_le_pow₀ (by linarith)
      have m := mul_le_mul_of_nonneg_right L2 (sq_nonneg h)
      have e : (204*L*h)^2 = (200*L)^2*h^2 + (36*L)^2*h^2 + 320*(L^2*h^2) := by ring
      have nn : 0 ≤ L^2*h^2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
      rw [d, e]
      linarith
    have a : sqrt (Dt θ h ((i:ℝ)/M)) ≤ 204*L*h := by
      have := sqrt_le_sqrt D
      rwa [sqrt_sq (mul_nonneg (by positivity) h0.le)] at this
    have b1 := mul_le_mul_of_nonneg_left a L0.le
    have len : t - t0 θ h ≤ 2*h := by
      have := ht.2; unfold T2 at this; unfold t0; linarith
    have c := mul_le_mul_of_nonneg_left len (show 0 ≤ 12*L^2 by positivity)
    have : 0 ≤ L^2*h := mul_nonneg (sq_nonneg _) h0.le
    have e4 : L*(204*L*h) = 204*(L^2*h) := by ring
    have e5 : 12*L^2*(2*h) = 24*(L^2*h) := by ring
    linarith
  have v := (b i hi).1.trans H
  have w := (b i hi).2.trans H
  have v' := abs_le.1 v
  have w' := abs_le.1 w
  have n : 0 ≤ 600*L^2*h := mul_nonneg (by positivity) h0.le
  exact ⟨v, w, pos_le (by linarith [w'.2, v'.1]) n, pos_le (by linarith [v'.2, w'.1]) n⟩

/-! ## R2: the exterior estimate -/

theorem ext_acc (P : HT θ h) : ∃ C, 0 ≤ C ∧ ∀ᶠ M : ℕ in atTop, ∀ s : Sol M θ (T2 θ h),
    ∀ t ∈ Icc (t0 θ h) (T2 θ h), ∀ i ≤ M, Kc θ*h^2/2 ≤ |(i:ℝ)/M - θ| →
      |s.V i t - vs M θ t i| ≤ C/M ∧ |s.W i t - ws M θ t i| ≤ C/M := by
  have Q := P.pre
  have h0 := P.h0
  have h20 := P.h20
  have L4 := P.L4
  set L := Lc θ with hLd
  have L0 : 0 < L := by linarith
  set κ := Kc θ*h^2/4 with hκ
  have κe : κ = 10000*(L^2*h^2) := by rw [hκ]; unfold Kc; rw [← hLd]; ring
  have L2 : 1 ≤ L^2 := one_le_pow₀ (by linarith)
  have Lh : L*h ≤ 1/10^20 := by rw [hLd]; exact P.Lh
  have Lh0 : 0 ≤ L*h := mul_nonneg L0.le h0.le
  have κ0 : 0 < κ := by
    rw [κe]
    have : 0 < L^2*h^2 := mul_pos (pow_pos L0 2) (pow_pos h0 2)
    linarith
  have κ1 : κ ≤ 1 := by
    rw [κe]
    have e : L^2*h^2 = (L*h)^2 := by ring
    have := pow_le_pow_left₀ Lh0 Lh 2
    norm_num at this
    linarith
  have T1 : T2 θ h ≤ 1/2 := P.T2h
  have t00 : 0 ≤ t0 θ h := Q.t00
  have t0T := P.t0T
  obtain ⟨Cv, Cv0, HV⟩ := value_err Q
  have small : 1200*L^2*h*(T2 θ h - t0 θ h) < κ := by
    have e : T2 θ h - t0 θ h = 2*h := by unfold T2 t0; ring
    rw [e, κe]
    have : 0 < L^2*h^2 := mul_pos (pow_pos L0 2) (pow_pos h0 2)
    have e2 : 1200*L^2*h*(2*h) = 2400*(L^2*h^2) := by ring
    linarith
  have Λ0 : 0 ≤ 600*L^2*h := mul_nonneg (by positivity) h0.le
  have hlam : 2*(600*L^2*h) ≤ 1200*L^2*h := le_of_eq (by ring)
  have lam0 : 0 ≤ 1200*L^2*h := mul_nonneg (by positivity) h0.le
  obtain ⟨Ca, Ca0, A⟩ := ext_left θ κ (T2 θ h) (t0 θ h) (600*L^2*h) (1200*L^2*h) Cv Q.θ0 Q.θ1.le κ0 κ1 T1
    t00 t0T Cv0 Λ0 lam0 hlam small
  obtain ⟨Cb, Cb0, B⟩ := ext_left (1-θ) κ (T2 θ h) (t0 θ h) (600*L^2*h) (1200*L^2*h) Cv Q.flip.θ0
    Q.flip.θ1.le κ0 κ1 T1 t00 t0T Cv0 Λ0 lam0 hlam small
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
  have init : ∀ j ≤ M, |s.V j (t0 θ h) - vs M θ (t0 θ h) j| ≤ Cv/M
      ∧ |s.W j (t0 θ h) - ws M θ (t0 θ h) j| ≤ Cv/M := fun j hj =>
    HV M M8 (T2 θ h) t0T s (t0 θ h) (right_mem_Icc.2 t00) j hj
  have h2 : 0 < h^2 := pow_pos h0 2
  have cf : ∀ j ≤ M, ((M-j : ℕ):ℝ)/M = 1 - (j:ℝ)/M := fun j hj => by
    rw [Nat.cast_sub hj]; field_simp
  have CM : Ca/M ≤ (Ca+Cb)/M := div_le_div_of_nonneg_right (by linarith) M0.le
  have CM' : Cb/M ≤ (Ca+Cb)/M := div_le_div_of_nonneg_right (by linarith) M0.le
  have half : Kc θ*h^2/2 = 2*κ := by rw [hκ]; ring
  have Kκ : Kc θ*h^2 = 4*κ := by rw [hκ]; ring
  have κh : h^2 ≤ κ := by
    rw [κe]
    have := mul_le_mul_of_nonneg_right L2 h2.le
    linarith
  rw [half] at far
  rcases le_abs'.1 far with far | far
  · have := HA s init (fun u hu j hj h1' h2' => by
      have D : |(j:ℝ)/M - θ| ≤ Kc θ*h^2 + h^2 := by
        rw [Kκ]
        exact abs_le.2 ⟨by linarith, by linarith⟩
      exact (rate_bar P s hu (bar u hu) hj D).2.2.2) t ht i hi (by linarith)
    exact ⟨this.1.trans CM, this.2.trans CM⟩
  · have Mn : 0 < M := by omega
    have init' : ∀ j ≤ M, |(s.flip Mn).V j (t0 θ h) - vs M (1-θ) (t0 θ h) j| ≤ Cv/M
        ∧ |(s.flip Mn).W j (t0 θ h) - ws M (1-θ) (t0 θ h) j| ≤ Cv/M := by
      intro j hj
      have a := init (M-j) (by omega)
      have f := samples_flip M Mn (1-θ) (t0 θ h) j hj
      rw [sub_sub_cancel (1:ℝ) θ] at f
      rw [f.1, f.2]
      exact ⟨a.2, a.1⟩
    have := HB (s.flip Mn) init' (fun u hu j hj h1' h2' => by
      have e := cf j hj
      have D : |((M-j : ℕ):ℝ)/M - θ| ≤ Kc θ*h^2 + h^2 := by
        rw [Kκ, e]
        exact abs_le.2 ⟨by linarith, by linarith⟩
      exact (rate_bar P s hu (bar u hu) (show M-j ≤ M by omega) D).2.2.1) t ht (M-i) (by omega)
        (by rw [cf i hi]; linarith)
    have f := samples_flip M Mn (1-θ) t (M-i) (by omega)
    rw [sub_sub_cancel (1:ℝ) θ, Nat.sub_sub_self hi] at f
    rw [f.1, f.2] at this
    have eV : (s.flip Mn).V (M-i) t = s.W i t := by
      show s.W (M-(M-i)) t = _; rw [Nat.sub_sub_self hi]
    have eW : (s.flip Mn).W (M-i) t = s.V i t := by
      show s.V (M-(M-i)) t = _; rw [Nat.sub_sub_self hi]
    rw [eV, eW] at this
    exact ⟨this.2.trans CM', this.1.trans CM'⟩

end Lin.Tilt

/-! ### Part 5 -/
set_option linter.all false
set_option maxHeartbeats 1000000

namespace Lin.Tilt

open Set Real Finset Filter
open scoped Topology

variable {θ h t T : ℝ} {M j1 n : ℕ}

/-! ## R3: the two gradient rows on a window with two ends -/

noncomputable def aT (s : Sol M θ T) (j1 k : ℕ) (t : ℝ) : ℝ := ga (fun j => s.V j t) (j1+k)
noncomputable def bT (s : Sol M θ T) (j1 k : ℕ) (t : ℝ) : ℝ := gb (fun j => s.W j t) (j1+k-1)

/-- forcing of the a row at the two ends -/
noncomputable def Fa (s : Sol M θ T) (j1 n k : ℕ) (t : ℝ) : ℝ :=
  (if k = 0 then (((j1-1 : ℕ):ℝ)+1) * pR s (j1-1) t * ga (fun j => s.V j t) (j1-1) else 0)
  + (if k+1 = n then ((M:ℝ) - ((j1+n : ℕ):ℝ)) * qR s (j1+n) t * ga (fun j => s.V j t) (j1+n) else 0)

/-- forcing of the b row at the two ends -/
noncomputable def Fb (s : Sol M θ T) (j1 n k : ℕ) (t : ℝ) : ℝ :=
  (if k = 0 then ((j1-1 : ℕ):ℝ) * pR s (j1-1) t * gb (fun j => s.W j t) (j1-2) else 0)
  + (if k+1 = n then ((M:ℝ) - ((j1+n : ℕ):ℝ) + 1) * qR s (j1+n) t * gb (fun j => s.W j t) (j1+n-1) else 0)

lemma grad_a (s : Sol M θ T) (j12 : 2 ≤ j1) (jn : j1 + n + 1 ≤ M) {t0 : ℝ} (t00 : 0 ≤ t0)
    (k : ℕ) (hk : k < n) (t : ℝ) (ht : t ∈ Icc t0 T) :
    HasDerivWithinAt (aT s j1 k)
      (Tr n (fun j => raR s j1 false j t) (fun j => laR s j1 false j t) (fun j => aT s j1 j t) k
        + Fa s j1 n k t + ((qR s (j1+k) t)^2 - (qR s (j1+k+1) t)^2)/2) (Icc t0 T) t := by
  set i := j1+k with hi
  have iM : i+1 < M := by omega
  have d1 := (s.deriv_on t00 le_rfl (show i+1 ≤ M by omega) ht).1
  have d2 := (s.deriv_on t00 le_rfl (show i ≤ M by omega) ht).1
  have fe : aT s j1 k = fun u => s.V (i+1) u - s.V i u := by
    funext u; simp only [aT, ← hi, ga]
  rw [fe]
  refine (d1.sub d2).congr_deriv ?_
  rw [a_eq M _ _ i (by omega)]
  change _ + ((qR s i t)^2 - (qR s (i+1) t)^2)/2 = _
  congr 1
  have i0 : 0 < i := by omega
  have own : aT s j1 k t = ga (fun j => s.V j t) i := by simp only [aT, ← hi]
  have rr : raR s j1 false k t = ((i:ℝ)+1) * pR s i t := rfl
  have ll : laR s j1 false k t = ((M:ℝ) - i) * qR s i t := rfl
  have up : ((M:ℝ) - ((i+1 : ℕ):ℝ)) * qR s (i+1) t * ga (fun j => s.V j t) (i+1)
      = (if k+1 < n then laR s j1 false (k+1) t * aT s j1 (k+1) t else 0)
        + (if k+1 = n then ((M:ℝ) - ((j1+n : ℕ):ℝ)) * qR s (j1+n) t * ga (fun j => s.V j t) (j1+n) else 0) := by
    by_cases c : k+1 < n
    · rw [if_pos c, if_neg (by omega), add_zero]
      have e1 : j1+(k+1) = i+1 := by omega
      simp only [laR, aT, e1]
    · rw [if_neg c, if_pos (by omega), zero_add, show j1+n = i+1 by omega]
  have low : (((i-1 : ℕ):ℝ)+1) * pR s (i-1) t * ga (fun j => s.V j t) (i-1)
      = (if 0 < k then raR s j1 false (k-1) t * aT s j1 (k-1) t else 0)
        + (if k = 0 then (((j1-1 : ℕ):ℝ)+1) * pR s (j1-1) t * ga (fun j => s.V j t) (j1-1) else 0) := by
    rcases Nat.eq_zero_or_pos k with h' | h'
    · rw [if_neg (by omega), if_pos h', zero_add, show i-1 = j1-1 by omega]
    · rw [if_pos h', if_neg (by omega), add_zero]
      have e1 : j1+(k-1) = i-1 := by omega
      simp only [raR, aT, e1]
  have e : Tr M (fun j => ((j:ℝ) + 1) * pz (fun j => s.V j t) (fun j => s.W j t) j)
        (fun j => ((M:ℝ) - j) * qz (fun j => s.V j t) (fun j => s.W j t) j) (ga fun j => s.V j t) i
      = -((((i:ℝ)+1) * pR s i t) + ((M:ℝ) - i) * qR s i t) * ga (fun j => s.V j t) i
        + (((i-1 : ℕ):ℝ)+1) * pR s (i-1) t * ga (fun j => s.V j t) (i-1)
        + ((M:ℝ) - ((i+1 : ℕ):ℝ)) * qR s (i+1) t * ga (fun j => s.V j t) (i+1) := by
    unfold Tr
    rw [if_pos i0, if_pos iM]
    rfl
  rw [e, up, low]
  unfold Tr Fa
  simp only [rr, ll, own]
  ring

lemma grad_b (s : Sol M θ T) (j12 : 2 ≤ j1) (jn : j1 + n + 1 ≤ M) {t0 : ℝ} (t00 : 0 ≤ t0)
    (k : ℕ) (hk : k < n) (t : ℝ) (ht : t ∈ Icc t0 T) :
    HasDerivWithinAt (bT s j1 k)
      (Tr n (fun j => rbR s j1 true j t) (fun j => lbR s j1 true j t) (fun j => bT s j1 j t) k
        + Fb s j1 n k t + ((pR s (j1+k) t)^2 - (pR s (j1+k-1) t)^2)/2) (Icc t0 T) t := by
  set i := j1+k with hi
  set m := i-1 with hm
  have mM : m < M := by omega
  have mi : m+1 = i := by omega
  have d1 := (s.deriv_on t00 le_rfl (show m ≤ M by omega) ht).2
  have d2 := (s.deriv_on t00 le_rfl (show m+1 ≤ M by omega) ht).2
  have fe : bT s j1 k = fun u => s.W m u - s.W (m+1) u := by
    funext u; simp only [bT, ← hi, ← hm, gb]
  rw [fe]
  refine (d1.sub d2).congr_deriv ?_
  rw [b_eq M _ _ m mM, mi]
  change _ + ((pR s i t)^2 - (pR s m t)^2)/2 = _
  congr 1
  have m0' : 0 < m := by omega
  have own : bT s j1 k t = gb (fun j => s.W j t) m := by simp only [bT, ← hi, ← hm]
  have rr : rbR s j1 true k t = (i:ℝ) * pR s i t := rfl
  have ll : lbR s j1 true k t = ((M:ℝ) - i + 1) * qR s i t := rfl
  have c1 : ((m:ℝ)+1) = i := by exact_mod_cast mi
  have up : ((M:ℝ) - ((m+1 : ℕ):ℝ)) * qR s (m+1+1) t * gb (fun j => s.W j t) (m+1)
      = (if k+1 < n then lbR s j1 true (k+1) t * bT s j1 (k+1) t else 0)
        + (if k+1 = n then ((M:ℝ) - ((j1+n : ℕ):ℝ) + 1) * qR s (j1+n) t * gb (fun j => s.W j t) (j1+n-1) else 0) := by
    have e1 : ((M:ℝ) - ((m+1 : ℕ):ℝ)) = (M:ℝ) - ((i+1 : ℕ):ℝ) + 1 := by
      rw [mi]; push_cast; ring
    rw [e1, show m+1+1 = i+1 by omega]
    by_cases c : k+1 < n
    · rw [if_pos c, if_neg (by omega), add_zero]
      have e2 : j1+(k+1) = i+1 := by omega
      simp only [lbR, bT, e2, if_true, Nat.add_sub_cancel, mi]
    · rw [if_neg c, if_pos (by omega), zero_add, show j1+n = i+1 by omega, Nat.add_sub_cancel, mi]
  have low : (((m-1 : ℕ):ℝ)+1) * pR s (m-1+1) t * gb (fun j => s.W j t) (m-1)
      = (if 0 < k then rbR s j1 true (k-1) t * bT s j1 (k-1) t else 0)
        + (if k = 0 then ((j1-1 : ℕ):ℝ) * pR s (j1-1) t * gb (fun j => s.W j t) (j1-2) else 0) := by
    have c2 : (((m-1 : ℕ):ℝ)+1) = m := by exact_mod_cast (show m-1+1 = m by omega)
    rw [show m-1+1 = m by omega, c2]
    rcases Nat.eq_zero_or_pos k with h' | h'
    · rw [if_neg (by omega), if_pos h', zero_add, show m = j1-1 by omega,
        show j1-1-1 = j1-2 by omega]
    · rw [if_pos h', if_neg (by omega), add_zero]
      have e1 : j1+(k-1) = m := by omega
      simp only [rbR, bT, e1, if_true]
  have c3 : (M:ℝ) - m = (M:ℝ) - i + 1 := by rw [← c1]; ring
  have e : Tr M (fun j => ((j:ℝ) + 1) * pz (fun j => s.V j t) (fun j => s.W j t) (j+1))
        (fun j => ((M:ℝ) - j) * qz (fun j => s.V j t) (fun j => s.W j t) (j+1)) (gb fun j => s.W j t) m
      = -(((m:ℝ)+1) * pR s (m+1) t + ((M:ℝ) - m) * qR s (m+1) t) * gb (fun j => s.W j t) m
        + (((m-1 : ℕ):ℝ)+1) * pR s (m-1+1) t * gb (fun j => s.W j t) (m-1)
        + ((M:ℝ) - ((m+1 : ℕ):ℝ)) * qR s (m+1+1) t * gb (fun j => s.W j t) (m+1) := by
    unfold Tr
    rw [if_pos m0', if_pos (show m+1 < M by omega)]
    rfl
  rw [e, up, low, mi, c1, c3]
  unfold Tr Fb
  simp only [rr, ll, own]
  ring

/-! ### The barrier from both ends -/

noncomputable def Phi2 (C t0 : ℝ) (n : ℕ) (m t : ℝ) : ℝ :=
  10 * exp (C*(t-t0) - m) + 10 * exp (C*(t-t0) - ((n:ℝ)-1-m))

lemma Phi2_pos (C t0 : ℝ) (n : ℕ) (m t : ℝ) : 0 < Phi2 C t0 n m t := by unfold Phi2; positivity

lemma Phi2_nb (C t0 : ℝ) (n : ℕ) (m t : ℝ) :
    Phi2 C t0 n (m-1) t + Phi2 C t0 n (m+1) t = (exp 1 + exp (-1)) * Phi2 C t0 n m t := by
  have e : ∀ u v : ℝ, exp (u + v) = exp u * exp v := exp_add
  unfold Phi2
  rw [show C*(t-t0) - (m-1) = (C*(t-t0) - m) + 1 by ring,
    show C*(t-t0) - (m+1) = (C*(t-t0) - m) + (-1) by ring,
    show C*(t-t0) - ((n:ℝ)-1-(m-1)) = (C*(t-t0) - ((n:ℝ)-1-m)) + (-1) by ring,
    show C*(t-t0) - ((n:ℝ)-1-(m+1)) = (C*(t-t0) - ((n:ℝ)-1-m)) + 1 by ring]
  rw [e (C*(t-t0) - m) 1, e (C*(t-t0) - m) (-1), e (C*(t-t0) - ((n:ℝ)-1-m)) 1,
    e (C*(t-t0) - ((n:ℝ)-1-m)) (-1)]
  ring

lemma Phi2_big {C t0 t : ℝ} {n : ℕ} (hC : 0 ≤ C) (ht : t0 ≤ t) :
    4 ≤ Phi2 C t0 n (-1) t ∧ 4 ≤ Phi2 C t0 n n t := by
  have c : 0 ≤ C*(t-t0) := mul_nonneg hC (by linarith)
  constructor
  · unfold Phi2
    have : 1 ≤ exp (C*(t-t0) - (-1)) := one_le_exp (by linarith)
    have := exp_pos (C*(t-t0) - ((n:ℝ)-1-(-1)))
    linarith
  · unfold Phi2
    have : 1 ≤ exp (C*(t-t0) - ((n:ℝ)-1-n)) := one_le_exp (by linarith)
    have := exp_pos (C*(t-t0) - (n:ℝ))
    linarith

/-- the sources of the comparison solution -/
noncomputable def gT (n : ℕ) (Λ : ℝ) (As Al B : ℕ → ℝ → ℝ) (β : Bool) (k : ℕ) (t : ℝ) : ℝ :=
  if β then Λ * ((if 0 < k then As (k-1) t + Al (k-1) t else 0) + B k t)
      + Λ * (2 * B k t + (if 0 < k then B (k-1) t else 0) + (if k+1 < n then B (k+1) t else 0))
  else Λ * (As k t + Al k t + (if k+1 < n then B (k+1) t else 0))

/-- derivative of the error -/
noncomputable def erD (s : Sol M θ T) (j1 n : ℕ) (As Al B : ℕ → ℝ → ℝ) (β : Bool) (k : ℕ) (t : ℝ) : ℝ :=
  if β then
    Tr n (fun j => rbR s j1 true j t) (fun j => lbR s j1 true j t) (fun j => bT s j1 j t) k
      + Fb s j1 n k t + ((pR s (j1+k) t)^2 - (pR s (j1+k-1) t)^2)/2
      - Tr n (fun j => raR s j1 false j t) (fun j => laR s j1 false j t) (fun j => B j t) k
  else
    Tr n (fun j => raR s j1 false j t) (fun j => laR s j1 false j t) (fun j => aT s j1 j t) k
      + Fa s j1 n k t + ((qR s (j1+k) t)^2 - (qR s (j1+k+1) t)^2)/2
      - Tr n (fun j => raR s j1 false j t) (fun j => laR s j1 false j t) (fun j => As j t + Al j t) k

noncomputable def erT (s : Sol M θ T) (j1 : ℕ) (As Al B : ℕ → ℝ → ℝ) (β : Bool) (k : ℕ) (t : ℝ) : ℝ :=
  if β then bT s j1 k t - B k t else aT s j1 k t - (As k t + Al k t)

/-- the pointwise inequality of the barrier comparison -/
lemma step2 (s : Sol M θ T) (M8 : 8 ≤ M) (j12 : 2 ≤ j1) (jn : j1 + n + 1 ≤ M)
    {Λ t t0 : ℝ} (Λ0 : 0 ≤ Λ) (ht : t ∈ Icc t0 T) (tT : t ∈ Icc 0 T)
    (As Al B : ℕ → ℝ → ℝ) (w : Bool → ℕ → ℝ → ℝ)
    (pqΛ : ∀ i, j1 - 1 ≤ i → i ≤ j1 + n → pR s i t ≤ Λ ∧ qR s i t ≤ Λ)
    (rab : ∀ β : Bool, ∀ k < n, 0 ≤ raR s j1 β k t ∧ raR s j1 β k t ≤ M*Λ)
    (lab : ∀ β : Bool, ∀ k < n, 0 ≤ laR s j1 β k t ∧ laR s j1 β k t ≤ M*Λ)
    (rbb : ∀ β, ∀ k < n, 0 ≤ rbR s j1 β k t ∧ rbR s j1 β k t ≤ M*Λ)
    (lbb : ∀ β, ∀ k < n, 0 ≤ lbR s j1 β k t ∧ lbR s j1 β k t ≤ M*Λ)
    (As0 : ∀ k < n, 0 ≤ As k t) (Al0 : ∀ k < n, 0 ≤ Al k t) (B0 : ∀ k < n, 0 ≤ B k t)
    (sg β : Bool) (kk : ℕ) (hk : kk < n)
    (hpos : 0 < (if sg then 1 else -1) * erT s j1 As Al B β kk t - w β kk t - Phi2 (4*M*Λ) t0 n kk t) :
    (if sg then 1 else -1) * erD s j1 n As Al B β kk t
      - (Op n (fun β j => rbR s j1 β j t) (fun β j => lbR s j1 β j t) Λ (fun β j => w β j t) β kk
          + gT n Λ As Al B β kk t)
      - 4*M*Λ * Phi2 (4*M*Λ) t0 n kk t
    ≤ 3*M*Λ * ∑ z : Bool × Bool × Fin n,
      max ((if z.1 then (1:ℝ) else -1) * erT s j1 As Al B z.2.1 z.2.2.val t - w z.2.1 z.2.2.val t
        - Phi2 (4*M*Λ) t0 n z.2.2.val t) 0 := by
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ → ℝ, Φ = fun m => Phi2 (4*M*Λ) t0 n m t := ⟨_, rfl⟩
  obtain ⟨er, her⟩ : ∃ er : Bool → ℕ → ℝ, er = fun β k => erT s j1 As Al B β k t := ⟨_, rfl⟩
  have eΦ : ∀ m, Phi2 (4*M*Λ) t0 n m t = Φ m := fun m => by rw [hΦ]
  have eer : ∀ β k, erT s j1 As Al B β k t = er β k := fun β k => by rw [her]
  simp only [eΦ, eer] at hpos ⊢
  have p0 : ∀ i, 0 ≤ pR s i t := fun i => pos_nonneg _
  have q0 : ∀ i, 0 ≤ qR s i t := fun i => pos_nonneg _
  have Φ0 : ∀ m, 0 < Φ m := fun m => by rw [← eΦ]; exact Phi2_pos _ _ _ _ _
  have M0 : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have MΛ0 : 0 ≤ (M:ℝ)*Λ := mul_nonneg M0.le Λ0
  have Mr8 : (8:ℝ) ≤ M := by exact_mod_cast M8
  have b : ∀ j, |s.V j t| ≤ 2 ∧ |s.W j t| ≤ 2 := fun j => s.bound t tT j
  have gaa4 : ∀ i, |ga (fun j => s.V j t) i| ≤ 4 := fun i => by
    unfold ga
    exact (abs_sub _ _).trans (by linarith [(b (i+1)).1, (b i).1])
  have gbb4 : ∀ i, |gb (fun j => s.W j t) i| ≤ 4 := fun i => by
    unfold gb
    exact (abs_sub _ _).trans (by linarith [(b i).2, (b (i+1)).2])
  have big := Phi2_big (C := 4*M*Λ) (t0 := t0) (t := t) (n := n) (by positivity) ht.1
  have Φlo : 4 ≤ Φ (-1) := by rw [← eΦ]; exact big.1
  have Φhi : 4 ≤ Φ n := by rw [← eΦ]; exact big.2
  have Φlo' : kk = 0 → 4 ≤ Φ ((kk:ℝ)-1) := fun h' => by
    rw [h', Nat.cast_zero, zero_sub]; exact Φlo
  have Φhi' : kk+1 = n → 4 ≤ Φ ((kk:ℝ)+1) := fun h' => by
    have : (kk:ℝ)+1 = n := by exact_mod_cast h'
    rw [this]; exact Φhi
  set S := ∑ z : Bool × Bool × Fin n,
    max ((if z.1 then (1:ℝ) else -1) * er z.2.1 z.2.2.val - w z.2.1 z.2.2.val t - Φ z.2.2.val) 0 with hS
  have S0 : 0 ≤ S := sum_nonneg fun _ _ => le_max_right _ _
  set sign : ℝ := if sg then 1 else -1 with hsign
  have sg1 : sign = 1 ∨ sign = -1 := by rw [hsign]; split <;> simp
  have asg : |sign| = 1 := by rcases sg1 with h | h <;> simp [h]
  have both : ∀ β', ∀ j < n, |er β' j| ≤ w β' j t + Φ j + S := by
    intro β' j hj
    have one : ∀ c : Bool, (if c then (1:ℝ) else -1) * er β' j - w β' j t - Φ j ≤ S := fun c =>
      (le_max_left _ _).trans (single_le_sum
        (f := fun z : Bool × Bool × Fin n =>
          max ((if z.1 then (1:ℝ) else -1) * er z.2.1 z.2.2.val - w z.2.1 z.2.2.val t - Φ z.2.2.val) 0)
        (fun _ _ => le_max_right _ _) (Finset.mem_univ (c, β', (⟨j, hj⟩ : Fin n))))
    have a := one true
    have c := one false
    simp only [if_true, one_mul, Bool.false_eq_true, if_false, neg_one_mul] at a c
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have le_abs' : ∀ y : ℝ, sign * y ≤ |y| := fun y => by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, asg, one_mul]
  have nb : ∀ β', ∀ j < n, sign * er β' j - w β' j t ≤ Φ j + S := by
    intro β' j hj
    have := (le_abs' _).trans (both β' j hj)
    linarith
  have own : Φ kk < sign * er β kk - w β kk t := by linarith
  have Φk := Φ0 kk
  have pq := pqΛ (j1+kk) (by omega) (by omega)
  -- transport part with rates r, l for the row beta
  have trans_bound : ∀ (r l f : ℕ → ℝ) (F : ℝ), (∀ j < n, 0 ≤ r j ∧ r j ≤ M*Λ) →
      (∀ j < n, 0 ≤ l j ∧ l j ≤ M*Λ) →
      (∀ j < n, sign * f j - w β j t ≤ Φ j + S) → Φ kk < sign * f kk - w β kk t →
      sign * F ≤ (if kk = 0 then M*Λ * Φ ((kk:ℝ)-1) else 0) + (if kk+1 = n then M*Λ * Φ ((kk:ℝ)+1) else 0) →
      sign * (Tr n r l f kk + F) - Tr n r l (fun j => w β j t) kk
        ≤ M*Λ * (Φ ((kk:ℝ)-1) + S) + M*Λ * (Φ ((kk:ℝ)+1) + S) := by
    intro r l f F hr hl hf ho hF
    have a1 : -(r kk + l kk) * (sign * f kk - w β kk t) ≤ 0 := by
      have := mul_nonneg (add_nonneg (hr kk hk).1 (hl kk hk).1) (show 0 ≤ sign * f kk - w β kk t by linarith)
      linarith [neg_mul (r kk + l kk) (sign * f kk - w β kk t)]
    have a2 : (if 0 < kk then r (kk-1) * (sign * f (kk-1) - w β (kk-1) t) else 0)
        + (if kk = 0 then M*Λ * Φ ((kk:ℝ)-1) else 0) ≤ M*Λ * (Φ ((kk:ℝ)-1) + S) := by
      rcases Nat.eq_zero_or_pos kk with h' | h'
      · rw [if_neg (by omega), if_pos h', zero_add]
        exact mul_le_mul_of_nonneg_left (by linarith) MΛ0
      · rw [if_pos h', if_neg (by omega), add_zero]
        have hj : kk-1 < n := by omega
        have c : (((kk-1 : ℕ)) : ℝ) = (kk:ℝ)-1 := by
          rw [Nat.cast_sub h']; simp
        have := hf _ hj
        rw [c] at this
        exact (mul_le_mul_of_nonneg_left this (hr _ hj).1).trans
          (mul_le_mul_of_nonneg_right (hr _ hj).2 (add_nonneg (Φ0 _).le S0))
    have a3 : (if kk+1 < n then l (kk+1) * (sign * f (kk+1) - w β (kk+1) t) else 0)
        + (if kk+1 = n then M*Λ * Φ ((kk:ℝ)+1) else 0) ≤ M*Λ * (Φ ((kk:ℝ)+1) + S) := by
      by_cases h' : kk+1 < n
      · rw [if_pos h', if_neg (by omega), add_zero]
        have c : (((kk+1 : ℕ)) : ℝ) = (kk:ℝ)+1 := by push_cast; ring
        have := hf _ h'
        rw [c] at this
        exact (mul_le_mul_of_nonneg_left this (hl _ h').1).trans
          (mul_le_mul_of_nonneg_right (hl _ h').2 (add_nonneg (Φ0 _).le S0))
      · rw [if_neg h', if_pos (by omega), zero_add]
        exact mul_le_mul_of_nonneg_left (by linarith) MΛ0
    have e : sign * (Tr n r l f kk + F) - Tr n r l (fun j => w β j t) kk
        = -(r kk + l kk) * (sign * f kk - w β kk t)
          + (if 0 < kk then r (kk-1) * (sign * f (kk-1) - w β (kk-1) t) else 0)
          + (if kk+1 < n then l (kk+1) * (sign * f (kk+1) - w β (kk+1) t) else 0) + sign * F := by
      unfold Tr
      split_ifs <;> ring
    rw [e]; linarith
  have core : ∀ X : ℝ, X ≤ Φ ((kk:ℝ)-1) + Φ ((kk:ℝ)+1) + Φ kk →
      M*Λ * (Φ ((kk:ℝ)-1) + S) + M*Λ * (Φ ((kk:ℝ)+1) + S) + Λ * (X + 2*S) - 4*M*Λ * Φ kk ≤ 3*M*Λ*S := by
    intro X hX
    have nbΦ : Φ ((kk:ℝ)-1) + Φ ((kk:ℝ)+1) = (exp 1 + exp (-1)) * Φ kk := by
      simp only [← eΦ]; exact Phi2_nb _ _ _ _ _
    have e2 : exp 1 ≤ 2.72 := by have := exp_one_lt_d9; norm_num at this ⊢; linarith
    have e3 : exp (-1) ≤ 0.371 := by
      have := exp_neg_one_lt_d9; norm_num at this ⊢; linarith
    have s1 : (exp 1 + exp (-1)) * Φ kk ≤ 3.1 * Φ kk :=
      mul_le_mul_of_nonneg_right (by linarith) Φk.le
    have X4 : X ≤ 4.1 * Φ kk := by linarith
    have a := mul_le_mul_of_nonneg_left (show Φ ((kk:ℝ)-1) + Φ ((kk:ℝ)+1) ≤ 3.1 * Φ kk by linarith) M0.le
    have d' : 8 * Φ kk ≤ M * Φ kk := mul_le_mul_of_nonneg_right Mr8 Φk.le
    have f' : 8 * S ≤ M * S := mul_le_mul_of_nonneg_right Mr8 S0
    have key : M * (Φ ((kk:ℝ)-1) + S) + M * (Φ ((kk:ℝ)+1) + S) + (X + 2*S) - 4*M*Φ kk ≤ 3*M*S := by
      have := mul_nonneg M0.le Φk.le
      linarith
    have := mul_le_mul_of_nonneg_left key Λ0
    linarith
  have alsize : ∀ j < n, |aT s j1 j t| ≤ w false j t + Φ j + S + (As j t + Al j t) := by
    intro j hj
    have a := both false j hj
    have e : aT s j1 j t = er false j + (As j t + Al j t) := by rw [← eer]; simp [erT]
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (add_nonneg (As0 j hj) (Al0 j hj))]
    linarith
  have besize : ∀ j < n, |bT s j1 j t| ≤ w true j t + Φ j + S + B j t := by
    intro j hj
    have a := both true j hj
    have e : bT s j1 j t = er true j + B j t := by rw [← eer]; simp [erT]
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (B0 j hj)]
    linarith
  have TrL := Tr_lin n
  cases β
  · -- the a row
    have tb := trans_bound (fun j => raR s j1 false j t) (fun j => laR s j1 false j t) (fun j => er false j)
      (Fa s j1 n kk t) (fun j hj => rab false j hj) (fun j hj => lab false j hj)
      (fun j hj => nb false j hj) own (by
        unfold Fa
        rw [mul_add]
        refine add_le_add ?_ ?_
        · split_ifs with h'
          · refine (le_abs' _).trans ?_
            have c : (((j1-1 : ℕ):ℝ)+1) ≤ M := by exact_mod_cast (show j1-1+1 ≤ M by omega)
            have pj := (pqΛ (j1-1) le_rfl (by omega)).1
            rw [abs_mul, abs_of_nonneg (mul_nonneg (by positivity) (p0 _))]
            exact mul_le_mul (mul_le_mul c pj (p0 _) M0.le) ((gaa4 _).trans (Φlo' h')) (abs_nonneg _) MΛ0
          · rw [mul_zero]
        · split_ifs with h'
          · refine (le_abs' _).trans ?_
            have c0 : ((j1+n : ℕ):ℝ) ≤ M := by exact_mod_cast (show j1+n ≤ M by omega)
            have c : (M:ℝ) - ((j1+n : ℕ):ℝ) ≤ M := by
              have := Nat.cast_nonneg (α := ℝ) (j1+n); linarith
            have qj := (pqΛ (j1+n) (by omega) le_rfl).2
            rw [abs_mul, abs_of_nonneg (mul_nonneg (by linarith) (q0 _))]
            exact mul_le_mul (mul_le_mul c qj (q0 _) M0.le) ((gaa4 _).trans (Φhi' h')) (abs_nonneg _) MΛ0
          · rw [mul_zero])
    have lin : Tr n (fun j => raR s j1 false j t) (fun j => laR s j1 false j t) (fun j => aT s j1 j t) kk
        - Tr n (fun j => raR s j1 false j t) (fun j => laR s j1 false j t) (fun j => As j t + Al j t) kk
        = Tr n (fun j => raR s j1 false j t) (fun j => laR s j1 false j t) (fun j => er false j) kk := by
      have e : (fun j => er false j) = fun j => 1 * aT s j1 j t + (-1) * (As j t + Al j t) + 0 * (0:ℝ) := by
        funext j; simp only [← eer, erT, Bool.false_eq_true, if_false]; ring
      rw [e, TrL _ _ (fun j => aT s j1 j t) (fun j => As j t + Al j t) (fun _ => 0)]; ring
    set cpl := ((qR s (j1+kk) t)^2 - (qR s (j1+kk+1) t)^2)/2 with hcpl
    set X := (if kk+1 < n then w true (kk+1) t + Φ ((kk:ℝ)+1) + S + B (kk+1) t else Φ ((kk:ℝ)+1)) with hX
    have cplb : sign * cpl ≤ Λ * (w false kk t + Φ kk + S + (As kk t + Al kk t) + X) := by
      refine (le_abs' _).trans ?_
      have qq1 := (pqΛ (j1+kk+1) (by omega) (by omega)).2
      have dq : |qR s (j1+kk) t - qR s (j1+kk+1) t| ≤ |aT s j1 kk t| + |gb (fun j => s.W j t) (j1+kk)| := by
        have a : aT s j1 kk t = ga (fun j => s.V j t) (j1+kk) := rfl
        rw [a]
        unfold qR qz
        refine (abs_pos_sub _ _).trans ?_
        have e : s.V (j1+kk) t - s.W (j1+kk) t - (s.V (j1+kk+1) t - s.W (j1+kk+1) t)
            = gb (fun j => s.W j t) (j1+kk) * (-1) - ga (fun j => s.V j t) (j1+kk) * (-1) * (-1) := by
          unfold ga gb; ring
        rw [e]
        refine (abs_sub _ _).trans (le_of_eq ?_)
        simp only [abs_mul, abs_neg, abs_one, mul_one]; ring
      have gbX : |gb (fun j => s.W j t) (j1+kk)| ≤ X := by
        rw [hX]
        split_ifs with h'
        · have a := besize (kk+1) h'
          have c : (((kk+1 : ℕ)) : ℝ) = (kk:ℝ)+1 := by push_cast; ring
          have e : bT s j1 (kk+1) t = gb (fun j => s.W j t) (j1+kk) := by
            unfold bT; rw [show j1+(kk+1)-1 = j1+kk by omega]
          rw [e, c] at a
          exact a
        · exact (gbb4 _).trans (Φhi' (by omega))
      have fac : |cpl| ≤ Λ * |qR s (j1+kk) t - qR s (j1+kk+1) t| := by
        have e : cpl = ((qR s (j1+kk) t + qR s (j1+kk+1) t)/2) * (qR s (j1+kk) t - qR s (j1+kk+1) t) := by
          rw [hcpl]; ring
        have a := q0 (j1+kk)
        have b := q0 (j1+kk+1)
        rw [e, abs_mul, abs_of_nonneg (by linarith : 0 ≤ (qR s (j1+kk) t + qR s (j1+kk+1) t)/2)]
        exact mul_le_mul_of_nonneg_right (by linarith [pq.2]) (abs_nonneg _)
      refine fac.trans (mul_le_mul_of_nonneg_left (dq.trans ?_) Λ0)
      have := alsize kk hk
      linarith
    have Op_eq : Op n (fun β j => rbR s j1 β j t) (fun β j => lbR s j1 β j t) Λ (fun β j => w β j t) false kk
          + gT n Λ As Al B false kk t
        = Tr n (fun j => raR s j1 false j t) (fun j => laR s j1 false j t) (fun j => w false j t) kk
          + Λ * (w false kk t + (if kk+1 < n then w true (kk+1) t else 0))
          + Λ * (As kk t + Al kk t + (if kk+1 < n then B (kk+1) t else 0)) := by
      unfold Op cp gT
      simp only [Bool.false_eq_true, if_false]
      try rfl
    have total : sign * erD s j1 n As Al B false kk t
        = sign * (Tr n (fun j => raR s j1 false j t) (fun j => laR s j1 false j t) (fun j => er false j) kk
              + Fa s j1 n kk t) + sign * cpl := by
      rw [← lin]; unfold erD; simp only [Bool.false_eq_true, if_false]; rw [hcpl]; ring
    rw [total, Op_eq]
    have split2 : Λ * (w false kk t + Φ kk + S + (As kk t + Al kk t) + X)
        = Λ * (w false kk t + (if kk+1 < n then w true (kk+1) t else 0))
          + Λ * (As kk t + Al kk t + (if kk+1 < n then B (kk+1) t else 0))
          + Λ * (Φ kk + Φ ((kk:ℝ)+1) + (if kk+1 < n then 2*S else S)) := by
      rw [hX]; split_ifs <;> ring
    have le2 : Λ * (Φ kk + Φ ((kk:ℝ)+1) + (if kk+1 < n then 2*S else S))
        ≤ Λ * ((Φ kk + Φ ((kk:ℝ)+1)) + 2*S) :=
      mul_le_mul_of_nonneg_left (by split_ifs <;> linarith) Λ0
    have c := core (Φ kk + Φ ((kk:ℝ)+1)) (by have := Φ0 ((kk:ℝ)-1); linarith)
    linarith
  · -- the b row
    have tb := trans_bound (fun j => rbR s j1 true j t) (fun j => lbR s j1 true j t) (fun j => er true j)
      (Fb s j1 n kk t) (fun j hj => rbb true j hj) (fun j hj => lbb true j hj)
      (fun j hj => nb true j hj) own (by
        unfold Fb
        rw [mul_add]
        refine add_le_add ?_ ?_
        · split_ifs with h'
          · refine (le_abs' _).trans ?_
            have c : ((j1-1 : ℕ):ℝ) ≤ M := by exact_mod_cast (show j1-1 ≤ M by omega)
            have pj := (pqΛ (j1-1) le_rfl (by omega)).1
            rw [abs_mul, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (p0 _))]
            exact mul_le_mul (mul_le_mul c pj (p0 _) M0.le) ((gbb4 _).trans (Φlo' h')) (abs_nonneg _) MΛ0
          · rw [mul_zero]
        · split_ifs with h'
          · refine (le_abs' _).trans ?_
            have c0 : ((j1+n : ℕ):ℝ) ≤ M := by exact_mod_cast (show j1+n ≤ M by omega)
            have c1 : (1:ℝ) ≤ ((j1+n : ℕ):ℝ) := by exact_mod_cast (show 1 ≤ j1+n by omega)
            have c : (M:ℝ) - ((j1+n : ℕ):ℝ) + 1 ≤ M := by linarith
            have qj := (pqΛ (j1+n) (by omega) le_rfl).2
            rw [abs_mul, abs_of_nonneg (mul_nonneg (by linarith) (q0 _))]
            exact mul_le_mul (mul_le_mul c qj (q0 _) M0.le) ((gbb4 _).trans (Φhi' h')) (abs_nonneg _) MΛ0
          · rw [mul_zero])
    set ratediff := Tr n (fun j => rbR s j1 true j t) (fun j => lbR s j1 true j t) (fun j => B j t) kk
        - Tr n (fun j => raR s j1 false j t) (fun j => laR s j1 false j t) (fun j => B j t) kk with hrd
    have lin : Tr n (fun j => rbR s j1 true j t) (fun j => lbR s j1 true j t) (fun j => bT s j1 j t) kk
        = Tr n (fun j => rbR s j1 true j t) (fun j => lbR s j1 true j t) (fun j => er true j) kk
          + Tr n (fun j => rbR s j1 true j t) (fun j => lbR s j1 true j t) (fun j => B j t) kk := by
      have e : (fun j => bT s j1 j t) = fun j => 1 * er true j + 1 * B j t + 0 * (0:ℝ) := by
        funext j; simp only [← eer, erT, if_true]; ring
      rw [e, TrL _ _ (fun j => er true j) (fun j => B j t) (fun _ => 0)]; ring
    have rdb : sign * ratediff ≤ Λ * (2 * B kk t + (if 0 < kk then B (kk-1) t else 0)
        + (if kk+1 < n then B (kk+1) t else 0)) := by
      refine (le_abs' _).trans ?_
      have Bk := B0 kk hk
      have e : ratediff = (pR s (j1+kk) t - qR s (j1+kk) t) * B kk t
          + (if 0 < kk then -(pR s (j1+kk-1) t) * B (kk-1) t else 0)
          + (if kk+1 < n then qR s (j1+kk+1) t * B (kk+1) t else 0) := by
        rw [hrd]
        unfold Tr
        beta_reduce
        have r1 : rbR s j1 true kk t = ((j1+kk : ℕ):ℝ) * pR s (j1+kk) t := rfl
        have l1 : lbR s j1 true kk t = ((M:ℝ) - ((j1+kk : ℕ):ℝ) + 1) * qR s (j1+kk) t := rfl
        have r2 : raR s j1 false kk t = (((j1+kk : ℕ):ℝ) + 1) * pR s (j1+kk) t := rfl
        have l2 : laR s j1 false kk t = ((M:ℝ) - ((j1+kk : ℕ):ℝ)) * qR s (j1+kk) t := rfl
        have mid : (if 0 < kk then rbR s j1 true (kk-1) t * B (kk-1) t else 0)
            - (if 0 < kk then raR s j1 false (kk-1) t * B (kk-1) t else 0)
            = (if 0 < kk then -(pR s (j1+kk-1) t) * B (kk-1) t else 0) := by
          split_ifs with h'
          · have c : j1+(kk-1) = j1+kk-1 := by omega
            have r3 : rbR s j1 true (kk-1) t = ((j1+kk-1 : ℕ):ℝ) * pR s (j1+kk-1) t := by
              simp only [rbR, if_true, c]
            have r4 : raR s j1 false (kk-1) t = (((j1+kk-1 : ℕ):ℝ)+1) * pR s (j1+kk-1) t := by
              simp only [raR, c]
            rw [r3, r4]; ring
          · ring
        have top : (if kk+1 < n then lbR s j1 true (kk+1) t * B (kk+1) t else 0)
            - (if kk+1 < n then laR s j1 false (kk+1) t * B (kk+1) t else 0)
            = (if kk+1 < n then qR s (j1+kk+1) t * B (kk+1) t else 0) := by
          split_ifs with h'
          · have c : j1+(kk+1) = j1+kk+1 := by omega
            have l3 : lbR s j1 true (kk+1) t = ((M:ℝ) - ((j1+kk+1 : ℕ):ℝ) + 1) * qR s (j1+kk+1) t := by
              simp only [lbR, if_true, c]
            have l4 : laR s j1 false (kk+1) t = ((M:ℝ) - ((j1+kk+1 : ℕ):ℝ)) * qR s (j1+kk+1) t := by
              simp only [laR, c]
            rw [l3, l4]; ring
          · ring
        rw [r1, l1, r2, l2]
        linear_combination mid + top
      rw [e, mul_add, mul_add]
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
      · have a := p0 (j1+kk)
        have b := q0 (j1+kk)
        have c : |pR s (j1+kk) t - qR s (j1+kk) t| ≤ 2*Λ :=
          (abs_sub _ _).trans (by rw [abs_of_nonneg a, abs_of_nonneg b]; linarith [pq.1, pq.2])
        rw [abs_mul, abs_of_nonneg Bk]
        exact (mul_le_mul_of_nonneg_right c Bk).trans (le_of_eq (by ring))
      · split_ifs with h'
        · have pj := (pqΛ (j1+kk-1) (by omega) (by omega)).1
          have Bj := B0 (kk-1) (by omega)
          rw [abs_mul, abs_neg, abs_of_nonneg (p0 _), abs_of_nonneg Bj]
          exact mul_le_mul_of_nonneg_right pj Bj
        · rw [abs_zero, mul_zero]
      · split_ifs with h'
        · have qj := (pqΛ (j1+kk+1) (by omega) (by omega)).2
          have Bj := B0 (kk+1) h'
          rw [abs_mul, abs_of_nonneg (q0 _), abs_of_nonneg Bj]
          exact mul_le_mul_of_nonneg_right qj Bj
        · rw [abs_zero, mul_zero]
    set cpl := ((pR s (j1+kk) t)^2 - (pR s (j1+kk-1) t)^2)/2 with hcpl
    set Y := (if 0 < kk then w false (kk-1) t + Φ ((kk:ℝ)-1) + S + (As (kk-1) t + Al (kk-1) t)
      else Φ ((kk:ℝ)-1)) with hY
    have cplb : sign * cpl ≤ Λ * (Y + (w true kk t + Φ kk + S + B kk t)) := by
      refine (le_abs' _).trans ?_
      have pj := (pqΛ (j1+kk-1) (by omega) (by omega)).1
      have fac : |cpl| ≤ Λ * |pR s (j1+kk) t - pR s (j1+kk-1) t| := by
        have e : cpl = ((pR s (j1+kk) t + pR s (j1+kk-1) t)/2) * (pR s (j1+kk) t - pR s (j1+kk-1) t) := by
          rw [hcpl]; ring
        have a := p0 (j1+kk)
        have b := p0 (j1+kk-1)
        rw [e, abs_mul, abs_of_nonneg (by linarith : 0 ≤ (pR s (j1+kk) t + pR s (j1+kk-1) t)/2)]
        exact mul_le_mul_of_nonneg_right (by linarith [pq.1]) (abs_nonneg _)
      have dp : |pR s (j1+kk) t - pR s (j1+kk-1) t| ≤ |bT s j1 kk t| + |ga (fun j => s.V j t) (j1+kk-1)| := by
        have b : bT s j1 kk t = gb (fun j => s.W j t) (j1+kk-1) := rfl
        rw [b]
        unfold pR pz
        refine (abs_pos_sub _ _).trans ?_
        have e : s.W (j1+kk) t - s.V (j1+kk) t - (s.W (j1+kk-1) t - s.V (j1+kk-1) t)
            = gb (fun j => s.W j t) (j1+kk-1) * (-1) + ga (fun j => s.V j t) (j1+kk-1) * (-1) := by
          unfold ga gb
          rw [show j1+kk-1+1 = j1+kk by omega]; ring
        rw [e]
        refine (abs_add_le _ _).trans (le_of_eq ?_)
        simp only [abs_mul, abs_neg, abs_one, mul_one]
      refine fac.trans (mul_le_mul_of_nonneg_left (dp.trans ?_) Λ0)
      have a := besize kk hk
      have gaY : |ga (fun j => s.V j t) (j1+kk-1)| ≤ Y := by
        rw [hY]
        split_ifs with h'
        · have hj : kk-1 < n := by omega
          have c : (((kk-1 : ℕ)) : ℝ) = (kk:ℝ)-1 := by rw [Nat.cast_sub h']; simp
          have a := alsize (kk-1) hj
          rw [c] at a
          have e : aT s j1 (kk-1) t = ga (fun j => s.V j t) (j1+kk-1) := by
            unfold aT; rw [show j1+(kk-1) = j1+kk-1 by omega]
          rw [e] at a
          exact a
        · exact (gaa4 _).trans (Φlo' (by omega))
      linarith
    have Op_eq : Op n (fun β j => rbR s j1 β j t) (fun β j => lbR s j1 β j t) Λ (fun β j => w β j t) true kk
          + gT n Λ As Al B true kk t
        = Tr n (fun j => rbR s j1 true j t) (fun j => lbR s j1 true j t) (fun j => w true j t) kk
          + Λ * ((if 0 < kk then w false (kk-1) t else 0) + w true kk t)
          + Λ * ((if 0 < kk then As (kk-1) t + Al (kk-1) t else 0) + B kk t)
          + Λ * (2 * B kk t + (if 0 < kk then B (kk-1) t else 0) + (if kk+1 < n then B (kk+1) t else 0)) := by
      unfold Op cp gT
      simp only [if_true]
      ring
    have total : sign * erD s j1 n As Al B true kk t
        = sign * (Tr n (fun j => rbR s j1 true j t) (fun j => lbR s j1 true j t) (fun j => er true j) kk
            + Fb s j1 n kk t) + sign * cpl + sign * ratediff := by
      unfold erD; simp only [if_true]; rw [lin, hrd, hcpl]; ring
    rw [total, Op_eq]
    have split2 : Λ * (Y + (w true kk t + Φ kk + S + B kk t))
        = Λ * ((if 0 < kk then w false (kk-1) t else 0) + w true kk t)
          + Λ * ((if 0 < kk then As (kk-1) t + Al (kk-1) t else 0) + B kk t)
          + Λ * (Φ ((kk:ℝ)-1) + Φ kk + (if 0 < kk then 2*S else S)) := by
      rw [hY]; split_ifs <;> ring
    have le2 : Λ * (Φ ((kk:ℝ)-1) + Φ kk + (if 0 < kk then 2*S else S))
        ≤ Λ * ((Φ ((kk:ℝ)-1) + Φ kk) + 2*S) :=
      mul_le_mul_of_nonneg_left (by split_ifs <;> linarith) Λ0
    have c := core (Φ ((kk:ℝ)-1) + Φ kk) (by have := Φ0 ((kk:ℝ)+1); linarith)
    linarith

end Lin.Tilt

/-! ### Part 6 -/
set_option linter.all false
set_option maxHeartbeats 1000000

namespace Lin.Tilt

open Set Real Finset Filter
open scoped Topology

variable {θ h t T : ℝ} {M j1 n : ℕ}

/-! ## R3: the comparison solution and the barrier -/

lemma rb_bounds (s : Sol M θ T) (j12 : 2 ≤ j1) (jn : j1 + n + 1 ≤ M) {Λ t : ℝ} (Λ0 : 0 ≤ Λ)
    (pqΛ : ∀ i, j1 - 1 ≤ i → i ≤ j1 + n → pR s i t ≤ Λ ∧ qR s i t ≤ Λ) :
    (∀ β, ∀ k < n, 0 ≤ raR s j1 β k t ∧ raR s j1 β k t ≤ M*Λ)
    ∧ (∀ β, ∀ k < n, 0 ≤ laR s j1 β k t ∧ laR s j1 β k t ≤ M*Λ)
    ∧ (∀ β, ∀ k < n, 0 ≤ rbR s j1 β k t ∧ rbR s j1 β k t ≤ M*Λ)
    ∧ (∀ β, ∀ k < n, 0 ≤ lbR s j1 β k t ∧ lbR s j1 β k t ≤ M*Λ) := by
  have p0 : ∀ i, 0 ≤ pR s i t := fun i => pos_nonneg _
  have q0 : ∀ i, 0 ≤ qR s i t := fun i => pos_nonneg _
  have M0 : (0:ℝ) ≤ M := Nat.cast_nonneg _
  have c : ∀ k < n, ((j1+k : ℕ):ℝ) + 1 ≤ M ∧ (1:ℝ) ≤ ((j1+k : ℕ):ℝ) := fun k hk =>
    ⟨by exact_mod_cast (show j1+k+1 ≤ M by omega), by exact_mod_cast (show 1 ≤ j1+k by omega)⟩
  have pq : ∀ k < n, pR s (j1+k) t ≤ Λ ∧ qR s (j1+k) t ≤ Λ := fun k hk =>
    pqΛ _ (by omega) (by omega)
  have ra : ∀ β, ∀ k < n, 0 ≤ raR s j1 β k t ∧ raR s j1 β k t ≤ M*Λ := by
    intro β k hk
    exact ⟨mul_nonneg (by positivity) (p0 _), mul_le_mul (c k hk).1 (pq k hk).1 (p0 _) M0⟩
  have la : ∀ β, ∀ k < n, 0 ≤ laR s j1 β k t ∧ laR s j1 β k t ≤ M*Λ := by
    intro β k hk
    have a := c k hk
    exact ⟨mul_nonneg (by linarith) (q0 _), mul_le_mul (by linarith) (pq k hk).2 (q0 _) M0⟩
  refine ⟨ra, la, fun β k hk => ?_, fun β k hk => ?_⟩
  · cases β
    · exact ra false k hk
    have a := c k hk
    change 0 ≤ ((j1+k : ℕ):ℝ) * pR s (j1+k) t ∧ ((j1+k : ℕ):ℝ) * pR s (j1+k) t ≤ M*Λ
    exact ⟨mul_nonneg (Nat.cast_nonneg _) (p0 _), mul_le_mul (by linarith) (pq k hk).1 (p0 _) M0⟩
  · cases β
    · exact la false k hk
    have a := c k hk
    change 0 ≤ ((M:ℝ) - ((j1+k : ℕ):ℝ) + 1) * qR s (j1+k) t
      ∧ ((M:ℝ) - ((j1+k : ℕ):ℝ) + 1) * qR s (j1+k) t ≤ M*Λ
    exact ⟨mul_nonneg (by linarith) (q0 _), mul_le_mul (by linarith) (pq k hk).2 (q0 _) M0⟩

lemma rb_cont (s : Sol M θ T) (jn : j1 + n + 1 ≤ M) {t0 : ℝ} (t00 : 0 ≤ t0) :
    (∀ β k, k < n → ContinuousOn (raR s j1 β k) (Icc t0 T))
    ∧ (∀ β k, k < n → ContinuousOn (laR s j1 β k) (Icc t0 T))
    ∧ (∀ β k, k < n → ContinuousOn (rbR s j1 β k) (Icc t0 T))
    ∧ (∀ β k, k < n → ContinuousOn (lbR s j1 β k) (Icc t0 T)) := by
  have pc : ∀ i ≤ M, ContinuousOn (pR s i) (Icc t0 T) ∧ ContinuousOn (qR s i) (Icc t0 T) := by
    intro i hi
    have cv : ContinuousOn (s.V i) (Icc t0 T) := fun t ht =>
      (s.deriv_on t00 le_rfl hi ht).1.continuousWithinAt
    have cw : ContinuousOn (s.W i) (Icc t0 T) := fun t ht =>
      (s.deriv_on t00 le_rfl hi ht).2.continuousWithinAt
    have mx : Continuous (fun y : ℝ => max y 0) := continuous_id.max continuous_const
    exact ⟨mx.comp_continuousOn (cw.sub cv), mx.comp_continuousOn (cv.sub cw)⟩
  have ra : ∀ β k, k < n → ContinuousOn (raR s j1 β k) (Icc t0 T) := fun β k hk =>
    continuousOn_const.mul (pc _ (by omega)).1
  have la : ∀ β k, k < n → ContinuousOn (laR s j1 β k) (Icc t0 T) := fun β k hk =>
    continuousOn_const.mul (pc _ (by omega)).2
  refine ⟨ra, la, fun β k hk => ?_, fun β k hk => ?_⟩
  · cases β
    · exact ra false k hk
    · exact continuousOn_const.mul (pc _ (by omega)).1
  · cases β
    · exact la false k hk
    · exact continuousOn_const.mul (pc _ (by omega)).2

lemma sum_up (n : ℕ) (f : ℕ → ℝ) (f0 : ∀ k < n, 0 ≤ f k) :
    ∑ k ∈ range n, (if k+1 < n then f (k+1) else 0) ≤ ∑ k ∈ range n, f k := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  obtain ⟨m, hm⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
  rw [hm] at f0 ⊢
  rw [sum_range_succ, if_neg (lt_irrefl _), add_zero, sum_range_succ' f]
  have : ∑ k ∈ range m, (if k+1 < m+1 then f (k+1) else 0) = ∑ k ∈ range m, f (k+1) := by
    refine sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [if_pos (by omega)]
  rw [this]; linarith [f0 0 (by omega)]

lemma sum_down (n : ℕ) (f : ℕ → ℝ) (f0 : ∀ k < n, 0 ≤ f k) :
    ∑ k ∈ range n, (if 0 < k then f (k-1) else 0) ≤ ∑ k ∈ range n, f k := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  obtain ⟨m, hm⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
  rw [hm] at f0 ⊢
  rw [sum_range_succ' (fun k => if 0 < k then f (k-1) else 0), sum_range_succ f]
  simp only [Nat.succ_pos', if_true, Nat.add_sub_cancel, lt_irrefl, if_false, add_zero]
  linarith [f0 m (by omega)]

/-- the comparison solution w and its size -/
lemma w_two (s : Sol M θ T) (j12 : 2 ≤ j1) (jn : j1 + n + 1 ≤ M) {Λ t0 SAb SBb E0 : ℝ}
    (Λ0 : 0 ≤ Λ) (t00 : 0 ≤ t0) (t0T : t0 ≤ T) (small : 2*Λ*(T-t0) ≤ 1/2)
    (pqΛ : ∀ t ∈ Icc t0 T, ∀ i, j1 - 1 ≤ i → i ≤ j1 + n → pR s i t ≤ Λ ∧ qR s i t ≤ Λ)
    (As Al B : ℕ → ℝ → ℝ)
    (cAs : ∀ k < n, ContinuousOn (As k) (Icc t0 T))
    (cAl : ∀ k < n, ContinuousOn (Al k) (Icc t0 T))
    (cB : ∀ k < n, ContinuousOn (B k) (Icc t0 T))
    (As0 : ∀ k < n, ∀ t ∈ Icc t0 T, 0 ≤ As k t) (Al0 : ∀ k < n, ∀ t ∈ Icc t0 T, 0 ≤ Al k t)
    (B0 : ∀ k < n, ∀ t ∈ Icc t0 T, 0 ≤ B k t)
    (SA : ∀ t ∈ Icc t0 T, ∑ k ∈ range n, (As k t + Al k t) ≤ SAb)
    (SB : ∀ t ∈ Icc t0 T, ∑ k ∈ range n, B k t ≤ SBb)
    (ea0 : Bool → ℕ → ℝ) (ea00 : ∀ β k, 0 ≤ ea0 β k)
    (ea0sum : ∑ β, ∑ k ∈ range n, |ea0 β k| ≤ E0) :
    ∃ w : Bool → ℕ → ℝ → ℝ,
      (∀ β, ∀ k < n, w β k t0 = ea0 β k)
      ∧ (∀ β, ∀ k < n, ∀ t ∈ Icc t0 T, HasDerivWithinAt (w β k)
        (Op n (fun β j => rbR s j1 β j t) (fun β j => lbR s j1 β j t) Λ (fun β j => w β j t) β k
          + gT n Λ As Al B β k t) (Icc t0 T) t)
      ∧ (∀ β, ∀ k < n, ∀ t ∈ Icc t0 T, 0 ≤ w β k t)
      ∧ (∀ t ∈ Icc t0 T, ∑ β, ∑ k ∈ range n, |w β k t|
          ≤ 2*(E0 + Λ*(2*SAb + 6*SBb)*(T-t0))) := by
  have inT : ∀ t ∈ Icc t0 T, t ∈ Icc 0 T := fun t ht => ⟨t00.trans ht.1, ht.2⟩
  have M0 : (0:ℝ) ≤ M := Nat.cast_nonneg _
  have MΛ0 : 0 ≤ (M:ℝ)*Λ := mul_nonneg M0 Λ0
  have rbb := fun t ht => (rb_bounds s j12 jn Λ0 (pqΛ t ht)).2.2.1
  have lbb := fun t ht => (rb_bounds s j12 jn Λ0 (pqΛ t ht)).2.2.2
  have rc := rb_cont s jn t00
  have gc : ∀ β k, k < n → ContinuousOn (gT n Λ As Al B β k) (Icc t0 T) := by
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
  have g0 : ∀ t ∈ Icc t0 T, ∀ β, ∀ k < n, 0 ≤ gT n Λ As Al B β k t := by
    intro t ht β k hk
    have a1 : 0 ≤ (if 0 < k then As (k-1) t + Al (k-1) t else 0) := by
      split_ifs
      · exact add_nonneg (As0 _ (by omega) t ht) (Al0 _ (by omega) t ht)
      · exact le_rfl
    have a2 : 0 ≤ (if 0 < k then B (k-1) t else 0) := by
      split_ifs
      · exact B0 _ (by omega) t ht
      · exact le_rfl
    have a3 : 0 ≤ (if k+1 < n then B (k+1) t else 0) := by
      split_ifs with h
      · exact B0 _ h t ht
      · exact le_rfl
    have b := B0 k hk t ht
    have c := add_nonneg (As0 k hk t ht) (Al0 k hk t ht)
    cases β
    · exact mul_nonneg Λ0 (add_nonneg c a3)
    · exact add_nonneg (mul_nonneg Λ0 (add_nonneg a1 b))
        (mul_nonneg Λ0 (add_nonneg (add_nonneg (by linarith) a2) a3))
  obtain ⟨w, wi, wd'⟩ := trx_exists n (rbR s j1) (lbR s j1) (gT n Λ As Al B) Λ ea0 t0T rc.2.2.1 rc.2.2.2 gc
  have w0 : ∀ β, ∀ k < n, ∀ t ∈ Icc t0 T, 0 ≤ w β k t := by
    have := trx_sub n (rbR s j1) (lbR s j1) (fun β k t => -w β k t)
      (fun β k t => -(Op n (fun β j => rbR s j1 β j t) (fun β j => lbR s j1 β j t) Λ (fun β j => w β j t) β k
        + gT n Λ As Al B β k t))
      Λ (M*Λ) Λ0 MΛ0 (a := t0) (b := T) rbb lbb
      (fun β k hk t ht => (wd' β k hk t ht).neg)
      (fun β k hk => by
        rw [wi β k hk]; exact neg_nonpos.2 (ea00 β k))
      (fun t ht β k hk _ => by
        have e : Op n (fun β j => rbR s j1 β j t) (fun β j => lbR s j1 β j t) Λ (fun β j => -w β j t) β k
            = -(Op n (fun β j => rbR s j1 β j t) (fun β j => lbR s j1 β j t) Λ (fun β j => w β j t) β k) := by
          unfold Op Tr cp
          split_ifs <;> ring
        rw [e]; linarith [g0 t ht β k hk])
    intro β k hk t ht
    have := this β k hk t ht
    linarith
  refine ⟨w, wi, wd', w0, fun t ht => ?_⟩
  have t0mem : t0 ∈ Icc t0 T := ⟨le_rfl, t0T⟩
  have SAb0 : 0 ≤ SAb := le_trans (sum_nonneg fun k hk =>
    add_nonneg (As0 k (Finset.mem_range.1 hk) t0 t0mem) (Al0 k (Finset.mem_range.1 hk) t0 t0mem)) (SA t0 t0mem)
  have SBb0 : 0 ≤ SBb := le_trans (sum_nonneg fun k hk =>
    B0 k (Finset.mem_range.1 hk) t0 t0mem) (SB t0 t0mem)
  set σ := Λ*(2*SAb + 6*SBb) with hσ
  have σ0 : 0 ≤ σ := by rw [hσ]; exact mul_nonneg Λ0 (by linarith)
  have init : ∑ β, ∑ k ∈ range n, |w β k t0| ≤ E0 := by
    refine le_trans (le_of_eq ?_) ea0sum
    refine sum_congr rfl fun β _ => sum_congr rfl fun k hk => ?_
    rw [wi β k (Finset.mem_range.1 hk)]
  have E00 : 0 ≤ E0 := le_trans (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) init
  have grow := tr_growth n (a := t0) (b := T) (k := 2*Λ) (σ := σ) (R := M*Λ) (by linarith) σ0
    (rbR s j1) (lbR s j1) w
    (fun β k t => Λ * cp n (fun β j => w β j t) β k + gT n Λ As Al B β k t) (fun _ => 1)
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
      have split3 : ∀ β, ∑ k ∈ range n, |Λ * cp n (fun β j => w β j t) β k + gT n Λ As Al B β k t|
          = Λ * ∑ k ∈ range n, cp n (fun β j => w β j t) β k + ∑ k ∈ range n, gT n Λ As Al B β k t := by
        intro β
        rw [mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun k hk => ?_
        rw [Finset.mem_range] at hk
        rw [abs_of_nonneg (add_nonneg (mul_nonneg Λ0 (cpn β k hk)) (g0 t ht β k hk))]
      have absw : ∀ β, ∑ k ∈ range n, |w β k t| = ∑ k ∈ range n, w β k t := fun β => by
        refine sum_congr rfl fun k hk => ?_
        rw [Finset.mem_range] at hk
        rw [abs_of_nonneg (w0 β k hk t ht)]
      have c1 : ∑ k ∈ range n, cp n (fun β j => w β j t) false k
          ≤ ∑ k ∈ range n, w false k t + ∑ k ∈ range n, w true k t := by
        unfold cp
        simp only [Bool.false_eq_true, if_false]
        rw [sum_add_distrib]
        exact add_le_add le_rfl (sum_up n (fun k => w true k t) fun k hk => w0 _ _ hk t ht)
      have c2 : ∑ k ∈ range n, cp n (fun β j => w β j t) true k
          ≤ ∑ k ∈ range n, w false k t + ∑ k ∈ range n, w true k t := by
        unfold cp
        simp only [if_true]
        rw [sum_add_distrib]
        exact add_le_add (sum_down n (fun k => w false k t) fun k hk => w0 _ _ hk t ht) le_rfl
      have gs : ∑ k ∈ range n, gT n Λ As Al B false k t + ∑ k ∈ range n, gT n Λ As Al B true k t ≤ σ := by
        set SAt := ∑ k ∈ range n, (As k t + Al k t) with hSAt
        set SBt := ∑ k ∈ range n, B k t with hSBt
        have B1 := sum_up n (fun k => B k t) fun k hk => B0 k hk t ht
        have B2 := sum_down n (fun k => B k t) fun k hk => B0 k hk t ht
        have A2 := sum_down n (fun k => As k t + Al k t) fun k hk =>
          add_nonneg (As0 k hk t ht) (Al0 k hk t ht)
        rw [← hSBt] at B1 B2
        rw [← hSAt] at A2
        have e1 : ∑ k ∈ range n, gT n Λ As Al B false k t
            = Λ * (SAt + ∑ k ∈ range n, (if k+1 < n then B (k+1) t else 0)) := by
          simp only [gT, Bool.false_eq_true, if_false]
          rw [← mul_sum, sum_add_distrib]
        have e2 : ∑ k ∈ range n, gT n Λ As Al B true k t
            = Λ * ((∑ k ∈ range n, (if 0 < k then As (k-1) t + Al (k-1) t else 0)) + SBt)
              + Λ * (2 * SBt + ∑ k ∈ range n, (if 0 < k then B (k-1) t else 0)
                + ∑ k ∈ range n, (if k+1 < n then B (k+1) t else 0)) := by
          simp only [gT, if_true]
          rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, sum_add_distrib,
            sum_add_distrib, ← mul_sum]
        have SAb' := SA t ht
        have SBb' := SB t ht
        rw [← hSAt] at SAb'
        rw [← hSBt] at SBb'
        have tot : (SAt + ∑ k ∈ range n, (if k+1 < n then B (k+1) t else 0))
            + (((∑ k ∈ range n, (if 0 < k then As (k-1) t + Al (k-1) t else 0)) + SBt)
              + (2 * SBt + ∑ k ∈ range n, (if 0 < k then B (k-1) t else 0)
                + ∑ k ∈ range n, (if k+1 < n then B (k+1) t else 0))) ≤ 2*SAb + 6*SBb := by
          linarith
        have := mul_le_mul_of_nonneg_left tot Λ0
        rw [e1, e2, hσ]
        linarith
      rw [split3 false, split3 true, absw false, absw true]
      have m := mul_le_mul_of_nonneg_left (add_le_add c1 c2) Λ0
      linarith)
    t ht
  refine le_trans (le_of_eq (by simp only [one_mul])) (grow.trans ?_)
  have dt : t - t0 ≤ T - t0 := by linarith [ht.2]
  have dt0 : 0 ≤ t - t0 := by linarith [ht.1]
  simp only [one_mul]
  have ex : exp (2*Λ*(t-t0)) ≤ 2 := by
    have a : 2*Λ*(t-t0) ≤ 1/2 :=
      (mul_le_mul_of_nonneg_left dt (show 0 ≤ 2*Λ by linarith)).trans small
    refine (exp_le_exp.2 a).trans ?_
    have c := exp_bound_div_one_sub_of_interval (x := 1/2) (by norm_num) (by norm_num)
    exact c.trans (by norm_num)
  have s3 : σ*(t-t0) ≤ σ*(T-t0) := mul_le_mul_of_nonneg_left dt σ0
  have s4 : 0 ≤ σ*(T-t0) := mul_nonneg σ0 (by linarith)
  have tot : (∑ β, ∑ k ∈ range n, |w β k t0|) + σ*(t-t0) ≤ E0 + σ*(T-t0) := by linarith
  refine (mul_le_mul tot ex (exp_pos _).le (by linarith)).trans (le_of_eq (by ring))

end Lin.Tilt

/-! ### Part 7 -/
set_option linter.all false
set_option maxHeartbeats 1000000

namespace Lin.Tilt

open Set Real Finset Filter
open scoped Topology

variable {θ h t T : ℝ} {M j1 n : ℕ}

/-! ## The comparison with the barrier -/

lemma err_bound (s : Sol M θ T) (M8 : 8 ≤ M) (j12 : 2 ≤ j1) (jn : j1 + n + 1 ≤ M)
    {Λ t0 : ℝ} (Λ0 : 0 ≤ Λ) (t00 : 0 ≤ t0)
    (pqΛ : ∀ t ∈ Icc t0 T, ∀ i, j1 - 1 ≤ i → i ≤ j1 + n → pR s i t ≤ Λ ∧ qR s i t ≤ Λ)
    (As Al B : ℕ → ℝ → ℝ) (w : Bool → ℕ → ℝ → ℝ)
    (dA : ∀ k < n, ∀ t ∈ Icc t0 T, HasDerivWithinAt (fun t => As k t + Al k t)
      (Tr n (fun j => raR s j1 false j t) (fun j => laR s j1 false j t) (fun j => As j t + Al j t) k)
      (Icc t0 T) t)
    (dB : ∀ k < n, ∀ t ∈ Icc t0 T, HasDerivWithinAt (B k)
      (Tr n (fun j => raR s j1 false j t) (fun j => laR s j1 false j t) (fun j => B j t) k) (Icc t0 T) t)
    (As0 : ∀ k < n, ∀ t ∈ Icc t0 T, 0 ≤ As k t) (Al0 : ∀ k < n, ∀ t ∈ Icc t0 T, 0 ≤ Al k t)
    (B0 : ∀ k < n, ∀ t ∈ Icc t0 T, 0 ≤ B k t)
    (wi : ∀ β, ∀ k < n, w β k t0 = |erT s j1 As Al B β k t0|)
    (wd' : ∀ β, ∀ k < n, ∀ t ∈ Icc t0 T, HasDerivWithinAt (w β k)
      (Op n (fun β j => rbR s j1 β j t) (fun β j => lbR s j1 β j t) Λ (fun β j => w β j t) β k
        + gT n Λ As Al B β k t) (Icc t0 T) t) :
    ∀ t ∈ Icc t0 T, ∀ β, ∀ k < n, |erT s j1 As Al B β k t| ≤ w β k t + Phi2 (4*M*Λ) t0 n k t := by
  have M0 : (0:ℝ) ≤ M := Nat.cast_nonneg _
  have MΛ0 : 0 ≤ (M:ℝ)*Λ := mul_nonneg M0 Λ0
  have inT : ∀ t ∈ Icc t0 T, t ∈ Icc 0 T := fun t ht => ⟨t00.trans ht.1, ht.2⟩
  have de : ∀ β, ∀ k < n, ∀ t ∈ Icc t0 T,
      HasDerivWithinAt (erT s j1 As Al B β k) (erD s j1 n As Al B β k t) (Icc t0 T) t := by
    intro β k hk t ht
    cases β
    · have a := (grad_a s j12 jn t00 k hk t ht).sub (dA k hk t ht)
      have e1 : erT s j1 As Al B false k = aT s j1 k - fun t => As k t + Al k t := by
        funext u; rfl
      rw [e1]; exact a
    · have a := (grad_b s j12 jn t00 k hk t ht).sub (dB k hk t ht)
      have e1 : erT s j1 As Al B true k = bT s j1 k - B k := by funext u; rfl
      rw [e1]; exact a
  have comp : ∀ q : Bool × Bool × Fin n, ∀ t ∈ Icc t0 T,
      (if q.1 then 1 else -1) * erT s j1 As Al B q.2.1 q.2.2.val t - w q.2.1 q.2.2.val t
        - Phi2 (4*M*Λ) t0 n q.2.2.val t ≤ 0 := by
    refine vector_le_zero' (C := 3*M*Λ) (by positivity)
      (v := fun (z : Bool × Bool × Fin n) t =>
        (if z.1 then 1 else -1) * erT s j1 As Al B z.2.1 z.2.2.val t - w z.2.1 z.2.2.val t
          - Phi2 (4*M*Λ) t0 n z.2.2.val t)
      (v' := fun (z : Bool × Bool × Fin n) t =>
        (if z.1 then 1 else -1) * erD s j1 n As Al B z.2.1 z.2.2.val t
          - (Op n (fun β j => rbR s j1 β j t) (fun β j => lbR s j1 β j t) Λ (fun β j => w β j t) z.2.1 z.2.2.val
              + gT n Λ As Al B z.2.1 z.2.2.val t)
          - 4*M*Λ * Phi2 (4*M*Λ) t0 n z.2.2.val t) ?_ ?_ ?_
    · rintro ⟨sg, β, k⟩ t ht
      have hk := k.2
      have dΦ : HasDerivWithinAt (fun t => Phi2 (4*M*Λ) t0 n k.val t)
          (4*M*Λ * Phi2 (4*M*Λ) t0 n k.val t) (Icc t0 T) t := by
        have a := ((((hasDerivAt_id t).sub_const t0).const_mul (4*M*Λ)).sub_const (k.val:ℝ)).exp.const_mul 10
        have b := ((((hasDerivAt_id t).sub_const t0).const_mul (4*M*Λ)).sub_const
          ((n:ℝ)-1-(k.val:ℝ))).exp.const_mul 10
        have c := a.add b
        simp only [mul_one, id] at c
        refine c.hasDerivWithinAt.congr_deriv ?_
        unfold Phi2; ring
      exact (((de β _ hk t ht).const_mul _).sub (wd' β _ hk t ht)).sub dΦ
    · rintro ⟨sg, β, k⟩
      have hk := k.2
      have le : (if sg then (1:ℝ) else -1) * erT s j1 As Al B β k.val t0 ≤ |erT s j1 As Al B β k.val t0| := by
        split
        · rw [one_mul]; exact le_abs_self _
        · rw [neg_one_mul]; exact neg_le_abs _
      have := Phi2_pos (4*M*Λ) t0 n k.val t0
      simp only
      rw [wi β _ hk]
      linarith
    · intro t ht z hpos
      obtain ⟨sg, β, k⟩ := z
      have rb := rb_bounds s j12 jn Λ0 (pqΛ t ht)
      exact step2 s M8 j12 jn Λ0 ht (inT t ht) As Al B w (pqΛ t ht) rb.1 rb.2.1 rb.2.2.1 rb.2.2.2
        (fun k hk => As0 k hk t ht) (fun k hk => Al0 k hk t ht) (fun k hk => B0 k hk t ht)
        sg β k.val k.2 hpos
  intro t ht β k hk
  have a := comp (true, β, ⟨k, hk⟩) t ht
  have c := comp (false, β, ⟨k, hk⟩) t ht
  simp only [if_true, one_mul, Bool.false_eq_true, if_false, neg_one_mul] at a c
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-! ## The data at t0 -/

lemma wd_slope2 {t y z b : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1/2) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (yb : y ≤ b) (zb : z ≤ b) (hb : b ≤ 1/100) :
    2 - 8*b ≤ 4/((1+2*t*y)*(1+2*t*z)) - 2 ∧ 4/((1+2*t*y)*(1+2*t*z)) - 2 ≤ 2 := by
  have b0 : 0 ≤ b := hy.trans yb
  have a : 1 ≤ 1+2*t*y := by have := mul_nonneg ht hy; linarith
  have c : 1 ≤ 1+2*t*z := by have := mul_nonneg ht hz; linarith
  have u : 1+2*t*y ≤ 1+b := by
    have := mul_le_mul ht1 yb hy (by norm_num : (0:ℝ) ≤ 1/2)
    linarith
  have v : 1+2*t*z ≤ 1+b := by
    have := mul_le_mul ht1 zb hz (by norm_num : (0:ℝ) ≤ 1/2)
    linarith
  have P1 : 1 ≤ (1+2*t*y)*(1+2*t*z) := by
    have := mul_le_mul a c zero_le_one (by linarith)
    linarith
  have P2 : (1+2*t*y)*(1+2*t*z) ≤ (1+b)^2 := by
    rw [pow_two]; exact mul_le_mul u v (by linarith) (by linarith)
  have P0 : 0 < (1+2*t*y)*(1+2*t*z) := by linarith
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ P0]
    have := mul_le_mul_of_nonneg_left P2 (show 0 ≤ 2 - 8*b + 2 by linarith)
    refine this.trans ?_
    have : 0 ≤ b^2 := sq_nonneg _
    have : b^3 ≥ 0 := by positivity
    nlinarith
  · have : 4/((1+2*t*y)*(1+2*t*z)) ≤ 4 := by
      rw [div_le_iff₀ P0]; linarith
    linarith

lemma dd_antitone2 {θ t x y : ℝ} (P : Par θ t) (hs : 4*t*θ < 1) (hx : -1 < x) (hxy : x ≤ y) :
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

lemma Vs_split2 {θ t x : ℝ} (P' : Par θ t) (h0 : 0 ≤ x) :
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

/-- the distance to the shock is at most 300 L h on the left and 30000 L^3 h^2 on the right -/
lemma d_bounds (P : HT θ h) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (near : |x - θ| ≤ (Kc θ + 1)*h^2) :
    dL θ (t0 θ h) x ≤ 300*Lc θ*h ∧ dR θ (t0 θ h) x ≤ 30000*(Lc θ)^3*h^2 := by
  have Q := P.pre
  have L4 := P.L4
  have h0 := P.h0
  have tm : t0 θ h ∈ Icc 0 (t0 θ h) := right_mem_Icc.2 Q.t00
  have Pt := Q.par tm
  have Pt' := Q.flip.par tm
  set L := Lc θ with hLd
  have L0 : 0 < L := by linarith
  have h2 : 0 < h^2 := pow_pos h0 2
  have K : Kc θ = 40000*L^2 := by unfold Kc; rw [← hLd]; ring
  rw [K] at near
  have L2 : 16 ≤ L^2 := by nlinarith
  have ab := abs_le.1 near
  unfold dL dR
  constructor
  · rcases le_or_gt x θ with hl | hl
    · have d0 := dd_nonneg Pt (show -1 < x by linarith)
      have e := dd_eq Pt (show -1 < x by linarith) hl
      set d := dd θ (t0 θ h) x
      have c := cF_expand θ (t0 θ h) d
      rw [e] at c
      have tl : 24/100 ≤ t0 θ h := by
        have := P.T1l; have := P.h20; unfold t0; linarith
      have tu : t0 θ h ≤ 1/2 := by
        have := P.T1u; have := P.h0; unfold t0; linarith
      have a1 : 0 ≤ d*(1-4*(t0 θ h)*θ) := mul_nonneg d0 (by linarith [Q.t01])
      have a2 : 0 ≤ 4*(t0 θ h)^2*d^3 := mul_nonneg (by positivity) (pow_nonneg d0 3)
      have c2 : 7/10 ≤ 4*(t0 θ h)-4*(t0 θ h)^2*θ := by
        have k : (t0 θ h)*θ ≤ 1/4 := by linarith [Q.t01]
        have := mul_le_mul_of_nonneg_left k Q.t00
        linarith
      have a3 := mul_le_mul_of_nonneg_left c2 (sq_nonneg d)
      have low : 7/10*d^2 ≤ θ - x := by linarith
      have le : d^2 ≤ (300*L*h)^2 := by
        have e2 : (300*L*h)^2 = 90000*(L^2*h^2) := by ring
        have e3 : (40000*L^2+1)*h^2 = 40000*(L^2*h^2) + h^2 := by ring
        have m := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ L^2 by linarith) h2.le
        rw [e2]; linarith [ab.1]
      exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) le
    · rw [dd_ge hl.le]; positivity
  · rcases le_or_gt x θ with hl | hl
    · rw [dd_ge (show 1-θ ≤ 1-x by linarith)]; positivity
    · have d0 := dd_nonneg Pt' (show -1 < 1-x by linarith)
      have e := dd_eq Pt' (show -1 < 1-x by linarith) (by linarith : 1-x ≤ 1-θ)
      set d := dd (1-θ) (t0 θ h) (1-x)
      have c := cF_expand (1-θ) (t0 θ h) d
      rw [e] at c
      have g : 0 < 2*θ-1 := by have := P.θl; linarith
      have θ0 : 0 < θ := Q.θ0
      have k : 4*(t0 θ h)*(1-θ) ≤ (1-θ)/θ := by
        rw [le_div_iff₀ θ0]
        have := mul_le_mul_of_nonneg_right Q.t01.le (show 0 ≤ 1-θ by linarith [Q.θ1])
        linarith
      have a1 : d * ((2*θ-1)/θ) ≤ d*(1-4*(t0 θ h)*(1-θ)) := by
        refine mul_le_mul_of_nonneg_left ?_ d0
        have e2 : (2*θ-1)/θ = 1 - (1-θ)/θ := by field_simp; ring
        rw [e2]; linarith
      have a2 : 0 ≤ 4*(t0 θ h)^2*d^3 := mul_nonneg (by positivity) (pow_nonneg d0 3)
      have a3 : 0 ≤ d^2*(4*(t0 θ h)-4*(t0 θ h)^2*(1-θ)) := mul_nonneg (sq_nonneg d) Pt'.c2
      have low : d * ((2*θ-1)/θ) ≤ x - θ := by linarith
      have h2' : 2*d ≤ (2*θ/(2*θ-1)) * (x-θ) := by
        have m := mul_le_mul_of_nonneg_left low (show 0 ≤ 2*θ/(2*θ-1) from
          div_nonneg (by linarith) g.le)
        have e2 : 2*θ/(2*θ-1) * (d * ((2*θ-1)/θ)) = 2*d := by
          have := g.ne'
          have := θ0.ne'
          field_simp
        linarith
      have h3 : 2*d ≤ L * ((40000*L^2+1)*h^2) :=
        h2'.trans (mul_le_mul (le_max_right _ _) (by linarith [ab.2]) (by linarith) L0.le)
      have e2 : L * ((40000*L^2+1)*h^2) = 40000*(L^3*h^2) + L*h^2 := by ring
      have m : L*h^2 ≤ L^3*h^2 :=
        mul_le_mul_of_nonneg_right (le_self_pow₀ (by linarith) (by norm_num)) h2.le
      have e3 : 30000*L^3*h^2 = 30000*(L^3*h^2) := by ring
      have : 0 ≤ L^3*h^2 := by positivity
      linarith

lemma data_two (P : HT θ h) {Lip C2 CE ρ : ℝ} (M8 : 8 ≤ M) (Mi : 1/(M:ℝ) ≤ h^2)
    (hLip : Lip = 6/(mm θ (t0 θ h))) (C20 : 0 ≤ C2)
    (SD : ∀ t ∈ Icc 0 (t0 θ h), ∀ x δ : ℝ, 0 < δ → δ ≤ x → x + δ ≤ 1 → 2*δ < |x - θ| →
      |Vs θ t (x+δ) - 2 * Vs θ t x + Vs θ t (x-δ)| ≤ C2*δ^2
      ∧ |Ws θ t (x+δ) - 2 * Ws θ t x + Ws θ t (x-δ)| ≤ C2*δ^2)
    (hCE : CE = 14 * Lip + 2 * C2) (MCE : CE/M ≤ h^5) (ML : Lip/M ≤ h^2)
    (ρ0 : 0 < ρ) (ρ1 : ρ ≤ 1) (j12 : 2 ≤ j1) (jn : j1 + n + 1 ≤ M) (n1 : 1 ≤ n)
    (j1ge : (M:ℝ)*(θ - Kc θ*h^2) ≤ j1) (jtop : ((j1+n : ℕ):ℝ) ≤ M*(θ + Kc θ*h^2) + 1) :
    ∃ as0 al0 b0 E : ℕ → ℝ, (∀ k < n, 0 ≤ as0 k) ∧ (∀ k < n, 0 ≤ al0 k) ∧ (∀ k < n, 0 ≤ b0 k)
      ∧ (∀ k < n, b0 k ≤ (1+10000000*(90000*(Lc θ)^2*h)^2) * (as0 k + al0 k) - ρ*h * al0 k)
      ∧ ∑ k ∈ range n, (as0 k + al0 k) ≤ 4700*(90000*(Lc θ)^2*h)
      ∧ ∑ k ∈ range n, b0 k ≤ 6000*(90000*(Lc θ)^2*h)
      ∧ ∑ k ∈ range n, |as0 k + al0 k - b0 k| ≤ 30000000*(90000*(Lc θ)^2*h)^2
      ∧ ∑ k ∈ range n, as0 k ≤ 2*ρ*h + 10000000*(90000*(Lc θ)^2*h)^2
      ∧ (∀ k, 0 ≤ E k) ∧ ∑ k ∈ range n, E k ≤ 2*h^5
      ∧ (∀ k, as0 k + al0 k = (vs M θ (t0 θ h) (j1+k+1) - vs M θ (t0 θ h) (j1+k)) + E k)
      ∧ (∀ k, b0 k = ws M θ (t0 θ h) (j1+k-1) - ws M θ (t0 θ h) (j1+k)) := by
  have Q := P.pre
  have h0 := P.h0
  have L4 := P.L4
  have h20 := P.h20
  have Lh := P.Lh
  have tm : t0 θ h ∈ Icc 0 (t0 θ h) := right_mem_Icc.2 Q.t00
  have Pt := Q.par tm
  have Pt' := Q.flip.par tm
  have tl : 24/100 ≤ t0 θ h := by
    have := P.T1l; unfold t0; linarith
  have tu : t0 θ h ≤ 1/2 := by
    have := P.T1u; unfold t0; linarith
  have sθ := Q.t01
  have sθ' := Q.t02
  have dbd := fun x h1 h2 h3 => d_bounds P (x := x) h1 h2 h3
  have m0 := Q.mm0
  have K0 : 0 ≤ Kc θ := sq_nonneg _
  set t0' := t0 θ h with ht0
  have t00 : 0 ≤ t0' := Q.t00
  set L := Lc θ with hLd
  have L0 : 0 < L := by linarith
  have h2 : 0 < h^2 := pow_pos h0 2
  have M0 : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have Mne : (M:ℝ) ≠ 0 := M0.ne'
  have Mi0 : 0 < 1/(M:ℝ) := by positivity
  have Lip0 : 0 ≤ Lip := by rw [hLip]; exact div_nonneg (by norm_num) m0.le
  have CE0 : 0 ≤ CE := by rw [hCE]; positivity
  set δ := 300*L with hδ
  set Ce := 30000*L^3 with hCe
  have δ0 : 0 < δ := by rw [hδ]; linarith
  have Ce1 : 1 ≤ Ce := by
    have : (1:ℝ) ≤ L^3 := one_le_pow₀ (by linarith)
    rw [hCe]; linarith
  have Lh' : L*h ≤ 1/10^20 := Lh
  have δh : δ*h ≤ 1/1000000 := by
    have e : δ*h = 300*(L*h) := by rw [hδ]; ring
    rw [e]; linarith
  have L2h' := P.L2h
  rw [← hLd] at L2h'
  have Ceh : Ce*h ≤ δ := by
    have e : Ce*h = 100*(L^2*h)*(300*L) := by rw [hCe]; ring
    have : 100*(L^2*h) ≤ 1 := by linarith
    rw [e, hδ]
    exact mul_le_of_le_one_left (by linarith) this
  have Ceh2 : Ce*h^2 ≤ δ*h := by
    have e : Ce*h^2 = (Ce*h)*h := by ring
    rw [e]; exact mul_le_mul_of_nonneg_right Ceh h0.le
  have Ceh20 : 0 ≤ Ce*h^2 := mul_nonneg (by linarith) h2.le
  set x : ℕ → ℝ := fun i => (i:ℝ)/M with hx
  have x0 : ∀ i, 0 ≤ x i := fun i => by simp only [hx]; positivity
  have x1 : ∀ i ≤ M, x i ≤ 1 := fun i hi =>
    div_le_one_of_le₀ (by exact_mod_cast hi) M0.le
  have xmono : ∀ i j : ℕ, i ≤ j → x i ≤ x j := fun i j hij =>
    div_le_div_of_nonneg_right (by exact_mod_cast hij) M0.le
  have xsucc : ∀ i : ℕ, x (i+1) = x i + 1/M := fun i => by simp only [hx]; push_cast; ring
  have near : ∀ i, j1 - 1 ≤ i → i ≤ j1+n → |x i - θ| ≤ (Kc θ + 1)*h^2 := by
    intro i hi hi'
    have a : θ - Kc θ*h^2 ≤ x j1 := by
      simp only [hx]; rw [le_div_iff₀ M0]; linarith
    have b : x (j1+n) ≤ θ + Kc θ*h^2 + 1/M := by
      simp only [hx]; rw [div_le_iff₀ M0]
      have e : (θ + Kc θ*h^2 + 1/M)*M = M*(θ + Kc θ*h^2) + 1 := by field_simp
      rw [e]; exact jtop
    have e : x (j1-1) = x j1 - 1/M := by
      have := xsucc (j1-1)
      rw [show j1-1+1 = j1 by omega] at this
      linarith
    have c := xmono _ _ hi
    have d' := xmono _ _ hi'
    rw [abs_le]
    constructor <;> linarith
  set d : ℕ → ℝ := fun i => dL θ t0' (x i) with hd
  set e : ℕ → ℝ := fun i => dR θ t0' (x i) with he
  have d0 : ∀ i, 0 ≤ d i := fun i => dd_nonneg Pt (by linarith [x0 i])
  have e0 : ∀ i ≤ M, 0 ≤ e i := fun i hi => dd_nonneg Pt' (by linarith [x1 i hi])
  have dJ : ∀ i, j1 - 1 ≤ i → i ≤ j1+n → d i ≤ δ*h := fun i hi hi' =>
    (dbd (x i) (x0 i) (x1 i (by omega)) (near i hi hi')).1
  have eh : ∀ i, j1 - 1 ≤ i → i ≤ j1+n → e i ≤ Ce*h^2 := fun i hi hi' =>
    (dbd (x i) (x0 i) (x1 i (by omega)) (near i hi hi')).2
  have danti : ∀ i j, i ≤ j → d j ≤ d i := fun i j hij =>
    dd_antitone2 Pt sθ (by linarith [x0 i]) (xmono _ _ hij)
  have emono : ∀ i j, i ≤ j → j ≤ M → e i ≤ e j := fun i j hij hj =>
    dd_antitone2 Pt' sθ' (by linarith [x1 j hj]) (by linarith [xmono _ _ hij])
  have split : ∀ i, vs M θ t0' i = -2 * d i + wd t0' (e i)
      ∧ ws M θ t0' i = wd t0' (d i) - 2 * e i := fun i => Vs_split2 Pt (x0 i)
  set as : ℕ → ℝ := fun i => vs M θ t0' (i+1) - vs M θ t0' i with has
  set bs : ℕ → ℝ := fun i => ws M θ t0' (i-1) - ws M θ t0' i with hbs
  have inc : ∀ i, j1 - 1 < i → i ≤ j1+n → ∃ κd κe Δd Δe : ℝ, 0 ≤ Δd ∧ 0 ≤ Δe ∧
      vs M θ t0' i - vs M θ t0' (i-1) = 2*Δd + κe*Δe ∧ bs i = κd*Δd + 2*Δe ∧
      2 - 8*(δ*h) ≤ κd ∧ κd ≤ 2 ∧ 2 - 8*(Ce*h^2) ≤ κe ∧ κe ≤ 2 ∧
      (0 < d i → Δe = 0) ∧ (ρ*h ≤ d i → κd ≤ 2 - 2*(ρ*h)) := by
    intro i hij hiM
    have i1 : i - 1 ≤ M := by omega
    have imm : i - 1 ≤ i := Nat.sub_le _ _
    have iM : i ≤ M := by omega
    set κd := 4/((1+2*t0'*d (i-1))*(1+2*t0'*d i)) - 2 with hκd
    set κe := 4/((1+2*t0'*e i)*(1+2*t0'*e (i-1))) - 2 with hκe
    have Kd := wd_slope2 (b := δ*h) t00 tu (d0 (i-1)) (d0 i) (dJ (i-1) (by omega) (by omega))
      (dJ i (by omega) hiM) (by linarith)
    have Ke := wd_slope2 (b := Ce*h^2) t00 tu (e0 i iM) (e0 _ i1) (eh i (by omega) hiM)
      (eh (i-1) (by omega) (by omega)) (by linarith)
    have wdd := wd_sub t00 (d0 (i-1)) (d0 i)
    have wde := wd_sub t00 (e0 i iM) (e0 _ i1)
    rw [← hκd] at wdd
    rw [← hκe] at wde
    refine ⟨κd, κe, d (i-1) - d i, e i - e (i-1), by linarith [danti _ _ imm],
      by linarith [emono _ _ imm iM], ?_, ?_, Kd.1, Kd.2, Ke.1, Ke.2, ?_, ?_⟩
    · rw [(split i).1, (split (i-1)).1]; linear_combination wde
    · simp only [hbs]; rw [(split i).2, (split (i-1)).2]; linear_combination wdd
    · intro dpos
      have xl : x i < θ := by
        by_contra c
        push Not at c
        have : d i = 0 := dd_ge c
        linarith
      have z : ∀ j, j ≤ i → e j = 0 := fun j hj => by
        show dd (1-θ) t0' (1 - x j) = 0
        exact dd_ge (by linarith [xmono _ _ hj])
      rw [z i le_rfl, z (i-1) imm, sub_self]
    · intro long
      have a : ρ*h ≤ d (i-1) := long.trans (danti _ _ imm)
      have n0 : 0 ≤ ρ*h := mul_nonneg ρ0.le h0.le
      have nh : ρ*h ≤ h := mul_le_of_le_one_left h0.le ρ1
      have u' : 1 + (12/25)*(ρ*h) ≤ 1+2*t0'*d (i-1) := by
        have := mul_le_mul tl a n0 t00
        linarith
      have v' : 1 + (12/25)*(ρ*h) ≤ 1+2*t0'*d i := by
        have := mul_le_mul tl long n0 t00
        linarith
      have Pr : (1 + (12/25)*(ρ*h))^2 ≤ (1+2*t0'*d (i-1))*(1+2*t0'*d i) := by
        rw [pow_two]; exact mul_le_mul u' v' (by linarith) (by linarith)
      have P0 : 0 < (1 + (12/25)*(ρ*h))^2 := by positivity
      have : 4/((1+2*t0'*d (i-1))*(1+2*t0'*d i)) ≤ 4 - 2*(ρ*h) := by
        refine (div_le_div_of_nonneg_left (by norm_num) P0 Pr).trans ?_
        rw [div_le_iff₀ P0]
        have small : ρ*h ≤ 1/10000000 := by linarith
        nlinarith [mul_le_mul_of_nonneg_left small n0, sq_nonneg (ρ*h),
          mul_le_mul_of_nonneg_left small (sq_nonneg (ρ*h))]
      rw [hκd]; linarith
  set κ1 : ℝ := 10*(Ce*h^2) with hκ1
  have κ10 : 0 ≤ κ1 := by rw [hκ1]; linarith
  have asnn : ∀ i, j1 - 1 ≤ i → i < j1+n → 0 ≤ as i := by
    intro i hi hi'
    simp only [has]
    obtain ⟨κd, κe, Δd, Δe, a0, b0, ev, eb, k1, k2, k3, k4, _⟩ := inc (i+1) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at ev
    rw [ev]
    have : 0 ≤ κe := by linarith
    positivity
  have asM : ∀ i, 1 ≤ i → as (i-1) = vs M θ t0' i - vs M θ t0' (i-1) := by
    intro i hi
    simp only [has]
    rw [show i-1+1 = i by omega]
  have comp1 : ∀ i, j1 ≤ i → i ≤ j1+n → 0 ≤ bs i ∧ bs i ≤ (1+κ1) * as (i-1)
      ∧ (ρ*h ≤ d i → bs i ≤ (1 - ρ*h) * as (i-1))
      ∧ |as (i-1) - bs i| ≤ 8*(δ*h) * as (i-1) := by
    intro i hi hiM
    obtain ⟨κd, κe, Δd, Δe, a0, b0, ev, eb, k1, k2, k3, k4, excl, long⟩ := inc i (by omega) hiM
    have κd0 : 0 ≤ κd := by linarith
    have κe1 : 1 ≤ κe := by linarith
    have κe0 : 0 ≤ κe := by linarith
    have ea' : as (i-1) = 2*Δd + κe*Δe := (asM i (by omega)).trans ev
    have pd : κd*Δd ≤ 2*Δd := mul_le_mul_of_nonneg_right k2 a0
    have pe : κe*Δe ≤ 2*Δe := mul_le_mul_of_nonneg_right k4 b0
    have le2 : 2 ≤ (1+κ1)*κe := by
      have a := mul_le_mul_of_nonneg_left k3 (show 0 ≤ 1+κ1 by linarith)
      refine le_trans ?_ a
      have s : Ce*h^2 ≤ 1/1000000 := Ceh2.trans δh
      have q := mul_le_mul_of_nonneg_left s Ceh20
      rw [hκ1]
      nlinarith
    have pe' : 2*Δe ≤ (1+κ1)*κe*Δe := mul_le_mul_of_nonneg_right le2 b0
    have pκ : 0 ≤ κ1*Δd := mul_nonneg κ10 a0
    refine ⟨by rw [eb]; positivity, by rw [eb, ea']; linarith, fun l => ?_, ?_⟩
    · have dpos : 0 < d i := lt_of_lt_of_le (mul_pos ρ0 h0) l
      have z := excl dpos
      have q := mul_le_mul_of_nonneg_right (long l) a0
      rw [eb, ea', z]
      linarith
    · have lo : (2 - 8*(δ*h))*Δd ≤ κd*Δd := mul_le_mul_of_nonneg_right k1 a0
      have lo' : (2 - 8*(Ce*h^2))*Δe ≤ κe*Δe := mul_le_mul_of_nonneg_right k3 b0
      have c2 : (Ce*h^2)*Δe ≤ (δ*h)*Δe := mul_le_mul_of_nonneg_right Ceh2 b0
      have c3 : (δ*h)*Δe ≤ (δ*h)*(κe*Δe) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_left b0 κe1) (mul_nonneg δ0.le h0.le)
      have c4 : 0 ≤ (δ*h)*Δd := mul_nonneg (mul_nonneg δ0.le h0.le) a0
      rw [eb, ea', abs_le]
      constructor <;> linarith
  have asL : ∀ i, i < M → |as i| ≤ Lip/M := by
    intro i hi
    have l := (lip_VsWs Q (right_mem_Icc.2 t00) (x0 (i+1)) (x1 (i+1) (by omega)) (x0 i)
      (x1 i (by omega))).1
    rw [xsucc, ← hLip] at l
    rw [show x i + 1/M - x i = 1/M by ring, abs_of_pos Mi0, mul_one_div] at l
    simp only [has, vs]
    have e1 : ((((i+1 : ℕ)) : ℝ))/M = x i + 1/M := xsucc i
    rw [e1]; exact l
  have nM : (n:ℝ) ≤ M := by exact_mod_cast (show n ≤ M by omega)
  set D : ℕ → ℝ := fun i => |as (i-1) - as i| with hD
  have Dsum : ∑ k ∈ range n, D (j1+k) ≤ h^5 := by
    have one : ∀ k < n, D (j1+k) ≤
        (if |((j1+k : ℕ):ℝ) - θ*M| ≤ (3:ℕ) then 2*Lip/M else C2/(M:ℝ)^2) := by
      intro k hk
      set i := j1+k with hi
      have iM : i < M := by omega
      have i1 : 1 ≤ i := by omega
      split_ifs with hnear
      · simp only [hD]
        refine (abs_sub _ _).trans ((add_le_add (asL _ (by omega)) (asL _ iM)).trans (le_of_eq (by ring)))
      · push Not at hnear
        have far : 2*(1/(M:ℝ)) < |x i - θ| := by
          have e3 : x i - θ = ((i:ℝ) - θ*M)/M := by simp only [hx]; field_simp
          rw [e3, abs_div, abs_of_pos M0, mul_one_div]
          refine div_lt_div_of_pos_right (lt_trans (by norm_num) hnear) M0
        have δx : 1/(M:ℝ) ≤ x i := by
          simp only [hx]
          exact div_le_div_of_nonneg_right (by exact_mod_cast i1) M0.le
        have xδ : x i + 1/M ≤ 1 := by rw [← xsucc]; exact x1 _ iM
        have s2 := (SD t0' (right_mem_Icc.2 t00) (x i) (1/M) Mi0 δx xδ far).1
        have ex1 : ((((i+1 : ℕ)) : ℝ))/M = x i + 1/M := xsucc i
        have ex2 : ((((i-1 : ℕ)) : ℝ))/M = x i - 1/M := by
          have := xsucc (i-1)
          rw [show i-1+1 = i by omega] at this
          change x (i-1) = x i - 1/M
          linarith
        have e4 : as (i-1) - as i
            = -(Vs θ t0' (x i + 1/M) - 2 * Vs θ t0' (x i) + Vs θ t0' (x i - 1/M)) := by
          simp only [has]
          rw [show i-1+1 = i by omega]
          simp only [vs]
          rw [ex1, ex2]
          simp only [hx]; ring
        simp only [hD]
        rw [e4, abs_neg]
        refine s2.trans (le_of_eq ?_)
        rw [div_pow, one_pow, mul_one_div]
    refine (sum_le_sum fun k hk => one k (Finset.mem_range.1 hk)).trans ?_
    have B : ∑ k ∈ range n, (if |((j1+k : ℕ):ℝ) - θ*M| ≤ (3:ℕ) then 2*Lip/M else C2/(M:ℝ)^2)
        ≤ (2*3+1) * (2*Lip/M) + n * (C2/(M:ℝ)^2) := by
      have := sum_near n 3 (θ*M - j1) (2*Lip/M) (C2/(M:ℝ)^2) (by positivity) (by positivity)
        (fun k => if |((j1+k : ℕ):ℝ) - θ*M| ≤ (3:ℕ) then 2*Lip/M else C2/(M:ℝ)^2)
        (fun k _ hk => by
          have e5 : ((j1+k : ℕ):ℝ) - θ*M = (k:ℝ) - (θ*M - j1) := by push_cast; ring
          rw [e5, if_pos hk])
        (fun k _ hk => by
          have e5 : ((j1+k : ℕ):ℝ) - θ*M = (k:ℝ) - (θ*M - j1) := by push_cast; ring
          rw [e5, if_neg hk])
      exact_mod_cast this
    have C : (n:ℝ) * (C2/(M:ℝ)^2) ≤ C2/M := by
      refine (mul_le_mul_of_nonneg_right nM (by positivity)).trans (le_of_eq (by field_simp))
    have e6 : CE/M = (2*3+1) * (2*Lip/M) + 2*C2/M := by rw [hCE]; ring
    have : 0 ≤ C2/M := div_nonneg C20 M0.le
    have e7 : 2*C2/M = 2*(C2/M) := by ring
    linarith
  set E : ℕ → ℝ := fun i => 2 * D i with hE
  have E0 : ∀ i, 0 ≤ E i := fun i => by simp only [hE, hD]; positivity
  have Esum : ∑ k ∈ range n, E (j1+k) ≤ 2*h^5 := by
    simp only [hE]; rw [← mul_sum]; linarith
  have h1' : h ≤ 1 := by linarith
  have h5 : h^5 ≤ h^2 := pow_le_pow_of_le_one h0.le h1' (by norm_num)
  have vsub : ∀ a b, j1 - 1 ≤ a → a ≤ b → b ≤ j1+n →
      vs M θ t0' b - vs M θ t0' a ≤ 2 * d a + 2 * (Ce*h^2) := by
    intro a b ha hab hb
    have bM : b ≤ M := by omega
    have aM : a ≤ M := by omega
    have K1 := wd_slope2 (b := Ce*h^2) t00 tu (e0 b bM) (e0 a aM) (eh b (by omega) hb)
      (eh a ha (by omega)) (by linarith [Ceh2.trans δh])
    have w := wd_sub t00 (e0 b bM) (e0 a aM)
    have ee : 0 ≤ e b - e a := by linarith [emono _ _ hab bM]
    have le : wd t0' (e b) - wd t0' (e a) ≤ 2*(e b - e a) := by
      rw [w]; exact mul_le_mul_of_nonneg_right K1.2 ee
    rw [(split b).1, (split a).1]
    have := eh b (by omega) hb
    have := e0 a aM
    have := d0 b
    linarith
  have tele : ∀ a m : ℕ, ∑ k ∈ range m, as (a+k) = vs M θ t0' (a+m) - vs M θ t0' a := by
    intro a m
    have := Finset.sum_range_sub (fun k => vs M θ t0' (a+k)) m
    simp only [Nat.add_zero] at this
    rw [← this]
    rfl
  have asum : ∑ k ∈ range n, as (j1+k) ≤ 4*(δ*h) ∧ ∑ k ∈ range n, as (j1+k-1) ≤ 4*(δ*h) := by
    have e1 : ∑ k ∈ range n, as (j1+k-1) = vs M θ t0' (j1-1+n) - vs M θ t0' (j1-1) := by
      rw [← tele]
      refine sum_congr rfl fun k _ => ?_
      rw [show j1+k-1 = j1-1+k by omega]
    constructor
    · rw [tele]
      have a := vsub j1 (j1+n) (by omega) (by omega) le_rfl
      have b := dJ j1 (by omega) (by omega)
      linarith
    · rw [e1]
      have a := vsub (j1-1) (j1-1+n) le_rfl (by omega) (by omega)
      have b := dJ (j1-1) le_rfl (by omega)
      linarith
  set long : ℕ → Prop := fun i => i < j1+n ∧ ρ*h ≤ d (i+1) with hlong
  set as0 : ℕ → ℝ := fun k => (if long (j1+k) then 0 else as (j1+k)) + E (j1+k) with has0
  set al0 : ℕ → ℝ := fun k => if long (j1+k) then as (j1+k) else 0 with hal0
  set b0 : ℕ → ℝ := fun k => bs (j1+k) with hb0
  have as00 : ∀ k < n, 0 ≤ as0 k := by
    intro k hk
    simp only [has0]
    refine add_nonneg ?_ (E0 _)
    split_ifs
    · exact le_rfl
    · exact asnn _ (by omega) (by omega)
  have al00 : ∀ k < n, 0 ≤ al0 k := by
    intro k hk
    simp only [hal0]
    split_ifs
    · exact asnn _ (by omega) (by omega)
    · exact le_rfl
  have b00 : ∀ k < n, 0 ≤ b0 k := fun k hk => (comp1 (j1+k) (by omega) (by omega)).1
  have sum0 : ∀ k, as0 k + al0 k = as (j1+k) + E (j1+k) := by
    intro k
    simp only [has0, hal0]
    split_ifs <;> ring
  set lam := 90000*L^2 with hlam
  have big : (90000*L^2*h) = lam*h := by rw [hlam]
  have lam1 : 1 ≤ lam := by
    have : (1:ℝ) ≤ L^2 := one_le_pow₀ (by linarith)
    rw [hlam]; linarith
  have δlam : δ ≤ lam := by
    have : L ≤ L^2 := le_self_pow₀ (by linarith) two_ne_zero
    rw [hδ, hlam]; linarith
  have δ2 : δ^2 = lam := by rw [hδ, hlam]; ring
  have Celam : Ce ≤ lam^2 := by
    have e1 : lam^2 = 8100000000*L*L^3 := by rw [hlam]; ring
    have : 0 ≤ L^3 := by positivity
    have := mul_le_mul_of_nonneg_right (show (30000:ℝ) ≤ 8100000000*L by linarith) this
    rw [hCe, e1]; linarith
  have lamh0 : 0 ≤ lam*h := mul_nonneg (by linarith) h0.le
  have δhlam : δ*h ≤ lam*h := mul_le_mul_of_nonneg_right δlam h0.le
  have Ce2 : Ce*h^2 ≤ (lam*h)^2 := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right Celam h2.le
  have h2l : h^2 ≤ (lam*h)^2 := by
    rw [mul_pow]; exact le_mul_of_one_le_left h2.le (one_le_pow₀ lam1)
  have h5h : h^5 ≤ h := by
    have := pow_le_pow_of_le_one h0.le h1' (show 1 ≤ 5 by norm_num)
    rwa [pow_one] at this
  have hlamh : h ≤ lam*h := le_mul_of_one_le_left h0.le lam1
  have comp0 : ∀ k < n, b0 k ≤ (1+10000000*(lam*h)^2) * (as0 k + al0 k) - ρ*h * al0 k := by
    intro k hk
    set i := j1+k with hi
    have c := comp1 i (by omega) (by omega)
    have Di : |as (i-1) - as i| = D i := rfl
    have le1 : as (i-1) ≤ as i + D i := by
      have := le_abs_self (as (i-1) - as i); rw [Di] at this; linarith
    have D0 : 0 ≤ D i := abs_nonneg _
    have ai := asnn i (by omega) (by omega)
    have S0 : 0 ≤ as0 k + al0 k := add_nonneg (as00 k hk) (al00 k hk)
    have κle : κ1 ≤ 10000000*(lam*h)^2 := by
      rw [hκ1]; linarith
    refine le_trans ?_ (sub_le_sub_right (mul_le_mul_of_nonneg_right
      (show 1+κ1 ≤ 1+10000000*(lam*h)^2 by linarith) S0) _)
    rw [sum0]
    have ρh0 : 0 ≤ ρ*h := mul_nonneg ρ0.le h0.le
    have ρh1 : ρ*h ≤ 1 := (mul_le_of_le_one_left h0.le ρ1).trans h1'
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
  have masA : ∑ k ∈ range n, (as0 k + al0 k) ≤ 4700*(lam*h) := by
    rw [sum_congr rfl fun k _ => sum0 k, sum_add_distrib]
    have := asum.1
    linarith
  have masB : ∑ k ∈ range n, b0 k ≤ 6000*(lam*h) := by
    have : ∀ k ∈ range n, b0 k ≤ (1+κ1) * as (j1+k-1) := by
      intro k hk
      rw [Finset.mem_range] at hk
      exact (comp1 (j1+k) (by omega) (by omega)).2.1
    refine (sum_le_sum this).trans ?_
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left asum.2 (by linarith)).trans ?_
    have k1 : κ1 ≤ 1 := by
      have := Ceh2.trans δh
      rw [hκ1]; linarith
    have a := mul_le_mul_of_nonneg_right (show 1+κ1 ≤ 2 by linarith)
      (show 0 ≤ 4*(δ*h) by have := mul_nonneg δ0.le h0.le; linarith)
    linarith
  have dif0 : ∑ k ∈ range n, |as0 k + al0 k - b0 k| ≤ 30000000*(lam*h)^2 := by
    have : ∀ k ∈ range n, |as0 k + al0 k - b0 k| ≤ 3 * D (j1+k) + 8*(δ*h) * as (j1+k-1) := by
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
    have a := mul_le_mul_of_nonneg_left asum.2 (show 0 ≤ 8*(δ*h) by
      have := mul_nonneg δ0.le h0.le; linarith)
    have b : 8*(δ*h)*(4*(δ*h)) = 32*(δ^2*h^2) := by ring
    have c : δ^2*h^2 ≤ (lam*h)^2 := by
      have e : (lam*h)^2 = lam^2*h^2 := by ring
      rw [e]
      refine mul_le_mul_of_nonneg_right ?_ h2.le
      rw [δ2]; exact le_self_pow₀ lam1 two_ne_zero
    linarith
  have smallA : ∑ k ∈ range n, as0 k ≤ 2*ρ*h + 10000000*(lam*h)^2 := by
    have ex : ∃ i, j1 ≤ i ∧ ¬ long i := ⟨j1+n, by omega, fun c => lt_irrefl _ c.1⟩
    classical
    set k0 := Nat.find ex with hk0
    have k0s := Nat.find_spec ex
    have k0M : k0 ≤ j1+n := Nat.find_min' ex ⟨by omega, fun c => lt_irrefl _ c.1⟩
    rw [← hk0] at k0s
    have first : ∑ k ∈ range n, (if long (j1+k) then 0 else as (j1+k))
        ≤ ∑ i ∈ Finset.Ico k0 (j1+n), as i := by
      have e1 : ∑ k ∈ range n, (if long (j1+k) then 0 else as (j1+k))
          = ∑ i ∈ Finset.Ico j1 (j1+n), (if long i then 0 else as i) := by
        rw [Finset.sum_Ico_eq_sum_range, show j1+n-j1 = n by omega]
      rw [e1, ← Finset.sum_Ico_consecutive _ k0s.1 k0M]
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
      · exact asnn i (by omega) hi.2
      · exact le_rfl
    have asSum : ∑ i ∈ Finset.Ico k0 (j1+n), as i = vs M θ t0' (j1+n) - vs M θ t0' k0 := by
      rw [Finset.sum_Ico_eq_sum_range, tele, show k0 + (j1+n-k0) = j1+n by omega]
    have bnd : vs M θ t0' (j1+n) - vs M θ t0' k0 ≤ 2*ρ*h + Lip/M + 2*(Ce*h^2) := by
      rcases k0M.lt_or_eq with hlt | heq
      · have nl : d (k0+1) < ρ*h := by
          by_contra c
          push Not at c
          exact k0s.2 ⟨hlt, c⟩
        have j1k := k0s.1
        have a := vsub (k0+1) (j1+n) (by omega) hlt le_rfl
        have b := (le_abs_self _).trans (asL k0 (by omega))
        simp only [has] at b
        linarith
      · rw [heq, sub_self]
        have : 0 ≤ ρ*h := mul_nonneg ρ0.le h0.le
        have : 0 ≤ Lip/M := div_nonneg Lip0 M0.le
        linarith
    rw [asSum] at first
    have : ∑ k ∈ range n, as0 k = ∑ k ∈ range n, (if long (j1+k) then 0 else as (j1+k))
        + ∑ k ∈ range n, E (j1+k) := by
      rw [← sum_add_distrib]
    rw [this]
    linarith
  exact ⟨as0, al0, b0, fun k => E (j1+k), as00, al00, b00, comp0, masA, masB, dif0, smallA,
    fun k => E0 _, Esum, sum0, fun k => rfl⟩

end Lin.Tilt

/-! ### Part 8 -/
set_option linter.all false
set_option maxHeartbeats 1000000

namespace Lin.Tilt

open Set Real Finset Filter
open scoped Topology

variable {θ h : ℝ}

/-- the scale of the masses of the comparison solutions -/
noncomputable def mu (θ h : ℝ) : ℝ := 90000*(Lc θ)^2*h

/-- R3 and (4): the three transported solutions and Lemma 1 -/
structure SecT (M : ℕ) (θ h : ℝ) (s : Sol M θ (T2 θ h)) (ρ : ℝ) (j1 n : ℕ)
    (As Al B : ℕ → ℝ → ℝ) : Prop where
  pos : ∀ t ∈ Icc (t0 θ h) (T2 θ h), ∀ k < n, 0 ≤ As k t ∧ 0 ≤ Al k t ∧ 0 ≤ B k t
  mass : ∀ t ∈ Icc (t0 θ h) (T2 θ h), ∑ k ∈ range n, (As k t + Al k t) ≤ 4700*mu θ h
  small : ∀ t ∈ Icc (t0 θ h) (T2 θ h), ∑ k ∈ range n, As k t ≤ 2*ρ*h + 10000000*(mu θ h)^2
  comp : ∀ t ∈ Icc (t0 θ h) (T2 θ h), ∀ k < n,
    B k t ≤ (1 + 10000000*(mu θ h)^2) * (As k t + Al k t) - ρ*h * Al k t
  diff : ∀ t ∈ Icc (t0 θ h) (T2 θ h), ∑ k ∈ range n, |As k t + Al k t - B k t| ≤ 30000000*(mu θ h)^2
  lem1 : ∀ t ∈ Icc (t0 θ h) (T2 θ h),
    ∑ k ∈ (range n).filter (fun k => |((j1+k : ℕ):ℝ)/M - θ| ≤ 3*Kc θ*h^2/4),
      (|aT s j1 k t - (As k t + Al k t)| + |bT s j1 k t - B k t|) ≤ 10^15*(Lc θ)^4*h^3
  pq : ∀ t ∈ Icc (t0 θ h) (T2 θ h), ∀ i, j1 - 1 ≤ i → i ≤ j1 + n →
    pR s i t ≤ 600*(Lc θ)^2*h ∧ qR s i t ≤ 600*(Lc θ)^2*h

theorem sec2T (P : HT θ h) : ∀ᶠ M : ℕ in atTop, ∀ s : Sol M θ (T2 θ h), ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
    ∃ j1 n : ℕ, 2 ≤ j1 ∧ j1 + n + 1 ≤ M ∧ 1 ≤ n
      ∧ (M:ℝ)*(θ - Kc θ*h^2) ≤ j1 ∧ (j1:ℝ) ≤ M*(θ - Kc θ*h^2) + 1
      ∧ (M:ℝ)*(θ + Kc θ*h^2) ≤ ((j1+n : ℕ):ℝ) ∧ ((j1+n : ℕ):ℝ) ≤ M*(θ + Kc θ*h^2) + 1 ∧
    ∃ As Al B : ℕ → ℝ → ℝ, SecT M θ h s ρ j1 n As Al B := by
  have Q := P.pre
  have h0 := P.h0
  have L4 := P.L4
  have h20 := P.h20
  have Lh := P.Lh
  have L2h := P.L2h
  have sm := P.sm
  have θl := P.θl
  have θ1 := P.θ1
  have t0T := P.t0T
  have dt2 : T2 θ h - t0 θ h = 2*h := by unfold T2 t0; ring
  have m0 := Q.mm0
  obtain ⟨Cg, Cg0, M1, G⟩ := grad_err Q
  obtain ⟨Mb, Hbar⟩ := barrier P
  obtain ⟨C2, C20, SD⟩ := second_diff Q
  have Kdef : Kc θ = 40000*(Lc θ)^2 := by unfold Kc; ring
  have t00 : 0 ≤ t0 θ h := Q.t00
  have rate := fun (M : ℕ) (s : Sol M θ (T2 θ h)) (t : ℝ) ht b (i : ℕ) hi hx =>
    rate_bar P (M := M) s (t := t) ht b (i := i) hi hx
  set L := Lc θ with hLd
  have L0 : 0 < L := by linarith
  have h2 : 0 < h^2 := pow_pos h0 2
  set Lip := 6/(mm θ (t0 θ h)) with hLip
  have Lip0 : 0 ≤ Lip := by rw [hLip]; exact div_nonneg (by norm_num) m0.le
  set CE := 14 * Lip + 2 * C2 with hCE
  have ev1 : ∀ C : ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ M : ℕ in atTop, C/M ≤ ε := by
    intro C ε εpos
    filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat C).eventually (gt_mem_nhds εpos)] with M hM
    exact hM.le
  have decay : ∀ᶠ M : ℕ in atTop, ((M:ℝ)+1) * (200 * exp (-(h^2) * M)) ≤ h^3 := by
    have a := tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have b := tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
    have tc : Tendsto (fun M : ℕ => h^2 * (M:ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop h2
    have d := ((a.comp tc).const_mul (200/(h^2))).add ((b.comp tc).const_mul 200)
    rw [mul_zero, mul_zero, add_zero] at d
    filter_upwards [d.eventually (gt_mem_nhds (pow_pos h0 3))] with M hM
    simp only [Function.comp, pow_one, pow_zero, one_mul] at hM
    refine le_trans (le_of_eq ?_) hM.le
    have := h0.ne'
    rw [neg_mul]; field_simp
  have big : ∀ᶠ M : ℕ in atTop, 8 ≤ M ∧ M1 ≤ M ∧ Mb ≤ M ∧ 1/h^2 ≤ (M:ℝ) ∧ Cg/M ≤ h^3
      ∧ 3/(1-θ) ≤ (M:ℝ) ∧ CE/M ≤ h^5 ∧ Lip/M ≤ h^2 :=
    (eventually_ge_atTop 8).and ((eventually_ge_atTop M1).and ((eventually_ge_atTop Mb).and
      ((tendsto_natCast_atTop_atTop.eventually_ge_atTop _).and ((ev1 Cg _ (pow_pos h0 3)).and
      ((tendsto_natCast_atTop_atTop.eventually_ge_atTop _).and ((ev1 CE _ (pow_pos h0 5)).and (ev1 Lip _ h2)))))))
  filter_upwards [big, decay] with M hbig dec s ρ ρ0 ρ1
  obtain ⟨M8, MM1, MMb, Mh, MCg, Mθ, MCE, ML⟩ := hbig
  have M0 : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have Mne : (M:ℝ) ≠ 0 := M0.ne'
  have M8r : (8:ℝ) ≤ M := by exact_mod_cast M8
  have Mi : 1/(M:ℝ) ≤ h^2 := by
    rw [div_le_iff₀ h2] at Mh
    rw [div_le_iff₀ M0]; linarith
  -- the window
  set κ := Kc θ*h^2 with hκ
  have κ0 : 0 < κ := by rw [hκ, Kdef]; positivity
  have κsmall : κ ≤ (1-θ)/10 := by
    have e : κ = 40000*(L^2*h)*h := by rw [hκ, Kdef]; ring
    have a : 40000*(L^2*h) ≤ 1 := by linarith
    have b : κ ≤ h := by rw [e]; exact mul_le_of_le_one_left h0.le a
    have c : 10*h ≤ 1-θ := by
      have : (1:ℝ) ≤ L^10 := one_le_pow₀ (by linarith)
      have := mul_le_mul_of_nonneg_right (show (10:ℝ) ≤ 10^20*L^10 by linarith) h0.le
      exact this.trans sm
    linarith
  set j1 := ⌈(M:ℝ)*(θ - κ)⌉₊ with hj1
  set j2 := ⌊(M:ℝ)*(θ + κ)⌋₊ with hj2
  have θκ0 : 2/5 ≤ θ - κ := by linarith
  have j1ge : (M:ℝ)*(θ - κ) ≤ j1 := Nat.le_ceil _
  have j1le : (j1:ℝ) ≤ M*(θ - κ) + 1 :=
    (Nat.ceil_lt_add_one (mul_nonneg M0.le (by linarith))).le
  have j2le : (j2:ℝ) ≤ M*(θ + κ) := Nat.floor_le (mul_nonneg M0.le (by linarith))
  have j2ge : (M:ℝ)*(θ + κ) - 1 ≤ j2 := by
    have := (Nat.lt_floor_add_one ((M:ℝ)*(θ + κ))).le
    rw [← hj2] at this; linarith
  have j12 : 2 ≤ j1 := by
    have a : (2:ℝ) ≤ j1 := by
      refine le_trans ?_ j1ge
      have := mul_le_mul M8r θκ0 (by norm_num) M0.le
      linarith
    exact_mod_cast a
  have j2M : j2 + 2 ≤ M := by
    have a : (j2:ℝ) + 2 ≤ M := by
      have e1 : 3 ≤ (M:ℝ)*(1-θ) := by
        rw [div_le_iff₀ (by linarith : 0 < 1-θ)] at Mθ; linarith
      have e2 := mul_le_mul_of_nonneg_left (show θ + κ ≤ θ + (1-θ)/10 by linarith) M0.le
      linarith
    exact_mod_cast a
  have j12' : j1 ≤ j2 := by
    have a : (j1:ℝ) ≤ j2 := by
      have e1 : 2 ≤ 2*((M:ℝ)*κ) := by
        have e2 : 1 ≤ (M:ℝ)*h^2 := by rw [div_le_iff₀ h2] at Mh; linarith
        have e3 : 1 ≤ Kc θ := by
          rw [Kdef]
          have : (1:ℝ) ≤ L^2 := one_le_pow₀ (by linarith)
          linarith
        have e4 := mul_le_mul e3 e2 zero_le_one (by linarith)
        have e5 : Kc θ * ((M:ℝ)*h^2) = (M:ℝ)*κ := by rw [hκ]; ring
        linarith
      linarith
    exact_mod_cast a
  set n := j2+1-j1 with hn
  have jn : j1 + n = j2+1 := by omega
  have jn' : j1 + n + 1 ≤ M := by omega
  have n1 : 1 ≤ n := by omega
  have jtop1 : (M:ℝ)*(θ + κ) ≤ ((j1+n : ℕ):ℝ) := by rw [jn]; push_cast; linarith
  have jtop2 : ((j1+n : ℕ):ℝ) ≤ M*(θ + κ) + 1 := by rw [jn]; push_cast; linarith
  refine ⟨j1, n, j12, jn', n1, j1ge, j1le, jtop1, jtop2, ?_⟩
  -- the rates on the window
  set Λ := 600*L^2*h with hΛ
  have Λ0 : 0 ≤ Λ := by positivity
  have pqΛ : ∀ t ∈ Icc (t0 θ h) (T2 θ h), ∀ i, j1 - 1 ≤ i → i ≤ j1 + n →
      pR s i t ≤ Λ ∧ qR s i t ≤ Λ := by
    intro t ht i hi hi'
    have iM : i ≤ M := by omega
    have near : |(i:ℝ)/M - θ| ≤ Kc θ*h^2 + h^2 := by
      have a : ((j1-1 : ℕ):ℝ) ≤ i := by exact_mod_cast hi
      have b : (i:ℝ) ≤ ((j1+n : ℕ):ℝ) := by exact_mod_cast hi'
      have c : ((j1-1 : ℕ):ℝ) = (j1:ℝ) - 1 := by
        rw [Nat.cast_sub (show 1 ≤ j1 by omega), Nat.cast_one]
      have Mh2 : 1 ≤ (M:ℝ)*h^2 := by rw [div_le_iff₀ h2] at Mh; linarith
      rw [← hκ, abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ M0, div_le_iff₀ M0]
      constructor <;> linarith
    have r := rate M s t ht (Hbar M MMb s t ht) i iM near
    exact ⟨r.2.2.1, r.2.2.2⟩
  -- the data
  obtain ⟨as0, al0, b0, E, as00, al00, b00, comp0, masA, masB, dif0, smallA, E0, Esum, sum0, hb⟩ :=
    data_two P (Lip := Lip) (C2 := C2) (CE := CE) (ρ := ρ) (M := M) (j1 := j1) (n := n) M8 Mi hLip C20
      SD hCE MCE ML ρ0 ρ1 j12 jn' n1 j1ge (by rw [← hκ]; exact jtop2)
  rw [← hLd] at comp0 masA masB dif0 smallA
  set lam := 90000*L^2 with hlam
  have lam0 : 0 < lam := by rw [hlam]; positivity
  have mue : mu θ h = lam*h := by unfold mu; rw [← hLd]
  have μ0 : 0 < lam*h := mul_pos lam0 h0
  have ρμ : ρ/lam*(lam*h) = ρ*h := by field_simp
  have rc := rb_cont s (j1 := j1) (n := n) jn' t00
  have rbds := fun t ht => rb_bounds s j12 jn' Λ0 (pqΛ t ht)
  have MΛ0 : 0 ≤ (M:ℝ)*Λ := mul_nonneg M0.le Λ0
  obtain ⟨As, Al, B, dAs, dAl, dB, iAs, iAl, iB, As0, Al0, B0, dA, SA, Ssm, SB, Comp, Dif⟩ :=
    sec2_transport (M := M) (n := n) (h := lam*h) (ρ := ρ/lam) (t0 := t0 θ h) (T := T2 θ h) (R := M*Λ)
      μ0 t0T MΛ0 (raR s j1) (laR s j1) rc.1 rc.2.1 (fun t ht => (rbds t ht).1) (fun t ht => (rbds t ht).2.1)
      as0 al0 b0 as00 al00 b00
      (fun k hk => by rw [ρμ]; exact comp0 k hk) masA masB dif0
      (by
        have e : 2*(ρ/lam)*(lam*h) = 2*ρ*h := by field_simp
        rw [e]; exact smallA)
  -- the error at t0
  set ea0 : Bool → ℕ → ℝ := fun β k => |erT s j1 As Al B β k (t0 θ h)| with hea0
  have G0 := (G M MM1 (T2 θ h) t0T s (t0 θ h) (right_mem_Icc.2 t00)).2
  have jsA : ∀ F : ℕ → ℝ, (∀ i, 0 ≤ F i) → ∀ a, a + n ≤ M →
      ∑ k ∈ range n, F (a+k) ≤ ∑ i ∈ range M, F i := by
    intro F F0 a ha
    have e : ∑ k ∈ range n, F (a+k) = ∑ i ∈ Finset.Ico a (a+n), F i := by
      rw [Finset.sum_Ico_eq_sum_range, show a+n-a = n by omega]
    rw [e]
    refine sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) (fun i _ _ => F0 i)
    rw [Finset.mem_Ico] at hi
    exact Finset.mem_range.2 (by omega)
  have h5 : h^5 ≤ h^3 := pow_le_pow_of_le_one h0.le (by linarith) (by norm_num)
  have ea0sum : ∑ β, ∑ k ∈ range n, |ea0 β k| ≤ 3*h^3 := by
    have e1 : ∀ k ∈ range n, |ea0 false k| + |ea0 true k|
        ≤ (|ga (fun j => s.V j (t0 θ h)) (j1+k) - ga (vs M θ (t0 θ h)) (j1+k)|
          + |gb (fun j => s.W j (t0 θ h)) (j1-1+k) - gb (ws M θ (t0 θ h)) (j1-1+k)|) + E k := by
      intro k hk
      rw [Finset.mem_range] at hk
      simp only [hea0, abs_abs, erT, Bool.false_eq_true, if_false, if_true]
      have a : aT s j1 k (t0 θ h) - (As k (t0 θ h) + Al k (t0 θ h))
          = (ga (fun j => s.V j (t0 θ h)) (j1+k) - ga (vs M θ (t0 θ h)) (j1+k)) - E k := by
        rw [iAs k hk, iAl k hk, sum0]
        unfold aT ga; ring
      have b : bT s j1 k (t0 θ h) - B k (t0 θ h)
          = gb (fun j => s.W j (t0 θ h)) (j1-1+k) - gb (ws M θ (t0 θ h)) (j1-1+k) := by
        rw [iB k hk, hb]
        unfold bT gb
        rw [show j1+k-1 = j1-1+k by omega, show j1-1+k+1 = j1+k by omega]
      rw [a, b]
      have c := abs_sub (ga (fun j => s.V j (t0 θ h)) (j1+k) - ga (vs M θ (t0 θ h)) (j1+k)) (E k)
      rw [abs_of_nonneg (E0 _)] at c
      linarith
    rw [Fintype.sum_bool, add_comm, ← sum_add_distrib]
    refine (sum_le_sum e1).trans ?_
    rw [sum_add_distrib, sum_add_distrib]
    have A := jsA (fun i => |ga (fun j => s.V j (t0 θ h)) i - ga (vs M θ (t0 θ h)) i|)
      (fun _ => abs_nonneg _) j1 (by omega)
    have B' := jsA (fun i => |gb (fun j => s.W j (t0 θ h)) i - gb (ws M θ (t0 θ h)) i|)
      (fun _ => abs_nonneg _) (j1-1) (by omega)
    rw [sum_add_distrib] at G0
    linarith
  -- the comparison solution
  have small : 2*Λ*(T2 θ h - t0 θ h) ≤ 1/2 := by
    rw [dt2]
    have e : 2*Λ*(2*h) = 2400*(L^2*h)*h := by rw [hΛ]; ring
    have a : 2400*(L^2*h) ≤ 1/2 := by linarith
    have b := mul_le_of_le_one_left h0.le (show 2400*(L^2*h) ≤ 1 by linarith)
    linarith
  have cAs : ∀ k < n, ContinuousOn (As k) (Icc (t0 θ h) (T2 θ h)) := fun k hk t ht =>
    (dAs k hk t ht).continuousWithinAt
  have cAl : ∀ k < n, ContinuousOn (Al k) (Icc (t0 θ h) (T2 θ h)) := fun k hk t ht =>
    (dAl k hk t ht).continuousWithinAt
  have cB : ∀ k < n, ContinuousOn (B k) (Icc (t0 θ h) (T2 θ h)) := fun k hk t ht =>
    (dB k hk t ht).continuousWithinAt
  obtain ⟨w, wi, wd', w0, wsum⟩ := w_two s j12 jn' (Λ := Λ) (t0 := t0 θ h)
    (SAb := 4700*(lam*h)) (SBb := 6000*(lam*h)) (E0 := 3*h^3) Λ0 t00 t0T small pqΛ As Al B cAs cAl cB
    As0 Al0 B0 SA SB ea0 (fun _ _ => abs_nonneg _) ea0sum
  have err := err_bound s M8 j12 jn' Λ0 t00 pqΛ As Al B w dA dB As0 Al0 B0 wi wd'
  have lem : ∀ t ∈ Icc (t0 θ h) (T2 θ h),
      ∑ k ∈ (range n).filter (fun k => |((j1+k : ℕ):ℝ)/M - θ| ≤ 3*Kc θ*h^2/4),
        (|aT s j1 k t - (As k t + Al k t)| + |bT s j1 k t - B k t|) ≤ 10^15*L^4*h^3 := by
    intro t ht
    set F := (range n).filter (fun k => |((j1+k : ℕ):ℝ)/M - θ| ≤ 3*Kc θ*h^2/4) with hF
    have smallΦ : ∀ k ∈ F, Phi2 (4*M*Λ) (t0 θ h) n k t ≤ 100 * exp (-(h^2) * M) := by
      intro k hk
      rw [hF, Finset.mem_filter, Finset.mem_range] at hk
      obtain ⟨hk, xk⟩ := hk
      have e3 : 3*Kc θ*h^2/4 = 3*κ/4 := by rw [hκ]; ring
      rw [e3, abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ M0, div_le_iff₀ M0] at xk
      have lo : (M:ℝ)*κ/4 - 1 ≤ (k:ℝ) := by
        have := xk.1
        push_cast at this
        linarith
      have hi : (M:ℝ)*κ/4 - 1 ≤ (n:ℝ)-1-k := by
        have a := xk.2
        have b := jtop1
        push_cast at a b
        linarith
      have a : 4*M*Λ*(t-t0 θ h) ≤ 4800*(L^2*((M:ℝ)*h^2)) := by
        have := mul_le_mul_of_nonneg_left (show t - t0 θ h ≤ 2*h by linarith [ht.2])
          (show 0 ≤ 4*(M:ℝ)*Λ by positivity)
        refine this.trans (le_of_eq (by rw [hΛ]; ring))
      have Mκ : (M:ℝ)*κ/4 = 10000*(L^2*((M:ℝ)*h^2)) := by rw [hκ, Kdef]; ring
      have Lm : (M:ℝ)*h^2 ≤ L^2*((M:ℝ)*h^2) :=
        le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith))
      have hMh : 0 ≤ (M:ℝ)*h^2 := by positivity
      have c : ∀ m : ℝ, (M:ℝ)*κ/4 - 1 ≤ m → 4*M*Λ*(t-t0 θ h) - m ≤ -(h^2) * M + 1 := by
        intro m hm
        have e4 : -(h^2) * (M:ℝ) = -((M:ℝ)*h^2) := by ring
        rw [e4]; linarith
      have e2 : exp 1 ≤ 5 := by have := exp_one_lt_d9; norm_num at this ⊢; linarith
      have one : ∀ m : ℝ, (M:ℝ)*κ/4 - 1 ≤ m →
          10 * exp (4*M*Λ*(t-t0 θ h) - m) ≤ 50 * exp (-(h^2) * M) := by
        intro m hm
        refine (mul_le_mul_of_nonneg_left (exp_le_exp.2 (c m hm)) (by norm_num : (0:ℝ) ≤ 10)).trans ?_
        rw [exp_add]
        have := mul_le_mul_of_nonneg_left e2 (exp_pos (-(h^2) * M)).le
        linarith
      unfold Phi2
      have p1 := one k lo
      have p2 := one ((n:ℝ)-1-k) hi
      linarith
    have sum1 : ∑ k ∈ F, (|aT s j1 k t - (As k t + Al k t)| + |bT s j1 k t - B k t|)
        ≤ (∑ β, ∑ k ∈ range n, |w β k t|) + ∑ k ∈ F, 2 * Phi2 (4*M*Λ) (t0 θ h) n k t := by
      have : ∑ k ∈ F, (|aT s j1 k t - (As k t + Al k t)| + |bT s j1 k t - B k t|)
          ≤ ∑ k ∈ F, ((|w false k t| + |w true k t|) + 2 * Phi2 (4*M*Λ) (t0 θ h) n k t) := by
        refine sum_le_sum fun k hk => ?_
        rw [hF, Finset.mem_filter, Finset.mem_range] at hk
        have a := err t ht false k hk.1
        have b := err t ht true k hk.1
        simp only [erT, Bool.false_eq_true, if_false, if_true] at a b
        have := le_abs_self (w false k t)
        have := le_abs_self (w true k t)
        linarith
      refine this.trans ?_
      rw [sum_add_distrib]
      refine add_le_add ?_ le_rfl
      rw [Fintype.sum_bool, add_comm (∑ k ∈ range n, |w true k t|), ← sum_add_distrib]
      exact sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
    have sum2 : ∑ k ∈ F, 2 * Phi2 (4*M*Λ) (t0 θ h) n k t ≤ h^3 := by
      refine le_trans ?_ dec
      refine (sum_le_card_nsmul F _ (200 * exp (-(h^2) * M)) fun k hk => ?_).trans ?_
      · have := smallΦ k hk; linarith
      · rw [nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have : F.card ≤ n := (Finset.card_filter_le _ _).trans (Finset.card_range n).le
        have : (F.card:ℝ) ≤ n := by exact_mod_cast this
        have : (n:ℝ) ≤ M+1 := by exact_mod_cast (show n ≤ M+1 by omega)
        linarith
    have fin := wsum t ht
    have val : 2*(3*h^3 + Λ*(2*(4700*(lam*h)) + 6*(6000*(lam*h)))*(T2 θ h - t0 θ h))
        = 6*h^3 + 9806400000000*(L^4*h^3) := by
      rw [dt2, hΛ, hlam]; ring
    rw [val] at fin
    have L1 : h^3 ≤ L^4*h^3 := le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith))
    have e : 10^15*L^4*h^3 = 10^15*(L^4*h^3) := by ring
    have : 0 ≤ L^4*h^3 := by positivity
    rw [e]
    linarith
  refine ⟨As, Al, B, ⟨fun t ht k hk => ⟨As0 k hk t ht, Al0 k hk t ht, B0 k hk t ht⟩,
    fun t ht => by rw [mue]; exact SA t ht, fun t ht => ?_, fun t ht k hk => ?_,
    fun t ht => by rw [mue]; exact Dif t ht, lem, pqΛ⟩⟩
  · have e : 2*(ρ/lam)*(lam*h) = 2*ρ*h := by field_simp
    have := Ssm t ht
    rw [e] at this
    rw [mue]; exact this
  · have := Comp t ht k hk
    rw [ρμ] at this
    rw [mue]; exact this

end Lin.Tilt

/-! ### Part 9 -/
set_option linter.all false
set_option maxHeartbeats 1000000

namespace Lin.Tilt

open Set Real Finset Filter
open scoped Topology

variable {θ h : ℝ}

/-! ## The two exterior sides at times in [t0,T] -/

lemma tw (P : HT θ h) {t : ℝ} (ht : t ∈ Icc (t0 θ h) (T2 θ h)) :
    24/100 ≤ t ∧ t ≤ 1/2 ∧ -(4*h) ≤ 1-4*t*θ ∧ 1-4*t*θ ≤ 4*h ∧ 1/(2*Lc θ) ≤ 1-4*t*(1-θ) := by
  have h0 := P.h0
  have h20 := P.h20
  have T1l := P.T1l
  have T1u := P.T1u
  have T1θ := P.T1θ
  have θ0 : 0 < θ := by have := P.θl; linarith
  have θ1 := P.θ1
  have θl := P.θl
  have L4 := P.L4
  have gap := P.gap
  have Lh := P.Lh
  have tl : 24/100 ≤ t := by have := ht.1; unfold t0 at this; linarith
  have tu : t ≤ 1/2 := ht.2.trans P.T2h
  have a : t ≤ T1 θ + h := ht.2
  have b : T1 θ - h ≤ t := ht.1
  have a' := mul_le_mul_of_nonneg_right a θ0.le
  have b' := mul_le_mul_of_nonneg_right b θ0.le
  have hθ : h*θ ≤ h := mul_le_of_le_one_right h0.le θ1.le
  refine ⟨tl, tu, by linarith, by linarith, ?_⟩
  set L := Lc θ
  have L0 : 0 < L := by linarith
  have c : 4*t*(1-θ) ≤ 4*(T1 θ + h)*(1-θ) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have d : 4*(T1 θ)*(1-θ) ≤ 2 - 2*θ := by
    have := mul_le_mul_of_nonneg_right T1u (show 0 ≤ 1-θ by linarith)
    linarith
  have e : 4*h*(1-θ) ≤ 2*h := by
    have := mul_le_mul_of_nonneg_left (show 1-θ ≤ 1/2 by linarith) (show 0 ≤ 4*h by linarith)
    linarith
  have f : 1/(2*L) + 2*h ≤ 2*θ - 1 := by
    have g1 : 1/L ≤ 2*θ-1 := by rw [div_le_iff₀ L0]; linarith
    have g2 : 2*h ≤ 1/(2*L) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    have g3 : 1/L = 1/(2*L) + 1/(2*L) := by field_simp; ring
    linarith
  linarith

/-- the left side of the shock -/
lemma br_left (P : HT θ h) {t x : ℝ} (ht : t ∈ Icc (t0 θ h) (T2 θ h)) (hx : 0 ≤ x)
    (far : x ≤ θ - Kc θ*h^2/2) :
    50*Lc θ*h ≤ dd θ t x ∧ dd θ t x ≤ 1 ∧ cF θ t (dd θ t x) = θ - x
    ∧ Vs θ t x = -2 * dd θ t x ∧ Ws θ t x = wd t (dd θ t x) ∧ 100*Lc θ*h ≤ Ws θ t x - Vs θ t x := by
  obtain ⟨tl, tu, s1, s2, s3⟩ := tw P ht
  have h0 := P.h0
  have h20 := P.h20
  have L4 := P.L4
  have Lh := P.Lh
  have θ0 : 0 < θ := by have := P.θl; linarith
  have θ1 := P.θ1
  have Pt : Par θ t := ⟨θ0, θ1.le, by linarith, tu⟩
  set L := Lc θ with hLd
  have L0 : 0 < L := by linarith
  have K : Kc θ = 40000*L^2 := by unfold Kc; rw [← hLd]; ring
  have h2 : 0 < h^2 := pow_pos h0 2
  have κ0 : 0 < Kc θ*h^2 := by rw [K]; positivity
  have xθ : x < θ := by linarith
  obtain ⟨d0, _, e⟩ := dd_spec Pt (show -1 < x by linarith) xθ
  have d1 : dd θ t x ≤ 1 := (dd_le Pt hx).trans θ1.le
  set d := dd θ t x with hd
  have low : 50*L*h ≤ d := by
    by_contra c
    push Not at c
    have c' := cF_expand θ t d
    rw [e] at c'
    have a1 : d*(1-4*t*θ) ≤ (50*L*h)*(4*h) :=
      (mul_le_mul_of_nonneg_left s2 d0.le).trans (mul_le_mul_of_nonneg_right c.le (by linarith))
    have d2 : d^2 ≤ (50*L*h)^2 := pow_le_pow_left₀ d0.le c.le 2
    have a2 : d^2*(4*t-4*t^2*θ) ≤ (50*L*h)^2 * 2 := by
      have : 4*t-4*t^2*θ ≤ 2 := by
        have := mul_nonneg (sq_nonneg t) θ0.le
        linarith
      exact (mul_le_mul_of_nonneg_left this (sq_nonneg d)).trans
        (mul_le_mul_of_nonneg_right d2 (by norm_num))
    have a3 : 4*t^2*d^3 ≤ (50*L*h)^2 := by
      have k : 4*t^2 ≤ 1 := by
        have := pow_le_pow_left₀ (by linarith : 0 ≤ t) tu 2
        norm_num at this; linarith
      have d3 : d^3 ≤ d^2 := by
        have := mul_le_mul_of_nonneg_left d1 (sq_nonneg d)
        linarith [show d^3 = d^2*d by ring]
      have := mul_le_mul k d3 (pow_nonneg d0.le 3) (by norm_num : (0:ℝ) ≤ 1)
      linarith
    have v1 : (50*L*h)*(4*h) = 200*(L*h^2) := by ring
    have v2 : (50*L*h)^2 = 2500*(L^2*h^2) := by ring
    have v3 : Kc θ*h^2/2 = 20000*(L^2*h^2) := by rw [K]; ring
    have m : L*h^2 ≤ L^2*h^2 :=
      mul_le_mul_of_nonneg_right (le_self_pow₀ (by linarith) two_ne_zero) h2.le
    have pos' : 0 < L^2*h^2 := by positivity
    linarith
  have Vv : Vs θ t x = -2 * d := by simp only [Vs, if_pos xθ.le, ← hd]
  have Ww : Ws θ t x = wd t d := by simp only [Ws, if_pos xθ.le, pf, ← hd, wd]
  refine ⟨low, d1, e, Vv, Ww, ?_⟩
  have den : 0 < 1+2*t*d := by
    have := mul_nonneg (show 0 ≤ 2*t by linarith) d0.le; linarith
  have Z : Ws θ t x - Vs θ t x = 4*d/(1+2*t*d) := by rw [Vv, Ww]; unfold wd; ring
  have big : 2*d ≤ 4*d/(1+2*t*d) := by
    rw [le_div_iff₀ den]
    have : t*d ≤ 1/2 := by
      have := mul_le_mul tu d1 d0.le (by norm_num : (0:ℝ) ≤ 1/2)
      linarith
    have := mul_le_mul_of_nonneg_left (show 1+2*t*d ≤ 2 by linarith) (show 0 ≤ 2*d by linarith)
    linarith
  rw [Z]; linarith

/-- the right side of the shock -/
lemma br_right (P : HT θ h) {t x : ℝ} (ht : t ∈ Icc (t0 θ h) (T2 θ h)) (hx : x ≤ 1)
    (far : θ + Kc θ*h^2/2 ≤ x) :
    (x-θ)/3 ≤ dd (1-θ) t (1-x) ∧ dd (1-θ) t (1-x) ≤ 2*Lc θ*(x-θ) ∧ dd (1-θ) t (1-x) ≤ 1/2
    ∧ cF (1-θ) t (dd (1-θ) t (1-x)) = x - θ
    ∧ Vs θ t x = wd t (dd (1-θ) t (1-x)) ∧ Ws θ t x = -2 * dd (1-θ) t (1-x)
    ∧ Ws θ t x - Vs θ t x ≤ -((x-θ)/2) := by
  obtain ⟨tl, tu, s1, s2, s3⟩ := tw P ht
  have h0 := P.h0
  have L4 := P.L4
  have θl := P.θl
  have θ1 := P.θ1
  have Pt : Par (1-θ) t := ⟨by linarith, by linarith, by linarith, tu⟩
  set L := Lc θ with hLd
  have L0 : 0 < L := by linarith
  have h2 : 0 < h^2 := pow_pos h0 2
  have K : Kc θ = 40000*L^2 := by unfold Kc; rw [← hLd]; ring
  have κ0 : 0 < Kc θ*h^2 := by rw [K]; positivity
  have xθ : θ < x := by linarith
  have x' : -1 < 1-x := by linarith
  obtain ⟨d0, _, e⟩ := dd_spec Pt x' (show 1-x < 1-θ by linarith)
  have d1 : dd (1-θ) t (1-x) ≤ 1/2 := (dd_le Pt (by linarith : 0 ≤ 1-x)).trans (by linarith)
  set d := dd (1-θ) t (1-x) with hd
  have e' : cF (1-θ) t d = x - θ := by rw [e]; ring
  have c := cF_expand (1-θ) t d
  rw [e'] at c
  have a2n : 0 ≤ d^2*(4*t-4*t^2*(1-θ)) := mul_nonneg (sq_nonneg d) Pt.c2
  have a3n : 0 ≤ 4*t^2*d^3 := mul_nonneg (by positivity) (pow_nonneg d0.le 3)
  have up : d ≤ 2*L*(x-θ) := by
    have m := mul_le_mul_of_nonneg_left s3 d0.le
    have k : d*(1/(2*L)) ≤ x-θ := by linarith
    have := mul_le_mul_of_nonneg_left k (show 0 ≤ 2*L by linarith)
    have e2 : 2*L*(d*(1/(2*L))) = d := by field_simp
    linarith
  have lo : (x-θ)/3 ≤ d := by
    have a1 : d*(1-4*t*(1-θ)) ≤ d := by
      have := mul_nonneg d0.le (show 0 ≤ 4*t*(1-θ) from mul_nonneg (by linarith) (by linarith))
      linarith
    have d2 : d^2 ≤ d*(1/2) := by
      rw [pow_two]; exact mul_le_mul_of_nonneg_left d1 d0.le
    have a2 : d^2*(4*t-4*t^2*(1-θ)) ≤ d*(1/2)*2 := by
      have : 4*t-4*t^2*(1-θ) ≤ 2 := by
        have := mul_nonneg (sq_nonneg t) (show 0 ≤ 1-θ by linarith)
        linarith
      exact (mul_le_mul_of_nonneg_left this (sq_nonneg d)).trans
        (mul_le_mul_of_nonneg_right d2 (by norm_num))
    have a3 : 4*t^2*d^3 ≤ d*(1/2)*(1/2) := by
      have k : 4*t^2 ≤ 1 := by
        have := pow_le_pow_left₀ (by linarith : 0 ≤ t) tu 2
        norm_num at this; linarith
      have d3 : d^3 ≤ d*(1/2)*(1/2) := by
        have := mul_le_mul d2 d1 d0.le (by positivity)
        linarith [show d^3 = d^2*d by ring]
      have := mul_le_mul k d3 (pow_nonneg d0.le 3) (by norm_num : (0:ℝ) ≤ 1)
      linarith
    linarith
  have nx : ¬ x ≤ θ := not_le.2 xθ
  have Vv : Vs θ t x = wd t d := by simp only [Vs, if_neg nx, pf, ← hd, wd]
  have Ww : Ws θ t x = -2 * d := by simp only [Ws, if_neg nx, ← hd]
  refine ⟨lo, up, d1, e', Vv, Ww, ?_⟩
  have den : 0 < 1+2*t*d := by
    have := mul_nonneg (show 0 ≤ 2*t by linarith) d0.le; linarith
  have Z : Ws θ t x - Vs θ t x = -(4*d/(1+2*t*d)) := by rw [Vv, Ww]; unfold wd; ring
  have big : 2*d ≤ 4*d/(1+2*t*d) := by
    rw [le_div_iff₀ den]
    have : t*d ≤ 1/2 := by
      have := mul_le_mul tu d1 d0.le (by norm_num : (0:ℝ) ≤ 1/2)
      linarith
    have := mul_le_mul_of_nonneg_left (show 1+2*t*d ≤ 2 by linarith) (show 0 ≤ 2*d by linarith)
    linarith
  rw [Z]; linarith

lemma wd_lip {t a b : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) (hb : 0 ≤ b) : |wd t a - wd t b| ≤ 2*|a-b| := by
  rw [wd_sub ht ha hb, abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have p : 1 ≤ (1+2*t*a)*(1+2*t*b) := by
    have x : 1 ≤ 1+2*t*a := by have := mul_nonneg ht ha; linarith
    have y : 1 ≤ 1+2*t*b := by have := mul_nonneg ht hb; linarith
    have := mul_le_mul x y zero_le_one (by linarith)
    linarith
  have q : 4/((1+2*t*a)*(1+2*t*b)) ≤ 4 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have r : 0 ≤ 4/((1+2*t*a)*(1+2*t*b)) := div_nonneg (by norm_num) (by linarith)
  rw [abs_le]; constructor <;> linarith

/-- on each exterior side the branch is Lipschitz -/
lemma br_lip (P : HT θ h) {t x y : ℝ} (ht : t ∈ Icc (t0 θ h) (T2 θ h)) (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (hy : 0 ≤ y) (hy1 : y ≤ 1)
    (side : (x ≤ θ - Kc θ*h^2/2 ∧ y ≤ θ - Kc θ*h^2/2)
      ∨ (θ + Kc θ*h^2/2 ≤ x ∧ θ + Kc θ*h^2/2 ≤ y)) :
    |Vs θ t x - Vs θ t y| ≤ 4/h*|x-y| ∧ |Ws θ t x - Ws θ t y| ≤ 4/h*|x-y| := by
  obtain ⟨tl, tu, s1, s2, s3⟩ := tw P ht
  have h0 := P.h0
  have h20 := P.h20
  have L4 := P.L4
  have Lh := P.Lh
  have θl := P.θl
  have θ1 := P.θ1
  have t00 : 0 ≤ t := by linarith
  set L := Lc θ with hLd
  have L0 : 0 < L := by linarith
  have hi : (0:ℝ) < 4/h := by positivity
  have key : ∀ d e u v σ : ℝ, 0 < σ → σ ≤ Sl v t d e → cF v t d - cF v t e = u → |d-e| ≤ |u|/σ := by
    intro d e u v σ σ0 hσ hu
    rw [cF_sub] at hu
    rw [le_div_iff₀ σ0, ← hu, abs_mul, abs_of_pos (lt_of_lt_of_le σ0 hσ)]
    exact mul_le_mul_of_nonneg_left hσ (abs_nonneg _)
  have fin : ∀ d e σ : ℝ, 0 ≤ d → 0 ≤ e → |d-e| ≤ |x-y|/σ → h ≤ σ →
      |wd t d - wd t e| ≤ 4/h*|x-y| ∧ |-2*d - -2*e| ≤ 4/h*|x-y| := by
    intro d e σ d0 e0 de σh
    have σ0 : 0 < σ := lt_of_lt_of_le h0 σh
    have a : |d-e| ≤ |x-y|/h := de.trans (div_le_div_of_nonneg_left (abs_nonneg _) h0 σh)
    have b : 2*(|x-y|/h) ≤ 4/h*|x-y| := by
      have : 0 ≤ |x-y|/h := div_nonneg (abs_nonneg _) h0.le
      have e2 : 4/h*|x-y| = 4*(|x-y|/h) := by ring
      linarith
    constructor
    · exact (wd_lip t00 d0 e0).trans (by linarith)
    · have : |-2*d - -2*e| = 2*|d-e| := by
        rw [show -2*d - -2*e = -2*(d-e) by ring, abs_mul, abs_neg, abs_two]
      linarith
  rcases side with ⟨fx, fy⟩ | ⟨fx, fy⟩
  · have a := br_left P ht hx fx
    have b := br_left P ht hy fy
    rw [← hLd] at a b
    have a0 : 0 ≤ dd θ t x := le_trans (by positivity) a.1
    have b0 : 0 ≤ dd θ t y := le_trans (by positivity) b.1
    have Pt : Par θ t := ⟨by linarith, θ1.le, t00, tu⟩
    have sl : h ≤ Sl θ t (dd θ t x) (dd θ t y) := by
      unfold Sl
      have c : 48/100 ≤ 4*t-4*t^2*θ := by
        have k : t*θ ≤ 1/2 := by
          have := mul_le_mul tu θ1.le (show 0 ≤ θ by linarith) (by norm_num : (0:ℝ) ≤ 1/2)
          linarith
        have := mul_le_mul_of_nonneg_left k t00
        linarith
      have s : 100*(L*h) ≤ dd θ t x + dd θ t y := by linarith [a.1, b.1]
      have m := mul_le_mul c s (by positivity) (by linarith : (0:ℝ) ≤ 4*t-4*t^2*θ)
      have n : 0 ≤ 4*t^2*((dd θ t x)^2+dd θ t x*dd θ t y+(dd θ t y)^2) := by positivity
      have q : h*4 ≤ h*L := mul_le_mul_of_nonneg_left L4 h0.le
      linarith
    have de := key (dd θ t x) (dd θ t y) (y-x) θ h h0 sl (by rw [a.2.2.1, b.2.2.1]; ring)
    rw [abs_sub_comm y] at de
    have f := fin _ _ h a0 b0 de le_rfl
    rw [a.2.2.2.1, b.2.2.2.1, a.2.2.2.2.1, b.2.2.2.2.1]
    exact ⟨f.2, f.1⟩
  · have a := br_right P ht hx1 fx
    have b := br_right P ht hy1 fy
    rw [← hLd] at a b
    have h2 : 0 < h^2 := pow_pos h0 2
    have K0 : 0 ≤ Kc θ*h^2 := mul_nonneg (sq_nonneg _) h2.le
    have a0 : 0 ≤ dd (1-θ) t (1-x) := le_trans (by linarith) a.1
    have b0 : 0 ≤ dd (1-θ) t (1-y) := le_trans (by linarith) b.1
    have Pt : Par (1-θ) t := ⟨by linarith, by linarith, t00, tu⟩
    have σ0 : (0:ℝ) < 1/(2*L) := by positivity
    have sl : 1/(2*L) ≤ Sl (1-θ) t (dd (1-θ) t (1-x)) (dd (1-θ) t (1-y)) :=
      s3.trans (Sl_ge0 Pt a0 b0)
    have de := key _ _ (x-y) (1-θ) _ σ0 sl (by rw [a.2.2.2.1, b.2.2.2.1]; ring)
    have hσ : h ≤ 1/(2*L) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    have f := fin _ _ _ a0 b0 de hσ
    rw [a.2.2.2.2.1, b.2.2.2.2.1, a.2.2.2.2.2.1, b.2.2.2.2.2.1]
    exact ⟨f.1, f.2⟩

/-- the consequences of the exterior estimate -/
structure Ext (M : ℕ) (θ h C : ℝ) (s : Sol M θ (T2 θ h)) (t : ℝ) : Prop where
  left : ∀ i ≤ M, (i:ℝ)/M ≤ θ - Kc θ*h^2/2 → qR s i t = 0 ∧ s.V i t ≤ -(50*Lc θ*h)
  right : ∀ i ≤ M, θ + Kc θ*h^2/2 ≤ (i:ℝ)/M → pR s i t = 0 ∧ -(C/M) ≤ s.V i t
  near : ∀ i ≤ M, θ + Kc θ*h^2/2 ≤ (i:ℝ)/M → (i:ℝ)/M ≤ θ + Kc θ*h^2 →
    |s.V i t| ≤ 200000*(Lc θ)^3*h^2 + C/M ∧ |s.V i t + s.W i t| ≤ h^2/2 + C/M
  grad : ∀ i, i+1 ≤ M →
    ((((i+1 : ℕ):ℝ))/M ≤ θ - Kc θ*h^2/2 ∨ θ + Kc θ*h^2/2 ≤ (i:ℝ)/M) →
    |ga (fun j => s.V j t) i| ≤ C/M ∧ |gb (fun j => s.W j t) i| ≤ C/M

lemma ext_facts (P : HT θ h) : ∃ C, 0 ≤ C ∧ ∀ᶠ M : ℕ in atTop, ∀ s : Sol M θ (T2 θ h),
    ∀ t ∈ Icc (t0 θ h) (T2 θ h), Ext M θ h C s t := by
  obtain ⟨C, C0, EA⟩ := ext_acc P
  have h0 := P.h0
  have h20 := P.h20
  have L4 := P.L4
  have L2h := P.L2h
  have θl := P.θl
  have θ1 := P.θ1
  have h2 : 0 < h^2 := pow_pos h0 2
  set L := Lc θ with hLd
  have L0 : 0 < L := by linarith
  have K : Kc θ = 40000*L^2 := by unfold Kc; rw [← hLd]; ring
  have κ0 : 0 < Kc θ*h^2 := by rw [K]; positivity
  set C' := 2*C + 4/h with hC'
  have hinv : (0:ℝ) ≤ 4/h := by positivity
  have C'0 : 0 ≤ C' := by rw [hC']; linarith
  have CC' : C ≤ C' := by rw [hC']; linarith
  have ev1 : ∀ D : ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ M : ℕ in atTop, D/M ≤ ε := by
    intro D ε εpos
    filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat D).eventually (gt_mem_nhds εpos)] with M hM
    exact hM.le
  have eps : 0 < min (h*1) (Kc θ*h^2/16) := lt_min (by linarith) (by linarith)
  refine ⟨C', C'0, ?_⟩
  filter_upwards [EA, ev1 C _ eps, eventually_ge_atTop 8] with M ea Cs M8 s t ht
  have M0 : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have Mne : (M:ℝ) ≠ 0 := M0.ne'
  have Ch : C/M ≤ h := by
    have := Cs.trans (min_le_left _ _); linarith
  have Cκ : C/M ≤ Kc θ*h^2/16 := Cs.trans (min_le_right _ _)
  have CM : C/M ≤ C'/M := div_le_div_of_nonneg_right CC' M0.le
  have x0 : ∀ i : ℕ, (0:ℝ) ≤ (i:ℝ)/M := fun i => by positivity
  have x1 : ∀ i ≤ M, (i:ℝ)/M ≤ 1 := fun i hi =>
    div_le_one_of_le₀ (by exact_mod_cast hi) M0.le
  have val : ∀ i ≤ M, Kc θ*h^2/2 ≤ |(i:ℝ)/M - θ| →
      |s.V i t - Vs θ t ((i:ℝ)/M)| ≤ C/M ∧ |s.W i t - Ws θ t ((i:ℝ)/M)| ≤ C/M :=
    fun i hi far => ea s t ht i hi far
  have farL : ∀ i : ℕ, (i:ℝ)/M ≤ θ - Kc θ*h^2/2 → Kc θ*h^2/2 ≤ |(i:ℝ)/M - θ| := fun i hx => by
    rw [abs_of_nonpos (by linarith)]; linarith
  have farR : ∀ i : ℕ, θ + Kc θ*h^2/2 ≤ (i:ℝ)/M → Kc θ*h^2/2 ≤ |(i:ℝ)/M - θ| := fun i hx => by
    rw [abs_of_nonneg (by linarith)]; linarith
  constructor
  · intro i hi hx
    have b := br_left P ht (x0 i) hx
    rw [← hLd] at b
    have v := val i hi (farL i hx)
    have v1 := abs_le.1 v.1
    have v2 := abs_le.1 v.2
    have Lh4 : 4*h ≤ L*h := mul_le_mul_of_nonneg_right L4 h0.le
    constructor
    · refine pos_of_nonpos ?_
      linarith [b.2.2.2.2.2]
    · rw [b.2.2.2.1] at v1
      linarith [b.1, v1.2]
  · intro i hi hx
    have b := br_right P ht (x1 i hi) hx
    rw [← hLd] at b
    have v := val i hi (farR i hx)
    have v1 := abs_le.1 v.1
    have v2 := abs_le.1 v.2
    constructor
    · refine pos_of_nonpos ?_
      linarith [b.2.2.2.2.2.2]
    · have d0 : 0 ≤ dd (1-θ) t (1-(i:ℝ)/M) := le_trans (by linarith) b.1
      have d1 := b.2.2.1
      have t2 := (tw P ht).2.1
      have t00 : 0 ≤ t := le_trans (by norm_num) (tw P ht).1
      have V0 : 0 ≤ Vs θ t ((i:ℝ)/M) := by
        rw [b.2.2.2.2.1]
        set d := dd (1-θ) t (1-(i:ℝ)/M)
        have den : 0 < 1+2*t*d := by
          have := mul_nonneg (show 0 ≤ 2*t by linarith) d0; linarith
        have e : wd t d = 2*d*(1 - 2*t*d)/(1+2*t*d) := by unfold wd; field_simp; ring
        rw [e]
        have : t*d ≤ 1/4 := by
          have := mul_le_mul t2 d1 d0 (by norm_num : (0:ℝ) ≤ 1/2)
          linarith
        exact div_nonneg (mul_nonneg (by linarith) (by linarith)) den.le
      linarith [v1.1]
  · intro i hi hx hx'
    have b := br_right P ht (x1 i hi) hx
    rw [← hLd] at b
    have v := val i hi (farR i hx)
    have d0 : 0 ≤ dd (1-θ) t (1-(i:ℝ)/M) := le_trans (by linarith) b.1
    have t2 := (tw P ht).2.1
    have t00 : 0 ≤ t := le_trans (by norm_num) (tw P ht).1
    have dub : dd (1-θ) t (1-(i:ℝ)/M) ≤ 80000*L^3*h^2 := by
      refine b.2.1.trans ?_
      have e : 80000*L^3*h^2 = 2*L*(Kc θ*h^2) := by rw [K]; ring
      rw [e]
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    set d := dd (1-θ) t (1-(i:ℝ)/M) with hd
    have den : 1 ≤ 1+2*t*d := by
      have := mul_nonneg (show 0 ≤ 2*t by linarith) d0; linarith
    have Vv : |Vs θ t ((i:ℝ)/M)| ≤ 2*d := by
      rw [b.2.2.2.2.1]
      have a := wd_lip t00 d0 le_rfl
      rw [wd_zero, sub_zero, sub_zero, abs_of_nonneg d0] at a
      exact a
    have Lh3 : 0 ≤ L^3*h^2 := by positivity
    constructor
    · have a := abs_sub_abs_le_abs_sub (s.V i t) (Vs θ t ((i:ℝ)/M))
      have v1 := v.1
      linarith
    · have S : Vs θ t ((i:ℝ)/M) + Ws θ t ((i:ℝ)/M) = -(8*t*d^2/(1+2*t*d)) := by
        rw [b.2.2.2.2.1, b.2.2.2.2.2.1]; unfold wd
        have : 1+2*t*d ≠ 0 := by linarith
        field_simp; ring
      have S1 : |Vs θ t ((i:ℝ)/M) + Ws θ t ((i:ℝ)/M)| ≤ h^2/2 := by
        rw [S, abs_neg, abs_of_nonneg (div_nonneg (mul_nonneg (by linarith) (sq_nonneg d)) (by linarith))]
        have a : 8*t*d^2/(1+2*t*d) ≤ 4*d^2 := by
          rw [div_le_iff₀ (by linarith)]
          have m := mul_le_mul_of_nonneg_right (show 8*t ≤ 4 by linarith) (sq_nonneg d)
          have n := mul_le_mul_of_nonneg_left den (show 0 ≤ 4*d^2 by positivity)
          linarith
        have d2 : d^2 ≤ (80000*L^3*h^2)^2 := pow_le_pow_left₀ d0 dub 2
        have e : (80000*L^3*h^2)^2 = 6400000000*(L^6*h^2)*h^2 := by ring
        have s : L^6*h^2 ≤ 1/10^30 := by
          have s1 : L^3*h ≤ 1/10^19 := by
            have := P.smk (k := 3) (by norm_num)
            rw [← hLd] at this
            have : 1-θ ≤ 1 := by linarith
            linarith
          have s0 : 0 ≤ L^3*h := by positivity
          have := pow_le_pow_left₀ s0 s1 2
          have e2 : (L^3*h)^2 = L^6*h^2 := by ring
          rw [e2] at this
          exact this.trans (by norm_num)
        have s' := mul_le_mul_of_nonneg_right s h2.le
        linarith
      have v1 := abs_le.1 v.1
      have v2 := abs_le.1 v.2
      have S2 := abs_le.1 S1
      have CC : 2*(C/M) ≤ C'/M := by
        have e : 2*(C/M) = 2*C/M := by ring
        rw [e]
        exact div_le_div_of_nonneg_right (by rw [hC']; linarith) M0.le
      rw [abs_le]; constructor <;> linarith [v1.1, v1.2, v2.1, v2.2, S2.1, S2.2]
  · intro i hi side
    have iM : i ≤ M := by omega
    have xs : (i:ℝ)/M ≤ (((i+1 : ℕ):ℝ))/M :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ i) M0.le
    have dx : |(((i+1 : ℕ):ℝ))/M - (i:ℝ)/M| = 1/M := by
      rw [show (((i+1 : ℕ)):ℝ)/M - (i:ℝ)/M = 1/M by push_cast; ring, abs_of_pos (by positivity)]
    have sd : (((((i+1 : ℕ):ℝ))/M ≤ θ - Kc θ*h^2/2 ∧ (i:ℝ)/M ≤ θ - Kc θ*h^2/2)
        ∨ (θ + Kc θ*h^2/2 ≤ (((i+1 : ℕ):ℝ))/M ∧ θ + Kc θ*h^2/2 ≤ (i:ℝ)/M)) := by
      rcases side with s1 | s1
      · exact Or.inl ⟨s1, by linarith⟩
      · exact Or.inr ⟨by linarith, s1⟩
    have l := br_lip P ht (x0 (i+1)) (x1 (i+1) hi) (x0 i) (x1 i iM) sd
    rw [dx, mul_one_div] at l
    have v : ∀ j, j = i ∨ j = i+1 →
        |s.V j t - Vs θ t ((j:ℝ)/M)| ≤ C/M ∧ |s.W j t - Ws θ t ((j:ℝ)/M)| ≤ C/M := by
      intro j hj
      have jM : j ≤ M := by omega
      refine val j jM ?_
      rcases sd with ⟨s1, s2⟩ | ⟨s1, s2⟩
      · rcases hj with rfl | rfl
        · exact farL _ s2
        · exact farL _ s1
      · rcases hj with rfl | rfl
        · exact farR _ s2
        · exact farR _ s1
    have v0 := v i (Or.inl rfl)
    have v1 := v (i+1) (Or.inr rfl)
    have e : C'/M = 4/h/M + 2*(C/M) := by rw [hC']; ring
    have a1 := abs_le.1 v0.1
    have a2 := abs_le.1 v0.2
    have b1 := abs_le.1 v1.1
    have b2 := abs_le.1 v1.2
    have l1 := abs_le.1 l.1
    have l2 := abs_le.1 l.2
    unfold ga gb
    constructor
    · rw [abs_le]; constructor <;> linarith [a1.1, a1.2, b1.1, b1.2, l1.1, l1.2]
    · rw [abs_le]; constructor <;> linarith [a2.1, a2.2, b2.1, b2.2, l2.1, l2.2]

/-! ## R4: Lemma 2 -/

noncomputable def Qc (θ : ℝ) : ℝ := 10^18*(Lc θ)^4

/-- what Lemma 1 gives on the sites a..b -/
structure Lem1 (M : ℕ) (θ h : ℝ) (s : Sol M θ (T2 θ h)) (t : ℝ) (a b : ℕ) (A B : ℕ → ℝ) : Prop where
  A0 : ∀ i ∈ Finset.Icc a b, 0 ≤ A i
  err : ∑ i ∈ Finset.Icc a b,
    (|ga (fun j => s.V j t) i - A i| + |gb (fun j => s.W j t) (i-1) - B i|) ≤ 10^15*(Lc θ)^4*h^3
  diff : ∑ i ∈ Finset.Icc a b, |A i - B i| ≤ 30000000*(mu θ h)^2

lemma lemma2 (P : HT θ h) {M : ℕ} {s : Sol M θ (T2 θ h)} {t C : ℝ} (E : Ext M θ h C s t)
    {i0 i1 : ℕ} {A B : ℕ → ℝ} (L1 : Lem1 M θ h s t (i0-1) (i1+1) A B)
    (C0 : 0 ≤ C) (CM : C/M ≤ h^3) (i01 : 1 ≤ i0) (ii : i0 ≤ i1) (i1M : i1+1 ≤ M)
    (x1a : θ + Kc θ*h^2/2 ≤ (i1:ℝ)/M) (x1b : ((i1+1 : ℕ):ℝ)/M ≤ θ + Kc θ*h^2) :
    ∀ i, i0 - 1 ≤ i → i ≤ i1 →
      qR s i t ≤ Qc θ*h^2
      ∧ |pR s i t + 2 * s.V i t + ga (fun j => s.V j t) i| ≤ Qc θ*h^2
      ∧ -(10^15*(Lc θ)^4*h^3) ≤ ga (fun j => s.V j t) i
      ∧ s.V i t ≤ Qc θ*h^2 := by
  have h0 := P.h0
  have h20 := P.h20
  have L4 := P.L4
  have h2 : 0 < h^2 := pow_pos h0 2
  set L := Lc θ with hLd
  have L0 : 0 < L := by linarith
  set a : ℕ → ℝ := fun i => ga (fun j => s.V j t) i with ha
  set b : ℕ → ℝ := fun i => gb (fun j => s.W j t) (i-1) with hb
  set S : ℕ → ℝ := fun i => s.V (i+1) t + s.W i t with hS
  set e1 : ℝ := 10^15*L^4*h^3 with he1
  have e10 : 0 ≤ e1 := by rw [he1]; positivity
  have X : 0 ≤ L^4*h^2 := by positivity
  have L4h : L^4*h ≤ 1/10^19 := by
    have := P.smk (k := 4) (by norm_num)
    rw [← hLd] at this
    have : 1-θ ≤ 1 := by have := P.θl; linarith
    linarith
  have e1s : e1 ≤ h^2 := by
    have e : e1 = 10^15*(L^4*h)*h^2 := by rw [he1]; ring
    have a1 : 10^15*(L^4*h) ≤ 1 := by linarith
    rw [e]; exact mul_le_of_le_one_left h2.le a1
  have h32 : h^3 ≤ h^2 := pow_le_pow_of_le_one h0.le (by linarith) (by norm_num)
  have h2X : h^2 ≤ L^4*h^2 := le_mul_of_one_le_left h2.le (one_le_pow₀ (by linarith))
  have X3 : L^3*h^2 ≤ L^4*h^2 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by norm_num)) h2.le
  have part : ∀ i, i0 - 1 ≤ i → ∀ f : ℕ → ℝ, (∀ j, 0 ≤ f j) →
      ∑ j ∈ Finset.Ico (i+1) (i1+1), f j ≤ ∑ j ∈ Finset.Icc (i0-1) (i1+1), f j := by
    intro i hi f f0
    refine sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) (fun j _ _ => f0 j)
    rw [Finset.mem_Ico] at hj
    rw [Finset.mem_Icc]; omega
  have errsum : ∀ i, i0 - 1 ≤ i → ∑ j ∈ Finset.Ico (i+1) (i1+1), (|a j - A j| + |b j - B j|) ≤ e1 :=
    fun i hi => (part i hi (fun j => |a j - A j| + |b j - B j|)
      (fun j => add_nonneg (abs_nonneg _) (abs_nonneg _))).trans L1.err
  -- the increments of V_{i+1}+W_i
  have tel : ∀ m i, i + m = i1 → S i = S i1 - ∑ j ∈ Finset.Ico (i+1) (i1+1), (a j - b j) := by
    intro m
    induction m with
    | zero =>
      intro i hi
      have : i = i1 := by omega
      subst this; simp
    | succ m ih =>
      intro i hi
      have r := ih (i+1) (by omega)
      have e : S (i+1) - S i = a (i+1) - b (i+1) := by
        simp only [hS, ha, hb, ga, gb, Nat.add_sub_cancel]; ring
      rw [Finset.sum_eq_sum_Ico_succ_bot (show i+1 < i1+1 by omega)]
      linarith
  have x1' : θ + Kc θ*h^2/2 ≤ ((i1+1 : ℕ):ℝ)/M := x1a.trans
    (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ i1) (Nat.cast_nonneg _))
  have x1c : (i1:ℝ)/M ≤ θ + Kc θ*h^2 := le_trans
    (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ i1) (Nat.cast_nonneg _)) x1b
  have n0 := E.near i1 (by omega) x1a x1c
  have n1 := E.near (i1+1) i1M x1' x1b
  have g1 := E.grad i1 i1M (Or.inr x1a)
  rw [← hLd] at n0 n1
  have anchor : |S i1| ≤ 3*h^2 := by
    have e : S i1 = (s.V i1 t + s.W i1 t) + a i1 := by simp only [hS, ha, ga]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have u := n0.2
    have v : |a i1| ≤ C/M := g1.1
    linarith
  have top : |s.V (i1+1) t| ≤ 200001*(L^4*h^2) := by
    have := n1.1
    linarith
  intro i hi hi'
  have qc : Qc θ*h^2 = 10^18*(L^4*h^2) := by unfold Qc; rw [← hLd]; ring
  have mu2 : 30000000*(mu θ h)^2 = 243000000000000000*(L^4*h^2) := by unfold mu; rw [← hLd]; ring
  have Sb : |S i| ≤ 300000000000000000*(L^4*h^2) := by
    rw [tel (i1-i) i (by omega)]
    refine (abs_sub _ _).trans ?_
    have s1 : |∑ j ∈ Finset.Ico (i+1) (i1+1), (a j - b j)| ≤ e1 + 30000000*(mu θ h)^2 := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have t1 : ∀ j ∈ Finset.Ico (i+1) (i1+1), |a j - b j| ≤ (|a j - A j| + |b j - B j|) + |A j - B j| := by
        intro j _
        have e : a j - b j = ((a j - A j) - (b j - B j)) + (A j - B j) := by ring
        rw [e]
        exact (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      refine (sum_le_sum t1).trans ?_
      rw [sum_add_distrib]
      exact add_le_add (errsum i hi) ((part i hi (fun j => |A j - B j|) (fun _ => abs_nonneg _)).trans L1.diff)
    rw [mu2] at s1
    linarith
  have Vup : s.V (i+1) t ≤ 200001*(L^4*h^2) + e1 := by
    have tele : ∑ j ∈ Finset.Ico (i+1) (i1+1), a j = s.V (i1+1) t - s.V (i+1) t :=
      Finset.sum_Ico_sub (fun j => s.V j t) (by omega)
    have low : -e1 ≤ ∑ j ∈ Finset.Ico (i+1) (i1+1), a j := by
      have t1 : ∀ j ∈ Finset.Ico (i+1) (i1+1), -(|a j - A j| + |b j - B j|) ≤ a j := by
        intro j hj
        rw [Finset.mem_Ico] at hj
        have A0 := L1.A0 j (Finset.mem_Icc.2 (by omega))
        have := (abs_le.1 (le_refl (|a j - A j|))).1
        have := abs_nonneg (b j - B j)
        linarith
      have := sum_le_sum t1
      rw [sum_neg_distrib] at this
      linarith [errsum i hi]
    have := (abs_le.1 top).2
    linarith
  have alow : -e1 ≤ a i := by
    have A0 := L1.A0 i (Finset.mem_Icc.2 (by omega))
    have one := single_le_sum (f := fun j => |a j - A j| + |b j - B j|)
      (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
      (Finset.mem_Icc.2 (show i0-1 ≤ i ∧ i ≤ i1+1 by omega))
    have := one.trans L1.err
    have := (abs_le.1 (le_refl (|a i - A i|))).1
    have := abs_nonneg (b i - B i)
    linarith
  have Vi : s.V (i+1) t = s.V i t + a i := by simp only [ha, ga]; ring
  have Zi : s.W i t - s.V i t = S i - 2 * s.V (i+1) t + a i := by simp only [hS]; linarith
  have q : qR s i t ≤ 400000000000000000*(L^4*h^2) := by
    unfold qR qz
    refine max_le ?_ (by linarith)
    have := (abs_le.1 Sb).1
    linarith
  have q0 : 0 ≤ qR s i t := pos_nonneg _
  have pq : pR s i t - qR s i t = s.W i t - s.V i t := by
    unfold pR qR pz qz pos
    rcases le_total (s.W i t - s.V i t) 0 with c | c
    · rw [max_eq_right c, max_eq_left (by linarith)]; ring
    · rw [max_eq_left c, max_eq_right (by linarith)]; ring
  refine ⟨by rw [qc]; linarith, ?_, alow, by rw [qc]; linarith⟩
  have e : pR s i t + 2 * s.V i t + a i = qR s i t + S i := by
    have : s.V (i+1) t = s.V i t + a i := Vi
    linarith
  change |pR s i t + 2 * s.V i t + a i| ≤ _
  rw [e, qc]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg q0]
  linarith

end Lin.Tilt

/-! ### Part 10 -/
set_option linter.all false
set_option maxHeartbeats 1000000

namespace Lin.Tilt

open Set Real Finset Filter
open scoped Topology

variable {θ h : ℝ}

/-! ## R5: the entropy argument -/

noncomputable def Hq (c u : ℝ) : ℝ := (pos (u-c))^2 * (3*u^2 + 2*u*c + c^2) / 12
/-- second entropy flux, R' = u^2 eta' -/
noncomputable def Rf (a u : ℝ) : ℝ := 16 * (Hq a u - 2 * Hq (a+1/4) u + Hq (a+1/2) u)

lemma Hq_deriv (c u : ℝ) : HasDerivAt (Hq c) (u^2 * pos (u-c)) u := by
  have a := hasDerivAt_posSq_sub c u
  have b : HasDerivAt (fun y : ℝ => 3*y^2 + 2*y*c + c^2) (6*u + 2*c) u := by
    have := (((hasDerivAt_pow 2 u).const_mul 3).add (((hasDerivAt_id u).const_mul 2).mul_const c)).add_const (c^2)
    simp only [id] at this
    refine this.congr_deriv ?_
    push_cast; ring
  have d := (a.mul b).div_const 12
  refine d.congr_deriv ?_
  unfold pos
  rcases le_total (u-c) 0 with z | z
  · rw [max_eq_right z]; ring
  · rw [max_eq_left z]; ring

lemma Rf_deriv (a u : ℝ) : HasDerivAt (Rf a) (u^2 * etaD a u) u := by
  have := (((Hq_deriv a u).sub ((Hq_deriv (a+1/4) u).const_mul 2)).add (Hq_deriv (a+1/2) u)).const_mul 16
  refine this.congr_deriv ?_
  simp only [etaD, sub_add_eq_sub_sub]; ring

lemma Rf_low {a u : ℝ} (h : u ≤ a) : Rf a u = 0 := by
  unfold Rf Hq
  rw [pos_of_nonpos (by linarith : u-a ≤ 0), pos_of_nonpos (by linarith : u-(a+1/4) ≤ 0),
    pos_of_nonpos (by linarith : u-(a+1/2) ≤ 0)]; ring

lemma Rf_high {a u : ℝ} (h : a+1/2 ≤ u) : Rf a u = (a+1/4)^2 + 1/96 := by
  unfold Rf Hq
  rw [pos_of_nonneg (by linarith : 0 ≤ u-a), pos_of_nonneg (by linarith : 0 ≤ u-(a+1/4)),
    pos_of_nonneg (by linarith : 0 ≤ u-(a+1/2))]; ring

lemma eta_lip (a x y : ℝ) : |eta a x - eta a y| ≤ 4*|x-y| := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := univ) (C := 4) (x := y) (y := x)
    (fun u _ => (eta_deriv a u).hasDerivWithinAt)
    (fun u _ => by rw [Real.norm_eq_abs]; exact etaD_abs a u) convex_univ (mem_univ _) (mem_univ _)
  simpa only [Real.norm_eq_abs] using this

/-- the defect of the entropy flux over one jump -/
lemma flux_defect (a x y U : ℝ) (hx : |x| ≤ U) (hy : |y| ≤ U) :
    |etaD a y * (y^2 - x^2)/2 - (Qf a y - Qf a x)| ≤ 16*U*(y-x)^2 := by
  set g : ℝ → ℝ := fun w => Qf a w - etaD a y * w^2/2 with hg
  have U0 : 0 ≤ U := le_trans (abs_nonneg _) hx
  have dg : ∀ w ∈ uIcc x y, HasDerivWithinAt g (w * etaD a w - etaD a y * w) (uIcc x y) w := by
    intro w _
    have a1 := (Qf_deriv a w)
    have a2 := ((hasDerivAt_pow 2 w).const_mul (etaD a y)).div_const 2
    refine (a1.sub a2).hasDerivWithinAt.congr_deriv ?_
    push_cast; ring
  have bd : ∀ w ∈ uIcc x y, ‖w * etaD a w - etaD a y * w‖ ≤ 16*|y-x| * U := by
    intro w hw
    have wU : |w| ≤ U := by
      have X := abs_le.1 hx
      have Y := abs_le.1 hy
      rw [abs_le]
      rcases Set.mem_uIcc.1 hw with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> constructor <;> linarith
    have wy : |w-y| ≤ |y-x| := by
      have e : |w-y| = |y-w| := abs_sub_comm _ _
      rw [e]
      exact abs_sub_right_of_mem_uIcc hw
    rw [Real.norm_eq_abs, show w * etaD a w - etaD a y * w = (etaD a w - etaD a y) * w by ring, abs_mul]
    refine mul_le_mul ((etaD_lip a w y).trans (by linarith)) wU (abs_nonneg _) (by positivity)
  have := (convex_uIcc x y).norm_image_sub_le_of_norm_hasDerivWithin_le dg bd left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
  have e : etaD a y * (y^2 - x^2)/2 - (Qf a y - Qf a x) = -(g y - g x) := by
    simp only [hg]; ring
  rw [e, abs_neg]
  refine this.trans (le_of_eq ?_)
  have : |y-x| * |y-x| = (y-x)^2 := by rw [← pow_two, sq_abs]
  rw [← this]; ring

noncomputable def a1 (θ : ℝ) : ℝ := θ^2 - 1/4
noncomputable def a2 (θ : ℝ) : ℝ := 3*θ^2 - 1/4

lemma a_facts (P : HT θ h) : 1/(2*Lc θ) ≤ a1 θ ∧ 0 ≤ a1 θ ∧ a1 θ + 1/2 ≤ a2 θ ∧ a2 θ + 1/2 ≤ 4
    ∧ 0 ≤ a2 θ := by
  have θl := P.θl
  have θ1 := P.θ1
  have gap := P.gap
  have L4 := P.L4
  have s : 1/4 ≤ θ^2 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) θl.le 2
    norm_num at this; linarith
  have s1 : θ^2 ≤ 1 := pow_le_one₀ (by linarith) θ1.le
  have low : 1/(2*Lc θ) ≤ a1 θ := by
    unfold a1
    have e : θ^2 - 1/4 = (2*θ-1)*(2*θ+1)/4 := by ring
    rw [e, div_le_iff₀ (by linarith : 0 < 2*Lc θ)]
    have m := mul_le_mul gap (show 2 ≤ 2*θ+1 by linarith) (by norm_num)
      (mul_nonneg (show 0 ≤ Lc θ by linarith) (by linarith))
    have e2 : (2*θ-1)*(2*θ+1)/4*(2*Lc θ) = Lc θ*(2*θ-1)*(2*θ+1)/2 := by ring
    rw [e2]; linarith
  have p : (0:ℝ) ≤ 1/(2*Lc θ) := div_nonneg (by norm_num) (by linarith)
  refine ⟨low, p.trans low, ?_, ?_, ?_⟩ <;> unfold a2 <;> (try unfold a1) <;> linarith

/-- G = F_{v2} - F_{v1} -/
noncomputable def Gen (M : ℕ) (θ h : ℝ) (s : Sol M θ (T2 θ h)) (i0 i1 : ℕ) (t : ℝ) : ℝ :=
  1/((M:ℝ)*h^2) * ∑ i ∈ Finset.Icc i0 i1,
    (eta (a2 θ) (-2 * s.V i t/h) - eta (a1 θ) (-2 * s.V i t/h))

lemma Gen_nonpos (P : HT θ h) {M : ℕ} (s : Sol M θ (T2 θ h)) (i0 i1 : ℕ) (t : ℝ) :
    Gen M θ h s i0 i1 t ≤ 0 := by
  have A := a_facts P
  unfold Gen
  refine mul_nonpos_of_nonneg_of_nonpos (by positivity) (sum_nonpos fun i _ => ?_)
  set u := -2 * s.V i t/h
  have : eta (a2 θ) u ≤ eta (a1 θ) u := by
    rcases le_total u (a2 θ) with c | c
    · rw [eta_low c]; exact (eta_bounds _ _).1
    · rw [eta_high (a := a1 θ) (le_trans A.2.2.1 c)]; exact (eta_bounds _ _).2
  linarith

noncomputable def CR (θ : ℝ) : ℝ := 10^30*(Lc θ)^6

lemma sum_Icc_shift (f : ℕ → ℝ) {i0 i1 : ℕ} (i01 : 1 ≤ i0) (ii : i0 ≤ i1) :
    ∑ i ∈ Finset.Icc i0 i1, (f i - f (i-1)) = f i1 - f (i0-1) := by
  have key : ∀ m, ∑ i ∈ Finset.Icc i0 (i0+m), (f i - f (i-1)) = f (i0+m) - f (i0-1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show i0+(m+1) = (i0+m)+1 by ring, Finset.sum_Icc_succ_top (by omega), ih,
        Nat.add_sub_cancel]
      ring
  have := key (i1-i0)
  rwa [show i0+(i1-i0) = i1 by omega] at this

/-- the flux balance: the derivative of G -/
lemma ent_deriv (P : HT θ h) {M : ℕ} (s : Sol M θ (T2 θ h)) {t : ℝ} (ht : t ∈ Icc (t0 θ h) (T2 θ h))
    {i0 i1 : ℕ} (i01 : 1 ≤ i0) (ii : i0 ≤ i1) (i1M : i1+1 ≤ M)
    (near : ∀ i ∈ Finset.Icc i0 i1, |(i:ℝ)/M - θ| ≤ Kc θ*h^2)
    (count : ((Finset.Icc i0 i1).card : ℝ) ≤ 2*((M:ℝ)*(Kc θ*h^2)))
    (HV : ∀ i, i0 - 1 ≤ i → i ≤ i1 → |s.V i t| ≤ 300*(Lc θ)^2*h)
    (L2 : ∀ i, i0 - 1 ≤ i → i ≤ i1 → qR s i t ≤ Qc θ*h^2
      ∧ |pR s i t + 2 * s.V i t + ga (fun j => s.V j t) i| ≤ Qc θ*h^2)
    (mass : ∑ i ∈ Finset.Icc (i0-1) i1, |ga (fun j => s.V j t) i| ≤ 5*10^8*(Lc θ)^2*h)
    (bl : a2 θ + 1/2 ≤ -2 * s.V (i0-1) t/h) (br : -2 * s.V i1 t/h ≤ a1 θ) :
    ∃ D : ℝ, HasDerivWithinAt (Gen M θ h s i0 i1) D (Icc (t0 θ h) (T2 θ h)) t ∧
      2*θ^3 - 10^6*(Lc θ)^2/h^2 * (∑ i ∈ Finset.Icc i0 i1, (ga (fun j => s.V j t) (i-1))^2)
        - CR θ*h ≤ h*D := by
  have h0 := P.h0
  have h20 := P.h20
  have L4 := P.L4
  have θl := P.θl
  have θ1 := P.θ1
  have θ0 : 0 < θ := by linarith
  have A := a_facts P
  have h2 : 0 < h^2 := pow_pos h0 2
  set L := Lc θ with hLd
  have L0 : 0 < L := by linarith
  have K : Kc θ = 40000*L^2 := by unfold Kc; rw [← hLd]; ring
  have M0 : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have Mne : (M:ℝ) ≠ 0 := M0.ne'
  have hne : h ≠ 0 := h0.ne'
  set I := Finset.Icc i0 i1 with hI
  set u : ℕ → ℝ := fun i => -2 * s.V i t/h with hu
  set a : ℕ → ℝ := fun i => ga (fun j => s.V j t) i with ha
  set p : ℕ → ℝ := fun i => pR s i t with hp
  set q : ℕ → ℝ := fun i => qR s i t with hq
  set e : ℝ := 1/((M:ℝ)*h^2) with he
  have e0 : 0 < e := by rw [he]; positivity
  set U : ℝ := 600*L^2 with hU
  set Q : ℝ := Qc θ with hQ
  have Q0 : 0 ≤ Q := by rw [hQ]; unfold Qc; positivity
  set Cm : ℝ := 5*10^8*L^2 with hCm
  have Cm0 : 0 ≤ Cm := by rw [hCm]; positivity
  set κ : ℝ := Kc θ*h^2 with hκ
  have κ0 : 0 ≤ κ := by rw [hκ, K]; positivity
  have ub : ∀ i, i0 - 1 ≤ i → i ≤ i1 → |u i| ≤ U := by
    intro i hi hi'
    have v := HV i hi hi'
    simp only [hu]
    rw [abs_div, abs_mul, abs_neg, abs_two, abs_of_pos h0, div_le_iff₀ h0, hU]
    linarith
  have mem : ∀ i ∈ I, i0 ≤ i ∧ i ≤ i1 := fun i hi => Finset.mem_Icc.1 hi
  have Du : ∀ i ∈ I, u i - u (i-1) = -(2/h) * a (i-1) := by
    intro i hi
    have := mem i hi
    have e1 : i-1+1 = i := by omega
    simp only [hu, ha, ga, e1]
    ring
  -- the derivative of each u_i
  set du : ℕ → ℝ := fun i => (1/h) * ((q i)^2 + 2*i*p (i-1) * a (i-1) - 2*((M:ℝ)-i) * q i * a i) with hdu
  have dU : ∀ i ∈ I, HasDerivWithinAt (fun t => -2 * s.V i t/h) (du i) (Icc (t0 θ h) (T2 θ h)) t := by
    intro i hi
    have hi' := mem i hi
    have t00 : 0 ≤ t0 θ h := P.pre.t00
    have d := (s.deriv_on t00 le_rfl (show i ≤ M by omega) ht).1
    refine ((d.const_mul (-2)).div_const h).congr_deriv ?_
    have e1 : i-1+1 = i := by omega
    have e2 : FV M (fun j => s.V j t) (fun j => s.W j t) i
        = -(q i)^2/2 - i * p (i-1) * a (i-1) + ((M:ℝ)-i) * q i * a i := by
      unfold FV
      simp only [hp, hq, ha, pR, qR, pz, qz, ga, e1]
      ring
    rw [e2]; simp only [hdu]; ring
  set D : ℝ := e * ∑ i ∈ I, (etaD (a2 θ) (u i) * du i - etaD (a1 θ) (u i) * du i) with hD
  have der : HasDerivWithinAt (Gen M θ h s i0 i1) D (Icc (t0 θ h) (T2 θ h)) t := by
    have one : ∀ i ∈ I, ∀ c : ℝ, HasDerivWithinAt (fun t => eta c (-2 * s.V i t/h))
        (etaD c (u i) * du i) (Icc (t0 θ h) (T2 θ h)) t :=
      fun i hi c => HasDerivAt.comp_hasDerivWithinAt (h₂ := eta c) (h := fun t => -2 * s.V i t/h) t
        (eta_deriv c (u i)) (dU i hi)
    exact (HasDerivWithinAt.fun_sum fun i hi => (one i hi _).sub (one i hi _)).const_mul _
  refine ⟨D, der, ?_⟩
  -- the split of h F' for one step function
  set Sq : ℝ := ∑ i ∈ I, (a (i-1))^2 with hSq
  set rest : ℕ → ℝ := fun i => -((i:ℝ)/M - θ) * ((u i)^2 - (u (i-1))^2)/2
    + e * ((q i)^2 + 2*i*(p (i-1) + 2 * s.V (i-1) t + a (i-1)) * a (i-1) - 2*((M:ℝ)-i) * q i * a i) with hrest
  have split : ∀ i ∈ I, h * (e * du i) = -θ*((u i)^2 - (u (i-1))^2)/2 + rest i := by
    intro i hi
    have hi' := mem i hi
    have e1 : i-1+1 = i := by omega
    have pa : p (i-1) = (h/2)*(u i + u (i-1)) + (p (i-1) + 2 * s.V (i-1) t + a (i-1)) := by
      simp only [hu, ha, ga, e1]; field_simp; ring
    have aa : a (i-1) = -(h/2)*(u i - u (i-1)) := by
      simp only [hu, ha, ga, e1]; field_simp; ring
    set E := p (i-1) + 2 * s.V (i-1) t + a (i-1) with hE
    have pa2 : p (i-1) * a (i-1) = -(h^2/4)*((u i)^2 - (u (i-1))^2) + E * a (i-1) := by
      rw [pa]
      linear_combination ((h/2)*(u i + u (i-1))) * aa
    simp only [hrest, hdu]
    rw [← hE, show 2*(i:ℝ)*p (i-1) * a (i-1) = 2*(i:ℝ)*(p (i-1) * a (i-1)) by ring, pa2, he]
    field_simp
    ring
  have asum : ∑ i ∈ I, |a (i-1)| ≤ Cm*h := by
    have s1 : ∑ i ∈ I, |a (i-1)| ≤ ∑ i ∈ Finset.Icc (i0-1) i1, |a i| := by
      have inj : Set.InjOn (fun i => i-1) (I : Set ℕ) := by
        intro x hx y hy hxy
        have a1 := mem x hx
        have a2 := mem y hy
        simp only at hxy; omega
      rw [← sum_image (f := fun i => |a i|) inj]
      refine sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) (fun _ _ _ => abs_nonneg _)
      rw [Finset.mem_image] at hj
      obtain ⟨x, hx, rfl⟩ := hj
      have := mem x hx
      rw [Finset.mem_Icc]; omega
    exact s1.trans (mass.trans (le_of_eq (by rw [hCm])))
  have asum' : ∑ i ∈ I, |a i| ≤ Cm*h := by
    have s1 : ∑ i ∈ I, |a i| ≤ ∑ i ∈ Finset.Icc (i0-1) i1, |a i| := by
      refine sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) (fun _ _ _ => abs_nonneg _)
      have := mem j hj
      rw [Finset.mem_Icc]; omega
    exact s1.trans (mass.trans (le_of_eq (by rw [hCm])))
  set B : ℝ := 2*U*Cm*κ + e*(((I.card):ℝ)*(Q*h^2)^2) + 4*Q*(Cm*h) with hB
  have restsum : ∑ i ∈ I, |rest i| ≤ B := by
    have one : ∀ i ∈ I, |rest i| ≤ (2*U*κ/h) * |a (i-1)| + e*(Q*h^2)^2 + (2*Q/1) * |a (i-1)|
        + 2*Q * |a i| := by
      intro i hi
      have hi' := mem i hi
      have iM : (i:ℝ) ≤ M := by exact_mod_cast (show i ≤ M by omega)
      have i0' : (0:ℝ) ≤ i := Nat.cast_nonneg _
      have qq := L2 i (by omega) hi'.2
      have pp := (L2 (i-1) (by omega) (by omega)).2
      have q0 : 0 ≤ q i := pos_nonneg _
      have t1 : |-((i:ℝ)/M - θ) * ((u i)^2 - (u (i-1))^2)/2| ≤ (2*U*κ/h) * |a (i-1)| := by
        have d := Du i hi
        have f : (u i)^2 - (u (i-1))^2 = (u i + u (i-1)) * (u i - u (i-1)) := by ring
        have s : |u i + u (i-1)| ≤ 2*U :=
          (abs_add_le _ _).trans (by linarith [ub i (by omega) hi'.2, ub (i-1) (by omega) (by omega)])
        have dd' : |u i - u (i-1)| = 2/h * |a (i-1)| := by
          rw [d, abs_mul, abs_neg, abs_of_pos (by positivity : (0:ℝ) < 2/h)]
        rw [abs_div, abs_mul, abs_neg, abs_two, f, abs_mul, dd']
        have nr := near i hi
        have U0 : 0 ≤ U := by rw [hU]; positivity
        have m := mul_le_mul nr (mul_le_mul_of_nonneg_right s
          (show 0 ≤ 2/h * |a (i-1)| by positivity)) (by positivity) κ0
        refine (div_le_div_of_nonneg_right m (by norm_num)).trans (le_of_eq (by ring))
      have t2 : |e * ((q i)^2 + 2*i*(p (i-1) + 2 * s.V (i-1) t + a (i-1)) * a (i-1) - 2*((M:ℝ)-i) * q i * a i)|
          ≤ e*(Q*h^2)^2 + (2*Q/1) * |a (i-1)| + 2*Q * |a i| := by
        rw [abs_mul, abs_of_pos e0]
        have x1 : |(q i)^2| ≤ (Q*h^2)^2 := by
          rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ q0 qq.1 2
        have x2 : |2*i*(p (i-1) + 2 * s.V (i-1) t + a (i-1)) * a (i-1)| ≤ 2*M*(Q*h^2) * |a (i-1)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2*i)]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (by linarith) pp (abs_nonneg _) (by positivity)) (abs_nonneg _)
        have x3 : |2*((M:ℝ)-i) * q i * a i| ≤ 2*M*(Q*h^2) * |a i| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ 2*((M:ℝ)-i)), abs_of_nonneg q0]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (by linarith) qq.1 q0 (by positivity)) (abs_nonneg _)
        have tot := (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add x1 x2)) x3)
        refine (mul_le_mul_of_nonneg_left tot e0.le).trans (le_of_eq ?_)
        rw [he]; field_simp
      simp only [hrest]
      refine (abs_add_le _ _).trans ((add_le_add t1 t2).trans (le_of_eq (by ring)))
    refine (sum_le_sum one).trans ?_
    simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
    have U0 : 0 ≤ U := by rw [hU]; positivity
    have z1 := mul_le_mul_of_nonneg_left asum (show 0 ≤ 2*U*κ/h by positivity)
    have z2 := mul_le_mul_of_nonneg_left asum (show 0 ≤ 2*Q/1 by positivity)
    have z3 := mul_le_mul_of_nonneg_left asum' (show 0 ≤ 2*Q by positivity)
    have f1 : 2*U*κ/h*(Cm*h) = 2*U*Cm*κ := by field_simp
    have f2 : ((I.card):ℝ)*(e*(Q*h^2)^2) = e*(((I.card):ℝ)*(Q*h^2)^2) := by ring
    rw [hB]; linarith
  have Bh : 8*B ≤ CR θ*h/2 := by
    have e1 : e*(((I.card):ℝ)*(Q*h^2)^2) ≤ 2*(Kc θ)*(Q*h^2)^2 := by
      have m := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right count (sq_nonneg (Q*h^2))) e0.le
      refine m.trans (le_of_eq ?_)
      rw [he, hκ]; field_simp
    have Lh : L^10*h ≤ 1/10^19 := by
      have := P.smk (k := 10) le_rfl
      rw [← hLd] at this
      have : 1-θ ≤ 1 := by linarith
      linarith
    have h1' : h ≤ 1 := by linarith
    have x1 : 2*U*Cm*κ ≤ 10^18*L^6*h*(h) := by
      have e2 : 2*U*Cm*κ = 24000000000000000*(L^6*h^2) := by rw [hU, hCm, hκ, K]; ring
      have : 0 ≤ L^6*h^2 := by positivity
      have e3 : 10^18*L^6*h*(h) = 10^18*(L^6*h^2) := by ring
      rw [e2, e3]; linarith
    have x2 : 2*(Kc θ)*(Q*h^2)^2 ≤ h := by
      have e2 : 2*(Kc θ)*(Q*h^2)^2 = 80000*10^36*(L^10*h)*h^2*h := by rw [hQ, K]; unfold Qc; rw [← hLd]; ring
      have a3 : h^2 ≤ 1/10^40 := by
        have := pow_le_pow_left₀ h0.le h20 2
        norm_num at this ⊢; linarith
      have a4 : 80000*10^36*(L^10*h)*h^2 ≤ 1 := by
        have m := mul_le_mul Lh a3 h2.le (by norm_num : (0:ℝ) ≤ 1/10^19)
        have e3 : 80000*10^36*(L^10*h)*h^2 = 80000*10^36*((L^10*h)*h^2) := by ring
        rw [e3]
        refine (mul_le_mul_of_nonneg_left m (by norm_num)).trans (by norm_num)
      rw [e2]; exact mul_le_of_le_one_left h0.le a4
    have x3 : 4*Q*(Cm*h) = 2000000000000000000000000000*(L^6*h) := by rw [hQ, hCm]; unfold Qc; rw [← hLd]; ring
    have x4 : 10^18*L^6*h*(h) ≤ 10^18*(L^6*h) := by
      have e2 : 10^18*L^6*h*(h) = (10^18*(L^6*h))*h := by ring
      rw [e2]; exact mul_le_of_le_one_right (by positivity) h1'
    have x5 : h ≤ L^6*h := le_mul_of_one_le_left h0.le (one_le_pow₀ (by linarith))
    have e4 : CR θ*h/2 = 500000000000000000000000000000*(L^6*h) := by unfold CR; rw [← hLd]; ring
    have : 0 ≤ L^6*h := by positivity
    rw [e4, hB]; linarith
  have part : ∀ c : ℝ, 0 ≤ c → c + 1/2 ≤ -2 * s.V (i0-1) t/h → -2 * s.V i1 t/h ≤ c →
      |h * (e * ∑ i ∈ I, etaD c (u i) * du i) - θ*(c+1/4)| ≤ 16*U*(4/h^2)*Sq + 4*B := by
    intro c c0 cl cr
    have tele : ∑ i ∈ I, (Qf c (u i) - Qf c (u (i-1))) = Qf c (u i1) - Qf c (u (i0-1)) :=
      sum_Icc_shift (fun i => Qf c (u i)) i01 ii
    have q1 : Qf c (u i1) = 0 := Qf_low c0 cr
    have q2 : Qf c (u (i0-1)) = c+1/4 := Qf_high cl
    have e1 : h * (e * ∑ i ∈ I, etaD c (u i) * du i) - θ*(c+1/4)
        = ∑ i ∈ I, (-θ*(etaD c (u i) * ((u i)^2 - (u (i-1))^2)/2 - (Qf c (u i) - Qf c (u (i-1))))
          + etaD c (u i) * rest i) := by
      have lhs : h * (e * ∑ i ∈ I, etaD c (u i) * du i)
          = ∑ i ∈ I, etaD c (u i) * (h * (e * du i)) := by
        rw [mul_sum, mul_sum]
        exact sum_congr rfl fun i _ => by ring
      have rhs : ∑ i ∈ I, etaD c (u i) * (h * (e * du i))
          = ∑ i ∈ I, ((-θ*(etaD c (u i) * ((u i)^2 - (u (i-1))^2)/2 - (Qf c (u i) - Qf c (u (i-1))))
            + etaD c (u i) * rest i) + -θ * (Qf c (u i) - Qf c (u (i-1)))) := by
        refine sum_congr rfl fun i hi => ?_
        rw [split i hi]; ring
      rw [lhs, rhs, sum_add_distrib, ← mul_sum, tele, q1, q2]
      ring
    rw [e1]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have one : ∀ i ∈ I, |(-θ*(etaD c (u i) * ((u i)^2 - (u (i-1))^2)/2 - (Qf c (u i) - Qf c (u (i-1))))
        + etaD c (u i) * rest i)| ≤ 16*U*(4/h^2)*(a (i-1))^2 + 4*|rest i| := by
      intro i hi
      have hi' := mem i hi
      have f := flux_defect c (u (i-1)) (u i) U (ub (i-1) (by omega) (by omega)) (ub i (by omega) hi'.2)
      have d : (u i - u (i-1))^2 = (4/h^2)*(a (i-1))^2 := by rw [Du i hi]; ring
      rw [d] at f
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_neg, abs_of_pos θ0]
        refine (mul_le_mul θ1.le f (abs_nonneg _) zero_le_one).trans (le_of_eq (by ring))
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (etaD_abs _ _) (abs_nonneg _)
    refine (sum_le_sum one).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← hSq]
    linarith
  have P1 := part (a1 θ) A.2.1 (le_trans (by linarith [A.2.2.1]) bl) br
  have P2 := part (a2 θ) A.2.2.2.2 bl (br.trans (by linarith [A.2.2.1]))
  have hD' : h*D = h * (e * ∑ i ∈ I, etaD (a2 θ) (u i) * du i) - h * (e * ∑ i ∈ I, etaD (a1 θ) (u i) * du i) := by
    rw [hD, sum_sub_distrib]; ring
  have v : θ*(a2 θ+1/4) - θ*(a1 θ+1/4) = 2*θ^3 := by unfold a1 a2; ring
  have c1 := (abs_le.1 P1).2
  have c2 := (abs_le.1 P2).1
  have Sq0 : 0 ≤ Sq := sum_nonneg fun _ _ => sq_nonneg _
  have coef : 2*(16*U*(4/h^2)*Sq) ≤ 10^6*L^2/h^2*Sq := by
    have e2 : 2*(16*U*(4/h^2)*Sq) = 76800*(L^2/h^2*Sq) := by rw [hU]; ring
    have e3 : 10^6*L^2/h^2*Sq = 10^6*(L^2/h^2*Sq) := by ring
    have : 0 ≤ L^2/h^2*Sq := mul_nonneg (by positivity) Sq0
    rw [e2, e3]; linarith
  have CRh : 0 ≤ CR θ*h := by unfold CR; rw [← hLd]; positivity
  linarith

end Lin.Tilt

/-! ### Part 11 -/
set_option linter.all false
set_option maxHeartbeats 1000000

namespace Lin.Tilt

open Set Real Finset Filter
open scoped Topology

variable {θ h : ℝ}

/-- S(t0)/(M+1) is at least 2y - o(1), with 2y = 4θ - 2 -/
theorem S_t0 (P : HT θ h) : ∀ ε > 0, ∀ᶠ M : ℕ in atTop, ∀ s : Sol M θ (T2 θ h),
    4*θ - 2 - ε ≤ Ssum s (t0 θ h) / (M+1) := by
  intro ε εpos
  have Q := P.pre
  have t0T := P.t0T
  set T := T2 θ h with hT
  set t0' := t0 θ h with ht0
  obtain ⟨C, C0, M1, G⟩ := grad_err Q
  set L := 6/(mm θ t0') with hL
  have m0 : 0 < mm θ t0' := Q.mm0
  have L0 : 0 ≤ L := by rw [hL]; positivity
  set D := L + C with hD
  have D0 : 0 ≤ D := by linarith
  set Cs := 17 * D^2 with hCs
  have big : ∀ᶠ M : ℕ in atTop, 8 ≤ M ∧ M1 ≤ M ∧ Cs*t0'/ε ≤ (M:ℝ) ∧ 40*C/θ < M ∧ 40*C/(1-θ) < (M:ℝ) :=
    (eventually_ge_atTop 8).and ((eventually_ge_atTop M1).and
      ((tendsto_natCast_atTop_atTop.eventually_ge_atTop _).and
        ((tendsto_natCast_atTop_atTop.eventually_gt_atTop _).and
          (tendsto_natCast_atTop_atTop.eventually_gt_atTop _))))
  filter_upwards [big] with M hbig s
  obtain ⟨M8, MM1, Mε, Mθ, Mθ'⟩ := hbig
  have M0 : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have t00 : 0 ≤ t0' := Q.t00
  have H := G M MM1 T t0T s
  have der : ∀ t ∈ Icc 0 t0', HasDerivWithinAt (Ssum s)
      (∑ j ∈ Finset.Ico 1 (M+1), Sterm M (fun j => s.V j t) (fun j => s.W j t) j) (Icc 0 t0') t ∧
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
  have lower : -(Ssum s t0') - Cs*t0' ≤ -(Ssum s 0) := by
    have := le_of_deriv_nonpos (a := 0) (b := t0') (g := fun t => -(Ssum s t) - Cs*t)
      (g' := fun t => -(∑ j ∈ Finset.Ico 1 (M+1), Sterm M (fun j => s.V j t) (fun j => s.W j t) j) - Cs)
      (fun t ht => by
        have h2 : HasDerivWithinAt (fun t : ℝ => Cs*t) Cs (Icc 0 t0') t := by
          simpa using (hasDerivWithinAt_id t (Icc 0 t0')).const_mul Cs
        exact (der t ht).1.neg.sub h2)
      (fun t ht => by
        have := (abs_le.1 (der t ht).2).1
        linarith) t0' (right_mem_Icc.2 t00)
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
  have : Cs*t0' ≤ ε*(M+1) := by
    rw [div_le_iff₀ εpos] at Mε
    linarith
  rw [S0] at lower
  linarith


/-! ## The entropy at time t0 -/

noncomputable def beta (θ : ℝ) : ℝ := 3/(64*θ)
/-- the primitive of X' eta, where X u = θ u + beta u^2 -/
noncomputable def Pf (θ c u : ℝ) : ℝ := (θ*u + beta θ*u^2) * eta c u - θ * Qf c u - beta θ * Rf c u

lemma Pf_deriv {θ : ℝ} (c u : ℝ) : HasDerivAt (Pf θ c) ((θ + 2*beta θ*u) * eta c u) u := by
  have x : HasDerivAt (fun u : ℝ => θ*u + beta θ*u^2) (θ + 2*beta θ*u) u := by
    have := ((hasDerivAt_id u).const_mul θ).add ((hasDerivAt_pow 2 u).const_mul (beta θ))
    simp only [id] at this
    refine this.congr_deriv ?_
    push_cast; ring
  have := ((x.mul (eta_deriv c u)).sub ((Qf_deriv c u).const_mul θ)).sub ((Rf_deriv c u).const_mul (beta θ))
  refine this.congr_deriv ?_
  ring

lemma Pf_zero {θ c : ℝ} (c0 : 0 ≤ c) : Pf θ c 0 = 0 := by
  unfold Pf
  rw [eta_low c0, Qf_low c0 c0, Rf_low c0]; ring

lemma Pf_high {θ c u : ℝ} (h : c+1/2 ≤ u) :
    Pf θ c u = θ*u + beta θ*u^2 - θ*(c+1/4) - beta θ*((c+1/4)^2+1/96) := by
  unfold Pf
  rw [eta_high h, Qf_high h, Rf_high h]; ring

/-- one step of the Riemann sum -/
lemma Pf_step {θ c x y B : ℝ} (θ0 : 0 ≤ θ) (β0 : 0 ≤ beta θ) (y0 : 0 ≤ y) (yx : y ≤ x)
    (hB : θ + 2*beta θ*x ≤ B) :
    |Pf θ c x - Pf θ c y - eta c x * ((θ*x + beta θ*x^2) - (θ*y + beta θ*y^2))| ≤ 4*B*(x-y)^2 := by
  set g : ℝ → ℝ := fun w => Pf θ c w - eta c x * (θ*w + beta θ*w^2) with hg
  have B0 : 0 ≤ B := le_trans (by have := mul_nonneg β0 (y0.trans yx); linarith) hB
  have dg : ∀ w ∈ Icc y x, HasDerivWithinAt g ((θ + 2*beta θ*w) * eta c w - eta c x * (θ + 2*beta θ*w))
      (Icc y x) w := by
    intro w _
    have q : HasDerivAt (fun u : ℝ => θ*u + beta θ*u^2) (θ + 2*beta θ*w) w := by
      have := ((hasDerivAt_id w).const_mul θ).add ((hasDerivAt_pow 2 w).const_mul (beta θ))
      simp only [id] at this
      refine this.congr_deriv ?_
      push_cast; ring
    exact ((Pf_deriv c w).sub (q.const_mul (eta c x))).hasDerivWithinAt
  have bd : ∀ w ∈ Icc y x, ‖(θ + 2*beta θ*w) * eta c w - eta c x * (θ + 2*beta θ*w)‖ ≤ 4*(x-y)*B := by
    intro w hw
    rw [Real.norm_eq_abs, show (θ + 2*beta θ*w) * eta c w - eta c x * (θ + 2*beta θ*w)
      = (eta c w - eta c x) * (θ + 2*beta θ*w) by ring, abs_mul]
    have w0 : 0 ≤ w := y0.trans hw.1
    have a : |eta c w - eta c x| ≤ 4*(x-y) := by
      refine (eta_lip c w x).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      rw [abs_sub_comm, abs_of_nonneg (by linarith [hw.2])]; linarith [hw.1]
    have b : |θ + 2*beta θ*w| ≤ B := by
      have m := mul_le_mul_of_nonneg_left hw.2 (show 0 ≤ 2*beta θ by linarith)
      rw [abs_of_nonneg (by have := mul_nonneg β0 w0; linarith)]; linarith
    exact mul_le_mul a b (abs_nonneg _) (by linarith)
  have := (convex_Icc y x).norm_image_sub_le_of_norm_hasDerivWithin_le dg bd
    (left_mem_Icc.2 yx) (right_mem_Icc.2 yx)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ x-y)] at this
  have e : Pf θ c x - Pf θ c y - eta c x * ((θ*x + beta θ*x^2) - (θ*y + beta θ*y^2)) = g x - g y := by
    simp only [hg]; ring
  rw [e]
  exact this.trans (le_of_eq (by ring))

lemma sum_Icc_down (f : ℕ → ℝ) {i0 i1 : ℕ} (ii : i0 ≤ i1) :
    ∑ i ∈ Finset.Icc i0 i1, (f i - f (i+1)) = f i0 - f (i1+1) := by
  have key : ∀ m, ∑ i ∈ Finset.Icc i0 (i0+m), (f i - f (i+1)) = f i0 - f (i0+m+1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show i0+(m+1) = (i0+m)+1 by ring, Finset.sum_Icc_succ_top (by omega), ih]
      ring
  have := key (i1-i0)
  rwa [show i0+(i1-i0) = i1 by omega] at this

/-- the Riemann sum of eta_c over the profile at t0 -/
lemma riemann (P : HT θ h) {M : ℕ} (M8 : 8 ≤ M) (eh : 1/((M:ℝ)*h^2) ≤ h) {i0 i1 : ℕ} (ii : i0 ≤ i1)
    (i1M : i1+1 ≤ M) (near : ∀ i, i0 ≤ i → i ≤ i1+1 → |(i:ℝ)/M - θ| ≤ (Kc θ+1)*h^2)
    (lo : (i0:ℝ)/M ≤ θ - Kc θ*h^2/2) (hi : θ ≤ ((i1+1 : ℕ):ℝ)/M) {c : ℝ} (c0 : 0 ≤ c) (c4 : c+1/2 ≤ 4) :
    |1/((M:ℝ)*h^2) * (∑ i ∈ Finset.Icc i0 i1, eta c (4 * dd θ (t0 θ h) ((i:ℝ)/M) / h))
      - (θ*(4 * dd θ (t0 θ h) ((i0:ℝ)/M) / h) + beta θ*(4 * dd θ (t0 θ h) ((i0:ℝ)/M) / h)^2
        - θ*(c+1/4) - beta θ*((c+1/4)^2+1/96))| ≤ 2*10^8*(Lc θ)^3*h := by
  have h0 := P.h0
  have h20 := P.h20
  have L4 := P.L4
  have Q := P.pre
  have tm : t0 θ h ∈ Icc 0 (t0 θ h) := right_mem_Icc.2 Q.t00
  have Pt := Q.par tm
  have θ0 := Q.θ0
  have θ1 := Q.θ1
  have θl := P.θl
  set L := Lc θ with hLd
  have L0 : 0 < L := by linarith
  have h2 : 0 < h^2 := pow_pos h0 2
  have M0 : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have Mne : (M:ℝ) ≠ 0 := M0.ne'
  have hne : h ≠ 0 := h0.ne'
  set e : ℝ := 1/((M:ℝ)*h^2) with he
  have e0 : 0 < e := by rw [he]; positivity
  set x : ℕ → ℝ := fun i => (i:ℝ)/M with hx
  have x0 : ∀ i, 0 ≤ x i := fun i => by simp only [hx]; positivity
  have x1 : ∀ i ≤ M, x i ≤ 1 := fun i hi =>
    div_le_one_of_le₀ (by exact_mod_cast hi) M0.le
  have xsucc : ∀ i : ℕ, x (i+1) = x i + 1/M := fun i => by simp only [hx]; push_cast; ring
  have xmono : ∀ i j : ℕ, i ≤ j → x i ≤ x j := fun i j hij =>
    div_le_div_of_nonneg_right (by exact_mod_cast hij) M0.le
  set U : ℕ → ℝ := fun i => 4 * dd θ (t0 θ h) (x i) / h with hU
  change |e * (∑ i ∈ Finset.Icc i0 i1, eta c (U i))
    - (θ*U i0 + beta θ*(U i0)^2 - θ*(c+1/4) - beta θ*((c+1/4)^2+1/96))| ≤ 2*10^8*L^3*h
  have d0 : ∀ i, 0 ≤ dd θ (t0 θ h) (x i) := fun i => dd_nonneg Pt (by linarith [x0 i])
  have U0 : ∀ i, 0 ≤ U i := fun i => by
    simp only [hU]; exact div_nonneg (by linarith [d0 i]) h0.le
  have Ub : ∀ i, i0 ≤ i → i ≤ i1+1 → U i ≤ 1200*L := by
    intro i a b
    have := (d_bounds P (x0 i) (x1 i (by omega)) (near i a b)).1
    rw [← hLd] at this
    unfold dL at this
    simp only [hU]
    rw [div_le_iff₀ h0]; linarith
  have Ua : ∀ i j, i ≤ j → U j ≤ U i := by
    intro i j hij
    have := dd_antitone2 Pt Q.t01 (show -1 < x i by linarith [x0 i]) (xmono i j hij)
    simp only [hU]
    exact div_le_div_of_nonneg_right (by linarith) h0.le
  have βv : beta θ ≤ 3/32 := by
    unfold beta
    rw [div_le_iff₀ (by linarith)]; linarith
  have β0 : 0 ≤ beta θ := by unfold beta; positivity
  have T1θ := P.T1θ
  have T1u := P.T1u
  have t00 : 0 ≤ t0 θ h := Q.t00
  have tu : t0 θ h ≤ 1/2 := by unfold t0; linarith
  have θt : 4*θ*t0 θ h = 1 - 4*θ*h := by
    unfold t0
    linear_combination T1θ
  -- the increments of U
  have dU : ∀ i, i0 ≤ i → i ≤ i1 → U i - U (i+1) ≤ 2*e := by
    intro i a b
    have dec := Ua i (i+1) (Nat.le_succ _)
    rcases le_or_gt θ (x i) with c1 | c1
    · have z : U i = 0 := by simp only [hU]; rw [dd_ge c1]; simp
      have := U0 (i+1)
      linarith
    · have ed := dd_eq Pt (show -1 < x i by linarith [x0 i]) c1.le
      have key : (dd θ (t0 θ h) (x i) - dd θ (t0 θ h) (x (i+1))) * (4*θ*h) ≤ 1/M := by
        set d := dd θ (t0 θ h) (x i) with hd
        set d' := dd θ (t0 θ h) (x (i+1)) with hd'
        have dd0 : 0 ≤ d - d' := by
          have := dd_antitone2 Pt Q.t01 (show -1 < x i by linarith [x0 i]) (xmono i (i+1) (Nat.le_succ _))
          rw [← hd, ← hd'] at this; linarith
        have sl : 4*θ*h ≤ Sl θ (t0 θ h) d d' := by
          have := Sl_ge0 Pt (d0 i) (d0 (i+1))
          rw [← hd, ← hd'] at this
          have e1 : 1-4*(t0 θ h)*θ = 4*θ*h := by
            have : 4*(t0 θ h)*θ = 4*θ*t0 θ h := by ring
            linarith
          linarith
        have f : cF θ (t0 θ h) d - cF θ (t0 θ h) d' ≤ 1/M := by
          rw [ed]
          rcases le_or_gt (x (i+1)) θ with c2 | c2
          · rw [hd', dd_eq Pt (show -1 < x (i+1) by linarith [x0 (i+1)]) c2, xsucc]
            linarith
          · have z : d' = 0 := by rw [hd']; exact dd_ge c2.le
            rw [z, cF_zero]
            rw [xsucc] at c2
            linarith
        rw [cF_sub] at f
        exact (mul_le_mul_of_nonneg_left sl dd0).trans f
      have k2 : (dd θ (t0 θ h) (x i) - dd θ (t0 θ h) (x (i+1))) * (2*h) ≤ 1/M := by
        refine le_trans (mul_le_mul_of_nonneg_left ?_ ?_) key
        · have := mul_le_mul_of_nonneg_right (show 2 ≤ 4*θ by linarith) h0.le
          linarith
        · have := dd_antitone2 Pt Q.t01 (show -1 < x i by linarith [x0 i]) (xmono i (i+1) (Nat.le_succ _))
          linarith
      have m := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left k2 (by norm_num : (0:ℝ) ≤ 2)) h2.le
      have l : 2*((dd θ (t0 θ h) (x i) - dd θ (t0 θ h) (x (i+1))) * (2*h))/h^2 = U i - U (i+1) := by
        simp only [hU]; field_simp; ring
      have r : 2*(1/(M:ℝ))/h^2 = 2*e := by rw [he]; field_simp
      linarith
  -- one term
  set χ : ℕ → ℝ := fun i => if x i < θ then 1 else 0 with hχ
  set V : ℕ → ℝ := fun i => θ*U i + beta θ*(U i)^2 with hV
  have one : ∀ i ∈ Finset.Icc i0 i1, |e * eta c (U i) - (Pf θ c (U i) - Pf θ c (U (i+1)))|
      ≤ (100000*L^2*h + 2400*L*e) * (U i - U (i+1)) + e*(χ i - χ (i+1)) := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    obtain ⟨a, b⟩ := hi
    have dec := Ua i (i+1) (Nat.le_succ _)
    have x' : x i ≤ x (i+1) := xmono _ _ (Nat.le_succ _)
    have χm : 0 ≤ χ i - χ (i+1) := by
      simp only [hχ]
      split_ifs with p q <;> first | linarith | (exact absurd (x'.trans_lt q) p)
    have ub := Ub i a (by omega)
    have ub' := Ub (i+1) (by omega) (by omega)
    have Ce : 0 ≤ 100000*L^2*h + 2400*L*e := by positivity
    rcases le_or_gt θ (x i) with c1 | c1
    · have z : U i = 0 := by simp only [hU]; rw [dd_ge c1]; simp
      have z' : U (i+1) = 0 := by simp only [hU]; rw [dd_ge (c1.trans x')]; simp
      rw [z, z', eta_low c0, Pf_zero c0]
      simp only [mul_zero, sub_self, abs_zero, zero_add]
      exact mul_nonneg e0.le χm
    have ed := dd_eq Pt (show -1 < x i by linarith [x0 i]) c1.le
    -- the exact profile
    set r : ℝ → ℝ := fun u => ((t0 θ h - (t0 θ h)^2*θ)/4 - beta θ)*u^2 + ((t0 θ h)^2*h/16)*u^3 with hr
    have Xt : ∀ j, cF θ (t0 θ h) (dd θ (t0 θ h) (x j)) = h^2 * (V j + r (U j)) := by
      intro j
      have e1 : 4*(t0 θ h)*θ = 1 - 4*θ*h := by
        have : 4*(t0 θ h)*θ = 4*θ*t0 θ h := by ring
        linarith
      have e2 : dd θ (t0 θ h) (x j) = h*U j/4 := by simp only [hU]; field_simp
      rw [e2, cF_expand, e1]
      simp only [hV, hr]; ring
    have βd : |(t0 θ h - (t0 θ h)^2*θ)/4 - beta θ| ≤ h := by
      have e1 : t0 θ h = 1/(4*θ) - h := by unfold t0 T1; ring
      have e2 : (t0 θ h - (t0 θ h)^2*θ)/4 - beta θ = -(h/8) - θ*h^2/4 := by
        rw [e1]; unfold beta
        have := θ0.ne'
        field_simp; ring
      have a : θ*h^2 ≤ h := by
        have m := mul_le_mul θ1.le (show h^2 ≤ h by
          rw [pow_two]; exact mul_le_of_le_one_left h0.le (by linarith)) h2.le zero_le_one
        linarith
      have b : 0 ≤ θ*h^2 := by positivity
      rw [e2, abs_le]; constructor <;> linarith
    have γb : (t0 θ h)^2*h/16 ≤ h/64 := by
      have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ t00 tu 2) h0.le
      norm_num at this ⊢; linarith
    have rd : |r (U i) - r (U (i+1))| ≤ 100000*L^2*h*(U i - U (i+1)) := by
      have f : r (U i) - r (U (i+1)) = ((t0 θ h - (t0 θ h)^2*θ)/4 - beta θ)*((U i + U (i+1))*(U i - U (i+1)))
          + ((t0 θ h)^2*h/16)*(((U i)^2 + U i*U (i+1) + (U (i+1))^2)*(U i - U (i+1))) := by
        simp only [hr]; ring
      have Δ0 : 0 ≤ U i - U (i+1) := by linarith
      have u0 := U0 i
      have u0' := U0 (i+1)
      have s1 : |(U i + U (i+1))*(U i - U (i+1))| ≤ 2400*L*(U i - U (i+1)) := by
        rw [abs_of_nonneg (mul_nonneg (by linarith) Δ0)]
        exact mul_le_mul_of_nonneg_right (by linarith) Δ0
      have q : (U i)^2 + U i*U (i+1) + (U (i+1))^2 ≤ 3*(1200*L)^2 := by
        have a := pow_le_pow_left₀ u0 ub 2
        have b := pow_le_pow_left₀ u0' ub' 2
        have d := mul_le_mul ub ub' u0' (by positivity)
        have : (1200*L)*(1200*L) = (1200*L)^2 := by ring
        linarith
      have q0 : 0 ≤ (U i)^2 + U i*U (i+1) + (U (i+1))^2 := by
        have := mul_nonneg u0 u0'
        positivity
      have s2 : |((U i)^2 + U i*U (i+1) + (U (i+1))^2)*(U i - U (i+1))| ≤ 3*(1200*L)^2*(U i - U (i+1)) := by
        rw [abs_of_nonneg (mul_nonneg q0 Δ0)]
        exact mul_le_mul_of_nonneg_right q Δ0
      rw [f]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul ((t0 θ h - (t0 θ h)^2*θ)/4 - beta θ), abs_mul ((t0 θ h)^2*h/16)]
      have m1 := mul_le_mul βd s1 (abs_nonneg _) h0.le
      have γ0 : 0 ≤ (t0 θ h)^2*h/16 := by positivity
      rw [abs_of_nonneg γ0]
      have m2 := mul_le_mul γb s2 (abs_nonneg _) (by positivity : (0:ℝ) ≤ h/64)
      have L12 : L ≤ L^2 := le_self_pow₀ (by linarith) two_ne_zero
      have hΔ : 0 ≤ h*(U i - U (i+1)) := mul_nonneg h0.le Δ0
      have m3 := mul_le_mul_of_nonneg_right L12 hΔ
      have e3 : h*(2400*L*(U i - U (i+1))) = 2400*(L*(h*(U i - U (i+1)))) := by ring
      have e4 : h/64*(3*(1200*L)^2*(U i - U (i+1))) = 67500*(L^2*(h*(U i - U (i+1)))) := by ring
      have e5 : 100000*L^2*h*(U i - U (i+1)) = 100000*(L^2*(h*(U i - U (i+1)))) := by ring
      have : 0 ≤ L^2*(h*(U i - U (i+1))) := mul_nonneg (sq_nonneg L) hΔ
      linarith
    have err : |e - (V i - V (i+1))| ≤ 100000*L^2*h*(U i - U (i+1)) + e*(χ i - χ (i+1)) := by
      have χi : χ i = 1 := by simp only [hχ, if_pos c1]
      have e1x : h^2 * e = 1/M := by rw [he]; field_simp
      have Xi := Xt i
      rw [ed] at Xi
      rcases le_or_gt (x (i+1)) θ with c2 | c2
      · have Xj := Xt (i+1)
        rw [dd_eq Pt (show -1 < x (i+1) by linarith [x0 (i+1)]) c2] at Xj
        have s : h^2 * e = h^2 * ((V i + r (U i)) - (V (i+1) + r (U (i+1)))) := by
          rw [e1x, mul_sub, ← Xi, ← Xj, xsucc]; ring
        have s' := mul_left_cancel₀ h2.ne' s
        have : e - (V i - V (i+1)) = r (U i) - r (U (i+1)) := by rw [s']; ring
        rw [this]
        have := mul_nonneg e0.le χm
        linarith
      · have χj : χ (i+1) = 0 := by simp only [hχ, if_neg (not_lt.2 c2.le)]
        have z : U (i+1) = 0 := by simp only [hU]; rw [dd_ge c2.le]; simp
        have Vz : V (i+1) = 0 := by simp only [hV, z]; ring
        have rz : r (U (i+1)) = 0 := by simp only [hr, z]; ring
        rw [rz, sub_zero] at rd
        have a : V i + r (U i) ≤ e := by
          have s : h^2 * (V i + r (U i)) ≤ h^2 * e := by
            rw [← Xi, e1x]; rw [xsucc] at c2; linarith
          exact le_of_mul_le_mul_left s h2
        have b : 0 ≤ V i + r (U i) := by
          have s : h^2 * 0 ≤ h^2 * (V i + r (U i)) := by
            rw [mul_zero, ← Xi]; linarith
          exact le_of_mul_le_mul_left s h2
        rw [Vz, sub_zero, χi, χj, sub_zero, mul_one]
        have e2 : e - V i = (e - (V i + r (U i))) + r (U i) := by ring
        rw [e2]
        refine (abs_add_le _ _).trans ?_
        rw [abs_of_nonneg (by linarith : 0 ≤ e - (V i + r (U i)))]
        linarith
    have step := Pf_step (θ := θ) (c := c) (x := U i) (y := U (i+1)) (B := 300*L) θ0.le β0 (U0 _) dec (by
      have m := mul_le_mul (show 2*beta θ ≤ 3/16 by linarith) ub (U0 i) (by norm_num : (0:ℝ) ≤ 3/16)
      linarith)
    have E := eta_bounds c (U i)
    have Δ0 : 0 ≤ U i - U (i+1) := by linarith
    have sq : (U i - U (i+1))^2 ≤ (2*e) * (U i - U (i+1)) := by
      rw [pow_two]; exact mul_le_mul_of_nonneg_right (dU i a b) Δ0
    have m1 : |eta c (U i) * (e - (V i - V (i+1)))| ≤ 100000*L^2*h*(U i - U (i+1)) + e*(χ i - χ (i+1)) := by
      rw [abs_mul, abs_of_nonneg E.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) E.2).trans err
    have m2 : 4*(300*L)*(U i - U (i+1))^2 ≤ 2400*L*e*(U i - U (i+1)) := by
      have := mul_le_mul_of_nonneg_left sq (show 0 ≤ 4*(300*L) by linarith)
      linarith
    have split : e * eta c (U i) - (Pf θ c (U i) - Pf θ c (U (i+1)))
        = eta c (U i) * (e - (V i - V (i+1)))
          - (Pf θ c (U i) - Pf θ c (U (i+1)) - eta c (U i) * (V i - V (i+1))) := by ring
    rw [split]
    refine (abs_sub _ _).trans ?_
    have step' : |Pf θ c (U i) - Pf θ c (U (i+1)) - eta c (U i) * (V i - V (i+1))|
        ≤ 4*(300*L)*(U i - U (i+1))^2 := step
    linarith
  -- the sum
  have tP := sum_Icc_down (fun i => Pf θ c (U i)) ii
  have tU := sum_Icc_down U ii
  have tχ := sum_Icc_down χ ii
  have Uz : U (i1+1) = 0 := by
    simp only [hU]
    rw [dd_ge (show θ ≤ x (i1+1) from hi)]; simp
  have Ui0 : c+1/2 ≤ U i0 := by
    have a := br_left P (t := t0 θ h) (x := x i0) ⟨le_rfl, P.t0T⟩ (x0 _) lo
    rw [← hLd] at a
    have b : 200*L ≤ U i0 := by
      simp only [hU]; rw [le_div_iff₀ h0]; linarith [a.1]
    linarith
  have tot : |e * (∑ i ∈ Finset.Icc i0 i1, eta c (U i)) - Pf θ c (U i0)|
      ≤ (100000*L^2*h + 2400*L*e) * U i0 + e := by
    have s : e * (∑ i ∈ Finset.Icc i0 i1, eta c (U i)) - Pf θ c (U i0)
        = ∑ i ∈ Finset.Icc i0 i1, (e * eta c (U i) - (Pf θ c (U i) - Pf θ c (U (i+1)))) := by
      rw [sum_sub_distrib, ← mul_sum, tP, Uz, Pf_zero c0, sub_zero]
    rw [s]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum one).trans ?_)
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, tU, tχ, Uz, sub_zero]
    refine add_le_add le_rfl (mul_le_of_le_one_right e0.le ?_)
    simp only [hχ]
    split_ifs <;> linarith
  rw [Pf_high Ui0] at tot
  refine tot.trans ?_
  have u := Ub i0 le_rfl (by omega)
  have a : (100000*L^2*h + 2400*L*e) * U i0 ≤ (100000*L^2*h + 2400*L*h) * (1200*L) :=
    mul_le_mul (by have := mul_le_mul_of_nonneg_left eh (show 0 ≤ 2400*L by linarith); linarith) u
      (U0 _) (by positivity)
  have e1 : (100000*L^2*h + 2400*L*h) * (1200*L) = 120000000*(L^3*h) + 2880000*(L^2*h) := by ring
  have m1 : L^2*h ≤ L^3*h :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by norm_num)) h0.le
  have m2 : h ≤ L^3*h := le_mul_of_one_le_left h0.le (one_le_pow₀ (by linarith))
  have : 0 ≤ L^3*h := by positivity
  have e2 : 2*10^8*L^3*h = 200000000*(L^3*h) := by ring
  linarith

/-- G(t0) is at least -(19/8) theta^3 - o(1) -/
lemma G_init (P : HT θ h) : ∀ᶠ M : ℕ in atTop, ∀ s : Sol M θ (T2 θ h), ∀ i0 i1 : ℕ, i0 ≤ i1 → i1+1 ≤ M →
    (∀ i, i0 ≤ i → i ≤ i1+1 → |(i:ℝ)/M - θ| ≤ (Kc θ+1)*h^2) →
    (i0:ℝ)/M ≤ θ - Kc θ*h^2/2 → θ ≤ ((i1+1 : ℕ):ℝ)/M →
    ((Finset.Icc i0 i1).card : ℝ) ≤ 2*((M:ℝ)*(Kc θ*h^2)) →
    -(19/8*θ^3) - 10^9*(Lc θ)^3*h ≤ Gen M θ h s i0 i1 (t0 θ h) := by
  have h0 := P.h0
  have L4 := P.L4
  have Q := P.pre
  have t0T := P.t0T
  obtain ⟨C, C0, M1, G⟩ := grad_err Q
  have h2 : 0 < h^2 := pow_pos h0 2
  have ev1 : ∀ D : ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ M : ℕ in atTop, D/M ≤ ε := by
    intro D ε εpos
    filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat D).eventually (gt_mem_nhds εpos)] with M hM
    exact hM.le
  have Kp : 0 < Kc θ := by unfold Kc; have : 0 < Lc θ := by linarith
                           positivity
  filter_upwards [eventually_ge_atTop 8, eventually_ge_atTop M1, ev1 (1/h^2) h h0,
    ev1 (32*Kc θ*C/h) h h0] with M M8 MM1 eh Cs s i0 i1 ii i1M near lo hi count
  have M0 : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have Mne : (M:ℝ) ≠ 0 := M0.ne'
  have hne : h ≠ 0 := h0.ne'
  set e : ℝ := 1/((M:ℝ)*h^2) with he
  have e0 : 0 < e := by rw [he]; positivity
  have eh' : e ≤ h := by
    have : 1/h^2/(M:ℝ) = e := by rw [he]; field_simp
    linarith
  have A := a_facts P
  have θ0 := Q.θ0
  have H := (G M MM1 (T2 θ h) t0T s (t0 θ h) (right_mem_Icc.2 Q.t00)).1
  set U : ℕ → ℝ := fun i => 4 * dd θ (t0 θ h) ((i:ℝ)/M) / h with hU
  have cmp : ∀ c : ℝ, 0 ≤ c → ∀ i ∈ Finset.Icc i0 i1,
      |eta c (-2 * s.V i (t0 θ h)/h) - eta c (U i)| ≤ 8*C/((M:ℝ)*h) := by
    intro c c0 i hi'
    rw [Finset.mem_Icc] at hi'
    have iM : i ≤ M := by omega
    have v := (H i iM).1
    have x0 : (0:ℝ) ≤ (i:ℝ)/M := by positivity
    have key : eta c (-2 * vs M θ (t0 θ h) i/h) = eta c (U i) := by
      unfold vs
      rcases le_or_gt ((i:ℝ)/M) θ with c1 | c1
      · have : -2 * Vs θ (t0 θ h) ((i:ℝ)/M)/h = U i := by
          simp only [Vs, if_pos c1, hU]; ring
        rw [this]
      · have z : U i = 0 := by simp only [hU]; rw [dd_ge c1.le]; simp
        have x1 : (i:ℝ)/M ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast iM) M0.le
        have Pt' := Q.flip.par (right_mem_Icc.2 Q.t00)
        have d0 := dd_nonneg Pt' (show -1 < 1-(i:ℝ)/M by linarith)
        have d1 := (dd_le Pt' (show 0 ≤ 1-(i:ℝ)/M by linarith))
        have V0 : 0 ≤ Vs θ (t0 θ h) ((i:ℝ)/M) := by
          simp only [Vs, if_neg (not_le.2 c1), pf]
          set d := dd (1-θ) (t0 θ h) (1-(i:ℝ)/M)
          have tu : t0 θ h ≤ 1/2 := by
            have := P.T1u; unfold t0; linarith
          have den : 0 < 1+2*(t0 θ h)*d := by
            have := mul_nonneg (show 0 ≤ 2*t0 θ h by linarith [Q.t00]) d0; linarith
          have e3 : -2*d + 4*d/(1+2*(t0 θ h)*d) = 2*d*(1-2*(t0 θ h)*d)/(1+2*(t0 θ h)*d) := by
            rw [eq_div_iff den.ne', add_mul, div_mul_cancel₀ _ den.ne']; ring
          rw [e3]
          have : (t0 θ h)*d ≤ 1/2 := by
            have := mul_le_mul tu (d1.trans (by linarith : 1-θ ≤ 1)) d0 (by norm_num : (0:ℝ) ≤ 1/2)
            linarith
          exact div_nonneg (mul_nonneg (by linarith) (by linarith)) den.le
        have neg : -2 * Vs θ (t0 θ h) ((i:ℝ)/M)/h ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) h0.le
        rw [z, eta_low (neg.trans c0), eta_low c0]
    rw [← key]
    refine (eta_lip c _ _).trans ?_
    have : -2 * s.V i (t0 θ h)/h - -2 * vs M θ (t0 θ h) i/h
        = (-2/h) * (s.V i (t0 θ h) - vs M θ (t0 θ h) i) := by ring
    rw [this, abs_mul, abs_div, abs_neg, abs_two, abs_of_pos h0]
    have m := mul_le_mul_of_nonneg_left v (show 0 ≤ 4*(2/h) by positivity)
    have e3 : 4*(2/h)*(C/M) = 8*C/((M:ℝ)*h) := by field_simp; ring
    linarith
  have S : ∀ c : ℝ, 0 ≤ c →
      |e * (∑ i ∈ Finset.Icc i0 i1, eta c (-2 * s.V i (t0 θ h)/h))
        - e * (∑ i ∈ Finset.Icc i0 i1, eta c (U i))| ≤ h/2 := by
    intro c c0
    rw [← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_pos e0]
    have s1 := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (cmp c c0))
    rw [sum_const, nsmul_eq_mul] at s1
    have C8 : 0 ≤ 8*C/((M:ℝ)*h) := div_nonneg (by linarith) (mul_nonneg M0.le h0.le)
    have s2 := s1.trans (mul_le_mul_of_nonneg_right count C8)
    refine (mul_le_mul_of_nonneg_left s2 e0.le).trans ?_
    have e3 : e * (2*((M:ℝ)*(Kc θ*h^2)) * (8*C/((M:ℝ)*h))) = (32*Kc θ*C/h/M)/2 := by
      rw [he]; field_simp; ring
    rw [e3]; linarith
  have R := fun c c0 c4 => riemann P M8 eh' ii i1M near lo hi (c := c) c0 c4
  have R1 := R (a1 θ) A.2.1 (by linarith [A.2.2.1, A.2.2.2.1])
  have R2 := R (a2 θ) A.2.2.2.2 A.2.2.2.1
  have S1 := S (a1 θ) A.2.1
  have S2 := S (a2 θ) A.2.2.2.2
  have v : -(θ*(a2 θ+1/4)) - beta θ*((a2 θ+1/4)^2+1/96) + (θ*(a1 θ+1/4) + beta θ*((a1 θ+1/4)^2+1/96))
      = -(19/8*θ^3) := by
    unfold beta a1 a2
    have := θ0.ne'
    field_simp; ring
  have L3 : h ≤ (Lc θ)^3*h := le_mul_of_one_le_left h0.le (one_le_pow₀ (by linarith))
  have e4 : 10^9*(Lc θ)^3*h = 1000000000*((Lc θ)^3*h) := by ring
  have e5 : 2*10^8*(Lc θ)^3*h = 200000000*((Lc θ)^3*h) := by ring
  unfold Gen
  rw [← he, sum_sub_distrib, mul_sub]
  have x1 := (abs_le.1 R1).1
  have x1' := (abs_le.1 R1).2
  have x2 := (abs_le.1 R2).1
  have y1 := (abs_le.1 S1).2
  have y2 := (abs_le.1 S2).1
  simp only [hU] at y1 y2
  linarith

end Lin.Tilt

/-! ### Part 12 -/
set_option linter.all false
set_option maxHeartbeats 1000000

namespace Lin.Tilt

open Set Real Finset Filter
open scoped Topology

variable {θ h : ℝ}

/-! ## R6: production -/

/-- summation by parts for the R terms -/
lemma sbp (w q : ℕ → ℝ) {i0 i1 : ℕ} (ii : i0 ≤ i1) (w0 : 0 ≤ w i0)
    (mono : ∀ j, i0 ≤ j → j < i1 → w j ≤ w (j+1)) :
    -(w i1 * (q i1)^2/2) ≤ ∑ j ∈ Finset.Icc i0 i1, w j * ((q (j-1))^2 - (q j)^2)/2 := by
  have key : ∀ m, i0+m ≤ i1 → -(w (i0+m) * (q (i0+m))^2/2)
      ≤ ∑ j ∈ Finset.Icc i0 (i0+m), w j * ((q (j-1))^2 - (q j)^2)/2 := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [Nat.add_zero, Finset.Icc_self, sum_singleton]
      have := mul_nonneg w0 (sq_nonneg (q (i0-1)))
      linarith
    | succ m ih =>
      intro hm
      have a := ih (by omega)
      rw [show i0+(m+1) = (i0+m)+1 by ring, Finset.sum_Icc_succ_top (by omega), Nat.add_sub_cancel]
      have mo := mono (i0+m) (by omega) (by omega)
      have := mul_le_mul_of_nonneg_right mo (sq_nonneg (q (i0+m)))
      linarith
  have := key (i1-i0) (by omega)
  rwa [show i0+(i1-i0) = i1 by omega] at this

/-- the production on one time slice -/
lemma prod_bound {M i0 i1 : ℕ} (V W : ℕ → ℝ) (A B As Al : ℕ → ℝ)
    {C ρ h κ Q m e1 κ1 : ℝ}
    (C0 : 0 ≤ C) (h0 : 0 < h) (ρ0 : 0 ≤ ρ) (ρh : ρ*h ≤ 1) (κ0 : 0 ≤ κ) (Q0 : 0 ≤ Q) (m0 : 0 ≤ m)
    (e10 : 0 ≤ e1) (e1m : e1 ≤ m) (κ10 : 0 ≤ κ1) (κ11 : κ1 ≤ 1)
    (θ0 : 0 ≤ θ) (θ1 : θ ≤ 1)
    (i01 : 1 ≤ i0) (ii : i0 ≤ i1) (i1M : i1+1 ≤ M) (i0big : M+1 ≤ 2*i0)
    (near : ∀ k, i0 ≤ k → k ≤ i1 → |(k:ℝ) - M*θ| ≤ M*κ)
    (qL : ∀ j, j < i0+1 → j ≤ M → qz V W j = 0)
    (pR' : ∀ j, i1 ≤ j → j ≤ M → pz V W j = 0)
    (gL : ∀ i, i < i0 → |ga V i| ≤ C/M ∧ |gb W i| ≤ C/M)
    (gR : ∀ i, i1-1 ≤ i → i+1 ≤ M → |ga V i| ≤ C/M ∧ |gb W i| ≤ C/M)
    (qb : ∀ j, i0-1 ≤ j → j ≤ i1 → qz V W j ≤ Q*h^2)
    (A0 : ∀ i ∈ Finset.Icc (i0-1) (i1+1), 0 ≤ As i ∧ 0 ≤ Al i ∧ 0 ≤ B i ∧ A i = As i + Al i)
    (comp : ∀ i ∈ Finset.Icc (i0-1) (i1+1), B i ≤ (1+κ1) * A i - ρ*h * Al i)
    (SA : ∑ i ∈ Finset.Icc (i0-1) (i1+1), A i ≤ m)
    (SAs : ∑ i ∈ Finset.Icc (i0-1) (i1+1), As i ≤ 2*ρ*h + κ1)
    (err : ∑ i ∈ Finset.Icc (i0-1) (i1+1), (|ga V i - A i| + |gb W (i-1) - B i|) ≤ e1) :
    (M:ℝ)*θ*(ρ*h)/2 * (∑ k ∈ Finset.Ico i0 i1, (A k)^2)
      - M * (θ/2*(ρ*h*m*(2*ρ*h+κ1)) + (3*κ1*m^2 + 8*m*e1 + 7*κ*m^2 + 2*Q*h^2*e1 + Q^2*h^4))
      - 3*C^2
    ≤ ∑ j ∈ Finset.Ico 1 (M+1), Sterm M V W j := by
  have M0 : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have Mne : (M:ℝ) ≠ 0 := M0.ne'
  set a : ℕ → ℝ := fun i => ga V i with ha
  set b : ℕ → ℝ := fun i => gb W (i-1) with hb
  have bsucc : ∀ j, gb W j = b (j+1) := fun j => by simp only [hb, Nat.add_sub_cancel]
  have sq : ∀ x : ℝ, |x| ≤ C/M → x^2 ≤ (C/M)^2 := fun x hx => by
    have := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rwa [sq_abs] at this
  have CM : M*(C/(M:ℝ))^2 = C^2/M := by field_simp
  have C20 : (0:ℝ) ≤ C^2/M := div_nonneg (sq_nonneg _) M0.le
  have C2M : C^2/(M:ℝ) ≤ C^2 := div_le_self (sq_nonneg _) (by exact_mod_cast (show 1 ≤ M by omega))
  -- the three ranges
  have range_split : ∑ j ∈ Finset.Ico 1 (M+1), Sterm M V W j
      = ∑ j ∈ Finset.Ico 1 i0, Sterm M V W j + ∑ j ∈ Finset.Icc i0 i1, Sterm M V W j
        + ∑ j ∈ Finset.Ico (i1+1) (M+1), Sterm M V W j := by
    have e : Finset.Icc i0 i1 = Finset.Ico i0 (i1+1) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [e, Finset.sum_Ico_consecutive _ i01 (by omega), Finset.sum_Ico_consecutive _ (by omega) (by omega)]
  have outer : ∀ (I : Finset ℕ), I.card ≤ M → (∀ j ∈ I, |Sterm M V W j| ≤ C^2/M) →
      -(C^2) ≤ ∑ j ∈ I, Sterm M V W j := by
    intro I hc hb'
    have one : ∀ j ∈ I, -(C^2/(M:ℝ)^1) ≤ Sterm M V W j := fun j hj => by
      rw [pow_one]; exact (abs_le.1 (hb' j hj)).1
    have s := sum_le_sum one
    rw [sum_const, nsmul_eq_mul, pow_one] at s
    have c : (I.card:ℝ) ≤ M := by exact_mod_cast hc
    have m1 := mul_le_mul_of_nonneg_right c C20
    have e : (M:ℝ)*(C^2/M) = C^2 := by field_simp
    linarith
  have term : ∀ co x y : ℝ, |co| ≤ M → |x| ≤ C/M → |y| ≤ C/M → |co*(x^2-y^2)/2| ≤ C^2/M := by
    intro co x y c1 c2 c3
    have d : |x^2-y^2| ≤ 2*(C/M)^2 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (sq_nonneg x), abs_of_nonneg (sq_nonneg y)]
      linarith [sq x c2, sq y c3]
    rw [abs_div, abs_mul, abs_two, div_le_iff₀ two_pos]
    refine (mul_le_mul c1 d (abs_nonneg _) M0.le).trans (le_of_eq ?_)
    rw [← CM]; ring
  have Left : -(C^2) ≤ ∑ j ∈ Finset.Ico 1 i0, Sterm M V W j := by
    refine outer _ (by rw [Nat.card_Ico]; omega) fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    have q1 := qL (j-1) (by omega) (by omega)
    have q2 := qL j (by omega) (by omega)
    have g := gL (j-1) (by omega)
    have e : Sterm M V W j = (j:ℝ)*((ga V (j-1))^2 - (gb W (j-1))^2)/2 := by
      unfold Sterm; rw [q1, q2]; ring
    rw [e]
    refine term _ _ _ ?_ g.1 g.2
    rw [Nat.abs_cast]; exact_mod_cast (show j ≤ M by omega)
  have Right : -(C^2) ≤ ∑ j ∈ Finset.Ico (i1+1) (M+1), Sterm M V W j := by
    refine outer _ (by rw [Nat.card_Ico]; omega) fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    have p1 := pR' (j-1) (by omega) (by omega)
    have p2 := pR' j (by omega) (by omega)
    have g := gR (j-1) (by omega) (by omega)
    have Z : ∀ i, pz V W i = 0 → qz V W i = V i - W i := fun i hp => by
      unfold pz pos at hp
      have : W i - V i ≤ 0 := hp ▸ le_max_left _ _
      unfold qz pos
      exact max_eq_left (by linarith)
    have j1 : j-1+1 = j := by omega
    have e : Sterm M V W j = ((M:ℝ)+1-j)*((ga V (j-1))^2 - (gb W (j-1))^2)/2 := by
      unfold Sterm
      rw [Z _ p1, Z _ p2]
      unfold ga gb
      rw [j1]; ring
    rw [e]
    refine term _ _ _ ?_ g.1 g.2
    have jM : (j:ℝ) ≤ M := by exact_mod_cast (show j ≤ M by omega)
    have j1' : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
    rw [abs_of_nonneg (by linarith)]; linarith
  -- the middle range
  set I := Finset.Icc i0 i1 with hI
  set J := Finset.Icc (i0-1) (i1+1) with hJ
  set mainT : ℕ → ℝ := fun j => (j:ℝ)*((a (j-1))^2 - (b j)^2)/2 with hmain
  set wt : ℕ → ℝ := fun j => 2*(j:ℝ) - M - 1 with hwt
  have mid : ∀ j ∈ I, Sterm M V W j = mainT j + (wt j * (qz V W (j-1) * a (j-1) + qz V W j * b j)
      + wt j * ((qz V W (j-1))^2 - (qz V W j)^2)/2) := by
    intro j hj
    rw [hI, Finset.mem_Icc] at hj
    have j1 : j-1+1 = j := by omega
    have e : gb W (j-1) = b j := rfl
    unfold Sterm
    rw [e]
    simp only [hmain, hwt, ha]; ring
  have wt0 : ∀ j ∈ I, 0 ≤ wt j ∧ wt j ≤ M := by
    intro j hj
    rw [hI, Finset.mem_Icc] at hj
    have u : (M:ℝ)+1 ≤ 2*(j:ℝ) := by exact_mod_cast (show M+1 ≤ 2*j by omega)
    have v : (j:ℝ) ≤ M := by exact_mod_cast (show j ≤ M by omega)
    simp only [hwt]; constructor <;> linarith
  have errA : ∀ i ∈ J, |a i - A i| ≤ e1 ∧ |b i - B i| ≤ e1 := by
    intro i hi
    have s := (single_le_sum (f := fun i => |ga V i - A i| + |gb W (i-1) - B i|)
      (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) hi).trans err
    have x := abs_nonneg (ga V i - A i)
    have y := abs_nonneg (gb W (i-1) - B i)
    exact ⟨by simp only [ha]; linarith, by simp only [hb]; linarith⟩
  have errS : ∑ i ∈ J, |a i - A i| ≤ e1 ∧ ∑ i ∈ J, |b i - B i| ≤ e1 := by
    constructor
    · refine le_trans (sum_le_sum fun i _ => ?_) err
      have := abs_nonneg (gb W (i-1) - B i)
      simp only [ha]; linarith
    · refine le_trans (sum_le_sum fun i _ => ?_) err
      have := abs_nonneg (ga V i - A i)
      simp only [hb]; linarith
  have mem : ∀ j, i0 - 1 ≤ j → j ≤ i1+1 → j ∈ J := fun j x y => by
    rw [hJ, Finset.mem_Icc]; exact ⟨x, y⟩
  have shiftsum : ∑ j ∈ I, |a (j-1) - A (j-1)| ≤ e1 := by
    have inj : Set.InjOn (fun j => j-1) (I : Set ℕ) := by
      intro x hx y hy hxy
      rw [hI, Finset.coe_Icc] at hx hy
      have a1 := hx.1
      have a2 := hy.1
      simp only at hxy; omega
    rw [← sum_image (f := fun i => |a i - A i|) inj]
    refine le_trans (sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) (fun _ _ _ => abs_nonneg _)) errS.1
    rw [Finset.mem_image] at hj
    obtain ⟨x, hx, rfl⟩ := hj
    rw [hI, Finset.mem_Icc] at hx
    exact mem _ (by omega) (by omega)
  have subI : ∀ f : ℕ → ℝ, (∀ j, 0 ≤ f j) → ∑ j ∈ I, f j ≤ ∑ j ∈ J, f j := by
    intro f f0
    refine sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) (fun j _ _ => f0 j)
    rw [hI, Finset.mem_Icc] at hj
    exact mem _ (by omega) (by omega)
  have Qterm : -(2*(M:ℝ)*(Q*h^2)*e1)
      ≤ ∑ j ∈ I, wt j * (qz V W (j-1) * a (j-1) + qz V W j * b j) := by
    have one : ∀ j ∈ I, -((M:ℝ)*(Q*h^2)) * (|a (j-1) - A (j-1)| + |b j - B j|)
        ≤ wt j * (qz V W (j-1) * a (j-1) + qz V W j * b j) := by
      intro j hj
      have w := wt0 j hj
      have hj' := hj
      rw [hI, Finset.mem_Icc] at hj'
      have low : ∀ x X : ℝ, 0 ≤ X → -|x - X| ≤ x := fun x X hX => by
        have := (abs_le.1 (le_refl |x - X|)).1; linarith
      have k1 : ∀ q x X : ℝ, 0 ≤ q → q ≤ Q*h^2 → 0 ≤ X → -((Q*h^2)*|x - X|) ≤ q*x := by
        intro q x X q0 qh hX
        have m1 := mul_le_mul_of_nonneg_left (low x X hX) q0
        have m2 := mul_le_mul_of_nonneg_right qh (abs_nonneg (x - X))
        linarith
      have A1 : 0 ≤ A (j-1) := by
        have z := A0 (j-1) (mem _ (by omega) (by omega))
        rw [z.2.2.2]; exact add_nonneg z.1 z.2.1
      have B1 : 0 ≤ B j := (A0 j (mem _ (by omega) (by omega))).2.2.1
      have s1 := k1 (qz V W (j-1)) (a (j-1)) (A (j-1)) (pos_nonneg _)
        (qb _ (by omega) (by omega)) A1
      have s2 := k1 (qz V W j) (b j) (B j) (pos_nonneg _) (qb _ (by omega) hj'.2) B1
      have s := mul_le_mul_of_nonneg_left (add_le_add s1 s2) w.1
      refine le_trans ?_ s
      have n : 0 ≤ (Q*h^2) * (|a (j-1) - A (j-1)| + |b j - B j|) :=
        mul_nonneg (mul_nonneg Q0 (sq_nonneg h)) (add_nonneg (abs_nonneg _) (abs_nonneg _))
      have := mul_le_mul_of_nonneg_right w.2 n
      linarith
    refine le_trans ?_ (sum_le_sum one)
    rw [← mul_sum, sum_add_distrib]
    have s2 := (subI (fun j => |b j - B j|) (fun _ => abs_nonneg _)).trans errS.2
    have c : 0 ≤ (M:ℝ)*(Q*h^2) := mul_nonneg M0.le (mul_nonneg Q0 (sq_nonneg h))
    have := mul_le_mul_of_nonneg_left (add_le_add shiftsum s2) c
    linarith
  have Rterm : -((M:ℝ)*(Q*h^2)^2/2) ≤ ∑ j ∈ I, wt j * ((qz V W (j-1))^2 - (qz V W j)^2)/2 := by
    have w0 := (wt0 i0 (by rw [hI, Finset.mem_Icc]; omega)).1
    have s := sbp wt (qz V W) ii w0 (fun j _ _ => by simp only [hwt]; push_cast; linarith)
    refine le_trans ?_ s
    have w1 := wt0 i1 (by rw [hI, Finset.mem_Icc]; omega)
    have q1 := pow_le_pow_left₀ (pos_nonneg (V i1 - W i1)) (qb i1 (by omega) le_rfl) 2
    have := mul_le_mul w1.2 q1 (sq_nonneg _) M0.le
    unfold qz
    linarith
  -- the main term, shifted
  set K := Finset.Ico i0 i1 with hK
  have Main : ∑ k ∈ K, (k:ℝ)*((a k)^2 - (b k)^2)/2 - C^2/M/2 ≤ ∑ j ∈ I, mainT j := by
    have s1 : ∑ k ∈ K, (k:ℝ)*(a k)^2 ≤ ∑ j ∈ I, (j:ℝ)*(a (j-1))^2 := by
      have inj : Set.InjOn (fun k : ℕ => k+1) (K : Set ℕ) := fun x _ y _ hxy => Nat.succ_injective hxy
      have e : ∑ k ∈ K, ((k+1 : ℕ):ℝ)*(a k)^2 = ∑ j ∈ K.image (fun k : ℕ => k+1), (j:ℝ)*(a (j-1))^2 := by
        rw [sum_image inj]
        exact sum_congr rfl fun k _ => by rw [Nat.add_sub_cancel]
      have le1 : ∑ k ∈ K, (k:ℝ)*(a k)^2 ≤ ∑ k ∈ K, ((k+1 : ℕ):ℝ)*(a k)^2 :=
        sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (sq_nonneg _)
      refine le1.trans (e.le.trans (sum_le_sum_of_subset_of_nonneg (fun j hj => ?_)
        (fun j _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))))
      rw [Finset.mem_image] at hj
      obtain ⟨x, hx, rfl⟩ := hj
      rw [hK, Finset.mem_Ico] at hx
      rw [hI, Finset.mem_Icc]; omega
    have s2 : ∑ j ∈ I, (j:ℝ)*(b j)^2 = ∑ k ∈ K, (k:ℝ)*(b k)^2 + (i1:ℝ)*(b i1)^2 := by
      have e : I = Finset.Ico i0 (i1+1) := by
        ext x; simp only [hI, Finset.mem_Icc, Finset.mem_Ico]; omega
      rw [e, Finset.sum_Ico_succ_top ii]
    have s3 : (i1:ℝ)*(b i1)^2 ≤ C^2/M := by
      have g := (gR (i1-1) le_rfl (by omega)).2
      have q := sq _ g
      have c : (i1:ℝ) ≤ M := by exact_mod_cast (show i1 ≤ M by omega)
      rw [← CM]
      exact mul_le_mul c q (sq_nonneg _) M0.le
    have e1' : ∑ k ∈ K, (k:ℝ)*((a k)^2 - (b k)^2)/2
        = (∑ k ∈ K, (k:ℝ)*(a k)^2 - ∑ k ∈ K, (k:ℝ)*(b k)^2)/2 := by
      rw [← sum_sub_distrib, sum_div]; exact sum_congr rfl fun k _ => by ring
    have e2 : ∑ j ∈ I, mainT j = (∑ j ∈ I, (j:ℝ)*(a (j-1))^2 - ∑ j ∈ I, (j:ℝ)*(b j)^2)/2 := by
      rw [← sum_sub_distrib, sum_div]
      exact sum_congr rfl fun k _ => by simp only [hmain]; ring
    rw [e1', e2]; linarith
  have subK : ∀ f : ℕ → ℝ, (∀ j, 0 ≤ f j) → ∑ j ∈ K, f j ≤ ∑ j ∈ J, f j := by
    intro f f0
    refine sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) (fun j _ _ => f0 j)
    rw [hK, Finset.mem_Ico] at hj
    exact mem _ (by omega) (by omega)
  have KJ : ∀ k ∈ K, k ∈ J := fun k hk => by
    rw [hK, Finset.mem_Ico] at hk
    exact mem _ (by omega) (by omega)
  have Apos : ∀ i ∈ J, 0 ≤ A i := fun i hi => by
    have z := A0 i hi
    rw [z.2.2.2]; exact add_nonneg z.1 z.2.1
  have Am : ∀ i ∈ J, A i ≤ m := fun i hi => (single_le_sum Apos hi).trans SA
  have Bm : ∀ i ∈ J, B i ≤ 2*A i := fun i hi => by
    have c := comp i hi
    have z := A0 i hi
    have n : 0 ≤ ρ*h*Al i := mul_nonneg (mul_nonneg ρ0 h0.le) z.2.1
    have q := mul_le_mul_of_nonneg_right (show 1+κ1 ≤ 2 by linarith) (Apos i hi)
    linarith
  have ab : ∀ i ∈ J, |a i| ≤ 2*m ∧ |b i| ≤ 3*m := by
    intro i hi
    have z := errA i hi
    have x1 := abs_sub_abs_le_abs_sub (a i) (A i)
    have x2 := abs_sub_abs_le_abs_sub (b i) (B i)
    rw [abs_of_nonneg (Apos i hi)] at x1
    rw [abs_of_nonneg (A0 i hi).2.2.1] at x2
    have := Am i hi
    have := Bm i hi
    exact ⟨by linarith [z.1], by linarith [z.2]⟩
  have absa : ∑ k ∈ K, |a k| ≤ 2*m := by
    have one : ∀ k ∈ K, |a k| ≤ A k + |a k - A k| := fun k hk => by
      have x1 := abs_sub_abs_le_abs_sub (a k) (A k)
      rw [abs_of_nonneg (Apos k (KJ k hk))] at x1
      linarith
    refine (sum_le_sum one).trans ?_
    rw [sum_add_distrib]
    have s1 : ∑ k ∈ K, A k ≤ m := le_trans (sum_le_sum_of_subset_of_nonneg KJ (fun j hj _ => Apos j hj)) SA
    have s2 := (subK (fun k => |a k - A k|) (fun _ => abs_nonneg _)).trans errS.1
    linarith
  have absb : ∑ k ∈ K, |b k| ≤ 3*m := by
    have one : ∀ k ∈ K, |b k| ≤ 2*A k + |b k - B k| := fun k hk => by
      have x2 := abs_sub_abs_le_abs_sub (b k) (B k)
      rw [abs_of_nonneg (A0 k (KJ k hk)).2.2.1] at x2
      have := Bm k (KJ k hk)
      linarith
    refine (sum_le_sum one).trans ?_
    rw [sum_add_distrib, ← mul_sum]
    have s1 : ∑ k ∈ K, A k ≤ m := le_trans (sum_le_sum_of_subset_of_nonneg KJ (fun j hj _ => Apos j hj)) SA
    have s2 := (subK (fun k => |b k - B k|) (fun _ => abs_nonneg _)).trans errS.2
    linarith
  have sqsum : ∀ (f : ℕ → ℝ) (c d : ℝ), 0 ≤ c → (∀ k ∈ K, |f k| ≤ c) → ∑ k ∈ K, |f k| ≤ d →
      ∑ k ∈ K, (f k)^2 ≤ c*d := by
    intro f c d c0 h1 h2
    have one : ∀ k ∈ K, (f k)^2 ≤ c * |f k| := fun k hk => by
      rw [← sq_abs, pow_two]; exact mul_le_mul_of_nonneg_right (h1 k hk) (abs_nonneg _)
    refine (sum_le_sum one).trans ?_
    rw [← mul_sum]; exact mul_le_mul_of_nonneg_left h2 c0
  have Sa2 := sqsum a (2*m) (2*m) (by linarith) (fun k hk => (ab k (KJ k hk)).1) absa
  have Sb2 := sqsum b (3*m) (3*m) (by linarith) (fun k hk => (ab k (KJ k hk)).2) absb
  have SA2 : ∑ k ∈ K, (A k)^2 ≤ m*m := by
    refine sqsum A m m m0 (fun k hk => ?_) ?_
    · rw [abs_of_nonneg (Apos k (KJ k hk))]; exact Am k (KJ k hk)
    · rw [sum_congr rfl fun k hk => abs_of_nonneg (Apos k (KJ k hk))]
      exact le_trans (sum_le_sum_of_subset_of_nonneg KJ (fun j hj _ => Apos j hj)) SA
  -- weights j replaced by M theta
  have weight : (M:ℝ)*θ/2 * (∑ k ∈ K, ((a k)^2 - (b k)^2)) - 7*M*κ*m^2
      ≤ ∑ k ∈ K, (k:ℝ)*((a k)^2 - (b k)^2)/2 := by
    have one : ∀ k ∈ K, (M:ℝ)*θ/2*((a k)^2 - (b k)^2) - M*κ/2*((a k)^2 + (b k)^2)
        ≤ (k:ℝ)*((a k)^2 - (b k)^2)/2 := by
      intro k hk
      rw [hK, Finset.mem_Ico] at hk
      have n := near k hk.1 (by omega)
      have d : |(a k)^2 - (b k)^2| ≤ (a k)^2 + (b k)^2 := by
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
      have p := mul_le_mul n d (abs_nonneg _) (mul_nonneg M0.le κ0)
      rw [← abs_mul] at p
      have := (abs_le.1 p).1
      linarith
    refine le_trans ?_ (sum_le_sum one)
    simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum]
    have s : ∑ k ∈ K, (a k)^2 + ∑ k ∈ K, (b k)^2 ≤ 14*m^2 := by
      have e : 2*m*(2*m) + 3*m*(3*m) = 13*m^2 := by ring
      have := sq_nonneg m
      linarith
    have := mul_le_mul_of_nonneg_left s (show 0 ≤ (M:ℝ)*κ/2 by
      have := mul_nonneg M0.le κ0; linarith)
    linarith
  -- a, b replaced by A, B
  have repl : ∑ k ∈ K, ((A k)^2 - (B k)^2) - 8*m*e1 ≤ ∑ k ∈ K, ((a k)^2 - (b k)^2) := by
    have one : ∀ k ∈ K, ((A k)^2 - (B k)^2) - (3*m*|a k - A k| + 5*m*|b k - B k|)
        ≤ (a k)^2 - (b k)^2 := by
      intro k hk
      have j := KJ k hk
      have z := ab k j
      have x1 : |(a k)^2 - (A k)^2| ≤ 3*m*|a k - A k| := by
        have e : (a k)^2 - (A k)^2 = (a k + A k)*(a k - A k) := by ring
        rw [e, abs_mul]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        refine (abs_add_le _ _).trans ?_
        rw [abs_of_nonneg (Apos k j)]; linarith [z.1, Am k j]
      have x2 : |(b k)^2 - (B k)^2| ≤ 5*m*|b k - B k| := by
        have e : (b k)^2 - (B k)^2 = (b k + B k)*(b k - B k) := by ring
        rw [e, abs_mul]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        refine (abs_add_le _ _).trans ?_
        rw [abs_of_nonneg (A0 k j).2.2.1]; linarith [z.2, Am k j, Bm k j]
      have y1 := (abs_le.1 x1).1
      have y2 := (abs_le.1 x2).2
      linarith
    refine le_trans ?_ (sum_le_sum one)
    simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum]
    have s1 := (subK (fun k => |a k - A k|) (fun _ => abs_nonneg _)).trans errS.1
    have s2 := (subK (fun k => |b k - B k|) (fun _ => abs_nonneg _)).trans errS.2
    have t1 := mul_le_mul_of_nonneg_left s1 (show 0 ≤ 3*m by linarith)
    have t2 := mul_le_mul_of_nonneg_left s2 (show 0 ≤ 5*m by linarith)
    linarith
  -- (4)
  have four : ρ*h*(∑ k ∈ K, (A k)^2) - ρ*h*m*(2*ρ*h+κ1) - 3*κ1*m^2 ≤ ∑ k ∈ K, ((A k)^2 - (B k)^2) := by
    have one : ∀ k ∈ K, ρ*h*(A k)^2 - ρ*h*m*As k - 3*κ1*(A k)^2 ≤ (A k)^2 - (B k)^2 := by
      intro k hk
      have j := KJ k hk
      have z := A0 k j
      have c := comp k j
      have B0 := z.2.2.1
      have Al0 := z.2.1
      have As0 := z.1
      have AlA : Al k ≤ A k := by rw [z.2.2.2]; linarith
      have A0' := Apos k j
      have rh : 0 ≤ ρ*h := mul_nonneg ρ0 h0.le
      set x := (1+κ1) * A k with hx
      set y := ρ*h * Al k with hy
      have y0 : 0 ≤ y := mul_nonneg rh Al0
      have B2 : (B k)^2 ≤ (x - y)^2 := pow_le_pow_left₀ B0 c 2
      have yy : y^2 ≤ ρ*h*(Al k*A k) := by
        have s : y ≤ Al k := by
          have := mul_le_mul_of_nonneg_right ρh Al0; linarith
        have t : y ≤ ρ*h*A k := mul_le_mul_of_nonneg_left AlA rh
        have s' : y*y ≤ Al k*(ρ*h*A k) := mul_le_mul s t y0 Al0
        have e : Al k*(ρ*h*A k) = ρ*h*(Al k*A k) := by ring
        rw [pow_two]; linarith
      have xy : A k*y ≤ x*y := by
        refine mul_le_mul_of_nonneg_right ?_ y0
        have := mul_nonneg κ10 A0'
        linarith
      have x2 : x^2 ≤ (1+3*κ1)*(A k)^2 := by
        have e : x^2 = (1+2*κ1+κ1^2)*(A k)^2 := by rw [hx]; ring
        have s : κ1^2 ≤ κ1 := by rw [pow_two]; exact mul_le_of_le_one_left κ10 κ11
        rw [e]; exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      have AAl : (A k)^2 - m*As k ≤ A k*Al k := by
        have e : A k*Al k = (A k)^2 - A k*As k := by
          have : Al k = A k - As k := by rw [z.2.2.2]; ring
          rw [this]; ring
        have := mul_le_mul_of_nonneg_right (Am k j) As0
        linarith
      have l := mul_le_mul_of_nonneg_left AAl rh
      have e1' : (x-y)^2 = x^2 - 2*(x*y) + y^2 := by ring
      have e2 : A k*y = ρ*h*(A k*Al k) := by rw [hy]; ring
      have e3 : ρ*h*(Al k*A k) = ρ*h*(A k*Al k) := by ring
      linarith
    refine le_trans ?_ (sum_le_sum one)
    rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
    have s1 : ∑ k ∈ K, As k ≤ 2*ρ*h + κ1 :=
      le_trans (sum_le_sum_of_subset_of_nonneg KJ (fun j hj _ => (A0 j hj).1)) SAs
    have t1 := mul_le_mul_of_nonneg_left s1 (show 0 ≤ ρ*h*m from mul_nonneg (mul_nonneg ρ0 h0.le) m0)
    have t2 := mul_le_mul_of_nonneg_left SA2 (show 0 ≤ 3*κ1 by linarith)
    have e : 3*κ1*(m*m) = 3*κ1*m^2 := by ring
    linarith
  -- assembly
  have Mθ : 0 ≤ (M:ℝ)*θ/2 := by have := mul_nonneg M0.le θ0; linarith
  have c1 := mul_le_mul_of_nonneg_left (show ρ*h*(∑ k ∈ K, (A k)^2) - ρ*h*m*(2*ρ*h+κ1) - 3*κ1*m^2
      - 8*m*e1 ≤ ∑ k ∈ K, ((a k)^2 - (b k)^2) by linarith) Mθ
  have midsum : ∑ j ∈ I, Sterm M V W j = ∑ j ∈ I, mainT j
      + (∑ j ∈ I, wt j * (qz V W (j-1) * a (j-1) + qz V W j * b j)
        + ∑ j ∈ I, wt j * ((qz V W (j-1))^2 - (qz V W j)^2)/2) := by
    rw [sum_congr rfl mid, sum_add_distrib, sum_add_distrib]
  have low1 : (M:ℝ)*θ/2*(3*κ1*m^2) ≤ M*(3*κ1*m^2) := by
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by linarith) (sq_nonneg _))
    have := mul_le_mul_of_nonneg_left θ1 M0.le; linarith
  have low2 : (M:ℝ)*θ/2*(8*m*e1) ≤ M*(8*m*e1) := by
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by linarith) e10)
    have := mul_le_mul_of_nonneg_left θ1 M0.le; linarith
  have C3 : 0 ≤ (M:ℝ)*(Q^2*h^4) := mul_nonneg M0.le (mul_nonneg (sq_nonneg _) (pow_nonneg h0.le 4))
  have e4 : (M:ℝ)*(Q*h^2)^2/2 = M*(Q^2*h^4)/2 := by ring
  rw [range_split, midsum]
  linarith

end Lin.Tilt

/-! ### Part 13 -/
set_option linter.all false
set_option maxHeartbeats 1000000

namespace Lin.Tilt

open Set Real Finset Filter
open scoped Topology

variable {θ h : ℝ}

/-! ## R6: the lower bound at the final time -/

lemma reidx (f : ℕ → ℝ) (S : Finset ℕ) (f0 : ∀ k ∈ S, 0 ≤ f k) {a b j1 : ℕ} (ja : j1 ≤ a)
    (m : ∀ i ∈ Finset.Icc a b, i - j1 ∈ S) :
    ∑ i ∈ Finset.Icc a b, f (i - j1) ≤ ∑ k ∈ S, f k := by
  have inj : Set.InjOn (fun i : ℕ => i - j1) (Finset.Icc a b : Set ℕ) := by
    intro x hx y hy hxy
    rw [Finset.coe_Icc] at hx hy
    have a1 := hx.1
    have a2 := hy.1
    simp only at hxy; omega
  rw [← sum_image (f := f) inj]
  refine sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun k hk _ => f0 k hk)
  rw [Finset.mem_image] at hk
  obtain ⟨x, hx, rfl⟩ := hk
  exact m x hx

lemma sum_prev (f : ℕ → ℝ) {i0 i1 : ℕ} (i01 : 1 ≤ i0) (ii : i0 ≤ i1) :
    ∑ i ∈ Finset.Icc i0 i1, f (i-1) = f (i0-1) + ∑ k ∈ Finset.Ico i0 i1, f k := by
  have e : ∑ i ∈ Finset.Icc i0 i1, f (i-1) = ∑ k ∈ Finset.Ico (i0-1) i1, f k := by
    have e1 : Finset.Icc i0 i1 = Finset.Ico i0 (i1+1) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [e1, sum_Ico_eq_sum_range, sum_Ico_eq_sum_range,
      show i1+1-i0 = i1-(i0-1) by omega]
    exact sum_congr rfl fun k _ => by rw [show i0+k-1 = i0-1+k by omega]
  rw [e, sum_eq_sum_Ico_succ_bot (by omega : i0-1 < i1), show i0-1+1 = i0 by omega]

theorem tilt_lower (P : HT θ h) (Tiny : h ≤ 1/(10^100*(Lc θ)^20)) :
    ∀ᶠ M : ℕ in atTop, ∀ s : Sol M θ (T2 θ h),
      4*θ - 2 + h^4/(10^28*(Lc θ)^6) ≤ Ssum s (T2 θ h) / (M+1) := by
  have L4 : (4:ℝ) ≤ Lc θ := le_max_left _ _
  have Lθ : 2*θ/(2*θ-1) ≤ Lc θ := le_max_right _ _
  have KcL : Kc θ = 40000*(Lc θ)^2 := by unfold Kc; ring
  set L := Lc θ with hL
  have L0 : (0:ℝ) < L := by linarith
  have L1 : (1:ℝ) ≤ L := by linarith
  have h0 := P.h0
  have θl := P.θl
  have θ1 := P.θ1
  have θ0 : (0:ℝ) < θ := by linarith
  have Lp : ∀ n : ℕ, (1:ℝ) ≤ L^n := fun n => one_le_pow₀ L1
  have Tiny' : h * (10^100*L^20) ≤ 1 := by
    rw [le_div_iff₀ (by have := Lp 20; positivity)] at Tiny; exact Tiny
  have hsmall : ∀ (c : ℝ) (n : ℕ), 0 ≤ c → c ≤ 10^100 → n ≤ 20 → c*L^n*h ≤ 1 := by
    intro c n c0 c1 n20
    have p : L^n ≤ L^20 := pow_le_pow_right₀ L1 n20
    have m := mul_le_mul c1 p (by have := Lp n; linarith) (by positivity)
    have := mul_le_mul_of_nonneg_right m h0.le
    linarith
  have h1 : h ≤ 1 := by
    have := hsmall 1 0 zero_le_one (by norm_num) (by norm_num)
    simpa using this
  have h4 : 0 < h^4 := pow_pos h0 4
  -- the gap theta - 1/2
  have gap : 1/(2*L) ≤ θ - 1/2 := by
    have d : (0:ℝ) < 2*θ-1 := by linarith
    rw [div_le_iff₀ d] at Lθ
    rw [div_le_iff₀ (by positivity)]
    have m := mul_le_mul_of_nonneg_left (show 1 ≤ 2*θ by linarith) zero_le_one
    linarith
  set κ := Kc θ*h^2 with hκ
  have κL : κ = 40000*L^2*h^2 := by rw [hκ, KcL]
  have κ0 : 0 < κ := by rw [κL]; positivity
  have κh : κ ≤ h := by
    have s := hsmall 40000 2 (by norm_num) (by norm_num) (by norm_num)
    have := mul_le_mul_of_nonneg_right s h0.le
    rw [κL]; linarith
  have κsmall : κ ≤ 1/(4*L) := by
    refine κh.trans ?_
    rw [le_div_iff₀ (by positivity)]
    have := hsmall 4 1 (by norm_num) (by norm_num) (by norm_num)
    rw [pow_one] at this; linarith
  have κθ : θ + 3*κ/4 ≤ 1 := by
    have a := P.hs
    rw [← hL, le_div_iff₀ (by have := Lp 10; positivity)] at a
    have b : 1 ≤ (10^20*L^10) := by
      have := Lp 10
      have e : (1:ℝ) ≤ 10^20 := by norm_num
      exact one_le_mul_of_one_le_of_one_le e this
    have := mul_le_mul_of_nonneg_left b h0.le
    linarith
  -- constants of the sector system
  set ρ : ℝ := 1/(10^19*L^4) with hρ
  have ρ0 : 0 < ρ := by rw [hρ]; positivity
  have ρ1 : ρ ≤ 1 := by
    rw [hρ, div_le_one (by positivity)]
    have := Lp 4
    exact one_le_mul_of_one_le_of_one_le (by norm_num) this
  set lam : ℝ := 1/(10^6*L^2) with hlam
  have lam0 : 0 < lam := by rw [hlam]; positivity
  set κc : ℝ := θ*ρ*lam/2 with hκc
  have κcv : κc = θ/(2*10^25*L^6) := by rw [hκc, hρ, hlam]; field_simp <;> ring
  have κc0 : 0 < κc := by rw [κcv]; positivity
  set m : ℝ := 4700*mu θ h with hm
  have mv : m = 423000000*L^2*h := by rw [hm]; unfold mu; rw [← hL]; ring
  set e1 : ℝ := 10^15*L^4*h^3 with he1
  set κ1 : ℝ := 10000000*(mu θ h)^2 with hκ1
  have κ1v : κ1 = 81000000000000000*L^4*h^2 := by rw [hκ1]; unfold mu; rw [← hL]; ring
  have m0 : 0 ≤ m := by rw [mv]; positivity
  have e10 : 0 ≤ e1 := by rw [he1]; positivity
  have e1L : e1 ≤ L^2*h := by
    have s := hsmall (10^15) 2 (by norm_num) (by norm_num) (by norm_num)
    have s' : (10^15*L^2*h) * h ≤ 1 := by
      have := mul_le_mul s h1 h0.le zero_le_one
      linarith
    have := mul_le_mul_of_nonneg_left s' (show 0 ≤ L^2*h by positivity)
    rw [he1]; linarith
  have e1m : e1 ≤ m := by
    have p : 0 ≤ L^2*h := by positivity
    rw [mv]; linarith
  have κ10 : 0 ≤ κ1 := by rw [κ1v]; positivity
  have κ11 : κ1 ≤ 1 := by
    have s := hsmall 81000000000000000 4 (by norm_num) (by norm_num) (by norm_num)
    have := mul_le_mul s h1 h0.le zero_le_one
    rw [κ1v]; linarith
  set Q : ℝ := Qc θ with hQ
  have Qv : Q = 10^18*L^4 := by rw [hQ]; unfold Qc; rw [← hL]
  have Q0 : 0 ≤ Q := by rw [Qv]; positivity
  set ε : ℝ := h^4/(10^28*L^6) with hε
  have ε0 : 0 < ε := by rw [hε]; positivity
  set E4 : ℝ := 3*κ1*m^2 + 8*m*e1 + 7*κ*m^2 + 2*Q*h^2*e1 + Q^2*h^4 with hE4
  obtain ⟨C, C0, hext⟩ := ext_facts P
  obtain ⟨M1, hbar⟩ := barrier P
  have big1 : ∀ᶠ M : ℕ in atTop, C^2/h^20 ≤ (M:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  have big2 : ∀ᶠ M : ℕ in atTop, 100/κ + 8 ≤ (M:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [hext, eventually_ge_atTop M1, sec2T P, S_t0 P ε ε0, G_init P, big1, big2]
    with M hE hM1 hsec hS0 hG0 b1 b2
  intro s
  have M8 : (8:ℝ) ≤ M := by
    have : 0 ≤ 100/κ := by positivity
    linarith
  have M0 : (0:ℝ) < M := by linarith
  have Mne : (M:ℝ) ≠ 0 := M0.ne'
  have Mκ : 100 ≤ (M:ℝ)*κ := by
    have : 100/κ ≤ (M:ℝ) := by linarith
    rwa [div_le_iff₀ κ0] at this
  have C2 : C^2 ≤ (M:ℝ)*h^20 := by rwa [div_le_iff₀ (pow_pos h0 20)] at b1
  have CM0 : 0 ≤ C/M := div_nonneg C0 M0.le
  have CM2 : (C/M)^2 ≤ h^20 := by
    rw [div_pow, div_le_iff₀ (pow_pos M0 2)]
    refine C2.trans ?_
    have := mul_le_mul_of_nonneg_right (show (M:ℝ) ≤ M^2 by
      rw [pow_two]; exact le_mul_of_one_le_left M0.le (by linarith)) (pow_nonneg h0.le 20)
    linarith
  have CM10 : C/M ≤ h^10 := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (pow_nonneg h0.le 10) ?_
    rw [← pow_mul]; exact CM2
  have CMh3 : C/M ≤ h^3 := CM10.trans (pow_le_pow_of_le_one h0.le h1 (by norm_num))
  have C2M : C^2/M ≤ h^20 := by rwa [div_le_iff₀ M0, mul_comm]
  -- the window indices
  set i0 : ℕ := ⌊(M:ℝ)*(θ - κ/2)⌋₊ with hi0
  set i1 : ℕ := ⌈(M:ℝ)*(θ + κ/2)⌉₊ + 1 with hi1
  have κhalf : κ ≤ 1/16 := by
    refine κsmall.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have pos1 : 0 ≤ (M:ℝ)*(θ - κ/2) := mul_nonneg M0.le (by linarith)
  have pos2 : 0 ≤ (M:ℝ)*(θ + κ/2) := mul_nonneg M0.le (by linarith)
  have i0u : (i0:ℝ) ≤ M*(θ - κ/2) := Nat.floor_le pos1
  have i0l : (M:ℝ)*(θ - κ/2) - 1 < i0 := by
    have := Nat.lt_floor_add_one ((M:ℝ)*(θ - κ/2))
    rw [← hi0] at this; linarith
  have i1l : (M:ℝ)*(θ + κ/2) + 1 ≤ i1 := by
    have := Nat.le_ceil ((M:ℝ)*(θ + κ/2))
    rw [hi1]; push_cast; linarith
  have i1u : (i1:ℝ) < M*(θ + κ/2) + 2 := by
    have := Nat.ceil_lt_add_one pos2
    rw [hi1]; push_cast; linarith
  have i0big : M+1 ≤ 2*i0 := by
    have a : (M:ℝ)/(4*L) ≤ i0 - M/2 - 0 + (-1) + 1 := by
      have u := mul_le_mul_of_nonneg_left gap M0.le
      have v := mul_le_mul_of_nonneg_left κsmall M0.le
      have e1' : (M:ℝ)*(1/(2*L)) = 2*(M/(4*L)) := by field_simp; ring
      have e2' : (M:ℝ)*(1/(4*L)) = M/(4*L) := by ring
      linarith
    have b : 100 ≤ (M:ℝ)/(4*L) := by
      have v := mul_le_mul_of_nonneg_left κsmall M0.le
      have e2' : (M:ℝ)*(1/(4*L)) = M/(4*L) := by ring
      linarith
    have c : (M:ℝ)+1 ≤ 2*i0 := by linarith
    exact_mod_cast c
  have i02 : 2 ≤ i0 := by
    have : (8:ℕ) ≤ M := by exact_mod_cast M8
    omega
  have ii : i0 ≤ i1 := by
    have : (i0:ℝ) ≤ i1 := by linarith
    exact_mod_cast this
  have i1M : i1+2 ≤ M := by
    have a := mul_le_mul_of_nonneg_left κθ M0.le
    have b : (i1:ℝ)+2 ≤ M + 4 - M*κ/4 := by linarith
    have c : (i1:ℝ)+2 ≤ M := by linarith
    exact_mod_cast c
  -- positions of the window
  have xlow : ∀ i, i0 - 1 ≤ i → θ - 3*κ/4 ≤ (i:ℝ)/M := by
    intro i hi
    rw [le_div_iff₀ M0]
    have c : (i0:ℝ) - 1 ≤ i := by
      have : i0 ≤ i+1 := by omega
      have : (i0:ℝ) ≤ i+1 := by exact_mod_cast this
      linarith
    linarith
  have xhigh : ∀ i, i ≤ i1+1 → (i:ℝ)/M ≤ θ + 3*κ/4 := by
    intro i hi
    rw [div_le_iff₀ M0]
    have c : (i:ℝ) ≤ i1 + 1 := by exact_mod_cast hi
    linarith
  have xwin : ∀ i, i0 - 1 ≤ i → i ≤ i1+1 → |(i:ℝ)/M - θ| ≤ κ := by
    intro i a b
    rw [abs_le]; constructor
    · linarith [xlow i a]
    · linarith [xhigh i b]
  have xL : ∀ i, i ≤ i0 → (i:ℝ)/M ≤ θ - κ/2 := by
    intro i hi
    rw [div_le_iff₀ M0]
    have : (i:ℝ) ≤ i0 := by exact_mod_cast hi
    linarith
  have xR : ∀ i, i1 - 1 ≤ i → θ + κ/2 ≤ (i:ℝ)/M := by
    intro i hi
    rw [le_div_iff₀ M0]
    have : i1 ≤ i+1 := by omega
    have : (i1:ℝ) ≤ i+1 := by exact_mod_cast this
    linarith
  have count : ((Finset.Icc i0 i1).card : ℝ) ≤ 2*((M:ℝ)*κ) := by
    rw [Nat.card_Icc, Nat.cast_sub (by omega)]
    push_cast; linarith
  -- the sector data
  obtain ⟨j1, n, j2, jn, n1, ja, jb, jc, jd, As, Al, B, Sec⟩ := hsec s ρ ρ0 ρ1
  rw [← hκ] at ja jb jc jd
  have J1 : j1 + 2 ≤ i0 := by
    have : (j1:ℝ) + 2 < i0 + 1 := by linarith
    have : j1 + 2 < i0 + 1 := by exact_mod_cast this
    omega
  have J2 : i1 + 3 ≤ j1 + n := by
    have a : (i1:ℝ)+3 < ((j1+n : ℕ):ℝ) + 1 := by linarith
    have : i1+3 < j1+n+1 := by exact_mod_cast a
    omega
  have inS : ∀ i ∈ Finset.Icc (i0-1) (i1+1), i - j1 ∈ (range n).filter
      (fun k => |((j1+k : ℕ):ℝ)/M - θ| ≤ 3*Kc θ*h^2/4) := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    rw [show j1 + (i-j1) = i by omega, abs_le]
    have e : 3*Kc θ*h^2/4 = 3*κ/4 := by rw [hκ]; ring
    rw [e]
    constructor
    · linarith [xlow i hi.1]
    · linarith [xhigh i hi.2]
  have inR : ∀ i ∈ Finset.Icc (i0-1) (i1+1), i - j1 ∈ range n := fun i hi =>
    (Finset.mem_filter.1 (inS i hi)).1
  have jle : j1 ≤ i0 - 1 := by omega
  -- everything at one time
  have slice : ∀ t ∈ Icc (t0 θ h) (T2 θ h),
      qR s 0 t = 0 ∧ pR s M t = 0 ∧
      ∃ D : ℝ, HasDerivWithinAt (Gen M θ h s i0 i1) D (Icc (t0 θ h) (T2 θ h)) t ∧
        31/16*κc*θ^3*h^3
          ≤ (∑ j ∈ Finset.Ico 1 (M+1), Sterm M (fun j => s.V j t) (fun j => s.W j t) j)/M
            + κc*h^4*D := by
    intro t ht
    have E := hE s t ht
    have q0 : qR s 0 t = 0 := (E.left 0 (by omega) (by
      rw [← hκ]; simp only [Nat.cast_zero, zero_div]; linarith)).1
    have pM : pR s M t = 0 := (E.right M le_rfl (by
      rw [← hκ, div_self Mne]; linarith)).1
    refine ⟨q0, pM, ?_⟩
    set A' : ℕ → ℝ := fun i => As (i-j1) t + Al (i-j1) t with hA'
    set B' : ℕ → ℝ := fun i => B (i-j1) t with hB'
    have A0 : ∀ i ∈ Finset.Icc (i0-1) (i1+1),
        0 ≤ As (i-j1) t ∧ 0 ≤ Al (i-j1) t ∧ 0 ≤ B' i ∧ A' i = As (i-j1) t + Al (i-j1) t := by
      intro i hi
      have z := Sec.pos t ht (i-j1) (Finset.mem_range.1 (inR i hi))
      exact ⟨z.1, z.2.1, z.2.2, rfl⟩
    have comp : ∀ i ∈ Finset.Icc (i0-1) (i1+1), B' i ≤ (1+κ1) * A' i - ρ*h * Al (i-j1) t :=
      fun i hi => Sec.comp t ht (i-j1) (Finset.mem_range.1 (inR i hi))
    have Apos : ∀ i ∈ Finset.Icc (i0-1) (i1+1), 0 ≤ A' i := fun i hi => by
      have z := A0 i hi
      rw [z.2.2.2]; exact add_nonneg z.1 z.2.1
    have SA : ∑ i ∈ Finset.Icc (i0-1) (i1+1), A' i ≤ m := by
      refine le_trans (reidx (fun k => As k t + Al k t) (range n) (fun k hk => ?_) jle inR)
        (Sec.mass t ht)
      have z := Sec.pos t ht k (Finset.mem_range.1 hk)
      exact add_nonneg z.1 z.2.1
    have SAs : ∑ i ∈ Finset.Icc (i0-1) (i1+1), As (i-j1) t ≤ 2*ρ*h + κ1 := by
      refine le_trans (reidx (fun k => As k t) (range n) (fun k hk => ?_) jle inR)
        (Sec.small t ht)
      exact (Sec.pos t ht k (Finset.mem_range.1 hk)).1
    have idx : ∀ i ∈ Finset.Icc (i0-1) (i1+1), j1 + (i-j1) = i := fun i hi => by
      rw [Finset.mem_Icc] at hi; omega
    have err : ∑ i ∈ Finset.Icc (i0-1) (i1+1),
        (|ga (fun j => s.V j t) i - A' i| + |gb (fun j => s.W j t) (i-1) - B' i|) ≤ e1 := by
      have r := reidx (fun k => |aT s j1 k t - (As k t + Al k t)| + |bT s j1 k t - B k t|) _
        (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) jle inS
      refine le_trans (le_of_eq (sum_congr rfl fun i hi => ?_)) (r.trans (Sec.lem1 t ht))
      unfold aT bT
      rw [idx i hi]
    have dif : ∑ i ∈ Finset.Icc (i0-1) (i1+1), |A' i - B' i| ≤ 30000000*(mu θ h)^2 :=
      le_trans (reidx (fun k => |As k t + Al k t - B k t|) (range n)
        (fun _ _ => abs_nonneg _) jle inR) (Sec.diff t ht)
    have L1' : Lem1 M θ h s t (i0-1) (i1+1) A' B' := ⟨Apos, err, dif⟩
    have L2 := lemma2 P E L1' C0 CMh3 (by omega : 1 ≤ i0) ii (by omega)
      (by rw [← hκ]; exact xR i1 (by omega))
      (by rw [← hκ]; exact le_trans (xhigh (i1+1) le_rfl) (by linarith))
    have qb : ∀ j, i0-1 ≤ j → j ≤ i1 → qz (fun j => s.V j t) (fun j => s.W j t) j ≤ Q*h^2 :=
      fun j a b => (L2 j a b).1
    have gLR : ∀ i, i+1 ≤ M →
        (((i+1 : ℕ):ℝ)/M ≤ θ - κ/2 ∨ θ + κ/2 ≤ (i:ℝ)/M) →
        |ga (fun j => s.V j t) i| ≤ C/M ∧ |gb (fun j => s.W j t) i| ≤ C/M := by
      intro i a b
      rw [hκ] at b
      exact E.grad i a b
    have prod := prod_bound (M := M) (i0 := i0) (i1 := i1) (fun j => s.V j t) (fun j => s.W j t)
      A' B' (fun i => As (i-j1) t) (fun i => Al (i-j1) t) (C := C) (ρ := ρ) (h := h) (κ := κ)
      (Q := Q) (m := m) (e1 := e1) (κ1 := κ1) (θ := θ)
      C0 h0 ρ0.le (mul_le_one₀ ρ1 h0.le h1) κ0.le Q0 m0 e10 e1m κ10 κ11 θ0.le θ1.le
      (by omega) ii (by omega) i0big
      (fun k a b => by
        have x := xwin k (by omega) (by omega)
        have e : (k:ℝ) - M*θ = M*((k:ℝ)/M - θ) := by field_simp
        rw [e, abs_mul, abs_of_pos M0]
        exact mul_le_mul_of_nonneg_left x M0.le)
      (fun j a b => (E.left j b (by rw [← hκ]; exact xL j (by omega))).1)
      (fun j a b => (E.right j b (by rw [← hκ]; exact xR j (by omega))).1)
      (fun i a => gLR i (by omega) (Or.inl (xL (i+1) (by omega))))
      (fun i a b => gLR i b (Or.inr (xR i a)))
      qb A0 comp SA SAs err
    rw [← hE4] at prod
    -- the production of the entropy
    have HV : ∀ i, i0 - 1 ≤ i → i ≤ i1 → |s.V i t| ≤ 300*(Lc θ)^2*h := by
      intro i a b
      refine (rate_bar P s ht (hbar M hM1 s t ht) (i := i) (by omega) ?_).1
      rw [← hκ]
      have := xwin i a (by omega)
      have := sq_nonneg h
      linarith
    have mass : ∑ i ∈ Finset.Icc (i0-1) i1, |ga (fun j => s.V j t) i| ≤ 5*10^8*(Lc θ)^2*h := by
      have sub : Finset.Icc (i0-1) i1 ⊆ Finset.Icc (i0-1) (i1+1) :=
        Finset.Icc_subset_Icc le_rfl (by omega)
      have one : ∀ i ∈ Finset.Icc (i0-1) (i1+1),
          |ga (fun j => s.V j t) i| ≤ A' i + |ga (fun j => s.V j t) i - A' i| := by
        intro i hi
        have x := abs_sub_abs_le_abs_sub (ga (fun j => s.V j t) i) (A' i)
        rw [abs_of_nonneg (Apos i hi)] at x; linarith
      refine le_trans (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => abs_nonneg _)) ?_
      refine (sum_le_sum one).trans ?_
      rw [sum_add_distrib]
      have e2 : ∑ i ∈ Finset.Icc (i0-1) (i1+1), |ga (fun j => s.V j t) i - A' i| ≤ e1 := by
        refine le_trans (sum_le_sum fun i _ => ?_) err
        have := abs_nonneg (gb (fun j => s.W j t) (i-1) - B' i)
        linarith
      have : 0 ≤ L^2*h := by positivity
      rw [← hL]
      linarith [e1L]
    have bl : a2 θ + 1/2 ≤ -2 * s.V (i0-1) t/h := by
      have v := (E.left (i0-1) (by omega) (by rw [← hκ]; exact xL _ (by omega))).2
      rw [← hL] at v
      have a := (a_facts P).2.2.2.1
      rw [le_div_iff₀ h0]
      have u := mul_le_mul_of_nonneg_right a h0.le
      have w := mul_le_mul_of_nonneg_right L4 h0.le
      linarith
    have br : -2 * s.V i1 t/h ≤ a1 θ := by
      have v := (E.right i1 (by omega) (by rw [← hκ]; exact xR _ (by omega))).2
      have a := (a_facts P).1
      rw [← hL] at a
      refine le_trans ?_ a
      rw [div_le_div_iff₀ h0 (by positivity)]
      have u : C/M ≤ h^2/(10^100) := by
        refine CM10.trans ?_
        rw [le_div_iff₀ (by norm_num)]
        have p : h^10 ≤ h^3 := pow_le_pow_of_le_one h0.le h1 (by norm_num)
        have s := hsmall (10^100) 0 (by positivity) le_rfl (by norm_num)
        rw [pow_zero, mul_one] at s
        have := mul_le_mul_of_nonneg_right s (sq_nonneg h)
        have e : h^3 = h*h^2 := by ring
        linarith
      have w : -2 * s.V i1 t ≤ 2*(h^2/10^100) := by linarith
      have z := mul_le_mul_of_nonneg_right w (show 0 ≤ 2*L by positivity)
      have y : 4*L*h ≤ 10^100 := by
        have s := hsmall 4 1 (by norm_num) (by norm_num) (by norm_num)
        rw [pow_one] at s
        exact s.trans (one_le_pow₀ (by norm_num))
      have y' := mul_le_mul_of_nonneg_right y h0.le
      have e : 2*(h^2/10^100)*(2*L) = (4*L*h)*h/10^100 := by ring
      have f : (4*L*h)*h/10^100 ≤ h := by
        rw [div_le_iff₀ (by positivity)]; linarith
      linarith
    obtain ⟨D, hD, low⟩ := ent_deriv P s ht (by omega : 1 ≤ i0) ii (by omega : i1+1 ≤ M)
      (fun i hi => by
        rw [Finset.mem_Icc] at hi
        rw [← hκ]; exact xwin i (by omega) (by omega))
      (by rw [← hκ]; exact count) HV (fun i a b => ⟨(L2 i a b).1, (L2 i a b).2.1⟩) mass bl br
    refine ⟨D, hD, ?_⟩
    rw [← hL] at low
    rw [sum_prev (fun i => (ga (fun j => s.V j t) i)^2) (by omega : 1 ≤ i0) ii] at low
    set S := ∑ j ∈ Finset.Ico 1 (M+1), Sterm M (fun j => s.V j t) (fun j => s.W j t) j with hS
    set SA2 := ∑ k ∈ Finset.Ico i0 i1, (A' k)^2 with hSA2
    have first : (ga (fun j => s.V j t) (i0-1))^2 ≤ h^20 := by
      have g := (gLR (i0-1) (by omega) (Or.inl (xL _ (by omega)))).1
      have := pow_le_pow_left₀ (abs_nonneg _) g 2
      rw [sq_abs] at this
      exact this.trans CM2
    have rest : ∑ k ∈ Finset.Ico i0 i1, (ga (fun j => s.V j t) k)^2 ≤ SA2 + 3*m*e1 := by
      have one : ∀ k ∈ Finset.Ico i0 i1, (ga (fun j => s.V j t) k)^2
          ≤ (A' k)^2 + 3*m*|ga (fun j => s.V j t) k - A' k| := by
        intro k hk
        rw [Finset.mem_Ico] at hk
        have kI : k ∈ Finset.Icc (i0-1) (i1+1) := by rw [Finset.mem_Icc]; omega
        set a := ga (fun j => s.V j t) k with ha
        have Ak := Apos k kI
        have Am : A' k ≤ m := (single_le_sum Apos kI).trans SA
        have d : |a - A' k| ≤ e1 := by
          have z := (single_le_sum (f := fun i => |ga (fun j => s.V j t) i - A' i|
              + |gb (fun j => s.W j t) (i-1) - B' i|)
            (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) kI).trans err
          have := abs_nonneg (gb (fun j => s.W j t) (k-1) - B' k)
          linarith
        have am : |a| ≤ 2*m := by
          have x := abs_sub_abs_le_abs_sub a (A' k)
          rw [abs_of_nonneg Ak] at x; linarith
        have x : |a^2 - (A' k)^2| ≤ 3*m*|a - A' k| := by
          have e : a^2 - (A' k)^2 = (a + A' k)*(a - A' k) := by ring
          rw [e, abs_mul]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          refine (abs_add_le _ _).trans ?_
          rw [abs_of_nonneg Ak]; linarith
        have := (abs_le.1 x).2
        linarith
      refine (sum_le_sum one).trans ?_
      rw [sum_add_distrib, ← mul_sum]
      have e2 : ∑ k ∈ Finset.Ico i0 i1, |ga (fun j => s.V j t) k - A' k| ≤ e1 := by
        have sub : Finset.Ico i0 i1 ⊆ Finset.Icc (i0-1) (i1+1) := by
          intro x hx
          rw [Finset.mem_Ico] at hx
          rw [Finset.mem_Icc]; omega
        refine le_trans (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => abs_nonneg _)) ?_
        refine le_trans (sum_le_sum fun i _ => ?_) err
        have := abs_nonneg (gb (fun j => s.W j t) (i-1) - B' i)
        linarith
      have := mul_le_mul_of_nonneg_left e2 (show 0 ≤ 3*m by linarith)
      linarith
    -- lower bound for the sum of squares
    have SAlow : lam*h^2*(2*θ^3 - CR θ*h - h*D) - 3*m*e1 - h^20 ≤ SA2 := by
      have c : 0 ≤ 10^6*L^2/h^2 := by positivity
      have s := mul_le_mul_of_nonneg_left (add_le_add first rest) c
      have a : 2*θ^3 - CR θ*h - h*D ≤ 10^6*L^2/h^2 * (h^20 + (SA2 + 3*m*e1)) := by linarith
      have b := mul_le_mul_of_nonneg_left a (show 0 ≤ lam*h^2 by positivity)
      have e : lam*h^2*(10^6*L^2/h^2 * (h^20 + (SA2 + 3*m*e1))) = h^20 + (SA2 + 3*m*e1) := by
        have hne : h ≠ 0 := h0.ne'
        have Lne : L ≠ 0 := L0.ne'
        rw [hlam]; field_simp
      linarith
    -- the error terms
    have SM : (θ*(ρ*h)/2)*SA2 - (θ/2*(ρ*h*m*(2*ρ*h+κ1)) + E4) - 3*(C^2/M) ≤ S/M := by
      rw [le_div_iff₀ M0]
      have e : ((θ*(ρ*h)/2)*SA2 - (θ/2*(ρ*h*m*(2*ρ*h+κ1)) + E4) - 3*(C^2/M))*M
          = (M:ℝ)*θ*(ρ*h)/2*SA2 - M*(θ/2*(ρ*h*m*(2*ρ*h+κ1)) + E4) - 3*C^2 := by
        field_simp
      rw [e]; exact prod
    have Z := mul_le_mul_of_nonneg_left SAlow (show 0 ≤ θ*(ρ*h)/2 by positivity)
    have key : θ*(ρ*h)/2*(lam*h^2*(2*θ^3 - CR θ*h - h*D) - 3*m*e1 - h^20)
        = 2*κc*θ^3*h^3 - κc*h^4*CR θ - κc*h^4*D - θ*(ρ*h)/2*(3*m*e1 + h^20) := by
      rw [hκc]; ring
    have θ3 : 1/8 ≤ θ^3 := by
      have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) θl.le 3
      norm_num at this ⊢; linarith
    -- leading error
    have T1' : θ/2*(ρ*h*m*(2*ρ*h)) ≤ κc*θ^3*h^3/32 := by
      have e : θ/2*(ρ*h*m*(2*ρ*h)) = θ*h^3*423000000/(10^38*L^6) := by
        rw [mv, hρ]; field_simp <;> ring
      have f : κc*θ^3*h^3/32 = θ*h^3*θ^3/(64*10^25*L^6) := by
        rw [κcv]; field_simp; ring
      rw [e, f, div_le_div_iff₀ (by positivity) (by positivity)]
      have a : (423000000:ℝ)*(64*10^25) ≤ θ^3*10^38 := by
        have := mul_le_mul_of_nonneg_right θ3 (show (0:ℝ) ≤ 10^38 by positivity)
        refine le_trans ?_ this
        norm_num
      have b := mul_le_mul_of_nonneg_left a (show 0 ≤ θ*h^3*L^6 by positivity)
      linarith
    -- all other errors are of order h^4
    have big : κc*h^4*CR θ + θ*(ρ*h)/2*(3*m*e1 + h^20) + θ/2*(ρ*h*m*κ1) + E4 + 3*(C^2/M)
        ≤ 10^37*L^8*h^4 := by
      set U := L^8*h^4 with hU
      have U0 : 0 ≤ U := by positivity
      have pw : ∀ n : ℕ, n ≤ 8 → L^n*h^4 ≤ U := fun n hn =>
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ L1 hn) h4.le
      have pw5 : ∀ n : ℕ, n ≤ 8 → L^n*h^5 ≤ U := fun n hn => by
        refine le_trans ?_ (pw n hn)
        refine mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h0.le h1 (by norm_num)) (by positivity)
      have h20 : h^20 ≤ U := by
        refine le_trans (pow_le_pow_of_le_one h0.le h1 (by norm_num : 4 ≤ 20)) ?_
        simpa using pw 0 (by norm_num)
      have θh : θ/2 ≤ 1 := by linarith
      have t1 : κc*h^4*CR θ ≤ 10^5*U := by
        have e : κc*h^4*CR θ = θ*50000*h^4 := by
          rw [κcv]; unfold CR; rw [← hL]; field_simp; ring
        have a : θ*50000*h^4 ≤ 50000*h^4 := by
          have := mul_le_mul_of_nonneg_right θ1.le (show 0 ≤ 50000*h^4 by positivity)
          linarith
        have b := pw 0 (by norm_num)
        rw [pow_zero, one_mul] at b
        linarith
      have ρh1 : θ*(ρ*h)/2 ≤ 1 := by
        have r := mul_le_one₀ ρ1 h0.le h1
        have p : 0 ≤ ρ*h := mul_nonneg ρ0.le h0.le
        have := mul_le_mul θ1.le r p zero_le_one
        linarith
      have t2 : θ*(ρ*h)/2*(3*m*e1) ≤ 10^6*U := by
        have e : θ*(ρ*h)/2*(3*m*e1) = θ*(126900*3/2/3*(L^2*h^5))*1 := by
          rw [mv, he1, hρ]; field_simp; ring
        have a : θ*(126900*3/2/3*(L^2*h^5)) ≤ 1*(126900*3/2/3*(L^2*h^5)) :=
          mul_le_mul_of_nonneg_right θ1.le (by positivity)
        have b := pw5 2 (by norm_num)
        have p : 0 ≤ L^2*h^5 := by positivity
        linarith
      have t3 : θ*(ρ*h)/2*h^20 ≤ U := by
        have := mul_le_mul ρh1 h20 (pow_nonneg h0.le 20) zero_le_one
        linarith
      have t4 : θ/2*(ρ*h*m*κ1) ≤ 10^7*U := by
        have e : ρ*h*m*κ1 = 3426300*(L^2*h^4) := by
          rw [mv, κ1v, hρ]; field_simp; ring
        have p : 0 ≤ ρ*h*m*κ1 := by rw [e]; positivity
        have a := mul_le_mul_of_nonneg_right θh p
        have b := pw 2 (by norm_num)
        have p2 : 0 ≤ L^2*h^4 := by positivity
        linarith
      have t5 : 3*κ1*m^2 ≤ 5*10^34*U := by
        have e : 3*κ1*m^2 = (3*81000000000000000*423000000^2)*(L^8*h^4) := by
          rw [κ1v, mv]; ring
        rw [e, ← hU]
        exact mul_le_mul_of_nonneg_right (by norm_num) U0
      have t6 : 8*m*e1 ≤ 10^25*U := by
        have e : 8*m*e1 = (8*423000000*10^15)*(L^6*h^4) := by rw [mv, he1]; ring
        rw [e]
        exact mul_le_mul (by norm_num) (pw 6 (by norm_num)) (by positivity) (by positivity)
      have t7 : 7*κ*m^2 ≤ 10^23*U := by
        have e : 7*κ*m^2 = (7*40000*423000000^2)*(L^6*h^4) := by rw [κL, mv]; ring
        rw [e]
        exact mul_le_mul (by norm_num) (pw 6 (by norm_num)) (by positivity) (by positivity)
      have t8 : 2*Q*h^2*e1 ≤ 10^34*U := by
        have e : 2*Q*h^2*e1 = (2*10^33)*(L^8*h^5) := by rw [Qv, he1]; ring
        rw [e]
        exact mul_le_mul (by norm_num) (pw5 8 le_rfl) (by positivity) (by positivity)
      have t9 : Q^2*h^4 = 10^36*U := by rw [Qv, hU]; ring
      have t10 : 3*(C^2/M) ≤ 3*U := by linarith
      have esplit : θ*(ρ*h)/2*(3*m*e1 + h^20) = θ*(ρ*h)/2*(3*m*e1) + θ*(ρ*h)/2*h^20 := by ring
      have fin : 10^37*L^8*h^4 = 10^37*U := by rw [hU]; ring
      rw [esplit, fin, hE4]
      linarith
    have small : 10^37*L^8*h^4 ≤ κc*θ^3*h^3/32 := by
      have a : 10^37*L^8*h*(10^29*L^6) ≤ 1 := by
        have s := hsmall (10^66) 14 (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
          (by norm_num)
        have e : 10^37*L^8*h*(10^29*L^6) = 10^66*L^14*h := by ring
        linarith
      have b : h^3/(10^29*L^6) ≤ κc*θ^3*h^3/32 := by
        have f : κc*θ^3*h^3/32 = h^3*θ^4/(64*10^25*L^6) := by rw [κcv]; field_simp; ring
        have θ4 : 1/16 ≤ θ^4 := by
          have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) θl.le 4
          norm_num at this ⊢; linarith
        rw [f, div_le_div_iff₀ (by positivity) (by positivity)]
        have c : (64:ℝ)*10^25 ≤ θ^4*10^29 := by
          have := mul_le_mul_of_nonneg_right θ4 (show (0:ℝ) ≤ 10^29 by positivity)
          refine le_trans ?_ this
          norm_num
        have d := mul_le_mul_of_nonneg_left c (show 0 ≤ h^3*L^6 by positivity)
        linarith
      refine le_trans ?_ b
      rw [le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_right a (pow_nonneg h0.le 3)
      linarith
    have split : θ/2*(ρ*h*m*(2*ρ*h+κ1)) = θ/2*(ρ*h*m*(2*ρ*h)) + θ/2*(ρ*h*m*κ1) := by ring
    linarith
  -- the monotone function
  have t00 : 0 ≤ t0 θ h := by
    unfold t0 T1
    have a : (1:ℝ)/4 ≤ 1/(4*θ) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    have s := hsmall 4 0 (by norm_num) (by norm_num) (by norm_num)
    rw [pow_zero, mul_one] at s
    linarith
  have tt : t0 θ h ≤ T2 θ h := by unfold t0 T2; linarith
  have len : T2 θ h - t0 θ h = 2*h := by unfold t0 T2; ring
  have der : ∀ t, ∃ D : ℝ, t ∈ Icc (t0 θ h) (T2 θ h) →
      HasDerivWithinAt (Gen M θ h s i0 i1) D (Icc (t0 θ h) (T2 θ h)) t ∧
        31/16*κc*θ^3*h^3
          ≤ (∑ j ∈ Finset.Ico 1 (M+1), Sterm M (fun j => s.V j t) (fun j => s.W j t) j)/M
            + κc*h^4*D := by
    intro t
    by_cases ht : t ∈ Icc (t0 θ h) (T2 θ h)
    · obtain ⟨_, _, D, hD⟩ := slice t ht
      exact ⟨D, fun _ => hD⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose D hD using der
  set c' := 31/16*κc*θ^3*h^3 with hc'
  have mono := le_of_deriv_nonpos (a := t0 θ h) (b := T2 θ h)
    (g := fun t => -(Ssum s t/M + κc*h^4*Gen M θ h s i0 i1 t - c'*t))
    (g' := fun t => -((∑ j ∈ Finset.Ico 1 (M+1), Sterm M (fun j => s.V j t) (fun j => s.W j t) j)/M
      + κc*h^4*D t - c'))
    (fun t ht => by
      obtain ⟨q0, pM, _⟩ := slice t ht
      have d1 := (Ssum_deriv s t00 le_rfl ht q0 pM).div_const (M:ℝ)
      have d2 := ((hD t ht).1).const_mul (κc*h^4)
      have d3 := (hasDerivWithinAt_id t (Icc (t0 θ h) (T2 θ h))).const_mul c'
      rw [mul_one] at d3
      exact ((d1.add d2).sub d3).neg)
    (fun t ht => by
      have := (hD t ht).2
      linarith)
    (T2 θ h) ⟨tt, le_rfl⟩
  have GT := Gen_nonpos P s i0 i1 (T2 θ h)
  have G0 := hG0 s i0 i1 ii (by omega)
    (fun i a b => by
      have x := xwin i (by omega) b
      have := sq_nonneg h
      have e : (Kc θ+1)*h^2 = κ + h^2 := by rw [hκ]; ring
      linarith)
    (by rw [← hκ]; exact xL i0 le_rfl)
    (by
      have := xR (i1+1) (by omega)
      linarith)
    (by rw [← hκ]; exact count)
  rw [← hL] at G0
  have κh4 : 0 ≤ κc*h^4 := mul_nonneg κc0.le h4.le
  have diff : h^4/(10^27*L^6) ≤ Ssum s (T2 θ h)/M - Ssum s (t0 θ h)/M := by
    have a : κc*h^4*(-(19/8*θ^3) - 10^9*L^3*h) ≤ κc*h^4*Gen M θ h s i0 i1 (t0 θ h) :=
      mul_le_mul_of_nonneg_left G0 κh4
    have b : κc*h^4*Gen M θ h s i0 i1 (T2 θ h) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos κh4 GT
    have e : c'*T2 θ h - c'*t0 θ h = κc*h^4*(31/8*θ^3) := by
      rw [← mul_sub, len, hc']; ring
    have θ3 : 1/8 ≤ θ^3 := by
      have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) θl.le 3
      norm_num at this ⊢; linarith
    have small : 10^9*L^3*h ≤ θ^3/2 := by
      have s := hsmall (16*10^9) 3 (by norm_num) (by norm_num) (by norm_num)
      linarith
    have d : κc*h^4*θ^3 ≤ κc*h^4*(31/8*θ^3 - 19/8*θ^3 - 10^9*L^3*h) :=
      mul_le_mul_of_nonneg_left (by linarith) κh4
    have f : h^4/(10^27*L^6) ≤ κc*h^4*θ^3 := by
      have g : κc*h^4*θ^3 = h^4*θ^4/(2*10^25*L^6) := by rw [κcv]; field_simp
      have θ4 : 1/16 ≤ θ^4 := by
        have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) θl.le 4
        norm_num at this ⊢; linarith
      rw [g, div_le_div_iff₀ (by positivity) (by positivity)]
      have c : (2:ℝ)*10^25 ≤ θ^4*10^27 := by
        have := mul_le_mul_of_nonneg_right θ4 (show (0:ℝ) ≤ 10^27 by positivity)
        refine le_trans ?_ this
        norm_num
      have d := mul_le_mul_of_nonneg_left c (show 0 ≤ h^4*L^6 by positivity)
      linarith
    linarith
  have S0 := hS0 s
  set X := Ssum s (T2 θ h) with hX
  set Y := Ssum s (t0 θ h) with hY
  set d := h^4/(10^27*L^6) with hd
  have d0 : 0 ≤ d := by rw [hd]; positivity
  have dε : ε = d/10 := by rw [hε, hd]; field_simp <;> ring
  have XY : M*d ≤ X - Y := by
    have := mul_le_mul_of_nonneg_left diff M0.le
    have e : (M:ℝ)*(X/M - Y/M) = X - Y := by field_simp
    linarith
  have M1p : (0:ℝ) < M+1 := by linarith
  have inc : d/2 ≤ (X-Y)/(M+1) := by
    rw [le_div_iff₀ M1p]
    have := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ M by linarith) d0
    linarith
  have e : X/(M+1) = Y/(M+1) + (X-Y)/(M+1) := by ring
  linarith

/-! ## The theorems -/

/-- the bounds on the players' value differences, with the constants of `tilt_lower` -/
theorem lin_tilt_at (P : HT θ h) (Tiny : h ≤ 1/(10^100*(Lc θ)^20)) {y T c : ℝ} (hy : y = 2*θ-1)
    (hT : T = T2 θ h) (y0 : 0 < y) (c0 : 0 ≤ c) (hc : c ≤ 1/(10^28*(Lc θ)^6)) :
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
                - v j (Function.update (x k) j false) T)) / N ∧
          c*h^4 ≤ (∫ n in (0:ℝ)..1, |Zd v T j x ⌊n * N⌋₊ - deriv (uval y T) n|) := by
  subst hT
  have θ0 : 0 ≤ θ := by linarith [P.θl]
  have θ1 : θ ≤ 1 := P.θ1.le
  have h0 := P.h0
  have T0 : 0 ≤ T2 θ h := by
    unfold T2 T1
    have : 0 < 1/(4*θ) := by have := P.θl; apply div_pos one_pos; linarith
    linarith
  have y1 : y ≤ 1 := by rw [hy]; linarith [P.θ1]
  refine ⟨pot_one P hy, pot_zero T0 y0.le, ?_⟩
  obtain ⟨M0, H⟩ := eventually_atTop.1 (tilt_lower P Tiny)
  refine ⟨M0 + 2, fun N hN => ?_⟩
  have N2 : 2 ≤ N := by omega
  have N1 : 0 < N := by omega
  obtain ⟨p⟩ := exists_Sol (N-1) θ0 θ1 T0
  have sv := symv_nash hy N2 p
  refine ⟨⟨_, sv⟩, fun v v' a b => nash_unique a b, ?_⟩
  intro v hv j x hx
  have eqv := nash_unique hv sv
  have TT : T2 θ h ∈ Set.Icc 0 (T2 θ h) := ⟨T0, le_rfl⟩
  have term : ∀ k ∈ range N, v j (Function.update (x k) j true) (T2 θ h)
      - v j (Function.update (x k) j false) (T2 θ h) = p.W k (T2 θ h) - p.V k (T2 θ h) := by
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
    rw [eqv j _ _ TT, eqv j _ _ TT]
    unfold symv
    rw [Function.update_self, Function.update_self, o, o]
    simp
  have avg : 2*y + c*h^4
      ≤ (∑ k ∈ range N, (v j (Function.update (x k) j true) (T2 θ h)
          - v j (Function.update (x k) j false) (T2 θ h))) / N := by
    rw [sum_congr rfl term]
    have low := H (N-1) (by omega) p
    unfold Ssum at low
    have e : N-1+1 = N := by omega
    have e' : ((N-1 : ℕ):ℝ) + 1 = N := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [e, e'] at low
    have q := mul_le_mul_of_nonneg_right hc (pow_nonneg h0.le 4)
    have r : 1/(10^28*(Lc θ)^6)*h^4 = h^4/(10^28*(Lc θ)^6) := by ring
    have s : 2*y = 4*θ - 2 := by rw [hy]; ring
    linarith
  refine ⟨avg, ?_⟩
  exact L1_of_average_2y T0 y0.le y1 N1 (Zd v (T2 θ h) j x) avg

/-- swapping the states: the game with reward m - y -/
lemma swap_low {y T b : ℝ} {N : ℕ} (T0 : 0 ≤ T)
    (ex : ∃ u : Fin N → (Fin N → Bool) → ℝ → ℝ, NashSys (fun m => m + y) T N u)
    (low : ∀ v : Fin N → (Fin N → Bool) → ℝ → ℝ, NashSys (fun m => m + y) T N v →
      ∀ (j : Fin N) (x : ℕ → Fin N → Bool), (∀ k < N, oth (x k) j = k) →
        b ≤ (∑ k ∈ range N, (v j (Function.update (x k) j true) T
          - v j (Function.update (x k) j false) T)) / N) :
    (∃ v : Fin N → (Fin N → Bool) → ℝ → ℝ, NashSys (fun m => m - y) T N v) ∧
    (∀ v v' : Fin N → (Fin N → Bool) → ℝ → ℝ,
      NashSys (fun m => m - y) T N v → NashSys (fun m => m - y) T N v' →
      ∀ i x, ∀ τ ∈ Set.Icc 0 T, v i x τ = v' i x τ) ∧
    ∀ v : Fin N → (Fin N → Bool) → ℝ → ℝ, NashSys (fun m => m - y) T N v →
      ∀ (j : Fin N) (x : ℕ → Fin N → Bool), (∀ k < N, oth (x k) j = k) →
        (∑ k ∈ range N, (v j (Function.update (x k) j true) T
          - v j (Function.update (x k) j false) T)) / N ≤ -b := by
  obtain ⟨u, hu⟩ := ex
  have sw := nash_swap hu
  refine ⟨⟨_, sw⟩, fun v v' a c => nash_unique a c, ?_⟩
  intro v hv j x hx
  have eqv := nash_unique hv sw
  have TT : T ∈ Set.Icc 0 T := ⟨T0, le_rfl⟩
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
  have low2 := low u hu j x' o'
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

/-- Theorem T with constants uniform for y in [δ, 1-δ], both signs of the reward. -/
theorem lin_tilt_uniform : ∀ δ : ℝ, 0 < δ → ∃ h0 > (0:ℝ), ∃ c > (0:ℝ), ∀ y : ℝ, δ ≤ y → y ≤ 1 - δ →
    ∀ h : ℝ, 0 < h → h ≤ h0 → ∀ T : ℝ, T = 1/(2*(1+y)) + h →
      IsLeast (costs y T 1) (2*y) ∧ IsLeast (costs y T 0) 0 ∧
      ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
        ((∃ v : Fin N → (Fin N → Bool) → ℝ → ℝ, NashSys (fun m => m + y) T N v) ∧
          (∀ v v' : Fin N → (Fin N → Bool) → ℝ → ℝ,
            NashSys (fun m => m + y) T N v → NashSys (fun m => m + y) T N v' →
            ∀ i x, ∀ τ ∈ Set.Icc 0 T, v i x τ = v' i x τ) ∧
          ∀ v : Fin N → (Fin N → Bool) → ℝ → ℝ, NashSys (fun m => m + y) T N v →
            ∀ (j : Fin N) (x : ℕ → Fin N → Bool), (∀ k < N, oth (x k) j = k) →
              2*y + c*h^4
                ≤ (∑ k ∈ range N, (v j (Function.update (x k) j true) T
                    - v j (Function.update (x k) j false) T)) / N ∧
              c*h^4 ≤ (∫ n in (0:ℝ)..1, |Zd v T j x ⌊n * N⌋₊ - deriv (uval y T) n|)) ∧
        ((∃ v : Fin N → (Fin N → Bool) → ℝ → ℝ, NashSys (fun m => m - y) T N v) ∧
          (∀ v v' : Fin N → (Fin N → Bool) → ℝ → ℝ,
            NashSys (fun m => m - y) T N v → NashSys (fun m => m - y) T N v' →
            ∀ i x, ∀ τ ∈ Set.Icc 0 T, v i x τ = v' i x τ) ∧
          ∀ v : Fin N → (Fin N → Bool) → ℝ → ℝ, NashSys (fun m => m - y) T N v →
            ∀ (j : Fin N) (x : ℕ → Fin N → Bool), (∀ k < N, oth (x k) j = k) →
              (∑ k ∈ range N, (v j (Function.update (x k) j true) T
                    - v j (Function.update (x k) j false) T)) / N
                ≤ -(2*y + c*h^4)) := by
  intro δ δ0
  set Λ : ℝ := max 4 (1 + 1/δ) with hΛ
  have Λ4 : 4 ≤ Λ := le_max_left _ _
  have Λ0 : 0 < Λ := by linarith
  refine ⟨min (δ/2/(10^20*Λ^10)) (1/(10^100*Λ^20)), lt_min (by positivity) (by positivity),
    1/(10^28*Λ^6), by positivity, ?_⟩
  intro y yl yu h h0 hs T hT
  have y0 : 0 < y := lt_of_lt_of_le δ0 yl
  set θ := (1+y)/2 with hθ
  have θl : 1/2 < θ := by rw [hθ]; linarith
  have θ1 : θ < 1 := by rw [hθ]; linarith
  have LΛ : Lc θ ≤ Λ := by
    refine max_le Λ4 (le_trans ?_ (le_max_right _ _))
    have e : 2*θ/(2*θ-1) = 1 + 1/y := by
      have e1 : 2*θ - 1 = y := by rw [hθ]; ring
      have e2 : 2*θ = y + 1 := by rw [hθ]; ring
      rw [e1, e2, add_div, div_self y0.ne']
    have := one_div_le_one_div_of_le δ0 yl
    linarith
  have L4 : (4:ℝ) ≤ Lc θ := le_max_left _ _
  have L0 : 0 < Lc θ := by linarith
  have pw : ∀ n : ℕ, (Lc θ)^n ≤ Λ^n := fun n => pow_le_pow_left₀ L0.le LΛ n
  have P : HT θ h := by
    refine ⟨θl, θ1, h0, (hs.trans (min_le_left _ _)).trans ?_⟩
    have a : δ/2 ≤ 1-θ := by rw [hθ]; linarith
    exact div_le_div₀ (by linarith) a (by positivity)
      (mul_le_mul_of_nonneg_left (pw 10) (by positivity))
  have Tiny : h ≤ 1/(10^100*(Lc θ)^20) :=
    (hs.trans (min_le_right _ _)).trans (one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (pw 20) (by positivity)))
  have hy : y = 2*θ - 1 := by rw [hθ]; ring
  have hT2 : T = T2 θ h := by
    have e : 4*θ = 2*(1+y) := by rw [hθ]; ring
    rw [hT]; unfold T2 T1; rw [e]
  have hc : 1/(10^28*Λ^6) ≤ 1/(10^28*(Lc θ)^6) :=
    one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left (pw 6) (by positivity))
  have T0 : 0 ≤ T := by
    rw [hT]
    have : 0 ≤ 1/(2*(1+y)) := div_nonneg zero_le_one (by linarith)
    linarith
  obtain ⟨one, zero, N0, G⟩ := lin_tilt_at P Tiny hy hT2 y0 (c := 1/(10^28*Λ^6)) (by positivity) hc
  refine ⟨one, zero, N0, fun N hN => ?_⟩
  have g := G N hN
  exact ⟨g, swap_low T0 g.1 (fun v hv j x hx => (g.2.2 v hv j x hx).1)⟩

/-- Theorem T for one y in (0,1). -/
theorem lin_tilt : ∀ y : ℝ, 0 < y → y < 1 → ∃ h0 > (0:ℝ), ∃ c > (0:ℝ),
    ∀ h : ℝ, 0 < h → h ≤ h0 → ∀ T : ℝ, T = 1/(2*(1+y)) + h →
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
                  - v j (Function.update (x k) j false) T)) / N ∧
            c*h^4 ≤ (∫ n in (0:ℝ)..1, |Zd v T j x ⌊n * N⌋₊ - deriv (uval y T) n|) := by
  intro y y0 y1
  obtain ⟨h0, h00, c, c0, H⟩ := lin_tilt_uniform (min y (1-y)) (lt_min y0 (by linarith))
  refine ⟨h0, h00, c, c0, fun h hp hs T hT => ?_⟩
  obtain ⟨one, zero, N0, G⟩ := H y (min_le_left _ _) (by linarith [min_le_right y (1-y)]) h hp hs T hT
  exact ⟨one, zero, N0, fun N hN => (G N hN).1⟩

/-- the swapped statement, -1 < y < 0 -/
theorem lin_tilt_neg : ∀ y : ℝ, -1 < y → y < 0 → ∃ h0 > (0:ℝ), ∃ c > (0:ℝ),
    ∀ h : ℝ, 0 < h → h ≤ h0 → ∀ T : ℝ, T = 1/(2*(1-y)) + h →
      ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
        (∃ v : Fin N → (Fin N → Bool) → ℝ → ℝ, NashSys (fun m => m + y) T N v) ∧
        (∀ v v' : Fin N → (Fin N → Bool) → ℝ → ℝ,
          NashSys (fun m => m + y) T N v → NashSys (fun m => m + y) T N v' →
          ∀ i x, ∀ τ ∈ Set.Icc 0 T, v i x τ = v' i x τ) ∧
        ∀ v : Fin N → (Fin N → Bool) → ℝ → ℝ, NashSys (fun m => m + y) T N v →
          ∀ (j : Fin N) (x : ℕ → Fin N → Bool), (∀ k < N, oth (x k) j = k) →
            (∑ k ∈ range N, (v j (Function.update (x k) j true) T
                  - v j (Function.update (x k) j false) T)) / N
              ≤ 2*y - c*h^4 := by
  intro y y1 y0
  obtain ⟨h0, h00, c, c0, H⟩ := lin_tilt_uniform (min (-y) (1+y)) (lt_min (by linarith) (by linarith))
  refine ⟨h0, h00, c, c0, fun h hp hs T hT => ?_⟩
  have hT' : T = 1/(2*(1+(-y))) + h := by rw [hT]; ring
  obtain ⟨_, _, N0, G⟩ := H (-y) (min_le_left _ _) (by linarith [min_le_right (-y) (1+y)]) h hp hs T hT'
  refine ⟨N0, fun N hN => ?_⟩
  have g := (G N hN).2
  have e : (fun m : ℝ => m - -y) = fun m => m + y := by funext m; ring
  rw [e] at g
  refine ⟨g.1, g.2.1, fun v hv j x hx => le_trans (g.2.2 v hv j x hx) (le_of_eq (by ring))⟩

end Lin.Tilt

#print axioms Lin.L1_of_average_2y
#print axioms Lin.Tilt.lin_tilt_at
#print axioms Lin.Tilt.lin_tilt
#print axioms Lin.Tilt.lin_tilt_uniform
#print axioms Lin.Tilt.lin_tilt_neg
