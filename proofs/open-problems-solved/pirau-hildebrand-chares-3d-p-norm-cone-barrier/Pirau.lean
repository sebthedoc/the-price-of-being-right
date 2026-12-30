import Mathlib

/-!
# Chares's conjecture on the 3-dimensional p-norm cone is false for every p ∈ (1,∞), p ≠ 2
-/

open Real MeasureTheory Set Filter Topology intervalIntegral
open scoped Pointwise

noncomputable section

namespace Pirau

/-! ## Part A. Analytic core -/

/-- Moments `∫₀¹ φ(w) (1-w)^k (w + s(1-w))^{-(3+k)} dw`. -/
def mom (φ : ℝ → ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  ∫ w in (0:ℝ)..1, φ w * (1 - w) ^ k / (w + s * (1 - w)) ^ (3 + k)

lemma den_pos {s w : ℝ} (hs : 0 < s) (hw : w ∈ Icc (0:ℝ) 1) : 0 < w + s * (1 - w) := by
  rcases lt_or_eq_of_le hw.1 with h | h
  · have := mul_nonneg hs.le (sub_nonneg.2 hw.2); linarith
  · subst h; simpa using hs

lemma integrand_contOn {φ : ℝ → ℝ} (hφ : Continuous φ) (k : ℕ) {s : ℝ} (hs : 0 < s) :
    ContinuousOn (fun w => φ w * (1 - w) ^ k / (w + s * (1 - w)) ^ (3 + k)) (Icc 0 1) := by
  have c1 : Continuous (fun w : ℝ => φ w * (1 - w) ^ k) :=
    hφ.mul ((continuous_const.sub continuous_id).pow k)
  have c2 : Continuous (fun w : ℝ => (w + s * (1 - w)) ^ (3 + k)) :=
    (continuous_id.add (continuous_const.mul (continuous_const.sub continuous_id))).pow _
  refine ContinuousOn.div c1.continuousOn c2.continuousOn fun w hw => ?_
  exact (pow_pos (den_pos hs hw) _).ne'

lemma integrand_int {φ : ℝ → ℝ} (hφ : Continuous φ) (k : ℕ) {s : ℝ} (hs : 0 < s) :
    IntervalIntegrable (fun w => φ w * (1 - w) ^ k / (w + s * (1 - w)) ^ (3 + k)) volume 0 1 :=
  (integrand_contOn hφ k hs).intervalIntegrable_of_Icc zero_le_one

/-- Differentiation under the integral sign. -/
lemma hasDerivAt_mom {φ : ℝ → ℝ} (hφ : Continuous φ) (k : ℕ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (mom φ k) (-(3 + k : ℝ) * mom φ (k+1) s) s := by
  set m := min 1 (s/2) with hm
  have hm0 : 0 < m := lt_min one_pos (by linarith)
  have low : ∀ x ∈ Ioi (s/2), ∀ w ∈ Icc (0:ℝ) 1, m ≤ w + x * (1 - w) := by
    intro x hx w hw
    have h1 : m ≤ 1 := min_le_left _ _
    have h2 : m ≤ x := (min_le_right _ _).trans (le_of_lt hx)
    nlinarith [hw.1, hw.2, mul_le_mul_of_nonneg_right h2 (sub_nonneg.2 hw.2),
      mul_le_mul_of_nonneg_right h1 hw.1]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0:ℝ) 1) hφ.continuousOn
  have hsub : uIoc (0:ℝ) 1 ⊆ Icc 0 1 := by
    rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := (0:ℝ)) (b := 1) (x₀ := s) (s := Ioi (s/2))
    (F := fun x w => φ w * (1 - w) ^ k / (w + x * (1 - w)) ^ (3 + k))
    (F' := fun x w => -(3 + k : ℝ) * (φ w * (1 - w) ^ (k+1) / (w + x * (1 - w)) ^ (3 + (k+1))))
    (bound := fun _ => (3 + k : ℝ) * (M / m ^ (3 + (k+1))))
    (Ioi_mem_nhds (by linarith)) ?_ (integrand_int hφ k hs) ?_ ?_ intervalIntegrable_const ?_
  · have := key.2
    rw [intervalIntegral.integral_const_mul] at this
    exact this
  · filter_upwards [Ioi_mem_nhds hs] with x hx
    exact ((integrand_contOn hφ k hx).mono hsub).aestronglyMeasurable measurableSet_uIoc
  · exact (((integrand_contOn hφ (k+1) hs).const_smul (-(3 + k : ℝ))).mono
      hsub).aestronglyMeasurable measurableSet_uIoc
  · refine ae_of_all _ fun w hw x hx => ?_
    have hw' := hsub hw
    have hl := low x hx w hw'
    have hd : 0 < w + x * (1 - w) := hm0.trans_le hl
    have h1w : 0 ≤ 1 - w := sub_nonneg.2 hw'.2
    have h1w' : (1 - w) ^ (k+1) ≤ 1 := pow_le_one₀ h1w (by linarith [hw'.1])
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM w hw')
    rw [norm_mul, norm_neg, norm_div, norm_mul, norm_pow, norm_pow,
      Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ 3 + k), Real.norm_of_nonneg h1w,
      Real.norm_of_nonneg hd.le]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine div_le_div₀ hM0 ?_ (pow_pos hm0 _) (pow_le_pow_left₀ hm0.le hl _)
    calc ‖φ w‖ * (1 - w) ^ (k+1) ≤ M * 1 :=
          mul_le_mul (hM w hw') h1w' (pow_nonneg h1w _) hM0
      _ = M := mul_one M
  · refine ae_of_all _ fun w hw x hx => ?_
    have hd : 0 < w + x * (1 - w) := hm0.trans_le (low x hx w (hsub hw))
    have h1 : HasDerivAt (fun y : ℝ => w + y * (1 - w)) (1 - w) x := by
      simpa using ((hasDerivAt_id x).mul_const (1 - w)).const_add w
    have h2 := (h1.pow (3 + k)).inv (pow_ne_zero _ hd.ne')
    have h3 := h2.const_mul (φ w * (1 - w) ^ k)
    simp only [div_eq_mul_inv]
    refine h3.congr_deriv ?_
    have e1 : 3 + k - 1 = k + 2 := by omega
    have e2 : 3 + (k+1) = (3 + k) + 1 := by omega
    rw [e1]
    simp only [Pi.pow_apply]
    generalize w + x * (1 - w) = D at hd ⊢
    have e3 : (D ^ (3 + k)) ^ 2 = D ^ (k + 2) * D ^ (3 + (k+1)) := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    have n1 : D ^ (k + 2) ≠ 0 := pow_ne_zero _ hd.ne'
    have n2 : D ^ (3 + (k+1)) ≠ 0 := pow_ne_zero _ hd.ne'
    rw [e3]
    push_cast
    generalize D ^ (k + 2) = X at n1 ⊢
    generalize D ^ (3 + (k+1)) = Y at n2 ⊢
    field_simp
    ring

/-! ### The kernels -/

def qe (p : ℝ) : ℝ := p / (p - 1)
def al (p : ℝ) : ℝ := 1 - 1 / p
/-- `f_q(w) = (1 - |2w-1|^q)^{1/q}`. -/
def fk (p w : ℝ) : ℝ := (1 - |2 * w - 1| ^ qe p) ^ al p
/-- The comparison kernel `g_q`. -/
def gk (p w : ℝ) : ℝ := (2 * qe p) ^ al p * w ^ al p * (1 - w) ^ (1 - al p)
def dk (p w : ℝ) : ℝ := fk p w - gk p w

section
variable {p : ℝ} (hp : 1 < p)
include hp

lemma qe_gt : 1 < qe p := by
  unfold qe; rw [lt_div_iff₀ (by linarith)]; linarith
lemma al_pos : 0 < al p := by
  have : 1 / p < 1 := by rw [div_lt_one (by linarith)]; exact hp
  unfold al; linarith
lemma al_lt : al p < 1 := by
  have : 0 < 1 / p := by have : 0 < p := by linarith
                         positivity
  unfold al; linarith
lemma al_mul_qe : al p * qe p = 1 := by
  have h1 : p ≠ 0 := by linarith
  have h2 : p - 1 ≠ 0 := by linarith
  unfold al qe; field_simp
lemma fk_cont : Continuous (fk p) := by
  have h1 : 0 ≤ qe p := by linarith [qe_gt hp]
  have h2 := (al_pos hp).le
  have h3 : Continuous (fun w : ℝ => |2 * w - 1| ^ qe p) :=
    Continuous.rpow_const (by fun_prop) (fun _ => Or.inr h1)
  exact Continuous.rpow_const (continuous_const.sub h3) (fun _ => Or.inr h2)
lemma gk_cont : Continuous (gk p) := by
  have h1 := (al_pos hp).le
  have h2 : 0 ≤ 1 - al p := by linarith [al_lt hp]
  have h3 : Continuous (fun w : ℝ => w ^ al p) := Real.continuous_rpow_const h1
  have h4 : Continuous (fun w : ℝ => (1 - w) ^ (1 - al p)) :=
    Continuous.rpow_const (by fun_prop) (fun _ => Or.inr h2)
  exact (continuous_const.mul h3).mul h4
lemma dk_cont : Continuous (dk p) := (fk_cont hp).sub (gk_cont hp)

lemma base_nonneg {w : ℝ} (hw : w ∈ Icc (0:ℝ) 1) : 0 ≤ 1 - |2 * w - 1| ^ qe p := by
  have : |2 * w - 1| ≤ 1 := abs_le.2 ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have := Real.rpow_le_one (abs_nonneg _) this (by linarith [qe_gt hp] : 0 ≤ qe p)
  linarith

lemma fk_pos {w : ℝ} (hw : w ∈ Ioo (0:ℝ) 1) : 0 < fk p w := by
  have h1 : |2 * w - 1| < 1 := abs_lt.2 ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have := Real.rpow_lt_one (abs_nonneg _) h1 (by linarith [qe_gt hp] : 0 < qe p)
  exact Real.rpow_pos_of_pos (by linarith) _

/-- `h_q(w) = f_q^q - g_q^q`. -/
def hk (p w : ℝ) : ℝ := 1 - |2 * w - 1| ^ qe p - 2 * qe p * w * (1 - w) ^ (qe p - 1)

lemma fk_rpow {w : ℝ} (hw : w ∈ Icc (0:ℝ) 1) : fk p w ^ qe p = 1 - |2 * w - 1| ^ qe p := by
  unfold fk
  rw [← Real.rpow_mul (base_nonneg hp hw), al_mul_qe hp, Real.rpow_one]

lemma gk_rpow {w : ℝ} (hw : w ∈ Icc (0:ℝ) 1) :
    gk p w ^ qe p = 2 * qe p * w * (1 - w) ^ (qe p - 1) := by
  have hq := qe_gt hp
  have h0 : 0 ≤ 2 * qe p := by linarith
  have h1 : 0 ≤ 1 - w := by linarith [hw.2]
  unfold gk
  rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg h0 _) (Real.rpow_nonneg hw.1 _))
      (Real.rpow_nonneg h1 _),
    Real.mul_rpow (Real.rpow_nonneg h0 _) (Real.rpow_nonneg hw.1 _),
    ← Real.rpow_mul h0, ← Real.rpow_mul hw.1, ← Real.rpow_mul h1, al_mul_qe hp,
    Real.rpow_one, Real.rpow_one]
  congr 2
  rw [sub_mul, al_mul_qe hp, one_mul]

lemma gk_nonneg {w : ℝ} (hw : w ∈ Icc (0:ℝ) 1) : 0 ≤ gk p w := by
  have hq := qe_gt hp
  unfold gk
  exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg hw.1 _))
    (Real.rpow_nonneg (by linarith [hw.2]) _)

lemma hk_left {w : ℝ} (hw : w ∈ Icc (0:ℝ) (1/2)) :
    hk p w = 1 - (1 - 2 * w) ^ qe p - 2 * qe p * w * (1 - w) ^ (qe p - 1) := by
  unfold hk
  rw [abs_of_nonpos (by linarith [hw.2]), neg_sub]

/-- The derivative of the smooth expression for `h_q` on the left half. -/
lemma hasDerivAt_hk {w : ℝ} (hw : w < 1/2) :
    HasDerivAt (fun w => 1 - (1 - 2 * w) ^ qe p - 2 * qe p * w * (1 - w) ^ (qe p - 1))
      (2 * qe p * (1 - w) ^ (qe p - 1) *
        ((1 - w / (1 - w)) ^ (qe p - 1) - (1 - (qe p - 1) * (w / (1 - w))))) w := by
  have hq := qe_gt hp
  have h1 : 0 < 1 - w := by linarith
  have h2 : 0 < 1 - 2 * w := by linarith
  have d1 : HasDerivAt (fun w : ℝ => 1 - 2 * w) (-2) w := by
    simpa using ((hasDerivAt_id w).const_mul (2:ℝ)).const_sub 1
  have d2 : HasDerivAt (fun w : ℝ => 1 - w) (-1) w := by
    simpa using (hasDerivAt_id w).const_sub 1
  have d3 := d1.rpow_const (p := qe p) (Or.inl h2.ne')
  have d4 := d2.rpow_const (p := qe p - 1) (Or.inl h1.ne')
  have d5 : HasDerivAt (fun w : ℝ => 2 * qe p * w) (2 * qe p) w := by
    simpa using (hasDerivAt_id w).const_mul (2 * qe p)
  refine ((d3.const_sub 1).sub (d5.mul d4)).congr_deriv ?_
  have e : 1 - w / (1 - w) = (1 - 2 * w) / (1 - w) := by field_simp; ring
  have e2 : (1 - w) ^ (qe p - 1) = (1 - w) ^ (qe p - 1 - 1) * (1 - w) := by
    rw [← Real.rpow_add_one h1.ne']; ring_nf
  rw [e, Real.div_rpow h2.le h1.le, e2]
  have : (1 - w) ^ (qe p - 1 - 1) ≠ 0 := (Real.rpow_pos_of_pos h1 _).ne'
  field_simp
  ring

/-- Strict sign of `h_q` on `(0, 1/2]`, in both regimes (`σ = 1` for p<2, `σ = -1` for p>2). -/
lemma hk_sign_left {σ : ℝ}
    (hσ : ∀ z ∈ Ioo (0:ℝ) 1, 0 < σ * ((1 - z) ^ (qe p - 1) - (1 - (qe p - 1) * z)))
    {w : ℝ} (hw : w ∈ Ioc (0:ℝ) (1/2)) : 0 < σ * hk p w := by
  have hq := qe_gt hp
  set h : ℝ → ℝ := fun w => 1 - (1 - 2 * w) ^ qe p - 2 * qe p * w * (1 - w) ^ (qe p - 1) with hh
  have hcont : Continuous h := by
    have c1 : Continuous (fun w : ℝ => (1 - 2 * w) ^ qe p) :=
      Continuous.rpow_const (by fun_prop) (fun _ => Or.inr (by linarith))
    have c2 : Continuous (fun w : ℝ => (1 - w) ^ (qe p - 1)) :=
      Continuous.rpow_const (by fun_prop) (fun _ => Or.inr (by linarith))
    exact (continuous_const.sub c1).sub ((continuous_const.mul continuous_id).mul c2)
  have mono : StrictMonoOn (fun w => σ * h w) (Icc 0 (1/2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (continuous_const.mul hcont).continuousOn fun x hx => ?_
    rw [interior_Icc] at hx
    have h1 : 0 < 1 - x := by linarith [hx.2]
    have d := (hasDerivAt_hk hp hx.2).const_mul σ
    rw [d.deriv]
    have hz : x / (1 - x) ∈ Ioo (0:ℝ) 1 :=
      ⟨div_pos hx.1 h1, (div_lt_one h1).2 (by linarith [hx.2])⟩
    have := mul_pos (mul_pos (by linarith : (0:ℝ) < 2 * qe p)
      (Real.rpow_pos_of_pos h1 (qe p - 1))) (hσ _ hz)
    linear_combination this
  have h0 : h 0 = 0 := by simp [hh]
  have := mono (show (0:ℝ) ∈ Icc (0:ℝ) (1/2) by constructor <;> norm_num)
    ⟨hw.1.le, hw.2⟩ hw.1
  simp only [h0, mul_zero] at this
  rwa [hk_left hp ⟨hw.1.le, hw.2⟩]

lemma hk_sign {σ : ℝ}
    (hσ : ∀ z ∈ Ioo (0:ℝ) 1, 0 < σ * ((1 - z) ^ (qe p - 1) - (1 - (qe p - 1) * z)))
    (hσ2 : ∀ y : ℝ, 0 < y → y < 1/2 → 0 ≤ σ * ((1 - y) ^ (qe p - 2) - y ^ (qe p - 2)))
    {w : ℝ} (hw : w ∈ Ioo (0:ℝ) 1) : 0 < σ * hk p w := by
  have hq := qe_gt hp
  rcases le_or_gt w (1/2) with h | h
  · exact hk_sign_left hp hσ ⟨hw.1, h⟩
  · set y := 1 - w with hy
    have y0 : 0 < y := by have := hw.2; linarith
    have y1 : y < 1/2 := by linarith
    have base := hk_sign_left hp hσ (w := y) ⟨y0, y1.le⟩
    have hwy : w = 1 - y := by linarith
    have habs : |2 * w - 1| = |2 * y - 1| := by
      rw [← abs_neg]; congr 1; rw [hwy]; ring
    have e1 : (1 - y) ^ (qe p - 1) = (1 - y) ^ (qe p - 2) * (1 - y) := by
      rw [← Real.rpow_add_one (by linarith : (1 - y) ≠ 0)]; ring_nf
    have e2 : y ^ (qe p - 1) = y ^ (qe p - 2) * y := by
      rw [← Real.rpow_add_one y0.ne']; ring_nf
    have diff : hk p w - hk p y =
        2 * qe p * y * (1 - y) * ((1 - y) ^ (qe p - 2) - y ^ (qe p - 2)) := by
      unfold hk
      rw [habs, ← hy, show (1:ℝ) - y = w by linarith]
      rw [← show (1:ℝ) - y = w by linarith, e1, e2]
      ring
    have c : 0 ≤ 2 * qe p * y * (1 - y) :=
      mul_nonneg (mul_nonneg (by linarith) y0.le) (by linarith)
    have := mul_nonneg c (hσ2 y y0 y1)
    have e3 : σ * hk p w = σ * hk p y +
        2 * qe p * y * (1 - y) * (σ * ((1 - y) ^ (qe p - 2) - y ^ (qe p - 2))) := by
      linear_combination σ * diff
    linarith

/-- `sgn Δ_q = sgn h_q`. -/
lemma dk_sign_of_hk {w : ℝ} (hw : w ∈ Icc (0:ℝ) 1) :
    (0 < hk p w → 0 < dk p w) ∧ (hk p w < 0 → dk p w < 0) := by
  have hq : 0 ≤ qe p := by linarith [qe_gt hp]
  have e : hk p w = fk p w ^ qe p - gk p w ^ qe p := by
    rw [fk_rpow hp hw, gk_rpow hp hw, hk]
  have hf : 0 ≤ fk p w := Real.rpow_nonneg (base_nonneg hp hw) _
  have hg := gk_nonneg hp hw
  constructor
  · intro h
    have : gk p w < fk p w := by
      by_contra hc
      have := Real.rpow_le_rpow hf (not_lt.1 hc) hq
      linarith
    exact sub_pos.2 this
  · intro h
    have : fk p w < gk p w := by
      by_contra hc
      have := Real.rpow_le_rpow hg (not_lt.1 hc) hq
      linarith
    exact sub_neg.2 this

/-- `Δ_q > 0` on `(0,1)` for `1 < p < 2`. -/
theorem dk_pos (hp2 : p < 2) {w : ℝ} (hw : w ∈ Ioo (0:ℝ) 1) : 0 < dk p w := by
  have hq : 2 < qe p := by
    unfold qe; rw [lt_div_iff₀ (by linarith)]; linarith
  refine (dk_sign_of_hk hp (Ioo_subset_Icc_self hw)).1 ?_
  have := hk_sign hp (σ := 1) (fun z hz => ?_) (fun y y0 y1 => ?_) hw
  · simpa using this
  · have := one_add_mul_self_lt_rpow_one_add (s := -z) (by linarith [hz.2])
      (neg_ne_zero.2 hz.1.ne') (p := qe p - 1) (by linarith)
    rw [← sub_eq_add_neg] at this
    linarith
  · have := Real.rpow_le_rpow y0.le (show y ≤ 1 - y by linarith) (show 0 ≤ qe p - 2 by linarith)
    linarith

/-- `Δ_q < 0` on `(0,1)` for `2 < p`. -/
theorem dk_neg (hp2 : 2 < p) {w : ℝ} (hw : w ∈ Ioo (0:ℝ) 1) : dk p w < 0 := by
  have hq0 := qe_gt hp
  have hq : qe p < 2 := by
    unfold qe; rw [div_lt_iff₀ (by linarith)]; linarith
  refine (dk_sign_of_hk hp (Ioo_subset_Icc_self hw)).2 ?_
  have := hk_sign hp (σ := -1) (fun z hz => ?_) (fun y y0 y1 => ?_) hw
  · linarith
  · have := rpow_one_add_lt_one_add_mul_self (s := -z) (by linarith [hz.2])
      (neg_ne_zero.2 hz.1.ne') (p := qe p - 1) (by linarith) (by linarith)
    rw [← sub_eq_add_neg] at this
    linarith
  · have := Real.rpow_le_rpow_of_nonpos y0 (show y ≤ 1 - y by linarith)
      (show qe p - 2 ≤ 0 by linarith)
    linarith

/-! ### `h_q(w) = O(w³)` and integrability of `Δ_q w⁻³` -/

lemma hk_cubic : ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ Icc (0:ℝ) (1/3), |hk p w| ≤ C * w ^ 3 := by
  have hq := qe_gt hp
  set q := qe p with hqe
  set b2 : ℝ → ℝ := fun z => (q - 1) * ((q - 2) * (1 - z) ^ (q - 3)) with hb2
  have hb2c : ContinuousOn b2 (Icc 0 (1/2)) := by
    refine continuousOn_const.mul (continuousOn_const.mul ?_)
    refine ContinuousOn.rpow_const (by fun_prop) fun z hz => Or.inl ?_
    have := hz.2; linarith
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hb2c
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 (by constructor <;> norm_num))
  set b1 : ℝ → ℝ := fun z => (q - 1) * (1 - (1 - z) ^ (q - 2)) with hb1
  set b0 : ℝ → ℝ := fun z => (1 - z) ^ (q - 1) - (1 - (q - 1) * z) with hb0
  have dsub : ∀ z : ℝ, HasDerivAt (fun z : ℝ => 1 - z) (-1) z := fun z => by
    simpa using (hasDerivAt_id z).const_sub 1
  have db1 : ∀ z ∈ Icc (0:ℝ) (1/2), HasDerivAt b1 (b2 z) z := by
    intro z hz
    have h1 : (1:ℝ) - z ≠ 0 := by have := hz.2; intro h; linarith
    have := (((dsub z).rpow_const (p := q - 2) (Or.inl h1)).const_sub 1).const_mul (q - 1)
    refine this.congr_deriv ?_
    rw [show q - 2 - 1 = q - 3 by ring]; simp only [hb2]; ring
  have db0 : ∀ z ∈ Icc (0:ℝ) (1/2), HasDerivAt b0 (b1 z) z := by
    intro z hz
    have h1 : (1:ℝ) - z ≠ 0 := by have := hz.2; intro h; linarith
    have a1 := (dsub z).rpow_const (p := q - 1) (Or.inl h1)
    have a2 : HasDerivAt (fun z : ℝ => 1 - (q - 1) * z) (-(q - 1)) z := by
      simpa using ((hasDerivAt_id z).const_mul (q - 1)).const_sub 1
    refine (a1.sub a2).congr_deriv ?_
    rw [show q - 1 - 1 = q - 2 by ring]; simp only [hb1]; ring
  have bnd : ∀ (F F' : ℝ → ℝ) (c : ℝ), c ≤ 1/2 → 0 ≤ c → F 0 = 0 →
      (∀ z ∈ Icc (0:ℝ) c, HasDerivAt F (F' z) z) → ∀ C, (∀ z ∈ Icc (0:ℝ) c, ‖F' z‖ ≤ C) →
      ‖F c‖ ≤ C * c := by
    intro F F' c _ hc0 hF0 hd C hC
    have := (convex_Icc (0:ℝ) c).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz => (hd z hz).hasDerivWithinAt) hC (left_mem_Icc.2 hc0) (right_mem_Icc.2 hc0)
    simpa [hF0, Real.norm_of_nonneg hc0] using this
  have B1 : ∀ z ∈ Icc (0:ℝ) (1/2), ‖b1 z‖ ≤ K * z := by
    intro z hz
    refine bnd b1 b2 z hz.2 hz.1 (by simp [hb1]) (fun t ht => db1 t ⟨ht.1, ht.2.trans hz.2⟩) K
      (fun t ht => hK t ⟨ht.1, ht.2.trans hz.2⟩)
  have B0 : ∀ z ∈ Icc (0:ℝ) (1/2), ‖b0 z‖ ≤ (K * z) * z := by
    intro z hz
    refine bnd b0 b1 z hz.2 hz.1 (by simp [hb0]) (fun t ht => db0 t ⟨ht.1, ht.2.trans hz.2⟩) (K*z)
      (fun t ht => (B1 t ⟨ht.1, ht.2.trans hz.2⟩).trans (mul_le_mul_of_nonneg_left ht.2 hK0))
  refine ⟨8 * q * K, mul_nonneg (by linarith) hK0, fun w hw => ?_⟩
  have hw0 := hw.1
  set h : ℝ → ℝ := fun w => 1 - (1 - 2 * w) ^ q - 2 * q * w * (1 - w) ^ (q - 1) with hh
  set h' : ℝ → ℝ := fun w => 2 * q * (1 - w) ^ (q - 1) * b0 (w / (1 - w)) with hh'
  have key : ∀ t ∈ Icc (0:ℝ) w, ‖h' t‖ ≤ 8 * q * K * w ^ 2 := by
    intro t ht
    have t3 : t ≤ 1/3 := ht.2.trans hw.2
    have h1 : 0 < 1 - t := by linarith
    set z := t / (1 - t) with hz
    have z0 : 0 ≤ z := div_nonneg ht.1 h1.le
    have z2 : z ≤ 1/2 := by rw [hz, div_le_iff₀ h1]; linarith
    have zt : z ≤ 2 * w := by
      rw [hz, div_le_iff₀ h1]; nlinarith [ht.2, hw.2, ht.1]
    have r1 : (1 - t) ^ (q - 1) ≤ 1 :=
      Real.rpow_le_one h1.le (by linarith [ht.1]) (by linarith)
    have r0 : 0 ≤ (1 - t) ^ (q - 1) := Real.rpow_nonneg h1.le _
    have b := B0 z ⟨z0, z2⟩
    have b' : ‖b0 z‖ ≤ K * (2*w) * (2*w) :=
      b.trans (mul_le_mul (mul_le_mul_of_nonneg_left zt hK0) zt z0 (mul_nonneg hK0 (by linarith)))
    simp only [hh', ← hz]
    rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ 2*q) r0)]
    calc 2 * q * (1 - t) ^ (q - 1) * ‖b0 z‖ ≤ 2 * q * 1 * (K * (2*w) * (2*w)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left r1 (by linarith)) b' (norm_nonneg _)
            (by linarith)
      _ = 8 * q * K * w ^ 2 := by ring
  have := bnd h h' w (hw.2.trans (by norm_num)) hw0 (by simp [hh])
    (fun t ht => hasDerivAt_hk hp (by linarith [ht.2, hw.2])) _ key
  rw [hk_left hp ⟨hw0, hw.2.trans (by norm_num)⟩]
  rw [Real.norm_eq_abs] at this
  calc _ ≤ 8 * q * K * w ^ 2 * w := this
    _ = 8 * q * K * w ^ 3 := by ring

/-- Mean value bound for `x ↦ x^α`. -/
lemma rpow_sub_le {X Y m : ℝ} (hm : 0 < m) (hX : m ≤ X) (hY : m ≤ Y) :
    |X ^ al p - Y ^ al p| ≤ al p * m ^ (al p - 1) * |X - Y| := by
  have a0 := al_pos hp
  have a1 := al_lt hp
  have := (convex_Ici m).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x : ℝ => x ^ al p) (f' := fun x => al p * x ^ (al p - 1))
    (C := al p * m ^ (al p - 1))
    (fun x hx => (Real.hasDerivAt_rpow_const (Or.inl (hm.trans_le hx).ne')).hasDerivWithinAt)
    (fun x hx => by
      rw [Real.norm_of_nonneg (mul_nonneg a0.le (Real.rpow_nonneg (hm.le.trans hx) _))]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hm hx (by linarith)) a0.le)
    hY hX
  simpa [Real.norm_eq_abs] using this

/-- `Δ_q(w) = O(w^{α+2})`, hence `|Δ_q(w)| / w³ ≤ C w^{α-1}` on `(0,1]`. -/
lemma dk_bound : ∃ C : ℝ, ∀ w ∈ Ioc (0:ℝ) 1, |dk p w| / w ^ 3 ≤ C * w ^ (al p - 1) := by
  have hq := qe_gt hp
  have a0 := al_pos hp
  have a1 := al_lt hp
  obtain ⟨C, C0, hC⟩ := hk_cubic hp
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0:ℝ) 1)
    (dk_cont hp).continuousOn
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by constructor <;> norm_num))
  set c := min 2 (2 * qe p * (2/3 : ℝ) ^ (qe p - 1)) with hc
  have c0 : 0 < c := lt_min two_pos
    (mul_pos (by linarith) (Real.rpow_pos_of_pos (by norm_num) _))
  set D := al p * c ^ (al p - 1) * C with hD
  have D0 : 0 ≤ D := mul_nonneg (mul_nonneg a0.le (Real.rpow_nonneg c0.le _)) C0
  refine ⟨max D (27 * M), fun w hw => ?_⟩
  have w0 := hw.1
  have hrp : 0 ≤ w ^ (al p - 1) := Real.rpow_nonneg w0.le _
  have hwI : w ∈ Icc (0:ℝ) 1 := ⟨w0.le, hw.2⟩
  rcases le_or_gt w (1/3) with h3 | h3
  · set X := 1 - |2 * w - 1| ^ qe p with hX
    set Y := 2 * qe p * w * (1 - w) ^ (qe p - 1) with hY
    have XmY : X - Y = hk p w := rfl
    have hXw : c * w ≤ X := by
      have h12 : 0 ≤ 1 - 2 * w := by linarith
      have : (1 - 2 * w) ^ qe p ≤ 1 - 2 * w := by
        have := Real.rpow_le_rpow_of_exponent_ge' h12 (by linarith : 1 - 2 * w ≤ 1)
          zero_le_one hq.le
        simpa using this
      have e : |2 * w - 1| = 1 - 2 * w := by rw [abs_of_nonpos (by linarith)]; ring
      have : c * w ≤ 2 * w := mul_le_mul_of_nonneg_right (min_le_left _ _) w0.le
      rw [hX, e]; linarith
    have hYw : c * w ≤ Y := by
      have : (2/3 : ℝ) ^ (qe p - 1) ≤ (1 - w) ^ (qe p - 1) :=
        Real.rpow_le_rpow (by norm_num) (by linarith) (by linarith)
      calc c * w ≤ (2 * qe p * (2/3 : ℝ) ^ (qe p - 1)) * w :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) w0.le
        _ ≤ (2 * qe p * (1 - w) ^ (qe p - 1)) * w :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (by linarith)) w0.le
        _ = Y := by rw [hY]; ring
    have ef : fk p w = X ^ al p := rfl
    have eg : gk p w = Y ^ al p := by
      have : gk p w = (gk p w ^ qe p) ^ al p := by
        rw [← Real.rpow_mul (gk_nonneg hp hwI), mul_comm, al_mul_qe hp, Real.rpow_one]
      rw [this, gk_rpow hp hwI]
    have hb := rpow_sub_le hp (mul_pos c0 w0) hXw hYw
    rw [← ef, ← eg, XmY] at hb
    have hk3 := hC w ⟨w0.le, h3⟩
    have : |dk p w| ≤ D * w ^ (al p - 1) * w ^ 3 := by
      calc |dk p w| ≤ al p * (c * w) ^ (al p - 1) * |hk p w| := hb
        _ ≤ al p * (c * w) ^ (al p - 1) * (C * w ^ 3) :=
            mul_le_mul_of_nonneg_left hk3
              (mul_nonneg a0.le (Real.rpow_nonneg (mul_pos c0 w0).le _))
        _ = D * w ^ (al p - 1) * w ^ 3 := by
            rw [hD, Real.mul_rpow c0.le w0.le]; ring
    rw [div_le_iff₀ (pow_pos w0 3)]
    exact this.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hrp) (pow_nonneg w0.le _))
  · have h1 : 1 ≤ w ^ (al p - 1) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos w0 hw.2 (by linarith)
    have h2 : (1/27 : ℝ) ≤ w ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/3) h3.le 3
      norm_num at this ⊢; linarith
    have h4 : |dk p w| ≤ M := hM w hwI
    have h5 : |dk p w| / w ^ 3 ≤ 27 * M := by
      rw [div_le_iff₀ (pow_pos w0 3)]; nlinarith
    calc |dk p w| / w ^ 3 ≤ 27 * M * 1 := by rw [mul_one]; exact h5
      _ ≤ max D (27 * M) * w ^ (al p - 1) :=
          mul_le_mul (le_max_right _ _) h1 zero_le_one (le_trans D0 (le_max_left _ _))

/-- `B_p = ∫₀¹ Δ_q(w) w⁻³ dw`. -/
def Bp (p : ℝ) : ℝ := ∫ w in (0:ℝ)..1, dk p w / w ^ 3

lemma bound_int (C : ℝ) :
    IntervalIntegrable (fun w => C * w ^ (al p - 1)) volume 0 1 :=
  (intervalIntegral.intervalIntegrable_rpow' (by linarith [al_pos hp])).const_mul C

lemma Bp_int : IntervalIntegrable (fun w => dk p w / w ^ 3) volume 0 1 := by
  obtain ⟨C, hC⟩ := dk_bound hp
  refine (bound_int hp C).mono_fun' ?_ ?_
  · exact ((dk_cont hp).measurable.div (measurable_id.pow_const 3)).aestronglyMeasurable
  · rw [EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
    refine ae_of_all _ fun w hw => ?_
    rw [uIoc_of_le zero_le_one] at hw
    rw [norm_div, Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg hw.1.le 3)]
    exact hC w hw

lemma Bp_pos (hp2 : p < 2) : 0 < Bp p :=
  intervalIntegral_pos_of_pos_on (Bp_int hp)
    (fun _ hw => div_pos (dk_pos hp hp2 hw) (pow_pos hw.1 3)) one_pos

lemma Bp_neg (hp2 : 2 < p) : Bp p < 0 := by
  have : 0 < ∫ w in (0:ℝ)..1, -(dk p w / w ^ 3) :=
    intervalIntegral_pos_of_pos_on (Bp_int hp).neg
      (fun _ hw => neg_pos.2 (div_neg_of_neg_of_pos (dk_neg hp hp2 hw) (pow_pos hw.1 3))) one_pos
  rw [intervalIntegral.integral_neg] at this
  unfold Bp; linarith

/-! ### Dominated convergence -/

/-- The common dominated-convergence statement. -/
lemma dct {l : Filter ℝ} [l.IsCountablyGenerated] (d r : ℝ → ℝ → ℝ) (L : ℝ)
    (hd : ∀ᶠ s in l, ∀ w ∈ Ioc (0:ℝ) 1, w ≤ d s w)
    (hr : ∀ᶠ s in l, ∀ w ∈ Ioc (0:ℝ) 1, r s w ∈ Icc (0:ℝ) 1)
    (hm : ∀ s, Measurable (fun w => dk p w * r s w / d s w ^ 3))
    (hlim : ∀ w ∈ Ioc (0:ℝ) 1, Tendsto (fun s => dk p w * r s w / d s w ^ 3) l
      (𝓝 (L * (dk p w / w ^ 3)))) :
    Tendsto (fun s => ∫ w in (0:ℝ)..1, dk p w * r s w / d s w ^ 3) l (𝓝 (L * Bp p)) := by
  obtain ⟨C, hC⟩ := dk_bound hp
  rw [Bp, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun w => C * w ^ (al p - 1)) (Eventually.of_forall fun s => (hm s).aestronglyMeasurable)
    ?_ (bound_int hp C) (ae_of_all _ fun w hw => ?_)
  · filter_upwards [hd, hr] with s h1 h2
    refine ae_of_all _ fun w hw => ?_
    rw [uIoc_of_le zero_le_one] at hw
    have d0 : 0 < d s w := hw.1.trans_le (h1 w hw)
    have r01 := h2 w hw
    rw [norm_div, norm_mul, norm_pow, Real.norm_of_nonneg r01.1, Real.norm_of_nonneg d0.le,
      Real.norm_eq_abs]
    refine le_trans ?_ (hC w hw)
    refine div_le_div₀ (abs_nonneg _) ?_ (pow_pos hw.1 3)
      (pow_le_pow_left₀ hw.1.le (h1 w hw) 3)
    calc |dk p w| * r s w ≤ |dk p w| * 1 := mul_le_mul_of_nonneg_left r01.2 (abs_nonneg _)
      _ = _ := mul_one _
  · rw [uIoc_of_le zero_le_one] at hw
    exact hlim w hw

/-- `s^k` times the `k`-th moment of `Δ_q` tends to `B_p` (k = 0) resp. `0` (k ≥ 1) as `s → 0⁺`. -/
lemma tendsto_small (k : ℕ) :
    Tendsto (fun s => s ^ k * mom (dk p) k s) (𝓝[>] 0) (𝓝 ((0:ℝ) ^ k * Bp p)) := by
  have eq : ∀ s : ℝ, s ^ k * mom (dk p) k s = ∫ w in (0:ℝ)..1,
      dk p w * (s * (1 - w) / (w + s * (1 - w))) ^ k / (w + s * (1 - w)) ^ 3 := by
    intro s
    rw [mom, ← intervalIntegral.integral_const_mul]
    congr 1; funext w
    generalize w + s * (1 - w) = D
    rw [div_pow, mul_pow, pow_add]; ring
  simp only [eq]
  have small : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhdsGT one_pos
  refine dct hp (fun s w => w + s * (1 - w)) (fun s w => (s * (1 - w) / (w + s * (1 - w))) ^ k) _
    ?_ ?_ (fun s => ?_) (fun w hw => ?_)
  · filter_upwards [small] with s hs w hw
    have := mul_nonneg hs.1.le (sub_nonneg.2 hw.2); linarith
  · filter_upwards [small] with s hs w hw
    have h1 := mul_nonneg hs.1.le (sub_nonneg.2 hw.2)
    have h2 : 0 < w + s * (1 - w) := by linarith [hw.1]
    exact ⟨pow_nonneg (div_nonneg h1 h2.le) _,
      pow_le_one₀ (div_nonneg h1 h2.le) ((div_le_one h2).2 (by linarith [hw.1]))⟩
  · have := (dk_cont hp).measurable
    fun_prop
  · have w0 : w ≠ 0 := hw.1.ne'
    have cd : Tendsto (fun s : ℝ => w + s * (1 - w)) (𝓝[>] 0) (𝓝 w) := by
      have : Tendsto (fun s : ℝ => w + s * (1 - w)) (𝓝 0) (𝓝 (w + 0 * (1 - w))) :=
        (Continuous.tendsto (by fun_prop) 0)
      simpa using this.mono_left nhdsWithin_le_nhds
    have cn : Tendsto (fun s : ℝ => s * (1 - w)) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun s : ℝ => s * (1 - w)) (𝓝 0) (𝓝 (0 * (1 - w))) :=
        (Continuous.tendsto (by fun_prop) 0)
      simpa using this.mono_left nhdsWithin_le_nhds
    have := (tendsto_const_nhds.mul ((cn.div cd w0).pow k)).div (cd.pow 3) (pow_ne_zero 3 w0)
      (f := fun s => dk p w * (s * (1 - w) / (w + s * (1 - w))) ^ k) (a := dk p w * (0 / w) ^ k)
    have e : dk p w * (0 / w) ^ k / w ^ 3 = 0 ^ k * (dk p w / w ^ 3) := by
      rw [zero_div]; ring
    rwa [e] at this

end

/-! ### The comparison kernel: exact power law -/

section
variable {p : ℝ} (hp : 1 < p)
include hp

/-- Exact identity `∫ g_q (w + s(1-w))^{-3} = s^{α-2} ∫ g_q`, by a Möbius substitution. -/
lemma mom_gk {s : ℝ} (hs : 0 < s) : mom (gk p) 0 s = s ^ (al p - 2) * mom (gk p) 0 1 := by
  have a0 := al_pos hp
  have a1 := al_lt hp
  set f : ℝ → ℝ := fun v => s * v / (s * v + 1 - v) with hf
  have D0 : ∀ v ∈ Icc (0:ℝ) 1, 0 < s * v + 1 - v := by
    intro v hv
    have := den_pos (s := s) (w := 1 - v) hs ⟨by linarith [hv.2], by linarith [hv.1]⟩
    linarith
  have hI : uIcc (0:ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hd : ∀ v ∈ uIcc (0:ℝ) 1, HasDerivAt f (s / (s * v + 1 - v) ^ 2) v := by
    intro v hv
    rw [hI] at hv
    have n : HasDerivAt (fun v : ℝ => s * v) s v := by
      simpa using (hasDerivAt_id v).const_mul s
    have d : HasDerivAt (fun v : ℝ => s * v + 1 - v) (s - 1) v :=
      (n.add_const 1).sub (hasDerivAt_id v)
    refine (n.div d (D0 v hv).ne').congr_deriv ?_
    have := (D0 v hv).ne'
    field_simp
    ring
  have hc : ContinuousOn (fun v => s / (s * v + 1 - v) ^ 2) (uIcc (0:ℝ) 1) := by
    rw [hI]
    have cD : Continuous (fun v : ℝ => (s * v + 1 - v) ^ 2) :=
      (((continuous_const.mul continuous_id).add continuous_const).sub continuous_id).pow 2
    have nz : ∀ v ∈ Icc (0:ℝ) 1, (s * v + 1 - v) ^ 2 ≠ 0 :=
      fun v hv => pow_ne_zero 2 (D0 v hv).ne'
    exact continuousOn_const.div cD.continuousOn nz
  have maps : f '' uIcc (0:ℝ) 1 ⊆ Icc 0 1 := by
    rintro _ ⟨v, hv, rfl⟩
    rw [hI] at hv
    have h := D0 v hv
    exact ⟨div_nonneg (mul_nonneg hs.le hv.1) h.le, (div_le_one h).2 (by linarith [hv.2])⟩
  have key := intervalIntegral.integral_comp_mul_deriv' (a := 0) (b := 1) (f := f)
    (g := fun w => gk p w * (1 - w) ^ 0 / (w + s * (1 - w)) ^ (3 + 0)) hd hc
    ((integrand_contOn (gk_cont hp) 0 hs).mono maps)
  have f0 : f 0 = 0 := by simp [hf]
  have f1 : f 1 = 1 := by simp [hf, hs.ne']
  rw [f0, f1] at key
  rw [mom, ← key, mom, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun v hv => ?_
  rw [hI] at hv
  have hD := D0 v hv
  have h1v : 0 ≤ 1 - v := by linarith [hv.2]
  have e1 : f v = s * v / (s * v + 1 - v) := rfl
  have e2 : 1 - f v = (1 - v) / (s * v + 1 - v) := by rw [e1]; field_simp; ring
  have e3 : f v + s * (1 - f v) = s / (s * v + 1 - v) := by rw [e2, e1]; field_simp; ring
  have eg : gk p (f v) = s ^ al p * gk p v / (s * v + 1 - v) := by
    unfold gk
    rw [e2, e1, Real.div_rpow (mul_nonneg hs.le hv.1) hD.le, Real.div_rpow h1v hD.le,
      Real.mul_rpow hs.le hv.1]
    have : (s * v + 1 - v) ^ al p * (s * v + 1 - v) ^ (1 - al p) = s * v + 1 - v := by
      rw [← Real.rpow_add hD, add_sub_cancel, Real.rpow_one]
    conv_rhs => arg 2; rw [← this]
    ring
  have es : s ^ (al p - 2) = s ^ al p / s ^ 2 := by
    rw [Real.rpow_sub hs, Real.rpow_two]
  have one : v + 1 * (1 - v) = 1 := by ring
  simp only [Function.comp_apply, pow_zero, mul_one, add_zero, one, one_pow, div_one]
  rw [e3, eg, es]
  have := hD.ne'
  have := hs.ne'
  generalize s * v + 1 - v = D at *
  field_simp

/-- `A_p = ∫₀¹ g_q`. -/
def Ap (p : ℝ) : ℝ := mom (gk p) 0 1

lemma Ap_pos : 0 < Ap p := by
  refine intervalIntegral_pos_of_pos_on (integrand_int (gk_cont hp) 0 one_pos) (fun w hw => ?_)
    one_pos
  have h1 : 0 < 1 - w := by linarith [hw.2]
  have hq : 0 < 2 * qe p := by linarith [qe_gt hp]
  have : 0 < gk p w := mul_pos (mul_pos (Real.rpow_pos_of_pos hq _)
    (Real.rpow_pos_of_pos hw.1 _)) (Real.rpow_pos_of_pos h1 _)
  have e : w + 1 * (1 - w) = 1 := by ring
  simpa [e] using this

end

/-- Derivative factors `1, -3, 12, -60`. -/
def G (p : ℝ) (s : ℝ) : ℝ := mom (fk p) 0 s
def G1 (p : ℝ) (s : ℝ) : ℝ := -3 * mom (fk p) 1 s
def G2 (p : ℝ) (s : ℝ) : ℝ := 12 * mom (fk p) 2 s
def G3 (p : ℝ) (s : ℝ) : ℝ := -60 * mom (fk p) 3 s

lemma G_derivs {p s : ℝ} (hp : 1 < p) (hs : 0 < s) :
    HasDerivAt (G p) (G1 p s) s ∧ HasDerivAt (G1 p) (G2 p s) s ∧
      HasDerivAt (G2 p) (G3 p s) s := by
  have h := fun k => hasDerivAt_mom (fk_cont hp) k hs
  refine ⟨(h 0).congr_deriv ?_, ((h 1).const_mul (-3)).congr_deriv ?_,
    ((h 2).const_mul 12).congr_deriv ?_⟩
  · unfold G1; norm_num
  · unfold G2; norm_num; ring
  · unfold G3; norm_num; ring

lemma G_pos {p s : ℝ} (hp : 1 < p) (hs : 0 < s) : 0 < G p s := by
  refine intervalIntegral_pos_of_pos_on (integrand_int (fk_cont hp) 0 hs) (fun w hw => ?_) one_pos
  have h1 := den_pos hs (Ioo_subset_Icc_self hw)
  simpa using div_pos (fk_pos hp hw) (pow_pos h1 3)

/-- If the zeroth moment of `φ` is `A s^(-c)`, all moments are determined. -/
lemma mom_power {φ : ℝ → ℝ} (hφ : Continuous φ) {A c : ℝ}
    (h0 : ∀ s : ℝ, 0 < s → mom φ 0 s = A * s ^ (-c)) {s : ℝ} (hs : 0 < s) :
    -3 * mom φ 1 s = A * (-c) * s ^ (-c - 1) ∧
    12 * mom φ 2 s = A * (c * (c+1)) * s ^ (-c - 2) ∧
    -60 * mom φ 3 s = A * (-(c * (c+1) * (c+2))) * s ^ (-c - 3) := by
  have step : ∀ (F F' : ℝ → ℝ) (K e : ℝ), (∀ x : ℝ, 0 < x → HasDerivAt F (F' x) x) →
      (∀ x : ℝ, 0 < x → F x = K * x ^ e) → ∀ x : ℝ, 0 < x → F' x = K * e * x ^ (e - 1) := by
    intro F F' K e hd hF x hx
    have a : HasDerivAt (fun y : ℝ => K * y ^ e) (K * (e * x ^ (e - 1))) x :=
      (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul K
    have b : HasDerivAt (fun y : ℝ => K * y ^ e) (F' x) x := by
      refine (hd x hx).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hx] with y hy using (hF y hy).symm
    rw [b.unique a, mul_assoc]
  have h := fun (k : ℕ) (x : ℝ) (hx : 0 < x) => hasDerivAt_mom hφ k hx
  have s1 : ∀ x : ℝ, 0 < x → -3 * mom φ 1 x = A * (-c) * x ^ (-c - 1) :=
    step (mom φ 0) (fun x => -3 * mom φ 1 x) A (-c)
      (fun x hx => (h 0 x hx).congr_deriv (by norm_num)) h0
  have s2 : ∀ x : ℝ, 0 < x → 12 * mom φ 2 x = A * (-c) * (-c - 1) * x ^ (-c - 1 - 1) :=
    step (fun x => -3 * mom φ 1 x) (fun x => 12 * mom φ 2 x) (A * (-c)) (-c - 1)
      (fun x hx => ((h 1 x hx).const_mul (-3)).congr_deriv (by norm_num; ring)) s1
  have s3 : ∀ x : ℝ, 0 < x → -60 * mom φ 3 x
      = A * (-c) * (-c - 1) * (-c - 1 - 1) * x ^ (-c - 1 - 1 - 1) :=
    step (fun x => 12 * mom φ 2 x) (fun x => -60 * mom φ 3 x) (A * (-c) * (-c - 1)) (-c - 1 - 1)
      (fun x hx => ((h 2 x hx).const_mul 12).congr_deriv (by norm_num; ring)) s2
  refine ⟨s1 s hs, ?_, ?_⟩
  · rw [s2 s hs, show -c - 1 - 1 = -c - 2 by ring]; ring
  · rw [s3 s hs, show -c - 1 - 1 - 1 = -c - 3 by ring]; ring

lemma mom_add {φ ψ : ℝ → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ) (k : ℕ) {s : ℝ}
    (hs : 0 < s) : mom (fun w => φ w + ψ w) k s = mom φ k s + mom ψ k s := by
  unfold mom
  rw [← intervalIntegral.integral_add (integrand_int hφ k hs) (integrand_int hψ k hs)]
  congr 1; funext w; ring

/-! ### The algebra of the self-concordance ratio -/

/-- With `s^k G^{(k)} = A s^{-c} (c_k + z η_k)`, the ratio eventually exceeds `1/c`. -/
lemma ratio_algebra {l : Filter ℝ} {c e0 e1 e2 e3 : ℝ} {z η0 η1 η2 η3 : ℝ → ℝ}
    (hc : 0 < c) (hz : ∀ᶠ s in l, 0 < z s) (z0 : Tendsto z l (𝓝 0))
    (h0 : Tendsto η0 l (𝓝 e0)) (h1 : Tendsto η1 l (𝓝 e1))
    (h2 : Tendsto η2 l (𝓝 e2)) (h3 : Tendsto η3 l (𝓝 e3))
    (hM : e3 + 3 * (c+1) * e2 + 3 * c * (c+1) * e1 + c * (c+1) * (c-1) * e0 < 0) :
    ∀ᶠ s in l,
      let N := 1 + z s * η0 s
      let C1 := -c + z s * η1 s
      let C2 := c * (c+1) + z s * η2 s
      let C3 := -(c * (c+1) * (c+2)) + z s * η3 s
      let P2 := C2 * N - C1 ^ 2
      let P3 := C3 * N ^ 2 - 3 * C2 * C1 * N + 2 * C1 ^ 3
      0 < P2 ∧ P3 < 0 ∧ 4 * P2 ^ 3 < c * P3 ^ 2 := by
  set c3 := -(c * (c+1) * (c+2)) with hc3
  set Y : ℝ → ℝ := fun s => (η2 s + c * (c+1) * η0 s + 2 * c * η1 s)
      + z s * (η2 s * η0 s - η1 s ^ 2) with hY
  set X : ℝ → ℝ := fun s => (η3 s + 2 * c3 * η0 s
        - 3 * (c * (c+1) * η1 s + (-c) * η2 s + (-c) * (c * (c+1)) * η0 s) + 6 * c ^ 2 * η1 s)
      + z s * (2 * η3 s * η0 s + c3 * η0 s ^ 2
          - 3 * (η1 s * η2 s + c * (c+1) * η1 s * η0 s + (-c) * η2 s * η0 s)
          + 6 * (-c) * η1 s ^ 2)
      + z s ^ 2 * (η3 s * η0 s ^ 2 - 3 * η1 s * η2 s * η0 s + 2 * η1 s ^ 3) with hX
  have hYl : Tendsto Y l (𝓝 ((e2 + c * (c+1) * e0 + 2 * c * e1) + 0 * (e2 * e0 - e1 ^ 2))) :=
    ((h2.add (h0.const_mul _)).add (h1.const_mul _)).add
      (z0.mul ((h2.mul h0).sub (h1.pow 2)))
  have hXl : Tendsto X l (𝓝 ((e3 + 2 * c3 * e0
        - 3 * (c * (c+1) * e1 + (-c) * e2 + (-c) * (c * (c+1)) * e0) + 6 * c ^ 2 * e1)
      + 0 * (2 * e3 * e0 + c3 * e0 ^ 2
          - 3 * (e1 * e2 + c * (c+1) * e1 * e0 + (-c) * e2 * e0) + 6 * (-c) * e1 ^ 2)
      + 0 ^ 2 * (e3 * e0 ^ 2 - 3 * e1 * e2 * e0 + 2 * e1 ^ 3))) := by
    refine (Tendsto.add ?_ (z0.mul ?_)).add ((z0.pow 2).mul ?_)
    · exact ((h3.add (h0.const_mul _)).sub ((((h1.const_mul _).add (h2.const_mul _)).add
        (h0.const_mul _)).const_mul 3)).add (h1.const_mul _)
    · exact ((((h3.const_mul 2).mul h0).add ((h0.pow 2).const_mul c3)).sub
        ((((h1.mul h2).add ((h1.const_mul _).mul h0)).add
          ((h2.const_mul _).mul h0)).const_mul 3)).add ((h1.pow 2).const_mul _)
    · exact ((h3.mul (h0.pow 2)).sub (((h1.const_mul 3).mul h2).mul h0)).add
        ((h1.pow 3).const_mul 2)
  simp only [zero_mul, zero_pow two_ne_zero, add_zero] at hXl hYl
  set X0 := e3 + 2 * c3 * e0
        - 3 * (c * (c+1) * e1 + (-c) * e2 + (-c) * (c * (c+1)) * e0) + 6 * c ^ 2 * e1 with hX0
  set Y0 := e2 + c * (c+1) * e0 + 2 * c * e1 with hY0
  set T : ℝ → ℝ := fun s => -4 * c ^ 2 * X s + c * z s * X s ^ 2 - 12 * c ^ 2 * Y s
      - 12 * c * z s * Y s ^ 2 - 4 * z s ^ 2 * Y s ^ 3 with hT
  have hTl : Tendsto T l (𝓝 (-4 * c ^ 2 * X0 + c * 0 * X0 ^ 2 - 12 * c ^ 2 * Y0
      - 12 * c * 0 * Y0 ^ 2 - 4 * 0 ^ 2 * Y0 ^ 3)) :=
    ((((hXl.const_mul _).add ((z0.const_mul c).mul (hXl.pow 2))).sub (hYl.const_mul _)).sub
      ((z0.const_mul _).mul (hYl.pow 2))).sub (((z0.pow 2).const_mul 4).mul (hYl.pow 3))
  have hTpos : ∀ᶠ s in l, 0 < T s := by
    refine hTl.eventually_const_lt ?_
    have e : -4 * c ^ 2 * X0 + c * 0 * X0 ^ 2 - 12 * c ^ 2 * Y0
        - 12 * c * 0 * Y0 ^ 2 - 4 * 0 ^ 2 * Y0 ^ 3
        = 4 * c ^ 2 * -(e3 + 3 * (c+1) * e2 + 3 * c * (c+1) * e1 + c * (c+1) * (c-1) * e0) := by
      rw [hX0, hY0, hc3]; ring
    rw [e]
    exact mul_pos (by positivity) (neg_pos.2 hM)
  have hP2 : ∀ᶠ s in l, 0 < c + z s * Y s := by
    have : Tendsto (fun s => c + z s * Y s) l (𝓝 (c + 0 * Y0)) :=
      tendsto_const_nhds.add (z0.mul hYl)
    exact this.eventually_const_lt (by simpa using hc)
  have hP3 : ∀ᶠ s in l, -2 * c + z s * X s < 0 := by
    have : Tendsto (fun s => -2 * c + z s * X s) l (𝓝 (-2 * c + 0 * X0)) :=
      tendsto_const_nhds.add (z0.mul hXl)
    exact this.eventually_lt_const (by simpa using by linarith)
  filter_upwards [hTpos, hP2, hP3, hz] with s t p2 p3 zs
  intro N C1 C2 C3 P2 P3
  have E2 : P2 = c + z s * Y s := by simp only [P2, C2, C1, N, hY]; ring
  have E3 : P3 = -2 * c + z s * X s := by simp only [P3, C3, C2, C1, N, hX, hc3]; ring
  rw [E2, E3]
  refine ⟨p2, p3, ?_⟩
  have id : c * (-2 * c + z s * X s) ^ 2 - 4 * (c + z s * Y s) ^ 3 = z s * T s := by
    simp only [hT]; ring
  have := mul_pos zs t
  linarith

/-! ### `log G_p` and the violation -/

def L1 (p s : ℝ) : ℝ := G1 p s / G p s
def L2 (p s : ℝ) : ℝ := (G2 p s * G p s - G1 p s ^ 2) / G p s ^ 2
def L3 (p s : ℝ) : ℝ :=
  (G3 p s * G p s ^ 2 - 3 * G2 p s * G1 p s * G p s + 2 * G1 p s ^ 3) / G p s ^ 3

lemma logG_derivs {p s : ℝ} (hp : 1 < p) (hs : 0 < s) :
    HasDerivAt (fun x => Real.log (G p x)) (L1 p s) s ∧ HasDerivAt (L1 p) (L2 p s) s ∧
      HasDerivAt (L2 p) (L3 p s) s := by
  obtain ⟨d0, d1, d2⟩ := G_derivs hp hs
  have g0 := (G_pos hp hs).ne'
  refine ⟨d0.log g0, ?_, ?_⟩
  · refine (d1.div d0 g0).congr_deriv ?_
    unfold L2; ring
  · have := ((d2.mul d0).sub (d1.pow 2)).div (d0.pow 2) (pow_ne_zero 2 g0)
    refine this.congr_deriv ?_
    unfold L3
    simp only [Pi.pow_apply, Pi.sub_apply, Pi.mul_apply]
    field_simp
    ring

/-- From the normalised form of the derivatives to the signs of `(log G)'', (log G)'''`. -/
lemma from_normal {p s c A z η0 η1 η2 η3 : ℝ} (hp : 1 < p) (hs : 0 < s) (hA : 0 < A) (hc : 0 < c)
    (e0 : G p s = A * s ^ (-c) * (1 + z * η0))
    (e1 : G1 p s = A * s ^ (-c) / s * (-c + z * η1))
    (e2 : G2 p s = A * s ^ (-c) / s ^ 2 * (c * (c+1) + z * η2))
    (e3 : G3 p s = A * s ^ (-c) / s ^ 3 * (-(c * (c+1) * (c+2)) + z * η3))
    (h : let N := 1 + z * η0
      let C1 := -c + z * η1
      let C2 := c * (c+1) + z * η2
      let C3 := -(c * (c+1) * (c+2)) + z * η3
      let P2 := C2 * N - C1 ^ 2
      let P3 := C3 * N ^ 2 - 3 * C2 * C1 * N + 2 * C1 ^ 3
      0 < P2 ∧ P3 < 0 ∧ 4 * P2 ^ 3 < c * P3 ^ 2) :
    0 < L2 p s ∧ L3 p s < 0 ∧ 4 * (1 / c) * L2 p s ^ 3 < L3 p s ^ 2 := by
  obtain ⟨h2, h3, h4⟩ := h
  set N := 1 + z * η0 with hN
  set P2 := (c * (c+1) + z * η2) * N - (-c + z * η1) ^ 2 with hP2
  set P3 := (-(c * (c+1) * (c+2)) + z * η3) * N ^ 2
    - 3 * (c * (c+1) + z * η2) * (-c + z * η1) * N + 2 * (-c + z * η1) ^ 3 with hP3
  have S0 : 0 < A * s ^ (-c) := mul_pos hA (Real.rpow_pos_of_pos hs _)
  have N0 : 0 < N := by
    have := G_pos hp hs
    rw [e0] at this
    exact pos_of_mul_pos_right this S0.le
  have E2 : L2 p s = P2 / (N * s) ^ 2 := by
    unfold L2; rw [e0, e1, e2, hP2]
    have := S0.ne'; have := hs.ne'; have := N0.ne'
    generalize A * s ^ (-c) = K at *
    field_simp
  have E3 : L3 p s = P3 / (N * s) ^ 3 := by
    unfold L3; rw [e0, e1, e2, e3, hP3]
    have := S0.ne'; have := hs.ne'; have := N0.ne'
    generalize A * s ^ (-c) = K at *
    field_simp
  have Ns : 0 < N * s := mul_pos N0 hs
  refine ⟨E2 ▸ div_pos h2 (pow_pos Ns 2), E3 ▸ div_neg_of_neg_of_pos h3 (pow_pos Ns 3), ?_⟩
  rw [E2, E3, div_pow, div_pow, ← pow_mul, ← pow_mul,
    show 4 * (1 / c) * (P2 ^ 3 / (N * s) ^ (2 * 3)) = (4 * P2 ^ 3 / c) / (N * s) ^ (3 * 2) by ring]
  refine div_lt_div_of_pos_right ?_ (pow_pos Ns _)
  rw [div_lt_iff₀ hc]; linarith

/-- The differentiation factors `1, -3, 12, -60`. -/
def dc : ℕ → ℝ
  | 0 => 1
  | 1 => -3
  | 2 => 12
  | _ => -60

/-- Chares's scaling factor `κ(p)`. -/
def kappa (p : ℝ) : ℝ := if p ≤ 2 then p / (2 * p - 1) else p / (p + 1)

/-- **Regime `p > 2`, `s → 0⁺`.** -/
theorem violation_small {p : ℝ} (hp2 : 2 < p) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < L2 p s ∧ L3 p s < 0 ∧ 4 * kappa p * L2 p s ^ 3 < L3 p s ^ 2 := by
  have hp : 1 < p := by linarith
  set a := 2 - al p with ha
  set A := Ap p with hA
  have A0 : 0 < A := Ap_pos hp
  have a0 : 1 < a := by have := al_lt hp; linarith
  have hk : kappa p = 1 / a := by
    have e : a = (p + 1) / p := by
      have : p ≠ 0 := by linarith
      rw [ha]; unfold al; field_simp; ring
    rw [kappa, if_neg (not_le.2 hp2), e, one_div_div]
  set η : ℕ → ℝ → ℝ := fun k s => dc k * (s ^ k * mom (dk p) k s) / A with hη
  have lim : ∀ k : ℕ, Tendsto (η k) (𝓝[>] 0)
      (𝓝 (dc k * ((0:ℝ) ^ (k:ℕ) * Bp p) / A)) := by
    intro k
    have := ((tendsto_small hp k).const_mul (dc k)).div_const A
    exact this
  have l0 : Tendsto (η 0) (𝓝[>] 0) (𝓝 (Bp p / A)) := by simpa [dc] using lim 0
  have l1 : Tendsto (η 1) (𝓝[>] 0) (𝓝 0) := by simpa [dc] using lim 1
  have l2 : Tendsto (η 2) (𝓝[>] 0) (𝓝 0) := by simpa [dc] using lim 2
  have l3 : Tendsto (η 3) (𝓝[>] 0) (𝓝 0) := by simpa [dc] using lim 3
  have zpos : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s ^ a := by
    filter_upwards [self_mem_nhdsWithin] with s hs using Real.rpow_pos_of_pos hs _
  have z0 : Tendsto (fun s : ℝ => s ^ a) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 a (Or.inr (by linarith))).tendsto
    rw [Real.zero_rpow (by linarith)] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hM : (0:ℝ) + 3 * (a+1) * 0 + 3 * a * (a+1) * 0 + a * (a+1) * (a-1) * (Bp p / A) < 0 := by
    have h1 : 0 < a * (a+1) * (a-1) :=
      mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    have := mul_neg_of_pos_of_neg h1 (div_neg_of_neg_of_pos (Bp_neg hp hp2) A0)
    linarith
  have key := ratio_algebra (c := a) (by linarith : 0 < a) zpos z0 l0 l1 l2 l3 hM
  filter_upwards [key, self_mem_nhdsWithin] with s hs (s0 : 0 < s)
  rw [hk]
  have fdec : fk p = fun w => gk p w + dk p w := by funext w; unfold dk; ring
  have split : ∀ k, mom (fk p) k s = mom (gk p) k s + mom (dk p) k s := fun k => by
    rw [fdec]; exact mom_add (gk_cont hp) (dk_cont hp) k s0
  have g0 : ∀ x : ℝ, 0 < x → mom (gk p) 0 x = A * x ^ (-a) := fun x hx => by
    rw [mom_gk hp hx, show al p - 2 = -a by rw [ha]; ring, mul_comm]; rfl
  obtain ⟨g1, g2, g3⟩ := mom_power (gk_cont hp) g0 s0
  have za : s ^ (-a) * s ^ a = 1 := by rw [← Real.rpow_add s0]; simp
  have A0' := A0.ne'
  have s0' := s0.ne'
  have pw : ∀ n : ℕ, s ^ (-a - n) = s ^ (-a) / s ^ n := fun n => by
    rw [Real.rpow_sub s0, Real.rpow_natCast]
  have p1 : s ^ (-a - 1) = s ^ (-a) / s := by simpa using pw 1
  have p2 : s ^ (-a - 2) = s ^ (-a) / s ^ 2 := by simpa using pw 2
  have p3 : s ^ (-a - 3) = s ^ (-a) / s ^ 3 := by simpa using pw 3
  have zz : s ^ (-a) = (s ^ a)⁻¹ := Real.rpow_neg s0.le _
  have z1 : s ^ a ≠ 0 := (Real.rpow_pos_of_pos s0 _).ne'
  refine from_normal (A := A) (c := a) (z := s ^ a) (η0 := η 0 s) (η1 := η 1 s) (η2 := η 2 s)
    (η3 := η 3 s) hp s0 A0 (by linarith) ?_ ?_ ?_ ?_ hs
  · simp only [G, hη, split, g0 s s0, zz]
    simp [dc]
    field_simp
  · simp only [G1, hη, split, mul_add, g1, p1, zz]
    simp [dc]
    field_simp
  · simp only [G2, hη, split, mul_add, g2, p2, zz]
    simp [dc]
    field_simp
  · simp only [G3, hη, split, mul_add, g3, p3, zz]
    simp [dc]
    field_simp

/-- **Regime `1 < p < 2`, `S → ∞`.** -/
theorem violation_large {p : ℝ} (hp : 1 < p) (hp2 : p < 2) :
    ∀ᶠ S in atTop, 0 < L2 p S ∧ L3 p S < 0 ∧ 4 * kappa p * L2 p S ^ 3 < L3 p S ^ 2 := by
  set a := 2 - al p with ha
  set b := 1 + al p with hb
  set A := Ap p with hA
  have A0 : 0 < A := Ap_pos hp
  have a0 : 1 < a := by have := al_lt hp; linarith
  have b0 : 1 < b := by have := al_pos hp; linarith
  have b2 : b < 2 := by have := al_lt hp; linarith
  have hk : kappa p = 1 / b := by
    have e : b = (2 * p - 1) / p := by
      have : p ≠ 0 := by linarith
      rw [hb]; unfold al; field_simp; ring
    rw [kappa, if_pos hp2.le, e, one_div_div]
  set gt : ℝ → ℝ := fun v => gk p (1 - v) with hgt
  set dt : ℝ → ℝ := fun v => dk p (1 - v) with hdt
  have gtc : Continuous gt := (gk_cont hp).comp (continuous_const.sub continuous_id)
  have dtc : Continuous dt := (dk_cont hp).comp (continuous_const.sub continuous_id)
  -- reflected representation of the remainder
  have refl : ∀ (φ : ℝ → ℝ) (k : ℕ) (S : ℝ), mom (fun v => φ (1 - v)) k S =
      ∫ w in (0:ℝ)..1, φ w * w ^ k / ((1 - w) + S * w) ^ (3 + k) := by
    intro φ k S
    have := intervalIntegral.integral_comp_sub_left
      (fun w => φ w * w ^ k / ((1 - w) + S * w) ^ (3 + k)) (a := (0:ℝ)) (b := 1) 1
    simp only [sub_self, sub_zero, sub_sub_cancel] at this
    exact this
  have scale : ∀ (φ : ℝ → ℝ) (k : ℕ) (S : ℝ), 0 < S →
      S ^ (3 + k) * mom (fun v => φ (1 - v)) k S = ∫ w in (0:ℝ)..1,
        φ w * (w / (w + S⁻¹ * (1 - w))) ^ k / (w + S⁻¹ * (1 - w)) ^ 3 := by
    intro φ k S S0
    rw [refl, ← intervalIntegral.integral_const_mul]
    congr 1; funext w
    have e : (1 - w) + S * w = S * (w + S⁻¹ * (1 - w)) := by
      have := S0.ne'; field_simp; ring
    rw [e]
    generalize w + S⁻¹ * (1 - w) = D
    have := S0.ne'
    rw [mul_pow, div_pow, pow_add D]
    field_simp
  have tl : ∀ k : ℕ, Tendsto (fun S => S ^ (3 + k) * mom dt k S) atTop (𝓝 (Bp p)) := by
    intro k
    have main : Tendsto (fun S : ℝ => ∫ w in (0:ℝ)..1,
        dk p w * (w / (w + S⁻¹ * (1 - w))) ^ k / (w + S⁻¹ * (1 - w)) ^ 3) atTop
        (𝓝 (1 * Bp p)) := by
      refine dct hp (fun S w => w + S⁻¹ * (1 - w)) (fun S w => (w / (w + S⁻¹ * (1 - w))) ^ k) _
        ?_ ?_ (fun S => ?_) (fun w hw => ?_)
      · filter_upwards [eventually_gt_atTop (0:ℝ)] with S S0 w hw
        have := mul_nonneg (inv_nonneg.2 S0.le) (sub_nonneg.2 hw.2); linarith
      · filter_upwards [eventually_gt_atTop (0:ℝ)] with S S0 w hw
        have h1 := mul_nonneg (inv_nonneg.2 S0.le) (sub_nonneg.2 hw.2)
        have h2 : 0 < w + S⁻¹ * (1 - w) := by linarith [hw.1]
        exact ⟨pow_nonneg (div_nonneg hw.1.le h2.le) _,
          pow_le_one₀ (div_nonneg hw.1.le h2.le) ((div_le_one h2).2 (by linarith))⟩
      · have := (dk_cont hp).measurable
        fun_prop
      · have w0 : w ≠ 0 := hw.1.ne'
        have cd : Tendsto (fun S : ℝ => w + S⁻¹ * (1 - w)) atTop (𝓝 w) := by
          have := (tendsto_inv_atTop_zero (𝕜 := ℝ)).mul_const (1 - w) |>.const_add w
          simpa using this
        have := (tendsto_const_nhds.mul ((tendsto_const_nhds.div cd w0).pow k)).div (cd.pow 3)
          (pow_ne_zero 3 w0)
          (f := fun S => dk p w * (w / (w + S⁻¹ * (1 - w))) ^ k) (a := dk p w * (w / w) ^ k)
        have e : dk p w * (w / w) ^ k / w ^ 3 = 1 * (dk p w / w ^ 3) := by
          rw [div_self w0]; ring
        rwa [e] at this
    rw [one_mul] at main
    refine main.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with S S0 using (scale (dk p) k S S0).symm
  set η : ℕ → ℝ → ℝ := fun k S => dc k * (S ^ (3 + k) * mom dt k S) / A with hη
  have lim : ∀ k : ℕ, Tendsto (η k) atTop (𝓝 (dc k * Bp p / A)) := by
    intro k
    have := ((tl k).const_mul (dc k)).div_const A
    exact this
  have l0 : Tendsto (η 0) atTop (𝓝 (Bp p / A)) := by simpa [dc] using lim 0
  have l1 : Tendsto (η 1) atTop (𝓝 (-3 * Bp p / A)) := by simpa [dc] using lim 1
  have l2 : Tendsto (η 2) atTop (𝓝 (12 * Bp p / A)) := by simpa [dc] using lim 2
  have l3 : Tendsto (η 3) atTop (𝓝 (-60 * Bp p / A)) := by simpa [dc] using lim 3
  have zpos : ∀ᶠ S in atTop, 0 < (S:ℝ) ^ (-a) := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with S hS using Real.rpow_pos_of_pos hS _
  have z0 : Tendsto (fun S : ℝ => S ^ (-a)) atTop (𝓝 0) := tendsto_rpow_neg_atTop (by linarith)
  have hM : -60 * Bp p / A + 3 * (b+1) * (12 * Bp p / A) + 3 * b * (b+1) * (-3 * Bp p / A)
      + b * (b+1) * (b-1) * (Bp p / A) < 0 := by
    have e : -60 * Bp p / A + 3 * (b+1) * (12 * Bp p / A) + 3 * b * (b+1) * (-3 * Bp p / A)
      + b * (b+1) * (b-1) * (Bp p / A)
        = -((3 - b) * (2 - b) * (4 - b)) * (Bp p / A) := by ring
    rw [e]
    have h1 : 0 < (3 - b) * (2 - b) * (4 - b) :=
      mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos h1) (div_pos (Bp_pos hp hp2) A0)
  have key := ratio_algebra (c := b) (by linarith : 0 < b) zpos z0 l0 l1 l2 l3 hM
  filter_upwards [key, eventually_gt_atTop (0:ℝ)] with S hS S0
  rw [hk]
  have fdec : fk p = fun v => gt v + dt v := by
    funext v
    have sym : fk p (1 - v) = fk p v := by
      unfold fk
      rw [show 2 * (1 - v) - 1 = -(2 * v - 1) by ring, abs_neg]
    simp only [hgt, hdt, dk]; rw [← sym]; ring
  have split : ∀ k, mom (fk p) k S = mom gt k S + mom dt k S := fun k => by
    rw [fdec]; exact mom_add gtc dtc k S0
  have g0 : ∀ x : ℝ, 0 < x → mom gt 0 x = A * x ^ (-b) := fun x hx => by
    have h1 := scale (gk p) 0 x hx
    have h2 : mom (gk p) 0 x⁻¹ = ∫ w in (0:ℝ)..1,
        gk p w * (w / (w + x⁻¹ * (1 - w))) ^ 0 / (w + x⁻¹ * (1 - w)) ^ 3 := by
      simp [mom]
    rw [← h2, mom_gk hp (inv_pos.2 hx)] at h1
    have h3 : x⁻¹ ^ (al p - 2) = x ^ a := by
      rw [Real.inv_rpow hx.le, ← Real.rpow_neg hx.le]; congr 1; rw [ha]; ring
    have h4 : x ^ (-b) = x ^ a / x ^ 3 := by
      rw [show -b = a - (3:ℕ) by rw [ha, hb]; push_cast; ring, Real.rpow_sub hx,
        Real.rpow_natCast]
    rw [h3] at h1
    have h5 : x ^ 3 * mom gt 0 x = x ^ a * A := h1
    rw [h4]
    have := (pow_pos hx 3).ne'
    field_simp
    linear_combination h5
  obtain ⟨g1, g2, g3⟩ := mom_power gtc g0 S0
  have S0' := S0.ne'
  have A0' := A0.ne'
  have pw : ∀ n : ℕ, S ^ (-b - n) = S ^ (-b) / S ^ n := fun n => by
    rw [Real.rpow_sub S0, Real.rpow_natCast]
  have p1 : S ^ (-b - 1) = S ^ (-b) / S := by simpa using pw 1
  have p2 : S ^ (-b - 2) = S ^ (-b) / S ^ 2 := by simpa using pw 2
  have p3 : S ^ (-b - 3) = S ^ (-b) / S ^ 3 := by simpa using pw 3
  have zz : S ^ (-a) = (S ^ (-b))⁻¹ / S ^ 3 := by
    rw [← Real.rpow_neg S0.le, neg_neg,
      show -a = b - (3:ℕ) by rw [ha, hb]; push_cast; ring, Real.rpow_sub S0, Real.rpow_natCast]
  have z1 : S ^ (-b) ≠ 0 := (Real.rpow_pos_of_pos S0 _).ne'
  refine from_normal (A := A) (c := b) (z := S ^ (-a)) (η0 := η 0 S) (η1 := η 1 S) (η2 := η 2 S)
    (η3 := η 3 S) hp S0 A0 (by linarith) ?_ ?_ ?_ ?_ hS
  · simp only [G, hη, split, g0 S S0, zz]
    generalize S ^ (-b) = Z at z1 ⊢
    simp [dc]
    field_simp
  · simp only [G1, hη, split, mul_add, g1, p1, zz]
    generalize S ^ (-b) = Z at z1 ⊢
    simp [dc]
    field_simp
  · simp only [G2, hη, split, mul_add, g2, p2, zz]
    generalize S ^ (-b) = Z at z1 ⊢
    simp [dc]
    field_simp
  · simp only [G3, hη, split, mul_add, g3, p3, zz]
    generalize S ^ (-b) = Z at z1 ⊢
    simp [dc]
    field_simp

/-- **Analytic core.** For every `p ∈ (1,∞)`, `p ≠ 2`, there is `s > 0` where `log G_p`
violates `((log G)''')² ≤ 4 κ(p) ((log G)'')³`. -/
theorem core {p : ℝ} (hp : 1 < p) (h2 : p ≠ 2) :
    ∃ s : ℝ, 0 < s ∧ 0 < L2 p s ∧ L3 p s < 0 ∧ 4 * kappa p * L2 p s ^ 3 < L3 p s ^ 2 := by
  rcases lt_or_gt_of_ne h2 with h | h
  · obtain ⟨S, hS, S0⟩ := ((violation_large hp h).and (eventually_gt_atTop 0)).exists
    exact ⟨S, S0, hS⟩
  · have : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s := self_mem_nhdsWithin
    obtain ⟨s, hs, s0⟩ := ((violation_small h).and this).exists
    exact ⟨s, s0, hs⟩

/-! ## Part B. The cone, its dual, and the universal barrier -/

/-- `ℝ × ℝ²`, with coordinates `(t, x₁, x₂)`. -/
abbrev E3 := ℝ × ℝ × ℝ

/-- The p-norm on `ℝ²`. -/
def pnorm (p x y : ℝ) : ℝ := (|x| ^ p + |y| ^ p) ^ (1 / p)

/-- The 3-dimensional p-norm cone `P_{p,2} = {(t,x) : t ≥ ‖x‖_p}`. -/
def cone (p : ℝ) : Set E3 := {w | pnorm p w.2.1 w.2.2 ≤ w.1}

def pair (z w : E3) : ℝ := z.1 * w.1 + z.2.1 * w.2.1 + z.2.2 * w.2.2

/-- The dual cone, by its definition. -/
def dualCone (p : ℝ) : Set E3 := {z | ∀ w ∈ cone p, 0 ≤ pair z w}

/-- The slice of the dual cone whose volume defines the universal barrier. -/
def dualSlice (p : ℝ) (w : E3) : Set E3 := {z | z ∈ dualCone p ∧ pair z w ≤ 1}

/-- The universal barrier `U_p(w) = log vol {z ∈ K* : ⟨z,w⟩ ≤ 1}` (Lebesgue measure). -/
def U (p : ℝ) (w : E3) : ℝ := Real.log (volume (dualSlice p w)).toReal

/-- Interior points of the cone (see `interior_cone`). -/
def int' (p : ℝ) : Set E3 := {w | pnorm p w.2.1 w.2.2 < w.1}

/-- The unit ball of `ℓ_q²`. -/
def ball (q : ℝ) : Set (ℝ × ℝ) := {u | |u.1| ^ q + |u.2| ^ q ≤ 1}

/-- `∫_{B_q²} (t + u·x)⁻³ du`. -/
def V (p : ℝ) (w : E3) : ℝ :=
  ∫ u in ball (qe p), ((w.1 + u.1 * w.2.1 + u.2 * w.2.2) ^ 3)⁻¹

lemma pnorm_nonneg (p x y : ℝ) : 0 ≤ pnorm p x y :=
  Real.rpow_nonneg (add_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
    (Real.rpow_nonneg (abs_nonneg _) _)) _

lemma pnorm_cont {p : ℝ} (hp : 0 < p) : Continuous (fun w : E3 => pnorm p w.2.1 w.2.2) := by
  have c1 : Continuous (fun w : E3 => |w.2.1| ^ p) :=
    Continuous.rpow_const (continuous_snd.fst.abs) (fun _ => Or.inr hp.le)
  have c2 : Continuous (fun w : E3 => |w.2.2| ^ p) :=
    Continuous.rpow_const (continuous_snd.snd.abs) (fun _ => Or.inr hp.le)
  exact Continuous.rpow_const (c1.add c2) (fun _ => Or.inr (by positivity))

lemma isOpen_int' {p : ℝ} (hp : 0 < p) : IsOpen (int' p) :=
  isOpen_lt (pnorm_cont hp) continuous_fst

theorem interior_cone {p : ℝ} (hp : 0 < p) : interior (cone p) = int' p := by
  refine Subset.antisymm (fun w hw => ?_)
    (interior_maximal (fun w (h : w ∈ int' p) =>
    show pnorm p w.2.1 w.2.2 ≤ w.1 from le_of_lt h) (isOpen_int' hp))
  have h1 : ∀ᶠ e in 𝓝 (0:ℝ), ((w.1 - e, w.2) : E3) ∈ cone p := by
    have c : Continuous (fun e : ℝ => ((w.1 - e, w.2) : E3)) := by fun_prop
    have : interior (cone p) ∈ 𝓝 ((fun e : ℝ => ((w.1 - e, w.2) : E3)) 0) := by
      simpa using isOpen_interior.mem_nhds hw
    filter_upwards [c.continuousAt.preimage_mem_nhds this] with e he
    exact interior_subset he
  have h2 : ∀ᶠ e in 𝓝[>] (0:ℝ), ((w.1 - e, w.2) : E3) ∈ cone p ∧ 0 < e :=
    (h1.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  obtain ⟨e, he, e0⟩ := h2.exists
  have : pnorm p w.2.1 w.2.2 ≤ w.1 - e := he
  show pnorm p w.2.1 w.2.2 < w.1
  linarith

lemma pnorm_rpow {q : ℝ} (hq : 0 < q) (x y : ℝ) : pnorm q x y ^ q = |x| ^ q + |y| ^ q := by
  have : 0 ≤ |x| ^ q + |y| ^ q :=
    add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)
  unfold pnorm
  rw [← Real.rpow_mul this, one_div_mul_cancel hq.ne', Real.rpow_one]

lemma holderConj {p : ℝ} (hp : 1 < p) : p.HolderConjugate (qe p) :=
  Real.HolderConjugate.conjExponent hp

lemma holder2 {p : ℝ} (hp : 1 < p) (a b c d : ℝ) :
    |a * c + b * d| ≤ pnorm p a b * pnorm (qe p) c d := by
  have h := Real.inner_le_Lp_mul_Lq (Finset.univ : Finset (Fin 2)) ![|a|, |b|] ![|c|, |d|]
    (holderConj hp)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    abs_abs] at h
  refine le_trans ?_ h
  calc |a * c + b * d| ≤ |a * c| + |b * d| := abs_add_le _ _
    _ = |a| * |c| + |b| * |d| := by rw [abs_mul, abs_mul]

/-- The dual cone of `P_{p,2}` is `P_{q,2}`, `1/p + 1/q = 1`. -/
theorem dualCone_eq {p : ℝ} (hp : 1 < p) : dualCone p = cone (qe p) := by
  have p0 : 0 < p := by linarith
  have q1 := qe_gt hp
  have q0 : 0 < qe p := by linarith
  apply Subset.antisymm
  · intro z hz
    show pnorm (qe p) z.2.1 z.2.2 ≤ z.1
    set N := |z.2.1| ^ qe p + |z.2.2| ^ qe p with hN
    have N0 : 0 ≤ N :=
      add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)
    have hn : pnorm (qe p) z.2.1 z.2.2 = N ^ (1 / qe p) := rfl
    rcases eq_or_lt_of_le N0 with h0 | h0
    · have m : ((1, 0, 0) : E3) ∈ cone p := by
        show pnorm p 0 0 ≤ 1
        unfold pnorm
        rw [abs_zero, Real.zero_rpow p0.ne', add_zero,
          Real.zero_rpow (one_div_ne_zero p0.ne')]
        exact zero_le_one
      have := hz _ m
      simp [pair] at this
      rw [hn, ← h0, Real.zero_rpow (one_div_ne_zero q0.ne')]
      exact this
    · -- the maximiser `x_i = -sign(z_i) |z_i|^(q-1)`
      have key : ∀ y : ℝ, ∃ x : ℝ, |x| ^ p = |y| ^ qe p ∧ y * x = -|y| ^ qe p := by
        intro y
        have e1 : (qe p - 1) * p = qe p := by
          have h1 : p - 1 ≠ 0 := by linarith
          unfold qe; field_simp; ring
        have e2 : |y| ^ (qe p - 1) * |y| = |y| ^ qe p := by
          rw [← Real.rpow_add_one' (abs_nonneg _) (by linarith), sub_add_cancel]
        have m : 0 ≤ |y| ^ (qe p - 1) := Real.rpow_nonneg (abs_nonneg _) _
        have pw : (|y| ^ (qe p - 1)) ^ p = |y| ^ qe p := by
          rw [← Real.rpow_mul (abs_nonneg _), e1]
        rcases le_or_gt 0 y with hy | hy
        · refine ⟨-(|y| ^ (qe p - 1)), by rw [abs_neg, abs_of_nonneg m, pw], ?_⟩
          rw [← e2, abs_of_nonneg hy]; ring
        · refine ⟨|y| ^ (qe p - 1), by rw [abs_of_nonneg m, pw], ?_⟩
          rw [← e2, abs_of_neg hy]; ring
      obtain ⟨x1, a1, b1⟩ := key z.2.1
      obtain ⟨x2, a2, b2⟩ := key z.2.2
      have m : ((N ^ (1 / p), x1, x2) : E3) ∈ cone p := by
        show pnorm p x1 x2 ≤ N ^ (1 / p)
        unfold pnorm; rw [a1, a2]
      have h := hz _ m
      simp only [pair] at h
      have hpq : N ^ (1 / p) * N ^ (1 / qe p) = N := by
        rw [← Real.rpow_add h0]
        have : 1 / p + 1 / qe p = 1 := by
          have h1 : p - 1 ≠ 0 := by linarith
          unfold qe; field_simp; ring
        rw [this, Real.rpow_one]
      have Npos : 0 < N ^ (1 / p) := Real.rpow_pos_of_pos h0 _
      rw [hn]
      refine le_of_mul_le_mul_left ?_ Npos
      rw [hpq]
      nlinarith
  · intro z (hz : pnorm (qe p) z.2.1 z.2.2 ≤ z.1) w (hw : pnorm p w.2.1 w.2.2 ≤ w.1)
    have h := holder2 hp w.2.1 w.2.2 z.2.1 z.2.2
    have h' := mul_le_mul hw hz (pnorm_nonneg _ _ _)
      ((pnorm_nonneg _ _ _).trans hw)
    have := (abs_le.1 h).1
    unfold pair
    nlinarith

/-! ### The volume of the slice -/

lemma ball_closed {q : ℝ} (hq : 0 < q) : IsClosed (ball q) := by
  have c1 : Continuous (fun u : ℝ × ℝ => |u.1| ^ q) :=
    Continuous.rpow_const continuous_fst.abs (fun _ => Or.inr hq.le)
  have c2 : Continuous (fun u : ℝ × ℝ => |u.2| ^ q) :=
    Continuous.rpow_const continuous_snd.abs (fun _ => Or.inr hq.le)
  exact isClosed_le (c1.add c2) continuous_const

lemma abs_le_one_of_rpow {q a : ℝ} (hq : 0 < q) (h : |a| ^ q ≤ 1) : |a| ≤ 1 := by
  by_contra hc
  have := Real.one_lt_rpow (not_le.1 hc) hq
  linarith

lemma ball_subset {q : ℝ} (hq : 0 < q) : ball q ⊆ Icc (-1) 1 ×ˢ Icc (-1) 1 := by
  intro u (hu : |u.1| ^ q + |u.2| ^ q ≤ 1)
  have n1 : 0 ≤ |u.1| ^ q := Real.rpow_nonneg (abs_nonneg _) _
  have n2 : 0 ≤ |u.2| ^ q := Real.rpow_nonneg (abs_nonneg _) _
  exact ⟨abs_le.1 (abs_le_one_of_rpow hq (by linarith)),
    abs_le.1 (abs_le_one_of_rpow hq (by linarith))⟩

lemma ball_compact {q : ℝ} (hq : 0 < q) : IsCompact (ball q) :=
  (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset (ball_closed hq) (ball_subset hq)

lemma lin_pos {p : ℝ} (hp : 1 < p) {t x y : ℝ} {u : ℝ × ℝ} (hu : u ∈ ball (qe p)) :
    t - pnorm p x y ≤ t + u.1 * x + u.2 * y := by
  have q0 : 0 < qe p := by linarith [qe_gt hp]
  have h := holder2 hp x y u.1 u.2
  have hn : pnorm (qe p) u.1 u.2 ≤ 1 :=
    Real.rpow_le_one (add_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (Real.rpow_nonneg (abs_nonneg _) _)) hu (one_div_nonneg.2 q0.le)
  have := h.trans (mul_le_of_le_one_right (pnorm_nonneg _ _ _) hn)
  have := (abs_le.1 this).1
  linarith

lemma integrable_ball {p : ℝ} (hp : 1 < p) {w : E3} (hw : w ∈ int' p) :
    IntegrableOn (fun u : ℝ × ℝ => ((w.1 + u.1 * w.2.1 + u.2 * w.2.2) ^ 3)⁻¹) (ball (qe p)) := by
  have q0 : 0 < qe p := by linarith [qe_gt hp]
  refine ContinuousOn.integrableOn_compact (ball_compact q0) ?_
  have cL : Continuous (fun u : ℝ × ℝ => (w.1 + u.1 * w.2.1 + u.2 * w.2.2) ^ 3) :=
    ((continuous_const.add (continuous_fst.mul continuous_const)).add
      (continuous_snd.mul continuous_const)).pow 3
  refine ContinuousOn.inv₀ cL.continuousOn fun u hu => ?_
  have h := lin_pos hp (t := w.1) (x := w.2.1) (y := w.2.2) hu
  have hw' : pnorm p w.2.1 w.2.2 < w.1 := hw
  exact pow_ne_zero 3 (by linarith : (0:ℝ) < w.1 + u.1 * w.2.1 + u.2 * w.2.2).ne'

lemma lint_sq {c : ℝ} (hc : 0 ≤ c) :
    ∫⁻ s in Ioc 0 c, ENNReal.ofReal (s ^ 2) = ENNReal.ofReal (c ^ 3 / 3) := by
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [← intervalIntegral.integral_of_le hc, integral_pow]; norm_num
  · exact ((continuous_pow 2).intervalIntegrable 0 c).1
  · exact ae_of_all _ fun s => sq_nonneg s

/-- Fubini/scaling: `vol {z ∈ P_{q,2} : ⟨z,w⟩ ≤ 1} = ⅓ ∫_{B_q²} (t + u·x)⁻³ du`. -/
theorem volume_slice {p : ℝ} (hp : 1 < p) {w : E3} (hw : w ∈ int' p) :
    volume (dualSlice p w) = ENNReal.ofReal (V p w / 3) := by
  have q0 : 0 < qe p := by linarith [qe_gt hp]
  have hw' : pnorm p w.2.1 w.2.2 < w.1 := hw
  set L : ℝ × ℝ → ℝ := fun u => w.1 + u.1 * w.2.1 + u.2 * w.2.2 with hL
  have Lpos : ∀ u ∈ ball (qe p), 0 < L u := fun u hu => by
    have := lin_pos hp (t := w.1) (x := w.2.1) (y := w.2.2) hu
    simp only [hL]; linarith
  have Lc : Continuous L := by fun_prop
  have slice_eq : dualSlice p w = cone (qe p) ∩ {z | pair z w ≤ 1} := by
    rw [← dualCone_eq hp]; rfl
  have mS : MeasurableSet (dualSlice p w) := by
    rw [slice_eq]
    refine (IsClosed.inter (isClosed_le (pnorm_cont q0) continuous_fst)
      (isClosed_le ?_ continuous_const)).measurableSet
    unfold pair; fun_prop
  set T : ℝ → Set (ℝ × ℝ) := fun s => ball (qe p) ∩ {u | s * L u ≤ 1} with hT
  have mT : ∀ s, MeasurableSet (T s) := fun s =>
    ((ball_closed q0).inter (isClosed_le (continuous_const.mul Lc) continuous_const)).measurableSet
  -- sections of the slice
  have scaled : ∀ s : ℝ, 0 < s → Prod.mk s ⁻¹' dualSlice p w = s • T s := by
    intro s s0
    ext y
    rw [mem_smul_set_iff_inv_smul_mem₀ s0.ne', slice_eq]
    have e1 : (s⁻¹ • y) ∈ ball (qe p) ↔ pnorm (qe p) y.1 y.2 ≤ s := by
      have h : |(s⁻¹ • y).1| ^ qe p + |(s⁻¹ • y).2| ^ qe p
          = (pnorm (qe p) y.1 y.2 / s) ^ qe p := by
        rw [Real.div_rpow (pnorm_nonneg _ _ _) s0.le, pnorm_rpow q0]
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul, abs_inv,
          abs_of_pos s0]
        rw [Real.mul_rpow (inv_nonneg.2 s0.le) (abs_nonneg _),
          Real.mul_rpow (inv_nonneg.2 s0.le) (abs_nonneg _), Real.inv_rpow s0.le]
        ring
      show _ ≤ (1:ℝ) ↔ _
      rw [h]
      have d0 : 0 ≤ pnorm (qe p) y.1 y.2 / s := div_nonneg (pnorm_nonneg _ _ _) s0.le
      rw [← div_le_one s0]
      constructor
      · intro hh
        by_contra hc
        have := Real.one_lt_rpow (not_le.1 hc) q0
        linarith
      · intro hh
        exact Real.rpow_le_one d0 hh q0.le
    have e2 : s * L (s⁻¹ • y) = pair (s, y) w := by
      simp only [hL, pair, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      have := s0.ne'
      field_simp
    simp only [hT, mem_inter_iff, mem_ofPred_eq, e1, e2, mem_preimage]
    rfl
  have sec : ∀ s : ℝ, s ≠ 0 → volume (Prod.mk s ⁻¹' dualSlice p w)
      = (Ioi (0:ℝ)).indicator (fun s => ENNReal.ofReal (s ^ 2) * volume (T s)) s := by
    intro s hs
    rcases lt_or_gt_of_ne hs with h | h
    · rw [indicator_of_notMem (by simpa using h.le)]
      have : Prod.mk s ⁻¹' dualSlice p w = ∅ := by
        rw [slice_eq]
        refine eq_empty_of_forall_notMem fun y hy => ?_
        have : pnorm (qe p) y.1 y.2 ≤ s := hy.1
        linarith [pnorm_nonneg (qe p) y.1 y.2]
      rw [this, measure_empty]
    · rw [indicator_of_mem (mem_Ioi.2 h), scaled s h,
        Measure.addHaar_smul_of_nonneg volume h.le]
      simp
  have step1 : volume (dualSlice p w)
      = ∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal (s ^ 2) * volume (T s) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply mS, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume (0:ℝ)] with s hs using sec s hs
  -- swap the order of integration
  set F : ℝ → ℝ × ℝ → ENNReal := fun s u =>
    {a : ℝ × (ℝ × ℝ) | a.1 * L a.2 ≤ 1}.indicator (fun a => ENNReal.ofReal (a.1 ^ 2)) (s, u)
    with hF
  have mF : Measurable (Function.uncurry F) := by
    have m1 : MeasurableSet {a : ℝ × (ℝ × ℝ) | a.1 * L a.2 ≤ 1} :=
      (isClosed_le (continuous_fst.mul (Lc.comp continuous_snd)) continuous_const).measurableSet
    exact (Measurable.indicator (by fun_prop) m1)
  have step2 : ∀ s : ℝ, ENNReal.ofReal (s ^ 2) * volume (T s)
      = ∫⁻ u in ball (qe p), F s u := by
    intro s
    have e : (fun u => F s u)
        = {u | s * L u ≤ 1}.indicator (fun _ => ENNReal.ofReal (s ^ 2)) := by
      funext u; simp only [hF, indicator_apply, mem_ofPred_eq]
    have m : MeasurableSet {u : ℝ × ℝ | s * L u ≤ 1} :=
      (isClosed_le (continuous_const.mul Lc) continuous_const).measurableSet
    rw [e, lintegral_indicator_const m, Measure.restrict_apply m, inter_comm]
  have step3 : ∀ u ∈ ball (qe p), ∫⁻ s in Ioi (0:ℝ), F s u
      = ENNReal.ofReal ((L u ^ 3)⁻¹ / 3) := by
    intro u hu
    have l0 := Lpos u hu
    have e : (fun s => F s u) = (Iic (L u)⁻¹).indicator (fun s => ENNReal.ofReal (s ^ 2)) := by
      funext s
      simp only [hF, indicator_apply, mem_ofPred_eq, mem_Iic]
      have : (s * L u ≤ 1) = (s ≤ (L u)⁻¹) := by
        rw [inv_eq_one_div, le_div_iff₀ l0]
      simp only [this]
    rw [e, lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      inter_comm, Ioi_inter_Iic, lint_sq (inv_nonneg.2 l0.le), inv_pow]
  rw [step1]
  simp only [step2]
  rw [lintegral_lintegral_swap mF.aemeasurable,
    setLIntegral_congr_fun (ball_closed q0).measurableSet step3,
    ← ofReal_integral_eq_lintegral_ofReal]
  · rw [MeasureTheory.integral_div]; rfl
  · exact (integrable_ball hp hw).div_const 3
  · rw [EventuallyLE, ae_restrict_iff' (ball_closed q0).measurableSet]
    exact ae_of_all _ fun u hu => div_nonneg (inv_nonneg.2 (pow_nonneg (Lpos u hu).le 3))
      (by norm_num)

lemma V_pos {p : ℝ} (hp : 1 < p) {w : E3} (hw : w ∈ int' p) : 0 < V p w := by
  have q0 : 0 < qe p := by linarith [qe_gt hp]
  have hw' : pnorm p w.2.1 w.2.2 < w.1 := hw
  have Lpos : ∀ u ∈ ball (qe p), 0 < w.1 + u.1 * w.2.1 + u.2 * w.2.2 := fun u hu => by
    have := lin_pos hp (t := w.1) (x := w.2.1) (y := w.2.2) hu
    linarith
  unfold V
  rw [setIntegral_pos_iff_support_of_nonneg_ae]
  · set O : Set (ℝ × ℝ) := {u | |u.1| ^ qe p + |u.2| ^ qe p < 1} with hO
    have Oo : IsOpen O := by
      have c1 : Continuous (fun u : ℝ × ℝ => |u.1| ^ qe p) :=
        Continuous.rpow_const continuous_fst.abs (fun _ => Or.inr q0.le)
      have c2 : Continuous (fun u : ℝ × ℝ => |u.2| ^ qe p) :=
        Continuous.rpow_const continuous_snd.abs (fun _ => Or.inr q0.le)
      exact isOpen_lt (c1.add c2) continuous_const
    have On : O.Nonempty := ⟨0, by simp [hO, Real.zero_rpow q0.ne']⟩
    refine (Oo.measure_pos volume On).trans_le (measure_mono fun u hu => ?_)
    have hu' : u ∈ ball (qe p) := le_of_lt (show _ < (1:ℝ) from hu)
    exact ⟨(inv_pos.2 (pow_pos (Lpos u hu') 3)).ne', hu'⟩
  · rw [EventuallyLE, ae_restrict_iff' (ball_closed q0).measurableSet]
    exact ae_of_all _ fun u hu => inv_nonneg.2 (pow_nonneg (Lpos u hu).le 3)
  · exact integrable_ball hp hw

/-- `U_p = log (V / 3)` on the interior. -/
lemma U_eq {p : ℝ} (hp : 1 < p) {w : E3} (hw : w ∈ int' p) : U p w = Real.log (V p w / 3) := by
  rw [U, volume_slice hp hw, ENNReal.toReal_ofReal (div_nonneg (V_pos hp hw).le (by norm_num))]

/-- `U_p` is logarithmically homogeneous of degree 3. -/
theorem U_homogeneous {p : ℝ} (hp : 1 < p) {w : E3} (hw : w ∈ int' p) {l : ℝ} (hl : 0 < l) :
    U p (l • w) = U p w - 3 * Real.log l := by
  have p0 : 0 < p := by linarith
  have hw' : pnorm p w.2.1 w.2.2 < w.1 := hw
  have hn : pnorm p (l * w.2.1) (l * w.2.2) = l * pnorm p w.2.1 w.2.2 := by
    have : |l * w.2.1| ^ p + |l * w.2.2| ^ p = l ^ p * (|w.2.1| ^ p + |w.2.2| ^ p) := by
      rw [abs_mul, abs_mul, abs_of_pos hl, Real.mul_rpow hl.le (abs_nonneg _),
        Real.mul_rpow hl.le (abs_nonneg _)]
      ring
    unfold pnorm
    rw [this, Real.mul_rpow (Real.rpow_nonneg hl.le _)
      (add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)),
      ← Real.rpow_mul hl.le, mul_one_div_cancel p0.ne', Real.rpow_one]
  have hlw : l • w ∈ int' p := by
    show pnorm p (l * w.2.1) (l * w.2.2) < l * w.1
    rw [hn]; exact mul_lt_mul_of_pos_left hw' hl
  have hV : V p (l • w) = (l ^ 3)⁻¹ * V p w := by
    unfold V
    rw [← MeasureTheory.integral_const_mul]
    congr 1; funext u
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [← mul_inv, ← mul_pow]; ring_nf
  have V0 := V_pos hp hw
  rw [U_eq hp hlw, U_eq hp hw, hV, mul_div_assoc,
    Real.log_mul (inv_ne_zero (pow_ne_zero 3 hl.ne')) (by positivity), Real.log_inv,
    Real.log_pow]
  push_cast; ring

/-! ### Smoothness of `U_p` -/

theorem contDiffOn_U {p : ℝ} (hp : 1 < p) : ContDiffOn ℝ 3 (U p) (int' p) := by
  have p0 : 0 < p := by linarith
  have q0 : 0 < qe p := by linarith [qe_gt hp]
  intro w0 hw0
  refine ContDiffAt.contDiffWithinAt ?_
  have hw0' : pnorm p w0.2.1 w0.2.2 < w0.1 := hw0
  set δ := (w0.1 - pnorm p w0.2.1 w0.2.2) / 2 with hδ
  have δ0 : 0 < δ := by rw [hδ]; linarith
  set s : Set E3 := {w | δ < w.1 - pnorm p w.2.1 w.2.2} with hs
  have so : IsOpen s := isOpen_lt continuous_const (continuous_fst.sub (pnorm_cont p0))
  have w0s : w0 ∈ s := show δ < w0.1 - pnorm p w0.2.1 w0.2.2 by rw [hδ]; linarith
  have sint : s ⊆ int' p := fun w hw => by
    have h : δ < w.1 - pnorm p w.2.1 w.2.2 := hw
    show pnorm p w.2.1 w.2.2 < w.1
    linarith
  -- a globally smooth extension of `r ↦ r⁻³` from `[δ, ∞)`
  set ψ : ℝ → ℝ := fun r => Real.smoothTransition ((r - δ/2) / (δ/2)) * (r ^ 3)⁻¹ with hψ
  have ψc : ContDiff ℝ 3 ψ := by
    rw [contDiff_iff_contDiffAt]
    intro r
    rcases lt_or_ge r (δ/2) with h | h
    · refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds h] with x (hx : x < δ/2)
      simp only [hψ]
      rw [Real.smoothTransition.zero_of_nonpos, zero_mul]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    · have r0 : r ^ 3 ≠ 0 := pow_ne_zero 3 (by linarith : (0:ℝ) < r).ne'
      refine ContDiffAt.mul ?_ ((contDiffAt_id.pow 3).inv r0)
      have c : ContDiff ℝ 3 (fun r : ℝ => (r - δ/2) / (δ/2)) := by fun_prop
      exact (Real.smoothTransition.contDiff.comp c).contDiffAt
  have ψeq : ∀ r, δ ≤ r → ψ r = (r ^ 3)⁻¹ := by
    intro r h
    simp only [hψ]
    rw [Real.smoothTransition.one_of_one_le, one_mul]
    rw [one_le_div (by linarith)]; linarith
  let χ : ContDiffBump (0 : ℝ × ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  set f : ℝ × ℝ → ℝ := (ball (qe p)).indicator (fun _ => 1) with hf
  set g : E3 → ℝ × ℝ → ℝ := fun w v => χ v * ψ (w.1 - v.1 * w.2.1 - v.2 * w.2.2) with hg
  have fint : LocallyIntegrable f volume :=
    (locallyIntegrable_const (1:ℝ)).indicator (ball_closed q0).measurableSet
  have gc : ContDiffOn ℝ 3 (Function.uncurry g) (s ×ˢ univ) := by
    refine ContDiff.contDiffOn ?_
    have c1 : ContDiff ℝ 3 (fun a : E3 × (ℝ × ℝ) => χ a.2) := χ.contDiff.comp contDiff_snd
    have c2 : ContDiff ℝ 3 (fun a : E3 × (ℝ × ℝ) =>
        a.1.1 - a.2.1 * a.1.2.1 - a.2.2 * a.1.2.2) := by fun_prop
    exact c1.mul (ψc.comp c2)
  have gz : ∀ w : E3, ∀ v : ℝ × ℝ, w ∈ s → v ∉ Metric.closedBall (0 : ℝ × ℝ) 2 → g w v = 0 := by
    intro w v _ hv
    have : χ v = 0 := by
      refine χ.zero_of_le_dist ?_
      rw [Metric.mem_closedBall, not_le] at hv
      exact hv.le
    simp only [hg, this, zero_mul]
  have conv := contDiffOn_convolution_right_with_param (𝕜 := ℝ) (μ := (volume : Measure (ℝ × ℝ)))
    (n := 3) (ContinuousLinearMap.mul ℝ ℝ) (f := f) (g := g) so
    (isCompact_closedBall (0 : ℝ × ℝ) 2) gz fint gc
  have hVeq : ∀ w ∈ s, V p w
      = (MeasureTheory.convolution f (g w) (ContinuousLinearMap.mul ℝ ℝ) volume) 0 := by
    intro w hw
    rw [convolution_def, V, ← MeasureTheory.integral_indicator (ball_closed q0).measurableSet]
    congr 1; funext u
    by_cases hu : u ∈ ball (qe p)
    · have h1 : χ (0 - u) = 1 := by
        refine χ.one_of_mem_closedBall ?_
        have := ball_subset q0 hu
        rw [zero_sub, Metric.mem_closedBall, dist_zero_right, norm_neg, Prod.norm_def]
        exact max_le (abs_le.2 this.1) (abs_le.2 this.2)
      have h2 : δ ≤ w.1 + u.1 * w.2.1 + u.2 * w.2.2 := by
        have := lin_pos hp (t := w.1) (x := w.2.1) (y := w.2.2) hu
        have hw' : δ < w.1 - pnorm p w.2.1 w.2.2 := hw
        linarith
      have h3 : w.1 - (0 - u).1 * w.2.1 - (0 - u).2 * w.2.2
          = w.1 + u.1 * w.2.1 + u.2 * w.2.2 := by
        simp only [zero_sub, Prod.fst_neg, Prod.snd_neg]; ring
      rw [indicator_of_mem hu]
      simp only [hf, hg, indicator_of_mem hu, ContinuousLinearMap.mul_apply', one_mul, h1, h3,
        ψeq _ h2]
    · rw [indicator_of_notMem hu]
      simp [hf, indicator_of_notMem hu]
  have cV : ContDiffAt ℝ 3 (V p) w0 := by
    have c1 : ContDiffAt ℝ 3 (fun q : E3 × (ℝ × ℝ) =>
        (MeasureTheory.convolution f (g q.1) (ContinuousLinearMap.mul ℝ ℝ) volume) q.2) (w0, 0) :=
      conv.contDiffAt ((so.prod isOpen_univ).mem_nhds ⟨w0s, mem_univ _⟩)
    have c2 : ContDiffAt ℝ 3 (fun w : E3 => (w, (0 : ℝ × ℝ))) w0 :=
      contDiffAt_id.prodMk contDiffAt_const
    refine (c1.comp w0 c2).congr_of_eventuallyEq ?_
    filter_upwards [so.mem_nhds w0s] with w hw using hVeq w hw
  have V0 := V_pos hp hw0
  refine ((cV.div_const 3).log (by positivity)).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_int' p0).mem_nhds hw0] with w hw using U_eq hp hw

/-! ### The slice `x₂ = 0` and the one-dimensional integral -/

lemma V_slice {p : ℝ} (hp : 1 < p) {t x : ℝ} (hx : |x| < t) (hw : (t, x, 0) ∈ int' p) :
    V p (t, x, 0) = 4 * ∫ w in (0:ℝ)..1, fk p w / (w * (t + x) + (1 - w) * (t - x)) ^ 3 := by
  have q0 : 0 < qe p := by linarith [qe_gt hp]
  set k : ℝ → ℝ := fun v => ((t + v * x) ^ 3)⁻¹ with hk
  set r : ℝ → ℝ := fun v => (1 - |v| ^ qe p) ^ al p with hr
  have inner : ∀ v : ℝ, (∫ y : ℝ, (ball (qe p)).indicator
        (fun u : ℝ × ℝ => ((t + u.1 * x + u.2 * 0) ^ 3)⁻¹) (v, y))
      = (Icc (-1:ℝ) 1).indicator (fun v => 2 * r v * k v) v := by
    intro v
    by_cases hv : v ∈ Icc (-1:ℝ) 1
    · have av : |v| ≤ 1 := abs_le.2 hv
      have b0 : 0 ≤ 1 - |v| ^ qe p := by
        have := Real.rpow_le_one (abs_nonneg v) av q0.le
        linarith
      have r0 : 0 ≤ r v := Real.rpow_nonneg b0 _
      have al_inv : al p = (qe p)⁻¹ := eq_inv_of_mul_eq_one_left (al_mul_qe hp)
      have e : (fun y => (ball (qe p)).indicator
            (fun u : ℝ × ℝ => ((t + u.1 * x + u.2 * 0) ^ 3)⁻¹) (v, y))
          = (Icc (-(r v)) (r v)).indicator (fun _ => k v) := by
        funext y
        have iff : (v, y) ∈ ball (qe p) ↔ y ∈ Icc (-(r v)) (r v) := by
          show |v| ^ qe p + |y| ^ qe p ≤ 1 ↔ _
          rw [mem_Icc, ← abs_le, hr]
          simp only [al_inv]
          rw [Real.le_rpow_inv_iff_of_pos (abs_nonneg y) b0 q0]
          constructor <;> intro h <;> linarith
        by_cases hy : y ∈ Icc (-(r v)) (r v)
        · rw [indicator_of_mem (iff.2 hy), indicator_of_mem hy, hk]; simp
        · rw [indicator_of_notMem (mt iff.1 hy), indicator_of_notMem hy]
      rw [indicator_of_mem hv, e, MeasureTheory.integral_indicator_const _ measurableSet_Icc,
        Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
      ring
    · rw [indicator_of_notMem hv]
      have : (fun y => (ball (qe p)).indicator
            (fun u : ℝ × ℝ => ((t + u.1 * x + u.2 * 0) ^ 3)⁻¹) (v, y)) = fun _ => 0 := by
        funext y
        exact indicator_of_notMem (fun h => hv (ball_subset q0 h).1) _
      rw [this, MeasureTheory.integral_zero]
  have fub : V p (t, x, 0) = ∫ v in (-1:ℝ)..1, 2 * r v * k v := by
    have i := (integrable_ball hp hw).integrable_indicator (ball_closed q0).measurableSet
    rw [V, ← MeasureTheory.integral_indicator (ball_closed q0).measurableSet, Measure.volume_eq_prod,
      MeasureTheory.integral_prod _ i]
    simp only [inner]
    rw [MeasureTheory.integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  have sub := intervalIntegral.smul_integral_comp_mul_add (a := (0:ℝ)) (b := 1)
    (fun v => 2 * r v * k v) 2 (-1)
  rw [show (2:ℝ) * 0 + -1 = -1 by ring, show (2:ℝ) * 1 + -1 = 1 by ring] at sub
  rw [fub, ← sub, smul_eq_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  congr 1; funext w
  have e1 : r (2 * w + -1) = fk p w := by
    simp only [hr, fk]; rw [← sub_eq_add_neg]
  have e2 : t + (2 * w + -1) * x = w * (t + x) + (1 - w) * (t - x) := by ring
  rw [e1, hk]
  simp only [e2]
  ring

lemma mem_line {p s τ : ℝ} (hp : 1 < p) (h : τ < s) :
    (((1+s)/2 - τ/2, (1-s)/2 + τ/2, 0) : E3) ∈ int' p ∧
      |(1-s)/2 + τ/2| < (1+s)/2 - τ/2 := by
  have p0 : 0 < p := by linarith
  have ab : |(1-s)/2 + τ/2| < (1+s)/2 - τ/2 := abs_lt.2 ⟨by linarith, by linarith⟩
  refine ⟨?_, ab⟩
  show pnorm p _ 0 < _
  have : pnorm p ((1-s)/2 + τ/2) 0 = |(1-s)/2 + τ/2| := by
    unfold pnorm
    rw [abs_zero, Real.zero_rpow p0.ne', add_zero, ← Real.rpow_mul (abs_nonneg _),
      mul_one_div_cancel p0.ne', Real.rpow_one]
  rw [this]; exact ab

/-- Base point `((1+s)/2, (1-s)/2, 0)` and direction `(-1/2, 1/2, 0)`. -/
def w0 (s : ℝ) : E3 := ((1+s)/2, (1-s)/2, 0)
def h0 : E3 := (-1/2, 1/2, 0)

/-- Along the line, `U_p = log G_p(s - τ) + log (4/3)`. -/
lemma U_line {p s τ : ℝ} (hp : 1 < p) (h : τ < s) :
    U p (w0 s + τ • h0) = Real.log (G p (s - τ)) + Real.log (4/3) := by
  have e : w0 s + τ • h0 = ((1+s)/2 - τ/2, (1-s)/2 + τ/2, 0) := by
    simp only [w0, h0, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
    exact ⟨by ring, by ring, by ring⟩
  obtain ⟨m, a⟩ := mem_line hp h
  have s0 : 0 < s - τ := by linarith
  have hG : (∫ w in (0:ℝ)..1, fk p w / (w * ((1+s)/2 - τ/2 + ((1-s)/2 + τ/2))
        + (1 - w) * ((1+s)/2 - τ/2 - ((1-s)/2 + τ/2))) ^ 3) = G p (s - τ) := by
    unfold G mom
    congr 1; funext w
    simp only [pow_zero, mul_one, add_zero]
    congr 2; ring
  rw [e, U_eq hp m, V_slice hp a m, hG,
    show 4 * G p (s - τ) / 3 = G p (s - τ) * (4/3) by ring,
    Real.log_mul (G_pos hp s0).ne' (by norm_num)]

/-- The genuine directional derivatives of `U_p` at `w0 s` along `h0`. -/
lemma line_derivs {p s : ℝ} (hp : 1 < p) (hs : 0 < s) :
    iteratedDeriv 2 (fun τ : ℝ => U p (w0 s + τ • h0)) 0 = L2 p s ∧
    iteratedDeriv 3 (fun τ : ℝ => U p (w0 s + τ • h0)) 0 = -L3 p s := by
  set F : ℝ → ℝ := fun τ => U p (w0 s + τ • h0) with hF
  have near : ∀ᶠ τ in 𝓝 (0:ℝ), τ < s := Iio_mem_nhds hs
  have sub : ∀ τ : ℝ, HasDerivAt (fun τ : ℝ => s - τ) (-1) τ := fun τ => by
    simpa using (hasDerivAt_id τ).const_sub s
  have d1 : deriv F =ᶠ[𝓝 0] fun τ => -L1 p (s - τ) := by
    filter_upwards [near] with τ hτ
    have s0 : 0 < s - τ := by linarith
    have a := (((logG_derivs hp s0).1.comp τ (sub τ)).add_const (Real.log (4/3)))
    have b : HasDerivAt F (L1 p (s - τ) * -1) τ := by
      refine a.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hτ] with x hx using U_line hp hx
    rw [b.deriv]; ring
  have d2 : deriv (deriv F) =ᶠ[𝓝 0] fun τ => L2 p (s - τ) := by
    refine d1.deriv.trans ?_
    filter_upwards [near] with τ hτ
    have s0 : 0 < s - τ := by linarith
    have a := (((logG_derivs hp s0).2.1.comp τ (sub τ)).neg)
    have b : HasDerivAt (fun τ => -L1 p (s - τ)) (-(L2 p (s - τ) * -1)) τ := a
    rw [b.deriv]; ring
  have d3 : deriv (deriv (deriv F)) =ᶠ[𝓝 0] fun τ => -L3 p (s - τ) := by
    refine d2.deriv.trans ?_
    filter_upwards [near] with τ hτ
    have s0 : 0 < s - τ := by linarith
    have b : HasDerivAt (fun τ => L2 p (s - τ)) (L3 p (s - τ) * -1) τ :=
      (logG_derivs hp s0).2.2.comp τ (sub τ)
    rw [b.deriv]; ring
  constructor
  · rw [iteratedDeriv_succ, iteratedDeriv_one]
    simpa using d2.self_of_nhds
  · rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
    simpa using d3.self_of_nhds

/-- Directional derivatives are the Fréchet derivatives applied to `(h, …, h)`. -/
lemma iteratedDeriv_line {F : E3 → ℝ} {S : Set E3} (hS : IsOpen S) (hF : ContDiffOn ℝ 3 F S)
    {w h : E3} (hw : w ∈ S) {n : ℕ} (hn : n ≤ 3) :
    iteratedDeriv n (fun τ : ℝ => F (w + τ • h)) 0 = iteratedFDeriv ℝ n F w (fun _ => h) := by
  set g : ℝ →L[ℝ] E3 := ContinuousLinearMap.toSpanSingleton ℝ h with hg
  set F' : E3 → ℝ := fun v => F (w + v) with hF'
  set S' : Set E3 := (fun v => w + v) ⁻¹' S with hS'
  have S'o : IsOpen S' := hS.preimage (by fun_prop)
  have F'c : ContDiffOn ℝ 3 F' S' :=
    hF.comp (contDiff_const.add contDiff_id).contDiffOn (fun _ h => h)
  have S'' : IsOpen (g ⁻¹' S') := S'o.preimage g.continuous
  have m0 : g 0 ∈ S' := by
    show w + g 0 ∈ S
    simpa using hw
  have m0' : (0:ℝ) ∈ g ⁻¹' S' := m0
  have key := g.iteratedFDerivWithin_comp_right (i := n) (x := 0) F'c S'o.uniqueDiffOn
    S''.uniqueDiffOn m0 (by exact_mod_cast hn)
  rw [iteratedFDerivWithin_of_isOpen n S'' m0', iteratedFDerivWithin_of_isOpen n S'o m0] at key
  have e : (fun τ : ℝ => F (w + τ • h)) = F' ∘ g := by
    funext τ; simp [hF', hg]
  rw [e, iteratedDeriv_eq_iteratedFDeriv, key]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero]
  rw [hF', iteratedFDeriv_comp_add_left, add_zero]
  congr 1; funext i; simp [hg]

/-! ## Part C. Headline theorems -/

/-- The self-concordance inequality `D³F[h,h,h] ≤ 2 (D²F[h,h])^{3/2}` at every interior point. -/
def SelfConcordantIneq (K : Set E3) (F : E3 → ℝ) : Prop :=
  ∀ w ∈ interior K, ∀ h : E3,
    iteratedFDeriv ℝ 3 F w (fun _ => h) ≤ 2 * (iteratedFDeriv ℝ 2 F w (fun _ => h)) ^ (3/2 : ℝ)

lemma kappa_pos {p : ℝ} (hp : 1 < p) : 0 < kappa p := by
  unfold kappa
  split_ifs
  · exact div_pos (by linarith) (by linarith)
  · exact div_pos (by linarith) (by linarith)

/-- **Explicit violation.** For every `p ∈ (1,∞) \ {2}` there is an interior point `w` of the
cone and a direction `h` at which `κ(p) U_p` violates self-concordance strictly. -/
theorem chares_violation (p : ℝ) (hp : 1 < p) (h2 : p ≠ 2) :
    ∃ s : ℝ, 0 < s ∧ w0 s ∈ interior (cone p) ∧
      0 < iteratedFDeriv ℝ 2 (fun w => kappa p * U p w) (w0 s) (fun _ => h0) ∧
      2 * (iteratedFDeriv ℝ 2 (fun w => kappa p * U p w) (w0 s) (fun _ => h0)) ^ (3/2 : ℝ)
        < iteratedFDeriv ℝ 3 (fun w => kappa p * U p w) (w0 s) (fun _ => h0) := by
  have p0 : 0 < p := by linarith
  obtain ⟨s, s0, c2, c3, c4⟩ := core hp h2
  have k0 := kappa_pos hp
  have wi : w0 s ∈ int' p := by
    have := (mem_line (τ := 0) (s := s) hp s0).1
    simpa [w0] using this
  have cd : ContDiffOn ℝ 3 (fun w => kappa p * U p w) (int' p) :=
    contDiffOn_const.mul (contDiffOn_U hp)
  obtain ⟨l2, l3⟩ := line_derivs hp s0
  have e : ∀ n ≤ 3, iteratedFDeriv ℝ n (fun w => kappa p * U p w) (w0 s) (fun _ => h0)
      = kappa p * iteratedDeriv n (fun τ : ℝ => U p (w0 s + τ • h0)) 0 := by
    intro n hn
    rw [← iteratedDeriv_line (isOpen_int' p0) cd wi hn]
    exact iteratedDeriv_const_mul_field _ _
  have e2 := e 2 (by norm_num)
  have e3 := e 3 le_rfl
  rw [l2] at e2
  rw [l3] at e3
  refine ⟨s, s0, by rwa [interior_cone p0], ?_⟩
  rw [e2, e3]
  have x0 : 0 < kappa p * L2 p s := mul_pos k0 c2
  have y0 : 0 < kappa p * -L3 p s := mul_pos k0 (neg_pos.2 c3)
  refine ⟨x0, ?_⟩
  refine lt_of_pow_lt_pow_left₀ 2 y0.le ?_
  have pw : ((kappa p * L2 p s) ^ (3/2 : ℝ)) ^ 2 = (kappa p * L2 p s) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul x0.le, ← Real.rpow_natCast (kappa p * L2 p s) 3]
    norm_num
  rw [mul_pow 2, pw]
  have := mul_lt_mul_of_pos_left c4 (pow_pos k0 2)
  linear_combination this

/-- **Chares's conjecture is false** for every `p ∈ (1,∞) \ {2}`: `κ(p) U_p` does not satisfy
the self-concordance inequality on the 3-dimensional p-norm cone. -/
theorem chares_conjecture_false (p : ℝ) (hp : 1 < p) (h2 : p ≠ 2) :
    ¬ SelfConcordantIneq (cone p) (fun w => kappa p * U p w) := by
  intro H
  obtain ⟨s, _, hi, _, hv⟩ := chares_violation p hp h2
  exact absurd (H (w0 s) hi h0) (not_le.2 hv)

/-! ### Non-vacuity -/

example : (1:ℝ) < 3/2 ∧ (3/2:ℝ) ≠ 2 ∧ kappa (3/2) = 3/4 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  unfold kappa; rw [if_pos (by norm_num)]; norm_num
example : kappa 3 = 3/4 := by unfold kappa; rw [if_neg (by norm_num)]; norm_num
example : ¬ SelfConcordantIneq (cone (3/2)) (fun w => kappa (3/2) * U (3/2) w) :=
  chares_conjecture_false _ (by norm_num) (by norm_num)
example : ¬ SelfConcordantIneq (cone 3) (fun w => kappa 3 * U 3 w) :=
  chares_conjecture_false _ (by norm_num) (by norm_num)
/-- The cone has interior points and the slice has finite positive volume there. -/
example : w0 1 ∈ int' 3 ∧ 0 < (volume (dualSlice 3 (w0 1))).toReal := by
  have m : w0 1 ∈ int' 3 := by
    have := (mem_line (p := 3) (τ := 0) (s := 1) (by norm_num) one_pos).1
    simpa [w0] using this
  refine ⟨m, ?_⟩
  rw [volume_slice (by norm_num) m, ENNReal.toReal_ofReal]
  all_goals have := V_pos (p := 3) (by norm_num) m
  all_goals linarith

end Pirau

#print axioms Pirau.chares_conjecture_false
#print axioms Pirau.chares_violation
#print axioms Pirau.core
#print axioms Pirau.violation_small
#print axioms Pirau.violation_large
#print axioms Pirau.dk_pos
#print axioms Pirau.dk_neg
#print axioms Pirau.dualCone_eq
#print axioms Pirau.interior_cone
#print axioms Pirau.volume_slice
#print axioms Pirau.contDiffOn_U
#print axioms Pirau.U_homogeneous
