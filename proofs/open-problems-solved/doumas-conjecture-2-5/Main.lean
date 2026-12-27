import Mathlib

/-! Doumas, "On the minimum of independent collecting processes via the Stirling numbers of the
second kind" (arXiv 2202.03713), Conjecture 2.5: `a_p = π²/6 + p w_p − p² c_p²` is decreasing. -/

namespace CollectingConj
open MeasureTheory Real Set

/-- `c_p` of (2.11)/(2.17). -/
noncomputable def c (p : ℕ) : ℝ :=
  ∑ j ∈ Finset.range p, (-1)^j * (p-1).choose j * (log (1 + j) / (j+1))

/-- `w_p` of (2.20). -/
noncomputable def w (p : ℕ) : ℝ :=
  ∑ j ∈ Finset.range p, (-1)^j * (p-1).choose j * ((log (1 + j))^2 / (j+1))

/-- `a_p` of (2.24). -/
noncomputable def a (p : ℕ) : ℝ := π^2/6 + p * w p - (p:ℝ)^2 * (c p)^2

/-! ### Integrability -/

lemma abs_log_le (x : ℝ) (hx : 0 < x) : |log x| ≤ 4 * (x ^ (1/4 : ℝ) + x ^ (-(1/4) : ℝ)) := by
  have h1 := log_le_rpow_div hx.le (by norm_num : (0:ℝ) < 1/4)
  have h2 := log_le_rpow_div (inv_nonneg.mpr hx.le) (by norm_num : (0:ℝ) < 1/4)
  rw [log_inv, inv_rpow hx.le, ← rpow_neg hx.le] at h2
  have a := rpow_nonneg hx.le (1/4 : ℝ)
  have b := rpow_nonneg hx.le (-(1/4) : ℝ)
  rw [abs_le]; constructor <;> linarith

lemma integrable_log_pow (k : ℝ) (hk : 1 ≤ k) (m : ℕ) (hm : m ≤ 2) :
    IntegrableOn (fun x => (log x)^m * exp (-(k*x))) (Ioi 0) := by
  have h1 := GammaIntegral_convergent (show (0:ℝ) < 3/2 by norm_num)
  have h2 := GammaIntegral_convergent (show (0:ℝ) < 1/2 by norm_num)
  have h3 := GammaIntegral_convergent (show (0:ℝ) < 1 by norm_num)
  refine Integrable.mono' (((h1.add h2).const_mul 32).add h3) ?_ ?_
  · exact (by fun_prop : Measurable fun x : ℝ => (log x)^m * exp (-(k*x))).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun x (hx : 0 < x) => ?_)
    have hexp : exp (-(k*x)) ≤ exp (-x) := exp_le_exp.mpr (by nlinarith)
    have hsq : (log x)^2 ≤ 32 * (x ^ (1/2 : ℝ) + x ^ (-(1/2) : ℝ)) := by
      have h := abs_log_le x hx
      have e1 : (x ^ (1/4 : ℝ))^2 = x ^ (1/2 : ℝ) := by
        rw [← rpow_natCast, ← rpow_mul hx.le]; norm_num
      have e2 : (x ^ (-(1/4) : ℝ))^2 = x ^ (-(1/2) : ℝ) := by
        rw [← rpow_natCast, ← rpow_mul hx.le]; norm_num
      have := pow_le_pow_left₀ (abs_nonneg _) h 2
      rw [sq_abs] at this
      nlinarith [sq_nonneg (x ^ (1/4 : ℝ) - x ^ (-(1/4) : ℝ))]
    have hb : |log x|^m ≤ 32 * (x ^ (1/2 : ℝ) + x ^ (-(1/2) : ℝ)) + 1 := by
      have hL : |log x|^m ≤ (log x)^2 + 1 := by
        rw [← sq_abs (log x)]
        interval_cases m
        · nlinarith [sq_nonneg (|log x|)]
        · nlinarith [sq_nonneg (|log x| - 1)]
        · linarith
      linarith
    rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_of_nonneg (exp_pos _).le]
    refine (mul_le_mul hb hexp (exp_pos _).le (by positivity)).trans (le_of_eq ?_)
    simp only [Pi.add_apply]
    norm_num
    ring

/-! ### The quantile function of `ln max` -/

noncomputable def g (p : ℕ) (u : ℝ) : ℝ := log (-log (1 - u ^ ((p:ℝ)⁻¹)))

noncomputable def phi (p : ℕ) (x : ℝ) : ℝ := (1 - exp (-x))^p

lemma base_mem (x : ℝ) (hx : 0 < x) : 1 - exp (-x) ∈ Ioo (0:ℝ) 1 := by
  have h1 : exp (-x) < 1 := exp_lt_one_iff.mpr (by linarith)
  have h2 := exp_pos (-x)
  constructor <;> linarith

lemma g_phi (p : ℕ) (hp : p ≠ 0) (x : ℝ) (hx : 0 < x) : g p (phi p x) = log x := by
  unfold g phi
  rw [pow_rpow_inv_natCast (base_mem x hx).1.le hp, sub_sub_cancel, log_exp, neg_neg]

lemma root_mem (p : ℕ) (hp : p ≠ 0) (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) :
    u ^ ((p:ℝ)⁻¹) ∈ Ioo (0:ℝ) 1 :=
  ⟨rpow_pos_of_pos hu.1 _, rpow_lt_one hu.1.le hu.2 (by
    have : (0:ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
    positivity)⟩

lemma image_phi (p : ℕ) (hp : p ≠ 0) : phi p '' Ioi 0 = Ioo 0 1 := by
  ext u; constructor
  · rintro ⟨x, hx, rfl⟩
    have h := base_mem x hx
    exact ⟨pow_pos h.1 _, pow_lt_one₀ h.1.le h.2 hp⟩
  · intro hu
    have hs := root_mem p hp u hu
    refine ⟨-log (1 - u ^ ((p:ℝ)⁻¹)), ?_, ?_⟩
    · exact neg_pos.mpr (log_neg (by linarith [hs.2]) (by linarith [hs.1]))
    · unfold phi
      rw [neg_neg, exp_log (by linarith [hs.2]), sub_sub_cancel, rpow_inv_natCast_pow hu.1.le hp]

lemma deriv_phi (p : ℕ) (x : ℝ) :
    HasDerivAt (phi p) (p * (1 - exp (-x))^(p-1) * exp (-x)) x := by
  have h : HasDerivAt (fun x => 1 - exp (-x)) (exp (-x)) x := by
    have := ((hasDerivAt_neg x).exp).const_sub 1
    simpa using this
  exact h.pow p

lemma inj_phi (p : ℕ) (hp : p ≠ 0) : InjOn (phi p) (Ioi 0) := by
  intro x hx y hy h
  have := congrArg (g p) h
  rw [g_phi p hp x hx, g_phi p hp y hy] at this
  exact log_injOn_pos hx hy this

lemma weight (p : ℕ) (x : ℝ) : (p:ℝ) * (1 - exp (-x))^(p-1) * exp (-x)
    = ∑ j ∈ Finset.range p, (-1)^j * (p-1).choose j * p * exp (-((j+1) * x)) := by
  rcases Nat.eq_zero_or_pos p with h | h
  · simp [h]
  have e : (1 - exp (-x))^(p-1)
      = ∑ j ∈ Finset.range p, (-1)^j * (p-1).choose j * exp (-x)^j := by
    have := add_pow (-exp (-x)) 1 (p-1)
    rw [show p - 1 + 1 = p by omega] at this
    rw [show 1 - exp (-x) = -exp (-x) + 1 by ring, this]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [neg_pow, one_pow]; ring
  rw [e, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : exp (-((j+1) * x)) = exp (-x)^j * exp (-x) := by
    rw [← pow_succ, ← exp_nat_mul]; congr 1; push_cast; ring
  rw [this]; ring

noncomputable def J (m : ℕ) : ℝ := ∫ t in Ioi (0:ℝ), (log t)^m * exp (-t)

lemma int_J (m : ℕ) (hm : m ≤ 2) : IntegrableOn (fun t => (log t)^m * exp (-t)) (Ioi 0) := by
  simpa using integrable_log_pow 1 le_rfl m hm

lemma J0 : J 0 = 1 := by
  simp only [J, pow_zero, one_mul]; exact integral_exp_neg_Ioi_zero

lemma scaled (k : ℝ) (hk : 0 < k) (m : ℕ) :
    ∫ x in Ioi (0:ℝ), (log x)^m * exp (-(k*x))
      = k⁻¹ * ∫ t in Ioi (0:ℝ), (log t - log k)^m * exp (-t) := by
  have h := integral_comp_mul_left_Ioi (fun t => (log t - log k)^m * exp (-t)) 0 hk
  rw [mul_zero, smul_eq_mul] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => ?_
  rw [log_mul hk.ne' hx.ne', add_sub_cancel_left]

lemma moment (p : ℕ) (hp : p ≠ 0) (m : ℕ) (hm : m ≤ 2) :
    IntegrableOn (fun u => (g p u)^m) (Ioo 0 1) ∧
    ∫ u in Ioo (0:ℝ) 1, (g p u)^m
      = ∑ j ∈ Finset.range p, (-1)^j * (p-1).choose j * p *
          ((j+1 : ℝ)⁻¹ * ∫ t in Ioi (0:ℝ), (log t - log (j+1))^m * exp (-t)) := by
  have hint : ∀ j ∈ Finset.range p, IntegrableOn
      (fun x => (-1)^j * (p-1).choose j * p * ((log x)^m * exp (-((j+1) * x)))) (Ioi 0) :=
    fun j _ => (integrable_log_pow (j+1) (by norm_cast; omega) m hm).const_mul _
  have hfun : EqOn (fun x => |(p:ℝ) * (1 - exp (-x))^(p-1) * exp (-x)| • (g p (phi p x))^m)
      (fun x => ∑ j ∈ Finset.range p,
        (-1)^j * (p-1).choose j * p * ((log x)^m * exp (-((j+1) * x)))) (Ioi 0) := by
    intro x hx
    have hb := base_mem x hx
    simp only [smul_eq_mul]
    rw [g_phi p hp x hx, abs_of_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (pow_nonneg hb.1.le _)) (exp_pos _).le), weight, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hderiv : ∀ x ∈ Ioi (0:ℝ), HasDerivWithinAt (phi p)
      (p * (1 - exp (-x))^(p-1) * exp (-x)) (Ioi 0) x :=
    fun x _ => (deriv_phi p x).hasDerivWithinAt
  constructor
  · rw [← image_phi p hp, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      hderiv (inj_phi p hp)]
    refine (integrableOn_congr_fun hfun measurableSet_Ioi).mpr ?_
    exact integrable_finsetSum _ hint
  · rw [← image_phi p hp, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      hderiv (inj_phi p hp), setIntegral_congr_fun measurableSet_Ioi hfun,
      integral_finsetSum _ hint]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, scaled (j+1) (by positivity)]

lemma coeff_sum (p : ℕ) (hp : p ≠ 0) :
    ∑ j ∈ Finset.range p, (-1)^j * (p-1).choose j * p * (j+1 : ℝ)⁻¹ = 1 := by
  have h := (moment p hp 0 (by norm_num)).2
  simp only [pow_zero, one_mul] at h
  rw [integral_const, show (∫ t in Ioi (0:ℝ), exp (-t)) = 1 from integral_exp_neg_Ioi_zero] at h
  simp only [MeasurableSet.univ, measureReal_restrict_apply, univ_inter, Real.volume_real_Ioo,
    sub_zero, smul_eq_mul, mul_one] at h
  rw [← h]; norm_num

lemma m1 (p : ℕ) (hp : p ≠ 0) : ∫ u in Ioo (0:ℝ) 1, g p u = J 1 - p * c p := by
  have h := (moment p hp 1 (by norm_num)).2
  simp only [pow_one] at h
  have e : ∀ L : ℝ, ∫ t in Ioi (0:ℝ), (log t - L) * exp (-t) = J 1 - L := by
    intro L
    have : (fun t => (log t - L) * exp (-t))
        = fun t => (log t)^1 * exp (-t) - L * ((log t)^0 * exp (-t)) := by
      funext t; ring
    rw [this, integral_sub (int_J 1 (by norm_num)) ((int_J 0 (by norm_num)).const_mul L),
      integral_const_mul, ← J, ← J, J0, mul_one]
  rw [h]
  simp_rw [e]
  conv_rhs => rw [← mul_one (J 1), ← coeff_sum p hp]
  rw [c, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [add_comm (1:ℝ) j]; ring

lemma m2 (p : ℕ) (hp : p ≠ 0) :
    ∫ u in Ioo (0:ℝ) 1, (g p u)^2 = J 2 - 2 * J 1 * (p * c p) + p * w p := by
  have h := (moment p hp 2 le_rfl).2
  have e : ∀ L : ℝ, ∫ t in Ioi (0:ℝ), (log t - L)^2 * exp (-t) = J 2 - 2 * L * J 1 + L^2 := by
    intro L
    have : (fun t => (log t - L)^2 * exp (-t))
        = fun t => ((log t)^2 * exp (-t) - (2*L) * ((log t)^1 * exp (-t)))
          + L^2 * ((log t)^0 * exp (-t)) := by
      funext t; ring
    have i2 := int_J 2 le_rfl
    have i1 := (int_J 1 (by norm_num)).const_mul (2*L)
    have i0 := (int_J 0 (by norm_num)).const_mul (L^2)
    have i21 : IntegrableOn (fun t => (log t)^2 * exp (-t) - (2*L) * ((log t)^1 * exp (-t))) (Ioi 0) :=
      i2.sub i1
    rw [this, integral_add i21 i0, integral_sub i2 i1, integral_const_mul, integral_const_mul,
      ← J, ← J, ← J, J0, mul_one]
  rw [h]
  simp_rw [e]
  conv_rhs => rw [← mul_one (J 2), ← coeff_sum p hp]
  rw [c, w]
  simp only [Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [add_comm (1:ℝ) j]; ring

/-! ### Dispersive order -/

noncomputable def A (s : ℝ) : ℝ := -log (1 - s) / s
noncomputable def B (s : ℝ) : ℝ := (1 - s) / (-log s)

lemma dA (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) :
    HasDerivAt A (((1-s)⁻¹ * s - (-log (1-s)) * 1) / s^2) s := by
  have h1 : (1:ℝ) - s ≠ 0 := by linarith [hs.2]
  have h := (((hasDerivAt_id s).const_sub 1).log h1).neg
  have e : -(-1 / (1 - id s)) = (1-s)⁻¹ := by simp [id]; ring
  rw [e] at h
  exact h.div (hasDerivAt_id s) hs.1.ne'

lemma monoA : MonotoneOn A (Ioo 0 1) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo 0 1)
    (fun s hs => (dA s hs).continuousAt.continuousWithinAt)
    (fun s hs => (dA s (by simpa using hs)).hasDerivWithinAt) (fun s hs => ?_)
  rw [interior_Ioo] at hs
  have h1 : (0:ℝ) < 1 - s := by linarith [hs.2]
  refine div_nonneg ?_ (sq_nonneg _)
  have := one_sub_inv_le_log_of_pos h1
  have e : (1-s)⁻¹ * s = (1-s)⁻¹ - 1 := by field_simp; ring
  rw [e]; linarith

lemma dB (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) :
    HasDerivAt B (((-1) * (-log s) - (1-s) * (-s⁻¹)) / (-log s)^2) s := by
  have hl : -log s ≠ 0 := (neg_pos.mpr (log_neg hs.1 hs.2)).ne'
  exact ((hasDerivAt_id s).const_sub 1).div (hasDerivAt_log hs.1.ne').neg hl

lemma monoB : MonotoneOn B (Ioo 0 1) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo 0 1)
    (fun s hs => (dB s hs).continuousAt.continuousWithinAt)
    (fun s hs => (dB s (by simpa using hs)).hasDerivWithinAt) (fun s hs => ?_)
  rw [interior_Ioo] at hs
  refine div_nonneg ?_ (sq_nonneg _)
  have := one_sub_inv_le_log_of_pos hs.1
  have e : (1-s) * (-s⁻¹) = 1 - s⁻¹ := by
    have := hs.1.ne'
    field_simp; ring
  rw [e]; linarith

lemma pos_A (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) : 0 < A s :=
  div_pos (neg_pos.mpr (log_neg (by linarith [hs.2]) (by linarith [hs.1]))) hs.1

lemma pos_B (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) : 0 < B s :=
  div_pos (by linarith [hs.2]) (neg_pos.mpr (log_neg hs.1 hs.2))

/-- derivative of the quantile function -/
noncomputable def g' (p : ℕ) (u : ℝ) : ℝ :=
  (u * (-log u) * (A (u ^ ((p:ℝ)⁻¹)) * B (u ^ ((p:ℝ)⁻¹))))⁻¹

lemma dg (p : ℕ) (hp : p ≠ 0) (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) : HasDerivAt (g p) (g' p u) u := by
  have hs := root_mem p hp u hu
  have h1 : (0:ℝ) < 1 - u ^ ((p:ℝ)⁻¹) := by linarith [hs.2]
  have h2 : 0 < -log (1 - u ^ ((p:ℝ)⁻¹)) := neg_pos.mpr (log_neg h1 (by linarith [hs.1]))
  have hr : HasDerivAt (fun u : ℝ => u ^ ((p:ℝ)⁻¹)) ((p:ℝ)⁻¹ * u ^ ((p:ℝ)⁻¹ - 1)) u :=
    hasDerivAt_rpow_const (Or.inl hu.1.ne')
  have h := (((hr.const_sub 1).log h1.ne').neg).log h2.ne'
  have e : -(-((p:ℝ)⁻¹ * u ^ ((p:ℝ)⁻¹ - 1)) / (1 - u ^ ((p:ℝ)⁻¹))) / -log (1 - u ^ ((p:ℝ)⁻¹))
      = g' p u := by
    have hlog : log (u ^ ((p:ℝ)⁻¹)) = (p:ℝ)⁻¹ * log u := log_rpow hu.1 _
    have hp' : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp
    have hu0 := hu.1.ne'
    have hlu : log u ≠ 0 := (log_neg hu.1 hu.2).ne
    have hl1 : log (1 - u ^ ((p:ℝ)⁻¹)) ≠ 0 := by
      intro h0; rw [h0, neg_zero] at h2; exact lt_irrefl _ h2
    unfold g' A B
    rw [rpow_sub_one hu0, hlog]
    have hs0 := hs.1.ne'
    have h10 := h1.ne'
    field_simp
  exact h.congr_deriv e

lemma g'_lt (p : ℕ) (hp : p ≠ 0) (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) : g' (p+1) u < g' p u := by
  have hs := root_mem p hp u hu
  have ht := root_mem (p+1) p.succ_ne_zero u hu
  have hlt : u ^ ((p:ℝ)⁻¹) < u ^ (((p+1 : ℕ):ℝ)⁻¹) := by
    refine rpow_lt_rpow_of_exponent_gt hu.1 hu.2 ?_
    have : (0:ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
    push_cast
    exact inv_strictAnti₀ this (by linarith)
  have hul : 0 < u * (-log u) := mul_pos hu.1 (neg_pos.mpr (log_neg hu.1 hu.2))
  have hB : B (u ^ ((p:ℝ)⁻¹)) < B (u ^ (((p+1 : ℕ):ℝ)⁻¹)) := by
    have : StrictMonoOn B (Ioo 0 1) := by
      refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioo 0 1)
        (fun s hs => (dB s hs).continuousAt.continuousWithinAt)
        (fun s hs => (dB s (by simpa using hs)).hasDerivWithinAt) (fun s hs => ?_)
      rw [interior_Ioo] at hs
      have hl : 0 < -log s := neg_pos.mpr (log_neg hs.1 hs.2)
      refine div_pos ?_ (pow_pos hl 2)
      have hne : s⁻¹ ≠ 1 := by
        rw [Ne, inv_eq_one]; exact hs.2.ne
      have := log_lt_sub_one_of_pos (inv_pos.mpr hs.1) hne
      rw [log_inv] at this
      have e : (1-s) * (-s⁻¹) = 1 - s⁻¹ := by
        have := hs.1.ne'
        field_simp; ring
      rw [e]; linarith
    exact this hs ht hlt
  have hA := monoA hs ht hlt.le
  have hprod := mul_lt_mul' hA hB (pos_B _ hs).le (pos_A _ ht)
  unfold g'
  exact inv_strictAnti₀ (mul_pos hul (mul_pos (pos_A _ hs) (pos_B _ hs)))
    (mul_lt_mul_of_pos_left hprod hul)

lemma spread (p : ℕ) (hp : p ≠ 0) (u v : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1)
    (h : u ≠ v) : (g (p+1) u - g (p+1) v)^2 < (g p u - g p v)^2 := by
  wlog huv : u < v generalizing u v
  · have := this v u hv hu h.symm (lt_of_le_of_ne (not_lt.mp huv) h.symm)
    rw [← neg_sq, neg_sub]
    conv_rhs => rw [← neg_sq, neg_sub]
    exact this
  have mono1 : StrictMonoOn (g (p+1)) (Ioo 0 1) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioo 0 1)
      (fun s hs => (dg _ p.succ_ne_zero s hs).continuousAt.continuousWithinAt)
      (fun s hs => (dg _ p.succ_ne_zero s (by simpa using hs)).hasDerivWithinAt) (fun s hs => ?_)
    rw [interior_Ioo] at hs
    have ht := root_mem (p+1) p.succ_ne_zero s hs
    exact inv_pos.mpr (mul_pos (mul_pos hs.1 (neg_pos.mpr (log_neg hs.1 hs.2)))
      (mul_pos (pos_A _ ht) (pos_B _ ht)))
  have mono2 : StrictMonoOn (fun s => g p s - g (p+1) s) (Ioo 0 1) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioo 0 1)
      (fun s hs => ((dg _ hp s hs).sub (dg _ p.succ_ne_zero s hs)).continuousAt.continuousWithinAt)
      (fun s hs => ((dg _ hp s (by simpa using hs)).sub
        (dg _ p.succ_ne_zero s (by simpa using hs))).hasDerivWithinAt) (fun s hs => ?_)
    rw [interior_Ioo] at hs
    exact sub_pos.mpr (g'_lt p hp s hs)
  have h1 := mono1 hu hv huv
  have h2 := mono2 hu hv huv
  simp only at h2
  nlinarith

/-- **Conjecture 2.5**: the sequence is (strictly) decreasing. -/
theorem a_strictAnti (p : ℕ) (hp : 1 ≤ p) : a (p+1) < a p := by
  have hp0 : p ≠ 0 := by omega
  set μ : Measure ℝ := volume.restrict (Ioo (0:ℝ) 1) with hμ
  have : IsProbabilityMeasure μ := ⟨by rw [hμ, Measure.restrict_apply_univ]; simp⟩
  have mem : ∀ᵐ u ∂μ, u ∈ Ioo (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  have hi : ∀ q : ℕ, q ≠ 0 → Integrable (g q) μ ∧ Integrable (fun u => (g q u)^2) μ := by
    intro q hq
    refine ⟨?_, (moment q hq 2 le_rfl).1⟩
    have h1 : Integrable (fun u => (g q u)^1) μ := (moment q hq 1 (by norm_num)).1
    simpa only [pow_one] using h1
  -- variance as a double integral
  have dbl : ∀ q : ℕ, q ≠ 0 →
      Integrable (fun z : ℝ × ℝ => (g q z.1 - g q z.2)^2) (μ.prod μ) ∧
      ∫ z, (g q z.1 - g q z.2)^2 ∂(μ.prod μ)
        = 2 * ((∫ u, (g q u)^2 ∂μ) - (∫ u, g q u ∂μ)^2) := by
    intro q hq
    obtain ⟨h1, h2⟩ := hi q hq
    have i1 : Integrable (fun z : ℝ × ℝ => (g q z.1)^2) (μ.prod μ) := h2.comp_fst μ
    have i2 : Integrable (fun z : ℝ × ℝ => (g q z.2)^2) (μ.prod μ) := h2.comp_snd μ
    have i3 : Integrable (fun z : ℝ × ℝ => 2 * (g q z.1 * g q z.2)) (μ.prod μ) :=
      (h1.mul_prod h1).const_mul 2
    have i4 : Integrable (fun z : ℝ × ℝ => (g q z.1)^2 - 2 * (g q z.1 * g q z.2)) (μ.prod μ) :=
      i1.sub i3
    have e : (fun z : ℝ × ℝ => (g q z.1 - g q z.2)^2)
        = fun z => ((g q z.1)^2 - 2 * (g q z.1 * g q z.2)) + (g q z.2)^2 := by
      funext z; ring
    refine ⟨by rw [e]; exact i4.add i2, ?_⟩
    rw [e, integral_add i4 i2, integral_sub i1 i3, integral_const_mul,
      integral_prod_mul (g q) (g q),
      integral_fun_fst (fun u => (g q u)^2), integral_fun_snd (fun u => (g q u)^2)]
    simp only [probReal_univ, one_smul]
    ring
  have avar : ∀ q : ℕ, q ≠ 0 →
      a q = π^2/6 - (J 2 - (J 1)^2) + ((∫ u, (g q u)^2 ∂μ) - (∫ u, g q u ∂μ)^2) := by
    intro q hq
    rw [hμ, m1 q hq, m2 q hq, a]; ring
  have p1 : p + 1 ≠ 0 := p.succ_ne_zero
  obtain ⟨j1, e1⟩ := dbl p hp0
  obtain ⟨j2, e2⟩ := dbl (p+1) p1
  have hpos : 0 < ∫ z, ((g p z.1 - g p z.2)^2 - (g (p+1) z.1 - g (p+1) z.2)^2) ∂(μ.prod μ) := by
    have hmem : ∀ᵐ z ∂(μ.prod μ), z.1 ∈ Ioo (0:ℝ) 1 ∧ z.2 ∈ Ioo (0:ℝ) 1 := by
      rw [hμ, Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with z hz
      exact hz
    have hne : ∀ᵐ z ∂(μ.prod μ), z.1 ≠ z.2 := by
      have hm : MeasurableSet {z : ℝ × ℝ | z.1 ≠ z.2} :=
        (measurableSet_eq_fun measurable_fst measurable_snd).compl
      refine (Measure.ae_prod_iff_ae_ae hm).mpr (Filter.Eventually.of_forall fun x => ?_)
      exact (Measure.ae_ne μ x).mono fun y hy => hy.symm
    have hstrict : ∀ᵐ z ∂(μ.prod μ),
        0 < (g p z.1 - g p z.2)^2 - (g (p+1) z.1 - g (p+1) z.2)^2 := by
      filter_upwards [hmem, hne] with z hz hz'
      exact sub_pos.mpr (spread p hp0 _ _ hz.1 hz.2 hz')
    have hsub : Integrable (fun z : ℝ × ℝ =>
        (g p z.1 - g p z.2)^2 - (g (p+1) z.1 - g (p+1) z.2)^2) (μ.prod μ) := j1.sub j2
    rw [integral_pos_iff_support_of_nonneg_ae (hstrict.mono fun z hz => hz.le) hsub]
    have hfull : Function.support (fun z : ℝ × ℝ =>
        (g p z.1 - g p z.2)^2 - (g (p+1) z.1 - g (p+1) z.2)^2) =ᵐ[μ.prod μ] univ := by
      refine Filter.eventuallyEq_univ.mpr (hstrict.mono fun z hz => ?_)
      exact hz.ne'
    rw [measure_congr hfull, measure_univ]
    exact one_pos
  rw [integral_sub j1 j2, e1, e2] at hpos
  rw [avar p hp0, avar (p+1) p1]
  linarith

/-- Sanity check of the definitions: `a 1 = π²/6`, `a 2 = π²/6 − 2 (log 2)²` (both as in the paper). -/
example : a 1 = π^2/6 ∧ a 2 = π^2/6 - 2 * (log 2)^2 := by
  constructor
  · simp [a, c, w]
  · simp [a, c, w, Finset.sum_range_succ]; norm_num; ring

end CollectingConj

#print axioms CollectingConj.a_strictAnti
