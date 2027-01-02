import Hotelling

/-!
# Verification lemmas for the explicit price equilibria (RESULT.md §3.3: Lemmas D, G, T2)

The game and the basic lemmas come from `Hotelling.lean`.
-/

open MeasureTheory Set intervalIntegral
open scoped Topology

noncomputable section

namespace Hotelling

/-! ## The two ODE pieces -/

/-- `∫_{w₀}^{w₁} e^{-σ s} / s² ds`. -/
def H (σ w0 w1 : ℝ) : ℝ := ∫ s in w0..w1, Real.exp (-σ * s) / s ^ 2

/-- Lower piece: `S' = S/(2x) - E/(x (t+z)²)`, `S a = 1`. -/
def Llow (x E z a t : ℝ) : ℝ :=
  Real.exp (t / (2 * x)) *
    (Real.exp (-a / (2 * x)) - E / x * ∫ u in a..t, Real.exp (-u / (2 * x)) / (u + z) ^ 2)

/-- Upper piece: `F' = E/(x (t-z)²) - F/(2x)`, `F d = F0`. -/
def Fup (x E z d F0 t : ℝ) : ℝ :=
  Real.exp (-t / (2 * x)) *
    (F0 * Real.exp (d / (2 * x)) + E / x * ∫ u in d..t, Real.exp (u / (2 * x)) / (u - z) ^ 2)

lemma Llow_eq_integral (x E z a t : ℝ) :
    Llow x E z a t = Real.exp ((t - a) / (2 * x))
      - E / x * ∫ u in a..t, Real.exp ((t - u) / (2 * x)) / (u + z) ^ 2 := by
  have h : ∀ u, Real.exp ((t - u) / (2 * x)) / (u + z) ^ 2
      = Real.exp (t / (2 * x)) * (Real.exp (-u / (2 * x)) / (u + z) ^ 2) := by
    intro u
    rw [← mul_div_assoc, ← Real.exp_add]; congr 2; ring
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul, Llow, mul_sub, ← Real.exp_add]
  have : t / (2 * x) + -a / (2 * x) = (t - a) / (2 * x) := by ring
  rw [this]; ring

/-- The integral of the lower piece in terms of `H 1`. -/
lemma integral_low_H {x : ℝ} (hx : x ≠ 0) (z a t : ℝ) :
    (∫ u in a..t, Real.exp (-u / (2 * x)) / (u + z) ^ 2)
      = Real.exp (z / (2 * x)) / (2 * x) * H 1 ((a + z) / (2 * x)) ((t + z) / (2 * x)) := by
  set k := 1 / (2 * x) with hk
  have hk0 : k ≠ 0 := by rw [hk]; positivity
  have h := intervalIntegral.mul_integral_comp_mul_add (a := a) (b := t)
    (f := fun s => Real.exp (-1 * s) / s ^ 2) (c := k) (d := k * z)
  have e1 : k * a + k * z = (a + z) / (2 * x) := by rw [hk]; ring
  have e2 : k * t + k * z = (t + z) / (2 * x) := by rw [hk]; ring
  rw [e1, e2] at h
  unfold H
  rw [← h]
  have e3 : ∀ u, Real.exp (-1 * (k * u + k * z)) / (k * u + k * z) ^ 2
      = (Real.exp (-(z / (2 * x))) / k ^ 2) * (Real.exp (-u / (2 * x)) / (u + z) ^ 2) := by
    intro u
    have : -1 * (k * u + k * z) = -(z / (2 * x)) + -u / (2 * x) := by rw [hk]; ring
    rw [this, Real.exp_add, ← mul_add, mul_pow, div_mul_div_comm]
  simp_rw [e3]
  rw [intervalIntegral.integral_const_mul, Real.exp_neg]
  have e4 : (1 : ℝ) / (2 * x) = k := hk.symm
  have e5 : Real.exp (z / (2 * x)) / (2 * x) = Real.exp (z / (2 * x)) * k := by rw [hk]; ring
  rw [e5]
  have := Real.exp_ne_zero (z / (2 * x))
  field_simp

/-- The integral of the upper piece in terms of `H (-1)`. -/
lemma integral_up_H {x : ℝ} (hx : x ≠ 0) (z d t : ℝ) :
    (∫ u in d..t, Real.exp (u / (2 * x)) / (u - z) ^ 2)
      = Real.exp (z / (2 * x)) / (2 * x) * H (-1) ((d - z) / (2 * x)) ((t - z) / (2 * x)) := by
  set k := 1 / (2 * x) with hk
  have hk0 : k ≠ 0 := by rw [hk]; positivity
  have h := intervalIntegral.mul_integral_comp_mul_add (a := d) (b := t)
    (f := fun s => Real.exp (-(-1) * s) / s ^ 2) (c := k) (d := -(k * z))
  have e1 : k * d + -(k * z) = (d - z) / (2 * x) := by rw [hk]; ring
  have e2 : k * t + -(k * z) = (t - z) / (2 * x) := by rw [hk]; ring
  rw [e1, e2] at h
  unfold H
  rw [← h]
  have e3 : ∀ u, Real.exp (-(-1) * (k * u + -(k * z))) / (k * u + -(k * z)) ^ 2
      = (Real.exp (-(z / (2 * x))) / k ^ 2) * (Real.exp (u / (2 * x)) / (u - z) ^ 2) := by
    intro u
    have : -(-1) * (k * u + -(k * z)) = -(z / (2 * x)) + u / (2 * x) := by rw [hk]; ring
    have e : k * u + -(k * z) = k * (u - z) := by ring
    rw [this, Real.exp_add, e, mul_pow, div_mul_div_comm]
  simp_rw [e3]
  rw [intervalIntegral.integral_const_mul, Real.exp_neg]
  have e5 : Real.exp (z / (2 * x)) / (2 * x) = Real.exp (z / (2 * x)) * k := by rw [hk]; ring
  rw [e5]
  have := Real.exp_ne_zero (z / (2 * x))
  field_simp

@[simp] lemma Llow_self (x E z a : ℝ) : Llow x E z a a = 1 := by
  rw [Llow, intervalIntegral.integral_same, mul_zero, sub_zero, ← Real.exp_add]
  have : a / (2 * x) + -a / (2 * x) = 0 := by ring
  rw [this, Real.exp_zero]

@[simp] lemma Fup_self (x E z d F0 : ℝ) : Fup x E z d F0 d = F0 := by
  rw [Fup, intervalIntegral.integral_same, mul_zero, add_zero, mul_left_comm, ← Real.exp_add]
  have : -d / (2 * x) + d / (2 * x) = 0 := by ring
  rw [this, Real.exp_zero, mul_one]

lemma hasDerivAt_primitive {g : ℝ → ℝ} {S : Set ℝ} (hS : IsOpen S) (hSc : Convex ℝ S)
    (hg : ContinuousOn g S) (hm : Measurable g) {a t : ℝ} (ha : a ∈ S) (ht : t ∈ S) :
    HasDerivAt (fun t => ∫ u in a..t, g u) (g t) t := by
  have hsub : uIcc a t ⊆ S := hSc.ordConnected.uIcc_subset ha ht
  exact intervalIntegral.integral_hasDerivAt_right ((hg.mono hsub).intervalIntegrable)
    hm.stronglyMeasurable.stronglyMeasurableAtFilter (hg.continuousAt (hS.mem_nhds ht))

lemma hasDerivAt_Llow {x E z a t : ℝ} (ha : 0 < a + z) (ht : 0 < t + z) :
    HasDerivAt (Llow x E z a) (Llow x E z a t / (2 * x) - E / (x * (t + z) ^ 2)) t := by
  have hg : ContinuousOn (fun u => Real.exp (-u / (2 * x)) / (u + z) ^ 2) (Ioi (-z)) := by
    have c1 : Continuous fun u : ℝ => Real.exp (-u / (2 * x)) := by fun_prop
    have c2 : Continuous fun u : ℝ => (u + z) ^ 2 := by fun_prop
    refine c1.continuousOn.div c2.continuousOn fun u hu => ?_
    have : -z < u := hu
    exact pow_ne_zero _ (by linarith)
  have hP := hasDerivAt_primitive isOpen_Ioi (convex_Ioi _) hg (by fun_prop)
    (a := a) (t := t) (show -z < a by linarith) (show -z < t by linarith)
  have h1 : HasDerivAt (fun t => Real.exp (t / (2 * x)))
      (Real.exp (t / (2 * x)) * (1 / (2 * x))) t :=
    ((hasDerivAt_id t).div_const (2 * x)).exp
  have h := h1.mul ((hP.const_mul (E / x)).const_sub (Real.exp (-a / (2 * x))))
  refine h.congr_deriv ?_
  have e : Real.exp (t / (2 * x)) * Real.exp (-t / (2 * x)) = 1 := by
    rw [← Real.exp_add]
    have : t / (2 * x) + -t / (2 * x) = 0 := by ring
    rw [this, Real.exp_zero]
  have e2 : Real.exp (t / (2 * x)) * (E / x * (Real.exp (-t / (2 * x)) / (t + z) ^ 2))
      = E / (x * (t + z) ^ 2) := by
    calc _ = (Real.exp (t / (2 * x)) * Real.exp (-t / (2 * x))) * (E / x / (t + z) ^ 2) := by ring
      _ = E / (x * (t + z) ^ 2) := by rw [e, one_mul, div_div]
  unfold Llow
  linear_combination (-1 : ℝ) * e2

lemma hasDerivAt_Fup {x E z d F0 t : ℝ} (hd : 0 < d - z) (ht : 0 < t - z) :
    HasDerivAt (Fup x E z d F0) (E / (x * (t - z) ^ 2) - Fup x E z d F0 t / (2 * x)) t := by
  have hg : ContinuousOn (fun u => Real.exp (u / (2 * x)) / (u - z) ^ 2) (Ioi z) := by
    have c1 : Continuous fun u : ℝ => Real.exp (u / (2 * x)) := by fun_prop
    have c2 : Continuous fun u : ℝ => (u - z) ^ 2 := by fun_prop
    refine c1.continuousOn.div c2.continuousOn fun u hu => ?_
    have : z < u := hu
    exact pow_ne_zero _ (by linarith)
  have hP := hasDerivAt_primitive isOpen_Ioi (convex_Ioi _) hg (by fun_prop)
    (a := d) (t := t) (show z < d by linarith) (show z < t by linarith)
  have h1 : HasDerivAt (fun t => Real.exp (-t / (2 * x)))
      (Real.exp (-t / (2 * x)) * (-1 / (2 * x))) t :=
    ((hasDerivAt_id t).neg.div_const (2 * x)).exp
  have h := h1.mul ((hP.const_mul (E / x)).const_add (F0 * Real.exp (d / (2 * x))))
  refine h.congr_deriv ?_
  have e : Real.exp (-t / (2 * x)) * Real.exp (t / (2 * x)) = 1 := by
    rw [← Real.exp_add]
    have : -t / (2 * x) + t / (2 * x) = 0 := by ring
    rw [this, Real.exp_zero]
  have e2 : Real.exp (-t / (2 * x)) * (E / x * (Real.exp (t / (2 * x)) / (t - z) ^ 2))
      = E / (x * (t - z) ^ 2) := by
    calc _ = (Real.exp (-t / (2 * x)) * Real.exp (t / (2 * x))) * (E / x / (t - z) ^ 2) := by ring
      _ = E / (x * (t - z) ^ 2) := by rw [e, one_mul, div_div]
  unfold Fup
  linear_combination e2

lemma integral_Llow {x E z a c : ℝ} (hx : x ≠ 0) (ha : 0 < a + z) (hac : a ≤ c) :
    (∫ t in a..c, Llow x E z a t)
      = 2 * x * (Llow x E z a c - 1) + 2 * E * (1 / (a + z) - 1 / (c + z)) := by
  have hd : ∀ t ∈ uIcc a c, HasDerivAt (fun t => 2 * x * Llow x E z a t - 2 * E * (t + z)⁻¹)
      (Llow x E z a t) t := by
    intro t ht
    rw [uIcc_of_le hac] at ht
    have ht0 : 0 < t + z := by linarith [ht.1]
    have h := ((hasDerivAt_Llow (x := x) (E := E) ha ht0).const_mul (2 * x)).sub
      ((((hasDerivAt_id t).add_const z).inv ht0.ne').const_mul (2 * E))
    refine h.congr_deriv ?_
    simp only [id]
    field_simp
    ring
  have hc : ContinuousOn (Llow x E z a) (uIcc a c) := by
    intro t ht
    rw [uIcc_of_le hac] at ht
    exact (hasDerivAt_Llow ha (by linarith [ht.1])).continuousAt.continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable, Llow_self]
  ring

lemma integral_Fup {x E z d F0 b : ℝ} (hx : x ≠ 0) (hd : 0 < d - z) (hdb : d ≤ b) :
    (∫ t in d..b, Fup x E z d F0 t)
      = 2 * E * (1 / (d - z) - 1 / (b - z)) - 2 * x * (Fup x E z d F0 b - F0) := by
  have h' : ∀ t ∈ uIcc d b, HasDerivAt (fun t => -(2 * x) * Fup x E z d F0 t - 2 * E * (t - z)⁻¹)
      (Fup x E z d F0 t) t := by
    intro t ht
    rw [uIcc_of_le hdb] at ht
    have ht0 : 0 < t - z := by linarith [ht.1]
    have h := ((hasDerivAt_Fup (x := x) (E := E) (F0 := F0) hd ht0).const_mul (-(2 * x))).sub
      ((((hasDerivAt_id t).sub_const z).inv ht0.ne').const_mul (2 * E))
    refine h.congr_deriv ?_
    simp only [id]
    field_simp
    ring
  have hc : ContinuousOn (Fup x E z d F0) (uIcc d b) := by
    intro t ht
    rw [uIcc_of_le hdb] at ht
    exact (hasDerivAt_Fup hd (by linarith [ht.1])).continuousAt.continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h' hc.intervalIntegrable, Fup_self]
  ring

/-- A function that increases wherever it vanishes and ends `≤ 0` was `≤ 0` throughout. -/
lemma nonpos_of_crossing {f f' : ℝ → ℝ} {u v : ℝ} (hd : ∀ t ∈ Icc u v, HasDerivAt f (f' t) t)
    (h0 : ∀ t ∈ Icc u v, f t = 0 → 0 < f' t) (hv : f v ≤ 0) : ∀ t ∈ Icc u v, f t ≤ 0 := by
  intro t0 ht0
  by_contra hcon
  push Not at hcon
  have hc : ContinuousOn f (Icc t0 v) := fun t ht =>
    (hd t ⟨le_trans ht0.1 ht.1, ht.2⟩).continuousAt.continuousWithinAt
  set S := Icc t0 v ∩ f ⁻¹' Iic 0 with hS
  have hSc : IsClosed S := hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hSne : S.Nonempty := ⟨v, ⟨ht0.2, le_rfl⟩, hv⟩
  have hSb : BddBelow S := ⟨t0, fun t ht => ht.1.1⟩
  have hr := hSc.csInf_mem hSne hSb
  set r := sInf S with hrdef
  have htr : t0 < r := by
    rcases hr.1.1.lt_or_eq with h | h
    · exact h
    · exact absurd (h ▸ hr.2 : f t0 ≤ 0) (not_le.2 hcon)
  have hpos : ∀ t ∈ Ico t0 r, 0 < f t := by
    intro t ht
    by_contra h
    push Not at h
    have : t ∈ S := ⟨⟨ht.1, le_trans ht.2.le hr.1.2⟩, h⟩
    exact absurd (csInf_le hSb this) (not_le.2 ht.2)
  have hrI : r ∈ Icc u v := ⟨le_trans ht0.1 hr.1.1, hr.1.2⟩
  have hev : ∀ᶠ t in 𝓝[<] r, t ∈ Ico t0 r := by
    filter_upwards [Ioo_mem_nhdsLT htr] with t ht using ⟨ht.1.le, ht.2⟩
  have hfr : f r = 0 := by
    refine le_antisymm hr.2 ?_
    have hcont : Filter.Tendsto f (𝓝[<] r) (𝓝 (f r)) :=
      (hd r hrI).continuousAt.continuousWithinAt
    exact ge_of_tendsto hcont (hev.mono fun t ht => (hpos t ht).le)
  have hsl := (hasDerivAt_iff_tendsto_slope.1 (hd r hrI)).mono_left
    (nhdsWithin_mono r (show Iio r ⊆ {r}ᶜ from fun t (ht : t < r) => ne_of_lt ht))
  have h1 := hsl.eventually_const_lt (h0 r hrI hfr)
  obtain ⟨t, ht1, ht2⟩ := (h1.and hev).exists
  rw [slope_def_field, hfr, sub_zero] at ht1
  have := div_neg_of_pos_of_neg (hpos t ht2) (show t - r < 0 by linarith [ht2.2])
  linarith

/-- Density of the lower piece is nonnegative as soon as it is at the top. -/
lemma low_sign {x E z a c : ℝ} (hx : 0 < x) (hE : 0 < E) (ha : 0 < a + z)
    (hc : Llow x E z a c * (c + z) ^ 2 ≤ 2 * E) :
    ∀ t ∈ Icc a c, Llow x E z a t * (t + z) ^ 2 ≤ 2 * E := by
  intro t ht
  have h := nonpos_of_crossing (f := fun t => Llow x E z a t * (t + z) ^ 2 - 2 * E)
    (f' := fun t => (Llow x E z a t / (2 * x) - E / (x * (t + z) ^ 2)) * (t + z) ^ 2
      + Llow x E z a t * (2 * (t + z))) (u := a) (v := c)
    (fun s hs => by
      have hs0 : 0 < s + z := by linarith [hs.1]
      have h := ((hasDerivAt_Llow (x := x) (E := E) ha hs0).mul
        (((hasDerivAt_id s).add_const z).pow 2)).sub_const (2 * E)
      refine h.congr_deriv ?_
      simp [id])
    (fun s hs h0 => by
      have hs0 : 0 < s + z := by linarith [hs.1]
      have hL : Llow x E z a s = 2 * E / (s + z) ^ 2 := by
        rw [eq_div_iff (pow_ne_zero _ hs0.ne')]; linarith
      have e : Llow x E z a s / (2 * x) - E / (x * (s + z) ^ 2) = 0 := by rw [hL]; field_simp; ring
      rw [e, zero_mul, zero_add, hL]
      positivity)
    (by linarith) t ht
  linarith

/-- Density of the upper piece is nonnegative as soon as it is at the top. -/
lemma up_sign {x E z d F0 b : ℝ} (hx : 0 < x) (hE : 0 < E) (hd : 0 < d - z)
    (hb : Fup x E z d F0 b * (b - z) ^ 2 ≤ 2 * E) :
    ∀ t ∈ Icc d b, Fup x E z d F0 t * (t - z) ^ 2 ≤ 2 * E := by
  intro t ht
  have h := nonpos_of_crossing (f := fun t => Fup x E z d F0 t * (t - z) ^ 2 - 2 * E)
    (f' := fun t => (E / (x * (t - z) ^ 2) - Fup x E z d F0 t / (2 * x)) * (t - z) ^ 2
      + Fup x E z d F0 t * (2 * (t - z))) (u := d) (v := b)
    (fun s hs => by
      have hs0 : 0 < s - z := by linarith [hs.1]
      have h := ((hasDerivAt_Fup (x := x) (E := E) (F0 := F0) hd hs0).mul
        (((hasDerivAt_id s).sub_const z).pow 2)).sub_const (2 * E)
      refine h.congr_deriv ?_
      simp [id])
    (fun s hs h0 => by
      have hs0 : 0 < s - z := by linarith [hs.1]
      have hF : Fup x E z d F0 s = 2 * E / (s - z) ^ 2 := by
        rw [eq_div_iff (pow_ne_zero _ hs0.ne')]; linarith
      have e : E / (x * (s - z) ^ 2) - Fup x E z d F0 s / (2 * x) = 0 := by rw [hF]; field_simp; ring
      rw [e, zero_mul, zero_add, hF]
      positivity)
    (by linarith) t ht
  linarith

lemma Llow_antitone {x E z a c : ℝ} (hx : 0 < x) (hE : 0 < E) (ha : 0 < a + z)
    (hc : Llow x E z a c * (c + z) ^ 2 ≤ 2 * E) : AntitoneOn (Llow x E z a) (Icc a c) := by
  have hder : ∀ t ∈ Icc a c, HasDerivAt (Llow x E z a)
      (Llow x E z a t / (2 * x) - E / (x * (t + z) ^ 2)) t :=
    fun t ht => hasDerivAt_Llow ha (by linarith [ht.1])
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
    (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hder t (interior_subset ht)).hasDerivWithinAt) fun t ht => ?_
  have ht' := interior_subset ht
  have ht0 : 0 < t + z := by linarith [ht'.1]
  have h := low_sign hx hE ha hc t ht'
  have e : Llow x E z a t / (2 * x) - E / (x * (t + z) ^ 2)
      = (Llow x E z a t * (t + z) ^ 2 - 2 * E) / (2 * x * (t + z) ^ 2) := by
    field_simp
  rw [e]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

lemma Fup_monotone {x E z d F0 b : ℝ} (hx : 0 < x) (hE : 0 < E) (hd : 0 < d - z)
    (hb : Fup x E z d F0 b * (b - z) ^ 2 ≤ 2 * E) : MonotoneOn (Fup x E z d F0) (Icc d b) := by
  have hder : ∀ t ∈ Icc d b, HasDerivAt (Fup x E z d F0)
      (E / (x * (t - z) ^ 2) - Fup x E z d F0 t / (2 * x)) t :=
    fun t ht => hasDerivAt_Fup hd (by linarith [ht.1])
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hder t (interior_subset ht)).hasDerivWithinAt) fun t ht => ?_
  have ht' := interior_subset ht
  have ht0 : 0 < t - z := by linarith [ht'.1]
  have h := up_sign hx hE hd hb t ht'
  have e : E / (x * (t - z) ^ 2) - Fup x E z d F0 t / (2 * x)
      = (2 * E - Fup x E z d F0 t * (t - z) ^ 2) / (2 * x * (t - z) ^ 2) := by
    field_simp
  rw [e]
  exact div_nonneg (by linarith) (by positivity)

/-! ## Piecewise survival functions and the measures they define -/

/-- Survival function `L` on `[a,c]`, constant on `[c,d]`, `U` on `[d,b]`, atom `U b` at `b`. -/
structure PW where
  a : ℝ
  c : ℝ
  d : ℝ
  b : ℝ
  L : ℝ → ℝ
  U : ℝ → ℝ
  hac : a ≤ c
  hcd : c ≤ d
  hdb : d ≤ b
  hLa : L a = 1
  hj : L c = U d
  hLc : ContinuousOn L (Icc a c)
  hUc : ContinuousOn U (Icc d b)
  hLm : AntitoneOn L (Icc a c)
  hUm : AntitoneOn U (Icc d b)

namespace PW
variable (P : PW)

/-- The survival function, continued past `b` by its left limit there. -/
def G (t : ℝ) : ℝ := if t ≤ P.c then P.L (max P.a (min t P.c)) else P.U (max P.d (min t P.b))

lemma clampL (t : ℝ) : max P.a (min t P.c) ∈ Icc P.a P.c :=
  ⟨le_max_left _ _, max_le P.hac (min_le_right _ _)⟩

lemma clampU (t : ℝ) : max P.d (min t P.b) ∈ Icc P.d P.b :=
  ⟨le_max_left _ _, max_le P.hdb (min_le_right _ _)⟩

lemma G_low {t : ℝ} (h1 : P.a ≤ t) (h2 : t ≤ P.c) : P.G t = P.L t := by
  rw [G, if_pos h2, min_eq_left h2, max_eq_right h1]

lemma G_one {t : ℝ} (h : t ≤ P.a) : P.G t = 1 := by
  rw [G, if_pos (le_trans h P.hac), max_eq_left (le_trans (min_le_left _ _) h), P.hLa]

lemma G_mid {t : ℝ} (h1 : P.c ≤ t) (h2 : t ≤ P.d) : P.G t = P.L P.c := by
  unfold G
  split_ifs with h
  · have : t = P.c := le_antisymm h h1
    rw [this, min_self, max_eq_right P.hac]
  · rw [min_eq_left (le_trans h2 P.hdb), max_eq_left h2, P.hj]

lemma G_up {t : ℝ} (h1 : P.d ≤ t) (h2 : t ≤ P.b) : P.G t = P.U t := by
  unfold G
  split_ifs with h
  · have e1 : t = P.c := le_antisymm h (le_trans P.hcd h1)
    have e2 : P.d = P.c := le_antisymm (e1 ▸ h1) P.hcd
    rw [e1, min_self, max_eq_right P.hac, P.hj, e2]
  · rw [min_eq_left h2, max_eq_right h1]

lemma G_cont : Continuous P.G := by
  have h1 : Continuous fun t => P.L (max P.a (min t P.c)) :=
    P.hLc.comp_continuous (by fun_prop) fun t => P.clampL t
  have h2 : Continuous fun t => P.U (max P.d (min t P.b)) :=
    P.hUc.comp_continuous (by fun_prop) fun t => P.clampU t
  refine Continuous.if_le h1 h2 continuous_id continuous_const fun t ht => ?_
  have ht' : t = P.c := ht
  rw [ht', min_self, max_eq_right P.hac, min_eq_left (le_trans P.hcd P.hdb), max_eq_left P.hcd, P.hj]

lemma G_anti : Antitone P.G := by
  intro s t hst
  unfold G
  by_cases ht : t ≤ P.c
  · rw [if_pos ht, if_pos (le_trans hst ht)]
    exact P.hLm (P.clampL _) (P.clampL _) (max_le_max le_rfl (min_le_min hst le_rfl))
  · rw [if_neg ht]
    by_cases hs : s ≤ P.c
    · rw [if_pos hs]
      have h1 : P.U (max P.d (min t P.b)) ≤ P.U P.d :=
        P.hUm (left_mem_Icc.2 P.hdb) (P.clampU _) (le_max_left _ _)
      have h2 : P.L P.c ≤ P.L (max P.a (min s P.c)) :=
        P.hLm (P.clampL _) (right_mem_Icc.2 P.hac) (P.clampL _).2
      linarith [P.hj]
    · rw [if_neg hs]
      exact P.hUm (P.clampU _) (P.clampU _) (max_le_max le_rfl (min_le_min hst le_rfl))

lemma G_le_one (t : ℝ) : P.G t ≤ 1 :=
  le_trans (P.G_anti (min_le_left t P.a)) (le_of_eq (P.G_one (min_le_right _ _)))

lemma Ub_le_G (t : ℝ) : P.U P.b ≤ P.G t := by
  have h := P.G_anti (le_max_left t P.b)
  have e : P.G (max t P.b) = P.U P.b := by
    have hb : P.b ≤ max t P.b := le_max_right _ _
    unfold G
    split_ifs with h'
    · have hbc : P.b ≤ P.c := le_trans hb h'
      have e1 : P.c = P.d := le_antisymm P.hcd (le_trans P.hdb hbc)
      have e2 : P.d = P.b := le_antisymm P.hdb (le_trans hbc P.hcd)
      rw [min_eq_right (le_trans (le_trans P.hcd P.hdb) hb), max_eq_right P.hac, P.hj, e2]
    · rw [min_eq_right hb, max_eq_right P.hdb]
  rwa [e] at h

/-- Primitive of `G`. -/
def Gi (t : ℝ) : ℝ := ∫ u in (0 : ℝ)..t, P.G u

lemma Gi_deriv (t : ℝ) : HasDerivAt P.Gi (P.G t) t :=
  (P.G_cont.integral_hasStrictDerivAt 0 t).hasDerivAt

lemma int_G (u v : ℝ) : (∫ t in u..v, P.G t) = P.Gi v - P.Gi u :=
  (intervalIntegral.integral_interval_sub_left (P.G_cont.intervalIntegrable _ _)
    (P.G_cont.intervalIntegrable _ _)).symm

lemma Gi_one {u : ℝ} (h : u ≤ P.a) : P.Gi P.a - P.Gi u = P.a - u := by
  rw [← P.int_G, intervalIntegral.integral_congr (g := fun _ => (1 : ℝ))]
  · simp
  · intro t ht
    rw [uIcc_of_le h] at ht
    exact P.G_one ht.2

lemma Gi_low {t : ℝ} (h1 : P.a ≤ t) (h2 : t ≤ P.c) :
    P.Gi t - P.Gi P.a = ∫ u in P.a..t, P.L u := by
  rw [← P.int_G]
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le h1] at hu
  exact P.G_low hu.1 (le_trans hu.2 h2)

lemma Gi_mid {t : ℝ} (h1 : P.c ≤ t) (h2 : t ≤ P.d) :
    P.Gi t - P.Gi P.c = P.L P.c * (t - P.c) := by
  rw [← P.int_G, intervalIntegral.integral_congr (g := fun _ => P.L P.c)]
  · simp [mul_comm]
  · intro u hu
    rw [uIcc_of_le h1] at hu
    exact P.G_mid hu.1 (le_trans hu.2 h2)

lemma Gi_up {s t : ℝ} (h0 : P.d ≤ s) (h1 : s ≤ t) (h2 : t ≤ P.b) :
    P.Gi t - P.Gi s = ∫ u in s..t, P.U u := by
  rw [← P.int_G]
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le h1] at hu
  exact P.G_up (le_trans h0 hu.1) (le_trans hu.2 h2)

/-- `Pr(q > t)`. -/
def S (t : ℝ) : ℝ := if t < P.b then P.G t else 0

section Measure
variable (h : 0 ≤ P.U P.b)

lemma S_nonneg (h : 0 ≤ P.U P.b) (t : ℝ) : 0 ≤ P.S t := by
  unfold S; split_ifs
  · exact le_trans h (P.Ub_le_G t)
  · exact le_rfl

lemma S_anti (h : 0 ≤ P.U P.b) : Antitone P.S := by
  intro s t hst
  by_cases ht : t < P.b
  · rw [S, S, if_pos ht, if_pos (lt_of_le_of_lt hst ht)]
    exact P.G_anti hst
  · rw [show P.S t = 0 by rw [S, if_neg ht]]
    exact P.S_nonneg h s

def stj : StieltjesFunction ℝ where
  toFun t := 1 - P.S t
  mono' s t hst := by
    have := P.S_anti h hst
    linarith
  right_continuous' x := by
    by_cases hx : x < P.b
    · have e : (fun t => 1 - P.S t) =ᶠ[𝓝 x] fun t => 1 - P.G t := by
        filter_upwards [Iio_mem_nhds hx] with t (ht : t < P.b)
        rw [S, if_pos ht]
      exact (((continuous_const.sub P.G_cont).continuousAt).congr e.symm).continuousWithinAt
    · have e : ∀ t ∈ Ici x, 1 - P.S t = 1 := fun t (ht : x ≤ t) => by
        rw [S, if_neg (by push Not at hx ⊢; linarith), sub_zero]
      exact continuousWithinAt_const.congr e (e x (self_mem_Ici))

def μ : Measure ℝ := (P.stj h).measure

lemma tendsto_top : Filter.Tendsto (P.stj h) Filter.atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop P.b] with t ht
  change (1 : ℝ) = 1 - P.S t
  rw [S, if_neg (not_lt.2 ht), sub_zero]

lemma tendsto_bot : Filter.Tendsto (P.stj h) Filter.atBot (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_lt_atBot P.a] with t ht
  change (0 : ℝ) = 1 - P.S t
  have hab : P.a ≤ P.b := le_trans P.hac (le_trans P.hcd P.hdb)
  rw [S, if_pos (lt_of_lt_of_le ht hab), P.G_one ht.le, sub_self]

instance prob : IsProbabilityMeasure (P.μ h) := by
  constructor
  rw [μ, StieltjesFunction.measure_univ _ (P.tendsto_bot h) (P.tendsto_top h), sub_zero,
    ENNReal.ofReal_one]

lemma leftLim_stj {x : ℝ} (hx : x ≤ P.b) : Function.leftLim (P.stj h) x = 1 - P.G x := by
  refine leftLim_eq_of_tendsto ?_
  have e : (fun t => 1 - P.G t) =ᶠ[𝓝[<] x] (P.stj h) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < x)
    change _ = 1 - P.S t
    rw [S, if_pos (lt_of_lt_of_le ht hx)]
  exact ((continuous_const.sub P.G_cont).continuousWithinAt).congr' e

lemma real_Ioi (x : ℝ) : (P.μ h).real (Ioi x) = P.S x := by
  rw [measureReal_def, μ, StieltjesFunction.measure_Ioi _ (P.tendsto_top h)]
  have : 1 - (P.stj h) x = P.S x := by
    change 1 - (1 - P.S x) = P.S x
    ring
  rw [this, ENNReal.toReal_ofReal (P.S_nonneg h x)]

lemma real_Ici_le {x : ℝ} (hx : x ≤ P.b) : (P.μ h).real (Ici x) = P.G x := by
  rw [measureReal_def, μ, StieltjesFunction.measure_Ici _ (P.tendsto_top h), P.leftLim_stj h hx]
  have : 1 - (1 - P.G x) = P.G x := by ring
  rw [this, ENNReal.toReal_ofReal (le_trans h (P.Ub_le_G x))]

lemma real_Ici_gt {x : ℝ} (hx : P.b < x) : (P.μ h).real (Ici x) = 0 := by
  refine le_antisymm ?_ measureReal_nonneg
  have h1 : (P.μ h).real (Ici x) ≤ (P.μ h).real (Ioi P.b) :=
    measureReal_mono fun t (ht : x ≤ t) => lt_of_lt_of_le hx ht
  rw [P.real_Ioi h, S, if_neg (lt_irrefl _)] at h1
  exact h1

lemma ae_supp : ∀ᵐ p ∂(P.μ h), p ∈ Ico P.a P.c ∨ p ∈ Icc P.d P.b := by
  have hab : P.a ≤ P.b := le_trans P.hac (le_trans P.hcd P.hdb)
  have hcb : P.c ≤ P.b := le_trans P.hcd P.hdb
  have h1 : ∀ᵐ p ∂(P.μ h), p ∈ Ici P.a := by
    refine (mem_ae_iff_prob_eq_one measurableSet_Ici).2 ?_
    have := P.real_Ici_le h hab
    rw [P.G_one le_rfl] at this
    rw [← ENNReal.toReal_eq_one_iff]; exact this
  have h2 : ∀ᵐ p ∂(P.μ h), p ∉ Ioi P.b := by
    refine measure_eq_zero_iff_ae_notMem.1 ?_
    have := P.real_Ioi h P.b
    rw [S, if_neg (lt_irrefl _), measureReal_def, ENNReal.toReal_eq_zero_iff] at this
    exact this.resolve_right (measure_ne_top _ _)
  have h3 : ∀ᵐ p ∂(P.μ h), p ∉ Ico P.c P.d := by
    refine measure_eq_zero_iff_ae_notMem.1 ?_
    rw [μ, StieltjesFunction.measure_Ico, P.leftLim_stj h P.hdb, P.leftLim_stj h hcb,
      P.G_mid P.hcd le_rfl, P.G_mid le_rfl P.hcd, sub_self, ENNReal.ofReal_zero]
  filter_upwards [h1, h2, h3] with p (p1 : P.a ≤ p) p2 p3
  have p2' : p ≤ P.b := not_lt.1 p2
  by_cases hc : p < P.c
  · exact Or.inl ⟨p1, hc⟩
  · refine Or.inr ⟨?_, p2'⟩
    by_contra hd
    exact p3 ⟨not_lt.1 hc, not_le.1 hd⟩

lemma strategy (h0 : 0 ≤ P.a) (h3 : P.b ≤ 3) : IsStrategy (P.μ h) := by
  refine ⟨inferInstance, ?_⟩
  filter_upwards [P.ae_supp h] with p hp
  rcases hp with hp | hp
  · exact ⟨le_trans h0 hp.1, le_trans hp.2.le (le_trans P.hcd (le_trans P.hdb h3))⟩
  · exact ⟨le_trans h0 (le_trans P.hac (le_trans P.hcd hp.1)), le_trans hp.2 h3⟩

lemma int_S_le (h : 0 ≤ P.U P.b) {u v : ℝ} (huv : u ≤ v) (hv : v ≤ P.b) :
    (∫ t in u..v, P.S t) = P.Gi v - P.Gi u := by
  rw [← P.int_G]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [Measure.ae_ne volume P.b] with t ht hmem
  rw [uIoc_of_le huv] at hmem
  rw [S, if_pos (lt_of_le_of_ne (le_trans hmem.2 hv) ht)]

lemma int_S_zero {u v : ℝ} (hu : P.b ≤ u) (huv : u ≤ v) : (∫ t in u..v, P.S t) = 0 := by
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
  · simp
  · intro t ht
    rw [uIcc_of_le huv] at ht
    change P.S t = 0
    rw [S, if_neg (not_lt.2 (le_trans hu ht.1))]

lemma int_S_ge (h : 0 ≤ P.U P.b) {u v : ℝ} (hu : u ≤ P.b) (hv : P.b ≤ v) :
    (∫ t in u..v, P.S t) = P.Gi P.b - P.Gi u := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := P.b)
    (P.S_anti h).intervalIntegrable (P.S_anti h).intervalIntegrable,
    P.int_S_le h hu le_rfl, P.int_S_zero le_rfl hv, add_zero]

/-- Formula (K) against the piecewise distribution. -/
lemma payoff_eq {x y z : ℝ} (hz : 0 ≤ z) (hs : x + y + z = 1) (p : ℝ) :
    payoff x z (P.μ h) p = p * (x * (P.μ h).real (Ici (p - z)) + y * P.S (p + z)
      + (∫ t in (p - z)..(p + z), P.S t) / 2) := by
  rw [payoff_eq_survival hz hs, P.real_Ioi]
  simp_rw [P.real_Ioi h]

/-- Both the rival's prices `p - z` and `p + z` lie below the top. -/
lemma payoff_inner {x y z p : ℝ} (hz : 0 ≤ z) (hs : x + y + z = 1) (hp : p + z < P.b) :
    payoff x z (P.μ h) p
      = p * (x * P.G (p - z) + y * P.G (p + z) + (P.Gi (p + z) - P.Gi (p - z)) / 2) := by
  rw [P.payoff_eq h hz hs, P.real_Ici_le h (by linarith), S, if_pos hp,
    P.int_S_le h (by linarith) hp.le]

/-- `p - z` below the top, `p + z` at or above it. -/
lemma payoff_outer {x y z p : ℝ} (hz : 0 ≤ z) (hs : x + y + z = 1) (hp : P.b ≤ p + z)
    (hp' : p - z ≤ P.b) :
    payoff x z (P.μ h) p = p * (x * P.G (p - z) + (P.Gi P.b - P.Gi (p - z)) / 2) := by
  rw [P.payoff_eq h hz hs, P.real_Ici_le h hp', S, if_neg (not_lt.2 hp), P.int_S_ge h hp' hp,
    mul_zero, add_zero]

lemma payoff_beyond {x y z p : ℝ} (hz : 0 ≤ z) (hs : x + y + z = 1) (hp : P.b < p - z) :
    payoff x z (P.μ h) p = 0 := by
  rw [P.payoff_eq h hz hs, P.real_Ici_gt h hp, S, if_neg (by push Not; linarith),
    P.int_S_zero hp.le (by linarith)]
  ring

end Measure
end PW

lemma value_of_ae {x z E : ℝ} {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    (h : ∀ᵐ p ∂μ, payoff x z ν p = E) : value x z μ ν = E := by
  rw [value, integral_congr_ae (g := fun _ => E) h]
  simp

/-- Concave quadratic `p (C - k p)`: below its value `E` at `e` on the left of `e`. -/
lemma quad_left {C k E e p : ℝ} (hk : 0 ≤ k) (he : 0 < e) (hE : e * (C - k * e) = E)
    (hslope : k * e ^ 2 ≤ E) (hp : p ≤ e) : p * (C - k * p) ≤ E := by
  have hC : C = E / e + k * e := by
    rw [← hE]; field_simp; ring
  have h1 : k * e ≤ E / e := by
    rw [le_div_iff₀ he]; nlinarith
  have h2 : 0 ≤ (e - p) * (E / e - k * p) :=
    mul_nonneg (by linarith) (by nlinarith [mul_le_mul_of_nonneg_left hp hk])
  have e1 : E - p * (C - k * p) = (e - p) * (E / e - k * p) := by
    rw [hC]; field_simp; ring
  linarith

/-- Same on the right of `e`, when the slope at `e` is not positive. -/
lemma quad_right {C k E e p : ℝ} (hk : 0 ≤ k) (he : 0 < e) (hE : e * (C - k * e) = E)
    (hslope : E ≤ k * e ^ 2) (hp : e ≤ p) : p * (C - k * p) ≤ E := by
  have hC : C = E / e + k * e := by
    rw [← hE]; field_simp; ring
  have h1 : E / e ≤ k * e := by
    rw [div_le_iff₀ he]; nlinarith
  have h2 : 0 ≤ (p - e) * (k * p - E / e) :=
    mul_nonneg (by linarith) (by nlinarith [mul_le_mul_of_nonneg_left hp hk])
  have e1 : E - p * (C - k * p) = (p - e) * (k * p - E / e) := by
    rw [hC]; field_simp; ring
  linarith

/-! ## Lemma D (with Lemma G built in) -/

/-- Survival at the top of the lower piece, `s = S(c)`. -/
def sD (x E z a c : ℝ) : ℝ := Llow x E z a c

/-- The upper piece of the survival function, `U = 1 - F`, `U(d) = s`. -/
def UD (x y E z a c d t : ℝ) : ℝ := 1 - Fup y E z d (1 - sD x E z a c) t

/-- `K_i(a_i)` in closed form; `a_i = d - z`. -/
def KA (x y E z a c d : ℝ) : ℝ :=
  (d - z) * (x + y * sD x E z a c + ((a - d + 2 * z)
    + (2 * x * (sD x E z a c - 1) + 2 * E * (1 / (a + z) - 1 / (c + z)))
    + sD x E z a c * (d - c)) / 2)

/-- `∫_d^b U` in closed form. -/
def intU (x y E z a c d b : ℝ) : ℝ :=
  (b - d) - (2 * E * (1 / (d - z) - 1 / (b - z))
    - 2 * y * (Fup y E z d (1 - sD x E z a c) b - (1 - sD x E z a c)))

/-- `K_i(b_i)` in closed form; `b_i = c + z`. -/
def KB (x y E z a c d b : ℝ) : ℝ :=
  (c + z) * (x * sD x E z a c + (sD x E z a c * (d - c) + intU x y E z a c d b) / 2)

/-- The hypotheses of Lemma D concerning the pair (firm `i`, rival's distribution `F_j`).
`x = x_i`, `y = x_j`, `E = E_i`, and `(a, c, d, b) = (a_j, c_j, d_j, b_j)`; then
`a_i = d - z`, `b_i = c + z`, `c_i = b - z`, `d_i = a + z`. -/
structure Side (x y z E a c d b : ℝ) : Prop where
  hx : 0 < x
  hy : 0 < y
  hz : 0 < z
  hs : x + y + z = 1
  hE : 0 < E
  ha : 0 < a
  hac : a < c
  hcd : c ≤ d
  hdb : d < b
  hai : 0 < d - z
  /-- `c_i ≤ d_i` -/
  hgap : b - a ≤ 2 * z
  /-- `c_i < b_i` -/
  hci : b - c < 2 * z
  hb3 : b ≤ 3
  densL : sD x E z a c * (c + z) ^ 2 ≤ 2 * E
  gapEq : c = d ∨ 2 * E ≤ sD x E z a c * (c + z) ^ 2
  densU : Fup y E z d (1 - sD x E z a c) b * (b - z) ^ 2 ≤ 2 * E
  eqA : KA x y E z a c d = E
  eqB : KB x y E z a c d b = E ∨ (b = a + 2 * z ∧ UD x y E z a c d b = 0)
  condII : max 0 (c - z) * (y * E / (x * (a + z) ^ 2) + (1 - sD x E z a c) / 2)
    ≤ x + y * sD x E z a c + z * sD x E z a c
  condIII : ∀ t ∈ Icc d b, x * UD x y E z a c d t + (∫ u in t..b, UD x y E z a c d u) / 2
    ≤ (t + z) * (x * (E / (y * (t - z) ^ 2) - (1 - UD x y E z a c d t) / (2 * y))
        + UD x y E z a c d t / 2)

namespace Side
variable {x y z E a c d b : ℝ} (h : Side x y z E a c d b)
include h

lemma haz : 0 < a + z := add_pos h.ha h.hz
lemma hdz : 0 < d - z := h.hai

lemma UD_deriv {t : ℝ} (ht : 0 < t - z) :
    HasDerivAt (UD x y E z a c d)
      (-(E / (y * (t - z) ^ 2) - (1 - UD x y E z a c d t) / (2 * y))) t := by
  refine ((hasDerivAt_Fup (x := y) (E := E) (F0 := 1 - sD x E z a c) h.hdz ht).const_sub 1
    ).congr_deriv ?_
  unfold UD; ring

/-- The distribution `F_j`. -/
def pw : PW where
  a := a
  c := c
  d := d
  b := b
  L := Llow x E z a
  U := UD x y E z a c d
  hac := h.hac.le
  hcd := h.hcd
  hdb := h.hdb.le
  hLa := Llow_self _ _ _ _
  hj := by simp [UD, sD]
  hLc := fun t ht => (hasDerivAt_Llow h.haz (by linarith [ht.1, h.haz])).continuousAt.continuousWithinAt
  hUc := fun t ht => (h.UD_deriv (by linarith [ht.1, h.hdz])).continuousAt.continuousWithinAt
  hLm := Llow_antitone h.hx h.hE h.haz h.densL
  hUm := fun s hs t ht hst => by
    have := Fup_monotone h.hy h.hE h.hdz h.densU hs ht hst
    unfold UD
    linarith

lemma sD_le_one : sD x E z a c ≤ 1 := by
  have := h.pw.G_le_one c
  rwa [h.pw.G_low h.hac.le le_rfl] at this

lemma Gi_ac : h.pw.Gi c - h.pw.Gi a
    = 2 * x * (sD x E z a c - 1) + 2 * E * (1 / (a + z) - 1 / (c + z)) := by
  rw [show h.pw.Gi c - h.pw.Gi a = ∫ u in a..c, Llow x E z a u from h.pw.Gi_low h.hac.le le_rfl]
  exact integral_Llow h.hx.ne' h.haz h.hac.le

lemma Gi_cd : h.pw.Gi d - h.pw.Gi c = sD x E z a c * (d - c) := h.pw.Gi_mid h.hcd le_rfl

lemma Gi_db : h.pw.Gi b - h.pw.Gi d = intU x y E z a c d b := by
  rw [show h.pw.Gi b - h.pw.Gi d = ∫ u in d..b, UD x y E z a c d u from
    h.pw.Gi_up le_rfl h.hdb.le le_rfl]
  have hi : IntervalIntegrable (Fup y E z d (1 - sD x E z a c)) volume d b := by
    refine ContinuousOn.intervalIntegrable fun t ht => ?_
    rw [uIcc_of_le h.hdb.le] at ht
    exact (hasDerivAt_Fup h.hdz (by linarith [ht.1, h.hdz])).continuousAt.continuousWithinAt
  unfold UD intU
  rw [intervalIntegral.integral_sub intervalIntegrable_const hi,
    integral_Fup h.hy.ne' h.hdz h.hdb.le]
  simp

/-- `K(p) = p (x + y S(p+z) + ½∫)` for `p - z ≤ a`. -/
def Af (p : ℝ) : ℝ := p * (x + y * h.pw.G (p + z) + (h.pw.Gi (p + z) - h.pw.Gi (p - z)) / 2)

/-- `K(p) = p (x S(p-z) + ½∫_{p-z}^b)` for `p + z ≥ b`. -/
def Bf (p : ℝ) : ℝ := p * (x * h.pw.G (p - z) + (h.pw.Gi b - h.pw.Gi (p - z)) / 2)

lemma Af_ai : h.Af (d - z) = E := by
  have e : h.Af (d - z) = KA x y E z a c d := by
    unfold Af KA
    have e1 : d - z + z = d := by ring
    have e2 : d - z - z = d - 2 * z := by ring
    have hle : d - 2 * z ≤ a := by linarith [h.hgap, h.hdb]
    have g1 : h.pw.G d = sD x E z a c := h.pw.G_mid h.hcd le_rfl
    have g2 : h.pw.Gi a - h.pw.Gi (d - 2 * z) = a - (d - 2 * z) := h.pw.Gi_one hle
    rw [e1, e2, g1, ← h.Gi_ac, ← h.Gi_cd]
    have : h.pw.Gi d - h.pw.Gi (d - 2 * z)
        = (a - d + 2 * z) + (h.pw.Gi c - h.pw.Gi a) + (h.pw.Gi d - h.pw.Gi c) := by
      linarith
    rw [this]
  rw [e, h.eqA]

/-- On the lower piece of firm `i`'s support the payoff is `E`. -/
lemma Af_const {p : ℝ} (hp : p ∈ Icc (d - z) (b - z)) : h.Af p = E := by
  have hder : ∀ q ∈ Icc (d - z) (b - z), HasDerivAt
      (fun q => x + y * UD x y E z a c d (q + z)
        + (h.pw.Gi (q + z) - h.pw.Gi (q - z)) / 2 - E * q⁻¹) 0 q := by
    intro q hq
    have hq0 : 0 < q := lt_of_lt_of_le h.hai hq.1
    have hU := h.UD_deriv (t := q + z) (by linarith)
    have g1 : h.pw.G (q + z) = UD x y E z a c d (q + z) :=
      h.pw.G_up (show d ≤ q + z by linarith [hq.1]) (show q + z ≤ b by linarith [hq.2])
    have g2 : h.pw.G (q - z) = 1 :=
      h.pw.G_one (show q - z ≤ a by linarith [hq.2, h.hgap])
    have H1 := (hU.comp_add_const q z).const_mul y
    have H2 := (h.pw.Gi_deriv (q + z)).comp_add_const q z
    have H3 := (h.pw.Gi_deriv (q - z)).comp_sub_const q z
    have H4 := (hasDerivAt_inv hq0.ne').const_mul E
    refine (((H1.const_add x).add ((H2.sub H3).div_const 2)).sub H4).congr_deriv ?_
    have e : q + z - z = q := by ring
    rw [g1, g2, e]
    have := h.hy.ne'
    field_simp
    ring
  have hconst := constant_of_has_deriv_right_zero
    (fun q hq => (hder q hq).continuousAt.continuousWithinAt)
    (fun q hq => (hder q (Ico_subset_Icc_self hq)).hasDerivWithinAt) p hp
  have hval : ∀ q ∈ Icc (d - z) (b - z), h.Af q = q * (x + y * UD x y E z a c d (q + z)
      + (h.pw.Gi (q + z) - h.pw.Gi (q - z)) / 2 - E * q⁻¹) + E := by
    intro q hq
    have hq0 : q ≠ 0 := (lt_of_lt_of_le h.hai hq.1).ne'
    have g1 : h.pw.G (q + z) = UD x y E z a c d (q + z) :=
      h.pw.G_up (show d ≤ q + z by linarith [hq.1]) (show q + z ≤ b by linarith [hq.2])
    unfold Af
    rw [g1]
    field_simp
    ring
  have hai : d - z ∈ Icc (d - z) (b - z) := left_mem_Icc.2 (by linarith [h.hdb])
  have h0 := hval _ hai
  rw [h.Af_ai] at h0
  have h1 : x + y * UD x y E z a c d (d - z + z)
      + (h.pw.Gi (d - z + z) - h.pw.Gi (d - z - z)) / 2 - E * (d - z)⁻¹ = 0 := by
    have : (d - z) * (x + y * UD x y E z a c d (d - z + z)
      + (h.pw.Gi (d - z + z) - h.pw.Gi (d - z - z)) / 2 - E * (d - z)⁻¹) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left h.hai.ne'
  rw [hval p hp, hconst, h1, mul_zero, zero_add]

/-- The gap parabola of firm `i`. -/
def Pf (p : ℝ) : ℝ := p * (x + ((a - p + z) + (h.pw.Gi b - h.pw.Gi a)) / 2)

lemma Bf_di : h.Bf (a + z) = h.Pf (a + z) := by
  have e : a + z - z = a := by ring
  have g : h.pw.G a = 1 := h.pw.G_one le_rfl
  unfold Bf Pf
  rw [e, g]; ring

/-- The derivative identity on the upper piece of firm `i`'s support. -/
lemma Bf_const {p0 p : ℝ} (hp0 : p0 ∈ Icc (a + z) (c + z)) (h0 : h.Bf p0 = E)
    (hp : p ∈ Icc (a + z) (c + z)) : h.Bf p = E := by
  have hder : ∀ q ∈ Icc (a + z) (c + z), HasDerivAt
      (fun q => x * Llow x E z a (q - z) + (h.pw.Gi b - h.pw.Gi (q - z)) / 2 - E * q⁻¹) 0 q := by
    intro q hq
    have hq0 : 0 < q := lt_of_lt_of_le h.haz hq.1
    have hL := hasDerivAt_Llow (x := x) (E := E) (z := z) (a := a) (t := q - z) h.haz (by linarith)
    have g : h.pw.G (q - z) = Llow x E z a (q - z) :=
      h.pw.G_low (show a ≤ q - z by linarith [hq.1]) (show q - z ≤ c by linarith [hq.2])
    have H1 := (hL.comp_sub_const q z).const_mul x
    have H3 := (h.pw.Gi_deriv (q - z)).comp_sub_const q z
    have H4 := (hasDerivAt_inv hq0.ne').const_mul E
    refine ((H1.add ((H3.const_sub (h.pw.Gi b)).div_const 2)).sub H4).congr_deriv ?_
    have e : q - z + z = q := by ring
    rw [g, e]
    have := h.hx.ne'
    field_simp
    ring
  have hconst := constant_of_has_deriv_right_zero
    (fun q hq => (hder q hq).continuousAt.continuousWithinAt)
    (fun q hq => (hder q (Ico_subset_Icc_self hq)).hasDerivWithinAt)
  have hval : ∀ q ∈ Icc (a + z) (c + z), h.Bf q = q * (x * Llow x E z a (q - z)
      + (h.pw.Gi b - h.pw.Gi (q - z)) / 2 - E * q⁻¹) + E := by
    intro q hq
    have hq0 : q ≠ 0 := (lt_of_lt_of_le h.haz hq.1).ne'
    have g : h.pw.G (q - z) = Llow x E z a (q - z) :=
      h.pw.G_low (show a ≤ q - z by linarith [hq.1]) (show q - z ≤ c by linarith [hq.2])
    unfold Bf
    rw [g]
    field_simp
    ring
  have h1 := hval p0 hp0
  rw [h0] at h1
  have h2 : x * Llow x E z a (p0 - z) + (h.pw.Gi b - h.pw.Gi (p0 - z)) / 2 - E * p0⁻¹ = 0 := by
    have : p0 * (x * Llow x E z a (p0 - z) + (h.pw.Gi b - h.pw.Gi (p0 - z)) / 2 - E * p0⁻¹) = 0 := by
      linarith
    exact (mul_eq_zero.1 this).resolve_left (lt_of_lt_of_le h.haz hp0.1).ne'
  rw [hval p hp, hconst p hp, ← hconst p0 hp0, h2, mul_zero, zero_add]

lemma di_sq : (a + z) ^ 2 ≤ 2 * E := by
  have := low_sign h.hx h.hE h.haz h.densL a (left_mem_Icc.2 h.hac.le)
  rwa [Llow_self, one_mul] at this

lemma Pf_le (hd : h.Bf (a + z) = E) {p : ℝ} (hp : p ≤ a + z) : h.Pf p ≤ E := by
  have e : ∀ q, h.Pf q = q * ((x + (a + z + (h.pw.Gi b - h.pw.Gi a)) / 2) - 1 / 2 * q) := by
    intro q; unfold Pf; ring
  rw [e]
  refine quad_left (e := a + z) (by norm_num) h.haz ?_ (by linarith [h.di_sq]) hp
  rw [← e, ← h.Bf_di, hd]

lemma Af_ci : h.Af (b - z) = h.Pf (b - z) + (b - z) * (y * UD x y E z a c d b) := by
  have e1 : b - z + z = b := by ring
  have hle : b - z - z ≤ a := by linarith [h.hgap]
  have g1 : h.pw.G b = UD x y E z a c d b := h.pw.G_up h.hdb.le le_rfl
  have g2 : h.pw.Gi a - h.pw.Gi (b - z - z) = a - (b - z - z) := h.pw.Gi_one hle
  have : h.pw.Gi b - h.pw.Gi (b - z - z) = (a - (b - z) + z) + (h.pw.Gi b - h.pw.Gi a) := by
    linarith
  unfold Af Pf
  rw [e1, g1, this]; ring

lemma Bf_di_eq : h.Bf (a + z) = E := by
  rcases h.eqB with hB | ⟨hb, hU⟩
  · have hbi : h.Bf (c + z) = E := by
      have e : c + z - z = c := by ring
      have g : h.pw.G c = sD x E z a c := h.pw.G_low h.hac.le le_rfl
      have : h.pw.Gi b - h.pw.Gi c = sD x E z a c * (d - c) + intU x y E z a c d b := by
        rw [← h.Gi_cd, ← h.Gi_db]; ring
      unfold Bf
      rw [e, g, this]
      exact hB
    exact h.Bf_const (p0 := c + z) ⟨by linarith [h.hac], le_rfl⟩ hbi
      ⟨le_rfl, by linarith [h.hac]⟩
  · have e : b - z = a + z := by linarith
    have h1 := h.Af_ci
    rw [h.Af_const (right_mem_Icc.2 (by linarith [h.hdb])), hU, mul_zero, mul_zero, add_zero,
      e] at h1
    rw [h.Bf_di, ← h1]

/-- **Lemma G**: the atom is nonnegative. -/
lemma atom_nonneg : 0 ≤ UD x y E z a c d b := by
  have h1 := h.Af_ci
  rw [h.Af_const (right_mem_Icc.2 (by linarith [h.hdb]))] at h1
  have h2 := h.Pf_le h.Bf_di_eq (p := b - z) (by linarith [h.hgap])
  have h3 : 0 < b - z := by linarith [h.hdb, h.hai]
  have h4 : 0 ≤ (b - z) * (y * UD x y E z a c d b) := by linarith
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right h4 h3) h.hy

lemma sD_nonneg : 0 ≤ sD x E z a c := by
  have := h.pw.Ub_le_G c
  have g : h.pw.G c = sD x E z a c := h.pw.G_low h.hac.le le_rfl
  rw [g] at this
  exact le_trans h.atom_nonneg this

/-- The payoff below firm `i`'s lowest price. -/
lemma Af_below {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ d - z) : h.Af p ≤ E := by
  set s := sD x E z a c with hsdef
  have hs1 : s ≤ 1 := h.sD_le_one
  have hs0 : 0 ≤ s := h.sD_nonneg
  -- the parabola where `p + z` is in the gap of `F_j`
  set C := x + y * s + ((a + z) + (h.pw.Gi c - h.pw.Gi a) + s * (z - c)) / 2 with hC
  have hQ : ∀ q, c - z ≤ q → q ≤ d - z → h.Af q = q * (C - (1 - s) / 2 * q) := by
    intro q h1 h2
    have hqa : q - z ≤ a := by linarith [h.hgap, h.hdb]
    have g1 : h.pw.G (q + z) = s := h.pw.G_mid (show c ≤ q + z by linarith)
      (show q + z ≤ d by linarith)
    have g2 : h.pw.Gi a - h.pw.Gi (q - z) = a - (q - z) := h.pw.Gi_one hqa
    have g3 : h.pw.Gi (q + z) - h.pw.Gi c = s * (q + z - c) :=
      h.pw.Gi_mid (show c ≤ q + z by linarith) (show q + z ≤ d by linarith)
    have : h.pw.Gi (q + z) - h.pw.Gi (q - z)
        = (a - (q - z)) + (h.pw.Gi c - h.pw.Gi a) + s * (q + z - c) := by linarith
    unfold Af
    rw [g1, this, hC]; ring
  have hslope : (1 - s) / 2 * (d - z) ^ 2 ≤ E := by
    have := up_sign h.hy h.hE h.hdz h.densU d (left_mem_Icc.2 h.hdb.le)
    rw [Fup_self, ← hsdef] at this
    linarith
  have hQle : ∀ q, c - z ≤ q → q ≤ d - z → h.Af q ≤ E := by
    intro q h1 h2
    rw [hQ q h1 h2]
    refine quad_left (e := d - z) (by linarith) h.hai ?_ hslope h2
    rw [← hQ _ (by linarith [h.hcd]) le_rfl, h.Af_ai]
  rcases le_or_gt (c - z) p with hcase | hcase
  · exact hQle p hcase hp
  -- left of the gap: the payoff increases up to `c - z`
  have hm : h.Af (c - z) ≤ E := hQle _ le_rfl (by linarith [h.hcd])
  have hlow : ∀ q, q ≤ a - z → h.Af q = q := by
    intro q hq
    have g1 : h.pw.G (q + z) = 1 := h.pw.G_one (show q + z ≤ a by linarith)
    have g2 : h.pw.Gi a - h.pw.Gi (q - z) = a - (q - z) :=
      h.pw.Gi_one (show q - z ≤ a by linarith [h.hz])
    have g3 : h.pw.Gi a - h.pw.Gi (q + z) = a - (q + z) :=
      h.pw.Gi_one (show q + z ≤ a by linarith)
    have : h.pw.Gi (q + z) - h.pw.Gi (q - z) = 2 * z := by linarith
    have hs' := h.hs
    unfold Af
    rw [g1, this]
    have : x + y * 1 + 2 * z / 2 = 1 := by linarith
    rw [this, mul_one]
  have hmono : ∀ q, 0 ≤ q → a - z ≤ q → q ≤ c - z → h.Af q ≤ h.Af (c - z) := by
    intro q hq0 hqa hqc
    set AL : ℝ → ℝ := fun r => r * (x + y * Llow x E z a (r + z)
      + (h.pw.Gi (r + z) - h.pw.Gi (r - z)) / 2) with hAL
    have heq : ∀ r ∈ Icc q (c - z), h.Af r = AL r := by
      intro r hr
      have g : h.pw.G (r + z) = Llow x E z a (r + z) :=
        h.pw.G_low (show a ≤ r + z by linarith [hr.1]) (show r + z ≤ c by linarith [hr.2])
      unfold Af
      rw [g]
    have hder : ∀ r ∈ Icc q (c - z), HasDerivAt AL
        (1 * (x + y * Llow x E z a (r + z) + (h.pw.Gi (r + z) - h.pw.Gi (r - z)) / 2)
          + r * (y * (Llow x E z a (r + z) / (2 * x) - E / (x * (r + z + z) ^ 2))
            + (h.pw.G (r + z) - h.pw.G (r - z)) / 2)) r := by
      intro r hr
      have hra : 0 < r + z + z := by linarith only [hr.1, hqa, h.ha, h.hz]
      have hL := hasDerivAt_Llow (x := x) (E := E) (z := z) (a := a) (t := r + z) h.haz hra
      have H1 := (hL.comp_add_const r z).const_mul y
      have H2 := (h.pw.Gi_deriv (r + z)).comp_add_const r z
      have H3 := (h.pw.Gi_deriv (r - z)).comp_sub_const r z
      exact (hasDerivAt_id r).mul ((H1.const_add x).add ((H2.sub H3).div_const 2))
    have hmonoAL : MonotoneOn AL (Icc q (c - z)) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
        (fun r hr => (hder r hr).continuousAt.continuousWithinAt)
        (fun r hr => (hder r (interior_subset hr)).hasDerivWithinAt) fun r hr => ?_
      have hr' := interior_subset hr
      have hr0 : 0 ≤ r := le_trans hq0 hr'.1
      have hrz1 : a ≤ r + z := by linarith [hr'.1]
      have hrz2 : r + z ≤ c := by linarith [hr'.2]
      have g1 : h.pw.G (r + z) = Llow x E z a (r + z) := h.pw.G_low hrz1 hrz2
      have g2 : h.pw.G (r - z) = 1 :=
        h.pw.G_one (show r - z ≤ a by linarith [h.hgap, h.hdb, h.hcd])
      have hLs : s ≤ Llow x E z a (r + z) :=
        (Llow_antitone h.hx h.hE h.haz h.densL) ⟨hrz1, hrz2⟩ (right_mem_Icc.2 h.hac.le) hrz2
      have hI : 2 * z * s ≤ h.pw.Gi (r + z) - h.pw.Gi (r - z) := by
        have hle : r - z ≤ r + z := by linarith [h.hz]
        have := intervalIntegral.integral_mono_on (μ := volume) hle
          (intervalIntegrable_const (c := s)) (h.pw.G_cont.intervalIntegrable _ _)
          fun t ht => by
            have := h.pw.G_anti ht.2
            rw [g1] at this
            exact le_trans hLs this
        rw [h.pw.int_G, intervalIntegral.integral_const, smul_eq_mul] at this
        have e : r + z - (r - z) = 2 * z := by ring
        rwa [e] at this
      rw [g1, g2, one_mul]
      have hL0 : 0 ≤ Llow x E z a (r + z) := le_trans hs0 hLs
      have hden : E / (x * (r + z + z) ^ 2) ≤ E / (x * (a + z) ^ 2) := by
        have h1 : (a + z) ^ 2 ≤ (r + z + z) ^ 2 :=
          pow_le_pow_left₀ h.haz.le (by linarith) 2
        exact div_le_div_of_nonneg_left h.hE.le (mul_pos h.hx (pow_pos h.haz 2))
          (mul_le_mul_of_nonneg_left h1 h.hx.le)
      have hder' : -(E / (x * (a + z) ^ 2))
          ≤ Llow x E z a (r + z) / (2 * x) - E / (x * (r + z + z) ^ 2) := by
        have : 0 ≤ Llow x E z a (r + z) / (2 * x) := div_nonneg hL0 (by linarith [h.hx])
        linarith
      have h1 := mul_le_mul_of_nonneg_left hder' h.hy.le
      have h2 := mul_le_mul_of_nonneg_left
        (add_le_add h1 (show (s - 1) / 2 ≤ (Llow x E z a (r + z) - 1) / 2 by linarith)) hr0
      have h3 : r ≤ max 0 (c - z) := le_trans hr'.2 (le_max_right _ _)
      have h4 : 0 ≤ y * E / (x * (a + z) ^ 2) + (1 - s) / 2 := by
        have : 0 ≤ y * E / (x * (a + z) ^ 2) :=
          div_nonneg (mul_nonneg h.hy.le h.hE.le) (mul_nonneg h.hx.le (sq_nonneg _))
        linarith
      have h5 := le_trans (mul_le_mul_of_nonneg_right h3 h4) h.condII
      rw [← hsdef] at h5
      have h6 := mul_le_mul_of_nonneg_left hLs h.hy.le
      have e : y * E / (x * (a + z) ^ 2) = y * (E / (x * (a + z) ^ 2)) := by ring
      rw [e] at h5
      nlinarith [h2, h5, h6, hI]
    rw [heq q ⟨le_rfl, hqc⟩, heq (c - z) ⟨hqc, le_rfl⟩]
    exact hmonoAL ⟨le_rfl, hqc⟩ ⟨hqc, le_rfl⟩ hqc
  rcases le_or_gt (a - z) p with h1 | h1
  · exact le_trans (hmono p hp0 h1 hcase.le) hm
  · have hac : a - z ≤ c - z := by linarith [h.hac]
    have h2 := hmono (a - z) (by linarith) le_rfl hac
    rw [hlow _ le_rfl] at h2
    rw [hlow _ h1.le]
    linarith

/-- The payoff above firm `i`'s highest price. -/
lemma Bf_above {p : ℝ} (hp : c + z < p) (hpb : p - z ≤ b) : h.Bf p ≤ E := by
  set s := sD x E z a c with hsdef
  have hQ : ∀ q, c + z ≤ q → q ≤ d + z →
      h.Bf q = q * ((x * s + (s * (d + z) + (h.pw.Gi b - h.pw.Gi d) * 1) / 2) - s / 2 * q) := by
    intro q h1 h2
    have g1 : h.pw.G (q - z) = s := h.pw.G_mid (show c ≤ q - z by linarith)
      (show q - z ≤ d by linarith)
    have g2 : h.pw.Gi (q - z) - h.pw.Gi c = s * (q - z - c) :=
      h.pw.Gi_mid (show c ≤ q - z by linarith) (show q - z ≤ d by linarith)
    have : h.pw.Gi b - h.pw.Gi (q - z) = (h.pw.Gi b - h.pw.Gi d) + s * (d - q + z) := by
      have g3 := h.Gi_cd
      rw [← hsdef] at g3
      linarith
    unfold Bf
    rw [g1, this]; ring
  have hbi : h.Bf (c + z) = E :=
    h.Bf_const (p0 := a + z) ⟨le_rfl, by linarith [h.hac]⟩ h.Bf_di_eq
      ⟨by linarith [h.hac], le_rfl⟩
  have hgapQ : ∀ q, c + z < q → q ≤ d + z → h.Bf q ≤ E := by
    intro q h1 h2
    have hcd : c < d := by linarith
    have hslope : 2 * E ≤ s * (c + z) ^ 2 := h.gapEq.resolve_left hcd.ne
    rw [hQ q h1.le h2]
    have hs0 : 0 ≤ s := h.sD_nonneg
    refine quad_right (e := c + z) (by linarith) (by linarith [h.ha, h.hac, h.hz]) ?_
      (by linarith) h1.le
    rw [← hQ _ le_rfl (by linarith [h.hcd]), hbi]
  rcases le_or_gt p (d + z) with h1 | h1
  · exact hgapQ p hp h1
  have hdi : h.Bf (d + z) ≤ E := by
    rcases h.hcd.lt_or_eq with h2 | h2
    · exact hgapQ _ (by linarith) le_rfl
    · have e : d + z = c + z := by rw [h2]
      rw [e]; exact hbi.le
  refine le_trans ?_ hdi
  set BU : ℝ → ℝ := fun r => r * (x * UD x y E z a c d (r - z)
    + (h.pw.Gi b - h.pw.Gi (r - z)) / 2) with hBU
  have heq : ∀ r ∈ Icc (d + z) p, h.Bf r = BU r := by
    intro r hr
    have g : h.pw.G (r - z) = UD x y E z a c d (r - z) :=
      h.pw.G_up (show d ≤ r - z by linarith [hr.1]) (show r - z ≤ b by linarith [hr.2])
    unfold Bf
    rw [g]
  have hder : ∀ r ∈ Icc (d + z) p, HasDerivAt BU
      (1 * (x * UD x y E z a c d (r - z) + (h.pw.Gi b - h.pw.Gi (r - z)) / 2)
        + r * (x * (-(E / (y * (r - z - z) ^ 2) - (1 - UD x y E z a c d (r - z)) / (2 * y)))
          + (-h.pw.G (r - z)) / 2)) r := by
    intro r hr
    have hr0 : 0 < r - z - z := by linarith [hr.1, h.hai]
    have H1 := ((h.UD_deriv (t := r - z) hr0).comp_sub_const r z).const_mul x
    have H3 := (h.pw.Gi_deriv (r - z)).comp_sub_const r z
    exact (hasDerivAt_id r).mul (H1.add ((H3.const_sub (h.pw.Gi b)).div_const 2))
  have hanti : AntitoneOn BU (Icc (d + z) p) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun r hr => (hder r hr).continuousAt.continuousWithinAt)
      (fun r hr => (hder r (interior_subset hr)).hasDerivWithinAt) fun r hr => ?_
    have hr' := interior_subset hr
    have ht : r - z ∈ Icc d b := ⟨by linarith [hr'.1], by linarith [hr'.2]⟩
    have h3 := h.condIII (r - z) ht
    have g : h.pw.G (r - z) = UD x y E z a c d (r - z) := h.pw.G_up ht.1 ht.2
    have hI : h.pw.Gi b - h.pw.Gi (r - z) = ∫ u in (r - z)..b, UD x y E z a c d u :=
      h.pw.Gi_up ht.1 ht.2 le_rfl
    have e : r - z + z = r := by ring
    rw [e] at h3
    rw [g, hI, one_mul]
    linear_combination h3
  have h2 := hanti (left_mem_Icc.2 h1.le) (right_mem_Icc.2 h1.le) h1.le
  rw [← heq _ (left_mem_Icc.2 h1.le), ← heq _ (right_mem_Icc.2 h1.le)] at h2
  exact h2

/-- Firm `i` against `F_j`: the payoff is `E` on its support. -/
lemma payoff_supp {p : ℝ} (hp : p ∈ Ico (d - z) (b - z) ∨ p ∈ Icc (a + z) (c + z)) :
    payoff x z (h.pw.μ h.atom_nonneg) p = E := by
  rcases hp with hp | hp
  · have hlt : p + z < b := by linarith [hp.2]
    rw [h.pw.payoff_inner h.atom_nonneg h.hz.le h.hs (show p + z < h.pw.b from hlt)]
    have g2 : h.pw.G (p - z) = 1 :=
      h.pw.G_one (show p - z ≤ a by linarith [hp.2, h.hgap])
    rw [g2, mul_one]
    exact h.Af_const (Ico_subset_Icc_self hp)
  · rw [h.pw.payoff_outer h.atom_nonneg h.hz.le h.hs (show b ≤ p + z by linarith [hp.1, h.hgap])
      (show p - z ≤ b by linarith [hp.2, h.hcd, h.hdb])]
    exact h.Bf_const (p0 := a + z) ⟨le_rfl, by linarith [h.hac]⟩ h.Bf_di_eq hp

/-- Firm `i` against `F_j`: no price does better than `E`. -/
lemma payoff_le {p : ℝ} (hp0 : 0 ≤ p) : payoff x z (h.pw.μ h.atom_nonneg) p ≤ E := by
  rcases lt_or_ge p (d - z) with h1 | h1
  · have hlt : p + z < b := by linarith [h.hdb]
    rw [h.pw.payoff_inner h.atom_nonneg h.hz.le h.hs (show p + z < h.pw.b from hlt)]
    have g2 : h.pw.G (p - z) = 1 :=
      h.pw.G_one (show p - z ≤ a by linarith [h.hgap, h.hdb])
    rw [g2, mul_one]
    exact h.Af_below hp0 h1.le
  rcases lt_or_ge p (b - z) with h2 | h2
  · exact (h.payoff_supp (Or.inl ⟨h1, h2⟩)).le
  rcases lt_or_ge p (a + z) with h3 | h3
  · rw [h.pw.payoff_outer h.atom_nonneg h.hz.le h.hs (show b ≤ p + z by linarith)
      (show p - z ≤ b by linarith [h.hac, h.hcd, h.hdb])]
    have g : h.pw.G (p - z) = 1 := h.pw.G_one (show p - z ≤ a by linarith)
    have g2 : h.pw.Gi a - h.pw.Gi (p - z) = a - (p - z) :=
      h.pw.Gi_one (show p - z ≤ a by linarith)
    have : h.pw.Gi b - h.pw.Gi (p - z) = (a - p + z) + (h.pw.Gi b - h.pw.Gi a) := by linarith
    rw [g, mul_one]
    change p * (x + (h.pw.Gi b - h.pw.Gi (p - z)) / 2) ≤ E
    rw [this]
    exact h.Pf_le h.Bf_di_eq h3.le
  rcases le_or_gt p (c + z) with h4 | h4
  · exact (h.payoff_supp (Or.inr ⟨h3, h4⟩)).le
  have hbp : b ≤ p + z := by linarith [h.hci]
  rcases le_or_gt (p - z) b with h5 | h5
  · rw [h.pw.payoff_outer h.atom_nonneg h.hz.le h.hs (show h.pw.b ≤ p + z from hbp)
      (show p - z ≤ h.pw.b from h5)]
    exact h.Bf_above h4 h5
  · rw [h.pw.payoff_beyond h.atom_nonneg h.hz.le h.hs (show h.pw.b < p - z from h5)]
    exact h.hE.le

end Side

/-- **Lemma D** (all three types T1c, T1b, T1a; Lemma G is included).  Unknowns `a1 a2 b1 b2 E1 E2`;
`c_j = b_i - z`, `d_j = a_i + z`. -/
theorem lemma_D {x1 x2 z a1 a2 b1 b2 E1 E2 : ℝ}
    (h1 : Side x1 x2 z E1 a2 (b1 - z) (a1 + z) b2)
    (h2 : Side x2 x1 z E2 a1 (b2 - z) (a2 + z) b1) :
    ∃ μ1 μ2 : Measure ℝ, PriceEq x1 x2 z μ1 μ2 ∧ value x1 z μ1 μ2 = E1
      ∧ value x2 z μ2 μ1 = E2 := by
  -- `μ1` is the distribution appearing in `h2`, `μ2` the one in `h1`
  set μ1 := h2.pw.μ h2.atom_nonneg with hμ1
  set μ2 := h1.pw.μ h1.atom_nonneg with hμ2
  have s1 : IsStrategy μ1 := h2.pw.strategy _ h2.ha.le h2.hb3
  have s2 : IsStrategy μ2 := h1.pw.strategy _ h1.ha.le h1.hb3
  have v1 : value x1 z μ1 μ2 = E1 := by
    have := s1.prob
    refine value_of_ae ?_
    filter_upwards [h2.pw.ae_supp h2.atom_nonneg] with p hp
    refine h1.payoff_supp ?_
    rcases hp with ⟨p1, p2⟩ | ⟨p1, p2⟩
    · have q1 : a1 ≤ p := p1
      have q2 : p < b2 - z := p2
      exact Or.inl ⟨by linarith, q2⟩
    · have q1 : a2 + z ≤ p := p1
      have q2 : p ≤ b1 := p2
      exact Or.inr ⟨q1, by linarith⟩
  have v2 : value x2 z μ2 μ1 = E2 := by
    have := s2.prob
    refine value_of_ae ?_
    filter_upwards [h1.pw.ae_supp h1.atom_nonneg] with p hp
    refine h2.payoff_supp ?_
    rcases hp with ⟨p1, p2⟩ | ⟨p1, p2⟩
    · have q1 : a2 ≤ p := p1
      have q2 : p < b1 - z := p2
      exact Or.inl ⟨by linarith, q2⟩
    · have q1 : a1 + z ≤ p := p1
      have q2 : p ≤ b2 := p2
      exact Or.inr ⟨q1, by linarith⟩
  exact ⟨μ1, μ2, ⟨s1, s2, fun p hp => v1.symm ▸ h1.payoff_le hp,
    fun p hp => v2.symm ▸ h2.payoff_le hp⟩, v1, v2⟩

/-! ## Lemma T2 -/

/-- Hypotheses of Lemma T2.  `x` = rival's hinterland, `y` = deviator's; `E1 = a1 = b1²/2`,
`d = a1 + z`, `b2 = c + z`, `s = S1(c)`. -/
structure T2 (x y z b1 c E2 : ℝ) : Prop where
  hx : 0 < x
  hy : 0 < y
  hz : 0 < z
  hs : x + y + z = 1
  hb1 : 0 < b1
  hE2 : 0 < E2
  hac : b1 ^ 2 / 2 < c
  hcb : c < b1
  hg : b1 < b1 ^ 2 / 2 + 2 * z
  hb3 : b1 ≤ 3
  hc3 : c + z ≤ 3
  /-- `s b2² = 2 E2` -/
  eq_s : sD x E2 z (b1 ^ 2 / 2) c * (c + z) ^ 2 = 2 * E2
  /-- atom of `F2` nonnegative -/
  delta2 : Fup x (b1 ^ 2 / 2) z (b1 ^ 2 / 2 + z) 0 (c + z) ≤ 1
  /-- density of `F2` at the top -/
  densU : Fup x (b1 ^ 2 / 2) z (b1 ^ 2 / 2 + z) 0 (c + z) * c ^ 2 ≤ b1 ^ 2
  /-- `b1 = (E q2 + m1)/2` -/
  eq_b1 : b1 = (b1 ^ 2 / 2 + z + (∫ t in (b1 ^ 2 / 2 + z)..(c + z),
      (1 - Fup x (b1 ^ 2 / 2) z (b1 ^ 2 / 2 + z) 0 t)) + (1 + y - x)) / 2
  /-- `K2(d) = E2` -/
  eq_K2 : (b1 ^ 2 / 2 + z) * (x + ((2 * x * (sD x E2 z (b1 ^ 2 / 2) c - 1)
      + 2 * E2 * (1 / (b1 ^ 2 / 2 + z) - 1 / (c + z)))
      + sD x E2 z (b1 ^ 2 / 2) c * (b1 - c)) / 2) = E2
  cond_h : (b1 - z) * (x + y * sD x E2 z (b1 ^ 2 / 2) c + ((b1 ^ 2 / 2 - b1 + 2 * z)
      + (2 * x * (sD x E2 z (b1 ^ 2 / 2) c - 1)
        + 2 * E2 * (1 / (b1 ^ 2 / 2 + z) - 1 / (c + z)))
      + sD x E2 z (b1 ^ 2 / 2) c * (b1 - c)) / 2) ≤ E2
  cond_II : max 0 (c - z) * (y * E2 / (x * (b1 ^ 2 / 2 + z) ^ 2))
      + (b1 - z) * (1 - sD x E2 z (b1 ^ 2 / 2) c) / 2
    ≤ x + y * sD x E2 z (b1 ^ 2 / 2) c + z * sD x E2 z (b1 ^ 2 / 2) c
  cond_III : ∀ t ∈ Icc (b1 ^ 2 / 2 + z) (c + z),
    y * (1 - Fup x (b1 ^ 2 / 2) z (b1 ^ 2 / 2 + z) 0 t)
      + (∫ u in t..(c + z), (1 - Fup x (b1 ^ 2 / 2) z (b1 ^ 2 / 2 + z) 0 u)) / 2
    ≤ (t + z) * (y * (b1 ^ 2 / 2 / (x * (t - z) ^ 2)
          - Fup x (b1 ^ 2 / 2) z (b1 ^ 2 / 2 + z) 0 t / (2 * x))
        + (1 - Fup x (b1 ^ 2 / 2) z (b1 ^ 2 / 2 + z) 0 t) / 2)

namespace T2
variable {x y z b1 c E2 : ℝ} (h : T2 x y z b1 c E2)
include h

/-- `E1 = a1`. -/
local notation "a1" => b1 ^ 2 / 2

lemma a1pos : 0 < a1 := by have := h.hb1; positivity

lemma s_pos : 0 < sD x E2 z a1 c := by
  have h1 : 0 < c + z := by linarith [h.a1pos, h.hac, h.hz]
  have h2 : 0 < sD x E2 z a1 c * (c + z) ^ 2 := by rw [h.eq_s]; linarith [h.hE2]
  exact pos_of_mul_pos_left h2 (sq_nonneg _)

/-- The deviator's distribution `F1`. -/
def pw1 : PW where
  a := a1
  c := c
  d := b1
  b := b1
  L := Llow x E2 z a1
  U := fun _ => sD x E2 z a1 c
  hac := h.hac.le
  hcd := h.hcb.le
  hdb := le_rfl
  hLa := Llow_self _ _ _ _
  hj := rfl
  hLc := fun t ht => (hasDerivAt_Llow (by linarith [h.a1pos, h.hz])
    (by linarith [ht.1, h.a1pos, h.hz])).continuousAt.continuousWithinAt
  hUc := continuousOn_const
  hLm := Llow_antitone h.hx h.hE2 (by linarith [h.a1pos, h.hz]) h.eq_s.le
  hUm := fun _ _ _ _ _ => le_rfl

lemma F_deriv {t : ℝ} (ht : 0 < t - z) :
    HasDerivAt (fun t => 1 - Fup x a1 z (a1 + z) 0 t)
      (-(a1 / (x * (t - z) ^ 2) - Fup x a1 z (a1 + z) 0 t / (2 * x))) t :=
  (hasDerivAt_Fup (by rw [add_sub_cancel_right]; exact h.a1pos) ht).const_sub 1

/-- The rival's distribution `F2`. -/
def pw2 : PW where
  a := a1 + z
  c := a1 + z
  d := a1 + z
  b := c + z
  L := fun _ => 1
  U := fun t => 1 - Fup x a1 z (a1 + z) 0 t
  hac := le_rfl
  hcd := le_rfl
  hdb := by linarith [h.hac]
  hLa := rfl
  hj := by rw [Fup_self, sub_zero]
  hLc := continuousOn_const
  hUc := fun t ht => (h.F_deriv (by linarith [ht.1, h.a1pos])).continuousAt.continuousWithinAt
  hLm := fun _ _ _ _ _ => le_rfl
  hUm := fun s hs t ht hst => by
    have hm := Fup_monotone (x := x) (E := a1) (z := z) (d := a1 + z) (F0 := 0) (b := c + z)
      h.hx h.a1pos (by rw [add_sub_cancel_right]; exact h.a1pos)
      (by rw [add_sub_cancel_right]; linarith [h.densU]) hs ht hst
    linarith

lemma h1nn : 0 ≤ h.pw1.U h.pw1.b := h.s_pos.le

lemma h2nn : 0 ≤ h.pw2.U h.pw2.b := by
  change (0 : ℝ) ≤ 1 - Fup x a1 z (a1 + z) 0 (c + z)
  linarith [h.delta2]

lemma Gi1_ac : h.pw1.Gi c - h.pw1.Gi a1
    = 2 * x * (sD x E2 z a1 c - 1) + 2 * E2 * (1 / (a1 + z) - 1 / (c + z)) := by
  rw [show h.pw1.Gi c - h.pw1.Gi a1 = ∫ u in a1..c, Llow x E2 z a1 u from
    h.pw1.Gi_low h.hac.le le_rfl]
  exact integral_Llow h.hx.ne' (by linarith [h.a1pos, h.hz]) h.hac.le

lemma Gi1_cb {t : ℝ} (h1 : c ≤ t) (h2 : t ≤ b1) :
    h.pw1.Gi t - h.pw1.Gi c = sD x E2 z a1 c * (t - c) := h.pw1.Gi_mid h1 h2

lemma G1_cb {t : ℝ} (h1 : c ≤ t) (h2 : t ≤ b1) : h.pw1.G t = sD x E2 z a1 c :=
  h.pw1.G_mid h1 h2

lemma Gi2_db : h.pw2.Gi (c + z) - h.pw2.Gi (a1 + z)
    = ∫ t in (a1 + z)..(c + z), (1 - Fup x a1 z (a1 + z) 0 t) :=
  h.pw2.Gi_up le_rfl h.pw2.hdb le_rfl

/-- `b1` in terms of the integral of `F2`'s survival function. -/
lemma b1_eq : b1 = y + (a1 + z + (h.pw2.Gi (c + z) - h.pw2.Gi (a1 + z)) + z) / 2 := by
  have e := h.eq_b1
  rw [← h.Gi2_db] at e
  have hs := h.hs
  linarith

/-- Firm 1 on its atom-free set and on the parabola. -/
lemma firm1_para {p : ℝ} (h1 : c ≤ p) (h2 : p ≤ a1 + 2 * z) :
    payoff y z (h.pw2.μ h.h2nn) p = p * (b1 - p / 2) := by
  have hs : y + x + z = 1 := by linarith [h.hs]
  have hpz : p - z ≤ a1 + z := by linarith
  have hb : a1 + z ≤ c + z := by linarith [h.hac]
  rw [h.pw2.payoff_outer h.h2nn h.hz.le hs (show c + z ≤ p + z by linarith)
    (show p - z ≤ c + z by linarith)]
  have g1 : h.pw2.G (p - z) = 1 := h.pw2.G_one hpz
  have g2 : h.pw2.Gi (a1 + z) - h.pw2.Gi (p - z) = a1 + z - (p - z) := h.pw2.Gi_one hpz
  have : h.pw2.Gi (c + z) - h.pw2.Gi (p - z)
      = (h.pw2.Gi (c + z) - h.pw2.Gi (a1 + z)) + (a1 + 2 * z - p) := by linarith
  change p * (y * h.pw2.G (p - z) + (h.pw2.Gi (c + z) - h.pw2.Gi (p - z)) / 2) = _
  rw [g1, this, mul_one]
  congr 1
  have := h.b1_eq
  linarith

lemma firm1_low {p : ℝ} (hp : p < a1) : payoff y z (h.pw2.μ h.h2nn) p = p := by
  have hs : y + x + z = 1 := by linarith [h.hs]
  have hz := h.hz
  rw [h.pw2.payoff_inner h.h2nn h.hz.le hs (show p + z < c + z by linarith [h.hac])]
  have g1 : h.pw2.G (p - z) = 1 := h.pw2.G_one (show p - z ≤ a1 + z by linarith)
  have g2 : h.pw2.G (p + z) = 1 := h.pw2.G_one (show p + z ≤ a1 + z by linarith)
  have g3 : h.pw2.Gi (a1 + z) - h.pw2.Gi (p - z) = a1 + z - (p - z) :=
    h.pw2.Gi_one (show p - z ≤ a1 + z by linarith)
  have g4 : h.pw2.Gi (a1 + z) - h.pw2.Gi (p + z) = a1 + z - (p + z) :=
    h.pw2.Gi_one (show p + z ≤ a1 + z by linarith)
  have : h.pw2.Gi (p + z) - h.pw2.Gi (p - z) = 2 * z := by linarith
  rw [g1, g2, this]
  have : y * 1 + x * 1 + 2 * z / 2 = 1 := by linarith
  rw [this, mul_one]

lemma firm1_supp {p : ℝ} (hp : p ∈ Ico a1 c) : payoff y z (h.pw2.μ h.h2nn) p = a1 := by
  have hs : y + x + z = 1 := by linarith [h.hs]
  have hz := h.hz
  have ha := h.a1pos
  have hg := h.hg
  have hcb := h.hcb
  set Af : ℝ → ℝ := fun q => y + x * (1 - Fup x a1 z (a1 + z) 0 (q + z))
    + (h.pw2.Gi (q + z) - h.pw2.Gi (q - z)) / 2 - a1 * q⁻¹ with hAf
  have hder : ∀ q ∈ Icc a1 c, HasDerivAt Af 0 q := by
    intro q hq
    have hq0 : 0 < q := lt_of_lt_of_le ha hq.1
    have hU := h.F_deriv (t := q + z) (by linarith)
    have g1 : h.pw2.G (q + z) = 1 - Fup x a1 z (a1 + z) 0 (q + z) :=
      h.pw2.G_up (show a1 + z ≤ q + z by linarith [hq.1]) (show q + z ≤ c + z by linarith [hq.2])
    have g2 : h.pw2.G (q - z) = 1 := h.pw2.G_one (show q - z ≤ a1 + z by linarith [hq.2])
    have H1 := (hU.comp_add_const q z).const_mul x
    have H2 := (h.pw2.Gi_deriv (q + z)).comp_add_const q z
    have H3 := (h.pw2.Gi_deriv (q - z)).comp_sub_const q z
    have H4 := (hasDerivAt_inv hq0.ne').const_mul a1
    refine (((H1.const_add y).add ((H2.sub H3).div_const 2)).sub H4).congr_deriv ?_
    have e : q + z - z = q := by ring
    rw [g1, g2, e]
    have := h.hx.ne'
    field_simp
    ring
  have hconst := constant_of_has_deriv_right_zero
    (fun q hq => (hder q hq).continuousAt.continuousWithinAt)
    (fun q hq => (hder q (Ico_subset_Icc_self hq)).hasDerivWithinAt) p (Ico_subset_Icc_self hp)
  have hval : ∀ q ∈ Ico a1 c, payoff y z (h.pw2.μ h.h2nn) q = q * Af q + a1 := by
    intro q hq
    have hq0 : q ≠ 0 := (lt_of_lt_of_le ha hq.1).ne'
    rw [h.pw2.payoff_inner h.h2nn h.hz.le hs (show q + z < c + z by linarith [hq.2])]
    have g1 : h.pw2.G (q + z) = 1 - Fup x a1 z (a1 + z) 0 (q + z) :=
      h.pw2.G_up (show a1 + z ≤ q + z by linarith [hq.1]) (show q + z ≤ c + z by linarith [hq.2])
    have g2 : h.pw2.G (q - z) = 1 := h.pw2.G_one (show q - z ≤ a1 + z by linarith [hq.2])
    rw [g1, g2]
    simp only [hAf]
    field_simp
    ring
  have h0 : Af a1 = 0 := by
    have e1 : h.pw2.Gi (a1 + z) - h.pw2.Gi (a1 - z) = a1 + z - (a1 - z) :=
      h.pw2.Gi_one (show a1 - z ≤ a1 + z by linarith)
    have e2 : h.pw2.Gi (a1 + z) - h.pw2.Gi (a1 - z) = 2 * z := by linarith
    simp only [hAf]
    rw [Fup_self, e2, mul_inv_cancel₀ ha.ne']
    linarith
  rw [hval p hp, hconst, h0, mul_zero, zero_add]

lemma firm1_le {p : ℝ} (hp0 : 0 ≤ p) : payoff y z (h.pw2.μ h.h2nn) p ≤ a1 := by
  have hs : y + x + z = 1 := by linarith [h.hs]
  have hz := h.hz
  have ha := h.a1pos
  have hg := h.hg
  have hcb := h.hcb
  have hac := h.hac
  have hpara : ∀ q : ℝ, q * (b1 - q / 2) ≤ a1 := fun q => by nlinarith [sq_nonneg (q - b1)]
  rcases lt_or_ge p a1 with h1 | h1
  · rw [h.firm1_low h1]; exact h1.le
  rcases lt_or_ge p c with h2 | h2
  · exact (h.firm1_supp ⟨h1, h2⟩).le
  rcases le_or_gt p (a1 + 2 * z) with h3 | h3
  · rw [h.firm1_para h2 h3]; exact hpara p
  rcases le_or_gt (p - z) (c + z) with h4 | h4
  swap
  · rw [h.pw2.payoff_beyond h.h2nn h.hz.le hs (show c + z < p - z from h4)]
    exact ha.le
  set U : ℝ → ℝ := fun t => 1 - Fup x a1 z (a1 + z) 0 t with hU
  set B : ℝ → ℝ := fun r => r * (y * U (r - z) + (h.pw2.Gi (c + z) - h.pw2.Gi (r - z)) / 2)
    with hB
  have heq : ∀ r ∈ Icc (a1 + 2 * z) p, payoff y z (h.pw2.μ h.h2nn) r = B r := by
    intro r hr
    rw [h.pw2.payoff_outer h.h2nn h.hz.le hs (show c + z ≤ r + z by linarith [hr.1])
      (show r - z ≤ c + z by linarith [hr.2])]
    have g : h.pw2.G (r - z) = U (r - z) :=
      h.pw2.G_up (show a1 + z ≤ r - z by linarith [hr.1]) (show r - z ≤ c + z by linarith [hr.2])
    change r * (y * h.pw2.G (r - z) + (h.pw2.Gi (c + z) - h.pw2.Gi (r - z)) / 2) = _
    rw [g]
  have hder : ∀ r ∈ Icc (a1 + 2 * z) p, HasDerivAt B
      (1 * (y * U (r - z) + (h.pw2.Gi (c + z) - h.pw2.Gi (r - z)) / 2)
        + r * (y * (-(a1 / (x * (r - z - z) ^ 2) - Fup x a1 z (a1 + z) 0 (r - z) / (2 * x)))
          + (-h.pw2.G (r - z)) / 2)) r := by
    intro r hr
    have hr0 : 0 < r - z - z := by linarith [hr.1]
    have H1 := ((h.F_deriv (t := r - z) hr0).comp_sub_const r z).const_mul y
    have H3 := (h.pw2.Gi_deriv (r - z)).comp_sub_const r z
    exact (hasDerivAt_id r).mul (H1.add ((H3.const_sub (h.pw2.Gi (c + z))).div_const 2))
  have hanti : AntitoneOn B (Icc (a1 + 2 * z) p) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun r hr => (hder r hr).continuousAt.continuousWithinAt)
      (fun r hr => (hder r (interior_subset hr)).hasDerivWithinAt) fun r hr => ?_
    have hr' := interior_subset hr
    have ht : r - z ∈ Icc (a1 + z) (c + z) := ⟨by linarith [hr'.1], by linarith [hr'.2]⟩
    have h5 := h.cond_III (r - z) ht
    have g : h.pw2.G (r - z) = U (r - z) := h.pw2.G_up ht.1 ht.2
    have hI : h.pw2.Gi (c + z) - h.pw2.Gi (r - z) = ∫ u in (r - z)..(c + z), U u :=
      h.pw2.Gi_up ht.1 ht.2 le_rfl
    have e : r - z + z = r := by ring
    rw [e] at h5
    rw [g, hI, one_mul]
    simp only [hU]
    linear_combination h5
  have h5 := hanti (left_mem_Icc.2 h3.le) (right_mem_Icc.2 h3.le) h3.le
  rw [← heq _ (left_mem_Icc.2 h3.le), ← heq _ (right_mem_Icc.2 h3.le),
    h.firm1_para (by linarith) le_rfl] at h5
  exact le_trans h5 (hpara _)

/-- Firm 2 on its support and above. -/
lemma firm2_outer {p : ℝ} (h1 : a1 + z ≤ p) (h2 : p - z ≤ b1) :
    payoff x z (h.pw1.μ h.h1nn) p
      = p * (x * h.pw1.G (p - z) + (h.pw1.Gi b1 - h.pw1.Gi (p - z)) / 2) :=
  h.pw1.payoff_outer h.h1nn h.hz.le h.hs (show b1 ≤ p + z by linarith [h.hg, h.hz])
    (show p - z ≤ b1 from h2)

lemma firm2_d : (a1 + z) * (x * h.pw1.G (a1 + z - z)
    + (h.pw1.Gi b1 - h.pw1.Gi (a1 + z - z)) / 2) = E2 := by
  have e : a1 + z - z = a1 := by ring
  have g : h.pw1.G a1 = 1 := h.pw1.G_one le_rfl
  have : h.pw1.Gi b1 - h.pw1.Gi a1
      = (2 * x * (sD x E2 z a1 c - 1) + 2 * E2 * (1 / (a1 + z) - 1 / (c + z)))
        + sD x E2 z a1 c * (b1 - c) := by
    rw [← h.Gi1_ac, ← h.Gi1_cb h.hcb.le le_rfl]; ring
  rw [e, g, this, mul_one]
  exact h.eq_K2

lemma firm2_supp {p : ℝ} (hp : p ∈ Icc (a1 + z) (c + z)) :
    payoff x z (h.pw1.μ h.h1nn) p = E2 := by
  have hz := h.hz
  have ha := h.a1pos
  have hcb := h.hcb
  set B : ℝ → ℝ := fun q => x * Llow x E2 z a1 (q - z)
    + (h.pw1.Gi b1 - h.pw1.Gi (q - z)) / 2 - E2 * q⁻¹ with hB
  have hder : ∀ q ∈ Icc (a1 + z) (c + z), HasDerivAt B 0 q := by
    intro q hq
    have hq0 : 0 < q := lt_of_lt_of_le (by linarith) hq.1
    have hL := hasDerivAt_Llow (x := x) (E := E2) (z := z) (a := a1) (t := q - z)
      (by linarith) (by linarith [hq.1])
    have g : h.pw1.G (q - z) = Llow x E2 z a1 (q - z) :=
      h.pw1.G_low (show a1 ≤ q - z by linarith [hq.1]) (show q - z ≤ c by linarith [hq.2])
    have H1 := (hL.comp_sub_const q z).const_mul x
    have H3 := (h.pw1.Gi_deriv (q - z)).comp_sub_const q z
    have H4 := (hasDerivAt_inv hq0.ne').const_mul E2
    refine ((H1.add ((H3.const_sub (h.pw1.Gi b1)).div_const 2)).sub H4).congr_deriv ?_
    have e : q - z + z = q := by ring
    rw [g, e]
    have := h.hx.ne'
    field_simp
    ring
  have hconst := constant_of_has_deriv_right_zero
    (fun q hq => (hder q hq).continuousAt.continuousWithinAt)
    (fun q hq => (hder q (Ico_subset_Icc_self hq)).hasDerivWithinAt)
  have hval : ∀ q ∈ Icc (a1 + z) (c + z), payoff x z (h.pw1.μ h.h1nn) q = q * B q + E2 := by
    intro q hq
    have hq0 : q ≠ 0 := (lt_of_lt_of_le (show 0 < a1 + z by linarith) hq.1).ne'
    rw [h.firm2_outer hq.1 (by linarith [hq.2])]
    have g : h.pw1.G (q - z) = Llow x E2 z a1 (q - z) :=
      h.pw1.G_low (show a1 ≤ q - z by linarith [hq.1]) (show q - z ≤ c by linarith [hq.2])
    rw [g]
    simp only [hB]
    field_simp
    ring
  have hd : a1 + z ∈ Icc (a1 + z) (c + z) := left_mem_Icc.2 (by linarith [h.hac])
  have h0 : B (a1 + z) = 0 := by
    have h1 := hval _ hd
    rw [h.firm2_outer le_rfl (by linarith [h.hac]), h.firm2_d] at h1
    have : (a1 + z) * B (a1 + z) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left (by linarith : (0 : ℝ) < a1 + z).ne'
  rw [hval p hp, hconst p hp, h0, mul_zero, zero_add]

lemma firm2_le {p : ℝ} (hp0 : 0 ≤ p) : payoff x z (h.pw1.μ h.h1nn) p ≤ E2 := by
  have hz := h.hz
  have ha := h.a1pos
  have hcb := h.hcb
  have hac := h.hac
  have hg := h.hg
  set s := sD x E2 z a1 c with hsdef
  have hs0 : 0 < s := h.s_pos
  have hL := Llow_antitone (x := x) (E := E2) (z := z) (a := a1) (c := c) h.hx h.hE2
    (by linarith) h.eq_s.le
  have hs1 : s ≤ 1 := by
    have := h.pw1.G_le_one c
    rwa [h.pw1.G_low h.hac.le le_rfl] at this
  have hd2 : (a1 + z) ^ 2 ≤ 2 * E2 := by
    have := low_sign (x := x) (E := E2) (z := z) (a := a1) (c := c) h.hx h.hE2 (by linarith)
      h.eq_s.le a1 (left_mem_Icc.2 h.hac.le)
    rwa [Llow_self, one_mul] at this
  rcases lt_or_ge p (a1 + z) with h1 | h1
  swap
  · rcases le_or_gt p (c + z) with h2 | h2
    · exact (h.firm2_supp ⟨h1, h2⟩).le
    rcases le_or_gt (p - z) b1 with h3 | h3
    swap
    · rw [h.pw1.payoff_beyond h.h1nn h.hz.le h.hs (show b1 < p - z from h3)]
      exact h.hE2.le
    have hQ : ∀ q, c + z ≤ q → q - z ≤ b1 →
        q * (x * h.pw1.G (q - z) + (h.pw1.Gi b1 - h.pw1.Gi (q - z)) / 2)
          = q * ((x * s + s * (b1 + z) / 2) - s / 2 * q) := by
      intro q q1 q2
      have g1 : h.pw1.G (q - z) = s := h.G1_cb (by linarith) q2
      have g2 := h.Gi1_cb (t := q - z) (by linarith) q2
      have g3 := h.Gi1_cb (t := b1) h.hcb.le le_rfl
      have : h.pw1.Gi b1 - h.pw1.Gi (q - z) = s * (b1 - q + z) := by
        rw [← hsdef] at g2 g3
        linear_combination g3 - g2
      rw [g1, this]; ring
    rw [h.firm2_outer (by linarith) h3, hQ p h2.le h3]
    refine quad_right (e := c + z) (by linarith) (by linarith) ?_ (by linarith [h.eq_s]) h2.le
    rw [← hQ _ le_rfl (by linarith), ← h.firm2_outer (by linarith) (by linarith)]
    exact h.firm2_supp ⟨by linarith, le_rfl⟩
  -- below firm 2's support
  have hPf : ∀ q, q ≤ a1 + z → b1 - z ≤ q →
      payoff x z (h.pw1.μ h.h1nn) q
        = q * ((x + (a1 + z + (h.pw1.Gi b1 - h.pw1.Gi a1)) / 2) - 1 / 2 * q) := by
    intro q q1 q2
    rw [h.pw1.payoff_outer h.h1nn h.hz.le h.hs (show b1 ≤ q + z by linarith)
      (show q - z ≤ b1 by linarith)]
    have g1 : h.pw1.G (q - z) = 1 := h.pw1.G_one (show q - z ≤ a1 by linarith)
    have g2 : h.pw1.Gi a1 - h.pw1.Gi (q - z) = a1 - (q - z) :=
      h.pw1.Gi_one (show q - z ≤ a1 by linarith)
    have : h.pw1.Gi b1 - h.pw1.Gi (q - z) = (a1 - q + z) + (h.pw1.Gi b1 - h.pw1.Gi a1) := by
      linarith
    change q * (x * h.pw1.G (q - z) + (h.pw1.Gi b1 - h.pw1.Gi (q - z)) / 2) = _
    rw [g1, this]; ring
  have hPfle : ∀ q, q ≤ a1 + z → q * ((x + (a1 + z + (h.pw1.Gi b1 - h.pw1.Gi a1)) / 2)
      - 1 / 2 * q) ≤ E2 := by
    intro q q1
    refine quad_left (e := a1 + z) (by norm_num) (by linarith) ?_ (by linarith) q1
    rw [← hPf _ le_rfl (by linarith), h.firm2_supp ⟨le_rfl, by linarith⟩]
  rcases le_or_gt (b1 - z) p with h2 | h2
  · rw [hPf p h1.le h2]; exact hPfle p h1.le
  set Af : ℝ → ℝ := fun q => q * (x + y * h.pw1.G (q + z)
    + (h.pw1.Gi (q + z) - h.pw1.Gi (q - z)) / 2) with hAf
  have hinner : ∀ q, q < b1 - z → payoff x z (h.pw1.μ h.h1nn) q = Af q := by
    intro q q1
    rw [h.pw1.payoff_inner h.h1nn h.hz.le h.hs (show q + z < b1 by linarith)]
    have g1 : h.pw1.G (q - z) = 1 := h.pw1.G_one (show q - z ≤ a1 by linarith)
    change q * (x * h.pw1.G (q - z) + y * h.pw1.G (q + z)
      + (h.pw1.Gi (q + z) - h.pw1.Gi (q - z)) / 2) = _
    rw [g1, mul_one]
  have hm : Af (b1 - z) ≤ E2 := by
    have e : b1 - z + z = b1 := by ring
    have g1 : h.pw1.G b1 = s := h.G1_cb h.hcb.le le_rfl
    have g2 : h.pw1.Gi a1 - h.pw1.Gi (b1 - z - z) = a1 - (b1 - z - z) :=
      h.pw1.Gi_one (show b1 - z - z ≤ a1 by linarith)
    have g3 := h.Gi1_ac
    have g4 := h.Gi1_cb (t := b1) h.hcb.le le_rfl
    rw [← hsdef] at g3 g4
    have : h.pw1.Gi b1 - h.pw1.Gi (b1 - z - z) = (a1 - b1 + 2 * z)
        + (2 * x * (s - 1) + 2 * E2 * (1 / (a1 + z) - 1 / (c + z))) + s * (b1 - c) := by
      linarith
    simp only [hAf]
    rw [e, g1, this]
    exact h.cond_h
  have hlow : ∀ q, q ≤ a1 - z → Af q = q := by
    intro q q1
    have g1 : h.pw1.G (q + z) = 1 := h.pw1.G_one (show q + z ≤ a1 by linarith)
    have g2 : h.pw1.Gi a1 - h.pw1.Gi (q - z) = a1 - (q - z) :=
      h.pw1.Gi_one (show q - z ≤ a1 by linarith)
    have g3 : h.pw1.Gi a1 - h.pw1.Gi (q + z) = a1 - (q + z) :=
      h.pw1.Gi_one (show q + z ≤ a1 by linarith)
    have : h.pw1.Gi (q + z) - h.pw1.Gi (q - z) = 2 * z := by linarith
    have hs' := h.hs
    simp only [hAf]
    rw [g1, this]
    have : x + y * 1 + 2 * z / 2 = 1 := by linarith
    rw [this, mul_one]
  -- integral lower bound on the window
  have hI : ∀ r : ℝ, s ≤ h.pw1.G (r + z) →
      2 * z * s ≤ h.pw1.Gi (r + z) - h.pw1.Gi (r - z) := by
    intro r hr
    have hle : r - z ≤ r + z := by linarith
    have := intervalIntegral.integral_mono_on (μ := volume) hle
      (intervalIntegrable_const (c := s)) (h.pw1.G_cont.intervalIntegrable _ _)
      fun t ht => le_trans hr (h.pw1.G_anti ht.2)
    rw [h.pw1.int_G, intervalIntegral.integral_const, smul_eq_mul] at this
    have e : r + z - (r - z) = 2 * z := by ring
    rwa [e] at this
  have hyE : 0 ≤ y * E2 / (x * (a1 + z) ^ 2) :=
    div_nonneg (mul_nonneg h.hy.le h.hE2.le) (mul_nonneg h.hx.le (sq_nonneg _))
  have hmax : 0 ≤ max 0 (c - z) * (y * E2 / (x * (a1 + z) ^ 2)) :=
    mul_nonneg (le_max_left _ _) hyE
  -- piece where `p + z` runs over the lower piece of `F1`
  have hmono1 : ∀ q r, 0 ≤ q → a1 - z ≤ q → r ≤ c - z → q ≤ r → Af q ≤ Af r := by
    intro q r q0 qa rc qr
    set AL : ℝ → ℝ := fun t => t * (x + y * Llow x E2 z a1 (t + z)
      + (h.pw1.Gi (t + z) - h.pw1.Gi (t - z)) / 2) with hAL
    have heq : ∀ t ∈ Icc q r, Af t = AL t := by
      intro t ht
      have g : h.pw1.G (t + z) = Llow x E2 z a1 (t + z) :=
        h.pw1.G_low (show a1 ≤ t + z by linarith [ht.1]) (show t + z ≤ c by linarith [ht.2])
      simp only [hAf, hAL]
      rw [g]
    have hder : ∀ t ∈ Icc q r, HasDerivAt AL
        (1 * (x + y * Llow x E2 z a1 (t + z) + (h.pw1.Gi (t + z) - h.pw1.Gi (t - z)) / 2)
          + t * (y * (Llow x E2 z a1 (t + z) / (2 * x) - E2 / (x * (t + z + z) ^ 2))
            + (h.pw1.G (t + z) - h.pw1.G (t - z)) / 2)) t := by
      intro t ht
      have ht0 : 0 < t + z + z := by linarith [ht.1]
      have hL' := hasDerivAt_Llow (x := x) (E := E2) (z := z) (a := a1) (t := t + z)
        (by linarith) ht0
      have H1 := (hL'.comp_add_const t z).const_mul y
      have H2 := (h.pw1.Gi_deriv (t + z)).comp_add_const t z
      have H3 := (h.pw1.Gi_deriv (t - z)).comp_sub_const t z
      exact (hasDerivAt_id t).mul ((H1.const_add x).add ((H2.sub H3).div_const 2))
    have hmonoAL : MonotoneOn AL (Icc q r) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
        (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hder t (interior_subset ht)).hasDerivWithinAt) fun t ht => ?_
      have ht' := interior_subset ht
      have t0 : 0 ≤ t := le_trans q0 ht'.1
      have tz1 : a1 ≤ t + z := by linarith [ht'.1]
      have tz2 : t + z ≤ c := by linarith [ht'.2]
      have g1 : h.pw1.G (t + z) = Llow x E2 z a1 (t + z) := h.pw1.G_low tz1 tz2
      have g2 : h.pw1.G (t - z) = 1 := h.pw1.G_one (show t - z ≤ a1 by linarith)
      have hLs : s ≤ Llow x E2 z a1 (t + z) := hL ⟨tz1, tz2⟩ (right_mem_Icc.2 h.hac.le) tz2
      have hI' := hI t (g1.symm ▸ hLs)
      rw [g1, g2, one_mul]
      have hL0 : 0 ≤ Llow x E2 z a1 (t + z) := le_trans hs0.le hLs
      have hden : E2 / (x * (t + z + z) ^ 2) ≤ E2 / (x * (a1 + z) ^ 2) := by
        have h5 : (a1 + z) ^ 2 ≤ (t + z + z) ^ 2 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 2
        exact div_le_div_of_nonneg_left h.hE2.le (mul_pos h.hx (pow_pos (by linarith) 2))
          (mul_le_mul_of_nonneg_left h5 h.hx.le)
      have hder' : -(E2 / (x * (a1 + z) ^ 2))
          ≤ Llow x E2 z a1 (t + z) / (2 * x) - E2 / (x * (t + z + z) ^ 2) := by
        have : 0 ≤ Llow x E2 z a1 (t + z) / (2 * x) := div_nonneg hL0 (by linarith [h.hx])
        linarith
      have k1 := mul_le_mul_of_nonneg_left hder' h.hy.le
      have k2 := mul_le_mul_of_nonneg_left
        (add_le_add k1 (show (s - 1) / 2 ≤ (Llow x E2 z a1 (t + z) - 1) / 2 by linarith)) t0
      have k3 : t * (y * E2 / (x * (a1 + z) ^ 2))
          ≤ max 0 (c - z) * (y * E2 / (x * (a1 + z) ^ 2)) :=
        mul_le_mul_of_nonneg_right (le_trans (le_trans ht'.2 rc) (le_max_right _ _)) hyE
      have k4 : t * (1 - s) ≤ (b1 - z) * (1 - s) :=
        mul_le_mul_of_nonneg_right (by linarith [ht'.2]) (by linarith)
      have k5 := h.cond_II
      rw [← hsdef] at k5
      have k6 := mul_le_mul_of_nonneg_left hLs h.hy.le
      have e : y * E2 / (x * (a1 + z) ^ 2) = y * (E2 / (x * (a1 + z) ^ 2)) := by ring
      rw [e] at k3 k5
      nlinarith [k2, k3, k4, k5, k6, hI']
    rw [heq q ⟨le_rfl, qr⟩, heq r ⟨qr, le_rfl⟩]
    exact hmonoAL ⟨le_rfl, qr⟩ ⟨qr, le_rfl⟩ qr
  -- piece where `p + z` runs over the gap of `F1`
  have hmono2 : ∀ q r, 0 ≤ q → c - z ≤ q → r ≤ b1 - z → q ≤ r → Af q ≤ Af r := by
    intro q r q0 qc rb qr
    set AL : ℝ → ℝ := fun t => t * (x + y * s
      + (h.pw1.Gi (t + z) - h.pw1.Gi (t - z)) / 2) with hAL
    have heq : ∀ t ∈ Icc q r, Af t = AL t := by
      intro t ht
      have g : h.pw1.G (t + z) = s := h.G1_cb (by linarith [ht.1]) (by linarith [ht.2])
      simp only [hAf, hAL]
      rw [g]
    have hder : ∀ t ∈ Icc q r, HasDerivAt AL
        (1 * (x + y * s + (h.pw1.Gi (t + z) - h.pw1.Gi (t - z)) / 2)
          + t * ((h.pw1.G (t + z) - h.pw1.G (t - z)) / 2)) t := by
      intro t ht
      have H2 := (h.pw1.Gi_deriv (t + z)).comp_add_const t z
      have H3 := (h.pw1.Gi_deriv (t - z)).comp_sub_const t z
      exact (hasDerivAt_id t).mul (((H2.sub H3).div_const 2).const_add (x + y * s))
    have hmonoAL : MonotoneOn AL (Icc q r) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
        (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hder t (interior_subset ht)).hasDerivWithinAt) fun t ht => ?_
      have ht' := interior_subset ht
      have t0 : 0 ≤ t := le_trans q0 ht'.1
      have g1 : h.pw1.G (t + z) = s := h.G1_cb (by linarith [ht'.1]) (by linarith [ht'.2])
      have g2 : h.pw1.G (t - z) = 1 := h.pw1.G_one (show t - z ≤ a1 by linarith [ht'.2])
      have hI' := hI t g1.ge
      rw [g1, g2, one_mul]
      have k4 : t * (1 - s) ≤ (b1 - z) * (1 - s) :=
        mul_le_mul_of_nonneg_right (le_trans ht'.2 rb) (by linarith)
      have k5 := h.cond_II
      rw [← hsdef] at k5
      nlinarith [k4, k5, hI', hmax]
    rw [heq q ⟨le_rfl, qr⟩, heq r ⟨qr, le_rfl⟩]
    exact hmonoAL ⟨le_rfl, qr⟩ ⟨qr, le_rfl⟩ qr
  have hcb' : c - z ≤ b1 - z := by linarith
  have hge : ∀ q, 0 ≤ q → a1 - z ≤ q → q ≤ b1 - z → Af q ≤ E2 := by
    intro q q0 qa qb
    refine le_trans ?_ hm
    rcases le_or_gt q (c - z) with k | k
    · have m1 := hmono1 q (c - z) q0 qa le_rfl k
      rcases le_or_gt 0 (c - z) with k0 | k0
      · exact le_trans m1 (hmono2 (c - z) (b1 - z) k0 le_rfl le_rfl hcb')
      · linarith
    · exact hmono2 q (b1 - z) q0 k.le le_rfl qb
  rw [hinner p h2]
  rcases le_or_gt (a1 - z) p with k | k
  · exact hge p hp0 k h2.le
  · have m := hge (a1 - z) (by linarith only [hp0, k]) le_rfl (by linarith only [h.hac, h.hcb])
    have l1 : Af (a1 - z) = a1 - z := hlow (a1 - z) le_rfl
    have l2 : Af p = p := hlow p (le_of_lt k)
    exact le_trans (le_of_eq l2) (le_trans (le_of_lt k) (le_trans (le_of_eq l1.symm) m))

end T2

/-- **Lemma T2**: the deviator's equilibrium far out.  Profits `E1 = b1²/2` and `E2`. -/
theorem lemma_T2 {x y z b1 c E2 : ℝ} (h : T2 x y z b1 c E2) :
    ∃ μ1 μ2 : Measure ℝ, PriceEq y x z μ1 μ2 ∧ value y z μ1 μ2 = b1 ^ 2 / 2
      ∧ value x z μ2 μ1 = E2 := by
  set μ1 := h.pw1.μ h.h1nn with hμ1
  set μ2 := h.pw2.μ h.h2nn with hμ2
  have s1 : IsStrategy μ1 := h.pw1.strategy _ h.a1pos.le h.hb3
  have s2 : IsStrategy μ2 := h.pw2.strategy _
    (show 0 ≤ b1 ^ 2 / 2 + z by linarith [h.a1pos, h.hz]) h.hc3
  have v1 : value y z μ1 μ2 = b1 ^ 2 / 2 := by
    have := s1.prob
    refine value_of_ae ?_
    filter_upwards [h.pw1.ae_supp h.h1nn] with p hp
    rcases hp with hp | ⟨p1, p2⟩
    · exact h.firm1_supp hp
    · have e : p = b1 := le_antisymm p2 p1
      rw [e, hμ2, h.firm1_para h.hcb.le h.hg.le]
      ring
  have v2 : value x z μ2 μ1 = E2 := by
    have := s2.prob
    refine value_of_ae ?_
    filter_upwards [h.pw2.ae_supp h.h2nn] with p hp
    rcases hp with ⟨p1, p2⟩ | hp
    · exact absurd p2 (not_lt.2 p1)
    · exact h.firm2_supp hp
  exact ⟨μ1, μ2, ⟨s1, s2, fun p hp => v1.symm ▸ h.firm1_le hp,
    fun p hp => v2.symm ▸ h.firm2_le hp⟩, v1, v2⟩

end Hotelling

#print axioms Hotelling.lemma_D
#print axioms Hotelling.lemma_T2
