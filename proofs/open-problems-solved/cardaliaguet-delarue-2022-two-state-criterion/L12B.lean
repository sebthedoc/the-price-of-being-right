/- L12B.lean: MAIN7 Lemma 12 (ii). No Feynman-Kac: with g' replaced by a polynomial h, the formulas for
V*_x and -p*_x still solve the limit equations exactly, and are C^1; first touching as in (i). -/
import L12

set_option linter.all false
set_option maxHeartbeats 800000

namespace L12

open Set Real Filter Exit FIN
open scoped Topology

/-! ### the two formulas, v standing for g'(y) -/

/-- V*_x, with q1 = 1 + t u/2 and u = g(y) -/
noncomputable def At (β t y u v : ℝ) : ℝ := -β * v / ((1+t*u/2) * (1+t*u/2 + t*y*v))
/-- -p*_x -/
noncomputable def Dt (t y u v : ℝ) : ℝ := -v / ((1+t*u/2)^3 * (1+t*u/2 + t*y*v))
/-- derivative of At along a path: dt = dt/ds, yd = dy/ds, ud = du/ds, vd = dv/ds -/
noncomputable def Ad (β t y u v dt yd ud vd : ℝ) : ℝ :=
  -β * (vd * ((1+t*u/2) * (1+t*u/2 + t*y*v)) - v * (((dt*u + t*ud)/2) * (1+t*u/2 + t*y*v)
    + (1+t*u/2) * ((dt*u + t*ud)/2 + (dt*y + t*yd)*v + t*y*vd))) / ((1+t*u/2) * (1+t*u/2 + t*y*v))^2
noncomputable def Dd (t y u v dt yd ud vd : ℝ) : ℝ :=
  -(vd * ((1+t*u/2)^3 * (1+t*u/2 + t*y*v)) - v * ((3*(1+t*u/2)^2*((dt*u + t*ud)/2)) * (1+t*u/2 + t*y*v)
    + (1+t*u/2)^3 * ((dt*u + t*ud)/2 + (dt*y + t*yd)*v + t*y*vd))) / ((1+t*u/2)^3 * (1+t*u/2 + t*y*v))^2

lemma path_der {S : Set ℝ} {s β dt yd ud vd : ℝ} {τ y u v : ℝ → ℝ} (hτ : HasDerivWithinAt τ dt S s)
    (hy : HasDerivWithinAt y yd S s) (hu : HasDerivWithinAt u ud S s) (hv : HasDerivWithinAt v vd S s)
    (q1 : 1 + τ s * u s/2 ≠ 0) (q2 : 1 + τ s * u s/2 + τ s * y s * v s ≠ 0) :
    HasDerivWithinAt (fun s => At β (τ s) (y s) (u s) (v s)) (Ad β (τ s) (y s) (u s) (v s) dt yd ud vd) S s ∧
    HasDerivWithinAt (fun s => Dt (τ s) (y s) (u s) (v s)) (Dd (τ s) (y s) (u s) (v s) dt yd ud vd) S s := by
  have Q1 := ((hτ.mul hu).div_const 2).const_add 1
  have Q2 := Q1.add ((hτ.mul hy).mul hv)
  constructor
  · have k := (hv.const_mul (-β)).div (Q1.mul Q2) (mul_ne_zero q1 q2)
    refine k.congr_deriv ?_
    unfold Ad; simp only [Pi.mul_apply, Pi.add_apply, Pi.pow_apply]; ring
  · have k := hv.neg.div ((Q1.pow 3).mul Q2) (mul_ne_zero (pow_ne_zero 3 q1) q2)
    refine k.congr_deriv ?_
    unfold Dd; simp only [Pi.mul_apply, Pi.add_apply, Pi.pow_apply, Pi.neg_apply]; push_cast; ring

/-- **the limit equations hold for every v**, not only v = g'(y): along x = y q1^2, with p = u/q1 -/
lemma A_eq (β t y u v gd hd w : ℝ) (q1 : 1 + t*u/2 ≠ 0) (q2 : 1 + t*u/2 + t*y*v ≠ 0) :
    let x := y*(1+t*u/2)^2
    let P := u/(1+t*u/2)
    Ad β t y u v 1 (-(x*P)*w) (gd*(-(x*P)*w)) (hd*(-(x*P)*w))
      = -(x*P) * Ad β t y u v 0 w (gd*w) (hd*w) - (P - x * Dt t y u v) * At β t y u v := by
  intro x P
  simp only [x, P, Ad, At, Dt]
  set q := 1 + t*u/2 with hq
  set r := q + t*y*v with hr
  clear_value r q
  field_simp
  rw [hr, hq]; ring

lemma D_eq (t y u v gd hd w : ℝ) (q1 : 1 + t*u/2 ≠ 0) (q2 : 1 + t*u/2 + t*y*v ≠ 0) :
    let x := y*(1+t*u/2)^2
    let P := u/(1+t*u/2)
    Dd t y u v 1 (-(x*P)*w) (gd*(-(x*P)*w)) (hd*(-(x*P)*w))
      = -(x*P) * Dd t y u v 0 w (gd*w) (hd*w) - (2*P - x * Dt t y u v) * Dt t y u v := by
  intro x P
  simp only [x, P, Dd, Dt]
  set q := 1 + t*u/2 with hq
  set r := q + t*y*v with hr
  clear_value r q
  field_simp
  rw [hr, hq]; ring

lemma At_diff (β t y u v w : ℝ) (q1 : 1 + t*u/2 ≠ 0) (a : 1 + t*u/2 + t*y*v ≠ 0) (b : 1 + t*u/2 + t*y*w ≠ 0) :
    At β t y u v - At β t y u w = -β * (v - w) / ((1+t*u/2 + t*y*v) * (1+t*u/2 + t*y*w)) := by
  unfold At
  set q := 1 + t*u/2 with hq
  set r := q + t*y*v with hr
  set z := q + t*y*w with hz
  clear_value r z q
  field_simp
  rw [hr, hz]; ring

lemma Dt_diff (t y u v w : ℝ) (q1 : 1 + t*u/2 ≠ 0) (a : 1 + t*u/2 + t*y*v ≠ 0) (b : 1 + t*u/2 + t*y*w ≠ 0) :
    Dt t y u v - Dt t y u w = -(v - w) / ((1+t*u/2)^2 * (1+t*u/2 + t*y*v) * (1+t*u/2 + t*y*w)) := by
  unfold Dt
  set q := 1 + t*u/2 with hq
  set r := q + t*y*v with hr
  set z := q + t*y*w with hz
  clear_value r z q
  field_simp
  rw [hr, hz]; ring

/-- continuity of the two derivative formulas -/
lemma Ad_cont {S : Set (ℝ × ℝ)} {β : ℝ} {t y u v dt yd ud vd : ℝ × ℝ → ℝ} (ht : ContinuousOn t S)
    (hy : ContinuousOn y S) (hu : ContinuousOn u S) (hv : ContinuousOn v S) (hdt : ContinuousOn dt S)
    (hyd : ContinuousOn yd S) (hud : ContinuousOn ud S) (hvd : ContinuousOn vd S)
    (n1 : ∀ p ∈ S, 1 + t p * u p/2 ≠ 0) (n2 : ∀ p ∈ S, 1 + t p * u p/2 + t p * y p * v p ≠ 0) :
    ContinuousOn (fun p => Ad β (t p) (y p) (u p) (v p) (dt p) (yd p) (ud p) (vd p)) S ∧
    ContinuousOn (fun p => Dd (t p) (y p) (u p) (v p) (dt p) (yd p) (ud p) (vd p)) S := by
  have Q1 : ContinuousOn (fun p => 1 + t p * u p/2) S := continuousOn_const.add ((ht.mul hu).div_const 2)
  have Q2 : ContinuousOn (fun p => 1 + t p * u p/2 + t p * y p * v p) S := Q1.add ((ht.mul hy).mul hv)
  have d1 : ContinuousOn (fun p => (dt p * u p + t p * ud p)/2) S := ((hdt.mul hu).add (ht.mul hud)).div_const 2
  have d2 : ContinuousOn (fun p => (dt p * u p + t p * ud p)/2 + (dt p * y p + t p * yd p) * v p
      + t p * y p * vd p) S := (d1.add (((hdt.mul hy).add (ht.mul hyd)).mul hv)).add ((ht.mul hy).mul hvd)
  constructor
  · unfold Ad
    exact (continuousOn_const.mul ((hvd.mul (Q1.mul Q2)).sub (hv.mul ((d1.mul Q2).add (Q1.mul d2))))).div
      ((Q1.mul Q2).pow 2) fun p hp => pow_ne_zero 2 (mul_ne_zero (n1 p hp) (n2 p hp))
  · unfold Dd
    exact (((hvd.mul ((Q1.pow 3).mul Q2)).sub (hv.mul ((((continuousOn_const.mul (Q1.pow 2)).mul d1).mul Q2).add
      ((Q1.pow 3).mul d2)))).neg).div (((Q1.pow 3).mul Q2).pow 2)
        fun p hp => pow_ne_zero 2 (mul_ne_zero (pow_ne_zero 3 (n1 p hp)) (n2 p hp))

/-- the system of errors: A_i and B_i -/
lemma A_der {β S : ℝ} {g : ℝ → ℝ} {M : ℕ} {V W : ℕ → ℝ → ℝ} (h : Sys β S g M V W) {n : ℕ} (nM : n < M)
    {t : ℝ} (ht : t ∈ Icc 0 S) :
    HasDerivWithinAt (fun t => (M:ℝ) * (V (n+1) t - V n t))
      ((n:ℝ) * pp V W (n-1) t * ((M:ℝ) * (V n t - V (n-1) t) - (M:ℝ) * (V (n+1) t - V n t))
        + (((n:ℝ)/M) * ((M:ℝ) * (pp V W (n-1) t - pp V W n t)) - pp V W n t) * ((M:ℝ) * (V (n+1) t - V n t)))
      (Icc 0 S) t := by
  have M0 : (M:ℝ) ≠ 0 := by
    have : 0 < M := by omega
    positivity
  have k := ((h.Veq (n+1) nM t ht).sub (h.Veq n nM.le t ht)).const_mul (M:ℝ)
  refine k.congr_deriv ?_
  rcases Nat.eq_zero_or_pos n with n0 | n0
  · subst n0; simp; ring
  · have e : (((n+1:ℕ)):ℝ) = (n:ℝ)+1 := by push_cast; ring
    rw [e, Nat.add_sub_cancel]
    field_simp
    ring

lemma B_der {β S : ℝ} {g : ℝ → ℝ} {M : ℕ} {V W : ℕ → ℝ → ℝ} (h : Sys β S g M V W) {n : ℕ} (n1 : 1 ≤ n)
    (nM : n ≤ M) {t : ℝ} (ht : t ∈ Icc 0 S) :
    HasDerivWithinAt (fun t => (M:ℝ) * (W (n-1) t - W n t))
      (((n:ℝ)-1) * pp V W (n-1) t * ((M:ℝ) * (W (n-1-1) t - W (n-1) t) - (M:ℝ) * (W (n-1) t - W n t))
        + ((((n:ℝ)/M) - 1/M) * ((M:ℝ) * (pp V W (n-1) t - pp V W n t)) - pp V W n t)
            * ((M:ℝ) * (W (n-1) t - W n t))
        - ((M:ℝ) * (pp V W (n-1) t - pp V W n t)) * ((pp V W n t + pp V W (n-1) t)/2))
      (Icc 0 S) t := by
  have M0 : (M:ℝ) ≠ 0 := by
    have : 0 < M := by omega
    positivity
  have k := ((h.Weq (n-1) (by omega) t ht).sub (h.Weq n nM t ht)).const_mul (M:ℝ)
  refine k.congr_deriv ?_
  have e : ((n-1 : ℕ):ℝ) = (n:ℝ)-1 := by rw [Nat.cast_sub n1, Nat.cast_one]
  rw [e]
  field_simp
  ring

variable {g g' : ℝ → ℝ} {s0 x1 : ℝ}

set_option maxHeartbeats 4000000 in
/-- **Lemma 12 (ii)** -/
theorem lemma12ii (d : Data g g') {β : ℝ} (β0 : 0 ≤ β) (s00 : 0 ≤ s0) (x10 : 0 ≤ x1) (x11 : x1 ≤ 1)
    (R : Region g g' s0 x1) {e : ℝ} (e0 : 0 < e) :
    ∀ᶠ M : ℕ in atTop, ∀ V W : ℕ → ℝ → ℝ, Sys β s0 g M V W → ∀ t ∈ Icc 0 s0,
      (∀ i < M, (i:ℝ)/M ≤ x1 → |(M:ℝ) * (V (i+1) t - V i t) - Vx β g g' t ((i:ℝ)/M)| ≤ e) ∧
      (∀ i, 1 ≤ i → i ≤ M → (i:ℝ)/M ≤ x1 → |(M:ℝ) * (W (i-1) t - W i t) - (-(Wx β g g' t ((i:ℝ)/M)))| ≤ e) := by
  have g0 := g0_pos d
  obtain ⟨κ, κ0, hκ⟩ := kappa d R
  obtain ⟨Gm, hGm⟩ := isCompact_Icc.exists_bound_of_continuousOn d.dcont
  have Gm0 : 0 ≤ Gm := (norm_nonneg _).trans (hGm 0 ⟨le_rfl, zero_le_one⟩)
  set q := 1 + s0 * g 0/2 with hq
  have q1 : 1 ≤ q := by have := mul_nonneg s00 g0.le; linarith
  set m := κ/q with hm
  have m0 : 0 < m := div_pos κ0 (by linarith)
  set ρ1 := min 1 (m/(2*(s0+1))) with hρ1
  have ρ10 : 0 < ρ1 := lt_min one_pos (div_pos m0 (by linarith))
  have sρ : s0 * ρ1 ≤ m/2 := by
    have a : ρ1 * (2*(s0+1)) ≤ m := (le_div_iff₀ (by linarith)).1 (min_le_right _ _)
    nlinarith
  set Db := (Gm+1) * (2/m) with hDb
  set Ab := β * Db with hAb
  set Bb := Ab + Db with hBb
  have Db0 : 0 ≤ Db := mul_nonneg (by linarith) (div_nonneg (by norm_num) m0.le)
  have Ab0 : 0 ≤ Ab := mul_nonneg β0 Db0
  have Bb0 : 0 ≤ Bb := add_nonneg Ab0 Db0
  set C := 2*Ab + 2*Bb + Db + 3*g 0 + 4 with hC
  set Kc := C + 1 with hKc
  have Kc0 : 0 ≤ Kc := by linarith
  set η := min e 1 / 2 * exp (-(Kc * s0)) with hη
  have me : 0 < min e 1 := lt_min e0 one_pos
  have η0 : 0 < η := mul_pos (by linarith) (exp_pos _)
  -- basic facts about the label
  have Ym : ∀ t ∈ Icc 0 s0, ∀ x ∈ Icc 0 x1, Y g t x ∈ Icc (0:ℝ) 1 ∧ X g (Y g t x) t = x := fun t ht x hx =>
    Y_spec d ht.1 hx.1 (hx.2.trans x11)
  have Q : ∀ t ∈ Icc 0 s0, ∀ x ∈ Icc 0 x1, 1 ≤ 1 + t * G g t x/2 ∧ 1 + t * G g t x/2 ≤ q ∧
      m ≤ 1 + t * G g t x/2 + t * Y g t x * g' (Y g t x) := fun t ht x hx => by
    have y := Ym t ht x hx
    have gp := (d.pos _ y.1).le
    have a := mul_nonneg ht.1 gp
    have b : t * G g t x ≤ s0 * g 0 := mul_le_mul ht.2 (g_le d y.1) gp s00
    have a' : 1 ≤ 1 + t * G g t x/2 := by unfold G; linarith
    have b' : 1 + t * G g t x/2 ≤ q := by rw [hq]; linarith
    refine ⟨a', b', ?_⟩
    have k := hκ t ht _ y.1 (y.2.le.trans hx.2)
    have id : Xy g g' t (Y g t x)
        = (1 + t * G g t x/2) * (1 + t * G g t x/2 + t * Y g t x * g' (Y g t x)) := by
      unfold Xy lam G; ring
    rw [id] at k
    have pos : 0 < 1 + t * G g t x/2 + t * Y g t x * g' (Y g t x) :=
      pos_of_mul_pos_right (κ0.trans_le k) (by linarith)
    rw [hm, div_le_iff₀ (by linarith)]
    exact k.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left b' pos.le)
  -- every v near g' keeps q2 away from 0
  have Q2 : ∀ t ∈ Icc 0 s0, ∀ x ∈ Icc 0 x1, ∀ v : ℝ, |v - g' (Y g t x)| ≤ ρ1 →
      m/2 ≤ 1 + t * G g t x/2 + t * Y g t x * v := fun t ht x hx v hv => by
    have y := (Ym t ht x hx).1
    have k := (Q t ht x hx).2.2
    have ty : t * Y g t x ≤ s0 := (mul_le_of_le_one_right ht.1 y.2).trans ht.2
    have ty0 : 0 ≤ t * Y g t x := mul_nonneg ht.1 y.1
    have : |t * Y g t x * (v - g' (Y g t x))| ≤ m/2 := by
      rw [abs_mul, abs_of_nonneg ty0]
      exact (mul_le_mul ty hv (abs_nonneg _) s00).trans sρ
    have := (abs_le.1 this).1
    nlinarith
  have inv2 : ∀ a : ℝ, m/2 ≤ a → 0 < a ∧ 1/a ≤ 2/m := fun a ha => by
    have a0 : 0 < a := lt_of_lt_of_le (by linarith) ha
    refine ⟨a0, ?_⟩
    rw [div_le_div_iff₀ a0 m0]; linarith
  -- the polynomial
  set ρ := min ρ1 (min (η/(2*(β+2))) (min e 1/2 / ((β+1) * (2/m) * (2/m) * 2 + 1))) with hρ
  have den : 0 < (β+1) * (2/m) * (2/m) * 2 + 1 := by
    have : 0 ≤ (β+1) * (2/m) * (2/m) * 2 := by positivity
    linarith
  have ρ0 : 0 < ρ := lt_min ρ10 (lt_min (div_pos η0 (by linarith)) (div_pos (by linarith) den))
  have ρρ1 : ρ ≤ ρ1 := min_le_left _ _
  obtain ⟨hp, hpa⟩ := exists_polynomial_near_of_continuousOn 0 1 g' d.dcont ρ ρ0
  set H : ℝ → ℝ := fun y => hp.eval y with hH
  set H' : ℝ → ℝ := fun y => hp.derivative.eval y with hH'
  have Hd : ∀ y, HasDerivAt H (H' y) y := fun y => hp.hasDerivAt y
  have Hc : Continuous H := hp.continuous
  have H'c : Continuous H' := hp.derivative.continuous
  have near : ∀ y ∈ Icc (0:ℝ) 1, |H y - g' y| ≤ ρ := fun y hy => (hpa y hy).le
  have Hb : ∀ y ∈ Icc (0:ℝ) 1, |H y| ≤ Gm + 1 := fun y hy => by
    have a := near y hy
    have b := hGm y hy
    rw [Real.norm_eq_abs] at b
    have c : |H y| ≤ |H y - g' y| + |g' y| := by
      have := abs_add_le (H y - g' y) (g' y); simpa using this
    have d1 : ρ ≤ 1 := ρρ1.trans (min_le_left _ _)
    linarith
  -- the approximate branch
  set Af : ℝ → ℝ → ℝ := fun t x => At β t (Y g t x) (G g t x) (H (Y g t x)) with hAf
  set Df : ℝ → ℝ → ℝ := fun t x => Dt t (Y g t x) (G g t x) (H (Y g t x)) with hDf
  set Bf : ℝ → ℝ → ℝ := fun t x => Df t x - Af t x with hBf
  set Yx : ℝ → ℝ → ℝ := fun t x => (Xy g g' t (Y g t x))⁻¹ with hYx
  set Ax : ℝ → ℝ → ℝ := fun t x => Ad β t (Y g t x) (G g t x) (H (Y g t x)) 0 (Yx t x)
    (g' (Y g t x) * Yx t x) (H' (Y g t x) * Yx t x) with hAx
  set Dx : ℝ → ℝ → ℝ := fun t x => Dd t (Y g t x) (G g t x) (H (Y g t x)) 0 (Yx t x)
    (g' (Y g t x) * Yx t x) (H' (Y g t x) * Yx t x) with hDx
  set Bx : ℝ → ℝ → ℝ := fun t x => Dx t x - Ax t x with hBx
  have nz : ∀ t ∈ Icc 0 s0, ∀ x ∈ Icc 0 x1, 1 + t * G g t x/2 ≠ 0 ∧
      1 + t * G g t x/2 + t * Y g t x * H (Y g t x) ≠ 0 := fun t ht x hx => by
    have a := (Q t ht x hx).1
    have b := Q2 t ht x hx _ ((near _ (Ym t ht x hx).1).trans ρρ1)
    exact ⟨(by linarith : (0:ℝ) < 1 + t * G g t x/2).ne', (inv2 _ b).1.ne'⟩
  have bound : ∀ t ∈ Icc 0 s0, ∀ x ∈ Icc 0 x1, |Af t x| ≤ Ab ∧ |Df t x| ≤ Db ∧ |Bf t x| ≤ Bb := by
    intro t ht x hx
    have y := (Ym t ht x hx).1
    have a := (Q t ht x hx).1
    have b := inv2 _ (Q2 t ht x hx _ ((near _ y).trans ρρ1))
    have key : ∀ k : ℝ, 1 ≤ k → |H (Y g t x)| / (k * (1 + t * G g t x/2 + t * Y g t x * H (Y g t x))) ≤ Db := by
      intro k k1
      set a2 := 1 + t * G g t x/2 + t * Y g t x * H (Y g t x) with ha2
      have : |H (Y g t x)| / (k * a2) ≤ |H (Y g t x)| / a2 :=
        div_le_div_of_nonneg_left (abs_nonneg _) b.1 (le_mul_of_one_le_left b.1.le k1)
      refine this.trans ?_
      rw [div_eq_mul_one_div, hDb]
      exact mul_le_mul (Hb _ y) b.2 (div_nonneg zero_le_one b.1.le) (by linarith)
    have q10 : 0 < 1 + t * G g t x/2 := by linarith
    have A1 : |Af t x| ≤ Ab := by
      have id : |Af t x| = β * (|H (Y g t x)| / ((1 + t * G g t x/2)
          * (1 + t * G g t x/2 + t * Y g t x * H (Y g t x)))) := by
        simp only [hAf, At]
        rw [abs_div, abs_mul, abs_neg, abs_of_nonneg β0, abs_of_pos (mul_pos q10 b.1), mul_div_assoc]
      rw [id, hAb]
      exact mul_le_mul_of_nonneg_left (key _ a) β0
    have D1 : |Df t x| ≤ Db := by
      have id : |Df t x| = |H (Y g t x)| / ((1 + t * G g t x/2)^3
          * (1 + t * G g t x/2 + t * Y g t x * H (Y g t x))) := by
        simp only [hDf, Dt]
        rw [abs_div, abs_neg, abs_of_pos (mul_pos (pow_pos q10 3) b.1)]
      rw [id]
      exact key _ (one_le_pow₀ a)
    refine ⟨A1, D1, ?_⟩
    simp only [hBf]
    exact (abs_sub _ _).trans (by rw [hBb]; linarith)
  -- distance from the true branch
  have dist : ∀ t ∈ Icc 0 s0, ∀ x ∈ Icc 0 x1, |Af t x - Vx β g g' t x| ≤ min e 1/2
      ∧ |Bf t x - (-(Wx β g g' t x))| ≤ min e 1/2 := by
    intro t ht x hx
    have y := (Ym t ht x hx).1
    have a := (Q t ht x hx).1
    have b := inv2 _ (Q2 t ht x hx _ ((near _ y).trans ρρ1))
    have c := inv2 _ (Q2 t ht x hx (g' (Y g t x)) (by rw [sub_self, abs_zero]; exact ρ10.le))
    have q10 : 0 < 1 + t * G g t x/2 := by linarith
    have q2t : 0 < 1 + t * G g t x/2 + t * Y g t x * g' (Y g t x) := c.1
    have Xyid : Xy g g' t (Y g t x)
        = (1 + t * G g t x/2) * (1 + t * G g t x/2 + t * Y g t x * g' (Y g t x)) := by unfold Xy lam G; ring
    have eA : Vx β g g' t x = At β t (Y g t x) (G g t x) (g' (Y g t x)) := by
      unfold Vx Gx At
      rw [Xyid]; field_simp
    have eD : -(Wx β g g' t x) = Dt t (Y g t x) (G g t x) (g' (Y g t x)) - Vx β g g' t x := by
      unfold Wx
      have : Gx g g' t x / (1 + t * G g t x/2)^2 = -(Dt t (Y g t x) (G g t x) (g' (Y g t x))) := by
        unfold Gx Dt
        rw [Xyid]
        set w := 1 + t * G g t x/2 with hw
        field_simp
      rw [this]; ring
    have pr : |H (Y g t x) - g' (Y g t x)| /
        ((1 + t * G g t x/2 + t * Y g t x * H (Y g t x)) * (1 + t * G g t x/2 + t * Y g t x * g' (Y g t x)))
          ≤ ρ * (2/m) * (2/m) := by
      rw [div_eq_mul_one_div, ← one_div_mul_one_div, ← mul_assoc]
      exact mul_le_mul (mul_le_mul (near _ y) b.2 (div_nonneg zero_le_one b.1.le) ρ0.le) c.2
        (div_nonneg zero_le_one c.1.le) (mul_nonneg ρ0.le (div_nonneg (by norm_num) m0.le))
    have dA : |Af t x - Vx β g g' t x| ≤ β * (ρ * (2/m) * (2/m)) := by
      rw [eA]; simp only [hAf]
      rw [At_diff _ _ _ _ _ _ q10.ne' b.1.ne' c.1.ne', abs_div, abs_mul, abs_neg, abs_of_nonneg β0,
        abs_of_pos (mul_pos b.1 c.1), mul_div_assoc]
      exact mul_le_mul_of_nonneg_left pr β0
    have dD : |Df t x - Dt t (Y g t x) (G g t x) (g' (Y g t x))| ≤ ρ * (2/m) * (2/m) := by
      simp only [hDf]
      rw [Dt_diff _ _ _ _ _ q10.ne' b.1.ne' c.1.ne', abs_div, abs_neg,
        abs_of_pos (mul_pos (mul_pos (pow_pos q10 2) b.1) c.1)]
      refine le_trans (div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos b.1 c.1) ?_) pr
      have p3 : 1 ≤ (1 + t * G g t x/2)^2 := one_le_pow₀ a
      nlinarith [mul_le_mul_of_nonneg_right p3 (mul_pos b.1 c.1).le]
    have small : (β+1) * (ρ * (2/m) * (2/m)) ≤ min e 1/2 := by
      have k : ρ * ((β+1) * (2/m) * (2/m) * 2 + 1) ≤ min e 1/2 :=
        (le_div_iff₀ den).1 ((min_le_right _ _).trans (min_le_right _ _))
      have n0 : 0 ≤ (β+1) * (2/m) * (2/m) := by positivity
      nlinarith [mul_nonneg ρ0.le n0]
    have z0 : 0 ≤ ρ * (2/m) * (2/m) := by
      have := ρ0.le; have := m0.le; positivity
    refine ⟨dA.trans (le_trans (mul_le_mul_of_nonneg_right (by linarith) z0) small), ?_⟩
    have id : Bf t x - (-(Wx β g g' t x))
        = (Df t x - Dt t (Y g t x) (G g t x) (g' (Y g t x))) - (Af t x - Vx β g g' t x) := by
      rw [eD]; simp only [hBf]; ring
    rw [id]
    refine (abs_sub _ _).trans (le_trans (add_le_add dD dA) (le_trans (le_of_eq (by ring)) small))
  -- derivatives of the approximate branch
  have der_x : ∀ t ∈ Icc 0 s0, ∀ x ∈ Icc 0 x1, HasDerivWithinAt (fun x => Af t x) (Ax t x) (Icc 0 x1) x
      ∧ HasDerivWithinAt (fun x => Bf t x) (Bx t x) (Icc 0 x1) x := by
    intro t ht x hx
    have hy := Y_dx d R x11 ht hx
    have hu := G_dx d R x11 ht hx
    have hv := (Hd (Y g t x)).comp_hasDerivWithinAt x hy
    have k := path_der (β := β) (τ := fun _ => t) (y := fun x => Y g t x) (u := fun x => G g t x)
      (v := fun x => H (Y g t x)) (hasDerivWithinAt_const x (Icc 0 x1) t) hy hu hv
      (nz t ht x hx).1 (nz t ht x hx).2
    exact ⟨k.1, k.2.sub k.1⟩
  have der_t : ∀ t ∈ Icc 0 s0, ∀ x ∈ Icc 0 x1,
      HasDerivWithinAt (fun t => Af t x) (-(x * P g t x) * Ax t x - (P g t x - x * Df t x) * Af t x) (Icc 0 s0) t ∧
      HasDerivWithinAt (fun t => Bf t x) (-(x * P g t x) * Bx t x - (P g t x - x * Df t x) * Bf t x
        - P g t x * Df t x) (Icc 0 s0) t := by
    intro t ht x hx
    have y := Ym t ht x hx
    have xe : Y g t x * (1 + t * G g t x/2)^2 = x := by
      have k := y.2; unfold X at k; exact k
    have Pe : G g t x / (1 + t * G g t x/2) = P g t x := rfl
    have hy : HasDerivWithinAt (fun t => Y g t x) (-(x * P g t x) * Yx t x) (Icc 0 s0) t := by
      refine (Y_dt d R x11 ht hx).congr_deriv ?_
      have D0 := (nz t ht x hx).1
      have key : x * P g t x = Y g t x * g (Y g t x) * (1 + t * g (Y g t x)/2) := by
        rw [← Pe]
        nth_rewrite 1 [← xe]
        unfold G at D0 ⊢; field_simp
      rw [key]; simp only [hYx]; ring
    have hu : HasDerivWithinAt (fun t => G g t x) (g' (Y g t x) * (-(x * P g t x) * Yx t x)) (Icc 0 s0) t := by
      refine (G_dt d R x11 ht hx).congr_deriv ?_
      simp only [hYx, Gx]; ring
    have hv := (Hd (Y g t x)).comp_hasDerivWithinAt t hy
    have k := path_der (β := β) (τ := fun t => t) (y := fun t => Y g t x) (u := fun t => G g t x)
      (v := fun t => H (Y g t x)) (hasDerivWithinAt_id t (Icc 0 s0)) hy hu hv
      (nz t ht x hx).1 (nz t ht x hx).2
    have eA := A_eq β t (Y g t x) (G g t x) (H (Y g t x)) (g' (Y g t x)) (H' (Y g t x)) (Yx t x)
      (nz t ht x hx).1 (nz t ht x hx).2
    have eD := D_eq t (Y g t x) (G g t x) (H (Y g t x)) (g' (Y g t x)) (H' (Y g t x)) (Yx t x)
      (nz t ht x hx).1 (nz t ht x hx).2
    simp only [xe, Pe] at eA eD
    have kA := k.1.congr_deriv eA
    have kD := k.2.congr_deriv eD
    refine ⟨kA, (kD.sub kA).congr_deriv ?_⟩
    simp only [hBx, hBf, hDf, hDx, hAf, hAx]; ring
  -- continuity and bounds of the x-derivatives
  have contK : ContinuousOn (fun p : ℝ × ℝ => Ax p.1 p.2) (K s0 x1)
      ∧ ContinuousOn (fun p : ℝ × ℝ => Bx p.1 p.2) (K s0 x1) := by
    have yc := Y_cont d R x11
    have gc := G_cont d R x11
    have mem : MapsTo (fun p : ℝ × ℝ => Y g p.1 p.2) (K s0 x1) (Icc 0 1) := fun p hp => (Ym _ hp.1 _ hp.2).1
    have g'c : ContinuousOn (fun p : ℝ × ℝ => g' (Y g p.1 p.2)) (K s0 x1) := d.dcont.comp yc mem
    have vc : ContinuousOn (fun p : ℝ × ℝ => H (Y g p.1 p.2)) (K s0 x1) := Hc.comp_continuousOn yc
    have v'c : ContinuousOn (fun p : ℝ × ℝ => H' (Y g p.1 p.2)) (K s0 x1) := H'c.comp_continuousOn yc
    have wc : ContinuousOn (fun p : ℝ × ℝ => Yx p.1 p.2) (K s0 x1) := by
      have xc : ContinuousOn (fun p : ℝ × ℝ => Xy g g' p.1 (Y g p.1 p.2)) (K s0 x1) :=
        (Xy_cont d).comp (continuousOn_fst.prodMk yc) fun p hp => ⟨mem_univ _, mem hp⟩
      exact xc.inv₀ fun p hp => (Xy_pos d R x11 hp.1 hp.2).ne'
    have tc : ContinuousOn (fun p : ℝ × ℝ => p.1) (K s0 x1) := continuousOn_fst
    have n1 : ∀ p ∈ K s0 x1, 1 + p.1 * G g p.1 p.2/2 ≠ 0 := fun p hp => (nz _ hp.1 _ hp.2).1
    have n2 : ∀ p ∈ K s0 x1, 1 + p.1 * G g p.1 p.2/2 + p.1 * Y g p.1 p.2 * H (Y g p.1 p.2) ≠ 0 :=
      fun p hp => (nz _ hp.1 _ hp.2).2
    have k := Ad_cont (β := β) (t := fun p => p.1) (y := fun p => Y g p.1 p.2) (u := fun p => G g p.1 p.2)
      (v := fun p => H (Y g p.1 p.2)) (dt := fun _ => 0) (yd := fun p => Yx p.1 p.2)
      (ud := fun p => g' (Y g p.1 p.2) * Yx p.1 p.2) (vd := fun p => H' (Y g p.1 p.2) * Yx p.1 p.2)
      tc yc gc vc continuousOn_const wc (g'c.mul wc) (v'c.mul wc) n1 n2
    exact ⟨k.1, k.2.sub k.1⟩
  obtain ⟨XA, XA0, hXA⟩ := bnd (f := Ax) contK.1
  obtain ⟨XB, XB0, hXB⟩ := bnd (f := Bx) contK.2
  -- the small terms
  set Cs := XA + XB + Ab + Bb + Db + g 0 + 1 with hCs
  set E := XA + XB + 2*g 0 + (Ab+1) + (Bb+1) + Ab + Bb + Db + g 0 + XB * g 0 + (Db+3) * (Bb+1) with hE
  have E0 : 0 < E := by
    have a := mul_nonneg XB0 g0.le
    have b : 0 ≤ (Db+3) * (Bb+1) := mul_nonneg (by linarith) (by linarith)
    linarith
  set σ := min 1 (η/(2*E)) with hσ
  have σ0 : 0 < σ := lt_min one_pos (div_pos η0 (by linarith))
  have σ1 : σ ≤ 1 := min_le_left _ _
  have σE : σ * E < η := by
    have : σ * (2*E) ≤ η := (le_div_iff₀ (by linarith)).1 (min_le_right _ _)
    linarith
  obtain ⟨δ1, δ10, u1⟩ := unif (f := Ax) contK.1 σ0
  obtain ⟨δ2, δ20, u2⟩ := unif (f := Bx) contK.2 σ0
  obtain ⟨δ3, δ30, u3⟩ := unif (f := P g) (P_cont d R x11) (show 0 < σ/3 by linarith)
  obtain ⟨δ4, δ40, u4⟩ := Metric.uniformContinuousOn_iff_le.1
    (isCompact_Icc.uniformContinuousOn_of_continuous d.dcont) ρ ρ0
  set δ := min (min δ1 δ2) (min (min δ3 δ4) (min (σ/(Ab+Db+XA+1)) σ)) with hδ
  have δ0 : 0 < δ := lt_min (lt_min δ10 δ20) (lt_min (lt_min δ30 δ40)
    (lt_min (div_pos σ0 (by linarith)) σ0))
  have big : ∀ᶠ M : ℕ in atTop, 1/δ < (M:ℝ) := tendsto_natCast_atTop_atTop.eventually_gt_atTop _
  filter_upwards [big, eventually_gt_atTop 0, lemma12i d β0 s00 x10 x11 R (show 0 < σ/3 by linarith)]
    with M hM M0 near_i V W h t0 ht0
  have Mr : (0:ℝ) < M := by exact_mod_cast M0
  have Mδ : 1/(M:ℝ) < δ := by
    rw [div_lt_iff₀ Mr]; rw [div_lt_iff₀ δ0] at hM; linarith
  have M1 : (0:ℝ) < 1/M := by positivity
  have Md1 : 1/(M:ℝ) < δ1 := Mδ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have Md2 : 1/(M:ℝ) < δ2 := Mδ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have Md3 : 1/(M:ℝ) < δ3 := Mδ.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have Md4 : 1/(M:ℝ) < δ4 := Mδ.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have Mσ : 1/(M:ℝ) < σ := Mδ.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have Mσ' : 1/(M:ℝ) * (Ab+Db+XA+1) < σ := by
    have := Mδ.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    exact (lt_div_iff₀ (by linarith)).1 this
  set x : ℕ → ℝ := fun i => (i:ℝ)/M with hx
  have x01 : ∀ i ≤ M, x i ∈ Icc (0:ℝ) 1 := fun i iM => mem01 iM
  have zero : (0:ℝ) ∈ Icc 0 s0 := ⟨le_rfl, s00⟩
  let IA := {i : Fin (M+1) // (i:ℕ) < M ∧ ((i:ℕ):ℝ)/M ≤ x1}
  let IB := {i : Fin (M+1) // 1 ≤ (i:ℕ) ∧ ((i:ℕ):ℝ)/M ≤ x1}
  set a : ℕ → ℝ → ℝ := fun i t => (M:ℝ) * (V (i+1) t - V i t) with ha
  set b : ℕ → ℝ → ℝ := fun i t => (M:ℝ) * (W (i-1) t - W i t) with hb
  set eA : ℕ → ℝ → ℝ := fun i t => a i t - Af t (x i) with heA
  set eB : ℕ → ℝ → ℝ := fun i t => b i t - Bf t (x i) with heB
  set FA : ℕ → ℝ → ℝ := fun n t => ((n:ℝ) * pp V W (n-1) t * (a (n-1) t - a n t)
      + (x n * ((M:ℝ) * (pp V W (n-1) t - pp V W n t)) - pp V W n t) * a n t)
    - (-(x n * P g t (x n)) * Ax t (x n) - (P g t (x n) - x n * Df t (x n)) * Af t (x n)) with hFA
  set FB : ℕ → ℝ → ℝ := fun n t => (((n:ℝ)-1) * pp V W (n-1) t * (b (n-1) t - b n t)
      + ((x n - 1/M) * ((M:ℝ) * (pp V W (n-1) t - pp V W n t)) - pp V W n t) * b n t
      - ((M:ℝ) * (pp V W (n-1) t - pp V W n t)) * ((pp V W n t + pp V W (n-1) t)/2))
    - (-(x n * P g t (x n)) * Bx t (x n) - (P g t (x n) - x n * Df t (x n)) * Bf t (x n)
        - P g t (x n) * Df t (x n)) with hFB
  set sg : Bool → ℝ := fun c => if c then 1 else -1 with hsg
  have xIA : ∀ i : IA, x (i.1:ℕ) ∈ Icc 0 x1 := fun i => ⟨by positivity, i.2.2⟩
  have xIB : ∀ i : IB, x (i.1:ℕ) ∈ Icc 0 x1 := fun i => ⟨by positivity, i.2.2⟩
  have iBM : ∀ i : IB, (i.1:ℕ) ≤ M := fun i => Nat.lt_succ_iff.1 i.1.2
  have FdA : ∀ (i : IA), ∀ t ∈ Icc 0 s0, HasDerivWithinAt (eA (i.1:ℕ)) (FA (i.1:ℕ) t) (Icc 0 s0) t :=
    fun i t ht => by
      refine ((A_der h i.2.1 ht).sub (der_t t ht _ (xIA i)).1).congr_deriv ?_
      have key : ((i.1:ℕ):ℝ) * pp V W ((i.1:ℕ)-1) t * ((M:ℝ) * (V (i.1:ℕ) t - V ((i.1:ℕ)-1) t) - a (i.1:ℕ) t)
          = ((i.1:ℕ):ℝ) * pp V W ((i.1:ℕ)-1) t * (a ((i.1:ℕ)-1) t - a (i.1:ℕ) t) := by
        rcases Nat.eq_zero_or_pos (i.1:ℕ) with n0 | n0
        · rw [n0, Nat.cast_zero, zero_mul, zero_mul, zero_mul]
        · simp only [ha]; rw [Nat.sub_add_cancel (show 1 ≤ (i.1:ℕ) from n0)]
      simp only [hFA]
      rw [← key]
  have FdB : ∀ (i : IB), ∀ t ∈ Icc 0 s0, HasDerivWithinAt (eB (i.1:ℕ)) (FB (i.1:ℕ) t) (Icc 0 s0) t :=
    fun i t ht => (B_der h i.2.1 (iBM i) ht).sub (der_t t ht _ (xIB i)).2
  -- the initial data
  have Y0 : ∀ i : ℕ, x i ∈ Icc 0 x1 → Y g 0 (x i) = x i := fun i hi =>
    (Y_unique d R zero hi.1 hi.2 x11 ⟨hi.1, hi.2.trans x11⟩ (by unfold X; ring)).symm
  have A0 : ∀ i : ℕ, x i ∈ Icc 0 x1 → Af 0 (x i) = -β * H (x i) ∧ Bf 0 (x i) = -H (x i) + β * H (x i) := by
    intro i hi
    have A : Af 0 (x i) = -β * H (x i) := by
      simp only [hAf, At, Y0 i hi]; ring
    have D : Df 0 (x i) = -H (x i) := by
      simp only [hDf, Dt, Y0 i hi]; ring
    exact ⟨A, by simp only [hBf]; rw [D, A]; ring⟩
  -- difference quotient of g
  have dq : ∀ i : ℕ, i < M → ∃ ξ ∈ Icc (0:ℝ) 1, |ξ - x i| ≤ 1/M ∧ |ξ - x (i+1)| ≤ 1/M ∧
      (M:ℝ) * (g (x (i+1)) - g (x i)) = g' ξ := by
    intro i iM
    have gap : x (i+1) - x i = 1/M := by simp only [hx]; push_cast; ring
    have lt : x i < x (i+1) := by linarith
    have u0 := (x01 i iM.le).1
    have u1 := (x01 (i+1) iM).2
    obtain ⟨ξ, hξ, mv⟩ := slope_x (x1 := 1) (f := g) (f' := g') d.der u0 lt u1
    refine ⟨ξ, ⟨u0.trans hξ.1.le, hξ.2.le.trans u1⟩, ?_, ?_, ?_⟩
    · rw [abs_of_pos (sub_pos.2 hξ.1)]; linarith [hξ.2]
    · rw [abs_sub_comm, abs_of_pos (sub_pos.2 hξ.2)]; linarith [hξ.1]
    · rw [mv, gap]; field_simp
  have ρη : (β+2) * ρ < η := by
    have k : ρ * (2*(β+2)) ≤ η := (le_div_iff₀ (by linarith)).1 ((min_le_right _ _).trans (min_le_left _ _))
    have : 0 < (β+2) * ρ := mul_pos (by linarith) ρ0
    linarith
  have gm : ∀ ξ ∈ Icc (0:ℝ) 1, ∀ z ∈ Icc (0:ℝ) 1, |ξ - z| ≤ 1/M → |g' ξ - H z| ≤ 2*ρ := by
    intro ξ hξ z hz d1
    have k := u4 ξ hξ z hz (by rw [Real.dist_eq]; exact d1.trans Md4.le)
    rw [Real.dist_eq] at k
    have l := near z hz
    rw [abs_sub_comm] at l
    have tri := abs_add_le (g' ξ - g' z) (g' z - H z)
    have id : g' ξ - g' z + (g' z - H z) = g' ξ - H z := by ring
    rw [id] at tri
    linarith
  have initA : ∀ i : IA, |eA (i.1:ℕ) 0| < η := by
    intro i
    set n := (i.1:ℕ) with hn
    have nM : n < M := i.2.1
    have xn : x n ∈ Icc 0 x1 := xIA i
    obtain ⟨ξ, hξ, d1, _, mv⟩ := dq n nM
    have va : a n 0 = -β * g' ξ := by
      simp only [ha]
      rw [h.V0 (n+1) nM, h.V0 n nM.le, ← mv]
      simp only [gi, hx]; ring
    have id : eA n 0 = -β * (g' ξ - H (x n)) := by
      simp only [heA]; rw [va, (A0 n xn).1]; ring
    rw [id, abs_mul, abs_neg, abs_of_nonneg β0]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (gm ξ hξ _ (x01 n nM.le) d1) β0) ?_
    have k : ρ * (2*(β+2)) ≤ η := (le_div_iff₀ (by linarith)).1 ((min_le_right _ _).trans (min_le_left _ _))
    nlinarith
  have initB : ∀ i : IB, |eB (i.1:ℕ) 0| < η := by
    intro i
    set n := (i.1:ℕ) with hn
    have n1 : 1 ≤ n := i.2.1
    have nM : n ≤ M := iBM i
    have xn : x n ∈ Icc 0 x1 := xIB i
    obtain ⟨ξ, hξ, _, d2, mv⟩ := dq (n-1) (by omega)
    rw [Nat.sub_add_cancel n1] at d2 mv
    have va : b n 0 = -(1-β) * g' ξ := by
      simp only [hb]
      rw [h.W0 (n-1) (by omega), h.W0 n nM, ← mv]
      simp only [gi, hx]; ring
    have id : eB n 0 = -(1-β) * (g' ξ - H (x n)) := by
      simp only [heB]; rw [va, (A0 n xn).2]; ring
    have ab : |-(1-β)| ≤ β+1 := by rw [abs_le]; constructor <;> linarith
    rw [id, abs_mul]
    refine lt_of_le_of_lt (mul_le_mul ab (gm ξ hξ _ (x01 n nM) d2) (abs_nonneg _) (by linarith)) ?_
    have k : ρ * (2*(β+2)) ≤ η := (le_div_iff₀ (by linarith)).1 ((min_le_right _ _).trans (min_le_left _ _))
    nlinarith
  -- the barrier
  have main := barrier (S := s0) (ι := (Bool × IA) ⊕ (Bool × IB))
    (fun k t => Sum.elim (fun k => sg k.1 * eA (k.2.1:ℕ) t) (fun k => sg k.1 * eB (k.2.1:ℕ) t) k
      - η * exp (Kc * t))
    (fun k t => Sum.elim (fun k => sg k.1 * FA (k.2.1:ℕ) t) (fun k => sg k.1 * FB (k.2.1:ℕ) t) k
      - η * (exp (Kc * t) * Kc))
    (fun k t ht => by
      have ex : HasDerivAt (fun t => η * exp (Kc * t)) (η * (exp (Kc * t) * Kc)) t := by
        have := (((hasDerivAt_id t).const_mul Kc).exp).const_mul η
        simpa only [id_eq, mul_one] using this
      rcases k with k | k
      · exact ((FdA _ t ht).const_mul _).sub ex.hasDerivWithinAt
      · exact ((FdB _ t ht).const_mul _).sub ex.hasDerivWithinAt)
    (fun k => by
      have key : ∀ (c : Bool) (z : ℝ), |z| < η → sg c * z - η * exp (Kc * 0) < 0 := fun c z hz => by
        rw [mul_zero, exp_zero, mul_one]
        have := abs_lt.1 hz
        cases c <;> simp only [hsg, if_true, Bool.false_eq_true, if_false] <;> linarith [this.1, this.2]
      rcases k with k | k
      · exact key _ _ (initA _)
      · exact key _ _ (initB _))
    (fun k t ht tp all z => by
      set Bd := η * exp (Kc * t) with hBd
      have ηB : η ≤ Bd := le_mul_of_one_le_right η0.le (one_le_exp (mul_nonneg Kc0 ht.1))
      have Bd0 : 0 < Bd := η0.trans_le ηB
      have Bd1 : Bd ≤ 1 := by
        have k1 : Bd ≤ min e 1/2 := by
          rw [hBd, hη, mul_assoc, ← exp_add]
          refine mul_le_of_le_one_right (by linarith) (exp_le_one_iff.2 ?_)
          have := mul_le_mul_of_nonneg_left ht.2 Kc0
          linarith
        have := min_le_right e 1
        linarith
      have two : ∀ (w : ℝ), sg true * w - Bd ≤ 0 → sg false * w - Bd ≤ 0 → |w| ≤ Bd := fun w a c => by
        simp only [hsg, if_true, Bool.false_eq_true, if_false] at a c
        rw [abs_le]; constructor <;> linarith
      have errA : ∀ j : IA, |eA (j.1:ℕ) t| ≤ Bd := fun j =>
        two _ (all (.inl (true, j))) (all (.inl (false, j)))
      have errB : ∀ j : IB, |eB (j.1:ℕ) t| ≤ Bd := fun j =>
        two _ (all (.inr (true, j))) (all (.inr (false, j)))
      have sgabs : ∀ c, |sg c| = 1 := fun c => by cases c <;> simp [hsg]
      have pb : ∀ j ≤ M, 0 ≤ pp V W j t ∧ pp V W j t ≤ g 0 := fun j jM => by
        have q := p_bounds d β0 h le_rfl jM ht
        exact ⟨q.2.2.le, q.2.1.trans (div_le_self g0.le (by have := mul_nonneg g0.le ht.1; linarith))⟩
      -- p_j against p* at x_n
      have pc : ∀ n j : ℕ, n ≤ M → j ≤ M → x n ≤ x1 → x j ≤ x1 → |x j - x n| ≤ 1/M →
          |pp V W j t - P g t (x n)| ≤ σ := by
        intro n j nM jM xn xj d1
        have xnI : x n ∈ Icc 0 x1 := ⟨(x01 n nM).1, xn⟩
        have xjI : x j ∈ Icc 0 x1 := ⟨(x01 j jM).1, xj⟩
        obtain ⟨c1, c2⟩ := near_i V W h j jM xj t ht
        have u := u3 t ht _ xjI _ xnI (lt_of_le_of_lt d1 Md3)
        have id : pp V W j t - P g t (x n) = (W j t - Ws β g t (x j)) - (V j t - Vs β g t (x j))
            + (P g t (x j) - P g t (x n)) := by unfold pp Ws; ring
        rw [id]
        refine (abs_add_le _ _).trans ?_
        have := abs_sub (W j t - Ws β g t (x j)) (V j t - Vs β g t (x j))
        linarith
      -- the transport term
      have trans : ∀ (c : Bool) (co wn wm : ℝ), 0 ≤ co → sg c * wn = Bd → |wm| ≤ Bd →
          sg c * (co * (wm - wn)) ≤ 0 := fun c co wn wm co0 hn hm => by
        have : sg c * wm ≤ Bd := (le_abs_self _).trans (by rw [abs_mul, sgabs, one_mul]; exact hm)
        have id : sg c * (co * (wm - wn)) = co * (sg c * wm - sg c * wn) := by ring
        rw [id]
        exact mul_nonpos_of_nonneg_of_nonpos co0 (by linarith)
      have fin : ∀ (c : Bool) (tr s : ℝ), sg c * tr ≤ 0 → |s| ≤ C * Bd + σ * E →
          sg c * (tr + s) < Bd * Kc := fun c tr s h1 h2 => by
        have : sg c * s ≤ C * Bd + σ * E :=
          (le_abs_self _).trans (by rw [abs_mul, sgabs, one_mul]; exact h2)
        rw [mul_add, hKc]
        linarith
      have ηe : η * (exp (Kc * t) * Kc) = Bd * Kc := by rw [hBd]; ring
      have m3 : ∀ {u v U W : ℝ}, |u| ≤ U → |v| ≤ W → |u * v| ≤ U * W := fun a c => by
        rw [abs_mul]; exact mul_le_mul a c (abs_nonneg _) ((abs_nonneg _).trans a)
      have BdC : 0 ≤ C * Bd := mul_nonneg (by rw [hC]; linarith) Bd0.le
      have xab : ∀ n ≤ M, |x n| ≤ 1 := fun n nM => by
        rw [abs_of_nonneg (x01 n nM).1]; exact (x01 n nM).2
      -- D_n - D~ for n >= 1
      have Dd' : ∀ n : ℕ, 1 ≤ n → n ≤ M → x n ≤ x1 →
          |(M:ℝ) * (pp V W (n-1) t - pp V W n t) - Df t (x n)| ≤ 2*Bd + σ := by
        intro n n1 nM xn
        have nm : n - 1 ≤ M := by omega
        have nm' : n - 1 < M := by omega
        have gap : x n - x (n-1) = 1/M := by
          simp only [hx]; rw [Nat.cast_sub n1, Nat.cast_one]; ring
        have xm : x (n-1) ≤ x1 := by linarith
        have xnI : x n ∈ Icc 0 x1 := ⟨(x01 n nM).1, xn⟩
        have xmI : x (n-1) ∈ Icc 0 x1 := ⟨(x01 _ nm).1, xm⟩
        have EA : |eA (n-1) t| ≤ Bd := errA ⟨⟨n-1, by omega⟩, nm', xm⟩
        have EB : |eB n t| ≤ Bd := errB ⟨⟨n, by omega⟩, n1, xn⟩
        have Alip : |Af t (x (n-1)) - Af t (x n)| ≤ σ := by
          obtain ⟨ξ, hξ, mv⟩ := slope_x (f := fun z => Af t z) (f' := fun z => Ax t z)
            (fun z hz => (der_x t ht z hz).1) (x01 _ nm).1 (by linarith : x (n-1) < x n) xn
          have ξI : ξ ∈ Icc 0 x1 := ⟨(x01 _ nm).1.trans hξ.1.le, hξ.2.le.trans xn⟩
          rw [abs_sub_comm, mv, gap, abs_mul, abs_of_pos M1]
          refine (mul_le_mul_of_nonneg_right (hXA t ht ξ ξI) M1.le).trans ?_
          have : XA * (1/M) ≤ 1/M * (Ab+Db+XA+1) := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith) M1.le
          linarith
        have id : (M:ℝ) * (pp V W (n-1) t - pp V W n t) - Df t (x n)
            = eA (n-1) t + (Af t (x (n-1)) - Af t (x n)) + eB n t := by
          simp only [heA, heB, ha, hb, hBf]
          rw [Nat.sub_add_cancel n1]
          unfold pp; ring
        rw [id]
        refine (abs_add_three _ _ _).trans ?_
        linarith
      rcases k with ⟨c, i⟩ | ⟨c, i⟩
      · -- an A-site
        simp only [Sum.elim_inl] at z ⊢
        set n := (i.1:ℕ) with hn
        have nM : n < M := i.2.1
        have xn : x n ≤ x1 := i.2.2
        have xnI : x n ∈ Icc 0 x1 := ⟨(x01 n nM.le).1, xn⟩
        have zA : sg c * eA n t = Bd := by linarith
        obtain ⟨bA, bD, bB⟩ := bound t ht _ xnI
        have pn := pc n n nM.le nM.le xn xn (by rw [sub_self, abs_zero]; exact M1.le)
        have EA : |eA n t| ≤ Bd := errA i
        have av : a n t = Af t (x n) + eA n t := by simp only [heA]; ring
        have ab : |a n t| ≤ Ab + 1 := by rw [av]; exact (abs_add_le _ _).trans (by linarith)
        have pe : |pp V W n t * a n t - P g t (x n) * Af t (x n)| ≤ g 0 * Bd + σ * Ab := by
          have id : pp V W n t * a n t - P g t (x n) * Af t (x n)
              = pp V W n t * eA n t + (pp V W n t - P g t (x n)) * Af t (x n) := by rw [av]; ring
          rw [id]
          refine (abs_add_le _ _).trans (add_le_add (m3 ?_ EA) (m3 pn bA))
          rw [abs_of_nonneg (pb n nM.le).1]; exact (pb n nM.le).2
        have key : sg c * FA n t < Bd * Kc := by
          rcases Nat.eq_zero_or_pos n with n0 | n0
          · have x00 : x n = 0 := by simp [hx, n0]
            have eF : FA n t = 0 + -(pp V W n t * a n t - P g t (x n) * Af t (x n)) := by
              have c0 : (n:ℝ) = 0 := by rw [n0, Nat.cast_zero]
              simp only [hFA]; rw [x00, c0]; ring
            rw [eF]
            refine fin c 0 _ (by rw [mul_zero]) ?_
            rw [abs_neg]
            refine pe.trans (add_le_add (mul_le_mul_of_nonneg_right (by rw [hC]; linarith) Bd0.le)
              (mul_le_mul_of_nonneg_left (by
                have a1 := mul_nonneg XB0 g0.le
                have a2 : 0 ≤ (Db+3) * (Bb+1) := mul_nonneg (by linarith) (by linarith)
                rw [hE]; linarith) σ0.le))
          · have n1 : 1 ≤ n := n0
            have nm : n - 1 ≤ M := by omega
            have nm' : n - 1 < M := by omega
            have gap : x n - x (n-1) = 1/M := by
              simp only [hx]; rw [Nat.cast_sub n1, Nat.cast_one]; ring
            have xm : x (n-1) ≤ x1 := by linarith
            have nx : (n:ℝ) * (1/M) = x n := by simp only [hx]; ring
            obtain ⟨ξ, hξ, mv⟩ := slope_x (f := fun z => Af t z) (f' := fun z => Ax t z)
              (fun z hz => (der_x t ht z hz).1) (x01 _ nm).1 (by linarith : x (n-1) < x n) xn
            have ξI : ξ ∈ Icc 0 x1 := ⟨(x01 _ nm).1.trans hξ.1.le, hξ.2.le.trans xn⟩
            have ρX : |Ax t ξ - Ax t (x n)| ≤ σ := by
              refine u1 t ht ξ ξI _ xnI (lt_of_le_of_lt ?_ Md1)
              rw [abs_sub_comm, abs_of_pos (sub_pos.2 hξ.2)]; linarith [hξ.1]
            have pm := pc n (n-1) nM.le nm xn xm (by
              rw [abs_sub_comm, gap, abs_of_pos M1])
            have Dk := Dd' n n1 nM.le xn
            set Dn := (M:ℝ) * (pp V W (n-1) t - pp V W n t) with hDn
            set s := x n * Ax t (x n) * (P g t (x n) - pp V W (n-1) t)
              - x n * pp V W (n-1) t * (Ax t ξ - Ax t (x n))
              + x n * ((Dn - Df t (x n)) * a n t + Df t (x n) * eA n t)
              - (pp V W n t * a n t - P g t (x n) * Af t (x n)) with hs
            have eF : FA n t = (n:ℝ) * pp V W (n-1) t * (eA (n-1) t - eA n t) + s := by
              have mv' : Af t (x (n-1)) = Af t (x n) - Ax t ξ * (1/M) := by rw [← gap]; linarith
              have am : a (n-1) t = Af t (x (n-1)) + eA (n-1) t := by simp only [heA]; ring
              simp only [hFA]
              rw [← hDn, am, mv', av, hs, av, ← nx]; ring
            have bs : |s| ≤ C * Bd + σ * E := by
              have pm1 : |pp V W (n-1) t| ≤ g 0 := by
                rw [abs_of_nonneg (pb _ nm).1]; exact (pb _ nm).2
              have t1 := m3 (m3 (xab n nM.le) (hXA t ht _ xnI)) (show |P g t (x n) - pp V W (n-1) t| ≤ σ by
                rw [abs_sub_comm]; exact pm)
              have t2 := m3 (m3 (xab n nM.le) pm1) ρX
              have t3 := m3 (xab n nM.le) ((abs_add_le ((Dn - Df t (x n)) * a n t) (Df t (x n) * eA n t)).trans
                (add_le_add (m3 Dk ab) (m3 bD EA)))
              have all4 : |s| ≤ 1 * XA * σ + 1 * g 0 * σ + 1 * ((2*Bd+σ) * (Ab+1) + Db * Bd)
                  + (g 0 * Bd + σ * Ab) := by
                rw [hs]
                exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
                  (add_le_add ((abs_sub _ _).trans (add_le_add t1 t2)) t3)) pe)
              refine all4.trans ?_
              have c1 : (2*(Ab+1) + Db + g 0) * Bd ≤ C * Bd :=
                mul_le_mul_of_nonneg_right (by rw [hC]; linarith) Bd0.le
              have c2 : σ * (XA + g 0 + (Ab+1) + Ab) ≤ σ * E := by
                refine mul_le_mul_of_nonneg_left ?_ σ0.le
                have a1 := mul_nonneg XB0 g0.le
                have a2 : 0 ≤ (Db+3) * (Bb+1) := mul_nonneg (by linarith) (by linarith)
                rw [hE]; linarith
              linarith
            rw [eF]
            refine fin c _ s (trans c _ (eA n t) (eA (n-1) t) (mul_nonneg (Nat.cast_nonneg _) (pb _ nm).1) zA
              (errA ⟨⟨n-1, by omega⟩, nm', xm⟩)) bs
        linarith
      · -- a B-site
        simp only [Sum.elim_inr] at z ⊢
        set n := (i.1:ℕ) with hn
        have n1 : 1 ≤ n := i.2.1
        have nM : n ≤ M := iBM i
        have xn : x n ≤ x1 := i.2.2
        have xnI : x n ∈ Icc 0 x1 := ⟨(x01 n nM).1, xn⟩
        have zB : sg c * eB n t = Bd := by linarith
        obtain ⟨bA, bD, bB⟩ := bound t ht _ xnI
        have nm : n - 1 ≤ M := by omega
        have gap : x n - x (n-1) = 1/M := by
          simp only [hx]; rw [Nat.cast_sub n1, Nat.cast_one]; ring
        have xm : x (n-1) ≤ x1 := by linarith
        have pn := pc n n nM nM xn xn (by rw [sub_self, abs_zero]; exact M1.le)
        have pm := pc n (n-1) nM nm xn xm (by rw [abs_sub_comm, gap, abs_of_pos M1])
        have EB : |eB n t| ≤ Bd := errB i
        have bv : b n t = Bf t (x n) + eB n t := by simp only [heB]; ring
        have bbd : |b n t| ≤ Bb + 1 := by rw [bv]; exact (abs_add_le _ _).trans (by linarith)
        have Dk := Dd' n n1 nM xn
        set Dn := (M:ℝ) * (pp V W (n-1) t - pp V W n t) with hDn
        have Dnb : |Dn| ≤ Db + 3 := by
          have id : Dn = Df t (x n) + (Dn - Df t (x n)) := by ring
          rw [id]
          exact (abs_add_le _ _).trans (by linarith)
        obtain ⟨ξ, hξ, mv⟩ := slope_x (f := fun z => Bf t z) (f' := fun z => Bx t z)
          (fun z hz => (der_x t ht z hz).2) (x01 _ nm).1 (by linarith : x (n-1) < x n) xn
        have ξI : ξ ∈ Icc 0 x1 := ⟨(x01 _ nm).1.trans hξ.1.le, hξ.2.le.trans xn⟩
        have ρX : |Bx t ξ - Bx t (x n)| ≤ σ := by
          refine u2 t ht ξ ξI _ xnI (lt_of_le_of_lt ?_ Md2)
          rw [abs_sub_comm, abs_of_pos (sub_pos.2 hξ.2)]; linarith [hξ.1]
        have pm1 : |pp V W (n-1) t| ≤ g 0 := by rw [abs_of_nonneg (pb _ nm).1]; exact (pb _ nm).2
        have pn1 : |pp V W n t| ≤ g 0 := by rw [abs_of_nonneg (pb _ nM).1]; exact (pb _ nM).2
        set pbar := (pp V W n t + pp V W (n-1) t)/2 with hpbar
        have pbar1 : |pbar| ≤ g 0 := by
          rw [abs_le, hpbar]
          constructor <;> linarith [(pb _ nm).1, (pb _ nm).2, (pb _ nM).1, (pb _ nM).2]
        have pbar2 : |pbar - P g t (x n)| ≤ σ := by
          have id : pbar - P g t (x n)
              = ((pp V W n t - P g t (x n)) + (pp V W (n-1) t - P g t (x n)))/2 := by rw [hpbar]; ring
          rw [id, abs_div, abs_two]
          have := abs_add_le (pp V W n t - P g t (x n)) (pp V W (n-1) t - P g t (x n))
          linarith
        set s := x n * Bx t (x n) * (P g t (x n) - pp V W (n-1) t)
          - x n * pp V W (n-1) t * (Bx t ξ - Bx t (x n))
          + (1/M) * (pp V W (n-1) t * Bx t ξ)
          + x n * ((Dn - Df t (x n)) * b n t + Df t (x n) * eB n t)
          - (1/M) * (Dn * b n t)
          - (pp V W n t * eB n t + (pp V W n t - P g t (x n)) * Bf t (x n))
          - ((Dn - Df t (x n)) * pbar + Df t (x n) * (pbar - P g t (x n))) with hs
        have eF : FB n t = (((n:ℝ)-1) * pp V W (n-1) t) * (eB (n-1) t - eB n t) + s := by
          have mv' : Bf t (x (n-1)) = Bf t (x n) - Bx t ξ * (1/M) := by rw [← gap]; linarith
          have bm : b (n-1) t = Bf t (x (n-1)) + eB (n-1) t := by simp only [heB]; ring
          have nx : (n:ℝ) = x n * M := by simp only [hx]; field_simp
          have M0' : (M:ℝ) ≠ 0 := Mr.ne'
          simp only [hFB]
          rw [← hDn, ← hpbar, bm, mv', bv, hs, bv, nx]; field_simp; ring
        have bs : |s| ≤ C * Bd + σ * E := by
          have t1 := m3 (m3 (xab n nM) (hXB t ht _ xnI)) (show |P g t (x n) - pp V W (n-1) t| ≤ σ by
            rw [abs_sub_comm]; exact pm)
          have t2 := m3 (m3 (xab n nM) pm1) ρX
          have M1' : |(1:ℝ)/M| ≤ σ := by rw [abs_of_pos M1]; exact Mσ.le
          have t3 := m3 M1' (m3 pm1 (hXB t ht ξ ξI))
          have t4 := m3 (xab n nM) ((abs_add_le ((Dn - Df t (x n)) * b n t) (Df t (x n) * eB n t)).trans
            (add_le_add (m3 Dk bbd) (m3 bD EB)))
          have t5 := m3 M1' (m3 Dnb bbd)
          have t6 := (abs_add_le (pp V W n t * eB n t) ((pp V W n t - P g t (x n)) * Bf t (x n))).trans
            (add_le_add (m3 pn1 EB) (m3 pn bB))
          have t7 := (abs_add_le ((Dn - Df t (x n)) * pbar) (Df t (x n) * (pbar - P g t (x n)))).trans
            (add_le_add (m3 Dk pbar1) (m3 bD pbar2))
          have all7 : |s| ≤ 1 * XB * σ + 1 * g 0 * σ + σ * (g 0 * XB)
              + 1 * ((2*Bd+σ) * (Bb+1) + Db * Bd) + σ * ((Db+3) * (Bb+1))
              + (g 0 * Bd + σ * Bb) + ((2*Bd+σ) * g 0 + Db * σ) := by
            rw [hs]
            exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
              (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
                (add_le_add ((abs_sub _ _).trans (add_le_add t1 t2)) t3)) t4)) t5)) t6)) t7)
          refine all7.trans ?_
          have c1 : (2*(Bb+1) + Db + 3*g 0) * Bd ≤ C * Bd :=
            mul_le_mul_of_nonneg_right (by rw [hC]; linarith) Bd0.le
          have c2 : σ * (XB + g 0 + g 0 * XB + (Bb+1) + (Db+3) * (Bb+1) + Bb + g 0 + Db) ≤ σ * E := by
            refine mul_le_mul_of_nonneg_left ?_ σ0.le
            rw [hE]; linarith
          linarith
        have tr : sg c * ((((n:ℝ)-1) * pp V W (n-1) t) * (eB (n-1) t - eB n t)) ≤ 0 := by
          rcases eq_or_lt_of_le n1 with one | two'
          · have c0 : (n:ℝ) - 1 = 0 := by rw [← one]; simp
            rw [c0]; simp
          · have j1 : 1 ≤ n - 1 := by omega
            have co : 0 ≤ (n:ℝ) - 1 := by
              have : (1:ℝ) ≤ n := by exact_mod_cast n1
              linarith
            exact trans c _ (eB n t) (eB (n-1) t) (mul_nonneg co (pb _ nm).1) zB
              (errB ⟨⟨n-1, by omega⟩, j1, xm⟩)
        have key : sg c * FB n t < Bd * Kc := by rw [eF]; exact fin c _ s tr bs
        linarith)
  -- conclusion
  have Bt : η * exp (Kc * t0) ≤ min e 1/2 := by
    rw [hη, mul_assoc, ← exp_add]
    refine mul_le_of_le_one_right (by linarith) (exp_le_one_iff.2 ?_)
    have := mul_le_mul_of_nonneg_left ht0.2 Kc0
    linarith
  have half : min e 1/2 + min e 1/2 ≤ e := by have := min_le_left e 1; linarith
  have two : ∀ w : ℝ, sg true * w - η * exp (Kc * t0) < 0 → sg false * w - η * exp (Kc * t0) < 0 →
      |w| ≤ min e 1/2 := fun w a c => by
    simp only [hsg, if_true, Bool.false_eq_true, if_false] at a c
    rw [abs_le]; constructor <;> linarith
  constructor
  · intro n nM xn
    have xnI : x n ∈ Icc 0 x1 := ⟨(x01 n nM.le).1, xn⟩
    set i : IA := ⟨⟨n, by omega⟩, nM, xn⟩ with hi
    have k : |eA n t0| ≤ min e 1/2 := two _ (main (.inl (true, i)) t0 ht0) (main (.inl (false, i)) t0 ht0)
    have id : a n t0 - Vx β g g' t0 (x n) = eA n t0 + (Af t0 (x n) - Vx β g g' t0 (x n)) := by
      simp only [heA]; ring
    show |a n t0 - Vx β g g' t0 (x n)| ≤ e
    rw [id]
    exact (abs_add_le _ _).trans ((add_le_add k (dist t0 ht0 _ xnI).1).trans half)
  · intro n n1 nM xn
    have xnI : x n ∈ Icc 0 x1 := ⟨(x01 n nM).1, xn⟩
    set i : IB := ⟨⟨n, by omega⟩, n1, xn⟩ with hi
    have k : |eB n t0| ≤ min e 1/2 := two _ (main (.inr (true, i)) t0 ht0) (main (.inr (false, i)) t0 ht0)
    have id : b n t0 - (-(Wx β g g' t0 (x n))) = eB n t0 + (Bf t0 (x n) - (-(Wx β g g' t0 (x n)))) := by
      simp only [heB]; ring
    show |b n t0 - (-(Wx β g g' t0 (x n)))| ≤ e
    rw [id]
    exact (abs_add_le _ _).trans ((add_le_add k (dist t0 ht0 _ xnI).2).trans half)

end L12

#print axioms L12.lemma12ii
