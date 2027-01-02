import Box
import Verify
/-! # From a checked two-gap box to price equilibria (Lemma D) -/

open Lean Elab Tactic Meta in
/-- Close `a = b` by `Eq.refl a` without the elaborator's check; the kernel checks the declaration. -/
elab "kernel_rfl" : tactic => do
  let g ← getMainGoal
  let some (_, a, _) := (← instantiateMVars (← g.getType)).eq? | throwError "not an equation"
  g.assign (← mkEqRefl a)

namespace Cert
open IA Hotelling MeasureTheory Set

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

noncomputable def sJ (X z E a c : ℝ) : ℝ :=
  Real.exp (1 / (2 * X) * (c - a)) - E / X * J 0 2 (1 / (2 * X)) (c - a) (c + z)

noncomputable def fJ (Y z E F0 L t : ℝ) : ℝ :=
  Real.exp (-(1 / (2 * Y) * L)) * F0 + E / Y * J 0 2 (-(1 / (2 * Y))) L (t - z)

lemma J02 (k L B : ℝ) : J 0 2 k L B = ∫ s in (0:ℝ)..L, Real.exp (k * s) / (B - s) ^ 2 := by
  unfold J fn
  exact intervalIntegral.integral_congr fun s _ => by simp

lemma sJ_eq (X z E a c : ℝ) : sJ X z E a c = Llow X E z a c := by
  rw [Llow_eq_integral, sJ, J02]
  have h := intervalIntegral.integral_comp_sub_left (a := a) (b := c)
    (f := fun s => Real.exp (1 / (2 * X) * s) / (c + z - s) ^ 2) c
  rw [sub_self] at h
  rw [← h]
  have e0 : 1 / (2 * X) * (c - a) = (c - a) / (2 * X) := by ring
  have e3 : (∫ u in a..c, Real.exp (1 / (2 * X) * (c - u)) / (c + z - (c - u)) ^ 2)
      = ∫ u in a..c, Real.exp ((c - u) / (2 * X)) / (u + z) ^ 2 := by
    refine intervalIntegral.integral_congr fun u _ => ?_
    have e1 : c + z - (c - u) = u + z := by ring
    have e2 : 1 / (2 * X) * (c - u) = (c - u) / (2 * X) := by ring
    simp only [e1, e2]
  rw [e0, e3]

lemma fJ_eq (Y z E d F0 t : ℝ) : fJ Y z E F0 (t - d) t = Fup Y E z d F0 t := by
  rw [fJ, J02]
  have h := intervalIntegral.integral_comp_sub_left (a := d) (b := t)
    (f := fun s => Real.exp (-(1 / (2 * Y)) * s) / (t - z - s) ^ 2) t
  rw [sub_self] at h
  rw [← h, Fup]
  have e : (∫ u in d..t, Real.exp (-(1 / (2 * Y)) * (t - u)) / (t - z - (t - u)) ^ 2)
      = Real.exp (-t / (2 * Y)) * ∫ u in d..t, Real.exp (u / (2 * Y)) / (u - z) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ => ?_
    have e1 : t - z - (t - u) = u - z := by ring
    have e2 : -(1 / (2 * Y)) * (t - u) = -t / (2 * Y) + u / (2 * Y) := by ring
    simp only [e1, e2, Real.exp_add, mul_div_assoc]
  have e0 : Real.exp (-(1 / (2 * Y) * (t - d))) = Real.exp (-t / (2 * Y)) * Real.exp (d / (2 * Y)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e, e0]
  ring

/-- Survival at the top of the lower piece etc., as computed by the programs. -/
noncomputable def FbJ (Y z E s d b : ℝ) : ℝ := fJ Y z E (1 - s) (b - d) b
noncomputable def KAJ (X Y z E a c d : ℝ) : ℝ :=
  (d - z) * (X + Y * sJ X z E a c + ((a - d + 2 * z)
    + (2 * X * (sJ X z E a c - 1) + 2 * E * (1 / (a + z) - 1 / (c + z)))
    + sJ X z E a c * (d - c)) / 2)
noncomputable def intUJ (X Y z E a c d b : ℝ) : ℝ :=
  (b - d) - (2 * E * (1 / (d - z) - 1 / (b - z))
    - 2 * Y * (FbJ Y z E (sJ X z E a c) d b - (1 - sJ X z E a c)))
noncomputable def KBJ (X Y z E a c d b : ℝ) : ℝ :=
  (c + z) * (X * sJ X z E a c + (sJ X z E a c * (d - c) + intUJ X Y z E a c d b) / 2)

/-- `-K'` above the top price, rewritten so that interval evaluation loses little
(`t`: where the rival's distribution is evaluated, `Ft` its value there). -/
noncomputable def phiJ (X Y z E b Fb t Ft : ℝ) : ℝ :=
  Ft * ((X + Y) * (1 - (t + z) * (1 / (2 * Y))))
    + E * (t - z)⁻¹ * ((X + Y) / Y + 2 * z * X / Y * (t - z)⁻¹)
    + t + (z - b) / 2 - X - E / (b - z) - Y * Fb

lemma phiJ_eq {X Y z E b Fb t Ft : ℝ} (hY : Y ≠ 0) (ht : t - z ≠ 0) (hb : b - z ≠ 0) :
    phiJ X Y z E b Fb t Ft
      = (t + z) * (X * (E / (Y * (t - z) ^ 2) - Ft / (2 * Y)) + (1 - Ft) / 2)
        - (X * (1 - Ft) + ((b - t) - (2 * E * (1 / (t - z) - 1 / (b - z)) - 2 * Y * (Fb - Ft))) / 2) := by
  unfold phiJ
  field_simp
  ring

/-- What the checker has to deliver for one firm.  It covers both a distribution with a gap
(`gapEq` by the equation) and one without (`gapEq` by `c = d`). -/
structure Facts (X Y z E a c d b : ℝ) : Prop where
  hX : 0 < X
  hY : 0 < Y
  hz : 0 < z
  hs : X + Y + z = 1
  hE : 0 < E
  ha : 0 < a
  hac : 0 < c - a
  hcd : 0 ≤ d - c
  hdb : 0 < b - d
  hai : 0 < d - z
  hgap : 0 ≤ 2 * z - (b - a)
  hci : 0 < 2 * z - (b - c)
  hb3 : 0 < 3 - b
  densL : 0 ≤ 2 * E - sJ X z E a c * ((c + z) * (c + z))
  gapEq : d - c = 0 ∨ sJ X z E a c * ((c + z) * (c + z)) - 2 * E = 0
  densU : 0 < 2 * E - FbJ Y z E (sJ X z E a c) d b * ((b - z) * (b - z))
  eqA : KAJ X Y z E a c d - E = 0
  eqB : KBJ X Y z E a c d b - E = 0 ∨ (b - (a + 2 * z) = 0 ∧ FbJ Y z E (sJ X z E a c) d b - 1 = 0)
  R : 0 < X + Y * sJ X z E a c + z * sJ X z E a c
  II : 0 < (X + Y * sJ X z E a c + z * sJ X z E a c)
    - (c - z) * (Y * E / (X * ((a + z) * (a + z))) + (1 - sJ X z E a c) / 2)
  III : ∀ u ∈ Icc (0:ℝ) 1,
    let t := d + u * (b - d)
    0 < phiJ X Y z E b (FbJ Y z E (sJ X z E a c) d b) t
      (fJ Y z E (1 - sJ X z E a c) (u * (b - d)) t)

lemma Facts.side {X Y z E a c d b : ℝ} (f : Facts X Y z E a c d b) : Side X Y z E a c d b := by
  have hs := sJ_eq X z E a c
  have hFb : FbJ Y z E (sJ X z E a c) d b = Fup Y E z d (1 - sD X E z a c) b := by
    unfold FbJ sD; rw [fJ_eq, hs]
  have hsD : sJ X z E a c = sD X E z a c := by unfold sD; exact hs
  refine
    { hx := f.hX, hy := f.hY, hz := f.hz, hs := f.hs, hE := f.hE, ha := f.ha,
      hac := by linarith [f.hac], hcd := by linarith [f.hcd], hdb := by linarith [f.hdb],
      hai := f.hai, hgap := by linarith [f.hgap], hci := by linarith [f.hci],
      hb3 := by linarith [f.hb3], densL := ?_, gapEq := ?_,
      densU := ?_, eqA := ?_, eqB := ?_, condII := ?_, condIII := ?_ }
  · have := f.densL; rw [hsD] at this; nlinarith
  · rcases f.gapEq with h | h
    · exact Or.inl (by linarith)
    · right; rw [hsD] at h; nlinarith
  · have := f.densU; rw [hFb] at this; nlinarith
  · have := f.eqA
    unfold KAJ at this; rw [hsD] at this; unfold KA; linarith
  · rcases f.eqB with h | ⟨h1, h2⟩
    · left; unfold KBJ intUJ at h; rw [hFb, hsD] at h; unfold KB intU; linarith
    · right; rw [hFb] at h2
      exact ⟨by linarith, by unfold UD; linarith⟩
  · have h1 := f.II; have h2 := f.R
    rw [hsD] at h1 h2
    rcases le_total (c - z) 0 with h | h
    · rw [max_eq_left h, zero_mul]; exact h2.le
    · rw [max_eq_right h]
      have e : (a + z) * (a + z) = (a + z) ^ 2 := by ring
      rw [e] at h1; linarith
  · intro t ht
    have hbd : 0 < b - d := f.hdb
    set u := (t - d) / (b - d) with hu
    have hu01 : u ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg (by linarith [ht.1]) hbd.le, (div_le_one hbd).2 (by linarith [ht.2])⟩
    have h := f.III u hu01
    have eL : u * (b - d) = t - d := div_mul_cancel₀ _ hbd.ne'
    have et : d + (t - d) = t := by ring
    simp only [eL, et] at h
    have htz : 0 < t - z := lt_of_lt_of_le f.hai (by linarith [ht.1])
    have hbz : b - z ≠ 0 := by
      have h1 := f.hai; have h2 := f.hdb; intro hh; linarith
    rw [phiJ_eq f.hY.ne' htz.ne' hbz] at h
    have hFt : fJ Y z E (1 - sJ X z E a c) (t - d) t = Fup Y E z d (1 - sD X E z a c) t := by
      rw [fJ_eq, hsD]
    rw [hFt, hFb] at h
    have hU : UD X Y E z a c d t = 1 - Fup Y E z d (1 - sD X E z a c) t := rfl
    have hI : (∫ w in t..b, UD X Y E z a c d w) = (b - t) - (2 * E * (1 / (t - z) - 1 / (b - z))
        - 2 * Y * (Fup Y E z d (1 - sD X E z a c) b - Fup Y E z d (1 - sD X E z a c) t)) := by
      have i1 := integral_Fup (x := Y) (E := E) (F0 := 1 - sD X E z a c) (z := z) (d := d) (b := b)
        f.hY.ne' f.hai (by linarith [f.hdb])
      have i2 := integral_Fup (x := Y) (E := E) (F0 := 1 - sD X E z a c) (z := z) (d := d) (b := t)
        f.hY.ne' f.hai ht.1
      have cont : ∀ v w, d ≤ v → d ≤ w →
          IntervalIntegrable (Fup Y E z d (1 - sD X E z a c)) volume v w := by
        intro v w hv hw
        refine ContinuousOn.intervalIntegrable fun r hr => ?_
        have hr' : d ≤ r := le_trans (le_min hv hw) hr.1
        exact (hasDerivAt_Fup f.hai (lt_of_lt_of_le f.hai (by linarith))).continuousAt.continuousWithinAt
      have i3 := intervalIntegral.integral_add_adjacent_intervals (cont d t le_rfl ht.1)
        (cont t b ht.1 (by linarith [f.hdb]))
      have i4 : (∫ w in t..b, UD X Y E z a c d w)
          = (b - t) - ∫ w in t..b, Fup Y E z d (1 - sD X E z a c) w := by
        unfold UD
        rw [intervalIntegral.integral_sub intervalIntegrable_const (cont t b ht.1 (by linarith [f.hdb])),
          intervalIntegral.integral_const, smul_eq_mul, mul_one]
      rw [i4]; linarith
    rw [hU, hI]
    rw [sub_sub_cancel]
    exact (sub_pos.1 h).le

/-- The bound on the deviator's profit: just below the profit `0.4930674…` on the equilibrium path. -/
noncomputable def estar : ℝ := 493067 / 1000000

/-- The subgame at `(y, x)` has a price equilibrium in which the firm at `y` earns at most `estar`. -/
def Good (y x : ℝ) : Prop :=
  ∃ μ1 μ2 : Measure ℝ, PriceEq y x (1 - y - x) μ1 μ2 ∧ value y (1 - y - x) μ1 μ2 ≤ estar

lemma good_of_sides {y x E1 E2 a1 a2 b1 b2 c1 c2 : ℝ}
    (h1 : Side y x (1 - y - x) E1 a2 c1 (a1 + (1 - y - x)) b2)
    (h2 : Side x y (1 - y - x) E2 a1 c2 (a2 + (1 - y - x)) b1)
    (hc1 : c1 = b1 - (1 - y - x)) (hc2 : c2 = b2 - (1 - y - x))
    (hE : 0 < estar - E1) : Good y x := by
  subst hc1 hc2
  obtain ⟨μ1, μ2, h, h1, -⟩ := lemma_D h1 h2
  exact ⟨μ1, μ2, h, by rw [h1]; linarith⟩

lemma div_le_div_S {a b : Int} (h : a ≤ b) : (a : ℝ) / S ≤ (b : ℝ) / S :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) S_pos.le

/-- `y` between the two ends of a box, in the form that `box` wants. -/
lemma abs_sub_div_le (y0 hy : Int) {y : ℝ} (h1 : ((y0 - hy : Int) : ℝ) / S ≤ y)
    (h2 : y ≤ ((y0 + hy : Int) : ℝ) / S) : |y - (y0 : ℝ) / S| ≤ (hy : ℝ) / S := by
  rw [Int.cast_sub, sub_div] at h1
  rw [Int.cast_add, add_div] at h2
  rw [abs_le]; constructor <;> linarith

/-! ## Type T2 (the deviator has an atom at its top price) -/

noncomputable def T2sJ (x z b1 c E2 : ℝ) : ℝ := sJ x z E2 (b1 * b1 / 2) c
noncomputable def T2Fb (x z b1 c : ℝ) : ℝ :=
  fJ x z (b1 * b1 / 2) 0 (c - b1 * b1 / 2) (c + z)
noncomputable def T2intS1 (x z b1 c E2 : ℝ) : ℝ :=
  2 * x * (T2sJ x z b1 c E2 - 1) + 2 * E2 * (1 / (b1 * b1 / 2 + z) - 1 / (c + z))
noncomputable def T2intS2 (x z b1 c : ℝ) : ℝ :=
  (c + z - (b1 * b1 / 2 + z))
    - (2 * (b1 * b1 / 2) * (1 / (b1 * b1 / 2) - 1 / c) - 2 * x * T2Fb x z b1 c)

structure Facts2 (x y z b1 c E2 : ℝ) : Prop where
  hx : 0 < x
  hy : 0 < y
  hz : 0 < z
  hs : x + y + z = 1
  hb1 : 0 < b1
  hE2 : 0 < E2
  hac : 0 < c - b1 * b1 / 2
  hcb : 0 < b1 - c
  hg : 0 < b1 * b1 / 2 + 2 * z - b1
  hb3 : 0 < 3 - b1
  hc3 : 0 < 3 - (c + z)
  delta2 : 0 < 1 - T2Fb x z b1 c
  densU : 0 < b1 * b1 - T2Fb x z b1 c * (c * c)
  eq_s : T2sJ x z b1 c E2 * ((c + z) * (c + z)) - 2 * E2 = 0
  eq_b1 : b1 - (b1 * b1 / 2 + z + T2intS2 x z b1 c + (1 + y - x)) / 2 = 0
  eq_K2 : (b1 * b1 / 2 + z) * (x + (T2intS1 x z b1 c E2 + T2sJ x z b1 c E2 * (b1 - c)) / 2) - E2 = 0
  cond_h : 0 < E2 - (b1 - z) * (x + y * T2sJ x z b1 c E2 + ((b1 * b1 / 2 - b1 + 2 * z)
    + T2intS1 x z b1 c E2 + T2sJ x z b1 c E2 * (b1 - c)) / 2)
  R : 0 < x + y * T2sJ x z b1 c E2 + z * T2sJ x z b1 c E2
    - (b1 - z) * (1 - T2sJ x z b1 c E2) / 2
  II : 0 < x + y * T2sJ x z b1 c E2 + z * T2sJ x z b1 c E2
    - (b1 - z) * (1 - T2sJ x z b1 c E2) / 2
    - (c - z) * (y * E2 / (x * ((b1 * b1 / 2 + z) * (b1 * b1 / 2 + z))))
  III : ∀ u ∈ Icc (0:ℝ) 1,
    let t := b1 * b1 / 2 + z + u * (c - b1 * b1 / 2)
    0 < phiJ y x z (b1 * b1 / 2) (c + z) (T2Fb x z b1 c) t
      (fJ x z (b1 * b1 / 2) 0 (u * (c - b1 * b1 / 2)) t)

lemma integral_one_sub_Fup {x E z d b t : ℝ} (hx : x ≠ 0) (hd : 0 < d - z) (hdt : d ≤ t)
    (htb : t ≤ b) :
    (∫ w in t..b, (1 - Fup x E z d 0 w))
      = (b - t) - (2 * E * (1 / (t - z) - 1 / (b - z)) - 2 * x * (Fup x E z d 0 b - Fup x E z d 0 t)) := by
  have i1 := integral_Fup (x := x) (E := E) (F0 := 0) (z := z) (d := d) (b := b) hx hd (hdt.trans htb)
  have i2 := integral_Fup (x := x) (E := E) (F0 := 0) (z := z) (d := d) (b := t) hx hd hdt
  have cont : ∀ v w, d ≤ v → d ≤ w → IntervalIntegrable (Fup x E z d 0) volume v w := by
    intro v w hv hw
    refine ContinuousOn.intervalIntegrable fun r hr => ?_
    have hr' : d ≤ r := le_trans (le_min hv hw) hr.1
    exact (hasDerivAt_Fup hd (lt_of_lt_of_le hd (by linarith))).continuousAt.continuousWithinAt
  have i3 := intervalIntegral.integral_add_adjacent_intervals (cont d t le_rfl hdt)
    (cont t b hdt (hdt.trans htb))
  rw [intervalIntegral.integral_sub intervalIntegrable_const (cont t b hdt (hdt.trans htb)),
    intervalIntegral.integral_const, smul_eq_mul, mul_one]
  linarith

lemma Facts2.t2 {x y z b1 c E2 : ℝ} (f : Facts2 x y z b1 c E2) : T2 x y z b1 c E2 := by
  have ea : b1 * b1 / 2 = b1 ^ 2 / 2 := by ring
  have ha1 : 0 < b1 ^ 2 / 2 := by have := f.hb1; positivity
  have hd : 0 < b1 ^ 2 / 2 + z - z := by linarith
  have hsD : sD x E2 z (b1 ^ 2 / 2) c = T2sJ x z b1 c E2 := by
    unfold sD T2sJ; rw [sJ_eq, ea]
  have hF : ∀ t, fJ x z (b1 * b1 / 2) 0 (t - (b1 ^ 2 / 2 + z)) t
      = Fup x (b1 ^ 2 / 2) z (b1 ^ 2 / 2 + z) 0 t := by
    intro t; rw [fJ_eq, ea]
  have hFb : T2Fb x z b1 c = Fup x (b1 ^ 2 / 2) z (b1 ^ 2 / 2 + z) 0 (c + z) := by
    rw [← hF]; unfold T2Fb
    have : c - b1 * b1 / 2 = c + z - (b1 ^ 2 / 2 + z) := by ring
    rw [this]
  have hdb : b1 ^ 2 / 2 + z ≤ c + z := by have := f.hac; rw [ea] at this; linarith
  have hint : ∀ t, b1 ^ 2 / 2 + z ≤ t → t ≤ c + z →
      (∫ w in t..(c + z), (1 - Fup x (b1 ^ 2 / 2) z (b1 ^ 2 / 2 + z) 0 w))
      = (c + z - t) - (2 * (b1 ^ 2 / 2) * (1 / (t - z) - 1 / c)
          - 2 * x * (T2Fb x z b1 c - Fup x (b1 ^ 2 / 2) z (b1 ^ 2 / 2 + z) 0 t)) := by
    intro t h1 h2
    rw [integral_one_sub_Fup f.hx.ne' hd h1 h2, hFb]
    have : c + z - z = c := by ring
    rw [this]
  refine
    { hx := f.hx, hy := f.hy, hz := f.hz, hs := f.hs, hb1 := f.hb1, hE2 := f.hE2,
      hac := by have := f.hac; rw [ea] at this; linarith, hcb := by linarith [f.hcb],
      hg := by have := f.hg; rw [ea] at this; linarith, hb3 := by linarith [f.hb3],
      hc3 := by linarith [f.hc3], eq_s := ?_, delta2 := ?_, densU := ?_, eq_b1 := ?_,
      eq_K2 := ?_, cond_h := ?_, cond_II := ?_, cond_III := ?_ }
  · have := f.eq_s; rw [hsD]; nlinarith
  · have := f.delta2; rw [hFb] at this; linarith
  · have := f.densU; rw [hFb] at this; nlinarith
  · rw [hint _ le_rfl hdb, Fup_self]
    have := f.eq_b1
    unfold T2intS2 at this; rw [ea] at this
    have e : b1 ^ 2 / 2 + z - z = b1 ^ 2 / 2 := by ring
    rw [e]; linarith
  · have := f.eq_K2
    unfold T2intS1 at this; rw [ea, ← hsD] at this; linarith
  · have := f.cond_h
    unfold T2intS1 at this; rw [ea, ← hsD] at this; linarith
  · have h1 := f.II; have h2 := f.R
    rw [← hsD] at h1 h2
    have e : (b1 * b1 / 2 + z) * (b1 * b1 / 2 + z) = (b1 ^ 2 / 2 + z) ^ 2 := by ring
    rw [e] at h1
    rcases le_total (c - z) 0 with h | h
    · rw [max_eq_left h, zero_mul]; linarith
    · rw [max_eq_right h]; linarith
  · intro t ht
    have hbd : 0 < c - b1 * b1 / 2 := f.hac
    set u := (t - (b1 ^ 2 / 2 + z)) / (c - b1 * b1 / 2) with hu
    have hu01 : u ∈ Icc (0:ℝ) 1 := by
      refine ⟨div_nonneg (by linarith [ht.1]) hbd.le, (div_le_one hbd).2 ?_⟩
      rw [ea]; linarith [ht.2]
    have h := f.III u hu01
    have eL : u * (c - b1 * b1 / 2) = t - (b1 ^ 2 / 2 + z) := div_mul_cancel₀ _ hbd.ne'
    have et : b1 * b1 / 2 + z + (t - (b1 ^ 2 / 2 + z)) = t := by rw [ea]; ring
    simp only [eL, et, hF] at h
    have htz : t - z ≠ 0 := by
      have h1 := ht.1; have : 0 < t - z := by linarith
      exact this.ne'
    have hcz : c + z - z ≠ 0 := by
      have h2 := f.hac; have h3 : 0 < c := by linarith
      simpa using h3.ne'
    rw [phiJ_eq f.hx.ne' htz hcz, ea, show c + z - z = c by ring] at h
    rw [hint t ht.1 ht.2]
    exact (sub_pos.1 h).le

lemma good_of_t2 {y x b1 c E2 : ℝ} (f : Facts2 x y (1 - y - x) b1 c E2)
    (hE : 0 < estar - b1 * b1 / 2) : Good y x := by
  obtain ⟨μ1, μ2, h, h1, -⟩ := lemma_T2 f.t2
  refine ⟨μ1, μ2, h, ?_⟩
  rw [h1]
  have : b1 * b1 / 2 = b1 ^ 2 / 2 := by ring
  linarith

end Cert
