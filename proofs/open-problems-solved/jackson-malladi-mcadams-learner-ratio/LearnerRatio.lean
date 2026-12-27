import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Jackson–Malladi–McAdams (arXiv:2608.18283), Prop. 2 / footnote 19: the 4/3 bound, all `t`. -/

namespace LearnerRatio

/-- `u i` is the probability of an event at depth `t` given that the chain starts with content `i`
(`.1`: start with 1, `.2`: start with 0). One more relay step, conditioning on the first one. -/
def step (p1 p0 m01 m10 : ℝ) (u : ℝ × ℝ) : ℝ × ℝ :=
  (p1 * ((1 - m10) * u.1 + m10 * u.2), p0 * (m01 * u.1 + (1 - m01) * u.2))

/-- Probability that `s_t = 1`. -/
def one (p1 p0 m01 m10 : ℝ) (t : ℕ) : ℝ × ℝ := (step p1 p0 m01 m10)^[t] (1, 0)
/-- Probability that `s_t = 0`. -/
def zero (p1 p0 m01 m10 : ℝ) (t : ℕ) : ℝ × ℝ := (step p1 p0 m01 m10)^[t] (0, 1)

structure Facts (a b : ℝ × ℝ) : Prop where
  a1 : 0 ≤ a.1
  a0 : 0 ≤ a.2
  b1 : 0 ≤ b.1
  b0 : 0 ≤ b.2
  le1 : a.1 + b.1 ≤ 1
  le0 : a.2 + b.2 ≤ 1
  surv : a.2 + b.2 ≤ a.1 + b.1
  tp2 : b.1 * a.2 ≤ a.1 * b.2

lemma facts {p1 p0 m01 m10 : ℝ} (h0 : 0 ≤ p0) (h01 : p0 ≤ p1) (h1 : p1 ≤ 1)
    (hm : 0 ≤ m01) (hn : 0 ≤ m10) (hmn : m01 + m10 ≤ 1) (t : ℕ) :
    Facts (one p1 p0 m01 m10 t) (zero p1 p0 m01 m10 t) := by
  induction t with
  | zero => constructor <;> norm_num [one, zero]
  | succ t ih =>
    have e1 : one p1 p0 m01 m10 (t+1) = step p1 p0 m01 m10 (one p1 p0 m01 m10 t) := by
      simp only [one, Function.iterate_succ_apply']
    have e0 : zero p1 p0 m01 m10 (t+1) = step p1 p0 m01 m10 (zero p1 p0 m01 m10 t) := by
      simp only [zero, Function.iterate_succ_apply']
    rw [e1, e0]
    generalize one p1 p0 m01 m10 t = a at ih
    generalize zero p1 p0 m01 m10 t = b at ih
    obtain ⟨a1, a0, b1, b0, le1, le0, surv, tp2⟩ := ih
    have p1n : 0 ≤ p1 := le_trans h0 h01
    have c10 : 0 ≤ 1 - m10 := by linarith
    have c01 : 0 ≤ 1 - m01 := by linarith
    have mix : ∀ x y c : ℝ, 0 ≤ c → c ≤ 1 → x ≤ 1 → y ≤ 1 → (1 - c) * x + c * y ≤ 1 := by
      intro x y c hc hc1 hx hy
      nlinarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.2 hc1), mul_le_mul_of_nonneg_left hy hc]
    have q1le : (1 - m10) * (a.1 + b.1) + m10 * (a.2 + b.2) ≤ 1 :=
      mix _ _ _ hn (by linarith) le1 le0
    have q0le : m01 * (a.1 + b.1) + (1 - m01) * (a.2 + b.2) ≤ 1 := by
      have := mix (a.2 + b.2) (a.1 + b.1) m01 hm (by linarith) le0 le1; linarith
    have q0n : 0 ≤ m01 * (a.1 + b.1) + (1 - m01) * (a.2 + b.2) :=
      add_nonneg (mul_nonneg hm (by linarith)) (mul_nonneg c01 (by linarith))
    have q01 : m01 * (a.1 + b.1) + (1 - m01) * (a.2 + b.2)
        ≤ (1 - m10) * (a.1 + b.1) + m10 * (a.2 + b.2) := by
      nlinarith [mul_nonneg (show 0 ≤ 1 - m01 - m10 by linarith) (sub_nonneg.2 surv)]
    have q1n := le_trans q0n q01
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [step]
    · exact mul_nonneg p1n (add_nonneg (mul_nonneg c10 a1) (mul_nonneg hn a0))
    · exact mul_nonneg h0 (add_nonneg (mul_nonneg hm a1) (mul_nonneg c01 a0))
    · exact mul_nonneg p1n (add_nonneg (mul_nonneg c10 b1) (mul_nonneg hn b0))
    · exact mul_nonneg h0 (add_nonneg (mul_nonneg hm b1) (mul_nonneg c01 b0))
    · have := mul_le_one₀ h1 q1n q1le; linarith
    · have := mul_le_one₀ (le_trans h01 h1) q0n q0le; linarith
    · have := mul_le_mul h01 q01 q0n p1n; linarith
    · have key := mul_le_mul_of_nonneg_left tp2
        (mul_nonneg (mul_nonneg p1n h0) (show 0 ≤ 1 - m01 - m10 by linarith))
      linear_combination key

/-! Payoffs: `θ` prior of state 1; `a`, `b`, `1 - a - b` the laws of `s_t = 1, 0, ∅`. -/

/-- Bayesian: best guess after each of the three observations. -/
noncomputable def UB (θ : ℝ) (a b : ℝ × ℝ) : ℝ :=
  max (θ * a.1) ((1-θ) * a.2) + max (θ * b.1) ((1-θ) * b.2)
    + max (θ * (1 - a.1 - b.1)) ((1-θ) * (1 - a.2 - b.2))
/-- Survival rule: guess 1 iff something arrives. -/
def US (θ : ℝ) (a b : ℝ × ℝ) : ℝ := θ * a.1 + θ * b.1 + (1-θ) * (1 - a.2 - b.2)
/-- Content rule: guess the content; if nothing, follow the prior (coin flip at 1/2). -/
noncomputable def UC (θ : ℝ) (a b : ℝ × ℝ) : ℝ :=
  θ * a.1 + (1-θ) * b.2 +
    if 1/2 < θ then θ * (1 - a.1 - b.1)
    else if θ < 1/2 then (1-θ) * (1 - a.2 - b.2)
    else (θ * (1 - a.1 - b.1) + (1-θ) * (1 - a.2 - b.2)) / 2
/-- Naive: follow the prior. -/
noncomputable def UN (θ : ℝ) : ℝ := max θ (1-θ)

lemma bound {θ : ℝ} {a b : ℝ × ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (h : Facts a b) :
    UB θ a b ≤ 4/3 * max (max (US θ a b) (UC θ a b)) (UN θ) := by
  obtain ⟨a1, a0, b1, b0, le1, le0, surv, tp2⟩ := h
  have hS := le_trans (le_max_left (US θ a b) (UC θ a b)) (le_max_left _ (UN θ))
  have hC := le_trans (le_max_right (US θ a b) (UC θ a b)) (le_max_left _ (UN θ))
  have hN : UN θ ≤ max (max (US θ a b) (UC θ a b)) (UN θ) := le_max_right _ _
  have hNa : θ ≤ UN θ := le_max_left _ _
  have hNb : 1 - θ ≤ UN θ := le_max_right _ _
  generalize max (max (US θ a b) (UC θ a b)) (UN θ) = M at *
  have θ' : 0 ≤ 1 - θ := by linarith
  have ub1 : UB θ a b ≤ 1 := by
    have : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → max (θ * x) ((1-θ) * y) ≤ θ * x + (1-θ) * y :=
      fun x y hx hy => max_le (le_add_of_nonneg_right (mul_nonneg θ' hy))
        (le_add_of_nonneg_left (mul_nonneg hθ hx))
    have h1 := this _ _ a1 a0
    have h2 := this _ _ b1 b0
    have h3 := this (1 - a.1 - b.1) (1 - a.2 - b.2) (by linarith) (by linarith)
    unfold UB; linarith
  have hM : 1/2 ≤ M := by linarith
  -- "content 0 says state 1" forces "content 1 says state 1"
  have mono : (1-θ) * b.2 < θ * b.1 → (1-θ) * a.2 ≤ θ * a.1 := by
    intro hb
    have hbpos : 0 < b.1 := by
      rcases b1.lt_or_eq with h | h
      · exact h
      · rw [← h] at hb; linarith [mul_nonneg θ' b0]
    have k1 := mul_le_mul_of_nonneg_left tp2 θ'
    have k2 := mul_le_mul_of_nonneg_left hb.le a1
    have : b.1 * ((1-θ) * a.2) ≤ b.1 * (θ * a.1) := by linear_combination k1 + k2
    exact le_of_mul_le_mul_left this hbpos
  unfold UB US UC at *
  rcases lt_trichotomy θ (1/2) with hlt | heq | hgt
  · rw [if_neg (by linarith), if_pos hlt] at hC
    have he : θ * (1 - a.1 - b.1) ≤ (1-θ) * (1 - a.2 - b.2) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) θ'
    rw [max_eq_right he] at ub1 ⊢
    rcases le_or_gt (θ * b.1) ((1-θ) * b.2) with hb | hb
    · rw [max_eq_right hb] at ub1 ⊢
      rcases le_total (θ * a.1) ((1-θ) * a.2) with ha | ha
      · rw [max_eq_right ha]; linarith
      · rw [max_eq_left ha]; linarith
    · rw [max_eq_left hb.le, max_eq_left (mono hb)] at ub1 ⊢; linarith
  · subst heq
    rw [if_neg (by linarith), if_neg (by linarith)] at hC
    rcases le_or_gt ((1/2 : ℝ) * b.1) ((1 - 1/2) * b.2) with hb | hb
    · rw [max_eq_right hb] at ub1 ⊢
      rcases le_total ((1/2 : ℝ) * a.1) ((1 - 1/2) * a.2) with ha | ha
      · rw [max_eq_right ha] at ub1 ⊢
        rcases le_total ((1/2 : ℝ) * (1 - a.1 - b.1)) ((1 - 1/2) * (1 - a.2 - b.2)) with he | he
        · rw [max_eq_right he]; linarith
        · rw [max_eq_left he]; linarith
      · rw [max_eq_left ha] at ub1 ⊢
        rcases le_total ((1/2 : ℝ) * (1 - a.1 - b.1)) ((1 - 1/2) * (1 - a.2 - b.2)) with he | he
        · rw [max_eq_right he] at ub1 ⊢; linarith
        · rw [max_eq_left he]; linarith
    · rw [max_eq_left hb.le, max_eq_left (mono hb)] at ub1 ⊢
      rcases le_total ((1/2 : ℝ) * (1 - a.1 - b.1)) ((1 - 1/2) * (1 - a.2 - b.2)) with he | he
      · rw [max_eq_right he]; linarith
      · rw [max_eq_left he]; linarith
  · rw [if_pos hgt] at hC
    rcases le_or_gt (θ * b.1) ((1-θ) * b.2) with hb | hb
    · rw [max_eq_right hb] at ub1 ⊢
      rcases le_total (θ * (1 - a.1 - b.1)) ((1-θ) * (1 - a.2 - b.2)) with he | he
      · rw [max_eq_right he] at ub1 ⊢
        rcases le_total (θ * a.1) ((1-θ) * a.2) with ha | ha
        · rw [max_eq_right ha]; linarith
        · rw [max_eq_left ha] at ub1 ⊢
          -- the only case where the Bayesian differs from all three: U_B - gaps = θ
          linarith
      · rw [max_eq_left he]
        rcases le_total (θ * a.1) ((1-θ) * a.2) with ha | ha
        · have : (1-θ) * a.2 + (1-θ) * b.2 + θ * (1 - a.1 - b.1) ≤ θ := by
            have hle : (1-θ) * (a.2 + b.2) ≤ θ * (a.1 + b.1) :=
              mul_le_mul (by linarith) surv (by linarith) hθ
            linarith
          rw [max_eq_right ha]; linarith
        · rw [max_eq_left ha]; linarith
    · rw [max_eq_left hb.le, max_eq_left (mono hb)] at ub1 ⊢
      rcases le_total (θ * (1 - a.1 - b.1)) ((1-θ) * (1 - a.2 - b.2)) with he | he
      · rw [max_eq_right he]; linarith
      · rw [max_eq_left he]; linarith

/-- **The conjecture**, for every chain length `t` (also asymmetric mutation `m01 + m10 ≤ 1`). -/
theorem four_thirds {θ p1 p0 m01 m10 : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (h0 : 0 ≤ p0) (h01 : p0 ≤ p1) (h1 : p1 ≤ 1)
    (hm : 0 ≤ m01) (hn : 0 ≤ m10) (hmn : m01 + m10 ≤ 1) (t : ℕ) :
    UB θ (one p1 p0 m01 m10 t) (zero p1 p0 m01 m10 t) ≤
      4/3 * max (max (US θ (one p1 p0 m01 m10 t) (zero p1 p0 m01 m10 t))
        (UC θ (one p1 p0 m01 m10 t) (zero p1 p0 m01 m10 t))) (UN θ) :=
  bound hθ hθ1 (facts h0 h01 h1 hm hn hmn t)

/-- Without the naive learner the bound fails (already at `t = 1`). -/
theorem naive_needed :
    4/3 * max (US (9/10) (one (7/10) (7/10) (1/2) (1/2) 1) (zero (7/10) (7/10) (1/2) (1/2) 1))
        (UC (9/10) (one (7/10) (7/10) (1/2) (1/2) 1) (zero (7/10) (7/10) (1/2) (1/2) 1))
      < UB (9/10) (one (7/10) (7/10) (1/2) (1/2) 1) (zero (7/10) (7/10) (1/2) (1/2) 1) := by
  norm_num [one, zero, step, US, UC, UB]

/-- Sharpness at every `t ≥ 1`: with `p1 = 1`, `p0 ^ t = 1/2`, no noise, the ratio is `2/(1+θ)`,
which tends to 4/3 as `θ` decreases to 1/2. -/
theorem sharp {θ : ℝ} (hθ : 1/2 < θ) (hθ1 : θ ≤ 1) {t : ℕ} (ht : t ≠ 0) :
    ∃ p0 : ℝ, 0 ≤ p0 ∧ p0 ≤ 1 ∧
      UB θ (one 1 p0 0 0 t) (zero 1 p0 0 0 t) = 2/(1+θ) *
        max (max (US θ (one 1 p0 0 0 t) (zero 1 p0 0 0 t))
          (UC θ (one 1 p0 0 0 t) (zero 1 p0 0 0 t))) (UN θ) := by
  refine ⟨(1/2 : ℝ) ^ ((t : ℝ)⁻¹), by positivity,
    Real.rpow_le_one (by norm_num) (by norm_num) (by positivity), ?_⟩
  have hp : ((1/2 : ℝ) ^ ((t : ℝ)⁻¹)) ^ t = 1/2 := Real.rpow_inv_natCast_pow (by norm_num) ht
  generalize (1/2 : ℝ) ^ ((t : ℝ)⁻¹) = p at *
  have h1 : ∀ n, one 1 p 0 0 n = (1, 0) ∧ zero 1 p 0 0 n = (0, p ^ n) := by
    intro n
    induction n with
    | zero => simp [one, zero]
    | succ n ih =>
      unfold one zero at *
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.1, ih.2]
      simp [step, pow_succ']
  rw [(h1 t).1, (h1 t).2, hp]
  have e1 : UB θ (1, 0) (0, 1/2) = 1 := by
    have m1 : max (θ * 1) ((1-θ) * 0) = θ := by
      rw [max_eq_left (by linarith)]; ring
    have m2 : max (θ * 0) ((1-θ) * (1/2)) = (1-θ)/2 := by
      rw [max_eq_right (by linarith)]; ring
    have m3 : max (θ * (1 - 1 - 0)) ((1-θ) * (1 - 0 - 1/2)) = (1-θ)/2 := by
      rw [max_eq_right (by linarith)]; ring
    unfold UB; dsimp only; rw [m1, m2, m3]; ring
  have e2 : US θ (1, 0) (0, 1/2) = (1+θ)/2 := by unfold US; norm_num; ring
  have e3 : UC θ (1, 0) (0, 1/2) = (1+θ)/2 := by
    unfold UC; rw [if_pos hθ]; norm_num; ring
  have e4 : UN θ = θ := by unfold UN; exact max_eq_left (by linarith)
  rw [e1, e2, e3, e4, max_self, max_eq_left (by linarith)]
  have : (1:ℝ) + θ ≠ 0 := by linarith
  field_simp

end LearnerRatio

#print axioms LearnerRatio.four_thirds
#print axioms LearnerRatio.naive_needed
#print axioms LearnerRatio.sharp
