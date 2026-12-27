/-
Milevsky & Salisbury, "Equitable retirement income tontines: mixing cohorts without
discriminating", arXiv:1610.09384, Conjecture 7 (uniqueness part):
  "Fix the x_i, n_i, and w_i. ... Up to an arbitrary multiplicative constant, there is at most one
   such π" (π making the natural tontine equitable).
It is FALSE: there is a survival function (smooth, strictly decreasing, positive), two cohorts of
ages 0 and Δ with sizes 10 and 1 investing 13/2 and 1, and two non-proportional equitable π.
-/
import Mathlib

open MeasureTheory Set Filter Topology
open scoped BigOperators

noncomputable section

namespace Tontine

/-! ### The model (Section 3 of the source), two cohorts -/

/-- `P(Bin(m,p) = k)`. -/
def binom (m k : ℕ) (p : ℝ) : ℝ := (m.choose k) * p ^ k * (1 - p) ^ (m - k)

/-- `E_i[1/(u₁N₁ + u₂N₂)]` for a living member of cohort 1: `N₁ - 1 ~ Bin(n₁-1,p₁)`,
`N₂ ~ Bin(n₂,p₂)`. -/
def Einv1 (n₁ n₂ : ℕ) (u₁ u₂ p₁ p₂ : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n₁ - 1 + 1), ∑ l ∈ Finset.range (n₂ + 1),
    binom (n₁ - 1) k p₁ * binom n₂ l p₂ / (u₁ * (k + 1) + u₂ * l)

/-- The same for a living member of cohort 2. -/
def Einv2 (n₁ n₂ : ℕ) (u₁ u₂ p₁ p₂ : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n₁ + 1), ∑ l ∈ Finset.range (n₂ - 1 + 1),
    binom n₁ k p₁ * binom (n₂ - 1) l p₂ / (u₁ * k + u₂ * (l + 1))

/-- `ₜp_x` for the survival function `S`. -/
def surv (S : ℝ → ℝ) (x t : ℝ) : ℝ := S (x + t) / S x

structure Pool where
  S : ℝ → ℝ
  r : ℝ
  x₁ : ℝ
  x₂ : ℝ
  n₁ : ℕ
  n₂ : ℕ
  w₁ : ℝ
  w₂ : ℝ

variable (M : Pool) (π₁ π₂ : ℝ)

/-- Mean number of surviving shares, `Σ π_j w_j n_j ₜp_{x_j}`. -/
def Pool.D (t : ℝ) : ℝ :=
  π₁ * M.w₁ * M.n₁ * surv M.S M.x₁ t + π₂ * M.w₂ * M.n₂ * surv M.S M.x₂ t

/-- The natural payout: proportional to `D`, with `∫₀^∞ e^{-rt} d(t) dt = 1`. -/
def Pool.d (t : ℝ) : ℝ := M.D π₁ π₂ t / ∫ s in Ioi (0:ℝ), Real.exp (-(M.r * s)) * M.D π₁ π₂ s

/-- Total initial investment. -/
def Pool.w : ℝ := M.n₁ * M.w₁ + M.n₂ * M.w₂

def Pool.F1 : ℝ :=
  ∫ t in Ioi (0:ℝ), Real.exp (-(M.r * t)) * surv M.S M.x₁ t * M.w * M.d π₁ π₂ t *
    (π₁ * Einv1 M.n₁ M.n₂ (π₁ * M.w₁) (π₂ * M.w₂) (surv M.S M.x₁ t) (surv M.S M.x₂ t))

def Pool.F2 : ℝ :=
  ∫ t in Ioi (0:ℝ), Real.exp (-(M.r * t)) * surv M.S M.x₂ t * M.w * M.d π₁ π₂ t *
    (π₂ * Einv2 M.n₁ M.n₂ (π₁ * M.w₁) (π₂ * M.w₂) (surv M.S M.x₁ t) (surv M.S M.x₂ t))

/-- `π` is equitable for the natural tontine. -/
def Pool.Equitable : Prop := M.F1 π₁ π₂ = M.F2 π₁ π₂

/-! ### Reduction of the example to a function of one variable -/

/-- Integrands for sizes (10,1), `u = (x,1)`. -/
def g1 (x p q : ℝ) : ℝ := p * (10 * x * p + q) * Einv1 10 1 x 1 p q
def g2 (x p q : ℝ) : ℝ := q * (10 * x * p + q) * Einv2 10 1 x 1 p q

def J (S : ℝ → ℝ) (r Δ : ℝ) (g : ℝ → ℝ → ℝ) : ℝ :=
  ∫ t in Ioi (0:ℝ), Real.exp (-(r * t)) * g (surv S 0 t) (surv S Δ t)

def phi (S : ℝ → ℝ) (r Δ x : ℝ) : ℝ := x * J S r Δ (g1 x) - 13/2 * J S r Δ (g2 x)

def pool (S : ℝ → ℝ) (r Δ : ℝ) : Pool := ⟨S, r, 0, Δ, 10, 1, 13/2, 1⟩

lemma equitable_of_phi (S : ℝ → ℝ) (r Δ x : ℝ) (h : phi S r Δ x = 0) :
    (pool S r Δ).Equitable (x / (13/2)) 1 := by
  set Z := ∫ s in Ioi (0:ℝ), Real.exp (-(r * s)) * (pool S r Δ).D (x / (13/2)) 1 s with hZ
  have hD : ∀ t, (pool S r Δ).D (x / (13/2)) 1 t = 10 * x * surv S 0 t + surv S Δ t := by
    intro t; simp only [Pool.D, pool]; push_cast; ring
  have u1 : x / (13/2) * (pool S r Δ).w₁ = x := by simp only [pool]; ring
  have u2 : (1:ℝ) * (pool S r Δ).w₂ = 1 := by simp [pool]
  have F1 : (pool S r Δ).F1 (x / (13/2)) 1
      = ((pool S r Δ).w / Z * (x / (13/2))) * J S r Δ (g1 x) := by
    rw [J, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    have e : (pool S r Δ).d (x / (13/2)) 1 t = (10 * x * surv S 0 t + surv S Δ t) / Z := by
      rw [Pool.d, hD]; rfl
    simp only [e, u1, u2]
    simp only [pool, g1]
    ring
  have F2 : (pool S r Δ).F2 (x / (13/2)) 1 = ((pool S r Δ).w / Z) * J S r Δ (g2 x) := by
    rw [J, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    have e : (pool S r Δ).d (x / (13/2)) 1 t = (10 * x * surv S 0 t + surv S Δ t) / Z := by
      rw [Pool.d, hD]; rfl
    simp only [e, u1, u2]
    simp only [pool, g2]
    ring
  have h' : x * J S r Δ (g1 x) = 13/2 * J S r Δ (g2 x) := by unfold phi at h; linarith
  unfold Pool.Equitable
  rw [F1, F2]
  linear_combination (pool S r Δ).w / Z * (2/13) * h'

/-! ### Continuity of `g1`, `g2` -/

lemma cont_g1 (x : ℝ) : Continuous (fun v : ℝ × ℝ => g1 x v.1 v.2) := by
  unfold g1 Einv1 binom; fun_prop

lemma cont_g2 (x : ℝ) : Continuous (fun v : ℝ × ℝ => g2 x v.1 v.2) := by
  unfold g2 Einv2 binom; fun_prop

/-! ### The smooth survival functions and their step limit -/

/-- Logistic step. -/
def L (y : ℝ) : ℝ := (1 + Real.exp y)⁻¹

lemma L_pos (y : ℝ) : 0 < L y := by unfold L; positivity
lemma L_cont : Continuous L := by
  unfold L
  exact (continuous_const.add Real.continuous_exp).inv₀ fun y => (by positivity : (0:ℝ) < 1 + Real.exp y).ne'
lemma L_anti : StrictAnti L := fun a b h => by
  unfold L
  exact inv_strictAnti₀ (by positivity) (by simpa using Real.exp_lt_exp.2 h)

lemma L_top : Tendsto L atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _ Real.tendsto_exp_atTop)
lemma L_bot : Tendsto L atBot (𝓝 1) := by
  have := (tendsto_const_nhds (x := (1:ℝ))).add Real.tendsto_exp_atBot
  have h := this.inv₀ (by norm_num : (1:ℝ) + 0 ≠ 0)
  rw [add_zero, inv_one] at h
  exact h

lemma L_lim {s y : ℝ} (h : y ≠ s) :
    Tendsto (fun m : ℕ => L (m * (y - s))) atTop (𝓝 (if y < s then 1 else 0)) := by
  split_ifs with hys
  · refine L_bot.comp ?_
    exact (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const_of_neg (by linarith)
  · have : 0 < y - s := sub_pos.2 (lt_of_le_of_ne (not_lt.1 hys) h.symm)
    exact L_top.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const this)

def a2 : ℝ := 1/800
def b1 : ℝ := 1/32
def b2 : ℝ := 1/8000

variable (t₀ t₁ t₂ : ℝ)

/-- Mixture of four logistic steps (unnormalised). -/
def G (m : ℕ) (y : ℝ) : ℝ :=
  (1 - a2) * L (m * (y - t₁)) + a2 * (1 - b1) * L (m * (y - (t₂ + t₀)))
    + a2 * (b1 - b2) * L (m * (y - (t₂ + t₁))) + a2 * b2 * L (m * (y - 2 * t₂))

def Sm (m : ℕ) (y : ℝ) : ℝ := G t₀ t₁ t₂ m y / G t₀ t₁ t₂ m 0

/-- The step limit. -/
def S0 (y : ℝ) : ℝ :=
  (1 - a2) * (if y < t₁ then 1 else 0) + a2 * (1 - b1) * (if y < t₂ + t₀ then 1 else 0)
    + a2 * (b1 - b2) * (if y < t₂ + t₁ then 1 else 0) + a2 * b2 * (if y < 2 * t₂ then 1 else 0)

lemma G_pos (m : ℕ) (y : ℝ) : 0 < G t₀ t₁ t₂ m y := by
  unfold G
  have h1 : (0:ℝ) < 1 - a2 := by norm_num [a2]
  have h2 : (0:ℝ) < a2 * (1 - b1) := by norm_num [a2, b1]
  have h3 : (0:ℝ) < a2 * (b1 - b2) := by norm_num [a2, b1, b2]
  have h4 : (0:ℝ) < a2 * b2 := by norm_num [a2, b2]
  have := L_pos (m * (y - t₁))
  have := L_pos (m * (y - (t₂ + t₀)))
  have := L_pos (m * (y - (t₂ + t₁)))
  have := L_pos (m * (y - 2 * t₂))
  positivity

lemma G_anti (m : ℕ) (hm : 0 < m) : StrictAnti (G t₀ t₁ t₂ m) := by
  intro x y h
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have k : ∀ s : ℝ, L (m * (y - s)) < L (m * (x - s)) := fun s =>
    L_anti (mul_lt_mul_of_pos_left (by linarith) hm')
  unfold G
  have h1 : (0:ℝ) < 1 - a2 := by norm_num [a2]
  have h2 : (0:ℝ) < a2 * (1 - b1) := by norm_num [a2, b1]
  have h3 : (0:ℝ) < a2 * (b1 - b2) := by norm_num [a2, b1, b2]
  have h4 : (0:ℝ) < a2 * b2 := by norm_num [a2, b2]
  exact add_lt_add (add_lt_add (add_lt_add (mul_lt_mul_of_pos_left (k _) h1)
    (mul_lt_mul_of_pos_left (k _) h2)) (mul_lt_mul_of_pos_left (k _) h3))
    (mul_lt_mul_of_pos_left (k _) h4)

lemma G_cont (m : ℕ) : Continuous (G t₀ t₁ t₂ m) := by
  have := L_cont
  unfold G; fun_prop

/-- Each `Sm` is a continuous, strictly decreasing, positive survival function. -/
lemma Sm_survival (m : ℕ) (hm : 0 < m) :
    Continuous (Sm t₀ t₁ t₂ m) ∧ StrictAnti (Sm t₀ t₁ t₂ m) ∧ Sm t₀ t₁ t₂ m 0 = 1 ∧
      (∀ y, 0 < Sm t₀ t₁ t₂ m y) ∧ Tendsto (Sm t₀ t₁ t₂ m) atTop (𝓝 0) := by
  have p := G_pos t₀ t₁ t₂ m 0
  refine ⟨(G_cont _ _ _ _).div_const _, fun x y h => div_lt_div_of_pos_right (G_anti _ _ _ m hm h) p,
    div_self p.ne', fun y => div_pos (G_pos _ _ _ _ _) p, ?_⟩
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have k : ∀ s : ℝ, Tendsto (fun y => L (m * (y - s))) atTop (𝓝 0) := fun s =>
    L_top.comp ((tendsto_atTop_add_const_right _ (-s) tendsto_id).const_mul_atTop hm')
  have := ((((k t₁).const_mul (1 - a2)).add ((k (t₂ + t₀)).const_mul (a2 * (1 - b1)))).add
    ((k (t₂ + t₁)).const_mul (a2 * (b1 - b2)))).add ((k (2 * t₂)).const_mul (a2 * b2))
  simp only [mul_zero, add_zero] at this
  have := this.div_const (G t₀ t₁ t₂ m 0)
  rwa [zero_div] at this

lemma G_lim {y : ℝ} (h1 : y ≠ t₁) (h2 : y ≠ t₂ + t₀) (h3 : y ≠ t₂ + t₁) (h4 : y ≠ 2 * t₂) :
    Tendsto (fun m => G t₀ t₁ t₂ m y) atTop (𝓝 (S0 t₀ t₁ t₂ y)) :=
  ((((L_lim h1).const_mul _).add ((L_lim h2).const_mul _)).add ((L_lim h3).const_mul _)).add
    ((L_lim h4).const_mul _)

section
variable (h0 : 0 < t₀) (h01 : t₀ < t₁) (h12 : t₁ < t₂)
include h0 h01 h12

lemma S0_zero : S0 t₀ t₁ t₂ 0 = 1 := by
  unfold S0
  rw [if_pos (by linarith), if_pos (by linarith), if_pos (by linarith), if_pos (by linarith)]
  ring

lemma S0_Δ : S0 t₀ t₁ t₂ t₂ = a2 := by
  unfold S0
  rw [if_neg (by linarith), if_pos (by linarith), if_pos (by linarith), if_pos (by linarith)]
  ring

lemma Sm_lim {y : ℝ} (h1 : y ≠ t₁) (h2 : y ≠ t₂ + t₀) (h3 : y ≠ t₂ + t₁) (h4 : y ≠ 2 * t₂) :
    Tendsto (fun m => Sm t₀ t₁ t₂ m y) atTop (𝓝 (S0 t₀ t₁ t₂ y)) := by
  have z : Tendsto (fun m => G t₀ t₁ t₂ m 0) atTop (𝓝 (S0 t₀ t₁ t₂ 0)) :=
    G_lim _ _ _ (by intro h; linarith) (by intro h; linarith) (by intro h; linarith)
      (by intro h; linarith)
  rw [S0_zero t₀ t₁ t₂ h0 h01 h12] at z
  have := (G_lim t₀ t₁ t₂ h1 h2 h3 h4).div z one_ne_zero
  rw [div_one] at this; exact this

lemma Sm_ratio (m : ℕ) (hm : 0 < m) {Δ t : ℝ} (ht : 0 ≤ t) :
    0 ≤ surv (Sm t₀ t₁ t₂ m) Δ t ∧ surv (Sm t₀ t₁ t₂ m) Δ t ≤ 1 := by
  obtain ⟨-, anti, -, pos, -⟩ := Sm_survival t₀ t₁ t₂ m hm
  refine ⟨(div_pos (pos _) (pos _)).le, ?_⟩
  rw [surv, div_le_one (pos _)]
  exact anti.antitone (by linarith)

/-- Dominated convergence: the integrals for `Sm` tend to those for the step function. -/
lemma J_lim (r : ℝ) (hr : 0 < r) (g : ℝ → ℝ → ℝ) (hg : Continuous (fun v : ℝ × ℝ => g v.1 v.2)) :
    Tendsto (fun m => J (Sm t₀ t₁ t₂ m) r t₂ g) atTop (𝓝 (J (S0 t₀ t₁ t₂) r t₂ g)) := by
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (0:ℝ)) (b := 1))).exists_bound_of_continuousOn hg.continuousOn
  unfold J
  refine tendsto_integral_filter_of_dominated_convergence (fun t => C * Real.exp (-r * t))
    ?_ ?_ ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with m hm
    have c := (Sm_survival t₀ t₁ t₂ m hm).1
    have c1 : Continuous (fun t => surv (Sm t₀ t₁ t₂ m) 0 t) :=
      (c.comp (continuous_const.add continuous_id)).div_const _
    have c2 : Continuous (fun t => surv (Sm t₀ t₁ t₂ m) t₂ t) :=
      (c.comp (continuous_const.add continuous_id)).div_const _
    have : Continuous (fun t => g (surv (Sm t₀ t₁ t₂ m) 0 t) (surv (Sm t₀ t₁ t₂ m) t₂ t)) :=
      hg.comp (c1.prodMk c2)
    exact (Continuous.mul (by fun_prop) this).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop 0] with m hm
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have a := Sm_ratio t₀ t₁ t₂ h0 h01 h12 m hm (Δ := 0) (le_of_lt ht)
    have b := Sm_ratio t₀ t₁ t₂ h0 h01 h12 m hm (Δ := t₂) (le_of_lt ht)
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm C, neg_mul]
    exact mul_le_mul_of_nonneg_left (hC (_, _) ⟨⟨a.1, a.2⟩, ⟨b.1, b.2⟩⟩) (Real.exp_pos _).le
  · exact (exp_neg_integrableOn_Ioi 0 hr).const_mul C
  · apply ae_restrict_of_ae
    have ne : ∀ c : ℝ, ∀ᵐ t : ℝ, t ≠ c := fun c => Measure.ae_ne volume c
    filter_upwards [ne t₁, ne (t₂ + t₀), ne (t₂ + t₁), ne (2 * t₂), ne (t₁ - t₂), ne t₀,
      ne (t₁ + 0), ne t₂] with t n1 n2 n3 n4 n5 n6 n7 n8
    have l1 : Tendsto (fun m => surv (Sm t₀ t₁ t₂ m) 0 t) atTop
        (𝓝 (surv (S0 t₀ t₁ t₂) 0 t)) := by
      have a := Sm_lim t₀ t₁ t₂ h0 h01 h12 n1 n2 n3 n4
      simp only [surv, zero_add, (Sm_survival t₀ t₁ t₂ _ _).2.2.1,
        S0_zero t₀ t₁ t₂ h0 h01 h12, div_one]
      refine a.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with m hm
      rw [(Sm_survival t₀ t₁ t₂ m hm).2.2.1, div_one]
    have l2 : Tendsto (fun m => surv (Sm t₀ t₁ t₂ m) t₂ t) atTop
        (𝓝 (surv (S0 t₀ t₁ t₂) t₂ t)) := by
      have a := Sm_lim t₀ t₁ t₂ h0 h01 h12 (y := t₂ + t)
        (by intro h; exact n5 (by linarith)) (by intro h; exact n6 (by linarith))
        (by intro h; exact n7 (by linarith)) (by intro h; exact n8 (by linarith))
      have b := Sm_lim t₀ t₁ t₂ h0 h01 h12 (y := t₂) (by intro h; linarith)
        (by intro h; linarith) (by intro h; linarith) (by intro h; linarith)
      refine a.div b ?_
      rw [S0_Δ t₀ t₁ t₂ h0 h01 h12]; norm_num [a2]
    exact tendsto_const_nhds.mul ((hg.tendsto _).comp (l1.prodMk_nhds l2))

/-! ### The integrals for the step function -/

lemma piece (r : ℝ) (hr : 0 < r) (f : ℝ → ℝ) (a b c : ℝ) (hab : a ≤ b)
    (hf : ∀ t ∈ Ioo a b, f t = c) :
    IntervalIntegrable (fun t => Real.exp (-(r * t)) * f t) volume a b ∧
    ∫ t in a..b, Real.exp (-(r * t)) * f t
      = (Real.exp (-(r * a)) - Real.exp (-(r * b))) / r * c := by
  have ae : ∀ᵐ t : ℝ, t ∈ uIoc a b → Real.exp (-(r * t)) * c = Real.exp (-(r * t)) * f t := by
    filter_upwards [Measure.ae_ne volume b] with t ht hm
    rw [uIoc_of_le hab] at hm
    rw [hf t ⟨hm.1, lt_of_le_of_ne hm.2 ht⟩]
  have hi : IntervalIntegrable (fun t => Real.exp (-(r * t)) * c) volume a b :=
    (by fun_prop : Continuous (fun t => Real.exp (-(r * t)) * c)).intervalIntegrable _ _
  refine ⟨hi.congr_ae ((ae_restrict_iff' measurableSet_uIoc).2 ae), ?_⟩
  rw [← intervalIntegral.integral_congr_ae ae, intervalIntegral.integral_mul_const]
  congr 1
  have d : ∀ t : ℝ, HasDerivAt (fun t => Real.exp (-(r * t)) * (-1 / r))
      (Real.exp (-(r * t))) t := by
    intro t
    have h : HasDerivAt (fun t : ℝ => -(r * t)) (-r) t := by
      simpa using ((hasDerivAt_id t).const_mul r).fun_neg
    refine (h.exp.mul_const (-1 / r)).congr_deriv ?_
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t)
    ((by fun_prop : Continuous (fun t => Real.exp (-(r * t)))).intervalIntegrable _ _)]
  ring

lemma J_S0 (r : ℝ) (hr : 0 < r) (g : ℝ → ℝ → ℝ) (g00 : g 0 0 = 0) :
    J (S0 t₀ t₁ t₂) r t₂ g =
      (1 - Real.exp (-(r * t₀))) / r * g 1 1
      + (Real.exp (-(r * t₀)) - Real.exp (-(r * t₁))) / r * g 1 b1
      + (Real.exp (-(r * t₁)) - Real.exp (-(r * t₂))) / r * g a2 b2
      + Real.exp (-(r * t₂)) * ((1 - Real.exp (-(r * t₀))) / r * g a2 0
        + (Real.exp (-(r * t₀)) - Real.exp (-(r * t₁))) / r * g (a2 * b1) 0
        + (Real.exp (-(r * t₁)) - Real.exp (-(r * t₂))) / r * g (a2 * b2) 0) := by
  set f : ℝ → ℝ := fun t => g (surv (S0 t₀ t₁ t₂) 0 t) (surv (S0 t₀ t₁ t₂) t₂ t) with hf
  have p1 : ∀ t, surv (S0 t₀ t₁ t₂) 0 t = S0 t₀ t₁ t₂ t := by
    intro t; rw [surv, zero_add, S0_zero t₀ t₁ t₂ h0 h01 h12, div_one]
  have p2 : ∀ t, surv (S0 t₀ t₁ t₂) t₂ t = S0 t₀ t₁ t₂ (t₂ + t) / a2 := by
    intro t; rw [surv, S0_Δ t₀ t₁ t₂ h0 h01 h12]
  have ha : a2 ≠ 0 := by norm_num [a2]
  have val : ∀ (a b u v : ℝ),
      (∀ t ∈ Ioo a b, S0 t₀ t₁ t₂ t = u ∧ S0 t₀ t₁ t₂ (t₂ + t) = a2 * v) →
      ∀ t ∈ Ioo a b, f t = g u v := by
    intro a b u v h t ht
    simp only [hf, p1, p2, (h t ht).1, (h t ht).2, mul_div_cancel_left₀ _ ha]
  -- values of the step function
  have V : ∀ y, y < t₁ → S0 t₀ t₁ t₂ y = 1 := by
    intro y hy
    unfold S0
    rw [if_pos hy, if_pos (by linarith), if_pos (by linarith), if_pos (by linarith)]; ring
  have W : ∀ y, t₁ < y → y < t₂ + t₀ → S0 t₀ t₁ t₂ y = a2 := by
    intro y hy hy'
    unfold S0
    rw [if_neg (by linarith), if_pos hy', if_pos (by linarith), if_pos (by linarith)]; ring
  have X : ∀ y, t₂ + t₀ < y → y < t₂ + t₁ → S0 t₀ t₁ t₂ y = a2 * b1 := by
    intro y hy hy'
    unfold S0
    rw [if_neg (by linarith), if_neg (by linarith), if_pos hy', if_pos (by linarith)]; ring
  have Y : ∀ y, t₂ + t₁ < y → y < 2 * t₂ → S0 t₀ t₁ t₂ y = a2 * b2 := by
    intro y hy hy'
    unfold S0
    rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith), if_pos hy']; ring
  have Z : ∀ y, 2 * t₂ < y → S0 t₀ t₁ t₂ y = 0 := by
    intro y hy
    unfold S0
    rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith),
      if_neg (by linarith)]; ring
  have q1 := piece t₀ t₁ t₂ h0 h01 h12 r hr f 0 t₀ (g 1 1) h0.le (val _ _ _ _ fun t ht =>
    ⟨V t (by linarith [ht.2]), by
      rw [mul_one]; exact W _ (by linarith [ht.1]) (by linarith [ht.2])⟩)
  have q2 := piece t₀ t₁ t₂ h0 h01 h12 r hr f t₀ t₁ (g 1 b1) h01.le (val _ _ _ _ fun t ht =>
    ⟨V t ht.2, X _ (by linarith [ht.1]) (by linarith [ht.2])⟩)
  have q3 := piece t₀ t₁ t₂ h0 h01 h12 r hr f t₁ t₂ (g a2 b2) h12.le (val _ _ _ _ fun t ht =>
    ⟨W t ht.1 (by linarith [ht.2]), Y _ (by linarith [ht.1]) (by linarith [ht.2])⟩)
  have q4 := piece t₀ t₁ t₂ h0 h01 h12 r hr f t₂ (t₂ + t₀) (g a2 0) (by linarith)
    (val _ _ _ _ fun t ht => ⟨W t (by linarith [ht.1]) ht.2, by
      rw [mul_zero]; exact Z _ (by linarith [ht.1])⟩)
  have q5 := piece t₀ t₁ t₂ h0 h01 h12 r hr f (t₂ + t₀) (t₂ + t₁) (g (a2 * b1) 0)
    (by linarith) (val _ _ _ _ fun t ht => ⟨X t ht.1 ht.2, by
      rw [mul_zero]; exact Z _ (by linarith [ht.1])⟩)
  have q6 := piece t₀ t₁ t₂ h0 h01 h12 r hr f (t₂ + t₁) (2 * t₂) (g (a2 * b2) 0)
    (by linarith) (val _ _ _ _ fun t ht => ⟨Y t ht.1 ht.2, by
      rw [mul_zero]; exact Z _ (by linarith [ht.1])⟩)
  have tail : EqOn (fun t => Real.exp (-(r * t)) * f t) 0 (Ioi (2 * t₂)) := by
    intro t ht
    have ht' : 2 * t₂ < t := ht
    have : f t = 0 := by
      simp only [hf, p1, p2, Z t ht', Z (t₂ + t) (by linarith), zero_div, g00]
    simp [this]
  have i16 : IntervalIntegrable (fun t => Real.exp (-(r * t)) * f t) volume 0 (2 * t₂) :=
    ((((q1.1.trans q2.1).trans q3.1).trans q4.1).trans q5.1).trans q6.1
  have itail : IntegrableOn (fun t => Real.exp (-(r * t)) * f t) (Ioi (2 * t₂)) :=
    (integrableOn_zero).congr_fun tail.symm measurableSet_Ioi
  have split : J (S0 t₀ t₁ t₂) r t₂ g = ∫ t in (0:ℝ)..(2 * t₂), Real.exp (-(r * t)) * f t := by
    have h2 : (0:ℝ) ≤ 2 * t₂ := by linarith
    have i1 : IntegrableOn (fun t => Real.exp (-(r * t)) * f t) (Ioc 0 (2 * t₂)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le h2).1 i16
    rw [J, ← Ioc_union_Ioi_eq_Ioi h2,
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi i1 itail,
      setIntegral_congr_fun measurableSet_Ioi tail, intervalIntegral.integral_of_le h2]
    simp [hf]
  rw [split,
    ← intervalIntegral.integral_add_adjacent_intervals
      ((((q1.1.trans q2.1).trans q3.1).trans q4.1).trans q5.1) q6.1,
    ← intervalIntegral.integral_add_adjacent_intervals
      (((q1.1.trans q2.1).trans q3.1).trans q4.1) q5.1,
    ← intervalIntegral.integral_add_adjacent_intervals ((q1.1.trans q2.1).trans q3.1) q4.1,
    ← intervalIntegral.integral_add_adjacent_intervals (q1.1.trans q2.1) q3.1,
    ← intervalIntegral.integral_add_adjacent_intervals q1.1 q2.1,
    q1.2, q2.2, q3.2, q4.2, q5.2, q6.2]
  have e0 : Real.exp (-(r * 0)) = 1 := by simp
  have e4 : Real.exp (-(r * (t₂ + t₀))) = Real.exp (-(r * t₂)) * Real.exp (-(r * t₀)) := by
    rw [← Real.exp_add]; ring_nf
  have e5 : Real.exp (-(r * (t₂ + t₁))) = Real.exp (-(r * t₂)) * Real.exp (-(r * t₁)) := by
    rw [← Real.exp_add]; ring_nf
  have e6 : Real.exp (-(r * (2 * t₂))) = Real.exp (-(r * t₂)) * Real.exp (-(r * t₂)) := by
    rw [← Real.exp_add]; ring_nf
  rw [e0, e4, e5, e6]; ring
end

/-! ### The three sign checks and the refutation -/

set_option maxHeartbeats 4000000

def q₀ : ℝ := 1 - 1/10^10
def q₁ : ℝ := 1 - 1/10^5
def q₂ : ℝ := 1/1000

/-- The limit value of `r · φ(x)` as an explicit finite sum. -/
def Φ (x : ℝ) : ℝ :=
  let V (g : ℝ → ℝ → ℝ) : ℝ :=
    (1 - q₀) * g 1 1 + (q₀ - q₁) * g 1 b1 + (q₁ - q₂) * g a2 b2
      + q₂ * ((1 - q₀) * g a2 0 + (q₀ - q₁) * g (a2 * b1) 0 + (q₁ - q₂) * g (a2 * b2) 0)
  x * V (g1 x) - 13/2 * V (g2 x)

lemma Phi_a : 0 < Φ (1/400) := by
  norm_num [Φ, g1, g2, Einv1, Einv2, binom, q₀, q₁, q₂, a2, b1, b2,
    Finset.sum_range_succ, Nat.choose_succ_succ]

lemma Phi_b : Φ (1/90) < 0 := by
  norm_num [Φ, g1, g2, Einv1, Einv2, binom, q₀, q₁, q₂, a2, b1, b2,
    Finset.sum_range_succ, Nat.choose_succ_succ]

lemma Phi_c : 0 < Φ (1/20) := by
  norm_num [Φ, g1, g2, Einv1, Einv2, binom, q₀, q₁, q₂, a2, b1, b2,
    Finset.sum_range_succ, Nat.choose_succ_succ]

lemma cont_J (S : ℝ → ℝ) (hS : Continuous S) (anti : StrictAnti S) (pos : ∀ y, 0 < S y)
    (r Δ : ℝ) (hr : 0 < r) (hΔ : 0 ≤ Δ) (g : ℝ → ℝ → ℝ → ℝ)
    (hg : ContinuousOn (fun v : ℝ × ℝ × ℝ => g v.1 v.2.1 v.2.2) (Ioi 0 ×ˢ univ)) :
    ContinuousOn (fun x => J S r Δ (g x)) (Icc (1/400) (1/20)) := by
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (1/400:ℝ)) (b := 1/20)).prod
    ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod
      (isCompact_Icc (a := (0:ℝ)) (b := 1)))).exists_bound_of_continuousOn
    (hg.mono (prod_mono (fun x hx => lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/400) hx.1)
      (subset_univ _)))
  have ratio : ∀ x t : ℝ, 0 ≤ t → surv S x t ∈ Icc (0:ℝ) 1 := by
    intro x t ht
    refine ⟨(div_pos (pos _) (pos _)).le, ?_⟩
    rw [surv, div_le_one (pos _)]; exact anti.antitone (by linarith)
  have cs : ∀ x, Continuous (fun t => surv S x t) := fun x =>
    (hS.comp (continuous_const.add continuous_id)).div_const _
  unfold J
  refine continuousOn_of_dominated (bound := fun t => C * Real.exp (-r * t)) ?_ ?_ ?_ ?_
  · intro x hx
    have x0 : 0 < x := lt_of_lt_of_le (by norm_num) hx.1
    have : Continuous (fun t => g x (surv S 0 t) (surv S Δ t)) :=
      hg.comp_continuous (f := fun t => (x, surv S 0 t, surv S Δ t))
        (continuous_const.prodMk ((cs 0).prodMk (cs Δ))) (fun t => ⟨x0, mem_univ _⟩)
    exact (Continuous.mul (by fun_prop) this).aestronglyMeasurable
  · intro x hx
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm C, neg_mul]
    exact mul_le_mul_of_nonneg_left
      (hC (x, surv S 0 t, surv S Δ t) ⟨hx, ratio 0 t (le_of_lt ht), ratio Δ t (le_of_lt ht)⟩)
      (Real.exp_pos _).le
  · exact (exp_neg_integrableOn_Ioi 0 hr).const_mul C
  · refine Eventually.of_forall fun t => ?_
    refine continuousOn_const.mul ?_
    refine hg.comp (f := fun x => (x, surv S 0 t, surv S Δ t)) (by fun_prop) (fun x hx => ?_)
    exact ⟨lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/400) hx.1, mem_univ _⟩

lemma contOn_g1 : ContinuousOn (fun v : ℝ × ℝ × ℝ => g1 v.1 v.2.1 v.2.2) (Ioi 0 ×ˢ univ) := by
  have a : Continuous (fun v : ℝ × ℝ × ℝ => v.2.1 * (10 * v.1 * v.2.1 + v.2.2)) := by fun_prop
  have b : ContinuousOn (fun v : ℝ × ℝ × ℝ => ∑ k ∈ Finset.range (10 - 1 + 1),
      ∑ l ∈ Finset.range (1 + 1), binom (10 - 1) k v.2.1 * binom 1 l v.2.2 / (v.1 * ((k:ℝ) + 1) + 1 * (l:ℝ)))
      (Ioi 0 ×ˢ univ) := by
    refine continuousOn_finsetSum _ fun k _ => continuousOn_finsetSum _ fun l _ => ?_
    have c : Continuous (fun v : ℝ × ℝ × ℝ => binom (10 - 1) k v.2.1 * binom 1 l v.2.2) := by
      unfold binom; fun_prop
    have d : Continuous (fun v : ℝ × ℝ × ℝ => v.1 * ((k:ℝ) + 1) + 1 * (l:ℝ)) := by fun_prop
    refine c.continuousOn.div d.continuousOn fun v hv => ?_
    have : 0 < v.1 := hv.1
    positivity
  exact a.continuousOn.mul b

lemma contOn_g2 : ContinuousOn (fun v : ℝ × ℝ × ℝ => g2 v.1 v.2.1 v.2.2) (Ioi 0 ×ˢ univ) := by
  have a : Continuous (fun v : ℝ × ℝ × ℝ => v.2.2 * (10 * v.1 * v.2.1 + v.2.2)) := by fun_prop
  have b : ContinuousOn (fun v : ℝ × ℝ × ℝ => ∑ k ∈ Finset.range (10 + 1),
      ∑ l ∈ Finset.range (1 - 1 + 1), binom 10 k v.2.1 * binom (1 - 1) l v.2.2 / (v.1 * (k:ℝ) + 1 * ((l:ℝ) + 1)))
      (Ioi 0 ×ˢ univ) := by
    refine continuousOn_finsetSum _ fun k _ => continuousOn_finsetSum _ fun l _ => ?_
    have c : Continuous (fun v : ℝ × ℝ × ℝ => binom 10 k v.2.1 * binom (1 - 1) l v.2.2) := by
      unfold binom; fun_prop
    have d : Continuous (fun v : ℝ × ℝ × ℝ => v.1 * (k:ℝ) + 1 * ((l:ℝ) + 1)) := by fun_prop
    refine c.continuousOn.div d.continuousOn fun v hv => ?_
    have : 0 < v.1 := hv.1
    positivity
  exact a.continuousOn.mul b

/-- The equalities are not vacuous: the budget constraint holds and the payoff is positive. -/
lemma genuine (S : ℝ → ℝ) (hS : Continuous S) (anti : StrictAnti S) (pos : ∀ y, 0 < S y)
    (zero : S 0 = 1) (r Δ x : ℝ) (hr : 0 < r) (hΔ : 0 ≤ Δ) (hx : 0 < x)
    (heq : (pool S r Δ).Equitable (x / (13/2)) 1) :
    (∫ t in Ioi (0:ℝ), Real.exp (-(r * t)) * (pool S r Δ).d (x / (13/2)) 1 t = 1) ∧
      0 < (pool S r Δ).F1 (x / (13/2)) 1 := by
  have cs : ∀ a, Continuous (fun t => surv S a t) := fun a =>
    (hS.comp (continuous_const.add continuous_id)).div_const _
  have ps : ∀ a t, 0 < surv S a t := fun a t => div_pos (pos _) (pos _)
  have le1 : ∀ a t : ℝ, 0 < t → surv S a t < 1 := by
    intro a t ht
    rw [surv, div_lt_one (pos _)]; exact anti (by linarith)
  have posint : ∀ (f : ℝ → ℝ) (C : ℝ), Continuous f → (∀ t, 0 < t → 0 < f t ∧ f t ≤ C) →
      IntegrableOn (fun t => Real.exp (-(r * t)) * f t) (Ioi 0) ∧
      0 < ∫ t in Ioi (0:ℝ), Real.exp (-(r * t)) * f t := by
    intro f C hf h
    have i : IntegrableOn (fun t => Real.exp (-(r * t)) * f t) (Ioi 0) := by
      refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 hr).const_mul C)
        (Continuous.mul (by fun_prop) hf).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.norm_of_nonneg (h t ht).1.le, mul_comm C, neg_mul]
      exact mul_le_mul_of_nonneg_left (h t ht).2 (Real.exp_pos _).le
    refine ⟨i, (setIntegral_pos_iff_support_of_nonneg_ae ?_ i).2 ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg (Real.exp_pos _).le (h t ht).1.le
    · have : Ioi (0:ℝ) ⊆ Function.support (fun t => Real.exp (-(r * t)) * f t) ∩ Ioi 0 :=
        fun t ht => ⟨(mul_pos (Real.exp_pos _) (h t ht).1).ne', ht⟩
      exact lt_of_lt_of_le (by simp) (measure_mono this)
  set D : ℝ → ℝ := fun t => 10 * x * surv S 0 t + surv S Δ t with hD
  have hD' : ∀ t, (pool S r Δ).D (x / (13/2)) 1 t = D t := by
    intro t; simp only [Pool.D, pool, hD]; push_cast; ring
  have cD : Continuous D := ((cs 0).const_mul _).add (cs Δ)
  have bD : ∀ t, 0 < t → 0 < D t ∧ D t ≤ 10 * x + 1 := by
    intro t ht
    have a := ps 0 t; have b := ps Δ t; have c := le1 0 t ht; have d := le1 Δ t ht
    simp only [hD]
    exact ⟨by positivity, by nlinarith⟩
  obtain ⟨-, Zpos⟩ := posint D _ cD bD
  set Z := ∫ s in Ioi (0:ℝ), Real.exp (-(r * s)) * D s with hZ
  have hd : ∀ t, (pool S r Δ).d (x / (13/2)) 1 t = D t / Z := by
    intro t
    rw [Pool.d, hD', hZ]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun s => by
      show Real.exp (-(r * s)) * _ = _
      rw [hD'])
  refine ⟨?_, ?_⟩
  · simp only [hd, ← mul_div_assoc]
    rw [integral_div, ← hZ, div_self Zpos.ne']
  · rw [heq]
    set f : ℝ → ℝ := fun t => g2 x (surv S 0 t) (surv S Δ t) with hf
    have cf : Continuous f :=
      contOn_g2.comp_continuous (f := fun t => (x, surv S 0 t, surv S Δ t))
        (continuous_const.prodMk ((cs 0).prodMk (cs Δ))) (fun t => ⟨hx, mem_univ _⟩)
    obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod
      (isCompact_Icc (a := (0:ℝ)) (b := 1))).exists_bound_of_continuousOn
      (f := fun v : ℝ × ℝ => g2 x v.1 v.2)
      (by unfold g2 Einv2 binom; exact (by fun_prop : Continuous _).continuousOn)
    have bf : ∀ t, 0 < t → 0 < f t ∧ f t ≤ C := by
      intro t ht
      refine ⟨?_, (le_abs_self _).trans (hC (_, _)
        ⟨⟨(ps 0 t).le, (le1 0 t ht).le⟩, ⟨(ps Δ t).le, (le1 Δ t ht).le⟩⟩)⟩
      have a := ps 0 t; have b := ps Δ t; have c := le1 0 t ht
      have c' : 0 < 1 - surv S 0 t := by linarith
      have d' : 0 < 1 - surv S Δ t := by have := le1 Δ t ht; linarith
      have E : 0 < Einv2 10 1 x 1 (surv S 0 t) (surv S Δ t) := by
        unfold Einv2
        refine Finset.sum_pos' (fun k _ => Finset.sum_nonneg fun l _ => ?_)
          ⟨0, by simp, ?_⟩
        · unfold binom; positivity
        · simp only [Nat.sub_self, zero_add, Finset.sum_range_one, binom,
            Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.sub_zero, mul_one, one_mul,
            Nat.cast_zero, mul_zero]
          positivity
      simp only [hf, g2]
      positivity
    obtain ⟨-, Jpos⟩ := posint f C cf bf
    have F2 : (pool S r Δ).F2 (x / (13/2)) 1
        = ((pool S r Δ).w / Z) * ∫ t in Ioi (0:ℝ), Real.exp (-(r * t)) * f t := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      have u1 : x / (13/2) * (pool S r Δ).w₁ = x := by simp only [pool]; ring
      have u2 : (1:ℝ) * (pool S r Δ).w₂ = 1 := by simp [pool]
      simp only [hd, u1, u2]
      simp only [pool, hf, g2, hD]
      ring
    have W : 0 < (pool S r Δ).w := by norm_num [Pool.w, pool]
    rw [F2]
    exact mul_pos (div_pos W Zpos) Jpos

/-- **Conjecture 7 (uniqueness) is false**, for every interest rate `r > 0`: there is a continuous,
strictly decreasing, positive survival function `S` with `S 0 = 1` and `S → 0`, and an age `Δ`, such
that the natural tontine with cohorts of ages `0` and `Δ`, sizes `10` and `1`, investments `13/2` and
`1`, has two positive equitable price vectors which are not multiples of each other. -/
theorem conjecture7_uniqueness_false (r : ℝ) (hr : 0 < r) :
    ∃ (S : ℝ → ℝ) (Δ : ℝ),
      Continuous S ∧ StrictAnti S ∧ S 0 = 1 ∧ (∀ y, 0 < S y) ∧ Tendsto S atTop (𝓝 0) ∧ 0 < Δ ∧
      ∃ π₁ π₂ ρ₁ ρ₂ : ℝ, 0 < π₁ ∧ 0 < π₂ ∧ 0 < ρ₁ ∧ 0 < ρ₂ ∧
        (pool S r Δ).Equitable π₁ π₂ ∧ (pool S r Δ).Equitable ρ₁ ρ₂ ∧
        (∫ t in Ioi (0:ℝ), Real.exp (-(r * t)) * (pool S r Δ).d π₁ π₂ t = 1) ∧
        (∫ t in Ioi (0:ℝ), Real.exp (-(r * t)) * (pool S r Δ).d ρ₁ ρ₂ t = 1) ∧
        0 < (pool S r Δ).F1 π₁ π₂ ∧ 0 < (pool S r Δ).F1 ρ₁ ρ₂ ∧
        ¬ ∃ c : ℝ, ρ₁ = c * π₁ ∧ ρ₂ = c * π₂ := by
  set t₀ := -Real.log q₀ / r with ht0
  set t₁ := -Real.log q₁ / r with ht1
  set t₂ := -Real.log q₂ / r with ht2
  have hq0 : 0 < q₀ := by norm_num [q₀]
  have hq1 : 0 < q₁ := by norm_num [q₁]
  have hq2 : 0 < q₂ := by norm_num [q₂]
  have h0 : 0 < t₀ := div_pos (neg_pos.2 (Real.log_neg hq0 (by norm_num [q₀]))) hr
  have h01 : t₀ < t₁ :=
    div_lt_div_of_pos_right (neg_lt_neg (Real.log_lt_log hq1 (by norm_num [q₀, q₁]))) hr
  have h12 : t₁ < t₂ :=
    div_lt_div_of_pos_right (neg_lt_neg (Real.log_lt_log hq2 (by norm_num [q₁, q₂]))) hr
  have E : ∀ q : ℝ, 0 < q → Real.exp (-(r * (-Real.log q / r))) = q := by
    intro q hq
    rw [mul_div_cancel₀ _ hr.ne', neg_neg, Real.exp_log hq]
  have E0 : Real.exp (-(r * t₀)) = q₀ := E _ hq0
  have E1 : Real.exp (-(r * t₁)) = q₁ := E _ hq1
  have E2 : Real.exp (-(r * t₂)) = q₂ := E _ hq2
  have lim : ∀ x, Tendsto (fun m => phi (Sm t₀ t₁ t₂ m) r t₂ x) atTop (𝓝 (Φ x / r)) := by
    intro x
    have a := J_lim t₀ t₁ t₂ h0 h01 h12 r hr (g1 x) (cont_g1 x)
    have b := J_lim t₀ t₁ t₂ h0 h01 h12 r hr (g2 x) (cont_g2 x)
    have := (a.const_mul x).sub (b.const_mul (13/2))
    have e : x * J (S0 t₀ t₁ t₂) r t₂ (g1 x) - 13/2 * J (S0 t₀ t₁ t₂) r t₂ (g2 x) = Φ x / r := by
      rw [J_S0 t₀ t₁ t₂ h0 h01 h12 r hr _ (by simp [g1]),
        J_S0 t₀ t₁ t₂ h0 h01 h12 r hr _ (by simp [g2]), E0, E1, E2]
      unfold Φ
      ring
    rw [e] at this
    exact this
  have pa : 0 < Φ (1/400) / r := div_pos Phi_a hr
  have pb : Φ (1/90) / r < 0 := div_neg_of_neg_of_pos Phi_b hr
  have pc : 0 < Φ (1/20) / r := div_pos Phi_c hr
  obtain ⟨m, ma, mb, mc, hm⟩ := ((lim (1/400)).eventually_const_lt pa |>.and
    (((lim (1/90)).eventually_lt_const pb).and
      (((lim (1/20)).eventually_const_lt pc).and (eventually_gt_atTop 0)))).exists
  obtain ⟨cS, aS, zS, pS, tS⟩ := Sm_survival t₀ t₁ t₂ m hm
  set S := Sm t₀ t₁ t₂ m with hS
  have hΔ : 0 < t₂ := by linarith
  have cphi : ContinuousOn (fun x => phi S r t₂ x) (Icc (1/400) (1/20)) := by
    have a := cont_J S cS aS pS r t₂ hr hΔ.le g1 contOn_g1
    have b := cont_J S cS aS pS r t₂ hr hΔ.le g2 contOn_g2
    exact (continuousOn_id.mul a).sub (continuousOn_const.mul b)
  obtain ⟨x, hx, ex⟩ := intermediate_value_Ioo' (by norm_num : (1/400:ℝ) ≤ 1/90)
    (cphi.mono (Icc_subset_Icc le_rfl (by norm_num))) ⟨mb, ma⟩
  obtain ⟨y, hy, ey⟩ := intermediate_value_Ioo (by norm_num : (1/90:ℝ) ≤ 1/20)
    (cphi.mono (Icc_subset_Icc (by norm_num) le_rfl)) ⟨mb, mc⟩
  have x0 : 0 < x := lt_trans (by norm_num) hx.1
  have y0 : 0 < y := lt_trans (by norm_num) hy.1
  refine ⟨S, t₂, cS, aS, zS, pS, tS, hΔ, x / (13/2), 1, y / (13/2), 1,
    by positivity, one_pos, by positivity, one_pos,
    equitable_of_phi S r t₂ x ex, equitable_of_phi S r t₂ y ey,
    (genuine S cS aS pS zS r t₂ x hr hΔ.le x0 (equitable_of_phi S r t₂ x ex)).1,
    (genuine S cS aS pS zS r t₂ y hr hΔ.le y0 (equitable_of_phi S r t₂ y ey)).1,
    (genuine S cS aS pS zS r t₂ x hr hΔ.le x0 (equitable_of_phi S r t₂ x ex)).2,
    (genuine S cS aS pS zS r t₂ y hr hΔ.le y0 (equitable_of_phi S r t₂ y ey)).2, ?_⟩
  rintro ⟨c, c1, c2⟩
  have : c = 1 := by linarith
  rw [this, one_mul] at c1
  have : y = x := by linarith
  linarith [hx.2, hy.1]

end Tontine

#print axioms Tontine.conjecture7_uniqueness_false
