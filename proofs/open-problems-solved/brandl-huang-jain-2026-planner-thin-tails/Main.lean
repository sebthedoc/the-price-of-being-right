/-
Brandl, Huang, Jain, "On the Inefficiency of Social Learning", arXiv:2602.08812v2,
conjecture of p. 17: Theorem 1 holds for every signal distribution whose two tails
are at most linear.  `G` is the unconditional law of the private belief `q`;
the conditional laws are dF_h = 2x dG and dF_l = 2(1-x) dG.
-/
import Mathlib

open MeasureTheory Set Filter
open scoped ENNReal Topology

set_option maxHeartbeats 1000000

noncomputable section

/-- Assumptions on the private-belief law. -/
structure Signal (G : Measure ℝ) (C : ℝ) : Prop where
  prob : IsProbabilityMeasure G
  interior : ∀ᵐ x ∂G, x ∈ Ioo (0:ℝ) 1
  mean : ∫ x, x ∂G = 1/2
  lowerTail : ∀ x, 0 ≤ x → G.real (Iic x) ≤ C * x
  upperTail : ∀ x, 0 ≤ x → G.real (Ici (1 - x)) ≤ C * x
  belowHalf : G (Iio (1/2)) ≠ 0
  aboveHalf : G (Ici (1/2)) ≠ 0

/-- F_h(c) = P[q < c | state h]. -/
def Fh (G : Measure ℝ) (c : ℝ) : ℝ := 2 * ∫ x in Iio c, x ∂G
/-- F_l(c) = P[q < c | state l]. -/
def Fl (G : Measure ℝ) (c : ℝ) : ℝ := 2 * ∫ x in Iio c, (1 - x) ∂G

/-- Private-belief cutoff, equation (3) of the paper. -/
def cutoff (ν τ : ℝ) : ℝ := (1-ν)*(1-τ) / (ν*(1+τ) + (1-ν)*(1-τ))

namespace Signal
variable {G : Measure ℝ} {C : ℝ}

lemma int_x (S : Signal G C) : Integrable (fun x : ℝ => x) G := by
  have := S.prob
  refine Integrable.of_bound (by fun_prop) 1 ?_
  filter_upwards [S.interior] with x hx
  rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hx.1, hx.2]

lemma int_y (S : Signal G C) : Integrable (fun x : ℝ => 1 - x) G := by
  have := S.prob
  exact (integrable_const 1).sub S.int_x

lemma one_sub_Fh (S : Signal G C) (c : ℝ) : 1 - Fh G c = 2 * ∫ x in Ici c, x ∂G := by
  have h := integral_add_compl (measurableSet_Iio (a := c)) S.int_x
  rw [compl_Iio, S.mean] at h
  unfold Fh; linarith

lemma one_sub_Fl (S : Signal G C) (c : ℝ) : 1 - Fl G c = 2 * ∫ x in Ici c, (1-x) ∂G := by
  have := S.prob
  have h := integral_add_compl (measurableSet_Iio (a := c)) S.int_y
  have e : ∫ x, (1-x) ∂G = 1/2 := by
    rw [integral_sub (integrable_const 1) S.int_x, S.mean]; norm_num
  rw [compl_Iio, e] at h
  unfold Fl; linarith

lemma nonneg_on (S : Signal G C) (s : Set ℝ) : 0 ≤ ∫ x in s, x ∂G ∧ 0 ≤ ∫ x in s, (1-x) ∂G := by
  constructor <;>
  · refine integral_nonneg_of_ae (ae_restrict_of_ae ?_)
    filter_upwards [S.interior] with x hx
    simp only [Pi.zero_apply]; linarith [hx.1, hx.2]

lemma Fh_nonneg (S : Signal G C) (c : ℝ) : 0 ≤ Fh G c := by
  unfold Fh; linarith [(S.nonneg_on (Iio c)).1]
lemma Fl_le_one (S : Signal G C) (c : ℝ) : Fl G c ≤ 1 := by
  linarith [S.one_sub_Fl c, (S.nonneg_on (Ici c)).2]

lemma Fh_le_Fl (S : Signal G C) (c : ℝ) : Fh G c ≤ Fl G c := by
  rcases le_or_gt c (1/2) with h | h
  · have : ∫ x in Iio c, x ∂G ≤ ∫ x in Iio c, (1-x) ∂G := by
      refine setIntegral_mono_on S.int_x.integrableOn S.int_y.integrableOn measurableSet_Iio ?_
      intro x hx; have : x < c := hx; linarith
    unfold Fh Fl; linarith
  · have : ∫ x in Ici c, (1-x) ∂G ≤ ∫ x in Ici c, x ∂G := by
      refine setIntegral_mono_on S.int_y.integrableOn S.int_x.integrableOn measurableSet_Ici ?_
      intro x hx; have : c ≤ x := hx; linarith
    linarith [S.one_sub_Fh c, S.one_sub_Fl c]

lemma Fl_le_mass (S : Signal G C) (c : ℝ) : Fl G c ≤ 2 * G.real (Iio c) := by
  have := S.prob
  have : ∫ x in Iio c, (1-x) ∂G ≤ ∫ _ in Iio c, (1:ℝ) ∂G := by
    refine integral_mono_ae S.int_y.integrableOn (integrable_const 1) (ae_restrict_of_ae ?_)
    filter_upwards [S.interior] with x hx
    linarith [hx.1]
  rw [setIntegral_const] at this
  unfold Fl; simp at this ⊢; linarith

lemma Fh_compl_le_mass (S : Signal G C) (c : ℝ) : 1 - Fh G c ≤ 2 * G.real (Ici c) := by
  have := S.prob
  have : ∫ x in Ici c, x ∂G ≤ ∫ _ in Ici c, (1:ℝ) ∂G := by
    refine integral_mono_ae S.int_x.integrableOn (integrable_const 1) (ae_restrict_of_ae ?_)
    filter_upwards [S.interior] with x hx
    linarith [hx.2]
  rw [setIntegral_const] at this
  rw [S.one_sub_Fh]; simp at this ⊢; linarith

/-- The one place where the tail bound matters: a set of mass `m` carries at least
order `m^2` of the unlikely state. -/
lemma mass_sq (S : Signal G C) (hC : 0 < C) (A T : Set ℝ) (f : ℝ → ℝ)
    (hA : MeasurableSet A) (hT : MeasurableSet T) (hf : Integrable f G)
    (hf0 : ∀ᵐ x ∂G, 0 ≤ f x)
    (hTm : G.real T ≤ G.real A / 2)
    (hlow : ∀ x ∈ A \ T, G.real A / (2*C) ≤ f x) :
    (G.real A)^2 ≤ 4 * C * ∫ x in A, f x ∂G := by
  have := S.prob
  set m := G.real A with hm
  have hm0 : 0 ≤ m := measureReal_nonneg
  have h1 : ∫ x in A \ T, f x ∂G ≤ ∫ x in A, f x ∂G :=
    setIntegral_mono_set hf.integrableOn (ae_restrict_of_ae hf0)
      (Eventually.of_forall (show A \ T ⊆ A from fun _ h => h.1))
  have h2 : ∫ _ in A \ T, m / (2*C) ∂G ≤ ∫ x in A \ T, f x ∂G :=
    setIntegral_mono_on (integrable_const _) hf.integrableOn (hA.diff hT) hlow
  rw [setIntegral_const, smul_eq_mul] at h2
  have h3 : m / 2 ≤ G.real (A \ T) := by
    have := le_measureReal_sdiff (μ := G) (s₁ := A) (s₂ := T)
    linarith
  have h4 : m/2 * (m/(2*C)) ≤ G.real (A \ T) * (m/(2*C)) :=
    mul_le_mul_of_nonneg_right h3 (by positivity)
  have h5 : m/2 * (m/(2*C)) ≤ ∫ x in A, f x ∂G := le_trans h4 (le_trans h2 h1)
  have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 4*C by linarith)
  have e : 4*C*(m/2 * (m/(2*C))) = m^2 := by field_simp; ring
  linarith

lemma Fl_sq (S : Signal G C) (hC : 0 < C) (c : ℝ) : (Fl G c)^2 ≤ 8*C * Fh G c := by
  have := S.prob
  have hm0 : 0 ≤ G.real (Iio c) := measureReal_nonneg
  have h := S.mass_sq hC (Iio c) (Iic (G.real (Iio c) / (2*C))) (fun x => x)
    measurableSet_Iio measurableSet_Iic S.int_x
    (by filter_upwards [S.interior] with x hx; exact hx.1.le)
    (by
      refine le_trans (S.lowerTail _ (by positivity)) (le_of_eq ?_)
      field_simp)
    (by
      intro x hx
      have := hx.2
      simp only [mem_Iic, not_le] at this
      exact this.le)
  have hb := S.Fl_le_mass c
  have hb0 : 0 ≤ Fl G c := le_trans (S.Fh_nonneg c) (S.Fh_le_Fl c)
  have := pow_le_pow_left₀ hb0 hb 2
  unfold Fh at *; nlinarith [this, h]

lemma Fh_compl_sq (S : Signal G C) (hC : 0 < C) (c : ℝ) :
    (1 - Fh G c)^2 ≤ 8*C * (1 - Fl G c) := by
  have := S.prob
  have hm0 : 0 ≤ G.real (Ici c) := measureReal_nonneg
  have h := S.mass_sq hC (Ici c) (Ici (1 - G.real (Ici c) / (2*C))) (fun x => 1 - x)
    measurableSet_Ici measurableSet_Ici S.int_y
    (by filter_upwards [S.interior] with x hx; linarith [hx.2])
    (by
      refine le_trans (S.upperTail _ (by positivity)) (le_of_eq ?_)
      field_simp)
    (by
      intro x hx
      have := hx.2
      simp only [mem_Ici, not_le] at this
      linarith)
  have hb := S.Fh_compl_le_mass c
  have hb0 : 0 ≤ 1 - Fh G c := by linarith [S.Fh_le_Fl c, S.Fl_le_one c]
  have := pow_le_pow_left₀ hb0 hb 2
  rw [S.one_sub_Fl c]; nlinarith [this, h]

end Signal

lemma mul_log_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : x * Real.log (y/x) ≤ y := by
  rcases hx.eq_or_lt with h | h
  · subst h; simp; exact hxy
  · have hy : 0 < y := lt_of_lt_of_le h hxy
    have := Real.log_le_sub_one_of_pos (div_pos hy h)
    have := mul_le_mul_of_nonneg_left this h.le
    have e : x * (y/x - 1) = y - x := by field_simp
    linarith

lemma big_mul_log_le {x y K : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hK : 0 < K) (h : y^2 ≤ K*x) :
    y * Real.log (y/x) ≤ K := by
  rcases hx.eq_or_lt with h0 | h0
  · subst h0
    have : y = 0 := by nlinarith
    subst this; simp; exact hK.le
  · have hy : 0 < y := lt_of_lt_of_le h0 hxy
    have h1 : y/x ≤ K/y := by
      rw [div_le_div_iff₀ h0 hy]; nlinarith
    have h2 : Real.log (y/x) ≤ K/y :=
      le_trans (Real.log_le_log (div_pos hy h0) h1)
        (by linarith [Real.log_le_sub_one_of_pos (div_pos hK hy)])
    have := mul_le_mul_of_nonneg_left h2 hy.le
    have e : y * (K/y) = K := by field_simp
    linarith

/-- Log-likelihood jumps after a low and a high action. -/
def Ul (G : Measure ℝ) (c : ℝ) : ℝ := Real.log (Fh G c / Fl G c)
def Uh (G : Measure ℝ) (c : ℝ) : ℝ := Real.log ((1 - Fh G c) / (1 - Fl G c))

/-- Expected absolute update of the planner, given social belief `ν` and cutoff `c`. -/
def V (G : Measure ℝ) (ν c : ℝ) : ℝ :=
  (ν * Fh G c + (1-ν) * Fl G c) * |Ul G c|
  + (ν * (1 - Fh G c) + (1-ν) * (1 - Fl G c)) * |Uh G c|

/-- Replacement for Lemmas 3, 4 and 2 of the paper. -/
theorem update_bound {G : Measure ℝ} {C : ℝ} (S : Signal G C) (hC : 1 ≤ C) {R : ℝ} (hR : 1 ≤ R) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ν c : ℝ, 0 < ν → ν < 1 → 0 < c → c < 1 →
      c * ν ≤ R * (1-ν) → (1-c) * (1-ν) ≤ R * ν → V G ν c ≤ M * min ν (1-ν) := by
  have hC0 : 0 < C := by linarith
  set δ := 1/(8*C*R) with hδ
  have hCR : 1 ≤ C*R := one_le_mul_of_one_le_of_one_le hC hR
  have hδ0 : 0 < δ := by positivity
  have hδ8 : δ ≤ 1/8 := by
    rw [hδ]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hRδ : 2*R*δ = 1/(4*C) := by rw [hδ]; field_simp; ring
  set M := max (12*C*R + 8*C) ((2+16*C)/δ) with hM
  have hM0 : 0 ≤ M := le_trans (by positivity) (le_max_left _ _)
  refine ⟨M, hM0, ?_⟩
  intro ν c hν0 hν1 hc0 hc1 h1 h2
  set a := Fh G c with ha
  set b := Fl G c with hb
  have ha0 : 0 ≤ a := S.Fh_nonneg c
  have hab : a ≤ b := S.Fh_le_Fl c
  have hb1 : b ≤ 1 := S.Fl_le_one c
  have hsq : b^2 ≤ 8*C*a := S.Fl_sq hC0 c
  have hsq' : (1-a)^2 ≤ 8*C*(1-b) := S.Fh_compl_sq hC0 c
  have hUl : |Ul G c| = Real.log (b/a) := by
    have e : Ul G c = -Real.log (b/a) := by
      rw [← Real.log_inv, inv_div]; rfl
    have : 0 ≤ Real.log (b/a) := by
      rcases ha0.eq_or_lt with h | h
      · rw [← h]; simp
      · exact Real.log_nonneg ((one_le_div h).2 hab)
    rw [e, abs_neg, abs_of_nonneg this]
  have hUh : |Uh G c| = Real.log ((1-a)/(1-b)) := by
    have : 0 ≤ Real.log ((1-a)/(1-b)) := by
      rcases (show 0 ≤ 1-b by linarith).eq_or_lt with h | h
      · rw [← h]; simp
      · exact Real.log_nonneg ((one_le_div h).2 (by linarith))
    exact abs_of_nonneg this
  have hl0 : 0 ≤ Real.log (b/a) := hUl ▸ abs_nonneg _
  have hh0 : 0 ≤ Real.log ((1-a)/(1-b)) := hUh ▸ abs_nonneg _
  have e : V G ν c = (ν*a + (1-ν)*b) * Real.log (b/a)
      + (ν*(1-a) + (1-ν)*(1-b)) * Real.log ((1-a)/(1-b)) := by
    unfold V; rw [hUl, hUh]
  have A1 : a * Real.log (b/a) ≤ b := mul_log_le ha0 hab
  have A2 : b * Real.log (b/a) ≤ 8*C := big_mul_log_le ha0 hab (by positivity) hsq
  have B1 : (1-b) * Real.log ((1-a)/(1-b)) ≤ 1-a := mul_log_le (by linarith) (by linarith)
  have B2 : (1-a) * Real.log ((1-a)/(1-b)) ≤ 8*C :=
    big_mul_log_le (by linarith) (by linarith) (by positivity) hsq'
  have hν' : 0 ≤ 1-ν := by linarith
  have P1 := mul_le_mul_of_nonneg_left A1 hν0.le
  have P2 := mul_le_mul_of_nonneg_left A2 hν'
  have P3 := mul_le_mul_of_nonneg_left B1 hν'
  have P4 := mul_le_mul_of_nonneg_left B2 hν0.le
  by_cases hhi : 1 - ν ≤ δ
  · have hmin : min ν (1-ν) = 1-ν := min_eq_right (by linarith)
    have hc2 : c ≤ 2*R*(1-ν) := by
      have : c * (1/2) ≤ c * ν := mul_le_mul_of_nonneg_left (by linarith) hc0.le
      linarith
    have hc4 : c ≤ 1/(4*C) := by
      rw [← hRδ]; exact le_trans hc2 (mul_le_mul_of_nonneg_left hhi (by positivity))
    have hbC : b ≤ 2*C*c := by
      have h3 := S.Fl_le_mass c
      have h4 : G.real (Iio c) ≤ G.real (Iic c) := by
        have := S.prob; exact measureReal_mono Iio_subset_Iic_self
      have h5 := S.lowerTail c hc0.le
      linarith
    have hb2 : b ≤ 1/2 := by
      have : 2*C*c ≤ 2*C*(1/(4*C)) := mul_le_mul_of_nonneg_left hc4 (by positivity)
      have e' : 2*C*(1/(4*C)) = 1/2 := by field_simp; ring
      linarith
    have hUh2 : Real.log ((1-a)/(1-b)) ≤ 2*b := by
      have h1b : 0 < 1-b := by linarith
      refine le_trans (Real.log_le_sub_one_of_pos (div_pos (by linarith) h1b)) ?_
      rw [sub_le_iff_le_add, div_le_iff₀ h1b]
      have : b * b ≤ b * (1/2) := mul_le_mul_of_nonneg_left hb2 (by linarith)
      nlinarith
    have hp : ν*(1-a) + (1-ν)*(1-b) ≤ 1 := by
      have := mul_nonneg hν0.le ha0
      have := mul_nonneg hν' (show 0 ≤ b by linarith)
      linarith
    have Q : (ν*(1-a) + (1-ν)*(1-b)) * Real.log ((1-a)/(1-b)) ≤ 2*b :=
      le_trans (mul_le_of_le_one_left hh0 hp) hUh2
    have hνb : ν * b ≤ b := mul_le_of_le_one_left (by linarith) hν1.le
    have : V G ν c ≤ (12*C*R + 8*C) * (1-ν) := by
      have h6 : 6*C*c ≤ 6*C*(2*R*(1-ν)) := mul_le_mul_of_nonneg_left hc2 (by positivity)
      rw [e]; nlinarith
    rw [hmin]
    exact le_trans this (mul_le_mul_of_nonneg_right (le_max_left _ _) hν')
  by_cases hlo : ν ≤ δ
  · have hmin : min ν (1-ν) = ν := min_eq_left (by linarith)
    have hc2 : 1-c ≤ 2*R*ν := by
      have : (1-c) * (1/2) ≤ (1-c) * (1-ν) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
    have hc4 : 1-c ≤ 1/(4*C) := by
      rw [← hRδ]; exact le_trans hc2 (mul_le_mul_of_nonneg_left hlo (by positivity))
    have haC : 1-a ≤ 2*C*(1-c) := by
      have h3 := S.Fh_compl_le_mass c
      have h5 := S.upperTail (1-c) (by linarith)
      rw [sub_sub_cancel] at h5
      linarith
    have ha2 : 1-a ≤ 1/2 := by
      have : 2*C*(1-c) ≤ 2*C*(1/(4*C)) := mul_le_mul_of_nonneg_left hc4 (by positivity)
      have e' : 2*C*(1/(4*C)) = 1/2 := by field_simp; ring
      linarith
    have hUl2 : Real.log (b/a) ≤ 2*(1-a) := by
      have h1a : 0 < a := by linarith
      refine le_trans (Real.log_le_sub_one_of_pos (div_pos (by linarith) h1a)) ?_
      rw [sub_le_iff_le_add, div_le_iff₀ h1a]
      have : (1-a) * (1/2) ≥ (1-a) * (1-a) := mul_le_mul_of_nonneg_left ha2 (by linarith)
      nlinarith
    have hp : ν*a + (1-ν)*b ≤ 1 := by
      have := mul_le_mul_of_nonneg_left (show a ≤ 1 by linarith) hν0.le
      have := mul_le_mul_of_nonneg_left hb1 hν'
      linarith
    have Q : (ν*a + (1-ν)*b) * Real.log (b/a) ≤ 2*(1-a) :=
      le_trans (mul_le_of_le_one_left hl0 hp) hUl2
    have hνa : (1-ν) * (1-a) ≤ 1-a := mul_le_of_le_one_left (by linarith) (by linarith)
    have : V G ν c ≤ (12*C*R + 8*C) * ν := by
      have h6 : 6*C*(1-c) ≤ 6*C*(2*R*ν) := mul_le_mul_of_nonneg_left hc2 (by positivity)
      rw [e]; nlinarith
    rw [hmin]
    exact le_trans this (mul_le_mul_of_nonneg_right (le_max_left _ _) hν0.le)
  · have hmin : δ ≤ min ν (1-ν) := le_min (by linarith) (by linarith)
    have : V G ν c ≤ 2+16*C := by
      have : ν * b ≤ 1 := mul_le_one₀ hν1.le (by linarith) hb1
      have : (1-ν) * (1-a) ≤ 1 := mul_le_one₀ (by linarith) (by linarith) (by linarith)
      rw [e]; nlinarith
    calc V G ν c ≤ 2+16*C := this
      _ = (2+16*C)/δ * δ := by field_simp
      _ ≤ M * min ν (1-ν) := mul_le_mul (le_max_right _ _) hmin hδ0.le hM0

/-- Replacement-free version of Lemma 1: a private signal cuts the mistake
probability by at most a constant factor. -/
lemma mistake_bound {G : Measure ℝ} {C : ℝ} (S : Signal G C) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ν c : ℝ, 0 < ν → ν < 1 →
      ε * min ν (1-ν) ≤ ν * Fh G c + (1-ν) * (1 - Fl G c) := by
  have := S.prob
  have pos : ∀ (s : Set ℝ) (f : ℝ → ℝ), Integrable f G → (∀ᵐ x ∂G, 0 < f x) → G s ≠ 0 →
      0 < ∫ x in s, f x ∂G := by
    intro s f hf h0 hs
    rw [integral_pos_iff_support_of_nonneg_ae _ hf.integrableOn]
    · have : G.restrict s (Function.support f) = G.restrict s univ := by
        refine measure_congr (ae_eq_univ.2 ?_)
        have : ∀ᵐ x ∂G.restrict s, x ∈ Function.support f := by
          refine ae_restrict_of_ae ?_
          filter_upwards [h0] with x hx using hx.ne'
        exact this
      rw [this, Measure.restrict_apply_univ]
      exact pos_iff_ne_zero.2 hs
    · refine ae_restrict_of_ae ?_
      filter_upwards [h0] with x hx using hx.le
  have h1 : 0 < Fh G (1/2) := by
    unfold Fh
    have := pos (Iio (1/2)) _ S.int_x (by filter_upwards [S.interior] with x hx using hx.1)
      S.belowHalf
    linarith
  have h2 : 0 < 1 - Fl G (1/2) := by
    rw [S.one_sub_Fl]
    have := pos (Ici (1/2)) _ S.int_y
      (by filter_upwards [S.interior] with x hx; linarith [hx.2]) S.aboveHalf
    linarith
  refine ⟨min (Fh G (1/2)) (1 - Fl G (1/2)), lt_min h1 h2, ?_⟩
  intro ν c hν0 hν1
  have hν' : 0 ≤ 1-ν := by linarith
  have hm0 : 0 ≤ min ν (1-ν) := le_min hν0.le hν'
  have ha := mul_nonneg hν0.le (S.Fh_nonneg c)
  have hb := mul_nonneg hν' (show 0 ≤ 1 - Fl G c by linarith [S.Fl_le_one c])
  rcases le_or_gt c (1/2) with h | h
  · have mono : 1 - Fl G (1/2) ≤ 1 - Fl G c := by
      have : ∫ x in Iio c, (1-x) ∂G ≤ ∫ x in Iio (1/2), (1-x) ∂G := by
        refine setIntegral_mono_set S.int_y.integrableOn (ae_restrict_of_ae ?_)
          (Eventually.of_forall (Iio_subset_Iio h))
        filter_upwards [S.interior] with x hx
        simp only [Pi.zero_apply]; linarith [hx.2]
      unfold Fl; linarith
    have := mul_le_mul (le_trans (min_le_right (Fh G (1/2)) (1 - Fl G (1/2))) mono) (min_le_right ν (1-ν)) hm0
      (by linarith [S.Fl_le_one c])
    linarith
  · have mono : Fh G (1/2) ≤ Fh G c := by
      have : ∫ x in Iio (1/2), x ∂G ≤ ∫ x in Iio c, x ∂G := by
        refine setIntegral_mono_set S.int_x.integrableOn (ae_restrict_of_ae ?_)
          (Eventually.of_forall (Iio_subset_Iio h.le))
        filter_upwards [S.interior] with x hx using hx.1.le
      unfold Fh; linarith
    have := mul_le_mul (le_trans (min_le_left (Fh G (1/2)) (1 - Fl G (1/2))) mono) (min_le_left ν (1-ν)) hm0
      (S.Fh_nonneg c)
    linarith

/-- The planner model.  `ℓ t` is the planner's log-likelihood ratio, `ν t` the induced
social belief, `τ t (ν t)` the offered transfer, `a t = true` the high action.
`garble` says `E[π_t | ν_t] = ν_t`; `law` is the joint law of state and action given
`ν_t` (the private signal is independent of the past given the state). -/
structure Planner {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (G : Measure ℝ) where
  θ : Ω → Bool
  a : ℕ → Ω → Bool
  ν : ℕ → Ω → ℝ
  ℓ : ℕ → Ω → ℝ
  τ : ℕ → ℝ → ℝ
  mθ : Measurable θ
  ma : ∀ t, Measurable (a t)
  mν : ∀ t, Measurable (ν t)
  mℓ : ∀ t, Measurable (ℓ t)
  mτ : ∀ t, Measurable (τ t)
  ν_mem : ∀ t ω, ν t ω ∈ Ioo (0:ℝ) 1
  τ_lt : ∀ t x, |τ t x| < 1
  update : ∀ t ω, ℓ (t+1) ω = ℓ t ω +
    (if a t ω then Uh G (cutoff (ν t ω) (τ t (ν t ω))) else Ul G (cutoff (ν t ω) (τ t (ν t ω))))
  garble : ∀ t, ∀ g : ℝ → ℝ≥0∞, Measurable g →
    (∫⁻ ω, g (ν t ω) * ENNReal.ofReal (1 / (1 + Real.exp (-ℓ t ω))) ∂P
      = ∫⁻ ω, g (ν t ω) * ENNReal.ofReal (ν t ω) ∂P) ∧
    (∫⁻ ω, g (ν t ω) * ENNReal.ofReal (1 - 1 / (1 + Real.exp (-ℓ t ω))) ∂P
      = ∫⁻ ω, g (ν t ω) * ENNReal.ofReal (1 - ν t ω) ∂P)
  law : ∀ t, ∀ g : ℝ → ℝ≥0∞, Measurable g → ∀ s act : Bool,
    ∫⁻ ω, g (ν t ω) * {ω | θ ω = s ∧ a t ω = act}.indicator 1 ω ∂P
      = ∫⁻ ω, g (ν t ω) * ENNReal.ofReal
          ((if s then ν t ω else 1 - ν t ω) *
            (let F := (if s then Fh G else Fl G) (cutoff (ν t ω) (τ t (ν t ω)))
             if act then 1 - F else F)) ∂P

lemma meas_Fh {G : Measure ℝ} {C : ℝ} (S : Signal G C) : Measurable (Fh G) := by
  have : Monotone (Fh G) := by
    intro c d h
    have : ∫ x in Iio c, x ∂G ≤ ∫ x in Iio d, x ∂G := by
      refine setIntegral_mono_set S.int_x.integrableOn (ae_restrict_of_ae ?_)
        (Eventually.of_forall (Iio_subset_Iio h))
      filter_upwards [S.interior] with x hx using hx.1.le
    unfold Fh; linarith
  exact this.measurable

lemma meas_Fl {G : Measure ℝ} {C : ℝ} (S : Signal G C) : Measurable (Fl G) := by
  have : Monotone (Fl G) := by
    intro c d h
    have : ∫ x in Iio c, (1-x) ∂G ≤ ∫ x in Iio d, (1-x) ∂G := by
      refine setIntegral_mono_set S.int_y.integrableOn (ae_restrict_of_ae ?_)
        (Eventually.of_forall (Iio_subset_Iio h))
      filter_upwards [S.interior] with x hx
      simp only [Pi.zero_apply]; linarith [hx.2]
    unfold Fl; linarith
  exact this.measurable

lemma cutoff_bounds {ν τ R τb : ℝ} (hν : ν ∈ Ioo (0:ℝ) 1) (hτ : |τ| ≤ τb) (hτb : τb < 1)
    (hR : R = (1+τb)/(1-τb)) :
    0 < cutoff ν τ ∧ cutoff ν τ < 1 ∧ cutoff ν τ * ν ≤ R * (1-ν) ∧
      (1 - cutoff ν τ) * (1-ν) ≤ R * ν := by
  obtain ⟨h0, h1⟩ := hν
  obtain ⟨t1, t2⟩ := abs_le.1 hτ
  have p : 0 < 1+τ := by linarith
  have m : 0 < 1-τ := by linarith
  have h1' : 0 < 1-ν := by linarith
  set u := ν*(1+τ) with hu
  set w := (1-ν)*(1-τ) with hw
  have u0 : 0 < u := mul_pos h0 p
  have w0 : 0 < w := mul_pos h1' m
  have d0 : 0 < u + w := by linarith
  have e : cutoff ν τ = w/(u+w) := rfl
  have e' : 1 - cutoff ν τ = u/(u+w) := by rw [e]; field_simp; ring
  have hR1 : 1-τ ≤ R*(1+τ) ∧ 1+τ ≤ R*(1-τ) := by
    have q : 0 < 1-τb := by linarith
    rw [hR]
    constructor <;>
    · rw [div_mul_eq_mul_div, le_div_iff₀ q]; nlinarith
  refine ⟨by rw [e]; positivity, ?_, ?_, ?_⟩
  · have : 0 < 1 - cutoff ν τ := by rw [e']; positivity
    linarith
  · rw [e, div_mul_eq_mul_div, div_le_iff₀ d0]
    have k1 : w * ν ≤ R * (1-ν) * u := by
      have := mul_le_mul_of_nonneg_left hR1.1 (mul_nonneg h0.le h1'.le)
      rw [hu, hw]; nlinarith
    have R0 : 0 ≤ R := by
      rw [hR]; exact div_nonneg (by linarith [abs_nonneg τ]) (by linarith)
    have := mul_nonneg (mul_nonneg R0 h1'.le) w0.le
    nlinarith
  · rw [e', div_mul_eq_mul_div, div_le_iff₀ d0]
    have k1 : u * (1-ν) ≤ R * ν * w := by
      have := mul_le_mul_of_nonneg_left hR1.2 (mul_nonneg h0.le h1'.le)
      rw [hu, hw]; nlinarith
    have R0 : 0 ≤ R := by
      rw [hR]; exact div_nonneg (by linarith [abs_nonneg τ]) (by linarith)
    have := mul_nonneg (mul_nonneg R0 h0.le) u0.le
    nlinarith

section Main
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {G : Measure ℝ} {C : ℝ}

/-- **Theorem (conjecture of p. 17).**  If both tails of the private-belief law are at
most linear and learning is efficient (`E[number of mistakes] < ∞`), then almost surely
the transfers are not eventually bounded away from 1 in absolute value. -/
theorem planner_impossibility (S : Signal G C) (hC : 1 ≤ C) (X : Planner P G)
    (eff : ∑' t, P {ω | X.a t ω ≠ X.θ ω} ≠ ⊤) :
    ∀ᵐ ω ∂P, ∀ τb < (1:ℝ), ∀ T : ℕ, ∃ t ≥ T, τb < |X.τ t (X.ν t ω)| := by
  obtain ⟨ε, ε0, hε⟩ := mistake_bound S
  have mF := meas_Fh S
  have mL := meas_Fl S
  have mc : ∀ t, Measurable fun x => cutoff x (X.τ t x) := by
    intro t; have := X.mτ t; unfold cutoff; fun_prop
  have mν := X.mν
  have mℓ := X.mℓ
  -- the social mistake probability is summable
  set m : ℕ → ℝ≥0∞ := fun t => ∫⁻ ω, ENNReal.ofReal (min (X.ν t ω) (1 - X.ν t ω)) ∂P with hm
  have hmis : ∀ t, ENNReal.ofReal ε * m t ≤ P {ω | X.a t ω ≠ X.θ ω} := by
    intro t
    have mset : ∀ s act, MeasurableSet {ω | X.θ ω = s ∧ X.a t ω = act} := fun s act =>
      (X.mθ (measurableSet_singleton s)).inter (X.ma t (measurableSet_singleton act))
    have h1 := X.law t (fun _ => 1) measurable_const true false
    have h2 := X.law t (fun _ => 1) measurable_const false true
    simp only [one_mul, Bool.false_eq_true, ↓reduceIte] at h1 h2
    rw [lintegral_indicator_one (mset _ _)] at h1 h2
    have hsub : P {ω | X.θ ω = true ∧ X.a t ω = false} + P {ω | X.θ ω = false ∧ X.a t ω = true}
        ≤ P {ω | X.a t ω ≠ X.θ ω} := by
      rw [← measure_union _ (mset _ _)]
      · refine measure_mono ?_
        rintro ω (⟨h, h'⟩ | ⟨h, h'⟩) <;> simp [h, h']
      · rw [Set.disjoint_left]
        rintro ω ⟨h, _⟩ ⟨h', _⟩
        rw [h] at h'; cases h'
    refine le_trans ?_ hsub
    rw [h1, h2, hm]
    simp only
    have meas1 : Measurable fun ω => ENNReal.ofReal
        (X.ν t ω * Fh G (cutoff (X.ν t ω) (X.τ t (X.ν t ω)))) :=
      ((mν t).mul (mF.comp ((mc t).comp (mν t)))).ennreal_ofReal
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left meas1]
    refine lintegral_mono fun ω => ?_
    obtain ⟨n0, n1⟩ := X.ν_mem t ω
    rw [← ENNReal.ofReal_mul ε0.le, ← ENNReal.ofReal_add]
    · exact ENNReal.ofReal_le_ofReal (hε _ _ n0 n1)
    · exact mul_nonneg n0.le (S.Fh_nonneg _)
    · exact mul_nonneg (by linarith) (by linarith [S.Fl_le_one (cutoff (X.ν t ω) (X.τ t (X.ν t ω)))])
  have msum : ∑' t, m t ≠ ⊤ := by
    have h : ENNReal.ofReal ε * ∑' t, m t ≠ ⊤ := by
      rw [← ENNReal.tsum_mul_left]
      exact ne_top_of_le_ne_top eff (ENNReal.tsum_le_tsum hmis)
    intro h'
    rw [h', ENNReal.mul_top (by simpa using ε0)] at h
    exact h rfl
  -- hence the planner's own mistake probability tends to zero
  set e : ℕ → Ω → ℝ := fun t ω => 1 / (1 + Real.exp (-X.ℓ t ω)) with he
  have me : ∀ t, Measurable (e t) := by
    intro t; have := mℓ t; simp only [he]; fun_prop
  have hplan : ∀ t, ∫⁻ ω, ENNReal.ofReal (min (e t ω) (1 - e t ω)) ∂P ≤ m t := by
    intro t
    set A : Set ℝ := Iic (1/2) with hA
    have mg1 : Measurable (A.indicator (1 : ℝ → ℝ≥0∞)) := measurable_one.indicator measurableSet_Iic
    have mg2 : Measurable (Aᶜ.indicator (1 : ℝ → ℝ≥0∞)) :=
      measurable_one.indicator measurableSet_Iic.compl
    have g1 := (X.garble t _ mg1).1
    have g2 := (X.garble t _ mg2).2
    have mf1 : Measurable fun ω => A.indicator 1 (X.ν t ω) * ENNReal.ofReal (e t ω) :=
      (mg1.comp (mν t)).mul (me t).ennreal_ofReal
    have mf2 : Measurable fun ω => A.indicator 1 (X.ν t ω) * ENNReal.ofReal (X.ν t ω) :=
      (mg1.comp (mν t)).mul (mν t).ennreal_ofReal
    calc ∫⁻ ω, ENNReal.ofReal (min (e t ω) (1 - e t ω)) ∂P
        ≤ ∫⁻ ω, (A.indicator 1 (X.ν t ω) * ENNReal.ofReal (e t ω)
            + Aᶜ.indicator 1 (X.ν t ω) * ENNReal.ofReal (1 - e t ω)) ∂P := by
          refine lintegral_mono fun ω => ?_
          by_cases h : X.ν t ω ∈ A
          · simp [h, ENNReal.ofReal_le_ofReal]
          · simp [h, ENNReal.ofReal_le_ofReal]
      _ = ∫⁻ ω, (A.indicator 1 (X.ν t ω) * ENNReal.ofReal (X.ν t ω)
            + Aᶜ.indicator 1 (X.ν t ω) * ENNReal.ofReal (1 - X.ν t ω)) ∂P := by
          rw [lintegral_add_left mf1, lintegral_add_left mf2, g1, g2]
      _ = m t := by
          refine lintegral_congr fun ω => ?_
          by_cases h : X.ν t ω ∈ A
          · have h' : X.ν t ω ≤ 1/2 := h
            rw [min_eq_left (by linarith)]; simp [h]
          · have h' : ¬ X.ν t ω ≤ 1/2 := h
            rw [min_eq_right (by linarith)]; simp [h]
  have hto : ∀ᵐ ω ∂P, Tendsto (fun t => ENNReal.ofReal (min (e t ω) (1 - e t ω))) atTop (𝓝 0) := by
    have mf : ∀ t, Measurable fun ω => ENNReal.ofReal (min (e t ω) (1 - e t ω)) := fun t =>
      ((me t).min (measurable_const.sub (me t))).ennreal_ofReal
    have : ∫⁻ ω, ∑' t, ENNReal.ofReal (min (e t ω) (1 - e t ω)) ∂P ≠ ⊤ := by
      rw [lintegral_tsum fun t => (mf t).aemeasurable]
      exact ne_top_of_le_ne_top msum (ENNReal.tsum_le_tsum hplan)
    filter_upwards [ae_lt_top (Measurable.tsum mf) this] with ω hω
    exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
  -- bounded transfers give a summable total variation of `ℓ`
  have hvar : ∀ n : ℕ, ∀ᵐ ω ∂P, ∑' t, {x | |X.τ t x| ≤ 1 - 1/((n:ℝ)+1)}.indicator 1 (X.ν t ω)
      * ENNReal.ofReal |X.ℓ (t+1) ω - X.ℓ t ω| ≠ ⊤ := by
    intro n
    set τb : ℝ := 1 - 1/((n:ℝ)+1) with hτb
    have n1 : (0:ℝ) < 1/((n:ℝ)+1) := by positivity
    have n2 : 1/((n:ℝ)+1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have τb1 : τb < 1 := by rw [hτb]; linarith
    set R := (1+τb)/(1-τb) with hR
    have R1 : 1 ≤ R := by
      rw [hR, one_le_div (by linarith)]; rw [hτb]; linarith
    obtain ⟨M, M0, hM⟩ := update_bound S hC R1
    set D : ℕ → Set ℝ := fun t => {x | |X.τ t x| ≤ τb} with hD
    have mD : ∀ t, MeasurableSet (D t) := fun t =>
      measurableSet_le (X.mτ t).abs measurable_const
    have mf : ∀ t, Measurable fun ω => (D t).indicator 1 (X.ν t ω)
        * ENNReal.ofReal |X.ℓ (t+1) ω - X.ℓ t ω| := fun t =>
      ((measurable_one.indicator (mD t)).comp (mν t)).mul
        ((mℓ (t+1)).sub (mℓ t)).abs.ennreal_ofReal
    have key : ∀ t, ∫⁻ ω, (D t).indicator 1 (X.ν t ω)
        * ENNReal.ofReal |X.ℓ (t+1) ω - X.ℓ t ω| ∂P ≤ ENNReal.ofReal M * m t := by
      intro t
      set c : ℝ → ℝ := fun x => cutoff x (X.τ t x) with hc
      have mcc : Measurable c := mc t
      set gl : ℝ → ℝ≥0∞ := fun x => (D t).indicator 1 x * ENNReal.ofReal |Ul G (c x)| with hgl
      set gh : ℝ → ℝ≥0∞ := fun x => (D t).indicator 1 x * ENNReal.ofReal |Uh G (c x)| with hgh
      have mUl : Measurable fun x => Ul G (c x) :=
        Real.measurable_log.comp ((mF.comp mcc).div (mL.comp mcc))
      have mUh : Measurable fun x => Uh G (c x) :=
        Real.measurable_log.comp ((measurable_const.sub (mF.comp mcc)).div
          (measurable_const.sub (mL.comp mcc)))
      have mgl : Measurable gl := (measurable_one.indicator (mD t)).mul mUl.abs.ennreal_ofReal
      have mgh : Measurable gh := (measurable_one.indicator (mD t)).mul mUh.abs.ennreal_ofReal
      set I : Bool → Bool → Ω → ℝ≥0∞ := fun s act =>
        {ω | X.θ ω = s ∧ X.a t ω = act}.indicator 1 with hI
      have mI : ∀ s act, Measurable (I s act) := fun s act =>
        measurable_one.indicator
          ((X.mθ (measurableSet_singleton s)).inter (X.ma t (measurableSet_singleton act)))
      set g : Bool → ℝ → ℝ≥0∞ := fun act => if act then gh else gl with hg
      have mg : ∀ act, Measurable (g act) := by
        intro act; cases act
        · exact mgl
        · exact mgh
      set p : Bool → Bool → ℝ → ℝ := fun s act x =>
        (if s then x else 1 - x) *
          (if act then 1 - (if s then Fh G else Fl G) (c x) else (if s then Fh G else Fl G) (c x))
        with hp
      have mp : ∀ s act, Measurable (p s act) := by
        intro s act
        cases s <;> cases act <;> simp only [hp, Bool.false_eq_true, ↓reduceIte]
        · exact (measurable_const.sub measurable_id).mul (mL.comp mcc)
        · exact (measurable_const.sub measurable_id).mul (measurable_const.sub (mL.comp mcc))
        · exact measurable_id.mul (mF.comp mcc)
        · exact measurable_id.mul (measurable_const.sub (mF.comp mcc))
      have law : ∀ s act, ∫⁻ ω, g act (X.ν t ω) * I s act ω ∂P
          = ∫⁻ ω, g act (X.ν t ω) * ENNReal.ofReal (p s act (X.ν t ω)) ∂P := fun s act =>
        X.law t (g act) (mg act) s act
      have split : ∀ ω, (D t).indicator 1 (X.ν t ω)
          * ENNReal.ofReal |X.ℓ (t+1) ω - X.ℓ t ω|
          = ∑ s : Bool, ∑ act : Bool, g act (X.ν t ω) * I s act ω := by
        intro ω
        rw [X.update t ω, add_sub_cancel_left]
        cases hθ : X.θ ω <;> cases ha : X.a t ω <;>
          simp [hI, hg, hgl, hgh, hc, hθ, ha]
      have m1 : ∀ s act, Measurable fun ω => g act (X.ν t ω) * I s act ω := fun s act =>
        ((mg act).comp (mν t)).mul (mI s act)
      have m2 : ∀ s act, Measurable fun ω => g act (X.ν t ω) * ENNReal.ofReal (p s act (X.ν t ω)) :=
        fun s act => ((mg act).comp (mν t)).mul ((mp s act).comp (mν t)).ennreal_ofReal
      simp only [split, hm]
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have : ∫⁻ ω, ∑ s : Bool, ∑ act : Bool, g act (X.ν t ω) * I s act ω ∂P
          = ∫⁻ ω, ∑ s : Bool, ∑ act : Bool,
              g act (X.ν t ω) * ENNReal.ofReal (p s act (X.ν t ω)) ∂P := by
        rw [lintegral_finsetSum _ fun s _ => Finset.measurable_sum _ fun act _ => m1 s act,
          lintegral_finsetSum _ fun s _ => Finset.measurable_sum _ fun act _ => m2 s act]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [lintegral_finsetSum _ fun act _ => m1 s act,
          lintegral_finsetSum _ fun act _ => m2 s act]
        exact Finset.sum_congr rfl fun act _ => law s act
      rw [this]
      refine lintegral_mono fun ω => ?_
      obtain ⟨v0, v1⟩ := X.ν_mem t ω
      by_cases hd : X.ν t ω ∈ D t
      swap
      · simp [hg, hgl, hgh, hd]
      obtain ⟨c0, c1, c2, c3⟩ := cutoff_bounds (R := R) (X.ν_mem t ω) hd τb1 hR
      set x := X.ν t ω with hx
      have hb1 := S.Fl_le_one (c x)
      have ha0 := S.Fh_nonneg (c x)
      have hab := S.Fh_le_Fl (c x)
      have v1' : 0 ≤ 1-x := by linarith
      have n1 : 0 ≤ x * Fh G (c x) := mul_nonneg v0.le ha0
      have n2 : 0 ≤ (1-x) * Fl G (c x) := mul_nonneg v1' (by linarith)
      have n3 : 0 ≤ x * (1 - Fh G (c x)) := mul_nonneg v0.le (by linarith)
      have n4 : 0 ≤ (1-x) * (1 - Fl G (c x)) := mul_nonneg v1' (by linarith)
      have eq : ∑ s : Bool, ∑ act : Bool, g act x * ENNReal.ofReal (p s act x)
          = ENNReal.ofReal (V G x (c x)) := by
        have u1 : V G x (c x) = (x * (1 - Fh G (c x)) * |Uh G (c x)| + x * Fh G (c x) * |Ul G (c x)|)
            + ((1-x) * (1 - Fl G (c x)) * |Uh G (c x)| + (1-x) * Fl G (c x) * |Ul G (c x)|) := by
          unfold V; ring
        rw [u1, ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul n3, ENNReal.ofReal_mul n1, ENNReal.ofReal_mul n4,
          ENNReal.ofReal_mul n2]
        simp [hg, hgl, hgh, hp, hd, mul_comm]
      rw [eq, ← ENNReal.ofReal_mul M0]
      exact ENNReal.ofReal_le_ofReal (hM _ _ v0 v1 c0 c1 c2 c3)
    have : ∫⁻ ω, ∑' t, (D t).indicator 1 (X.ν t ω)
        * ENNReal.ofReal |X.ℓ (t+1) ω - X.ℓ t ω| ∂P ≠ ⊤ := by
      rw [lintegral_tsum fun t => (mf t).aemeasurable]
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum key)
      rw [ENNReal.tsum_mul_left]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top msum
    filter_upwards [ae_lt_top (Measurable.tsum mf) this] with ω hω using hω.ne
  -- conclusion
  filter_upwards [hto, ae_all_iff.2 hvar] with ω h0 hv τb hτb T
  by_contra hcon
  push Not at hcon
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0:ℝ) < 1 - τb by linarith)
  have hsum := hv n
  set f : ℕ → ℝ := fun t => |X.ℓ (t+1) ω - X.ℓ t ω| with hf
  have hind : ∀ t, {x | |X.τ t x| ≤ 1 - 1/((n:ℝ)+1)}.indicator (1 : ℝ → ℝ≥0∞) (X.ν t ω)
      * ENNReal.ofReal (f t) = ENNReal.ofReal (f (t)) ∨ t < T := by
    intro t
    rcases lt_or_ge t T with h | h
    · exact Or.inr h
    · left
      have : X.ν t ω ∈ {x | |X.τ t x| ≤ 1 - 1/((n:ℝ)+1)} := by
        have := hcon t h
        show |X.τ t (X.ν t ω)| ≤ 1 - 1/((n:ℝ)+1)
        linarith
      rw [indicator_of_mem this]; simp
  have htail : ∑' k, ENNReal.ofReal (f (k + T)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top hsum ?_
    refine le_trans (le_of_eq (tsum_congr fun k => ?_))
      (ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective T) _)
    rcases hind (k+T) with h | h
    · exact h.symm
    · omega
  have hs : Summable fun k => f (k+T) := by
    have := ENNReal.summable_toReal htail
    refine this.congr fun k => ?_
    exact ENNReal.toReal_ofReal (abs_nonneg _)
  set B := |X.ℓ T ω| + ∑' k, f (k+T) with hB
  have hbd : ∀ k, |X.ℓ (k+T) ω| ≤ B := by
    have step : ∀ k, |X.ℓ (k+T) ω| ≤ |X.ℓ T ω| + ∑ j ∈ Finset.range k, f (j+T) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ]
        have e1 : k + 1 + T = (k + T) + 1 := by omega
        have := abs_add_le (X.ℓ (k+T) ω) (X.ℓ (k+T+1) ω - X.ℓ (k+T) ω)
        rw [add_sub_cancel] at this
        rw [e1]; simp only [hf] at *; linarith
    intro k
    refine le_trans (step k) ?_
    have := hs.sum_le_tsum (Finset.range k) (fun j _ => abs_nonneg _)
    rw [hB]; linarith
  have hlow : ∀ k, ENNReal.ofReal (1/(1+Real.exp B))
      ≤ ENNReal.ofReal (min (e (k+T) ω) (1 - e (k+T) ω)) := by
    intro k
    refine ENNReal.ofReal_le_ofReal ?_
    obtain ⟨l1, l2⟩ := abs_le.1 (hbd k)
    set l := X.ℓ (k+T) ω with hl
    refine le_min ?_ ?_
    · exact one_div_le_one_div_of_le (by positivity)
        (by have := Real.exp_le_exp.2 (show -l ≤ B by linarith); linarith)
    · have : 1 - e (k+T) ω = 1/(1+Real.exp l) := by
        simp only [he, ← hl, Real.exp_neg]
        have := Real.exp_pos l
        field_simp; ring
      rw [this]
      exact one_div_le_one_div_of_le (by positivity)
        (by have := Real.exp_le_exp.2 l2; linarith)
  have := ge_of_tendsto' (h0.comp (tendsto_add_atTop_nat T)) hlow
  rw [nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this
  have : 0 < 1/(1+Real.exp B) := by positivity
  linarith

end Main

/-- The assumptions are satisfiable: the uniform private belief (tail exponent 1). -/
example : Signal (volume.restrict (Ioo (0:ℝ) 1)) 1 where
  prob := ⟨by simp⟩
  interior := ae_restrict_mem measurableSet_Ioo
  mean := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, integral_id]
    norm_num
  lowerTail := by
    intro x hx
    rw [measureReal_restrict_apply measurableSet_Iic]
    have : Iic x ∩ Ioo (0:ℝ) 1 ⊆ Ioc 0 x := fun y hy => ⟨hy.2.1, hy.1⟩
    refine le_trans (measureReal_mono this (by simp)) ?_
    rw [Real.volume_real_Ioc_of_le hx]; linarith
  upperTail := by
    intro x hx
    rw [measureReal_restrict_apply measurableSet_Ici]
    have : Ici (1-x) ∩ Ioo (0:ℝ) 1 ⊆ Ico (1-x) 1 := fun y hy => ⟨hy.1, hy.2.2⟩
    refine le_trans (measureReal_mono this (by simp)) ?_
    rw [Real.volume_real_Ico_of_le (by linarith)]; linarith
  belowHalf := by
    rw [Measure.restrict_apply measurableSet_Iio]
    have : Iio (1/2) ∩ Ioo (0:ℝ) 1 = Ioo 0 (1/2) := by
      ext y; simp only [mem_inter_iff, mem_Iio, mem_Ioo]
      constructor
      · intro h; exact ⟨h.2.1, h.1⟩
      · intro h; exact ⟨h.2, h.1, by linarith [h.2]⟩
    rw [this]; norm_num
  aboveHalf := by
    rw [Measure.restrict_apply measurableSet_Ici]
    have : Ici (1/2) ∩ Ioo (0:ℝ) 1 = Ico (1/2) 1 := by
      ext y; simp only [mem_inter_iff, mem_Ici, mem_Ioo, mem_Ico]
      constructor
      · intro h; exact ⟨h.1, h.2.2⟩
      · intro h; exact ⟨h.1, by linarith [h.1], h.2⟩
    rw [this]; norm_num


/-! Gate: an actual process satisfying `Planner` (no disclosure, no transfers, uniform private beliefs). -/
namespace GateInstance
open MeasureTheory Set
open scoped ENNReal

abbrev G0 : Measure ℝ := volume.restrict (Ioo (0:ℝ) 1)

lemma S0 : Signal G0 1 where
  prob := ⟨by simp⟩
  interior := ae_restrict_mem measurableSet_Ioo
  mean := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, integral_id]
    norm_num
  lowerTail := by
    intro x hx
    rw [measureReal_restrict_apply measurableSet_Iic]
    have : Iic x ∩ Ioo (0:ℝ) 1 ⊆ Ioc 0 x := fun y hy => ⟨hy.2.1, hy.1⟩
    refine le_trans (measureReal_mono this (by simp)) ?_
    rw [Real.volume_real_Ioc_of_le hx]; linarith
  upperTail := by
    intro x hx
    rw [measureReal_restrict_apply measurableSet_Ici]
    have : Ici (1-x) ∩ Ioo (0:ℝ) 1 ⊆ Ico (1-x) 1 := fun y hy => ⟨hy.1, hy.2.2⟩
    refine le_trans (measureReal_mono this (by simp)) ?_
    rw [Real.volume_real_Ico_of_le (by linarith)]; linarith
  belowHalf := by
    rw [Measure.restrict_apply measurableSet_Iio]
    have : Iio (1/2:ℝ) ∩ Ioo 0 1 = Ioo 0 (1/2) := by
      ext y; simp only [mem_inter_iff, mem_Iio, mem_Ioo]
      constructor
      · rintro ⟨a, b, _⟩; exact ⟨b, a⟩
      · rintro ⟨a, b⟩; exact ⟨b, a, by linarith⟩
    rw [this, Real.volume_Ioo]; norm_num
  aboveHalf := by
    rw [Measure.restrict_apply measurableSet_Ici]
    have : Ici (1/2:ℝ) ∩ Ioo 0 1 = Ico (1/2) 1 := by
      ext y; simp only [mem_inter_iff, mem_Ici, mem_Ioo, mem_Ico]
      constructor
      · rintro ⟨a, _, b⟩; exact ⟨a, b⟩
      · rintro ⟨a, b⟩; exact ⟨a, by linarith, b⟩
    rw [this, Real.volume_Ico]; norm_num

lemma Fh_half : Fh G0 (1/2) = 1/4 := by
  have e : Iio (1/2:ℝ) ∩ Ioo 0 1 = Ioo 0 (1/2) := by
    ext y; simp only [mem_inter_iff, mem_Iio, mem_Ioo]
    constructor
    · rintro ⟨a, b, _⟩; exact ⟨b, a⟩
    · rintro ⟨a, b⟩; exact ⟨b, a, by linarith⟩
  unfold Fh G0
  rw [Measure.restrict_restrict measurableSet_Iio, e, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num), integral_id]
  norm_num

lemma Fl_half : Fl G0 (1/2) = 3/4 := by
  have e : Iio (1/2:ℝ) ∩ Ioo 0 1 = Ioo 0 (1/2) := by
    ext y; simp only [mem_inter_iff, mem_Iio, mem_Ioo]
    constructor
    · rintro ⟨a, b, _⟩; exact ⟨b, a⟩
    · rintro ⟨a, b⟩; exact ⟨b, a, by linarith⟩
  unfold Fl G0
  rw [Measure.restrict_restrict measurableSet_Iio, e, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num),
    intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id, integral_id]
  norm_num

def bern (p : ℝ≥0∞) : Measure Bool := p • Measure.dirac true + (1-p) • Measure.dirac false

lemma bern_prob {p : ℝ≥0∞} (h : p ≤ 1) : IsProbabilityMeasure (bern p) :=
  ⟨by simp [bern, add_tsub_cancel_of_le h]⟩

def q (s : Bool) : ℝ≥0∞ := if s then ENNReal.ofReal (3/4) else ENNReal.ofReal (1/4)

instance (s : Bool) : IsProbabilityMeasure (bern (q s)) := by
  refine bern_prob ?_
  cases s <;> simp [q] <;> norm_num

def acts (s : Bool) : Measure (ℕ → Bool) := Measure.infinitePi fun _ => bern (q s)
instance (s : Bool) : IsProbabilityMeasure (acts s) := by unfold acts; infer_instance

abbrev Ω := Bool × (ℕ → Bool)
def Ps (s : Bool) : Measure Ω := (acts s).map (Prod.mk s)
def P : Measure Ω := (2⁻¹:ℝ≥0∞) • Ps true + (2⁻¹:ℝ≥0∞) • Ps false

def jump (b : Bool) : ℝ := if b then Uh G0 (1/2) else Ul G0 (1/2)
def ell (t : ℕ) (ω : Ω) : ℝ := ∑ i ∈ Finset.range t, jump (ω.2 i)

lemma jump_not (b : Bool) : jump (!b) = -jump b := by
  have h1 : Uh G0 (1/2) = Real.log 3 := by
    unfold Uh; rw [Fh_half, Fl_half]; norm_num
  have h2 : Ul G0 (1/2) = -Real.log 3 := by
    unfold Ul; rw [Fh_half, Fl_half, ← Real.log_inv]; norm_num
  cases b <;> simp only [jump, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, h1, h2, neg_neg]

lemma m_jump : Measurable jump := measurable_of_finite _
lemma m_ell (t : ℕ) : Measurable (ell t) := by
  unfold ell
  exact Finset.measurable_sum _ fun i _ => m_jump.comp ((measurable_pi_apply i).comp measurable_snd)

def flip (ω : Ω) : Ω := (!ω.1, fun i => !(ω.2 i))
lemma m_flip : Measurable flip := by
  unfold flip
  refine (measurable_of_finite _ |>.comp measurable_fst).prodMk (measurable_pi_iff.2 fun i => ?_)
  exact (measurable_of_finite Bool.not).comp ((measurable_pi_apply i).comp measurable_snd)

lemma bern_not (s : Bool) : (bern (q s)).map Bool.not = bern (q (!s)) := by
  have e : (1:ℝ≥0∞) - q s = q (!s) := by
    cases s <;> simp only [q, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;>
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)] <;> norm_num
  have e' : (1:ℝ≥0∞) - q (!s) = q s := by
    cases s <;> simp only [q, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;>
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)] <;> norm_num
  unfold bern
  rw [Measure.map_add _ _ (measurable_of_finite _), Measure.map_smul, Measure.map_smul,
    Measure.map_dirac' (measurable_of_finite _), Measure.map_dirac' (measurable_of_finite _), e, e']
  simp [add_comm]
  all_goals exact (measurable_of_finite _).aemeasurable

lemma Ps_flip (s : Bool) : (Ps s).map flip = Ps (!s) := by
  have m : Measurable fun x : ℕ → Bool => fun i => !(x i) :=
    measurable_pi_iff.2 fun i => (measurable_of_finite Bool.not).comp (measurable_pi_apply i)
  have h : (acts s).map (fun x i => !(x i)) = acts (!s) := by
    unfold acts
    have := Measure.infinitePi_map_pi (μ := fun _ : ℕ => bern (q s)) (f := fun _ => Bool.not)
      (fun _ => measurable_of_finite _)
    rw [this]; simp only [bern_not]
  unfold Ps
  rw [Measure.map_map m_flip measurable_prodMk_left]
  have : flip ∘ Prod.mk s = Prod.mk (!s) ∘ fun x i => !(x i) := rfl
  rw [this, ← Measure.map_map measurable_prodMk_left m, h]

lemma P_flip : P.map flip = P := by
  unfold P
  rw [Measure.map_add _ _ m_flip, Measure.map_smul, Measure.map_smul, Ps_flip, Ps_flip]
  simp [add_comm]
  all_goals exact m_flip.aemeasurable

instance (s : Bool) : IsProbabilityMeasure (Ps s) :=
  ⟨by rw [Ps, Measure.map_apply measurable_prodMk_left MeasurableSet.univ]; simp⟩
instance : IsProbabilityMeasure P :=
  ⟨by simp [P, ENNReal.inv_two_add_inv_two]⟩

def pif (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (1 / (1 + Real.exp (-x)))

lemma pi_add (x : ℝ) : pif x + pif (-x) = 1 ∧ ENNReal.ofReal (1 - 1 / (1 + Real.exp (-x))) = pif (-x) := by
  have a := Real.exp_pos (-x)
  have e : 1 - 1 / (1 + Real.exp (-x)) = 1 / (1 + Real.exp (-(-x))) := by
    rw [neg_neg, Real.exp_neg]; have := Real.exp_pos x; field_simp; ring
  refine ⟨?_, by unfold pif; rw [e]⟩
  unfold pif
  rw [← e, ← ENNReal.ofReal_add (by positivity)]
  · simp
  · rw [e]; positivity

lemma mean_pi (t : ℕ) : ∫⁻ ω, pif (ell t ω) ∂P = 2⁻¹ ∧ ∫⁻ ω, pif (-ell t ω) ∂P = 2⁻¹ := by
  have mp : Measurable pif := by unfold pif; fun_prop
  have m1 : Measurable fun ω => pif (ell t ω) := mp.comp (m_ell t)
  have m2 : Measurable fun ω => pif (-ell t ω) := mp.comp (m_ell t).neg
  have hfl : ∀ ω, ell t (flip ω) = -ell t ω := by
    intro ω; simp only [ell, flip, jump_not, Finset.sum_neg_distrib]
  have h : ∫⁻ ω, pif (ell t ω) ∂P = ∫⁻ ω, pif (-ell t ω) ∂P := by
    conv_lhs => rw [← P_flip]
    rw [lintegral_map m1 m_flip]; simp only [hfl]
  have s : ∫⁻ ω, pif (ell t ω) ∂P + ∫⁻ ω, pif (-ell t ω) ∂P = 1 := by
    rw [← lintegral_add_left m1]
    simp [(pi_add _).1]
  rw [← h] at s ⊢
  have : ∫⁻ ω, pif (ell t ω) ∂P = 2⁻¹ := by
    rw [← two_mul] at s
    exact ENNReal.eq_inv_of_mul_eq_one_left (by rwa [mul_comm])
  exact ⟨this, this⟩

lemma prob_sa (t : ℕ) (s act : Bool) :
    P {ω | ω.1 = s ∧ ω.2 t = act} = 2⁻¹ * bern (q s) {act} := by
  have m : MeasurableSet {ω : Ω | ω.1 = s ∧ ω.2 t = act} :=
    by
      have mf : Measurable fun ω : Ω => ω.2 t := (measurable_pi_apply t).comp measurable_snd
      exact (measurable_fst (measurableSet_singleton s)).inter (mf (measurableSet_singleton act))
  have h : ∀ r, Ps r {ω : Ω | ω.1 = s ∧ ω.2 t = act} = if r = s then bern (q s) {act} else 0 := by
    intro r
    unfold Ps
    rw [Measure.map_apply measurable_prodMk_left m]
    split_ifs with hr
    · subst hr
      have : Prod.mk r ⁻¹' {ω : Ω | ω.1 = r ∧ ω.2 t = act} = (fun x : ℕ → Bool => x t) ⁻¹' {act} := by
        ext x; simp
      rw [this, ← Measure.map_apply (measurable_pi_apply t) (measurableSet_singleton _)]
      unfold acts
      rw [(measurePreserving_eval_infinitePi (fun _ : ℕ => bern (q r)) t).map_eq]
    · have : Prod.mk r ⁻¹' {ω : Ω | ω.1 = s ∧ ω.2 t = act} = ∅ := by
        ext x; simp [hr]
      rw [this, measure_empty]
  unfold P
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, h, h]
  cases s <;> simp

def X : Planner P G0 where
  θ := Prod.fst
  a t ω := ω.2 t
  ν _ _ := 1/2
  ℓ := ell
  τ _ _ := 0
  mθ := measurable_fst
  ma t := (measurable_pi_apply t).comp measurable_snd
  mν _ := measurable_const
  mℓ := m_ell
  mτ _ := measurable_const
  ν_mem _ _ := by norm_num
  τ_lt _ _ := by norm_num
  update t ω := by
    have c : cutoff (1/2) 0 = 1/2 := by unfold cutoff; norm_num
    simp only [ell, Finset.sum_range_succ, c, jump]
  garble t g hg := by
    have mp : Measurable pif := by unfold pif; fun_prop
    have half : ENNReal.ofReal (1/2) = 2⁻¹ := by
      rw [one_div, ENNReal.ofReal_inv_of_pos two_pos]; norm_num
    have half' : ENNReal.ofReal (1 - 1/2) = 2⁻¹ := by rw [← half]; norm_num
    refine ⟨?_, ?_⟩
    · change ∫⁻ ω, g (1/2) * pif (ell t ω) ∂P = ∫⁻ _, g (1/2) * ENNReal.ofReal (1/2) ∂P
      rw [lintegral_const_mul (f := fun ω => pif (ell t ω)) _ (mp.comp (m_ell t)), (mean_pi t).1, half,
        lintegral_const, measure_univ, mul_one]
    · simp only [(pi_add _).2]
      rw [lintegral_const_mul (f := fun ω => pif (-ell t ω)) _ (mp.comp (m_ell t).neg), (mean_pi t).2, half',
        lintegral_const, measure_univ, mul_one]
  law t g hg s act := by
    have m : MeasurableSet {ω : Ω | ω.1 = s ∧ ω.2 t = act} :=
      by
        have mf : Measurable fun ω : Ω => ω.2 t := (measurable_pi_apply t).comp measurable_snd
        exact (measurable_fst (measurableSet_singleton s)).inter (mf (measurableSet_singleton act))
    have c : cutoff (1/2) 0 = 1/2 := by unfold cutoff; norm_num
    rw [lintegral_const_mul _ (measurable_one.indicator m), lintegral_indicator_one m, prob_sa,
      lintegral_const, measure_univ, mul_one, c]
    congr 1
    have half : ENNReal.ofReal (1/2) = 2⁻¹ := by
      rw [one_div, ENNReal.ofReal_inv_of_pos two_pos]; norm_num
    have e : (1:ℝ≥0∞) - q s = q (!s) := by
      cases s <;> simp only [q, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;>
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)] <;> norm_num
    rw [ENNReal.ofReal_mul (by split <;> norm_num)]
    congr 1
    · cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> rw [← half] <;> norm_num
    · have bt : bern (q s) {true} = q s := by simp [bern]
      have bf : bern (q s) {false} = q (!s) := by rw [← e]; simp [bern]
      cases act
      · rw [bf]
        cases s <;> simp only [q, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Fh_half, Fl_half]
      · rw [bt]
        cases s <;> simp only [q, Bool.false_eq_true, ↓reduceIte, Fh_half, Fl_half] <;> norm_num

/-- Non-vacuity: the theorem applies to this process, so it learns inefficiently. -/
theorem instance_inefficient : ∑' t, P {ω | X.a t ω ≠ X.θ ω} = ⊤ := by
  by_contra h
  have := planner_impossibility S0 le_rfl X h
  obtain ⟨ω, hω⟩ := this.exists
  obtain ⟨_, _, ht⟩ := hω (1/2) (by norm_num) 0
  simp [X] at ht
  linarith

end GateInstance
