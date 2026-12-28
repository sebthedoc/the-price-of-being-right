import Mathlib

/-!
Logistic match shocks do not make the steady state of the search-and-matching model unique.
Model: D. Liu, "When is the steady state of a search-and-matching market unique?",
version 2.0.0 (December 2026), Section 2, equations (V) and (F), quadratic meetings.
-/

open MeasureTheory Filter Real Set
open scoped Topology

namespace LogisticMatching

/-! ## Definitions -/

/-- Probability that a pair with match output `f` matches at joint outside option `T`,
logistic match shock of scale `s`. -/
noncomputable def A (s f T : ℝ) : ℝ := 1 / (1 + exp ((T - f) / s))

/-- Expected surplus: the integral of the acceptance probability above `T` (the paper's `c = 1`). -/
noncomputable def S (s f T : ℝ) : ℝ := ∫ t in Ioi T, A s f t

/-- Finitely many types on each side, with positive population masses and match outputs. -/
structure Economy (X Y : Type) where
  massX : X → ℝ
  massY : Y → ℝ
  massX_pos : ∀ x, 0 < massX x
  massY_pos : ∀ y, 0 < massY y
  f : X → Y → ℝ

/-- A candidate steady state: `uX, uY` are the densities of singles (the paper's `û`, the
unmatched share of each type), `wX, wY` the values of being unmatched. -/
structure State (X Y : Type) where
  uX : X → ℝ
  uY : Y → ℝ
  wX : X → ℝ
  wY : Y → ℝ

/-- Steady-state equilibrium: densities in `(0,1]`, nonnegative values, (V) and (F) on both
sides.  The unmatched mass of type `y` is `uY y * massY y`; side X has bargaining share `γ`. -/
structure IsSteadyState {X Y : Type} [Fintype X] [Fintype Y] (E : Economy X Y)
    (ρ δ r γ s : ℝ) (σ : State X Y) : Prop where
  densX : ∀ x, σ.uX x ∈ Ioc (0 : ℝ) 1
  densY : ∀ y, σ.uY y ∈ Ioc (0 : ℝ) 1
  valX_nonneg : ∀ x, 0 ≤ σ.wX x
  valY_nonneg : ∀ y, 0 ≤ σ.wY y
  VX : ∀ x, (r + δ) * σ.wX x =
    ρ * γ * ∑ y, S s (E.f x y) (σ.wX x + σ.wY y) * (σ.uY y * E.massY y)
  VY : ∀ y, (r + δ) * σ.wY y =
    ρ * (1 - γ) * ∑ x, S s (E.f x y) (σ.wX x + σ.wY y) * (σ.uX x * E.massX x)
  FX : ∀ x, δ * (1 - σ.uX x) =
    ρ * σ.uX x * ∑ y, A s (E.f x y) (σ.wX x + σ.wY y) * (σ.uY y * E.massY y)
  FY : ∀ y, δ * (1 - σ.uY y) =
    ρ * σ.uY y * ∑ x, A s (E.f x y) (σ.wX x + σ.wY y) * (σ.uX x * E.massX x)

/-- Two types on each side, masses `1/2`, output `1` for like pairs and `c` for unlike pairs. -/
noncomputable def twoType (c : ℝ) : Economy (Fin 2) (Fin 2) where
  massX _ := 1 / 2
  massY _ := 1 / 2
  massX_pos _ := by norm_num
  massY_pos _ := by norm_num
  f x y := if x = y then 1 else c

/-! ## Acceptance and surplus -/

lemma A_pos (s f T : ℝ) : 0 < A s f T := by
  unfold A; positivity

/-- Closed form of the surplus, derived from the integral definition. -/
theorem S_closed (s f T : ℝ) (hs : 0 < s) : S s f T = s * log (1 + exp ((f - T) / s)) := by
  set G : ℝ → ℝ := fun t => -(s * log (1 + exp ((f - t) / s))) with hG
  have hd : ∀ t, HasDerivAt G (A s f t) t := by
    intro t
    have h1 : HasDerivAt (fun t => (f - t) / s) (-1 / s) t :=
      ((hasDerivAt_id t).const_sub f).div_const s
    have h2 := ((h1.exp.const_add 1).log (by positivity)).const_mul s |>.neg
    refine h2.congr_deriv ?_
    have hA : A s f t = exp ((f - t) / s) / (1 + exp ((f - t) / s)) := by
      unfold A
      have e : (t - f) / s = -((f - t) / s) := by ring
      rw [e, exp_neg]
      have := exp_pos ((f - t) / s)
      field_simp
      ring
    rw [hA]
    field_simp
  have hlim : Tendsto G atTop (𝓝 0) := by
    have h1 : Tendsto (fun t => (f - t) / s) atTop atBot := by
      have h0 : Tendsto (fun t : ℝ => f - t) atTop atBot := by
        simpa [sub_eq_add_neg] using tendsto_atBot_add_const_left atTop f tendsto_neg_atTop_atBot
      exact h0.atBot_div_const hs
    have h2 := (tendsto_exp_atBot.comp h1).const_add 1
    have h3 := ((h2.log (by norm_num)).const_mul s).neg
    simpa [hG, Function.comp_def] using h3
  have := integral_Ioi_of_hasDerivAt_of_nonneg' (a := T) (fun t _ => hd t)
    (fun t _ => (A_pos s f t).le) hlim
  rw [S, this, hG]; simp

lemma S_pos (s f T : ℝ) (hs : 0 < s) : 0 < S s f T := by
  rw [S_closed s f T hs]
  have := exp_pos ((f - T) / s)
  exact mul_pos hs (log_pos (by linarith))

lemma S_bounds (s f T : ℝ) (hs : 0 < s) :
    max (f - T) 0 ≤ S s f T ∧ S s f T ≤ max (f - T) 0 + s * log 2 := by
  rw [S_closed s f T hs]
  set x := f - T with hx
  have he := exp_pos (x / s)
  have hm : s * (max x 0 / s) = max x 0 := by field_simp
  constructor
  · have : max x 0 / s ≤ log (1 + exp (x / s)) := by
      rw [le_log_iff_exp_le (by positivity)]
      rcases le_total x 0 with h | h
      · rw [max_eq_right h]; simp; linarith
      · rw [max_eq_left h]; linarith
    have := mul_le_mul_of_nonneg_left this hs.le
    linarith
  · have : log (1 + exp (x / s)) ≤ max x 0 / s + log 2 := by
      rw [log_le_iff_le_exp (by positivity), exp_add, exp_log (by norm_num : (0:ℝ) < 2)]
      have h1 : exp (x / s) ≤ exp (max x 0 / s) :=
        exp_le_exp.2 (div_le_div_of_nonneg_right (le_max_left _ _) hs.le)
      have h2 : 1 ≤ exp (max x 0 / s) := one_le_exp (div_nonneg (le_max_right _ _) hs.le)
      linarith
    have := mul_le_mul_of_nonneg_left this hs.le
    rw [mul_add] at this
    linarith

/-! ## Reduction to one equation -/

/-- Sum of the two acceptance probabilities at the common value `w`. -/
noncomputable def acc (c s w : ℝ) : ℝ := A s 1 (w + w) + A s c (w + w)

/-- Unmatched mass of each type solving (F), where `R = ρ / δ`. -/
noncomputable def uOf (R a : ℝ) : ℝ := 1 / (1 + √(1 + 2 * R * a))

/-- The value equation (V) after substituting (F). -/
noncomputable def Fs (c R θ s w : ℝ) : ℝ :=
  w - θ * uOf R (acc c s w) * (S s 1 (w + w) + S s c (w + w))

/-- The symmetric state attached to a common value `w`. -/
noncomputable def symState (c R s w : ℝ) : State (Fin 2) (Fin 2) where
  uX _ := 2 * uOf R (acc c s w)
  uY _ := 2 * uOf R (acc c s w)
  wX _ := w
  wY _ := w

lemma uOf_pos (R a : ℝ) : 0 < uOf R a := by
  unfold uOf; positivity

lemma uOf_le_half (R a : ℝ) (hR : 0 ≤ R) (ha : 0 ≤ a) : uOf R a ≤ 1 / 2 := by
  have h : 1 ≤ √(1 + 2 * R * a) := by
    rw [one_le_sqrt]; nlinarith [mul_nonneg hR ha]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

lemma uOf_flow (R a : ℝ) (hR : 0 ≤ R) (ha : 0 ≤ a) :
    1 - 2 * uOf R a = 2 * R * a * uOf R a ^ 2 := by
  have h0 : 0 ≤ 1 + 2 * R * a := by nlinarith [mul_nonneg hR ha]
  have hq := sq_sqrt h0
  have hp : 0 < 1 + √(1 + 2 * R * a) := by positivity
  unfold uOf
  field_simp
  nlinarith [hq]

lemma symState_steady (c ρ δ r s w : ℝ) (hρ : 0 < ρ) (hδ : 0 < δ) (hr : 0 ≤ r)
    (hw : 0 ≤ w) (h0 : Fs c (ρ / δ) (ρ / (2 * (r + δ))) s w = 0) :
    IsSteadyState (twoType c) ρ δ r (1 / 2) s (symState c (ρ / δ) s w) := by
  have hR : 0 ≤ ρ / δ := (div_pos hρ hδ).le
  have ha : 0 ≤ acc c s w := (add_pos (A_pos _ _ _) (A_pos _ _ _)).le
  have hu := uOf_pos (ρ / δ) (acc c s w)
  have huh := uOf_le_half (ρ / δ) (acc c s w) hR ha
  have hdens : 2 * uOf (ρ / δ) (acc c s w) ∈ Ioc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hrd : r + δ ≠ 0 := by positivity
  have hV : (r + δ) * w = ρ * (1 / 2) * ((S s 1 (w + w) + S s c (w + w))
      * uOf (ρ / δ) (acc c s w)) := by
    have hw' : w = ρ / (2 * (r + δ)) * uOf (ρ / δ) (acc c s w)
        * (S s 1 (w + w) + S s c (w + w)) := by
      unfold Fs at h0; linarith
    conv_lhs => rw [hw']
    field_simp
  have hF : δ * (1 - 2 * uOf (ρ / δ) (acc c s w)) =
      ρ * (2 * uOf (ρ / δ) (acc c s w)) * (acc c s w * uOf (ρ / δ) (acc c s w)) := by
    rw [uOf_flow _ _ hR ha]
    field_simp
  refine ⟨fun _ => hdens, fun _ => hdens, fun _ => hw, fun _ => hw, ?_, ?_, ?_, ?_⟩
  · intro x
    fin_cases x <;> simp [symState, twoType, Fin.sum_univ_two] <;> linear_combination hV
  · intro y
    have h12 : (1 : ℝ) - 2⁻¹ = 2⁻¹ := by norm_num
    fin_cases y <;> simp [symState, twoType, Fin.sum_univ_two, h12] <;> linear_combination hV
  · intro x
    unfold acc at hF
    fin_cases x <;> simp [symState, twoType, Fin.sum_univ_two, acc] <;> linear_combination hF
  · intro y
    unfold acc at hF
    fin_cases y <;> simp [symState, twoType, Fin.sum_univ_two, acc] <;> linear_combination hF

lemma A_continuous (s f : ℝ) : Continuous fun w : ℝ => A s f (w + w) := by
  unfold A
  exact Continuous.div continuous_const
    (by fun_prop : Continuous fun w : ℝ => 1 + exp ((w + w - f) / s)) fun w => (add_pos one_pos (exp_pos _)).ne'

lemma S_continuous (s f : ℝ) (hs : 0 < s) : Continuous fun w : ℝ => S s f (w + w) := by
  simp_rw [S_closed s f _ hs]
  exact continuous_const.mul (Continuous.log (by fun_prop) fun w => by positivity)

lemma Fs_continuous (c R θ s : ℝ) (hs : 0 < s) : Continuous (Fs c R θ s) := by
  have ha : Continuous (acc c s) := (A_continuous s 1).add (A_continuous s c)
  have hu : Continuous fun w => uOf R (acc c s w) := by
    unfold uOf
    exact Continuous.div continuous_const
      (by fun_prop : Continuous fun w => 1 + √(1 + 2 * R * acc c s w)) fun w => (add_pos_of_pos_of_nonneg one_pos (sqrt_nonneg _)).ne'
  exact continuous_id.sub ((continuous_const.mul hu).mul
    ((S_continuous s 1 hs).add (S_continuous s c hs)))

/-- Four alternating signs give three steady states with strictly ordered values. -/
lemma three_of_signs (c ρ δ r s p₁ p₂ p₃ p₄ : ℝ) (hρ : 0 < ρ) (hδ : 0 < δ) (hr : 0 ≤ r)
    (hs : 0 < s) (h0 : 0 ≤ p₁) (h12 : p₁ < p₂) (h23 : p₂ < p₃) (h34 : p₃ < p₄)
    (s1 : Fs c (ρ / δ) (ρ / (2 * (r + δ))) s p₁ < 0)
    (s2 : 0 < Fs c (ρ / δ) (ρ / (2 * (r + δ))) s p₂)
    (s3 : Fs c (ρ / δ) (ρ / (2 * (r + δ))) s p₃ < 0)
    (s4 : 0 < Fs c (ρ / δ) (ρ / (2 * (r + δ))) s p₄) :
    ∃ σ₁ σ₂ σ₃ : State (Fin 2) (Fin 2),
      IsSteadyState (twoType c) ρ δ r (1 / 2) s σ₁ ∧
      IsSteadyState (twoType c) ρ δ r (1 / 2) s σ₂ ∧
      IsSteadyState (twoType c) ρ δ r (1 / 2) s σ₃ ∧
      σ₁.wX 0 < σ₂.wX 0 ∧ σ₂.wX 0 < σ₃.wX 0 := by
  have hc := Fs_continuous c (ρ / δ) (ρ / (2 * (r + δ))) s hs
  obtain ⟨w₁, ⟨a1, b1⟩, z1⟩ := intermediate_value_Ioo h12.le hc.continuousOn ⟨s1, s2⟩
  obtain ⟨w₂, ⟨a2, b2⟩, z2⟩ := intermediate_value_Ioo' h23.le hc.continuousOn ⟨s3, s2⟩
  obtain ⟨w₃, ⟨a3, b3⟩, z3⟩ := intermediate_value_Ioo h34.le hc.continuousOn ⟨s3, s4⟩
  exact ⟨_, _, _,
    symState_steady c ρ δ r s w₁ hρ hδ hr (by linarith) z1,
    symState_steady c ρ δ r s w₂ hρ hδ hr (by linarith) z2,
    symState_steady c ρ δ r s w₃ hρ hδ hr (by linarith) z3,
    show w₁ < w₂ by linarith, show w₂ < w₃ by linarith⟩

/-! ## The limit of small shocks -/

lemma tendsto_S (f T : ℝ) : Tendsto (fun s => S s f T) (𝓝[>] 0) (𝓝 (max (f - T) 0)) := by
  have hup : Tendsto (fun s : ℝ => max (f - T) 0 + s * log 2) (𝓝[>] 0) (𝓝 (max (f - T) 0)) := by
    have : Tendsto (fun s : ℝ => max (f - T) 0 + s * log 2) (𝓝 0)
        (𝓝 (max (f - T) 0 + 0 * log 2)) :=
      (tendsto_id.mul_const _).const_add _
    rw [zero_mul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs using (S_bounds s f T hs).1
  · filter_upwards [self_mem_nhdsWithin] with s hs using (S_bounds s f T hs).2

lemma tendsto_A_one (f T : ℝ) (h : T < f) : Tendsto (fun s => A s f T) (𝓝[>] 0) (𝓝 1) := by
  have h1 : Tendsto (fun s : ℝ => (T - f) / s) (𝓝[>] 0) atBot := by
    simp_rw [div_eq_mul_inv]
    exact tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg (by linarith)
  have h2 := (tendsto_exp_atBot.comp h1).const_add 1
  have h3 := (tendsto_const_nhds (x := (1 : ℝ))).div h2 (by norm_num)
  rw [add_zero, div_one] at h3
  exact h3

lemma tendsto_A_zero (f T : ℝ) (h : f < T) : Tendsto (fun s => A s f T) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun s : ℝ => (T - f) / s) (𝓝[>] 0) atTop := by
    simp_rw [div_eq_mul_inv]
    exact tendsto_inv_nhdsGT_zero.const_mul_atTop (by linarith)
  have h2 := tendsto_atTop_add_const_left _ (1 : ℝ) (tendsto_exp_atTop.comp h1)
  exact (tendsto_const_nhds (x := (1 : ℝ))).div_atTop h2

lemma tendsto_Fs (c R θ w a : ℝ)
    (h : Tendsto (fun s => acc c s w) (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun s => Fs c R θ s w) (𝓝[>] 0)
      (𝓝 (w - θ * uOf R a * (max (1 - (w + w)) 0 + max (c - (w + w)) 0))) := by
  have hu : Tendsto (fun s => uOf R (acc c s w)) (𝓝[>] 0) (𝓝 (uOf R a)) := by
    have hc : ContinuousAt (uOf R) a := by
      unfold uOf
      exact ContinuousAt.div continuousAt_const
        (by fun_prop : ContinuousAt (fun a => 1 + √(1 + 2 * R * a)) a) (add_pos_of_pos_of_nonneg one_pos (sqrt_nonneg _)).ne'
    exact hc.tendsto.comp h
  exact ((hu.const_mul θ).mul ((tendsto_S 1 (w + w)).add (tendsto_S c (w + w)))).const_sub w

/-- Limit below `c / 2`: both kinds of pair match. -/
lemma tendsto_Fs_low (c R θ w : ℝ) (hc : c < 1) (hw : w + w < c) :
    Tendsto (fun s => Fs c R θ s w) (𝓝[>] 0)
      (𝓝 (w - θ * uOf R 2 * (1 + c - 4 * w))) := by
  have ha : Tendsto (fun s => acc c s w) (𝓝[>] 0) (𝓝 (1 + 1)) :=
    (tendsto_A_one 1 (w + w) (by linarith)).add (tendsto_A_one c (w + w) hw)
  rw [one_add_one_eq_two] at ha
  have := tendsto_Fs c R θ w 2 ha
  rw [max_eq_left (by linarith), max_eq_left (by linarith)] at this
  convert this using 2; ring

/-- Limit between `c / 2` and `1 / 2`: only like pairs match. -/
lemma tendsto_Fs_high (c R θ w : ℝ) (hw : c < w + w) (hw1 : w + w < 1) :
    Tendsto (fun s => Fs c R θ s w) (𝓝[>] 0)
      (𝓝 (w - θ * uOf R 1 * (1 - 2 * w))) := by
  have ha : Tendsto (fun s => acc c s w) (𝓝[>] 0) (𝓝 (1 + 0)) :=
    (tendsto_A_one 1 (w + w) hw1).add (tendsto_A_zero c (w + w) hw)
  rw [add_zero] at ha
  have := tendsto_Fs c R θ w 1 ha
  rw [max_eq_left (by linarith), max_eq_right (by linarith)] at this
  convert this using 2; ring

/-! ## Main theorems -/

/-- **Main theorem.** For all meeting rates, separation rates and discount rates there is a
two-by-two economy that has three distinct steady states for every small enough logistic scale. -/
theorem logistic_three_steady_states (ρ δ r : ℝ) (hρ : 0 < ρ) (hδ : 0 < δ) (hr : 0 ≤ r) :
    ∃ c s₀ : ℝ, 0 < c ∧ c < 1 ∧ 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s < s₀ →
      ∃ σ₁ σ₂ σ₃ : State (Fin 2) (Fin 2),
        IsSteadyState (twoType c) ρ δ r (1 / 2) s σ₁ ∧
        IsSteadyState (twoType c) ρ δ r (1 / 2) s σ₂ ∧
        IsSteadyState (twoType c) ρ δ r (1 / 2) s σ₃ ∧
        σ₁ ≠ σ₂ ∧ σ₁ ≠ σ₃ ∧ σ₂ ≠ σ₃ := by
  set R := ρ / δ with hRdef
  set θ := ρ / (2 * (r + δ)) with hθdef
  have hR : 0 < R := div_pos hρ hδ
  have hθ : 0 < θ := div_pos hρ (by linarith)
  set uS := uOf R 1 with huSdef
  set uM := uOf R 2 with huMdef
  have huM : 0 < uM := uOf_pos _ _
  have huMS : uM < uS := by
    have h : √(1 + 2 * R * 1) < √(1 + 2 * R * 2) :=
      sqrt_lt_sqrt (by linarith) (by linarith)
    have h1 := sqrt_nonneg (1 + 2 * R * 1)
    exact one_div_lt_one_div_of_lt (by linarith) (by linarith)
  have huS : 0 < uS := huM.trans huMS
  set xM := 2 * θ * uM with hxM
  set xS := 2 * θ * uS with hxS
  have hxM0 : 0 < xM := by positivity
  have hxS0 : 0 < xS := by positivity
  have hxMS : xM < xS := mul_lt_mul_of_pos_left huMS (by positivity)
  set cM := xM / (1 + xM) with hcM
  set cS := xS / (1 + xS) with hcS
  have hcMS : cM < cS := by
    rw [hcM, hcS, div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hcM0 : 0 < cM := div_pos hxM0 (by linarith)
  have hcS1 : cS < 1 := (div_lt_one (by linarith)).2 (by linarith)
  set c := (cM + cS) / 2 with hcdef
  have hc0 : 0 < c := by rw [hcdef]; linarith
  have hc1 : c < 1 := by rw [hcdef]; linarith
  have hcMc : cM < c := by rw [hcdef]; linarith
  have hccS : c < cS := by rw [hcdef]; linarith
  -- the two zeros of the limit function
  set wM := θ * uM * (1 + c) / (1 + 4 * θ * uM) with hwM
  set wS := θ * uS / (1 + 2 * θ * uS) with hwS
  have hdM : 0 < 1 + 4 * θ * uM := by positivity
  have hdS : 0 < 1 + 2 * θ * uS := by positivity
  have eM : wM * (1 + 4 * θ * uM) = θ * uM * (1 + c) := by rw [hwM]; field_simp
  have eS : wS * (1 + 2 * θ * uS) = θ * uS := by rw [hwS]; field_simp
  have hwM0 : 0 < wM := by rw [hwM]; exact div_pos (mul_pos (mul_pos hθ huM) (by linarith)) hdM
  have hwMc : wM < c / 2 := by
    have h := (div_lt_iff₀ (by linarith : (0:ℝ) < 1 + xM)).1 hcMc
    rw [hwM, div_lt_iff₀ hdM]
    rw [hxM] at h; nlinarith
  have hcwS : c / 2 < wS := by
    have h := (lt_div_iff₀ (by linarith : (0:ℝ) < 1 + xS)).1 hccS
    rw [hwS, lt_div_iff₀ hdS]
    rw [hxS] at h; nlinarith
  have hwS2 : wS < 1 / 2 := by
    rw [hwS, div_lt_iff₀ hdS]; linarith
  set p₂ := (wM + c / 2) / 2 with hp₂
  set p₃ := (c / 2 + wS) / 2 with hp₃
  set p₄ := (wS + 1 / 2) / 2 with hp₄
  have L1 := tendsto_Fs_low c R θ 0 hc1 (by linarith)
  have L2 := tendsto_Fs_low c R θ p₂ hc1 (by rw [hp₂]; linarith)
  have L3 := tendsto_Fs_high c R θ p₃ (by rw [hp₃]; linarith) (by rw [hp₃]; linarith)
  have L4 := tendsto_Fs_high c R θ p₄ (by rw [hp₄]; linarith) (by rw [hp₄]; linarith)
  rw [← huMdef] at L1 L2
  rw [← huSdef] at L3 L4
  have v1 : (0 : ℝ) - θ * uM * (1 + c - 4 * 0) < 0 := by
    have : 0 < θ * uM * (1 + c) := mul_pos (mul_pos hθ huM) (by linarith)
    linarith
  have v2 : 0 < p₂ - θ * uM * (1 + c - 4 * p₂) := by
    have e : p₂ - θ * uM * (1 + c - 4 * p₂) = (p₂ - wM) * (1 + 4 * θ * uM) := by
      linear_combination eM
    rw [e]; exact mul_pos (by rw [hp₂]; linarith) hdM
  have v3 : p₃ - θ * uS * (1 - 2 * p₃) < 0 := by
    have e : p₃ - θ * uS * (1 - 2 * p₃) = (p₃ - wS) * (1 + 2 * θ * uS) := by
      linear_combination eS
    rw [e]; exact mul_neg_of_neg_of_pos (by rw [hp₃]; linarith) hdS
  have v4 : 0 < p₄ - θ * uS * (1 - 2 * p₄) := by
    have e : p₄ - θ * uS * (1 - 2 * p₄) = (p₄ - wS) * (1 + 2 * θ * uS) := by
      linear_combination eS
    rw [e]; exact mul_pos (by rw [hp₄]; linarith) hdS
  have ev := (L1.eventually_lt_const v1).and ((L2.eventually_const_lt v2).and
    ((L3.eventually_lt_const v3).and (L4.eventually_const_lt v4)))
  obtain ⟨s₀, hs₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 ev
  refine ⟨c, s₀, hc0, hc1, hs₀, fun s hs hss => ?_⟩
  obtain ⟨g1, g2, g3, g4⟩ := hsub ⟨hs, hss⟩
  obtain ⟨σ₁, σ₂, σ₃, h1, h2, h3, o1, o2⟩ := three_of_signs c ρ δ r s 0 p₂ p₃ p₄ hρ hδ hr hs
    le_rfl (by rw [hp₂]; linarith) (by rw [hp₂, hp₃]; linarith) (by rw [hp₃, hp₄]; linarith)
    g1 g2 g3 g4
  refine ⟨σ₁, σ₂, σ₃, h1, h2, h3, ?_, ?_, ?_⟩
  · rintro rfl; exact lt_irrefl _ o1
  · rintro rfl; exact lt_irrefl _ (o1.trans o2)
  · rintro rfl; exact lt_irrefl _ o2

/-- **Corollary.** It is not true that every logistic economy has a unique steady state. -/
theorem not_every_logistic_economy_has_a_unique_steady_state :
    ¬ ∀ (X Y : Type) [Fintype X] [Fintype Y] (E : Economy X Y) (ρ δ r s : ℝ),
      0 < ρ → 0 < δ → 0 ≤ r → 0 < s →
      ∃! σ : State X Y, IsSteadyState E ρ δ r (1 / 2) s σ := by
  intro H
  obtain ⟨c, s₀, _, _, hs₀, h⟩ :=
    logistic_three_steady_states 1 1 0 one_pos one_pos le_rfl
  obtain ⟨σ₁, σ₂, _, h1, h2, _, hne, _⟩ := h (s₀ / 2) (by linarith) (by linarith)
  have hu := H (Fin 2) (Fin 2) (twoType c) 1 1 0 (s₀ / 2) one_pos one_pos le_rfl (by linarith)
  exact hne (hu.unique h1 h2)

/-! ## A concrete instance -/

lemma exp_neg_five : exp (-5) ≤ 1 / 20 := by
  have h1 : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
  have h5 : (20 : ℝ) ≤ exp 5 := by
    have : exp 5 = exp 1 ^ 5 := by rw [← exp_nat_mul]; norm_num
    have h := pow_le_pow_left₀ (by norm_num) h1 5
    rw [this]; linarith [show (2 : ℝ) ^ 5 = 32 by norm_num]
  rw [exp_neg, one_div]
  exact inv_anti₀ (by norm_num) h5

lemma A_high (s f T : ℝ) (h : (T - f) / s ≤ -5) : 19 / 20 ≤ A s f T := by
  have he : exp ((T - f) / s) ≤ 1 / 20 := (exp_le_exp.2 h).trans exp_neg_five
  have hp := exp_pos ((T - f) / s)
  rw [A, le_div_iff₀ (by positivity)]; linarith

lemma A_low (s f T : ℝ) (h : 5 ≤ (T - f) / s) : A s f T ≤ 1 / 20 := by
  have h5 : exp (-((T - f) / s)) ≤ 1 / 20 := (exp_le_exp.2 (by linarith)).trans exp_neg_five
  have hp := exp_pos ((T - f) / s)
  rw [exp_neg, one_div, inv_le_inv₀ hp (by norm_num)] at h5
  rw [A, div_le_iff₀ (by positivity)]; linarith

lemma A_le_one (s f T : ℝ) : A s f T ≤ 1 := by
  have hp := exp_pos ((T - f) / s)
  rw [A, div_le_one (by positivity)]; linarith

/-- `δ = 1`, `r = 0`, `ρ = 12`, `c = 19/30`, `s = 1/400`. -/
theorem logistic_instance :
    ∃ σ₁ σ₂ σ₃ : State (Fin 2) (Fin 2),
      IsSteadyState (twoType (19 / 30)) 12 1 0 (1 / 2) (1 / 400) σ₁ ∧
      IsSteadyState (twoType (19 / 30)) 12 1 0 (1 / 2) (1 / 400) σ₂ ∧
      IsSteadyState (twoType (19 / 30)) 12 1 0 (1 / 2) (1 / 400) σ₃ ∧
      σ₁ ≠ σ₂ ∧ σ₁ ≠ σ₃ ∧ σ₂ ≠ σ₃ := by
  have hs : (0 : ℝ) < 1 / 400 := by norm_num
  have hlog : log 2 ≤ 1 := by
    have := log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num); linarith
  have hsl : (1 / 400 : ℝ) * log 2 ≤ 1 / 400 := by nlinarith
  have hR : (12 : ℝ) / 1 = 12 := by norm_num
  have hθ : (12 : ℝ) / (2 * (0 + 1)) = 6 := by norm_num
  have g1 : Fs (19 / 30) (12 / 1) (12 / (2 * (0 + 1))) (1 / 400) 0 < 0 := by
    have h1 := S_pos (1 / 400) 1 (0 + 0) hs
    have h2 := S_pos (1 / 400) (19 / 30) (0 + 0) hs
    have hu := uOf_pos (12 / 1) (acc (19 / 30) (1 / 400) 0)
    have := mul_pos (mul_pos (show (0:ℝ) < 12 / (2 * (0 + 1)) by norm_num) hu) (add_pos h1 h2)
    unfold Fs; linarith
  have g2 : 0 < Fs (19 / 30) (12 / 1) (12 / (2 * (0 + 1))) (1 / 400) (31 / 100) := by
    have a1 := A_high (1 / 400) 1 (31 / 100 + 31 / 100) (by norm_num)
    have a2 := A_high (1 / 400) (19 / 30) (31 / 100 + 31 / 100) (by norm_num)
    have b1 := (S_bounds (1 / 400) 1 (31 / 100 + 31 / 100) hs).2
    have b2 := (S_bounds (1 / 400) (19 / 30) (31 / 100 + 31 / 100) hs).2
    rw [max_eq_left (by norm_num)] at b1 b2
    have p1 := S_pos (1 / 400) 1 (31 / 100 + 31 / 100) hs
    have p2 := S_pos (1 / 400) (19 / 30) (31 / 100 + 31 / 100) hs
    have hu : uOf 12 (acc (19 / 30) (1 / 400) (31 / 100)) ≤ 128 / 1000 := by
      have ha : 19 / 10 ≤ acc (19 / 30) (1 / 400) (31 / 100) := by unfold acc; linarith
      have hq : 109 / 16 ≤ √(1 + 2 * 12 * acc (19 / 30) (1 / 400) (31 / 100)) :=
        le_sqrt_of_sq_le (by linarith)
      unfold uOf
      rw [div_le_iff₀ (by positivity)]; linarith
    have hu0 := uOf_pos 12 (acc (19 / 30) (1 / 400) (31 / 100))
    unfold Fs; rw [hR, hθ]
    have hS : S (1 / 400) 1 (31 / 100 + 31 / 100) + S (1 / 400) (19 / 30) (31 / 100 + 31 / 100)
        ≤ 2 / 5 := by linarith
    have := mul_le_mul hu hS (add_pos p1 p2).le (by norm_num)
    linarith
  have g3 : Fs (19 / 30) (12 / 1) (12 / (2 * (0 + 1))) (1 / 400) (13 / 40) < 0 := by
    have a1 := A_le_one (1 / 400) 1 (13 / 40 + 13 / 40)
    have a2 := A_low (1 / 400) (19 / 30) (13 / 40 + 13 / 40) (by norm_num)
    have b1 := (S_bounds (1 / 400) 1 (13 / 40 + 13 / 40) hs).1
    rw [max_eq_left (by norm_num)] at b1
    have p2 := S_pos (1 / 400) (19 / 30) (13 / 40 + 13 / 40) hs
    have hu : 16 / 100 ≤ uOf 12 (acc (19 / 30) (1 / 400) (13 / 40)) := by
      have ha : acc (19 / 30) (1 / 400) (13 / 40) ≤ 11 / 10 := by unfold acc; linarith
      have ha0 : 0 ≤ acc (19 / 30) (1 / 400) (13 / 40) :=
        (add_pos (A_pos _ _ _) (A_pos _ _ _)).le
      have hq : √(1 + 2 * 12 * acc (19 / 30) (1 / 400) (13 / 40)) ≤ 525 / 100 :=
        (sqrt_le_left (by norm_num)).2 (by linarith)
      unfold uOf
      rw [le_div_iff₀ (by positivity)]; linarith
    unfold Fs; rw [hR, hθ]
    have hS : 35 / 100 ≤ S (1 / 400) 1 (13 / 40 + 13 / 40)
        + S (1 / 400) (19 / 30) (13 / 40 + 13 / 40) := by linarith
    have := mul_le_mul hu hS (by norm_num) (uOf_pos _ _).le
    linarith
  have g4 : 0 < Fs (19 / 30) (12 / 1) (12 / (2 * (0 + 1))) (1 / 400) (2 / 5) := by
    have a1 := A_high (1 / 400) 1 (2 / 5 + 2 / 5) (by norm_num)
    have a2 := A_pos (1 / 400) (19 / 30) (2 / 5 + 2 / 5)
    have b1 := (S_bounds (1 / 400) 1 (2 / 5 + 2 / 5) hs).2
    have b2 := (S_bounds (1 / 400) (19 / 30) (2 / 5 + 2 / 5) hs).2
    rw [max_eq_left (by norm_num)] at b1
    rw [max_eq_right (by norm_num)] at b2
    have p1 := S_pos (1 / 400) 1 (2 / 5 + 2 / 5) hs
    have p2 := S_pos (1 / 400) (19 / 30) (2 / 5 + 2 / 5) hs
    have hu : uOf 12 (acc (19 / 30) (1 / 400) (2 / 5)) ≤ 1 / 5 := by
      have ha : 9 / 10 ≤ acc (19 / 30) (1 / 400) (2 / 5) := by unfold acc; linarith
      have hq : 4 ≤ √(1 + 2 * 12 * acc (19 / 30) (1 / 400) (2 / 5)) :=
        le_sqrt_of_sq_le (by linarith)
      unfold uOf
      rw [div_le_iff₀ (by positivity)]; linarith
    unfold Fs; rw [hR, hθ]
    have hS : S (1 / 400) 1 (2 / 5 + 2 / 5) + S (1 / 400) (19 / 30) (2 / 5 + 2 / 5)
        ≤ 21 / 100 := by linarith
    have := mul_le_mul hu hS (add_pos p1 p2).le (by norm_num)
    linarith
  obtain ⟨σ₁, σ₂, σ₃, h1, h2, h3, o1, o2⟩ := three_of_signs (19 / 30) 12 1 0 (1 / 400)
    0 (31 / 100) (13 / 40) (2 / 5) (by norm_num) one_pos le_rfl hs le_rfl (by norm_num)
    (by norm_num) (by norm_num) g1 g2 g3 g4
  refine ⟨σ₁, σ₂, σ₃, h1, h2, h3, ?_, ?_, ?_⟩
  · rintro rfl; exact lt_irrefl _ o1
  · rintro rfl; exact lt_irrefl _ (o1.trans o2)
  · rintro rfl; exact lt_irrefl _ o2

end LogisticMatching

#print axioms LogisticMatching.S_closed
#print axioms LogisticMatching.logistic_three_steady_states
#print axioms LogisticMatching.not_every_logistic_economy_has_a_unique_steady_state
#print axioms LogisticMatching.logistic_instance
