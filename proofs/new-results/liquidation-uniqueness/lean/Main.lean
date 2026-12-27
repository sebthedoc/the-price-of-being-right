/-
CARA liquidation game (Schied and Zhang), uniqueness: the parts of the paper proof in
`../RESULT.md` that do not need stochastic calculus. This is NOT a formalisation of the
theorem. The stochastic facts (Girsanov, the entropy bound on the drift of W, the
martingale property from optimality, the conditional expectations) enter as explicit
hypotheses. Mathlib v4.36.0.
-/
import Mathlib

open MeasureTheory intervalIntegral Set Filter Topology Real
open scoped BigOperators

namespace CARA

/-! ## Pointwise identities -/

/-- The sum over agents of the running costs: permanent part plus `lam * U^2`. -/
theorem sum_cost {n : ℕ} (u : Fin n → ℝ) (γ lam X x : ℝ) :
    ∑ i, u i * (γ * (X - x) + lam * ∑ j, u j)
      = γ * (∑ j, u j) * (X - x) + lam * (∑ j, u j) ^ 2 := by
  rw [← Finset.sum_mul]; ring

/-- `d/ds [lam X_i X/(T-s)] + lam u_i U = lam (u_i + X_i/(T-s)) (U + X/(T-s))`. -/
theorem hasDerivAt_cross {Xi X : ℝ → ℝ} {ui U lam T s : ℝ} (hs : s < T)
    (hXi : HasDerivAt Xi ui s) (hX : HasDerivAt X U s) :
    HasDerivAt (fun r => lam * (Xi r * X r / (T - r)))
      (lam * ((ui + Xi s / (T - s)) * (U + X s / (T - s))) - lam * (ui * U)) s := by
  have h0 : T - s ≠ 0 := (sub_pos.mpr hs).ne'
  have hd : HasDerivAt (fun r => T - r) (-1) s := by
    simpa using (hasDerivAt_id s).const_sub T
  refine (((hXi.mul hX).div hd h0).const_mul lam).congr_deriv ?_
  simp only [Pi.mul_apply]
  field_simp
  ring

/-! ## Identity (I) for square integrable rates -/

/-- A position: `X s = X0 + ∫_a^s u` is absolutely continuous with derivative `u` a.e. -/
theorem primitive_ac {u : ℝ → ℝ} {a b X0 : ℝ} (hu : IntervalIntegrable u volume a b)
    (X : ℝ → ℝ) (hX : ∀ s, X s = X0 + ∫ r in a..s, u r) :
    AbsolutelyContinuousOnInterval X a b ∧
      ∀ᵐ s, s ∈ uIcc a b → HasDerivAt X (u s) s := by
  have hXe : X = fun s => X0 + ∫ r in a..s, u r := funext hX
  constructor
  · have h1 := hu.absolutelyContinuousOnInterval_intervalIntegral (c := a) left_mem_uIcc
    have h2 : AbsolutelyContinuousOnInterval (fun _ : ℝ => X0) a b :=
      (LipschitzWith.const X0).lipschitzOnWith.absolutelyContinuousOnInterval
    rw [hXe]; exact h2.fun_add h1
  · filter_upwards [hu.ae_hasDerivAt_integral] with s hs hmem
    rw [hXe]; exact (hs hmem a left_mem_uIcc).const_add X0

/-- `s ↦ (T - s)⁻¹` is absolutely continuous on `[a, b]` for `b < T`. -/
theorem inv_sub_ac {a b T : ℝ} (hab : a ≤ b) (hb : b < T) :
    AbsolutelyContinuousOnInterval (fun s => (T - s)⁻¹) a b := by
  have hL : LipschitzOnWith (Real.toNNReal ((T - b) ^ 2)⁻¹) (fun s => (T - s)⁻¹) (uIcc a b) := by
    refine LipschitzOnWith.of_dist_le_mul fun p hp q hq => ?_
    rw [uIcc_of_le hab] at hp hq
    have hd : 0 < T - b := sub_pos.mpr hb
    have hp' : T - b ≤ T - p := by linarith [hp.2]
    have hq' : T - b ≤ T - q := by linarith [hq.2]
    have hp0 : 0 < T - p := lt_of_lt_of_le hd hp'
    have hq0 : 0 < T - q := lt_of_lt_of_le hd hq'
    have e : (T - p)⁻¹ - (T - q)⁻¹ = (p - q) / ((T - p) * (T - q)) := by
      field_simp; ring
    rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, Real.dist_eq, e, abs_div,
      abs_of_pos (mul_pos hp0 hq0), inv_mul_eq_div]
    gcongr
    rw [sq]; exact mul_le_mul hp' hq' hd.le hp0.le
  exact hL.absolutelyContinuousOnInterval

/-- Derivative identity for `X/(T-s)`: `X t/(T-t) - X a/(T-a) = ∫ (u + X/(T-s))/(T-s)`. -/
theorem ratio_eq {u X : ℝ → ℝ} {a b T X0 : ℝ} (hab : a ≤ b) (hb : b < T)
    (hu : IntervalIntegrable u volume a b) (hX : ∀ s, X s = X0 + ∫ r in a..s, u r) :
    X b / (T - b) - X a / (T - a) = ∫ s in a..b, (u s + X s / (T - s)) / (T - s) := by
  obtain ⟨hac, hder⟩ := primitive_ac hu X hX
  have hg := hac.fun_mul (inv_sub_ac hab hb)
  have h := hg.integral_deriv_eq_sub
  simp only [← div_eq_mul_inv] at h
  rw [← h]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hder] with s hs hmem
  have hmem' : s ∈ uIcc a b := uIoc_subset_uIcc hmem
  have hsT : s < T := by
    rw [uIcc_of_le hab] at hmem'; exact lt_of_le_of_lt hmem'.2 hb
  have h0 : T - s ≠ 0 := (sub_pos.mpr hsT).ne'
  have hd : HasDerivAt (fun r => T - r) (-1) s := by
    simpa using (hasDerivAt_id s).const_sub T
  have hq : HasDerivAt (fun r => X r / (T - r)) ((u s + X s / (T - s)) / (T - s)) s := by
    refine ((hs hmem').div hd h0).congr_deriv ?_
    field_simp; ring
  exact hq.deriv

/-- Identity (I) on `[a, b]`, `b < T`. -/
theorem identity_I {u X : ℝ → ℝ} {a b T X0 : ℝ} (hab : a ≤ b) (hb : b < T)
    (hu : IntervalIntegrable u volume a b) (hu2 : IntervalIntegrable (fun s => u s ^ 2) volume a b)
    (hX : ∀ s, X s = X0 + ∫ r in a..s, u r) :
    ∫ s in a..b, (u s + X s / (T - s)) ^ 2
      = (∫ s in a..b, u s ^ 2) + X b ^ 2 / (T - b) - X a ^ 2 / (T - a) := by
  obtain ⟨hac, hder⟩ := primitive_ac hu X hX
  have hg := (hac.fun_mul hac).fun_mul (inv_sub_ac hab hb)
  have h := hg.integral_deriv_eq_sub
  have e : (∫ s in a..b, deriv (fun r => X r * X r * (T - r)⁻¹) s)
      = ∫ s in a..b, ((u s + X s / (T - s)) ^ 2 - u s ^ 2) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hder] with s hs hmem
    have hmem' : s ∈ uIcc a b := uIoc_subset_uIcc hmem
    have hsT : s < T := by
      rw [uIcc_of_le hab] at hmem'; exact lt_of_le_of_lt hmem'.2 hb
    have h0 : T - s ≠ 0 := (sub_pos.mpr hsT).ne'
    have hd : HasDerivAt (fun r => T - r) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub T
    have hq : HasDerivAt (fun r => X r * X r * (T - r)⁻¹)
        ((u s + X s / (T - s)) ^ 2 - u s ^ 2) s := by
      refine (((hs hmem').mul (hs hmem')).mul (hd.inv h0)).congr_deriv ?_
      simp only [Pi.mul_apply, Pi.inv_apply]
      field_simp; ring
    exact hq.deriv
  have hcont : ContinuousOn (fun s => X s / (T - s)) (uIcc a b) := by
    have := (hac.continuousOn).mul (inv_sub_ac hab hb).continuousOn
    exact this.congr fun s _ => by simp [div_eq_mul_inv]
  have hsq : IntervalIntegrable (fun s => (u s + X s / (T - s)) ^ 2) volume a b := by
    have h1 : IntervalIntegrable (fun s => u s * (X s / (T - s))) volume a b :=
      hu.mul_continuousOn hcont
    have h2 : IntervalIntegrable (fun s => (X s / (T - s)) ^ 2) volume a b :=
      (hcont.pow 2).intervalIntegrable
    have h3 := (hu2.add (h1.const_mul 2)).add h2
    refine h3.congr fun s _ => ?_
    ring
  rw [e, intervalIntegral.integral_sub hsq hu2] at h
  have e1 : X b * X b * (T - b)⁻¹ = X b ^ 2 / (T - b) := by ring
  have e2 : X a * X a * (T - a)⁻¹ = X a ^ 2 / (T - a) := by ring
  rw [e1, e2] at h
  linarith

/-- Cauchy-Schwarz on an interval. -/
theorem sq_integral_le {u : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hu : IntervalIntegrable u volume a b)
    (hu2 : IntervalIntegrable (fun s => u s ^ 2) volume a b) :
    (∫ s in a..b, u s) ^ 2 ≤ (b - a) * ∫ s in a..b, u s ^ 2 := by
  set I := ∫ s in a..b, u s with hI
  set c := I / (b - a) with hc
  have h0 : 0 ≤ ∫ s in a..b, (u s - c) ^ 2 :=
    intervalIntegral.integral_nonneg hab.le fun _ _ => sq_nonneg _
  have e : (∫ s in a..b, (u s - c) ^ 2)
      = (∫ s in a..b, u s ^ 2) - 2 * c * I + (b - a) * c ^ 2 := by
    have : (fun s => (u s - c) ^ 2) = fun s => (u s ^ 2 - 2 * c * u s) + c ^ 2 := by
      funext s; ring
    rw [this, intervalIntegral.integral_add (hu2.sub (hu.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub hu2 (hu.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul, hI]
  have hne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have key : (b - a) * (∫ s in a..b, u s ^ 2) - I ^ 2
      = (b - a) * ((∫ s in a..b, u s ^ 2) - 2 * c * I + (b - a) * c ^ 2) := by
    rw [hc]; field_simp; ring
  have := mul_nonneg (sub_pos.mpr hab).le (e ▸ h0)
  linarith

/-- Identity (I) up to the horizon: if the position is zero at `T`, then
`∫_a^b (u + X/(T-s))^2 → ∫_a^T u^2 - X(a)^2/(T-a)` as `b ↑ T`. -/
theorem identity_I_lim {u X : ℝ → ℝ} {a T X0 : ℝ} (haT : a < T)
    (hu : IntervalIntegrable u volume a T) (hu2 : IntervalIntegrable (fun s => u s ^ 2) volume a T)
    (hX : ∀ s, X s = X0 + ∫ r in a..s, u r) (hXT : X T = 0) :
    Tendsto (fun b => ∫ s in a..b, (u s + X s / (T - s)) ^ 2) (𝓝[Ico a T] T)
      (𝓝 ((∫ s in a..T, u s ^ 2) - X a ^ 2 / (T - a))) := by
  have hsub : ∀ b ∈ Ico a T, uIcc a b ⊆ uIcc a T ∧ uIcc b T ⊆ uIcc a T := by
    intro b hb
    rw [uIcc_of_le hb.1, uIcc_of_le haT.le, uIcc_of_le hb.2.le]
    exact ⟨Icc_subset_Icc_right hb.2.le, Icc_subset_Icc_left hb.1⟩
  have hF : Tendsto (fun b => ∫ s in a..b, u s ^ 2) (𝓝[Ico a T] T) (𝓝 (∫ s in a..T, u s ^ 2)) := by
    have hc := intervalIntegral.continuousOn_primitive_interval' hu2 (b₁ := a) left_mem_uIcc
    have := (hc T right_mem_uIcc).tendsto
    refine this.mono_left (nhdsWithin_mono _ ?_)
    rw [uIcc_of_le haT.le]; exact Ico_subset_Icc_self
  have hR : Tendsto (fun b => X b ^ 2 / (T - b)) (𝓝[Ico a T] T) (𝓝 0) := by
    have hlim : Tendsto (fun b => (∫ s in a..T, u s ^ 2) - ∫ s in a..b, u s ^ 2)
        (𝓝[Ico a T] T) (𝓝 0) := by
      have := hF.const_sub (∫ s in a..T, u s ^ 2)
      rwa [sub_self] at this
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [self_mem_nhdsWithin] with b hb
      exact div_nonneg (sq_nonneg _) (sub_pos.mpr hb.2).le
    · filter_upwards [self_mem_nhdsWithin] with b hb
      have h1 := hu.mono_set (hsub b hb).1
      have h2 := hu.mono_set (hsub b hb).2
      have h21 := hu2.mono_set (hsub b hb).1
      have h22 := hu2.mono_set (hsub b hb).2
      have hXb : X b = -∫ s in b..T, u s := by
        have := intervalIntegral.integral_add_adjacent_intervals h1 h2
        have hT := hX T
        rw [hXT, ← this] at hT
        rw [hX b]; linarith
      have hcs := sq_integral_le hb.2 h2 h22
      have hadd := intervalIntegral.integral_add_adjacent_intervals h21 h22
      rw [div_le_iff₀ (sub_pos.mpr hb.2), hXb, neg_sq]
      have : (∫ s in b..T, u s ^ 2) = (∫ s in a..T, u s ^ 2) - ∫ s in a..b, u s ^ 2 := by
        linarith
      rw [this, mul_comm] at hcs
      exact hcs
  have := (hF.add hR).sub_const (X a ^ 2 / (T - a))
  rw [add_zero] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  exact (identity_I hb.1 hb.2 (hu.mono_set (hsub b hb).1) (hu2.mono_set (hsub b hb).1) hX).symm

/-! ## Step 1: both sides of the value (unconditional form, time 0) -/

/-- Jensen for the certainty equivalent. -/
theorem mean_le_ce {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {C : Ω → ℝ} {α : ℝ} (hα : 0 < α) (hC : Integrable C μ)
    (hE : Integrable (fun ω => exp (α * C ω)) μ) :
    ∫ ω, C ω ∂μ ≤ log (∫ ω, exp (α * C ω) ∂μ) / α := by
  set m := ∫ ω, C ω ∂μ with hm
  have hlin : Integrable (fun ω => exp (α * m) * (1 + α * (C ω - m))) μ :=
    ((integrable_const 1).add ((hC.sub (integrable_const m)).const_mul α)).const_mul _
  have h1 : ∫ ω, exp (α * m) * (1 + α * (C ω - m)) ∂μ ≤ ∫ ω, exp (α * C ω) ∂μ := by
    refine integral_mono hlin hE fun ω => ?_
    have e : exp (α * C ω) = exp (α * m) * exp (α * (C ω - m)) := by
      rw [← Real.exp_add]; ring_nf
    simp only [e]
    refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
    linarith [add_one_le_exp (α * (C ω - m))]
  have h2 : ∫ ω, exp (α * m) * (1 + α * (C ω - m)) ∂μ = exp (α * m) := by
    have h3 : Integrable (fun ω => α * (C ω - m)) μ := (hC.sub (integrable_const m)).const_mul α
    rw [MeasureTheory.integral_const_mul, integral_add (integrable_const 1) h3,
      MeasureTheory.integral_const_mul, integral_sub hC (integrable_const m)]
    simp [hm]
  rw [h2] at h1
  have h3 := Real.log_le_log (exp_pos _) h1
  rw [Real.log_exp] at h3
  rw [le_div_iff₀ hα, mul_comm]; exact h3

/-- Step 1. `line i` is `lam x_i x / T`, `D` stands for `∫ Δ^2`. Hypotheses: each certainty
equivalent is at most `line i + K` (selling at constant speed), and the expected total cost is
at least `∑ line + lam E D - K` (sum of costs and identity (I)). -/
theorem value_two_sided {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n : ℕ} (C : Fin n → Ω → ℝ) (α : Fin n → ℝ) (hα : ∀ i, 0 < α i)
    (hC : ∀ i, Integrable (C i) μ) (hE : ∀ i, Integrable (fun ω => exp (α i * C i ω)) μ)
    (line : Fin n → ℝ) (lam K ED : ℝ) (hlam : 0 ≤ lam) (hED : 0 ≤ ED) (hK : 0 ≤ K)
    (hup : ∀ i, log (∫ ω, exp (α i * C i ω) ∂μ) / α i ≤ line i + K)
    (hlow : (∑ i, line i) + lam * ED - K ≤ ∫ ω, ∑ i, C i ω ∂μ) :
    (∀ i, |log (∫ ω, exp (α i * C i ω) ∂μ) / α i - line i| ≤ (n + 1) * K) ∧
      lam * ED ≤ (n + 1) * K := by
  set V := fun i => log (∫ ω, exp (α i * C i ω) ∂μ) / α i with hV
  have hsum : (∑ i, line i) + lam * ED - K ≤ ∑ i, V i := by
    refine hlow.trans ?_
    rw [integral_finsetSum _ (fun i _ => hC i)]
    exact Finset.sum_le_sum fun i _ => mean_le_ce μ (hα i) (hC i) (hE i)
  have hgap : ∀ i, 0 ≤ line i + K - V i := fun i => sub_nonneg.mpr (hup i)
  have htot : ∑ i, (line i + K - V i) = (∑ i, line i) + n * K - ∑ i, V i := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]; simp
  have hbound : ∑ i, (line i + K - V i) ≤ (n + 1) * K - lam * ED := by
    rw [htot]; linarith
  have hnK : 0 ≤ (n : ℝ) * K := mul_nonneg (Nat.cast_nonneg n) hK
  refine ⟨fun i => ?_, ?_⟩
  · have h1 := Finset.single_le_sum (fun j _ => hgap j) (Finset.mem_univ i)
    have h2 := mul_nonneg hlam hED
    have h3 : V i ≤ line i + K := hup i
    change |V i - line i| ≤ (n + 1) * K
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  · have := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => hgap j)
    linarith

/-! ## Step 2: strong convexity plus optimality -/

/-- Step 2. Under the agent's own measure `μ`: if no deviation `s ∈ (0,1]` lowers the value,
then the certainty equivalent of the full deviation is at least `lam E Q`. `D` is assumed
integrable. -/
theorem gap_ge {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {D Q : Ω → ℝ} {α lam : ℝ} (hα : 0 < α) (hlam : 0 ≤ lam) (hQ0 : ∀ ω, 0 ≤ Q ω)
    (hD : Integrable D μ) (hQ : Integrable Q μ)
    (hE : ∀ s ∈ Ioc (0:ℝ) 1, Integrable (fun ω => exp (α * (s * D ω + s ^ 2 * lam * Q ω))) μ)
    (hopt : ∀ s ∈ Ioc (0:ℝ) 1, 1 ≤ ∫ ω, exp (α * (s * D ω + s ^ 2 * lam * Q ω)) ∂μ) :
    lam * ∫ ω, Q ω ∂μ ≤ log (∫ ω, exp (α * (D ω + lam * Q ω)) ∂μ) / α := by
  have h1mem : (1:ℝ) ∈ Ioc (0:ℝ) 1 := ⟨one_pos, le_rfl⟩
  have hE1 : Integrable (fun ω => exp (α * (D ω + lam * Q ω))) μ := by
    simpa using hE 1 h1mem
  set g : ℝ → Ω → ℝ := fun s ω => (exp (α * (s * D ω + s ^ 2 * lam * Q ω)) - 1) / s with hg
  have hlow : ∀ s ∈ Ioc (0:ℝ) 1, ∀ ω, α * D ω ≤ g s ω := by
    intro s hs ω
    rw [hg]
    simp only
    rw [le_div_iff₀ hs.1]
    have h1 := add_one_le_exp (α * (s * D ω + s ^ 2 * lam * Q ω))
    have h2 : 0 ≤ α * (s ^ 2 * lam * Q ω) :=
      mul_nonneg hα.le (mul_nonneg (mul_nonneg (sq_nonneg s) hlam) (hQ0 ω))
    nlinarith
  have hup : ∀ s ∈ Ioc (0:ℝ) 1, ∀ ω, g s ω ≤ exp (α * (D ω + lam * Q ω)) - 1 := by
    intro s hs ω
    rw [hg]
    simp only
    rw [div_le_iff₀ hs.1]
    have h2 : α * (s * D ω + s ^ 2 * lam * Q ω) ≤ s * (α * (D ω + lam * Q ω)) := by
      have h3 : s ^ 2 ≤ s := by nlinarith [hs.1, hs.2]
      have h4 : 0 ≤ α * lam * Q ω := mul_nonneg (mul_nonneg hα.le hlam) (hQ0 ω)
      nlinarith [mul_le_mul_of_nonneg_right h3 h4]
    have hconv := convexOn_exp.2 (mem_univ (α * (D ω + lam * Q ω))) (mem_univ (0:ℝ))
      hs.1.le (sub_nonneg.mpr hs.2) (by ring)
    simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at hconv
    have := (exp_le_exp.mpr h2).trans hconv
    linarith
  -- limit s → 0 by dominated convergence
  set s : ℕ → ℝ := fun k => 1 / ((k:ℝ) + 1) with hs
  have hsmem : ∀ k, s k ∈ Ioc (0:ℝ) 1 := by
    intro k
    have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
    exact ⟨by rw [hs]; positivity, by rw [hs]; simp only; rw [div_le_one (by positivity)]; linarith⟩
  have hs0 : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim : Tendsto (fun k => ∫ ω, g (s k) ω ∂μ) atTop (𝓝 (∫ ω, α * D ω ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun ω => |α * D ω| + |exp (α * (D ω + lam * Q ω)) - 1|) (fun k => ?_)
      ((hD.const_mul α).abs.add (hE1.sub (integrable_const 1)).abs) (fun k => ?_) ?_
    · exact (((hE _ (hsmem k)).sub (integrable_const 1)).div_const _).aestronglyMeasurable
    · refine Eventually.of_forall fun ω => ?_
      rw [Real.norm_eq_abs, abs_le]
      have a := hlow _ (hsmem k) ω
      have b := hup _ (hsmem k) ω
      have c := neg_abs_le (α * D ω)
      have d := le_abs_self (exp (α * (D ω + lam * Q ω)) - 1)
      have e := abs_nonneg (α * D ω)
      have f := abs_nonneg (exp (α * (D ω + lam * Q ω)) - 1)
      exact ⟨by linarith, by linarith⟩
    · refine Eventually.of_forall fun ω => ?_
      have hd : HasDerivAt (fun r => exp (α * (r * D ω + r ^ 2 * lam * Q ω))) (α * D ω) 0 := by
        have h1 : HasDerivAt (fun r : ℝ => α * (r * D ω + r ^ 2 * lam * Q ω)) (α * D ω) 0 := by
          have := (((hasDerivAt_id (0:ℝ)).mul_const (D ω)).add
            (((hasDerivAt_pow 2 (0:ℝ)).mul_const lam).mul_const (Q ω))).const_mul α
          simpa using this
        simpa using h1.exp
      have h2 := hd.tendsto_slope_zero_right
      simp only [zero_add, smul_eq_mul, zero_mul, add_zero, mul_zero, Real.exp_zero,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h2
      have h3 : Tendsto s atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨hs0, Eventually.of_forall fun k => (hsmem k).1⟩
      refine (h2.comp h3).congr fun k => ?_
      simp only [Function.comp, hg]
      rw [inv_mul_eq_div]
  have hge : 0 ≤ ∫ ω, α * D ω ∂μ := by
    refine ge_of_tendsto' hlim fun k => ?_
    have hi : Integrable (fun ω => exp (α * (s k * D ω + s k ^ 2 * lam * Q ω))) μ := hE _ (hsmem k)
    have e : ∫ ω, g (s k) ω ∂μ
        = ((∫ ω, exp (α * (s k * D ω + s k ^ 2 * lam * Q ω)) ∂μ) - 1) / s k := by
      simp only [hg]
      rw [MeasureTheory.integral_div, integral_sub hi (integrable_const 1)]
      simp
    rw [e]
    exact div_nonneg (sub_nonneg.mpr (hopt _ (hsmem k))) (hsmem k).1.le
  -- Jensen
  have hC : Integrable (fun ω => D ω + lam * Q ω) μ := hD.add (hQ.const_mul lam)
  have hj := mean_le_ce μ hα hC hE1
  rw [integral_add hD (hQ.const_mul lam), MeasureTheory.integral_const_mul] at hj
  rw [MeasureTheory.integral_const_mul] at hge
  have : 0 ≤ ∫ ω, D ω ∂μ := nonneg_of_mul_nonneg_right hge hα
  linarith

/-! ## Step 3: the entropy inequality closes -/

theorem entropy_closes {H K C : ℝ} (hH : 0 ≤ H) (h : H ≤ K + H / 2 + C * √H) :
    H ≤ 4 * K + 4 * C ^ 2 := by
  have h1 := Real.sq_sqrt hH
  nlinarith [sq_nonneg (√H - 2 * C)]

/-! ## Step 4: formula (II) forces bounded rates -/

/-- Invert `λ(I+J)`: bounds on `δ_i + Δ` give bounds on `δ_i`. -/
theorem delta_bound {n : ℕ} (δ : Fin n → ℝ) {lam R : ℝ} (hlam : 0 < lam)
    (h : ∀ i, |lam * (δ i + ∑ j, δ j)| ≤ R) (i : Fin n) : |δ i| ≤ 2 * (R / lam) := by
  have hR : 0 ≤ R / lam := div_nonneg ((abs_nonneg _).trans (h i)) hlam.le
  have h' : ∀ k, |δ k + ∑ j, δ j| ≤ R / lam := by
    intro k
    have := h k
    rw [abs_mul, abs_of_pos hlam] at this
    rw [le_div_iff₀ hlam, mul_comm]; exact this
  have hsum : |((n:ℝ) + 1) * ∑ j, δ j| ≤ n * (R / lam) := by
    have e : ((n:ℝ) + 1) * ∑ j, δ j = ∑ k, (δ k + ∑ j, δ j) := by
      rw [Finset.sum_add_distrib]; simp; ring
    rw [e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun k _ => h' k).trans ?_
    simp
  have hD : |∑ j, δ j| ≤ R / lam := by
    have hn : (0:ℝ) < n + 1 := by positivity
    rw [abs_mul, abs_of_pos hn] at hsum
    nlinarith
  have := abs_sub (δ i + ∑ j, δ j) (∑ j, δ j)
  rw [add_sub_cancel_right] at this
  linarith [h' i]

/-- If `|δ| ≤ (T - s) Φ'` with `δ = u + X/(T-s)`, then `X/(T-s)` moves by at most `Φ`. -/
theorem ratio_bound {u X Φ φ : ℝ → ℝ} {t T X0 : ℝ} (ht : 0 ≤ t) (htT : t < T)
    (hu : IntervalIntegrable u volume 0 t) (hX : ∀ s, X s = X0 + ∫ r in (0:ℝ)..s, u r)
    (hΦ : ∀ s ∈ Icc 0 t, HasDerivAt Φ (φ s) s) (hφ : IntervalIntegrable φ volume 0 t)
    (hb : ∀ᵐ s, s ∈ Ioo 0 T → |(u s + X s / (T - s)) / (T - s)| ≤ φ s) :
    |X t / (T - t)| ≤ |X 0 / T| + (Φ t - Φ 0) := by
  have h := ratio_eq ht htT hu hX
  simp only [sub_zero] at h
  have hint : ∫ s in (0:ℝ)..t, φ s = Φ t - Φ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (by rwa [uIcc_of_le ht]) hφ
  have hn : ‖∫ s in (0:ℝ)..t, (u s + X s / (T - s)) / (T - s)‖ ≤ ∫ s in (0:ℝ)..t, φ s := by
    refine intervalIntegral.norm_integral_le_of_norm_le ht ?_ hφ
    have hne : ∀ᵐ s : ℝ, s ≠ t := by simp [ae_iff]
    filter_upwards [hb] with s hs hmem
    rw [Real.norm_eq_abs]
    exact hs ⟨hmem.1, lt_of_le_of_lt hmem.2 htT⟩
  rw [Real.norm_eq_abs, ← h, hint] at hn
  have := abs_sub_abs_le_abs_sub (X t / (T - t)) (X 0 / T)
  linarith

/-- Step 4. `δ i s = u i s + X i s/(T-s)`. Formula (II) is the hypothesis `hII`: at a.e. time
`λ(δ_i + Δ) = γ g_i + w_i`, where `w_i = O(√(T-t))` (price noise and drift) and `g_i` (the
conditional mean of the average change of the others' positions) is bounded by any bound on
that change. Conclusion: positions are `O(T-t)` and trading rates are bounded. -/
theorem bounded_rates {n : ℕ} {T γ lam K Bd : ℝ} (hT : 0 < T) (hγ : 0 ≤ γ) (hlam : 0 < lam)
    (hK : 0 ≤ K) (hBd : 0 ≤ Bd) (x : Fin n → ℝ) (u X g w : Fin n → ℝ → ℝ)
    (hu : ∀ i, ∀ b ∈ Ico 0 T, IntervalIntegrable (u i) volume 0 b)
    (hX : ∀ i s, X i s = x i + ∫ r in (0:ℝ)..s, u i r)
    (hXB : ∀ i, ∀ s ∈ Icc 0 T, |X i s| ≤ Bd)
    (hXT : ∀ i, X i T = 0)
    (hII : ∀ᵐ t, t ∈ Ioo 0 T → ∀ i,
      lam * ((u i t + X i t / (T - t)) + ∑ j, (u j t + X j t / (T - t)))
          = γ * g i t + w i t ∧
        |w i t| ≤ K * √(T - t) ∧
        ∀ c : ℝ, (∀ s ∈ Icc t T,
          |(∑ j ∈ Finset.univ.erase i, X j s) - ∑ j ∈ Finset.univ.erase i, X j t| ≤ c) →
          |g i t| ≤ c) :
    ∃ M : ℝ, (∀ i, ∀ t ∈ Icc 0 T, |X i t| ≤ M * (T - t)) ∧
      ∀ᵐ t, t ∈ Ioo 0 T → ∀ i, |u i t| ≤ M := by
  -- bound on the others' positions from a bound on each
  have others : ∀ (i : Fin n) (s t c : ℝ), (∀ j, |X j s| ≤ c) → (∀ j, |X j t| ≤ c) → 0 ≤ c →
      |(∑ j ∈ Finset.univ.erase i, X j s) - ∑ j ∈ Finset.univ.erase i, X j t|
        ≤ n * (2 * c) := by
    intro i s t c hs ht hc
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∀ j ∈ Finset.univ.erase i, |X j s - X j t| ≤ 2 * c := fun j _ => by
      have := abs_sub (X j s) (X j t)
      linarith [hs j, ht j]
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    have := Finset.card_erase_le (a := i) (s := (Finset.univ : Finset (Fin n)))
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  -- Stage 1: δ bounded
  set D1 := 2 * ((γ * (n * (2 * Bd)) + K * √T) / lam) with hD1
  have hD10 : 0 ≤ D1 := by rw [hD1]; positivity
  have s1 : ∀ᵐ t, t ∈ Ioo 0 T → ∀ i, |u i t + X i t / (T - t)| ≤ D1 := by
    filter_upwards [hII] with t ht hmem i
    have hIco : t ∈ Icc (0:ℝ) T := Ioo_subset_Icc_self hmem
    refine delta_bound (fun j => u j t + X j t / (T - t)) hlam (fun k => ?_) i
    obtain ⟨e, hw, hg⟩ := ht hmem k
    have hg' : |g k t| ≤ n * (2 * Bd) := hg _ fun s hs =>
      others k s t Bd (fun j => hXB j s ⟨hmem.1.le.trans hs.1, hs.2⟩) (fun j => hXB j t hIco) hBd
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg hγ]; exact mul_le_mul_of_nonneg_left hg' hγ
    · exact hw.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith [hmem.1])) hK)
  -- logarithmic bound on X/(T-t), hence X = O(√(T-t))
  set A := ∑ j : Fin n, |x j / T| with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hX0 : ∀ i, X i 0 = x i := fun i => by simp [hX i 0]
  have hxA : ∀ i, |X i 0 / T| ≤ A := fun i => by
    rw [hX0 i]
    exact Finset.single_le_sum (fun j _ => abs_nonneg (x j / T)) (Finset.mem_univ i)
  set C2 := A * √T + 2 * D1 * √T with hC2
  have hC20 : 0 ≤ C2 := by rw [hC2]; positivity
  have s2 : ∀ i, ∀ s ∈ Icc 0 T, |X i s| ≤ C2 * √(T - s) := by
    intro i s hs
    rcases lt_or_eq_of_le hs.2 with hsT | hsT
    swap
    · rw [hsT, hXT i]; simp
    have hh : 0 < T - s := sub_pos.mpr hsT
    have hlog := ratio_bound (Φ := fun r => -(D1 * log (T - r))) (φ := fun r => D1 / (T - r))
      hs.1 hsT (hu i s ⟨hs.1, hsT⟩) (hX i)
      (fun r hr => by
        have hr0 : T - r ≠ 0 := (sub_pos.mpr (lt_of_le_of_lt hr.2 hsT)).ne'
        have hd : HasDerivAt (fun q => T - q) (-1) r := by
          simpa using (hasDerivAt_id r).const_sub T
        refine ((hd.log hr0).const_mul D1).fun_neg.congr_deriv ?_
        ring)
      (by
        refine ContinuousOn.intervalIntegrable ?_
        refine continuousOn_const.div (continuousOn_const.sub continuousOn_id) fun r hr => ?_
        rw [uIcc_of_le hs.1] at hr
        exact (sub_pos.mpr (lt_of_le_of_lt hr.2 hsT)).ne')
      (by
        filter_upwards [s1] with r hr hmem
        have hr0 : 0 < T - r := sub_pos.mpr hmem.2
        rw [abs_div, abs_of_pos hr0]
        exact div_le_div_of_nonneg_right (hr hmem i) hr0.le)
    simp only [sub_zero] at hlog
    have hlogle : log T - log (T - s) ≤ 2 * (√T / √(T - s)) := by
      rw [← Real.log_div hT.ne' hh.ne', ← Real.sqrt_div hT.le]
      have h0 : 0 < T / (T - s) := div_pos hT hh
      have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr h0)
      rw [Real.log_sqrt h0.le] at h1
      linarith
    have h2 : |X i s / (T - s)| ≤ A + D1 * (2 * (√T / √(T - s))) := by
      refine hlog.trans (add_le_add (hxA i) ?_)
      have e : -(D1 * log (T - s)) - -(D1 * log T) = D1 * (log T - log (T - s)) := by ring
      rw [e]; exact mul_le_mul_of_nonneg_left hlogle hD10
    rw [abs_div, abs_of_pos hh, div_le_iff₀ hh] at h2
    have hsq := Real.mul_self_sqrt hh.le
    have hpos := Real.sqrt_pos.mpr hh
    have hsT' : √(T - s) ≤ √T := Real.sqrt_le_sqrt (by linarith [hs.1])
    have e : (A + D1 * (2 * (√T / √(T - s)))) * (T - s)
        = A * (√(T - s) * √(T - s)) + 2 * D1 * √T * √(T - s) := by
      rw [hsq]
      field_simp
      linear_combination (-(2 * D1 * √T)) * hsq
    rw [e] at h2
    refine h2.trans ?_
    rw [hC2, add_mul]
    refine add_le_add ?_ le_rfl
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsT' hA0) hpos.le
  -- Stage 2: δ = O(√(T-t))
  set D2 := 2 * ((γ * (n * (2 * C2)) + K) / lam) with hD2
  have hD20 : 0 ≤ D2 := by rw [hD2]; positivity
  have s3 : ∀ᵐ t, t ∈ Ioo 0 T → ∀ i, |u i t + X i t / (T - t)| ≤ D2 * √(T - t) := by
    filter_upwards [hII] with t ht hmem i
    have hIco : t ∈ Icc (0:ℝ) T := Ioo_subset_Icc_self hmem
    have key : ∀ k, |lam * ((u k t + X k t / (T - t)) + ∑ j, (u j t + X j t / (T - t)))|
        ≤ (γ * (n * (2 * C2)) + K) * √(T - t) := by
      intro k
      obtain ⟨e, hw, hg⟩ := ht hmem k
      have hg' : |g k t| ≤ n * (2 * (C2 * √(T - t))) := hg _ fun s hs => by
        refine others k s t _ (fun j => ?_) (fun j => s2 j t hIco)
          (mul_nonneg hC20 (Real.sqrt_nonneg _))
        exact (s2 j s ⟨hmem.1.le.trans hs.1, hs.2⟩).trans
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith [hs.1])) hC20)
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hγ]
      have := mul_le_mul_of_nonneg_left hg' hγ
      nlinarith
    have := delta_bound (fun j => u j t + X j t / (T - t)) hlam key i
    refine this.trans (le_of_eq ?_)
    rw [hD2]; ring
  -- Stage 3: X = O(T-t)
  set M0 := A + 2 * D2 * √T with hM0
  have hM00 : 0 ≤ M0 := by rw [hM0]; positivity
  have s4 : ∀ i, ∀ s ∈ Icc 0 T, |X i s| ≤ M0 * (T - s) := by
    intro i s hs
    rcases lt_or_eq_of_le hs.2 with hsT | hsT
    swap
    · rw [hsT, hXT i]; simp
    have hh : 0 < T - s := sub_pos.mpr hsT
    have hsq := ratio_bound (Φ := fun r => -(2 * D2 * √(T - r))) (φ := fun r => D2 / √(T - r))
      hs.1 hsT (hu i s ⟨hs.1, hsT⟩) (hX i)
      (fun r hr => by
        have hr0 : 0 < T - r := sub_pos.mpr (lt_of_le_of_lt hr.2 hsT)
        have hd : HasDerivAt (fun q => T - q) (-1) r := by
          simpa using (hasDerivAt_id r).const_sub T
        refine ((hd.sqrt hr0.ne').const_mul (2 * D2)).fun_neg.congr_deriv ?_
        have := Real.sqrt_pos.mpr hr0
        field_simp)
      (by
        refine ContinuousOn.intervalIntegrable ?_
        refine continuousOn_const.div ((continuousOn_const.sub continuousOn_id).sqrt) fun r hr => ?_
        rw [uIcc_of_le hs.1] at hr
        exact (Real.sqrt_pos.mpr (sub_pos.mpr (lt_of_le_of_lt hr.2 hsT))).ne')
      (by
        filter_upwards [s3] with r hr hmem
        have hr0 : 0 < T - r := sub_pos.mpr hmem.2
        have hp := Real.sqrt_pos.mpr hr0
        rw [abs_div, abs_of_pos hr0, div_le_div_iff₀ hr0 hp]
        have := mul_le_mul_of_nonneg_right (hr hmem i) hp.le
        rwa [mul_assoc, Real.mul_self_sqrt hr0.le] at this)
    simp only [sub_zero] at hsq
    have h2 : |X i s / (T - s)| ≤ M0 := by
      refine hsq.trans (add_le_add (hxA i) ?_)
      nlinarith [mul_nonneg hD20 (Real.sqrt_nonneg (T - s))]
    rwa [abs_div, abs_of_pos hh, div_le_iff₀ hh] at h2
  refine ⟨M0 + D1, fun i t ht => ?_, ?_⟩
  · exact (s4 i t ht).trans
      (mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr ht.2))
  · filter_upwards [s1] with t ht hmem i
    have hh : 0 < T - t := sub_pos.mpr hmem.2
    have h1 := ht hmem i
    have h2 : |X i t / (T - t)| ≤ M0 := by
      rw [abs_div, abs_of_pos hh, div_le_iff₀ hh]
      exact s4 i t (Ioo_subset_Icc_self hmem)
    have := abs_sub (u i t + X i t / (T - t)) (X i t / (T - t))
    rw [add_sub_cancel_right] at this
    linarith

/-! ## Step 5: contraction and backward stepping -/

/-- `q ≥ 0` is the size of `u - u*(t,X)`. If on every short interval left of a time after
which `q` vanishes a bound `η` for `q` improves to `(K h + K h^{3/2}) η`, then `q = 0`. -/
theorem backward_zero {T K B : ℝ} (hT : 0 ≤ T) (hK : 0 ≤ K) (q : ℝ → ℝ)
    (hq0 : ∀ t, 0 ≤ q t) (hqB : ∀ t ∈ Icc 0 T, q t ≤ B) (hqT : q T = 0)
    (step : ∀ τ ∈ Icc 0 T, ∀ h, 0 < h → h ≤ 1 → ∀ η, 0 ≤ η →
      (∀ s ∈ Icc τ T, q s = 0) → (∀ s ∈ Icc (max 0 (τ - h)) τ, q s ≤ η) →
      ∀ t ∈ Icc (max 0 (τ - h)) τ, q t ≤ (K * h + K * (h * √h)) * η) :
    ∀ t ∈ Icc 0 T, q t = 0 := by
  set h := min 1 (1 / (4 * K + 1)) with hh
  have hh0 : 0 < h := lt_min one_pos (by positivity)
  have hh1 : h ≤ 1 := min_le_left _ _
  have hfac : K * h + K * (h * √h) ≤ 1 / 2 := by
    have hs : √h ≤ 1 := Real.sqrt_le_one.mpr hh1
    have h1 : h * √h ≤ h := by
      have := mul_le_mul_of_nonneg_left hs hh0.le; linarith
    have h2 : h * (4 * K + 1) ≤ 1 := by
      have := min_le_right (1:ℝ) (1 / (4 * K + 1))
      rwa [← hh, le_div_iff₀ (by positivity)] at this
    have := mul_le_mul_of_nonneg_left h1 hK
    nlinarith
  have zero_step : ∀ τ ∈ Icc 0 T, (∀ s ∈ Icc τ T, q s = 0) →
      ∀ t ∈ Icc (max 0 (τ - h)) τ, q t = 0 := by
    intro τ hτ hz t ht
    have hB0 : 0 ≤ B := (hq0 0).trans (hqB 0 ⟨le_rfl, hT⟩)
    have bound : ∀ k : ℕ, ∀ s ∈ Icc (max 0 (τ - h)) τ, q s ≤ B * (1/2) ^ k := by
      intro k
      induction k with
      | zero =>
        intro s hs
        simpa using hqB s ⟨(le_max_left _ _).trans hs.1, hs.2.trans hτ.2⟩
      | succ k ih =>
        intro s hs
        have hη : 0 ≤ B * (1/2 : ℝ) ^ k := mul_nonneg hB0 (by positivity)
        have := step τ hτ h hh0 hh1 _ hη hz ih s hs
        refine this.trans ?_
        rw [pow_succ]
        calc (K * h + K * (h * √h)) * (B * (1/2) ^ k)
            ≤ (1/2) * (B * (1/2) ^ k) := mul_le_mul_of_nonneg_right hfac hη
          _ = B * ((1/2) ^ k * (1/2)) := by ring
    have hlim : Tendsto (fun k : ℕ => B * (1/2 : ℝ) ^ k) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num)
        (by norm_num)).const_mul B
    exact le_antisymm (ge_of_tendsto' hlim fun k => bound k t ht) (hq0 t)
  have ind : ∀ k : ℕ, ∀ s ∈ Icc (max 0 (T - k * h)) T, q s = 0 := by
    intro k
    induction k with
    | zero =>
      intro s hs
      have h1 : T ≤ s := by
        have := (le_max_right (0:ℝ) _).trans hs.1
        simpa using this
      rw [le_antisymm hs.2 h1, hqT]
    | succ k ih =>
      intro s hs
      set τ := max 0 (T - k * h) with hτ
      have hτmem : τ ∈ Icc 0 T :=
        ⟨le_max_left _ _, max_le hT (by
          have := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hh0.le; linarith)⟩
      rcases le_or_gt τ s with hc | hc
      · exact ih s ⟨hc, hs.2⟩
      · refine zero_step τ hτmem ih s ⟨?_, hc.le⟩
        refine max_le ((le_max_left _ _).trans hs.1) ?_
        have h1 := (le_max_right (0:ℝ) _).trans hs.1
        have h2 : T - k * h ≤ τ := le_max_right _ _
        push_cast at h1
        have h3 : τ - h ≤ s := by
          rcases max_cases (0:ℝ) (T - k * h) with ⟨e, _⟩ | ⟨e, _⟩
          · have := (le_max_left (0:ℝ) _).trans hs.1
            rw [hτ, e]; linarith
          · rw [hτ, e]; linarith
        exact h3
  obtain ⟨k, hk⟩ := exists_nat_ge (T / h)
  intro t ht
  refine ind k t ⟨max_le ht.1 ?_, ht.2⟩
  rw [div_le_iff₀ hh0] at hk
  linarith [ht.1]

/-! ## Step 5: the short-horizon estimate for the deterministic boundary value problem -/

/-- A function with zero boundary values and bounded second derivative is small. -/
theorem zero_bvp_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Z V W : ℝ → E) {h M : ℝ} (hh : 0 < h)
    (hZ : ∀ s ∈ Icc 0 h, HasDerivAt Z (V s) s) (hV : ∀ s ∈ Icc 0 h, HasDerivAt V (W s) s)
    (hW : ∀ s ∈ Icc 0 h, ‖W s‖ ≤ M) (h0 : Z 0 = 0) (h1 : Z h = 0) :
    ‖V 0‖ ≤ M * h ∧ (∀ s ∈ Icc 0 h, ‖V s‖ ≤ 2 * M * h) ∧
      ∀ s ∈ Icc 0 h, ‖Z s‖ ≤ 2 * M * h ^ 2 := by
  have h00 : (0:ℝ) ∈ Icc 0 h := ⟨le_rfl, hh.le⟩
  have hM : 0 ≤ M := (norm_nonneg _).trans (hW 0 h00)
  have hVd : ∀ s ∈ Icc 0 h, ‖V s - V 0‖ ≤ M * h := by
    intro s hs
    have := (convex_Icc 0 h).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r hr => (hV r hr).hasDerivWithinAt) hW h00 hs
    refine this.trans (mul_le_mul_of_nonneg_left ?_ hM)
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hs.1]; exact hs.2
  have hg := (convex_Icc 0 h).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => Z s - s • V 0) (f' := fun s => V s - V 0) (C := M * h)
    (fun r hr => by
      have := (hZ r hr).fun_sub ((hasDerivAt_id r).smul_const (V 0))
      simp only [id_eq, one_smul] at this
      exact this.hasDerivWithinAt)
    hVd h00 (⟨hh.le, le_rfl⟩ : h ∈ Icc (0:ℝ) h)
  simp only [h0, h1, zero_smul, sub_zero, zero_sub, norm_neg, norm_smul,
    Real.norm_eq_abs, abs_of_pos hh] at hg
  have hV0 : ‖V 0‖ ≤ M * h := by
    exact le_of_mul_le_mul_left (by linarith) hh
  have hVs : ∀ s ∈ Icc 0 h, ‖V s‖ ≤ 2 * M * h := by
    intro s hs
    have := norm_le_norm_add_norm_sub' (V s) (V 0)
    linarith [hVd s hs]
  refine ⟨hV0, hVs, fun s hs => ?_⟩
  have := (convex_Icc 0 h).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r hr => (hZ r hr).hasDerivWithinAt) hVs h00 hs
  rw [h0, sub_zero, sub_zero, Real.norm_eq_abs, abs_of_nonneg hs.1] at this
  refine this.trans ?_
  have := mul_le_mul_of_nonneg_left hs.2 (show 0 ≤ 2 * M * h by positivity)
  nlinarith

/-- For `X'' = F(s, X, X')` with `‖F‖ ≤ C (‖X‖ + ‖X'‖ + 1)`, `X 0 = y`, `X h = 0` and short `h`,
the initial rate is `-y/h + O(‖y‖ + h)`. Existence and uniqueness are not claimed here. -/
theorem short_horizon {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X V : ℝ → E) (F : ℝ → E → E → E) (y : E) {h C : ℝ} (hh : 0 < h) (hC : 0 ≤ C)
    (hsmall : 4 * C * (h ^ 2 + h) ≤ 1 / 2)
    (hF : ∀ s a v, ‖F s a v‖ ≤ C * (‖a‖ + ‖v‖ + 1))
    (hX : ∀ s ∈ Icc 0 h, HasDerivAt X (V s) s)
    (hV : ∀ s ∈ Icc 0 h, HasDerivAt V (F s (X s) (V s)) s)
    (h0 : X 0 = y) (h1 : X h = 0) :
    ‖V 0 + h⁻¹ • y‖ ≤ 2 * C * (‖y‖ + h * ‖y‖ + h) := by
  set W := fun s => F s (X s) (V s) with hWd
  have h00 : (0:ℝ) ∈ Icc 0 h := ⟨le_rfl, hh.le⟩
  -- a bound for W exists because X and V are continuous on a compact interval
  have hXc : ContinuousOn X (Icc 0 h) := fun s hs => (hX s hs).continuousAt.continuousWithinAt
  have hVc : ContinuousOn V (Icc 0 h) := fun s hs => (hV s hs).continuousAt.continuousWithinAt
  obtain ⟨a, ha⟩ := (isCompact_Icc.image_of_continuousOn hXc.norm).bddAbove
  obtain ⟨b, hb⟩ := (isCompact_Icc.image_of_continuousOn hVc.norm).bddAbove
  have hWbd : BddAbove ((fun s => ‖W s‖) '' Icc 0 h) := by
    refine ⟨C * (a + b + 1), ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    refine (hF _ _ _).trans (mul_le_mul_of_nonneg_left ?_ hC)
    have h2 := ha (mem_image_of_mem (fun r => ‖X r‖) hs)
    have h3 := hb (mem_image_of_mem (fun r => ‖V r‖) hs)
    linarith
  set M := sSup ((fun s => ‖W s‖) '' Icc 0 h) with hMd
  have hWM : ∀ s ∈ Icc 0 h, ‖W s‖ ≤ M := fun s hs => le_csSup hWbd (mem_image_of_mem _ hs)
  have hM : 0 ≤ M := (norm_nonneg _).trans (hWM 0 h00)
  -- subtract the straight line
  set Z := fun s => X s - (1 - s / h) • y with hZd
  set Zd := fun s => V s + h⁻¹ • y with hZdd
  have hZ : ∀ s ∈ Icc 0 h, HasDerivAt Z (Zd s) s := by
    intro s hs
    have hl : HasDerivAt (fun r : ℝ => 1 - r / h) (-h⁻¹) s := by
      simpa using ((hasDerivAt_id s).div_const h).const_sub 1
    refine ((hX s hs).fun_sub (hl.smul_const y)).congr_deriv ?_
    rw [hZdd, neg_smul, sub_neg_eq_add]
  have hZ' : ∀ s ∈ Icc 0 h, HasDerivAt Zd (W s) s := fun s hs => (hV s hs).add_const _
  have hb0 : Z 0 = 0 := by simp [hZd, h0]
  have hb1 : Z h = 0 := by simp [hZd, h1, hh.ne']
  obtain ⟨e0, eV, eZ⟩ := zero_bvp_bound Z Zd W hh hZ hZ' hWM hb0 hb1
  have hMle : M ≤ C * (‖y‖ + ‖y‖ / h + 1) + C * (2 * h ^ 2 + 2 * h) * M := by
    refine csSup_le ⟨_, mem_image_of_mem _ h00⟩ ?_
    rintro _ ⟨s, hs, rfl⟩
    refine (hF _ _ _).trans ?_
    have hXs : ‖X s‖ ≤ ‖y‖ + 2 * M * h ^ 2 := by
      have e : X s = Z s + (1 - s / h) • y := by simp [hZd]
      have h2 : ‖(1 - s / h) • y‖ ≤ ‖y‖ := by
        have h3 : 0 ≤ s / h := div_nonneg hs.1 hh.le
        have h4 : s / h ≤ 1 := (div_le_one hh).mpr hs.2
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
        exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
      rw [e]
      exact (norm_add_le _ _).trans (by linarith [eZ s hs])
    have hVs : ‖V s‖ ≤ ‖y‖ / h + 2 * M * h := by
      have e : V s = Zd s - h⁻¹ • y := by simp [hZdd]
      have h2 : ‖h⁻¹ • y‖ = ‖y‖ / h := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh), inv_mul_eq_div]
      rw [e]
      exact (norm_sub_le _ _).trans (by rw [h2]; linarith [eV s hs])
    have := mul_le_mul_of_nonneg_left (show ‖X s‖ + ‖V s‖ + 1
      ≤ (‖y‖ + 2 * M * h ^ 2) + (‖y‖ / h + 2 * M * h) + 1 by linarith) hC
    refine this.trans (le_of_eq ?_)
    ring
  have hM2 : M ≤ 2 * C * (‖y‖ + ‖y‖ / h + 1) := by
    have h2 : C * (2 * h ^ 2 + 2 * h) ≤ 1 / 2 := by
      have := mul_nonneg hC (add_nonneg (sq_nonneg h) hh.le)
      nlinarith
    have := mul_le_mul_of_nonneg_right h2 hM
    linarith
  refine e0.trans ((mul_le_mul_of_nonneg_right hM2 hh.le).trans (le_of_eq ?_))
  field_simp
  ring

end CARA

#print axioms CARA.sum_cost
#print axioms CARA.hasDerivAt_cross
#print axioms CARA.identity_I
#print axioms CARA.identity_I_lim
#print axioms CARA.value_two_sided
#print axioms CARA.gap_ge
#print axioms CARA.entropy_closes
#print axioms CARA.bounded_rates
#print axioms CARA.backward_zero
#print axioms CARA.short_horizon
