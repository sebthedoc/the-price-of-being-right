import Mathlib

/-!
# Result 14: More correction can keep a price wrong that would have come right by itself

Machine-checked formalization of Section 5 of *Can more correction keep a price wrong?*
(`5-keep.tex`):

1. **Theorem 5.1 (`z:thm:keep`)** — Ample lasting correctors holding error at `e₀`.
   - General barrier invariance lemma `invariance_ge_of_deriv_pos_at_boundary`
     for any `C¹` function `F` with `F 0 ≥ F_star` and `F t = F_star → F' t > 0`.
   - Exact closed-form solution & positive invariance of `V t ≤ ρ e₀` under
     `V' = η₀ - ω V` (and linear special case `V' = κ e₀ - ω V`).
   - Exact positive invariance of `F t ≥ (1 + ρ) e₀` and `F t - V t ≥ e₀` for all `t ≥ 0`
     under both the general `G(e₀) > a` hypothesis and the linear ODE system.

2. **Theorem 5.2 (`z:thm:boom`)** — Every analytic step directly proved in Lean:
   - Step 1 (`step1_s_deriv`, `step1_g_deriv`, `step1_s_zero_pos`, `step1_standing_error`):
     Exact change of variables `s = V / e`, `g = γ (1 - F)`, `ν = a - ω > 0` yielding
     `s' = (1 + s)(κ + ν s) - g s` and `g' = (γ - g)(a - g / (1 + s))`.
   - Step 2 (`step2_dulac_divergence`):
     Exact Dulac weight `W(s, g) = s^α (1 + s)^(-1-α) (γ - g)^(α-1)` and exact
     weighted-divergence identity
     `(1 / W) [∂_s(W s') + ∂_g(W g')] = D(s) = ν(1 + s) - γ/(1 + s) + α(κ/s - ω)`.
   - Step 3 (`step3_psi_strictConvexOn`, `step3_psi_tangent_excess`, `step3_psi_star_eq`,
     `step3_psi_star_nonneg_iff`, `step3_alpha_pos`, `step3_sD_ge_psi_star`,
     `step3_D_nonneg`, `step3_D_pos_of_ne`):
     Strict convexity of `ψ(s) = ν s (1 + s) - γ s / (1 + s)`, exact tangent-excess
     factorization, choice `α = ψ'(s*) / ω > 0` at `s* = κ / ω`, and
     `s D(s) ≥ ψ(s*) ≥ 0` iff `n ≤ n₀² (1 - ω / a)`, strictly positive for `s ≠ s*`.
   - Step 4 (`step4_riccati_blowup_bound`):
     Explicit Riccati comparison `s' ≥ (ν/2) s²` for `s ≥ 2γ/ν` giving the exact
     finite-time survival bound `t - t₀ < 2 / (ν * s(t₀))`.
   - Step 5 (`step5_jacobian_det`, `step5_jacobian_trace`, `step5_standing_error_repels`):
     Exact 2×2 Jacobian at `(s*, a n₀)` with `det = ω(γ - a n₀) > 0` and
     `trace = (ν n₀² - γ) / n₀ ≥ 0` (strictly positive when `n < n₀²(1 - ω/a)`).
   - Step 6 (`step6_nonreturn_linear`, `step6_nonreturn_general`, `step6_e_deriv_at_zero`):
     Non-return after `e = 0` when `ω < a`.

   *Note on planar ODE bridges*: Green's theorem (used in Step 4 of `5-keep.tex` to exclude
   closed orbits and boundary loops from `W D > 0`) and the Poincaré–Bendixson theorem (used
   in Step 5 of `5-keep.tex` to conclude bounded orbits converge to a rest point) are classical
   planar ODE theorems not currently imported as theorems in Mathlib v4.36.0; we do NOT add any
   custom axioms for them, and instead prove every analytic ingredient of Theorem 5.2 directly.

3. **Proposition 5.3 (`z:prop:drain`)**:
   - Exact exponential drain solution `w t = w 0 * exp (-δ t)`.
   - Exact threshold equivalence `Lw₀ * exp (-δ t) ≥ x* ↔ t ≤ (1/δ) ln(Lw₀ / x*)`
     (and strict version).

4. **Concrete nonvacuous witness** (`a = 1/2, κ = 3/10, ω = 1/10, v = 20, n₀ = 4, n = 6, e₀ = 1/2`),
   proving all inequalities and instantiating Theorems 5.1 and 5.2 directly.
-/

noncomputable section

namespace Result14

open Real Set Filter Topology

/-! ## Section 1: Theorem 5.1 (`z:thm:keep`) — Ample lasting correctors -/

/-- Elementary barrier lemma: if `F` is differentiable on `[0, ∞)`, starts at or above `F_star`,
and has strictly positive derivative whenever it touches `F_star`, then `F t ≥ F_star` for all
`t ≥ 0`. -/
theorem invariance_ge_of_deriv_pos_at_boundary {F F' : ℝ → ℝ} {F_star : ℝ}
    (hderiv : ∀ t ≥ 0, HasDerivAt F (F' t) t)
    (h0 : F_star ≤ F 0)
    (hbarrier : ∀ t ≥ 0, F t = F_star → 0 < F' t) :
    ∀ t ≥ 0, F_star ≤ F t := by
  intro t ht
  by_contra hlt
  push Not at hlt
  have hcont : ContinuousOn F (Icc 0 t) := fun s hs =>
    (hderiv s hs.1).continuousAt.continuousWithinAt
  let S : Set ℝ := {s ∈ Icc 0 t | F_star ≤ F s}
  have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, ht⟩, h0⟩
  have hS_bdd : BddAbove S := ⟨t, fun s hs => hs.1.2⟩
  have hS_closed : IsClosed S := by
    have : S = Icc 0 t ∩ F ⁻¹' Ici F_star := rfl
    rw [this]
    exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  set t₀ : ℝ := sSup S
  have ht₀_mem : t₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have ht₀_ge : 0 ≤ t₀ := ht₀_mem.1.1
  have ht₀_le : t₀ ≤ t := ht₀_mem.1.2
  have ht₀_F_ge : F_star ≤ F t₀ := ht₀_mem.2
  have ht₀_lt : t₀ < t := lt_of_le_of_ne ht₀_le (fun h => by rw [h] at ht₀_F_ge; linarith)
  have ht₀_F_eq : F t₀ = F_star := by
    apply le_antisymm _ ht₀_F_ge
    by_contra hgt
    push Not at hgt
    have hcont_t₀ : ContinuousAt F t₀ := (hderiv t₀ ht₀_ge).continuousAt
    have hmem : ∀ᶠ s in 𝓝 t₀, F_star < F s :=
      hcont_t₀.eventually (lt_mem_nhds hgt)
    rw [Metric.eventually_nhds_iff] at hmem
    rcases hmem with ⟨ε, hε_pos, hε⟩
    set s := t₀ + min (ε / 2) ((t - t₀) / 2)
    have hmin_pos : 0 < min (ε / 2) ((t - t₀) / 2) := lt_min (by linarith) (by linarith)
    have hs_mem_Icc : s ∈ Icc 0 t := ⟨by linarith, by
      have : min (ε / 2) ((t - t₀) / 2) ≤ (t - t₀) / 2 := min_le_right _ _
      linarith⟩
    have hs_dist : dist s t₀ < ε := by
      rw [Real.dist_eq, abs_of_pos (by linarith)]
      have : min (ε / 2) ((t - t₀) / 2) ≤ ε / 2 := min_le_left _ _
      linarith
    have hs_S : s ∈ S := ⟨hs_mem_Icc, (hε hs_dist).le⟩
    have hs_le : s ≤ t₀ := le_csSup hS_bdd hs_S
    linarith
  have hd_pos : 0 < F' t₀ := hbarrier t₀ ht₀_ge ht₀_F_eq
  have hslope := (hderiv t₀ ht₀_ge).tendsto_slope_zero_right
  have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h⁻¹ • (F (t₀ + h) - F t₀) :=
    hslope.eventually (lt_mem_nhds hd_pos)
  rcases Metric.mem_nhdsWithin_iff.mp hev with ⟨δ, hδ_pos, hδ⟩
  set h := min (δ / 2) (t - t₀)
  have hh_pos : 0 < h := lt_min (by linarith) (by linarith)
  have hh_mem : h ∈ Metric.ball (0 : ℝ) δ ∩ Ioi 0 := by
    refine ⟨?_, hh_pos⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hh_pos]
    have : h ≤ δ / 2 := min_le_left _ _
    linarith
  have hpos_slope : 0 < h⁻¹ * (F (t₀ + h) - F t₀) := by
    simpa [smul_eq_mul] using hδ hh_mem
  have hF_gt : F t₀ < F (t₀ + h) := by
    have : 0 < F (t₀ + h) - F t₀ := (mul_pos_iff_of_pos_left (inv_pos.mpr hh_pos)).mp hpos_slope
    linarith
  have hs_in_S : t₀ + h ∈ S := by
    refine ⟨⟨by linarith, ?_⟩, ?_⟩
    · have : h ≤ t - t₀ := min_le_right _ _
      linarith
    · linarith
  have hs_le_t₀ : t₀ + h ≤ t₀ := le_csSup hS_bdd hs_in_S
  linarith

/-- Exact solution of the linear supply ODE `V'(t) = η₀ - ω * V(t)`:
`V(t) = η₀ / ω + (V(0) - η₀ / ω) * exp(-ω * t)`. -/
theorem supply_ode_closed_form {V : ℝ → ℝ} {η₀ ω : ℝ}
    (hω : 0 < ω)
    (hV : ∀ t ≥ 0, HasDerivAt V (η₀ - ω * V t) t) :
    ∀ t ≥ 0, V t = η₀ / ω + (V 0 - η₀ / ω) * Real.exp (-ω * t) := by
  let h : ℝ → ℝ := fun t => Real.exp (ω * t) * (V t - η₀ / ω)
  have hderiv : ∀ t ≥ 0, HasDerivAt h 0 t := by
    intro t ht
    have h1 : HasDerivAt (fun s => Real.exp (ω * s)) (Real.exp (ω * t) * ω) t := by
      have := (hasDerivAt_id t).const_mul ω
      simpa [mul_comm] using this.exp
    have h2 : HasDerivAt (fun s => V s - η₀ / ω) (η₀ - ω * V t) t :=
      (hV t ht).sub_const (η₀ / ω)
    have hprod := h1.mul h2
    convert hprod using 1
    field_simp [hω.ne']
    ring
  intro t ht
  have hconst : h t = h 0 := by
    exact (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero
      (fun s hs => (hderiv s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [(hderiv s hs).hasFDerivAt.hasFDerivWithinAt.fderivWithin
          (uniqueDiffOn_Ici 0 s hs)]
        ext; simp)
      ht (by simp : (0 : ℝ) ∈ Ici 0)
  change Real.exp (ω * t) * (V t - η₀ / ω) = Real.exp (ω * 0) * (V 0 - η₀ / ω) at hconst
  simp only [mul_zero, Real.exp_zero, one_mul] at hconst
  have hsolve : V t - η₀ / ω = (V 0 - η₀ / ω) * Real.exp (-ω * t) := by
    have := congr_arg (fun x => x * Real.exp (-ω * t)) hconst
    rw [mul_comm (Real.exp (ω * t)), mul_assoc, ← Real.exp_add] at this
    have hzero : ω * t + -ω * t = 0 := by ring
    rw [hzero, Real.exp_zero, mul_one] at this
    exact this
  linarith

/-- Supply drag stays bounded above by `ρ * e₀ = η₀ / ω` whenever it starts there. -/
theorem supply_upper_bound {V : ℝ → ℝ} {η₀ ω ρ e₀ : ℝ}
    (hω : 0 < ω) (hρ : ρ * e₀ = η₀ / ω)
    (hV : ∀ t ≥ 0, HasDerivAt V (η₀ - ω * V t) t)
    (hV0 : V 0 ≤ ρ * e₀) :
    ∀ t ≥ 0, V t ≤ ρ * e₀ := by
  intro t ht
  have hcf := supply_ode_closed_form hω hV t ht
  rw [hcf, ← hρ]
  have hexp_pos : 0 < Real.exp (-ω * t) := Real.exp_pos _
  have : (V 0 - ρ * e₀) * Real.exp (-ω * t) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) hexp_pos.le
  linarith

/-- **Theorem 5.1 (`z:thm:keep`), general form**:
Given `dV/dt = η₀ - ω V` with `ρ e₀ = η₀ / ω` and `dF/dt = f(F)` with
`f((1 + ρ) e₀) = (1 + ρ) e₀ * (G_e0 - a)` and `G_e0 > a`, if at `t = 0` we have
`F 0 ≥ (1 + ρ) e₀` and `V 0 ≤ ρ e₀`, then for all `t ≥ 0`:
`F t ≥ (1 + ρ) e₀`, `V t ≤ ρ e₀`, and hence `F t - V t ≥ e₀`. -/
theorem theorem_5_1_keep_general {F V f : ℝ → ℝ} {η₀ ω ρ e₀ G_e0 a : ℝ}
    (hω : 0 < ω) (hρ : ρ * e₀ = η₀ / ω)
    (hpos_Fstar : 0 < (1 + ρ) * e₀)
    (hG : a < G_e0)
    (hf_at : f ((1 + ρ) * e₀) = ((1 + ρ) * e₀) * (G_e0 - a))
    (hF : ∀ t ≥ 0, HasDerivAt F (f (F t)) t)
    (hV : ∀ t ≥ 0, HasDerivAt V (η₀ - ω * V t) t)
    (hF0 : (1 + ρ) * e₀ ≤ F 0)
    (hV0 : V 0 ≤ ρ * e₀) :
    ∀ t ≥ 0, (1 + ρ) * e₀ ≤ F t ∧ V t ≤ ρ * e₀ ∧ e₀ ≤ F t - V t := by
  have hF_inv : ∀ t ≥ 0, (1 + ρ) * e₀ ≤ F t :=
    invariance_ge_of_deriv_pos_at_boundary hF hF0 (fun t _ hFt => by
      rw [hFt, hf_at]
      exact mul_pos hpos_Fstar (by linarith))
  have hV_inv : ∀ t ≥ 0, V t ≤ ρ * e₀ := supply_upper_bound hω hρ hV hV0
  intro t ht
  refine ⟨hF_inv t ht, hV_inv t ht, ?_⟩
  linarith [hF_inv t ht, hV_inv t ht]

/-- **Theorem 5.1 (`z:thm:keep`), linear system**:
With `dF/dt = γ e₀ (1 - F / v) - a F` and `dV/dt = κ e₀ - ω V`, `ρ = κ / ω`,
`G(e₀) = (γ / (1 + ρ)) * (1 - (1 + ρ) e₀ / v) > a`, starting at
`F 0 ≥ (1 + ρ) e₀` and `V 0 ≤ ρ e₀` preserves `F t ≥ (1 + ρ) e₀`, `V t ≤ ρ e₀`,
and `F t - V t ≥ e₀` for all `t ≥ 0`. -/
theorem theorem_5_1_keep_linear {F V : ℝ → ℝ} {a γ κ ω v e₀ : ℝ}
    (hω : 0 < ω) (he₀ : 0 < e₀) (hκ : 0 < κ)
    (hG : a < (γ / (1 + κ / ω)) * (1 - (1 + κ / ω) * e₀ / v))
    (hF : ∀ t ≥ 0, HasDerivAt F (γ * e₀ * (1 - F t / v) - a * F t) t)
    (hV : ∀ t ≥ 0, HasDerivAt V (κ * e₀ - ω * V t) t)
    (hF0 : (1 + κ / ω) * e₀ ≤ F 0)
    (hV0 : V 0 ≤ (κ / ω) * e₀) :
    ∀ t ≥ 0, (1 + κ / ω) * e₀ ≤ F t ∧ V t ≤ (κ / ω) * e₀ ∧ e₀ ≤ F t - V t := by
  set ρ := κ / ω
  have hρ_pos : 0 < ρ := div_pos hκ hω
  have h1ρ_pos : 0 < 1 + ρ := by linarith
  have hFstar_pos : 0 < (1 + ρ) * e₀ := mul_pos h1ρ_pos he₀
  have hρ_eq : ρ * e₀ = (κ * e₀) / ω := by simp [ρ]; ring
  let f : ℝ → ℝ := fun x => γ * e₀ * (1 - x / v) - a * x
  have hf_at : f ((1 + ρ) * e₀) =
      ((1 + ρ) * e₀) * ((γ / (1 + ρ)) * (1 - (1 + ρ) * e₀ / v) - a) := by
    dsimp [f]
    field_simp [h1ρ_pos.ne']
  exact theorem_5_1_keep_general hω hρ_eq hFstar_pos hG hf_at hF hV hF0 hV0

/-! ## Section 2: Theorem 5.2 (`z:thm:boom`) — Every analytic step -/

/-- Step 1: Exact ODE for `s = V / (F - V)` in rescaled units (`v = 1`). -/
theorem step1_s_deriv {F V : ℝ → ℝ} {a γ κ ω t : ℝ}
    (he : F t - V t ≠ 0)
    (hF : HasDerivAt F (γ * (F t - V t) * (1 - F t) - a * F t) t)
    (hV : HasDerivAt V (κ * (F t - V t) - ω * V t) t) :
    HasDerivAt (fun τ => V τ / (F τ - V τ))
      ((1 + V t / (F t - V t)) * (κ + (a - ω) * (V t / (F t - V t))) -
        (γ * (1 - F t)) * (V t / (F t - V t))) t := by
  have he_deriv : HasDerivAt (fun τ => F τ - V τ)
      ((γ * (F t - V t) * (1 - F t) - a * F t) - (κ * (F t - V t) - ω * V t)) t :=
    hF.sub hV
  have hq := hV.div he_deriv he
  convert hq using 1
  field_simp [he]
  ring

/-- Step 1: Exact ODE for `g = γ (1 - F)` in rescaled units (`v = 1`). -/
theorem step1_g_deriv {F V : ℝ → ℝ} {a γ t : ℝ}
    (hF_ne : F t ≠ 0) (he_ne : F t - V t ≠ 0)
    (hF : HasDerivAt F (γ * (F t - V t) * (1 - F t) - a * F t) t) :
    HasDerivAt (fun τ => γ * (1 - F τ))
      ((γ - γ * (1 - F t)) * (a - (γ * (1 - F t)) / (1 + V t / (F t - V t)))) t := by
  have h1 : HasDerivAt (fun τ => 1 - F τ) (-(γ * (F t - V t) * (1 - F t) - a * F t)) t := by
    have := (hasDerivAt_const t (1 : ℝ)).sub hF
    convert this using 1
    ring
  have h2 := h1.const_mul γ
  convert h2 using 1
  have h1s : 1 + V t / (F t - V t) = F t / (F t - V t) := by
    field_simp [he_ne]
    ring
  rw [h1s]
  field_simp [hF_ne, he_ne]
  ring

/-- Step 1: At the boundary `s = 0`, `s' = κ > 0`. -/
theorem step1_s_zero_pos {κ ν g : ℝ} (hκ : 0 < κ) :
    0 < (1 + 0) * (κ + ν * 0) - g * 0 := by
  linarith

/-- Step 1: `(s*, g*) = (κ/ω, a * (1 + κ/ω))` is a rest point of the `(s, g)` system. -/
theorem step1_standing_error {a γ κ ω : ℝ} (hω : ω ≠ 0) (hn0 : 1 + κ / ω ≠ 0) :
    let sStar := κ / ω
    let gStar := a * (1 + κ / ω)
    let ν := a - ω
    (1 + sStar) * (κ + ν * sStar) - gStar * sStar = 0 ∧
    (γ - gStar) * (a - gStar / (1 + sStar)) = 0 := by
  dsimp
  have hωκ : ω + κ ≠ 0 := by
    intro h
    apply hn0
    field_simp [hω]
    linarith
  constructor
  · field_simp [hω]
    ring
  · field_simp [hω, hωκ]
    ring

/-- The Dulac weight `W(s, g) = s^α * (1 + s)^(-1 - α) * (γ - g)^(α - 1)`. -/
def dulacW (α γ s g : ℝ) : ℝ :=
  s ^ α * (1 + s) ^ (-1 - α) * (γ - g) ^ (α - 1)

/-- The Dulac divergence factor `D(s) = ν(1 + s) - γ/(1 + s) + α(κ/s - ω)`. -/
def dulacD (ν γ κ ω α s : ℝ) : ℝ :=
  ν * (1 + s) - γ / (1 + s) + α * (κ / s - ω)

/-- The auxiliary function `ψ(s) = ν s (1 + s) - γ s / (1 + s)`. -/
def psi (ν γ s : ℝ) : ℝ :=
  ν * s * (1 + s) - γ * s / (1 + s)

/-- The derivative `ψ'(s) = ν (1 + 2 s) - γ / (1 + s)^2`. -/
def psiDeriv (ν γ s : ℝ) : ℝ :=
  ν * (1 + 2 * s) - γ / (1 + s) ^ 2

/-- The second derivative `ψ''(s) = 2 ν + 2 γ / (1 + s)^3`. -/
def psiDeriv2 (ν γ s : ℝ) : ℝ :=
  2 * ν + 2 * γ / (1 + s) ^ 3

/-- Vector field component `s' = (1 + s)(κ + ν s) - g s`. -/
def vecS (ν κ s g : ℝ) : ℝ :=
  (1 + s) * (κ + ν * s) - g * s

/-- Vector field component `g' = (γ - g)(a - g / (1 + s))`. -/
def vecG (a γ s g : ℝ) : ℝ :=
  (γ - g) * (a - g / (1 + s))

/-- Step 2: Exact Dulac weighted-divergence identity:
`(1 / W(s, g)) * [∂_s(W(s, g) * s'(s, g)) + ∂_g(W(s, g) * g'(s, g))] = D(s)`
for all `s > 0`, `0 < g < γ`, and `ν = a - ω`. -/
theorem step2_dulac_divergence {a γ κ ω α s g : ℝ}
    (hs : 0 < s) (hg : g < γ) :
    let ν := a - ω
    let Ws := deriv (fun x => dulacW α γ x g * vecS ν κ x g) s
    let Wg := deriv (fun y => dulacW α γ s y * vecG a γ s y) g
    (Ws + Wg) / dulacW α γ s g = dulacD ν γ κ ω α s := by
  dsimp
  have h1s : 0 < 1 + s := by linarith
  have hγg : 0 < γ - g := by linarith
  have hW_pos : 0 < dulacW α γ s g := by
    unfold dulacW
    positivity
  -- ∂_s (W * vecS)
  have hd_s : HasDerivAt (fun x => dulacW α γ x g * vecS (a - ω) κ x g)
      (((α * s ^ (α - 1) * (1 + s) ^ (-1 - α) +
         s ^ α * ((-1 - α) * (1 + s) ^ (-1 - α - 1))) * (γ - g) ^ (α - 1)) *
          vecS (a - ω) κ s g +
        dulacW α γ s g * ((κ + (a - ω) * s) + (1 + s) * (a - ω) - g)) s := by
    have hp1 : HasDerivAt (fun x => x ^ α) (α * s ^ (α - 1)) s :=
      Real.hasDerivAt_rpow_const (Or.inl hs.ne')
    have hp2 : HasDerivAt (fun x => (1 + x) ^ (-1 - α))
        ((-1 - α) * (1 + s) ^ (-1 - α - 1)) s := by
      have hlin : HasDerivAt (fun x => 1 + x) 1 s := by
        simpa [Pi.add_def] using (hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s)
      have := (Real.hasDerivAt_rpow_const (p := -1 - α) (Or.inl h1s.ne')).comp s hlin
      convert this using 1
      · funext x; rfl
      · ring
    have hW_s : HasDerivAt (fun x => dulacW α γ x g)
        ((α * s ^ (α - 1) * (1 + s) ^ (-1 - α) +
          s ^ α * ((-1 - α) * (1 + s) ^ (-1 - α - 1))) * (γ - g) ^ (α - 1)) s := by
      unfold dulacW
      exact (hp1.mul hp2).mul_const ((γ - g) ^ (α - 1))
    have hf_s : HasDerivAt (fun x => vecS (a - ω) κ x g)
        ((κ + (a - ω) * s) + (1 + s) * (a - ω) - g) s := by
      unfold vecS
      have hlin1 : HasDerivAt (fun x => 1 + x) 1 s := by
        simpa [Pi.add_def] using (hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s)
      have hlin2 : HasDerivAt (fun x => κ + (a - ω) * x) (a - ω) s := by
        simpa [Pi.add_def] using (hasDerivAt_const s κ).add ((hasDerivAt_id s).const_mul (a - ω))
      have hlin3 : HasDerivAt (fun x => g * x) g s := by
        simpa using (hasDerivAt_id s).const_mul g
      have := (hlin1.mul hlin2).sub hlin3
      convert this using 1; ring
    exact hW_s.mul hf_s
  -- ∂_g (W * vecG)
  have hd_g : HasDerivAt (fun y => dulacW α γ s y * vecG a γ s y)
      ((s ^ α * (1 + s) ^ (-1 - α) * (-(α - 1) * (γ - g) ^ (α - 1 - 1))) *
          vecG a γ s g +
        dulacW α γ s g * (-(a - g / (1 + s)) - (γ - g) / (1 + s))) g := by
    have hsub : HasDerivAt (fun y => γ - y) (-1) g := by
      simpa [Pi.sub_def] using (hasDerivAt_const g γ).sub (hasDerivAt_id g)
    have hp3 : HasDerivAt (fun y => (γ - y) ^ (α - 1))
        (-(α - 1) * (γ - g) ^ (α - 1 - 1)) g := by
      have := (Real.hasDerivAt_rpow_const (p := α - 1) (Or.inl hγg.ne')).comp g hsub
      convert this using 1
      · funext y; rfl
      · ring
    have hW_g : HasDerivAt (fun y => dulacW α γ s y)
        (s ^ α * (1 + s) ^ (-1 - α) * (-(α - 1) * (γ - g) ^ (α - 1 - 1))) g := by
      unfold dulacW
      exact hp3.const_mul (s ^ α * (1 + s) ^ (-1 - α))
    have hf_g : HasDerivAt (fun y => vecG a γ s y)
        (-(a - g / (1 + s)) - (γ - g) / (1 + s)) g := by
      unfold vecG
      have hq : HasDerivAt (fun y => a - y / (1 + s)) (-(1 / (1 + s))) g := by
        have := (hasDerivAt_const g a).sub ((hasDerivAt_id g).div_const (1 + s))
        convert this using 1
        · funext y; simp [div_eq_mul_inv]
        · ring
      have := hsub.mul hq
      convert this using 1; ring
    exact hW_g.mul hf_g
  rw [hd_s.deriv, hd_g.deriv]
  -- Simplify powers using rpow_sub_one
  have hs_pow : s ^ (α - 1) = s ^ α / s := Real.rpow_sub_one hs.ne' α
  have h1s_pow : (1 + s) ^ (-1 - α - 1) = (1 + s) ^ (-1 - α) / (1 + s) :=
    Real.rpow_sub_one h1s.ne' (-1 - α)
  have hγg_pow : (γ - g) ^ (α - 1 - 1) = (γ - g) ^ (α - 1) / (γ - g) :=
    Real.rpow_sub_one hγg.ne' (α - 1)
  rw [hs_pow, h1s_pow, hγg_pow]
  unfold dulacW dulacD vecS vecG
  have hsp : s ^ α ≠ 0 := (Real.rpow_pos_of_pos hs α).ne'
  have h1sp : (1 + s) ^ (-1 - α) ≠ 0 := (Real.rpow_pos_of_pos h1s (-1 - α)).ne'
  have hγgp : (γ - g) ^ (α - 1) ≠ 0 := (Real.rpow_pos_of_pos hγg (α - 1)).ne'
  field_simp [hs.ne', h1s.ne', hγg.ne', hsp, h1sp, hγgp]
  ring

/-- Step 3: Exact derivative of `ψ(s) = ν s (1 + s) - γ s / (1 + s)`. -/
theorem step3_psi_hasDerivAt {ν γ s : ℝ} (h1s : 1 + s ≠ 0) :
    HasDerivAt (psi ν γ) (psiDeriv ν γ s) s := by
  unfold psi psiDeriv
  have h1 : HasDerivAt (fun x => ν * x * (1 + x)) (ν * (1 + 2 * s)) s := by
    have ha : HasDerivAt (fun x => ν * x) ν s := by
      simpa using (hasDerivAt_id s).const_mul ν
    have hb : HasDerivAt (fun x => 1 + x) 1 s := by
      simpa [Pi.add_def] using (hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s)
    convert ha.mul hb using 1; ring
  have h2 : HasDerivAt (fun x => γ * x / (1 + x)) (γ / (1 + s) ^ 2) s := by
    have ha : HasDerivAt (fun x => γ * x) γ s := by
      simpa using (hasDerivAt_id s).const_mul γ
    have hb : HasDerivAt (fun x => 1 + x) 1 s := by
      simpa [Pi.add_def] using (hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s)
    convert ha.div hb h1s using 1
    field_simp [h1s]; ring
  exact h1.sub h2

/-- Step 3: Exact second derivative `ψ''(s) = 2 ν + 2 γ / (1 + s)^3 > 0` for `s > -1`. -/
theorem step3_psiDeriv_hasDerivAt {ν γ s : ℝ} (h1s : 1 + s ≠ 0) :
    HasDerivAt (psiDeriv ν γ) (psiDeriv2 ν γ s) s := by
  unfold psiDeriv psiDeriv2
  have h1 : HasDerivAt (fun x => ν * (1 + 2 * x)) (2 * ν) s := by
    have hlin : HasDerivAt (fun x => 1 + 2 * x) 2 s := by
      simpa [Pi.add_def] using (hasDerivAt_const s (1 : ℝ)).add ((hasDerivAt_id s).const_mul 2)
    convert hlin.const_mul ν using 1; ring
  have h2 : HasDerivAt (fun x => γ / (1 + x) ^ 2) (-2 * γ / (1 + s) ^ 3) s := by
    have hb : HasDerivAt (fun x => 1 + x) 1 s := by
      simpa [Pi.add_def] using (hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s)
    have hsq : HasDerivAt (fun x => (1 + x) ^ 2) (2 * (1 + s)) s := by
      convert hb.pow 2 using 1; ring
    have hsq_ne : (1 + s) ^ 2 ≠ 0 := pow_ne_zero 2 h1s
    convert (hasDerivAt_const s γ).div hsq hsq_ne using 1
    field_simp [h1s]; ring
  convert h1.sub h2 using 1
  ring

/-- Step 3: `ψ` is strictly convex on `(-1, ∞)` when `ν > 0` and `γ > 0`. -/
theorem step3_psi_strictConvexOn {ν γ : ℝ} (hν : 0 < ν) (hγ : 0 < γ) :
    StrictConvexOn ℝ (Ioi (-1 : ℝ)) (psi ν γ) := by
  apply strictConvexOn_of_deriv2_pos (convex_Ioi (-1 : ℝ))
  · intro s hs
    have h1s : 1 + s ≠ 0 := by linarith [show -1 < s from hs]
    exact (step3_psi_hasDerivAt h1s).continuousAt.continuousWithinAt
  · intro s hs
    have hmem : -1 < s := by
      simpa [interior_Ioi] using hs
    have h1s_pos : 0 < 1 + s := by linarith
    have hd1 : deriv (psi ν γ) =ᶠ[𝓝 s] psiDeriv ν γ := by
      have hev : ∀ᶠ x in 𝓝 s, -1 < x := lt_mem_nhds hmem
      filter_upwards [hev] with x hx
      exact (step3_psi_hasDerivAt (by linarith)).deriv
    have hd2 : deriv (deriv (psi ν γ)) s = psiDeriv2 ν γ s := by
      rw [hd1.deriv_eq]
      exact (step3_psiDeriv_hasDerivAt h1s_pos.ne').deriv
    rw [show deriv^[2] (psi ν γ) s = deriv (deriv (psi ν γ)) s from rfl, hd2]
    unfold psiDeriv2
    positivity

/-- Step 3: Exact algebraic tangent-excess identity for `ψ`:
`ψ(s) - ψ(s*) - ψ'(s*)(s - s*) = (s - s*)² (ν + γ / ((1 + s)(1 + s*)²))`. -/
theorem step3_psi_tangent_excess {ν γ s sStar : ℝ}
    (h1s : 1 + s ≠ 0) (h1sStar : 1 + sStar ≠ 0) :
    psi ν γ s - psi ν γ sStar - psiDeriv ν γ sStar * (s - sStar) =
      (s - sStar) ^ 2 * (ν + γ / ((1 + s) * (1 + sStar) ^ 2)) := by
  unfold psi psiDeriv
  field_simp [h1s, h1sStar]
  ring

/-- Step 3: Exact relation `s * D(s) = ψ(s) - α ω (s - s*)` where `s* = κ / ω`. -/
theorem step3_s_mul_D_eq {ν γ κ ω α s : ℝ} (hs : s ≠ 0) (hω : ω ≠ 0) :
    s * dulacD ν γ κ ω α s = psi ν γ s - α * ω * (s - κ / ω) := by
  unfold dulacD psi
  field_simp [hs, hω]
  ring

/-- Step 3: Evaluation of `ψ(s*)` at `s* = κ / ω`, `n₀ = 1 + κ / ω`:
`ψ(s*) = s* * (ν * n₀² - γ) / n₀`. -/
theorem step3_psi_star_eq {ν γ κ ω : ℝ} (hω : ω ≠ 0) (hn0 : 1 + κ / ω ≠ 0) :
    psi ν γ (κ / ω) = (κ / ω) * (ν * (1 + κ / ω) ^ 2 - γ) / (1 + κ / ω) := by
  unfold psi
  have _ := hn0
  field_simp [hω, hn0]

/-- Step 3: `ψ(s*) ≥ 0` holds iff `n ≤ n₀² * (1 - ω / a)`. -/
theorem step3_psi_star_nonneg_iff {a γ κ ω : ℝ} (ha : 0 < a) (hκ : 0 < κ) (hω : 0 < ω) :
    let n := γ / a
    let n0 := 1 + κ / ω
    0 ≤ psi (a - ω) γ (κ / ω) ↔ n ≤ n0 ^ 2 * (1 - ω / a) := by
  dsimp
  have hn0_pos : 0 < 1 + κ / ω := by positivity
  have hsStar_pos : 0 < κ / ω := div_pos hκ hω
  rw [step3_psi_star_eq hω.ne' hn0_pos.ne']
  have h1 : 0 ≤ (κ / ω) * ((a - ω) * (1 + κ / ω) ^ 2 - γ) / (1 + κ / ω) ↔
      0 ≤ (a - ω) * (1 + κ / ω) ^ 2 - γ := by
    rw [div_nonneg_iff]
    constructor
    · rintro (⟨hm, _⟩ | ⟨_, hn⟩)
      · exact (mul_nonneg_iff_of_pos_left hsStar_pos).mp hm
      · linarith
    · intro h
      exact Or.inl ⟨mul_nonneg hsStar_pos.le h, hn0_pos.le⟩
  rw [h1]
  have h2 : γ / a ≤ (1 + κ / ω) ^ 2 * (1 - ω / a) ↔ γ ≤ (a - ω) * (1 + κ / ω) ^ 2 := by
    have heq : (1 + κ / ω) ^ 2 * (1 - ω / a) = ((a - ω) * (1 + κ / ω) ^ 2) / a := by
      field_simp [ha.ne']
    rw [heq, div_le_div_iff_of_pos_right ha]
  rw [h2]
  exact ⟨fun h => by linarith, fun h => by linarith⟩

/-- Step 3: With `α = ψ'(s*) / ω` and `n ≤ n₀² (1 - ω / a)` (and `ω < a`), we have `α > 0`. -/
theorem step3_alpha_pos {a γ κ ω : ℝ}
    (ha : 0 < a) (hκ : 0 < κ) (hω : 0 < ω) (hωa : ω < a)
    (hbound : γ / a ≤ (1 + κ / ω) ^ 2 * (1 - ω / a)) :
    0 < psiDeriv (a - ω) γ (κ / ω) / ω := by
  have hν : 0 < a - ω := by linarith
  have hn0_pos : 0 < 1 + κ / ω := by positivity
  have hsStar_pos : 0 < κ / ω := div_pos hκ hω
  have hγ_le : γ ≤ (a - ω) * (1 + κ / ω) ^ 2 := by
    have heq : (1 + κ / ω) ^ 2 * (1 - ω / a) = ((a - ω) * (1 + κ / ω) ^ 2) / a := by
      field_simp [ha.ne']
    rw [heq, div_le_div_iff_of_pos_right ha] at hbound
    exact hbound
  have hγ_div_le : γ / (1 + κ / ω) ^ 2 ≤ a - ω :=
    (div_le_iff₀ (sq_pos_of_pos hn0_pos)).mpr hγ_le
  have hpsi'_ge : 2 * (a - ω) * (κ / ω) ≤ psiDeriv (a - ω) γ (κ / ω) := by
    unfold psiDeriv
    linarith
  exact div_pos (lt_of_lt_of_le (by positivity) hpsi'_ge) hω

/-- Step 3: Under `α = ψ'(s*) / ω`, `s D(s) ≥ ψ(s*)` for all `s > 0`,
with strict inequality for `s ≠ s*`. -/
theorem step3_sD_ge_psi_star {ν γ κ ω s : ℝ}
    (hκ : 0 < κ) (hω : 0 < ω) (hs : 0 < s) :
    let sStar := κ / ω
    let α := psiDeriv ν γ sStar / ω
    s * dulacD ν γ κ ω α s =
      psi ν γ sStar + (s - sStar) ^ 2 * (ν + γ / ((1 + s) * (1 + sStar) ^ 2)) := by
  dsimp
  have h1s : 1 + s ≠ 0 := by linarith
  have h1sStar : 1 + κ / ω ≠ 0 := by positivity
  have hmul : s * dulacD ν γ κ ω (psiDeriv ν γ (κ / ω) / ω) s =
      psi ν γ s - psiDeriv ν γ (κ / ω) * (s - κ / ω) := by
    rw [step3_s_mul_D_eq hs.ne' hω.ne']
    field_simp [hω.ne']
  rw [hmul]
  linarith [step3_psi_tangent_excess (ν := ν) (γ := γ) h1s h1sStar]

/-- Step 3: `D(s) ≥ 0` for all `s > 0` when `n ≤ n₀² (1 - ω / a)`. -/
theorem step3_D_nonneg {a γ κ ω s : ℝ}
    (ha : 0 < a) (hγ : 0 < γ) (hκ : 0 < κ) (hω : 0 < ω) (hωa : ω < a)
    (hbound : γ / a ≤ (1 + κ / ω) ^ 2 * (1 - ω / a)) (hs : 0 < s) :
    0 ≤ dulacD (a - ω) γ κ ω (psiDeriv (a - ω) γ (κ / ω) / ω) s := by
  have hν : 0 < a - ω := by linarith
  have h1s_pos : 0 < 1 + s := by linarith
  have h1sStar_pos : 0 < 1 + κ / ω := by positivity
  have hpsi_nn : 0 ≤ psi (a - ω) γ (κ / ω) :=
    (step3_psi_star_nonneg_iff ha hκ hω).mpr hbound
  have hsD := step3_sD_ge_psi_star (ν := a - ω) (γ := γ) hκ hω hs
  have hpos_term : 0 ≤ (s - κ / ω) ^ 2 * ((a - ω) + γ / ((1 + s) * (1 + κ / ω) ^ 2)) :=
    mul_nonneg (sq_nonneg _) (by positivity)
  have hsD_nn : 0 ≤ s * dulacD (a - ω) γ κ ω (psiDeriv (a - ω) γ (κ / ω) / ω) s := by
    rw [hsD]; linarith
  exact (mul_nonneg_iff_of_pos_left hs).mp hsD_nn

/-- Step 3: Strict inequality `D(s) > 0` for all `s > 0` with `s ≠ s*`. -/
theorem step3_D_pos_of_ne {a γ κ ω s : ℝ}
    (ha : 0 < a) (hγ : 0 < γ) (hκ : 0 < κ) (hω : 0 < ω) (hωa : ω < a)
    (hbound : γ / a ≤ (1 + κ / ω) ^ 2 * (1 - ω / a))
    (hs : 0 < s) (hne : s ≠ κ / ω) :
    0 < dulacD (a - ω) γ κ ω (psiDeriv (a - ω) γ (κ / ω) / ω) s := by
  have hν : 0 < a - ω := by linarith
  have h1s_pos : 0 < 1 + s := by linarith
  have h1sStar_pos : 0 < 1 + κ / ω := by positivity
  have hpsi_nn : 0 ≤ psi (a - ω) γ (κ / ω) :=
    (step3_psi_star_nonneg_iff ha hκ hω).mpr hbound
  have hsD := step3_sD_ge_psi_star (ν := a - ω) (γ := γ) hκ hω hs
  have hdiff_ne : s - κ / ω ≠ 0 := sub_ne_zero.mpr hne
  have hpos_term : 0 < (s - κ / ω) ^ 2 * ((a - ω) + γ / ((1 + s) * (1 + κ / ω) ^ 2)) :=
    mul_pos (sq_pos_of_ne_zero hdiff_ne) (by positivity)
  have hsD_pos : 0 < s * dulacD (a - ω) γ κ ω (psiDeriv (a - ω) γ (κ / ω) / ω) s := by
    rw [hsD]; linarith
  exact (mul_pos_iff_of_pos_left hs).mp hsD_pos

/-- Step 4: Explicit Riccati comparison once `s ≥ 2 γ / ν`:
`s' = (1 + s)(κ + ν s) - g s ≥ (ν / 2) s²`. -/
theorem step4_riccati_lower_bound {ν κ γ s g : ℝ}
    (hν : 0 < ν) (hκ : 0 < κ) (hg : g ≤ γ) (hs : 0 ≤ s) (hlarge : 2 * γ / ν ≤ s) :
    (ν / 2) * s ^ 2 ≤ vecS ν κ s g := by
  unfold vecS
  have hγ_le : γ ≤ (ν / 2) * s := by
    have := (div_le_iff₀ hν).mp hlarge
    linarith
  have hg_mul : g * s ≤ (ν / 2) * s ^ 2 := by
    calc g * s ≤ γ * s := mul_le_mul_of_nonneg_right hg hs
      _ ≤ ((ν / 2) * s) * s := mul_le_mul_of_nonneg_right hγ_le hs
      _ = (ν / 2) * s ^ 2 := by ring
  nlinarith

/-- Step 4: Finite-time blowup bound. If `s(t) > 0` satisfies `s'(t) ≥ (ν / 2) * s(t)^2` on
`[t₀, t]`, then `t - t₀ < 2 / (ν * s(t₀))`. Thus no solution can stay finite past
`t₀ + 2 / (ν * s(t₀))`. -/
theorem step4_riccati_blowup_bound {s s' : ℝ → ℝ} {ν t₀ t : ℝ}
    (hν : 0 < ν) (ht : t₀ ≤ t)
    (hs_pos : ∀ τ ∈ Icc t₀ t, 0 < s τ)
    (hderiv : ∀ τ ∈ Icc t₀ t, HasDerivAt s (s' τ) τ)
    (hriccati : ∀ τ ∈ Icc t₀ t, (ν / 2) * (s τ) ^ 2 ≤ s' τ) :
    t - t₀ < 2 / (ν * s t₀) := by
  let u : ℝ → ℝ := fun τ => (s τ)⁻¹ + (ν / 2) * τ
  have hu_deriv : ∀ τ ∈ Icc t₀ t, HasDerivAt u (-s' τ / (s τ) ^ 2 + ν / 2) τ := by
    intro τ hτ
    have hinv := (hderiv τ hτ).inv (hs_pos τ hτ).ne'
    have hlin : HasDerivAt (fun x => (ν / 2) * x) (ν / 2) τ := by
      simpa using (hasDerivAt_id τ).const_mul (ν / 2)
    exact hinv.add hlin
  have hu_anti : AntitoneOn u (Icc t₀ t) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₀ t)
    · intro τ hτ
      exact (hu_deriv τ hτ).continuousAt.continuousWithinAt
    · intro τ hτ
      exact (hu_deriv τ (interior_subset hτ)).hasDerivWithinAt
    · intro τ hτ
      have hτ' : τ ∈ Icc t₀ t := interior_subset hτ
      have hsq : 0 < (s τ) ^ 2 := sq_pos_of_pos (hs_pos τ hτ')
      have hle := hriccati τ hτ'
      have hdiv : ν / 2 ≤ s' τ / (s τ) ^ 2 := (le_div_iff₀ hsq).mpr hle
      have hneg : -s' τ / (s τ) ^ 2 = -(s' τ / (s τ) ^ 2) := neg_div _ _
      linarith
  have hu_le : u t ≤ u t₀ := hu_anti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  dsimp [u] at hu_le
  have hst_pos : 0 < (s t)⁻¹ := inv_pos.mpr (hs_pos t ⟨ht, le_rfl⟩)
  have hlt : (ν / 2) * (t - t₀) < (s t₀)⁻¹ := by linarith
  have hst0_pos : 0 < s t₀ := hs_pos t₀ ⟨le_rfl, ht⟩
  have hprod_pos : 0 < ν * s t₀ := mul_pos hν hst0_pos
  rw [lt_div_iff₀ hprod_pos]
  have := mul_lt_mul_of_pos_right hlt (mul_pos (by norm_num : (0 : ℝ) < 2) hst0_pos)
  field_simp [hst0_pos.ne'] at this
  linarith

/-- Step 5: Exact entries of the 2×2 Jacobian of `(vecS, vecG)` at the standing error
`(s*, g*) = (κ/ω, a * (1 + κ/ω))`. -/
def jacobian11 (a κ ω : ℝ) : ℝ := (a - ω) * (κ / ω) - ω
def jacobian12 (κ ω : ℝ) : ℝ := -(κ / ω)
def jacobian21 (a γ κ ω : ℝ) : ℝ := (γ - a * (1 + κ / ω)) * a / (1 + κ / ω)
def jacobian22 (a γ κ ω : ℝ) : ℝ := -(γ - a * (1 + κ / ω)) / (1 + κ / ω)

/-- Step 5: Exact determinant `det J = ω * (γ - a * n₀)`. -/
theorem step5_jacobian_det {a γ κ ω : ℝ} (hω : ω ≠ 0) (hn0 : 1 + κ / ω ≠ 0) :
    jacobian11 a κ ω * jacobian22 a γ κ ω - jacobian12 κ ω * jacobian21 a γ κ ω =
      ω * (γ - a * (1 + κ / ω)) := by
  have hωκ : ω + κ ≠ 0 := by
    intro h; apply hn0; field_simp [hω]; linarith
  unfold jacobian11 jacobian12 jacobian21 jacobian22
  field_simp [hω, hωκ]
  ring

/-- Step 5: Exact trace `tr J = ((a - ω) * n₀² - γ) / n₀`. -/
theorem step5_jacobian_trace {a γ κ ω : ℝ} (hω : ω ≠ 0) (hn0 : 1 + κ / ω ≠ 0) :
    jacobian11 a κ ω + jacobian22 a γ κ ω =
      ((a - ω) * (1 + κ / ω) ^ 2 - γ) / (1 + κ / ω) := by
  have hωκ : ω + κ ≠ 0 := by
    intro h; apply hn0; field_simp [hω]; linarith
  unfold jacobian11 jacobian22
  field_simp [hω, hωκ]
  ring

/-- Step 5: The standing error repels whenever `n₀ < n ≤ n₀² * (1 - ω / a)`:
`det J > 0`, `tr J ≥ 0`, and strictly `tr J > 0` when `n < n₀² * (1 - ω / a)`. -/
theorem step5_standing_error_repels {a γ κ ω : ℝ}
    (ha : 0 < a) (hκ : 0 < κ) (hω : 0 < ω)
    (hlow : 1 + κ / ω < γ / a)
    (hhigh : γ / a ≤ (1 + κ / ω) ^ 2 * (1 - ω / a)) :
    let det := jacobian11 a κ ω * jacobian22 a γ κ ω - jacobian12 κ ω * jacobian21 a γ κ ω
    let tr := jacobian11 a κ ω + jacobian22 a γ κ ω
    0 < det ∧ 0 ≤ tr ∧ (γ / a < (1 + κ / ω) ^ 2 * (1 - ω / a) → 0 < tr) := by
  dsimp
  have hn0_pos : 0 < 1 + κ / ω := by positivity
  have hγ_gt : a * (1 + κ / ω) < γ := by
    have := (lt_div_iff₀ ha).mp hlow; linarith
  have hγ_le : γ ≤ (a - ω) * (1 + κ / ω) ^ 2 := by
    have heq : (1 + κ / ω) ^ 2 * (1 - ω / a) = ((a - ω) * (1 + κ / ω) ^ 2) / a := by
      field_simp [ha.ne']
    rw [heq, div_le_div_iff_of_pos_right ha] at hhigh
    exact hhigh
  rw [step5_jacobian_det hω.ne' hn0_pos.ne', step5_jacobian_trace hω.ne' hn0_pos.ne']
  refine ⟨mul_pos hω (by linarith), div_nonneg (by linarith) hn0_pos.le, ?_⟩
  intro hstrict
  have hγ_lt : γ < (a - ω) * (1 + κ / ω) ^ 2 := by
    have heq : (1 + κ / ω) ^ 2 * (1 - ω / a) = ((a - ω) * (1 + κ / ω) ^ 2) / a := by
      field_simp [ha.ne']
    rw [heq, div_lt_div_iff_of_pos_right ha] at hstrict
    exact hstrict
  exact div_pos (by linarith) hn0_pos

/-- Step 6: At `e = 0` (`F = V > 0`), `e' = -(a - ω) * F < 0` when `ω < a`. -/
theorem step6_e_deriv_at_zero {a κ ω F V : ℝ}
    (hωa : ω < a) (hF_pos : 0 < F) (heq : F = V) :
    (-a * F) - (κ * (F - V) - ω * V) < 0 := by
  subst heq
  nlinarith

/-- Step 6 (exact linear decay case): if `F(t₀) = V(t₀) > 0`, `F' = -a F`, and `V' = -ω V`
with `ω < a`, then `F(t) < V(t)` for all `t > t₀`. -/
theorem step6_nonreturn_exact {F V : ℝ → ℝ} {a ω t₀ : ℝ}
    (hωa : ω < a)
    (hF0 : 0 < F t₀) (heq : F t₀ = V t₀)
    (hF : ∀ t ≥ t₀, F t = F t₀ * Real.exp (-a * (t - t₀)))
    (hV : ∀ t ≥ t₀, V t = V t₀ * Real.exp (-ω * (t - t₀))) :
    ∀ t > t₀, F t < V t := by
  intro t ht
  rw [hF t ht.le, hV t ht.le, ← heq]
  apply mul_lt_mul_of_pos_left _ hF0
  apply Real.exp_lt_exp.mpr
  nlinarith

/-- Step 6 (general post-crossing non-return):
If `F(t₀) = V(t₀) > 0`, `F'(t) = -a F(t)`, and `V'(t) ≥ -ω V(t)` with `ω < a` for all `t ≥ t₀`,
then `F(t) < V(t)` for all `t > t₀`. -/
theorem step6_nonreturn_general {F V V' : ℝ → ℝ} {a ω t₀ : ℝ}
    (hωa : ω < a)
    (heq : F t₀ = V t₀)
    (hF_pos : ∀ t ≥ t₀, 0 < F t)
    (hF_deriv : ∀ t ≥ t₀, HasDerivAt F (-a * F t) t)
    (hV_deriv : ∀ t ≥ t₀, HasDerivAt V (V' t) t)
    (hV_ge : ∀ t ≥ t₀, -ω * V t ≤ V' t) :
    ∀ t > t₀, F t < V t := by
  let h : ℝ → ℝ := fun t => Real.exp (ω * t) * (V t - F t)
  have hh_deriv : ∀ t ≥ t₀,
      HasDerivAt h (Real.exp (ω * t) * (V' t + ω * V t + (a - ω) * F t)) t := by
    intro t ht
    have h1 : HasDerivAt (fun τ => Real.exp (ω * τ)) (Real.exp (ω * t) * ω) t := by
      have := (hasDerivAt_id t).const_mul ω
      simpa [mul_comm] using this.exp
    have h2 : HasDerivAt (fun τ => V τ - F τ) (V' t - (-a * F t)) t :=
      (hV_deriv t ht).sub (hF_deriv t ht)
    convert h1.mul h2 using 1
    ring
  intro t ht
  have hmono : StrictMonoOn h (Icc t₀ t) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc t₀ t)
    · intro τ hτ
      exact (hh_deriv τ hτ.1).continuousAt.continuousWithinAt
    · intro τ hτ
      have hτ' : τ ∈ Icc t₀ t := interior_subset hτ
      rw [(hh_deriv τ hτ'.1).deriv]
      apply mul_pos (Real.exp_pos _)
      have hv := hV_ge τ hτ'.1
      have hf := hF_pos τ hτ'.1
      nlinarith
  have hlt : h t₀ < h t := hmono ⟨le_rfl, ht.le⟩ ⟨ht.le, le_rfl⟩ ht
  have ht₀_zero : h t₀ = 0 := by simp [h, heq]
  rw [ht₀_zero] at hlt
  have hdiff : 0 < V t - F t := (mul_pos_iff_of_pos_left (Real.exp_pos (ω * t))).mp hlt
  linarith

/-! ## Section 3: Proposition 5.3 (`z:prop:drain`) — Exact drain law -/

/-- Exact solution of the wealth-drain ODE `w'(t) = -δ * w(t)`. -/
theorem drain_ode_closed_form {w : ℝ → ℝ} {δ : ℝ}
    (hδ : 0 < δ)
    (hw : ∀ t ≥ 0, HasDerivAt w (-δ * w t) t) :
    ∀ t ≥ 0, w t = w 0 * Real.exp (-δ * t) := by
  intro t ht
  have h := supply_ode_closed_form (η₀ := 0) (ω := δ) hδ (fun τ hτ => by
    simpa using hw τ hτ) t ht
  simpa using h

/-- **Proposition 5.3 (`z:prop:drain`)**: exact drain-time equivalence:
`Lw₀ * exp(-δ * t) ≥ x* ↔ t ≤ (1 / δ) * ln(Lw₀ / x*)`. -/
theorem prop_5_3_drain_iff {Lw0 xStar δ t : ℝ}
    (hLw : 0 < Lw0) (hx : 0 < xStar) (hδ : 0 < δ) :
    xStar ≤ Lw0 * Real.exp (-δ * t) ↔ t ≤ (1 / δ) * Real.log (Lw0 / xStar) := by
  have h1 : xStar ≤ Lw0 * Real.exp (-δ * t) ↔ Real.exp (δ * t) ≤ Lw0 / xStar := by
    rw [le_div_iff₀ hx]
    constructor
    · intro h
      have := mul_le_mul_of_nonneg_right h (Real.exp_pos (δ * t)).le
      have hr : Lw0 * Real.exp (-δ * t) * Real.exp (δ * t) = Lw0 := by
        rw [mul_assoc, ← Real.exp_add]
        have hz : -δ * t + δ * t = 0 := by ring
        rw [hz, Real.exp_zero, mul_one]
      linarith
    · intro h
      have := mul_le_mul_of_nonneg_right h (Real.exp_pos (-δ * t)).le
      have hl : Real.exp (δ * t) * xStar * Real.exp (-δ * t) = xStar := by
        rw [mul_comm (Real.exp (δ * t)) xStar, mul_assoc, ← Real.exp_add]
        have hz : δ * t + -δ * t = 0 := by ring
        rw [hz, Real.exp_zero, mul_one]
      linarith
  rw [h1]
  constructor
  · intro h
    have hlog : δ * t ≤ Real.log (Lw0 / xStar) := by
      have := Real.log_le_log (Real.exp_pos (δ * t)) h
      rwa [Real.log_exp] at this
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hδ]
    linarith
  · intro h
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hδ] at h
    have := Real.exp_le_exp.mpr h
    rw [Real.exp_log (div_pos hLw hx)] at this
    simpa [mul_comm] using this

/-- Strict version of Proposition 5.3 (`z:prop:drain`). -/
theorem prop_5_3_drain_lt_iff {Lw0 xStar δ t : ℝ}
    (hLw : 0 < Lw0) (hx : 0 < xStar) (hδ : 0 < δ) :
    xStar < Lw0 * Real.exp (-δ * t) ↔ t < (1 / δ) * Real.log (Lw0 / xStar) := by
  have h1 : xStar < Lw0 * Real.exp (-δ * t) ↔ Real.exp (δ * t) < Lw0 / xStar := by
    rw [lt_div_iff₀ hx]
    constructor
    · intro h
      have := mul_lt_mul_of_pos_right h (Real.exp_pos (δ * t))
      have hr : Lw0 * Real.exp (-δ * t) * Real.exp (δ * t) = Lw0 := by
        rw [mul_assoc, ← Real.exp_add]
        have hz : -δ * t + δ * t = 0 := by ring
        rw [hz, Real.exp_zero, mul_one]
      linarith
    · intro h
      have := mul_lt_mul_of_pos_right h (Real.exp_pos (-δ * t))
      have hl : Real.exp (δ * t) * xStar * Real.exp (-δ * t) = xStar := by
        rw [mul_comm (Real.exp (δ * t)) xStar, mul_assoc, ← Real.exp_add]
        have hz : δ * t + -δ * t = 0 := by ring
        rw [hz, Real.exp_zero, mul_one]
      linarith
  rw [h1]
  constructor
  · intro h
    have hlog : δ * t < Real.log (Lw0 / xStar) := by
      have := Real.log_lt_log (Real.exp_pos (δ * t)) h
      rwa [Real.log_exp] at this
    rw [one_div, inv_mul_eq_div, lt_div_iff₀ hδ]
    linarith
  · intro h
    rw [one_div, inv_mul_eq_div, lt_div_iff₀ hδ] at h
    have := Real.exp_lt_exp.mpr h
    rw [Real.exp_log (div_pos hLw hx)] at this
    simpa [mul_comm] using this

/-! ## Section 4: Concrete nonvacuous witness

Parameters from Section 5 of `5-keep.tex`:
`a = 1/2`, `κ = 3/10`, `ω = 1/10`, `v = 20`, `n₀ = 4`,
threshold `n₀² (1 - ω/a) = 64/5 = 12.8`, `n = 6`, `γ = n * a = 3`, `e₀ = 1/2`. -/

def w_a : ℝ := 1 / 2
def w_κ : ℝ := 3 / 10
def w_ω : ℝ := 1 / 10
def w_ν : ℝ := w_a - w_ω
def w_v : ℝ := 20
def w_n0 : ℝ := 1 + w_κ / w_ω
def w_n : ℝ := 6
def w_γ : ℝ := w_n * w_a
def w_e0 : ℝ := 1 / 2
def w_α : ℝ := psiDeriv w_ν w_γ (w_κ / w_ω) / w_ω

/-- All parameter identities and inequalities hold for the worked example. -/
theorem witness_parameters :
    w_ν = 2 / 5 ∧
    0 < w_ν ∧
    w_n0 = 4 ∧
    w_n0 ^ 2 * (1 - w_ω / w_a) = 64 / 5 ∧
    w_n0 < w_n ∧
    w_n < w_n0 ^ 2 * (1 - w_ω / w_a) ∧
    w_γ = 3 ∧
    w_α = 209 / 8 ∧
    0 < w_α := by
  simp only [w_α, w_ν, w_γ, w_n0, w_n, w_a, w_κ, w_ω, psiDeriv]
  norm_num

/-- In the worked example, `D(s) > 0` strictly for every `s > 0` (including `s = s*`). -/
theorem witness_dulac_D_pos :
    ∀ s > 0, 0 < dulacD w_ν w_γ w_κ w_ω w_α s := by
  intro s hs
  have hκ : 0 < w_κ := by simp only [w_κ]; norm_num
  have hω : 0 < w_ω := by simp only [w_ω]; norm_num
  have hpsi_pos : 0 < psi w_ν w_γ (w_κ / w_ω) := by
    simp only [psi, w_ν, w_γ, w_n, w_a, w_κ, w_ω]; norm_num
  have hsD := step3_sD_ge_psi_star (ν := w_ν) (γ := w_γ) hκ hω hs
  have hnn : 0 ≤ (s - w_κ / w_ω) ^ 2 * (w_ν + w_γ / ((1 + s) * (1 + w_κ / w_ω) ^ 2)) := by
    apply mul_nonneg (sq_nonneg _)
    have hν : 0 < w_ν := by simp only [w_ν, w_a, w_ω]; norm_num
    have hγ : 0 < w_γ := by simp only [w_γ, w_n, w_a]; norm_num
    positivity
  have hsD_pos : 0 < s * dulacD w_ν w_γ w_κ w_ω w_α s := by
    change 0 < s * dulacD w_ν w_γ w_κ w_ω (psiDeriv w_ν w_γ (w_κ / w_ω) / w_ω) s
    rw [hsD]; linarith
  exact (mul_pos_iff_of_pos_left hs).mp hsD_pos

/-- In the worked example, the standing error repels with `det = 1/10 > 0` and
`tr = 17/20 > 0`. -/
theorem witness_jacobian_repels :
    jacobian11 w_a w_κ w_ω * jacobian22 w_a w_γ w_κ w_ω -
      jacobian12 w_κ w_ω * jacobian21 w_a w_γ w_κ w_ω = 1 / 10 ∧
    jacobian11 w_a w_κ w_ω + jacobian22 w_a w_γ w_κ w_ω = 17 / 20 ∧
    0 < jacobian11 w_a w_κ w_ω * jacobian22 w_a w_γ w_κ w_ω -
      jacobian12 w_κ w_ω * jacobian21 w_a w_γ w_κ w_ω ∧
    0 < jacobian11 w_a w_κ w_ω + jacobian22 w_a w_γ w_κ w_ω := by
  simp only [jacobian11, jacobian12, jacobian21, jacobian22, w_γ, w_n, w_a, w_κ, w_ω]
  norm_num

/-- In the worked example, Theorem 5.1 holds directly: starting with `F 0 ≥ 2` and `V 0 ≤ 3/2`,
every `C¹` solution with `e = e₀ = 1/2` satisfies `F t ≥ 2`, `V t ≤ 3/2`, and `F t - V t ≥ 1/2`
for all `t ≥ 0`. -/
theorem witness_theorem_5_1 {F V : ℝ → ℝ}
    (hF : ∀ t ≥ 0, HasDerivAt F (w_γ * w_e0 * (1 - F t / w_v) - w_a * F t) t)
    (hV : ∀ t ≥ 0, HasDerivAt V (w_κ * w_e0 - w_ω * V t) t)
    (hF0 : 2 ≤ F 0)
    (hV0 : V 0 ≤ 3 / 2) :
    ∀ t ≥ 0, 2 ≤ F t ∧ V t ≤ 3 / 2 ∧ 1 / 2 ≤ F t - V t := by
  have h1 : (1 + w_κ / w_ω) * w_e0 = 2 := by simp only [w_κ, w_ω, w_e0]; norm_num
  have h2 : (w_κ / w_ω) * w_e0 = 3 / 2 := by simp only [w_κ, w_ω, w_e0]; norm_num
  have hG : w_a < (w_γ / (1 + w_κ / w_ω)) * (1 - (1 + w_κ / w_ω) * w_e0 / w_v) := by
    simp only [w_γ, w_n, w_a, w_κ, w_ω, w_e0, w_v]; norm_num
  have hres := theorem_5_1_keep_linear
    (by simp only [w_ω]; norm_num)
    (by simp only [w_e0]; norm_num)
    (by simp only [w_κ]; norm_num)
    hG hF hV (by linarith) (by linarith)
  intro t ht
  rcases hres t ht with ⟨hf, hv, he⟩
  exact ⟨by linarith, by linarith, by simp only [w_e0] at he; linarith⟩

end Result14

/-! ## Axiom audit for all main theorems -/

#print axioms Result14.invariance_ge_of_deriv_pos_at_boundary
#print axioms Result14.supply_ode_closed_form
#print axioms Result14.theorem_5_1_keep_general
#print axioms Result14.theorem_5_1_keep_linear
#print axioms Result14.step1_s_deriv
#print axioms Result14.step1_g_deriv
#print axioms Result14.step1_standing_error
#print axioms Result14.step2_dulac_divergence
#print axioms Result14.step3_psi_strictConvexOn
#print axioms Result14.step3_psi_tangent_excess
#print axioms Result14.step3_psi_star_nonneg_iff
#print axioms Result14.step3_alpha_pos
#print axioms Result14.step3_D_nonneg
#print axioms Result14.step3_D_pos_of_ne
#print axioms Result14.step4_riccati_lower_bound
#print axioms Result14.step4_riccati_blowup_bound
#print axioms Result14.step5_jacobian_det
#print axioms Result14.step5_jacobian_trace
#print axioms Result14.step5_standing_error_repels
#print axioms Result14.step6_e_deriv_at_zero
#print axioms Result14.step6_nonreturn_exact
#print axioms Result14.step6_nonreturn_general
#print axioms Result14.drain_ode_closed_form
#print axioms Result14.prop_5_3_drain_iff
#print axioms Result14.prop_5_3_drain_lt_iff
#print axioms Result14.witness_parameters
#print axioms Result14.witness_dulac_D_pos
#print axioms Result14.witness_jacobian_repels
#print axioms Result14.witness_theorem_5_1
