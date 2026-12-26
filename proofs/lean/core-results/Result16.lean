import Mathlib

/-!
# Result 16: An error can end only because its end is expected

Self-contained Lean 4 / Mathlib formalization (upgraded) for Result 16 of
*The Price of Being Right* (Sebastian Sonntag, Edition v53.52).

Sources:
- `monograph/not-corrected/background/when-does-a-wrong-price-last/parts/5-expected.tex`
  (Theorem `wl:thm:expected`)
- `monograph/not-corrected/background/when-does-a-wrong-price-last/parts/5b-which.tex`
  (Theorems `wl:thm:one`, `wl:thm:cheap`, `wl:thm:otherside`)
- `wave218-big-results/core-lean/sources/result-16-error-ends-when-expected.txt`

Status: Upgraded from `Result16.lean` on M1PRO16 (no local Lean toolchain) to close
all concrete fixable items from `STATEMENT_CHECK.md`. Awaits re-compilation on M4
via `lean_slot.sh` against Lean 4.36 / Mathlib.

Structure:
- Part I: Model definitions, steady state `f*`, stake `x*`, and belief drift.
- Part II: No-arbitrage envelope formula (`wl:thm:expected` (i)) and escape above `e₀`.
- Part III: Touch function `Θ(e)`, exact upper bound `y₂`, and exact tangency /
  double-root existence (`wl:thm:expected` (ii)).
- Part IV: Cubic structure of `Θ(e)` for linear recruitment `b(e) = b₀ + β e`,
  exact derivative `hasDerivAt_theta_lin`, linear tangency existence,
  at-most-two-roots theorem on `(0, e₁)`, and IVT root existence (`wl:thm:expected` (iii)).
- Part V: Concavity lemma for `wl:thm:otherside` (`G(e) > a - ζ` on `[0, e₀]`).
- Part VI: Waiting-bound and contagion-step algebra for `wl:thm:cheap` (`wl:eq:wait`).
- Part VII: Concrete nonvacuous witnesses from the Section 3 benchmark table
  `(a, v, b₀, β, e₀) = (1, 1, 1/2, 4, 3/10)`, wired directly through Parts I–IV.

Notice on scope: Continuous-time stochastic inputs (Brownian motion, reflection
coupling, optimal stopping value function, shift invariance for `wl:thm:one`, and
probabilistic hitting-time bounds for `wl:thm:cheap`) are NOT axiomatized here;
they are mapped separately in `PROOF_MAP.md`. Everything in this file is proved
from standard Lean/Mathlib axioms with zero `sorry`, zero `admit`, and zero
`native_decide`.
-/

noncomputable section

namespace Result16

open Real Set Polynomial

/-! ## Part I: Model definitions and steady state -/

/-- Fixed-unit market parameters with recruitment function `b : ℝ → ℝ`. -/
structure Market where
  /-- Belief abandonment rate `a > 0`. -/
  a : ℝ
  /-- Unit valuation / belief scaling `v > 0`. -/
  v : ℝ
  /-- Recruitment function `b(e)`. -/
  b : ℝ → ℝ
  /-- Steady-state break-even error `e₀ = h / y`. -/
  e0 : ℝ
  ha : 0 < a
  hv : 0 < v
  he0 : 0 < e0

/-- Linear recruitment function `b(e) = b₀ + β e`. -/
def bLin (b0 β e : ℝ) : ℝ := b0 + β * e

/-- Net growth factor `G(e) = b(e) (1 - e / v)` at zero corrector stake (`f = e`). -/
def G (b : ℝ → ℝ) (v e : ℝ) : ℝ := b e * (1 - e / v)

/-- Steady-state belief level `f* = v (1 - a / b(e₀))`. -/
def steadyF (m : Market) : ℝ := m.v * (1 - m.a / m.b m.e0)

/-- Steady-state corrector stake `x* = f* - e₀`. -/
def steadyX (m : Market) : ℝ := steadyF m - m.e0

/-- Touch function `Θ(e) = e (a - G(e)) - y (e₀ - e)`. -/
def Theta (b : ℝ → ℝ) (a v e0 y e : ℝ) : ℝ :=
  e * (a - G b v e) - y * (e0 - e)

/-- Payout ratio `q(e) = e (a - G(e)) / (e₀ - e)` whose maximum on `(0, e₁)` is `y₂`. -/
def q (b : ℝ → ℝ) (a v e0 e : ℝ) : ℝ :=
  e * (a - G b v e) / (e0 - e)

/-- Steady-state stake identity: `x* = v (G(e₀) - a) / b(e₀)`. -/
theorem steadyX_eq_formula (m : Market) (hb : m.b m.e0 ≠ 0) :
    steadyX m = m.v * (G m.b m.v m.e0 - m.a) / m.b m.e0 := by
  unfold steadyX steadyF G
  have hv : m.v ≠ 0 := ne_of_gt m.hv
  field_simp [hb, hv]
  ring

/-- At the steady state `(e₀, f*)`, the belief level satisfies `f* < v`. -/
theorem steadyF_lt_v (m : Market) (hb : 0 < m.b m.e0) :
    steadyF m < m.v := by
  unfold steadyF
  have hpos : 0 < m.a / m.b m.e0 := div_pos m.ha hb
  nlinarith [m.hv]

/-- At the steady state `(e₀, f*)`, `G(e₀) > a` implies strictly positive stake `x* > 0`. -/
theorem steadyX_pos (m : Market) (hb : 0 < m.b m.e0) (hG : m.a < G m.b m.v m.e0) :
    0 < steadyX m := by
  rw [steadyX_eq_formula m (ne_of_gt hb)]
  apply div_pos
  · exact mul_pos m.hv (sub_pos.mpr hG)
  · exact hb

/-- At the steady state `(e₀, f*)`, `G(e₀) > a` and `e₀ > 0` imply `f* > 0`. -/
theorem steadyF_pos (m : Market) (hb : 0 < m.b m.e0) (hG : m.a < G m.b m.v m.e0) :
    0 < steadyF m := by
  have hx := steadyX_pos m hb hG
  unfold steadyX at hx
  linarith [m.he0]

/-- Belief drift at `(e₀, f*)` vanishes identically. -/
theorem steady_belief_drift_zero (m : Market) (hb : m.b m.e0 ≠ 0) :
    steadyF m * (m.b m.e0 * (1 - steadyF m / m.v) - m.a) = 0 := by
  unfold steadyF
  have hv : m.v ≠ 0 := ne_of_gt m.hv
  field_simp [hb, hv]
  ring

/-- Along a zero-stake segment (`f = e`), belief drift is `e (G(e) - a)`. -/
theorem zero_stake_drift_eq (b : ℝ → ℝ) (a v e : ℝ) :
    e * (b e * (1 - e / v) - a) = e * (G b v e - a) := by
  unfold G
  rfl

/-! ## Part II: No-arbitrage envelope formula (`wl:thm:expected` (i)) -/

/-- Derivative of the discounted gap `t ↦ exp(-y t) (e₀ - e(t))`. -/
theorem hasDerivAt_discount_gap {e : ℝ → ℝ} {e' y e0 t : ℝ}
    (he : HasDerivAt e e' t) :
    HasDerivAt (fun s => exp (-y * s) * (e0 - e s))
      (-exp (-y * t) * (e' - y * (e t - e0))) t := by
  have hlin : HasDerivAt (fun s => -y * s) (-y) t := by
    simpa using (hasDerivAt_id t).const_mul (-y)
  have hexp : HasDerivAt (fun s => exp (-y * s)) (exp (-y * t) * (-y)) t :=
    (hasDerivAt_exp (-y * t)).comp t hlin
  have hgap : HasDerivAt (fun s => e0 - e s) (-e') t := by
    have hsub := (hasDerivAt_const t e0).sub he
    rw [zero_sub] at hsub
    exact hsub
  have hmul := hexp.mul hgap
  convert hmul using 1
  ring

/-- If `e'(t) ≥ y (e(t) - e₀)` everywhere, the discounted gap is nonincreasing. -/
theorem discount_gap_antitone {e : ℝ → ℝ} {y e0 : ℝ}
    (hdiff : Differentiable ℝ e)
    (hge : ∀ t, y * (e t - e0) ≤ deriv e t) :
    Antitone (fun t => exp (-y * t) * (e0 - e t)) := by
  apply antitone_of_deriv_nonpos
  · intro t
    exact (hasDerivAt_discount_gap (hdiff t).hasDerivAt).differentiableAt
  · intro t
    rw [(hasDerivAt_discount_gap (hdiff t).hasDerivAt).deriv]
    have hexp : 0 ≤ exp (-y * t) := le_of_lt (exp_pos _)
    nlinarith [hge t]

/-- No-arbitrage upper bound: if `e ≤ f` and `t ↦ exp(-y t) (e₀ - e(t))` is antitone,
then for every `τ ≥ t`, `e(t) ≤ e₀ - exp(-y (τ - t)) (e₀ - f(τ))`. -/
theorem no_arb_upper_bound {e f : ℝ → ℝ} {y e0 t τ : ℝ}
    (hanti : Antitone (fun s => exp (-y * s) * (e0 - e s)))
    (hle : e τ ≤ f τ) (htτ : t ≤ τ) :
    e t ≤ e0 - exp (-y * (τ - t)) * (e0 - f τ) := by
  have h1 : exp (-y * τ) * (e0 - e τ) ≤ exp (-y * t) * (e0 - e t) := hanti htτ
  have h2 : exp (-y * τ) * (e0 - f τ) ≤ exp (-y * τ) * (e0 - e τ) := by
    apply mul_le_mul_of_nonneg_left _ (le_of_lt (exp_pos _))
    linarith
  have h3 : exp (-y * τ) * (e0 - f τ) ≤ exp (-y * t) * (e0 - e t) := le_trans h2 h1
  have hmul : exp (y * t) * (exp (-y * τ) * (e0 - f τ)) ≤
      exp (y * t) * (exp (-y * t) * (e0 - e t)) :=
    mul_le_mul_of_nonneg_left h3 (le_of_lt (exp_pos _))
  have hlhs : exp (y * t) * (exp (-y * τ) * (e0 - f τ)) =
      exp (-y * (τ - t)) * (e0 - f τ) := by
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hrhs : exp (y * t) * (exp (-y * t) * (e0 - e t)) = e0 - e t := by
    rw [← mul_assoc, ← Real.exp_add]
    have hzero : y * t + -y * t = 0 := by ring
    rw [hzero, Real.exp_zero, one_mul]
  rw [hlhs, hrhs] at hmul
  linarith

/-- Discounted gap is constant on any interval `[t₁, t₂]` where `e'(t) = y (e(t) - e₀)`. -/
theorem discount_gap_const {e : ℝ → ℝ} {y e0 t₁ t₂ : ℝ}
    (hdiff : ∀ t ∈ Icc t₁ t₂, HasDerivAt e (y * (e t - e0)) t)
    (ht : t₁ ≤ t₂) :
    exp (-y * t₂) * (e0 - e t₂) = exp (-y * t₁) * (e0 - e t₁) := by
  let g : ℝ → ℝ := fun s => exp (-y * s) * (e0 - e s)
  have hg : ∀ t ∈ Icc t₁ t₂, HasDerivAt g 0 t := by
    intro t htmem
    have h := hasDerivAt_discount_gap (y := y) (e0 := e0) (hdiff t htmem)
    convert h using 1
    ring
  have hcont : ContinuousOn g (Icc t₁ t₂) :=
    fun t htmem => (hg t htmem).continuousAt.continuousWithinAt
  have hdiff_on : DifferentiableOn ℝ g (interior (Icc t₁ t₂)) :=
    fun t htmem => (hg t (interior_subset htmem)).differentiableAt.differentiableWithinAt
  have hanti : AntitoneOn g (Icc t₁ t₂) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc t₁ t₂) hcont hdiff_on
    intro t htmem
    rw [(hg t (interior_subset htmem)).deriv]
  have hmono : MonotoneOn g (Icc t₁ t₂) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc t₁ t₂) hcont hdiff_on
    intro t htmem
    rw [(hg t (interior_subset htmem)).deriv]
  exact le_antisymm (hanti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht)
    (hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht)

/-- If `e(t₀) > e₀` and `e'(t) ≥ y (e(t) - e₀)` for all `t`, then `e(t)` grows at least
exponentially above `e₀`, contradicting any uniform upper bound `e(t) < v`. -/
theorem above_e0_no_uniform_bound {e : ℝ → ℝ} {y e0 v t₀ : ℝ}
    (hy : 0 < y) (hgt : e0 < e t₀)
    (hdiff : Differentiable ℝ e)
    (hge : ∀ t, y * (e t - e0) ≤ deriv e t)
    (hbound : ∀ t, e t < v) : False := by
  have hanti := discount_gap_antitone hdiff hge
  -- Pick τ ≥ t₀ large enough that (e t₀ - e₀) * exp(y * (τ - t₀)) > v - e₀
  let gap := e t₀ - e0
  have hgap : 0 < gap := sub_pos.mpr hgt
  let target := max 1 ((v - e0) / gap + 1)
  have htpos : 0 < target := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let τ := t₀ + Real.log target / y
  have hτ_ge : t₀ ≤ τ := by
    have hlog : 0 ≤ Real.log target := Real.log_nonneg (le_max_left _ _)
    have hdiv : 0 ≤ Real.log target / y := div_nonneg hlog (le_of_lt hy)
    linarith
  have h1 : exp (-y * τ) * (e0 - e τ) ≤ exp (-y * t₀) * (e0 - e t₀) := hanti hτ_ge
  have h2 : exp (y * (τ - t₀)) * gap ≤ e τ - e0 := by
    have hmul : exp (y * τ) * (exp (-y * τ) * (e0 - e τ)) ≤
        exp (y * τ) * (exp (-y * t₀) * (e0 - e t₀)) :=
      mul_le_mul_of_nonneg_left h1 (le_of_lt (exp_pos _))
    have hlhs : exp (y * τ) * (exp (-y * τ) * (e0 - e τ)) = e0 - e τ := by
      rw [← mul_assoc, ← Real.exp_add]
      have hz : y * τ + -y * τ = 0 := by ring
      rw [hz, Real.exp_zero, one_mul]
    have hrhs : exp (y * τ) * (exp (-y * t₀) * (e0 - e t₀)) =
        exp (y * (τ - t₀)) * (e0 - e t₀) := by
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [hlhs, hrhs] at hmul
    dsimp [gap]
    linarith
  have hexp_eq : exp (y * (τ - t₀)) = target := by
    dsimp [τ]
    have hsimp : y * (t₀ + Real.log target / y - t₀) = Real.log target := by
      have hy0 : y ≠ 0 := ne_of_gt hy
      field_simp [hy0]
      ring
    rw [hsimp, Real.exp_log htpos]
  rw [hexp_eq] at h2
  have htgt : (v - e0) / gap + 1 ≤ target := le_max_right _ _
  have hprod : v - e0 + gap ≤ target * gap := by
    have := mul_le_mul_of_nonneg_right htgt (le_of_lt hgap)
    have hga : gap ≠ 0 := ne_of_gt hgap
    field_simp [hga] at this
    linarith
  linarith [hbound τ]

/-! ## Part III: Touch function `Θ(e)` and exact upper bound `y₂` (`wl:thm:expected` (ii)) -/

/-- `Θ(e) = 0` is equivalent to the tangency condition `e (G(e) - a) = -y (e₀ - e)`. -/
theorem theta_eq_zero_iff (b : ℝ → ℝ) (a v e0 y e : ℝ) :
    Theta b a v e0 y e = 0 ↔ e * (G b v e - a) = -y * (e0 - e) := by
  unfold Theta
  constructor <;> intro h <;> linarith

/-- Factorization `Θ(e) = (e₀ - e) (q(e) - y)` for `e ≠ e₀`. -/
theorem theta_eq_mul_q_sub_y (b : ℝ → ℝ) (a v e0 y e : ℝ) (hne : e ≠ e0) :
    Theta b a v e0 y e = (e0 - e) * (q b a v e0 e - y) := by
  unfold Theta q
  have hsub : e0 - e ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  field_simp [hsub]

/-- At `e = 0`, `Θ(0) = -y e₀ < 0` whenever `y > 0` and `e₀ > 0`. -/
theorem theta_zero_neg (b : ℝ → ℝ) (a v e0 y : ℝ) (hy : 0 < y) (he0 : 0 < e0) :
    Theta b a v e0 y 0 < 0 := by
  unfold Theta
  nlinarith

/-- Whenever `G(e) ≥ a`, `e ≥ 0`, `e < e₀`, and `y > 0`, we have `Θ(e) < 0`. -/
theorem theta_neg_of_G_ge_a (b : ℝ → ℝ) (a v e0 y e : ℝ)
    (hy : 0 < y) (he : 0 ≤ e) (hlt : e < e0) (hG : a ≤ G b v e) :
    Theta b a v e0 y e < 0 := by
  unfold Theta
  have h1 : e * (a - G b v e) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos he (sub_nonpos.mpr hG)
  have h2 : 0 < y * (e0 - e) := mul_pos hy (sub_pos.mpr hlt)
  linarith

/-- At the lower root `e₁` where `G(e₁) = a`, `Θ(e₁) = -y (e₀ - e₁) < 0`. -/
theorem theta_e1_neg (b : ℝ → ℝ) (a v e0 y e1 : ℝ)
    (hy : 0 < y) (he1 : e1 < e0) (hG : G b v e1 = a) :
    Theta b a v e0 y e1 < 0 := by
  unfold Theta
  rw [hG]
  nlinarith

/-- If `y > y₂` (where `q(e) ≤ y₂` for all `e ∈ (0, e₁)`), then `Θ(e) < 0` on `(0, e₁)`. -/
theorem theta_neg_of_gt_y2 (b : ℝ → ℝ) (a v e0 y y2 e1 : ℝ)
    (he1 : e1 ≤ e0) (hmax : ∀ e ∈ Ioo 0 e1, q b a v e0 e ≤ y2) (hy : y2 < y) :
    ∀ e ∈ Ioo 0 e1, Theta b a v e0 y e < 0 := by
  intro e he
  have hlt : e < e0 := lt_of_lt_of_le he.2 he1
  rw [theta_eq_mul_q_sub_y b a v e0 y e (ne_of_lt hlt)]
  have hsub : 0 < e0 - e := sub_pos.mpr hlt
  have hq : q b a v e0 e - y < 0 := by linarith [hmax e he]
  exact mul_neg_of_pos_of_neg hsub hq

/-- Upper bound theorem (`wl:thm:expected` (ii)): if `y > y₂` and `G ≥ a` on `[e₁, e₀]`,
there is NO tangency point `e ∈ (0, e₀)` satisfying `Θ(e) = 0`. -/
theorem no_touch_above_y2 (b : ℝ → ℝ) (a v e0 y y2 e1 : ℝ)
    (hy_pos : 0 < y) (he1_le : e1 ≤ e0)
    (hG_ge : ∀ e ∈ Icc e1 e0, a ≤ G b v e)
    (hmax : ∀ e ∈ Ioo 0 e1, q b a v e0 e ≤ y2)
    (hy_gt : y2 < y) :
    ∀ e ∈ Ioo 0 e0, Theta b a v e0 y e ≠ 0 := by
  intro e he
  by_cases hlt : e < e1
  · exact ne_of_lt (theta_neg_of_gt_y2 b a v e0 y y2 e1 he1_le hmax hy_gt e ⟨he.1, hlt⟩)
  · have hge : e1 ≤ e := le_of_not_gt hlt
    exact ne_of_lt (theta_neg_of_G_ge_a b a v e0 y e hy_pos (le_of_lt he.1) he.2
      (hG_ge e ⟨hge, le_of_lt he.2⟩))

/-- Converse direction: any tangency point `e ∈ (0, e₀)` with `Θ(e) = 0` must lie in
`(0, e₁)` and satisfy `y = q(e)`. -/
theorem touch_in_Ioo_and_eq_q (b : ℝ → ℝ) (a v e0 y e1 e : ℝ)
    (hy_pos : 0 < y) (hG_ge : ∀ x ∈ Icc e1 e0, a ≤ G b v x)
    (he : e ∈ Ioo 0 e0) (hzero : Theta b a v e0 y e = 0) :
    e ∈ Ioo 0 e1 ∧ y = q b a v e0 e := by
  have hlt_e1 : e < e1 := by
    by_contra h
    have hge : e1 ≤ e := le_of_not_gt h
    have hneg := theta_neg_of_G_ge_a b a v e0 y e hy_pos (le_of_lt he.1) he.2
      (hG_ge e ⟨hge, le_of_lt he.2⟩)
    linarith
  have heq_y : y = q b a v e0 e := by
    rw [theta_eq_mul_q_sub_y b a v e0 y e (ne_of_lt he.2)] at hzero
    have hsub : e0 - e ≠ 0 := sub_ne_zero.mpr (ne_of_gt he.2)
    have := (mul_eq_zero.mp hzero).resolve_left hsub
    linarith
  exact ⟨⟨he.1, hlt_e1⟩, heq_y⟩

/-- Exact tangency / double-root existence at `y₂ = max_{e ∈ [0, e₁]} q(e)`
(`wl:thm:expected` (ii)): if `0 < e₁ < e₀`, `G` is continuous on `[0, e₁]` and
differentiable on `(0, e₁)`, `G(e₁) = a`, and `G(e_test) < a` for some
`e_test ∈ (0, e₁)`, then `q` attains a strictly positive maximum `y₂ = q(e*)`
at an interior point `e* ∈ (0, e₁)` where BOTH `Θ(e*, y₂) = 0` AND
`deriv (Θ(·, y₂)) e* = 0`. -/
theorem theta_tangency_exists (b : ℝ → ℝ) (a v e0 e1 : ℝ)
    (he1_pos : 0 < e1) (he1_lt : e1 < e0)
    (hG_cont : ContinuousOn (G b v) (Icc 0 e1))
    (hG_diff : ∀ e ∈ Ioo 0 e1, DifferentiableAt ℝ (G b v) e)
    (hG_e1 : G b v e1 = a)
    (hG_lt : ∃ e ∈ Ioo 0 e1, G b v e < a) :
    ∃ e_star ∈ Ioo 0 e1, ∃ y2 : ℝ,
      y2 = q b a v e0 e_star ∧
      0 < y2 ∧
      (∀ e ∈ Ioo 0 e1, q b a v e0 e ≤ y2) ∧
      Theta b a v e0 y2 e_star = 0 ∧
      deriv (Theta b a v e0 y2) e_star = 0 := by
  have hq_cont : ContinuousOn (q b a v e0) (Icc 0 e1) := by
    unfold q
    refine (continuousOn_id.mul (continuousOn_const.sub hG_cont)).div
      (continuousOn_const.sub continuousOn_id) ?_
    intro e he
    linarith [he.2, he1_lt]
  obtain ⟨e_star, he_star_Icc, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (le_of_lt he1_pos)) hq_cont
  let y2 : ℝ := q b a v e0 e_star
  obtain ⟨e_test, he_test_mem, hG_test⟩ := hG_lt
  have hq_test_pos : 0 < q b a v e0 e_test := by
    unfold q
    exact div_pos
      (mul_pos he_test_mem.1 (sub_pos.mpr hG_test))
      (sub_pos.mpr (lt_trans he_test_mem.2 he1_lt))
  have hy2_pos : 0 < y2 :=
    lt_of_lt_of_le hq_test_pos (hmax ⟨le_of_lt he_test_mem.1, le_of_lt he_test_mem.2⟩)
  have he_star_ne_zero : e_star ≠ 0 := by
    intro h0
    have hq0 : q b a v e0 0 = 0 := by unfold q; simp
    have hy0 : y2 = 0 := by dsimp [y2]; rw [h0, hq0]
    linarith
  have he_star_ne_e1 : e_star ≠ e1 := by
    intro h1
    have hq1 : q b a v e0 e1 = 0 := by unfold q; simp [hG_e1]
    have hy0 : y2 = 0 := by dsimp [y2]; rw [h1, hq1]
    linarith
  have he_star_mem : e_star ∈ Ioo 0 e1 :=
    ⟨lt_of_le_of_ne he_star_Icc.1 (Ne.symm he_star_ne_zero),
     lt_of_le_of_ne he_star_Icc.2 he_star_ne_e1⟩
  have he_lt_e0 : e_star < e0 := lt_trans he_star_mem.2 he1_lt
  have hloc : IsLocalMax (q b a v e0) e_star := by
    refine Filter.mem_of_superset (isOpen_Ioo.mem_nhds he_star_mem) ?_
    intro e he
    exact hmax ⟨le_of_lt he.1, le_of_lt he.2⟩
  have hq_deriv_zero : deriv (q b a v e0) e_star = 0 := hloc.deriv_eq_zero
  have hsub_ne : e0 - e_star ≠ 0 := sub_ne_zero.mpr (ne_of_gt he_lt_e0)
  have hdiff_q : DifferentiableAt ℝ (q b a v e0) e_star := by
    unfold q
    exact (differentiableAt_id.mul ((differentiableAt_const a).sub (hG_diff e_star he_star_mem))).div
      ((differentiableAt_const e0).sub differentiableAt_id) hsub_ne
  have hq_hasDeriv : HasDerivAt (q b a v e0) 0 e_star := by
    rw [← hq_deriv_zero]
    exact hdiff_q.hasDerivAt
  have hprod : HasDerivAt (fun e => (e0 - e) * (q b a v e0 e - y2))
      ((-1) * (q b a v e0 e_star - y2) + (e0 - e_star) * 0) e_star := by
    have h1 : HasDerivAt (fun e => e0 - e) (-1) e_star := by
      have hsub := (hasDerivAt_const e_star e0).sub (hasDerivAt_id e_star)
      rw [zero_sub] at hsub
      exact hsub
    have h2 : HasDerivAt (fun e => q b a v e0 e - y2) 0 e_star := by
      have hsub := hq_hasDeriv.sub (hasDerivAt_const e_star y2)
      rw [sub_zero] at hsub
      exact hsub
    exact h1.mul h2
  have hprod0 : HasDerivAt (fun e => (e0 - e) * (q b a v e0 e - y2)) 0 e_star := by
    simpa [y2] using hprod
  have hEq : Filter.EventuallyEq (nhds e_star) (Theta b a v e0 y2)
      (fun e => (e0 - e) * (q b a v e0 e - y2)) := by
    refine Filter.mem_of_superset (isOpen_Iio.mem_nhds he_lt_e0) ?_
    intro e he
    exact theta_eq_mul_q_sub_y b a v e0 y2 e (ne_of_lt he)
  have htheta_deriv : deriv (Theta b a v e0 y2) e_star = 0 :=
    (hprod0.congr_of_eventuallyEq hEq).deriv
  have htheta_zero : Theta b a v e0 y2 e_star = 0 := by
    rw [theta_eq_mul_q_sub_y b a v e0 y2 e_star (ne_of_lt he_lt_e0)]
    simp [y2]
  exact ⟨e_star, he_star_mem, y2, rfl, hy2_pos,
    fun e he => hmax ⟨le_of_lt he.1, le_of_lt he.2⟩,
    htheta_zero, htheta_deriv⟩

/-! ## Part IV: Cubic structure and root count for linear `b` (`wl:thm:expected` (iii)) -/

/-- The touch function `Θ` as an explicit cubic polynomial over `ℝ`. -/
def thetaPoly (b0 β a v e0 y : ℝ) : ℝ[X] :=
  C (β / v) * X ^ 3 + C ((b0 - β * v) / v) * X ^ 2 + C (a - b0 + y) * X - C (y * e0)

/-- Evaluation of `thetaPoly` agrees identically with `Theta (bLin b0 β)`. -/
theorem thetaPoly_eval (b0 β a v e0 y e : ℝ) (hv : v ≠ 0) :
    (thetaPoly b0 β a v e0 y).eval e = Theta (bLin b0 β) a v e0 y e := by
  unfold thetaPoly Theta G bLin
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X]
  field_simp [hv]
  ring

/-- `thetaPoly` has degree at most 3. -/
theorem thetaPoly_natDegree_le_three (b0 β a v e0 y : ℝ) :
    (thetaPoly b0 β a v e0 y).natDegree ≤ 3 := by
  unfold thetaPoly
  refine le_trans (natDegree_sub_le _ _) (max_le ?_ ?_)
  · refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
    · refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
      · exact le_trans (natDegree_C_mul_X_pow_le (β / v) 3) le_rfl
      · exact le_trans (natDegree_C_mul_X_pow_le ((b0 - β * v) / v) 2) (by norm_num)
    · exact le_trans (natDegree_C_mul_le _ _) (by simp)
  · rw [natDegree_C]; norm_num

/-- `thetaPoly` is nonzero whenever `y > 0` and `e₀ > 0` (since its constant term is `-y e₀ ≠ 0`). -/
theorem thetaPoly_ne_zero (b0 β a v e0 y : ℝ) (hy : 0 < y) (he0 : 0 < e0) :
    thetaPoly b0 β a v e0 y ≠ 0 := by
  intro h
  have heval : (thetaPoly b0 β a v e0 y).eval 0 = 0 := by rw [h, eval_zero]
  unfold thetaPoly at heval
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X] at heval
  nlinarith

/-- Exact derivative of the touch function `Θ(e)` for linear recruitment `b(e) = b₀ + β e`. -/
theorem hasDerivAt_theta_lin (b0 β a v e0 y e : ℝ) (hv : v ≠ 0) :
    HasDerivAt (Theta (bLin b0 β) a v e0 y)
      (3 * (β / v) * e ^ 2 + 2 * ((b0 - β * v) / v) * e + (a - b0 + y)) e := by
  have hfun : Theta (bLin b0 β) a v e0 y =
      fun x => (β / v) * x ^ 3 + ((b0 - β * v) / v) * x ^ 2 + (a - b0 + y) * x - y * e0 := by
    ext x
    rw [← thetaPoly_eval b0 β a v e0 y x hv]
    unfold thetaPoly
    simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X]
  rw [hfun]
  have h3 : HasDerivAt (fun x => (β / v) * x ^ 3) ((β / v) * (3 * e ^ 2)) e := by
    simpa using (hasDerivAt_pow 3 e).const_mul (β / v)
  have h2 : HasDerivAt (fun x => ((b0 - β * v) / v) * x ^ 2)
      (((b0 - β * v) / v) * (2 * e)) e := by
    simpa using (hasDerivAt_pow 2 e).const_mul ((b0 - β * v) / v)
  have h1 : HasDerivAt (fun x => (a - b0 + y) * x) (a - b0 + y) e := by
    simpa using (hasDerivAt_id e).const_mul (a - b0 + y)
  have h0 : HasDerivAt (fun _ : ℝ => y * e0) 0 e := hasDerivAt_const e (y * e0)
  convert ((h3.add h2).add h1).sub h0 using 1
  ring

/-- Linear-recruitment specialization of `theta_tangency_exists`: exact double-root
existence at `y₂ = max_{e ∈ [0, e₁]} q(e)`. -/
theorem theta_lin_tangency_exists (b0 β a v e0 e1 : ℝ)
    (_hv : 0 < v) (he1_pos : 0 < e1) (he1_lt : e1 < e0)
    (hG_e1 : G (bLin b0 β) v e1 = a)
    (hG_lt : ∃ e ∈ Ioo 0 e1, G (bLin b0 β) v e < a) :
    ∃ e_star ∈ Ioo 0 e1, ∃ y2 : ℝ,
      y2 = q (bLin b0 β) a v e0 e_star ∧
      0 < y2 ∧
      (∀ e ∈ Ioo 0 e1, q (bLin b0 β) a v e0 e ≤ y2) ∧
      Theta (bLin b0 β) a v e0 y2 e_star = 0 ∧
      deriv (Theta (bLin b0 β) a v e0 y2) e_star = 0 := by
  have hG_diff_all : Differentiable ℝ (G (bLin b0 β) v) := by
    unfold G bLin
    intro e
    exact ((differentiableAt_const b0).add ((differentiableAt_const β).mul differentiableAt_id)).mul
      ((differentiableAt_const (1 : ℝ)).sub (differentiableAt_id.div_const v))
  exact theta_tangency_exists (bLin b0 β) a v e0 e1 he1_pos he1_lt
    hG_diff_all.continuous.continuousOn
    (fun e _ => hG_diff_all e)
    hG_e1 hG_lt

/-- For linear `b` with `e₀ ∈ (e₁, e₂)`, `G(e₂) = a`, `y > 0`, `e₀ > 0`,
there exists a real root of `Θ` strictly above `e₀` (in `(e₀, e₂)`). -/
theorem theta_lin_exists_root_gt_e0 (b0 β a v e0 y e2 : ℝ)
    (hv : 0 < v) (hy : 0 < y) (he0 : 0 < e0)
    (he0_lt : e0 < e2) (hG_e0 : a < G (bLin b0 β) v e0) (hG_e2 : G (bLin b0 β) v e2 = a) :
    ∃ r ∈ Ioo e0 e2, Theta (bLin b0 β) a v e0 y r = 0 := by
  have hcont : ContinuousOn (Theta (bLin b0 β) a v e0 y) (Icc e0 e2) := by
    have hfun : Theta (bLin b0 β) a v e0 y = fun e => (thetaPoly b0 β a v e0 y).eval e := by
      ext e
      exact (thetaPoly_eval b0 β a v e0 y e (ne_of_gt hv)).symm
    rw [hfun]
    exact (thetaPoly b0 β a v e0 y).continuous.continuousOn
  have hneg : Theta (bLin b0 β) a v e0 y e0 < 0 := by
    unfold Theta
    nlinarith
  have hpos : 0 < Theta (bLin b0 β) a v e0 y e2 := by
    unfold Theta
    rw [hG_e2]
    nlinarith
  have hmem : (0 : ℝ) ∈ Ioo (Theta (bLin b0 β) a v e0 y e0) (Theta (bLin b0 β) a v e0 y e2) :=
    ⟨hneg, hpos⟩
  exact intermediate_value_Ioo (le_of_lt he0_lt) hcont hmem

/-- Key cubic root-count theorem (`wl:thm:expected` (iii)): for linear `b`, because one
real root lies in `(e₀, e₂)`, any finite set of distinct real roots strictly below `e₀`
has cardinality at most 2. In particular, `Θ` has at most 2 zeros in `(0, e₁)`. -/
theorem theta_lin_at_most_two_roots_lt_e0 (b0 β a v e0 y e2 : ℝ)
    (hv : 0 < v) (hy : 0 < y) (he0 : 0 < e0)
    (he0_lt : e0 < e2) (hG_e0 : a < G (bLin b0 β) v e0) (hG_e2 : G (bLin b0 β) v e2 = a)
    (S : Finset ℝ)
    (hS_lt : ∀ x ∈ S, x < e0)
    (hS_root : ∀ x ∈ S, Theta (bLin b0 β) a v e0 y x = 0) :
    S.card ≤ 2 := by
  obtain ⟨r, hr_mem, hr_zero⟩ :=
    theta_lin_exists_root_gt_e0 b0 β a v e0 y e2 hv hy he0 he0_lt hG_e0 hG_e2
  let P := thetaPoly b0 β a v e0 y
  have hP_ne : P ≠ 0 := thetaPoly_ne_zero b0 β a v e0 y hy he0
  have hr_not_in : r ∉ S := by
    intro hmem
    linarith [hS_lt r hmem, hr_mem.1]
  have hsub : insert r S ⊆ P.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot]
    rw [thetaPoly_eval b0 β a v e0 y x (ne_of_gt hv)]
    rcases Finset.mem_insert.mp hx with rfl | hxS
    · exact hr_zero
    · exact hS_root x hxS
  have hcard_le : (insert r S).card ≤ 3 :=
    le_trans (Finset.card_le_card hsub)
      (le_trans (Multiset.toFinset_card_le P.roots)
        (le_trans (Polynomial.card_roots' P)
          (thetaPoly_natDegree_le_three b0 β a v e0 y)))
  have hins : (insert r S).card = S.card + 1 := by simp [hr_not_in]
  omega

/-- If `Θ(e_mid) > 0` for some `e_mid ∈ (0, e₁)` with `Θ(0) < 0` and `Θ(e₁) < 0`,
then `Θ` has two distinct zeros `r₁ ∈ (0, e_mid)` and `r₂ ∈ (e_mid, e₁)`. -/
theorem theta_lin_exists_two_roots_of_pos (b0 β a v e0 y e1 e_mid : ℝ)
    (hv : 0 < v) (hy : 0 < y) (he0 : 0 < e0)
    (hmid : e_mid ∈ Ioo 0 e1) (he1_lt : e1 < e0)
    (hG_e1 : G (bLin b0 β) v e1 = a)
    (hpos : 0 < Theta (bLin b0 β) a v e0 y e_mid) :
    ∃ r₁ ∈ Ioo 0 e_mid, ∃ r₂ ∈ Ioo e_mid e1,
      Theta (bLin b0 β) a v e0 y r₁ = 0 ∧ Theta (bLin b0 β) a v e0 y r₂ = 0 ∧ r₁ < r₂ := by
  have hcont_all : Continuous (Theta (bLin b0 β) a v e0 y) := by
    have hfun : Theta (bLin b0 β) a v e0 y = fun e => (thetaPoly b0 β a v e0 y).eval e := by
      ext e
      exact (thetaPoly_eval b0 β a v e0 y e (ne_of_gt hv)).symm
    rw [hfun]
    exact (thetaPoly b0 β a v e0 y).continuous
  have hneg0 : Theta (bLin b0 β) a v e0 y 0 < 0 :=
    theta_zero_neg (bLin b0 β) a v e0 y hy he0
  have hneg1 : Theta (bLin b0 β) a v e0 y e1 < 0 :=
    theta_e1_neg (bLin b0 β) a v e0 y e1 hy he1_lt hG_e1
  obtain ⟨r₁, hr₁_mem, hr₁_zero⟩ :=
    intermediate_value_Ioo (le_of_lt hmid.1) hcont_all.continuousOn ⟨hneg0, hpos⟩
  obtain ⟨r₂, hr₂_mem, hr₂_zero⟩ :=
    intermediate_value_Ioo' (le_of_lt hmid.2) hcont_all.continuousOn ⟨hneg1, hpos⟩
  exact ⟨r₁, hr₁_mem, r₂, hr₂_mem, hr₁_zero, hr₂_zero, lt_trans hr₁_mem.2 hr₂_mem.1⟩

/-! ## Part V: Concavity lemma for `wl:thm:otherside` -/

/-- Algebraic convexity of `e ↦ 1 / (1 - e / v)` on `[0, v)`:
for `λ ∈ [0, 1]` and `0 ≤ e₀ < v`,
`1 / (1 - (λ * e₀) / v) ≤ (1 - λ) * 1 + λ * (1 / (1 - e₀ / v))`. -/
theorem inv_one_sub_le_chord {v e0 lam : ℝ}
    (hv : 0 < v) (he0_pos : 0 ≤ e0) (he0_lt : e0 < v)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    1 / (1 - lam * e0 / v) ≤ (1 - lam) * 1 + lam * (1 / (1 - e0 / v)) := by
  have hd0 : 0 < 1 - e0 / v := by
    have : e0 / v < 1 := (div_lt_one hv).mpr he0_lt
    linarith
  have hd : 0 < 1 - lam * e0 / v := by
    have hle : lam * e0 ≤ e0 := by nlinarith
    have : lam * e0 / v ≤ e0 / v := div_le_div_of_nonneg_right hle (le_of_lt hv)
    linarith
  have hdiff_nn : 0 ≤ ((1 - lam) * 1 + lam * (1 / (1 - e0 / v))) - 1 / (1 - lam * e0 / v) := by
    have hd0_ne : 1 - e0 / v ≠ 0 := ne_of_gt hd0
    have hd_ne : 1 - lam * e0 / v ≠ 0 := ne_of_gt hd
    have hv_ne : v ≠ 0 := ne_of_gt hv
    have hsub_ne : v - lam * e0 ≠ 0 := by nlinarith
    have hsub0_ne : v - e0 ≠ 0 := by nlinarith
    have hrew : ((1 - lam) * 1 + lam * (1 / (1 - e0 / v))) - 1 / (1 - lam * e0 / v) =
        lam * (1 - lam) * (e0 / v) ^ 2 / ((1 - e0 / v) * (1 - lam * e0 / v)) := by
      field_simp [hd0_ne, hd_ne, hv_ne, hsub_ne, hsub0_ne]
      ring
    rw [hrew]
    apply div_nonneg
    · exact mul_nonneg (mul_nonneg hlam0 (sub_nonneg.mpr hlam1)) (sq_nonneg _)
    · exact mul_nonneg (le_of_lt hd0) (le_of_lt hd)
  linarith

/-- Key concavity lemma for `wl:thm:otherside`: if `b` is concave on `[0, e₀]` (endpoint form),
`0 < e₀ < v`, `c = a - ζ > 0`, `b(0) > c`, and `G(e₀) > c`, then `G(e) > c` for ALL `e ∈ [0, e₀]`. -/
theorem otherside_G_gt {b : ℝ → ℝ} {v e0 c : ℝ}
    (hv : 0 < v) (he0_pos : 0 < e0) (he0_lt : e0 < v) (hc : 0 < c)
    (hb_conc : ∀ lam ∈ Icc (0 : ℝ) 1, (1 - lam) * b 0 + lam * b e0 ≤ b (lam * e0))
    (h0 : c < b 0) (he0_G : c < G b v e0) :
    ∀ e ∈ Icc 0 e0, c < G b v e := by
  intro e he
  let lam := e / e0
  have hlam0 : 0 ≤ lam := div_nonneg he.1 (le_of_lt he0_pos)
  have hlam1 : lam ≤ 1 := (div_le_one he0_pos).mpr he.2
  have he_eq : lam * e0 = e := div_mul_cancel₀ e (ne_of_gt he0_pos)
  have hd0 : 0 < 1 - e0 / v := by
    have : e0 / v < 1 := (div_lt_one hv).mpr he0_lt
    linarith
  have hd : 0 < 1 - e / v := by
    have : e / v ≤ e0 / v := div_le_div_of_nonneg_right he.2 (le_of_lt hv)
    linarith
  have hb_e0 : c / (1 - e0 / v) < b e0 := by
    unfold G at he0_G
    exact (div_lt_iff₀ hd0).mpr he0_G
  have hchord : c / (1 - e / v) ≤ (1 - lam) * c + lam * (c / (1 - e0 / v)) := by
    have hinv := inv_one_sub_le_chord hv (le_of_lt he0_pos) he0_lt hlam0 hlam1
    rw [he_eq] at hinv
    have hmul := mul_le_mul_of_nonneg_left hinv (le_of_lt hc)
    have hlhs : c * (1 / (1 - e / v)) = c / (1 - e / v) := by ring
    have hrhs : c * ((1 - lam) * 1 + lam * (1 / (1 - e0 / v))) =
        (1 - lam) * c + lam * (c / (1 - e0 / v)) := by ring
    rw [hlhs, hrhs] at hmul
    exact hmul
  have hstrict : (1 - lam) * c + lam * (c / (1 - e0 / v)) <
      (1 - lam) * b 0 + lam * b e0 := by
    by_cases hlam_zero : lam = 0
    · rw [hlam_zero]; linarith
    · have hlam_pos : 0 < lam := lt_of_le_of_ne hlam0 (Ne.symm hlam_zero)
      have hterm1 : (1 - lam) * c ≤ (1 - lam) * b 0 :=
        mul_le_mul_of_nonneg_left (le_of_lt h0) (sub_nonneg.mpr hlam1)
      have hterm2 : lam * (c / (1 - e0 / v)) < lam * b e0 :=
        mul_lt_mul_of_pos_left hb_e0 hlam_pos
      linarith
  have hb_ge : (1 - lam) * b 0 + lam * b e0 ≤ b e := by
    have := hb_conc lam ⟨hlam0, hlam1⟩
    rwa [he_eq] at this
  have hdiv_lt : c / (1 - e / v) < b e :=
    lt_of_le_of_lt hchord (lt_of_lt_of_le hstrict hb_ge)
  unfold G
  exact (div_lt_iff₀ hd).mp hdiv_lt

/-- Consequently, under the `wl:thm:otherside` hypotheses, the zero-stake belief drift
`e (G(e) - (a - ζ))` is strictly positive throughout `(0, e₀]`. -/
theorem otherside_drift_pos {b : ℝ → ℝ} {v e0 c : ℝ}
    (hv : 0 < v) (he0_pos : 0 < e0) (he0_lt : e0 < v) (hc : 0 < c)
    (hb_conc : ∀ lam ∈ Icc (0 : ℝ) 1, (1 - lam) * b 0 + lam * b e0 ≤ b (lam * e0))
    (h0 : c < b 0) (he0_G : c < G b v e0) :
    ∀ e ∈ Ioc 0 e0, 0 < e * (G b v e - c) := by
  intro e he
  exact mul_pos he.1 (sub_pos.mpr (otherside_G_gt hv he0_pos he0_lt hc hb_conc h0 he0_G e
    ⟨le_of_lt he.1, he.2⟩))

/-! ## Part VI: Cheap-bet waiting inequality algebra (`wl:thm:cheap`, `wl:eq:wait`) -/

/-- Elementary exponential lower bound: `1 - u ≤ exp(-u)` for all `u : ℝ`. -/
theorem one_sub_le_exp_neg (u : ℝ) : 1 - u ≤ exp (-u) := by
  have := Real.add_one_le_exp (-u)
  linarith

/-- Pointwise deterministic version of `wl:eq:wait`:
from `e₀ - e_t ≥ exp(-y (τ - t)) (e₀ - e_τ)` with `h = y e₀`, `0 ≤ y`, `0 ≤ e₀`, `t ≤ τ`,
and `|e_τ| ≤ C`, we get `e_t ≤ e_τ + (h + C y) (τ - t)`. -/
theorem waiting_bound_pointwise {e_t e_tau e0 y h C t τ : ℝ}
    (hy : 0 ≤ y) (he0 : 0 ≤ e0) (htτ : t ≤ τ) (hh : h = y * e0) (hC : |e_tau| ≤ C)
    (hsuper : exp (-y * (τ - t)) * (e0 - e_tau) ≤ e0 - e_t) :
    e_t ≤ e_tau + (h + C * y) * (τ - t) := by
  have hC_lo : -C ≤ e_tau := (abs_le.mp hC).1
  have hC_nn : 0 ≤ C := le_trans (abs_nonneg e_tau) hC
  by_cases hgap : 0 ≤ e0 - e_tau
  · have h1 : 1 - y * (τ - t) ≤ exp (-y * (τ - t)) := by
      simpa [neg_mul] using one_sub_le_exp_neg (y * (τ - t))
    have h2 : (1 - y * (τ - t)) * (e0 - e_tau) ≤ exp (-y * (τ - t)) * (e0 - e_tau) :=
      mul_le_mul_of_nonneg_right h1 hgap
    have h3 : e_t ≤ e_tau + y * (τ - t) * (e0 - e_tau) := by linarith
    have h4 : y * (e0 - e_tau) ≤ h + C * y := by
      rw [hh]
      nlinarith
    have h5 : y * (τ - t) * (e0 - e_tau) ≤ (h + C * y) * (τ - t) := by
      have : (τ - t) * (y * (e0 - e_tau)) ≤ (τ - t) * (h + C * y) :=
        mul_le_mul_of_nonneg_left h4 (sub_nonneg.mpr htτ)
      linarith
    linarith
  · have hneg : e0 - e_tau < 0 := lt_of_not_ge hgap
    have hlt_exp : exp (-y * (τ - t)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith
    have h1 : 1 * (e0 - e_tau) ≤ exp (-y * (τ - t)) * (e0 - e_tau) := by
      nlinarith
    have h2 : e_t ≤ e_tau := by linarith
    have hnonneg : 0 ≤ (h + C * y) * (τ - t) := by
      apply mul_nonneg _ (sub_nonneg.mpr htτ)
      rw [hh]
      nlinarith
    linarith

/-- Contagion induction step arithmetic: if the error is bounded by
`e* / 2 + C (K + 1) / √T' + (h + C y) T'` and the two trailing terms are each at most
`e* / 4`, the bound closes at `e*`. -/
theorem contagion_step_ineq {err e_star C K T' h y : ℝ}
    (hbound : err ≤ e_star / 2 + C * (K + 1) / Real.sqrt T' + (h + C * y) * T')
    (hprob : C * (K + 1) / Real.sqrt T' ≤ e_star / 4)
    (hwait : (h + C * y) * T' ≤ e_star / 4) :
    err ≤ e_star := by
  linarith

/-! ## Part VII: Concrete nonvacuous witnesses from the worked table -/

/-- Benchmark row 2 from Section 3 of the source text:
`a = 1`, `v = 1`, `b(e) = 1/2 + 4 e`, `e₀ = 3/10`. -/
def benchMarket : Market where
  a := 1
  v := 1
  b := bLin (1 / 2) 4
  e0 := 3 / 10
  ha := by norm_num
  hv := by norm_num
  he0 := by norm_num

/-- Exact lower root `e₁ = (7 - √17) / 16 ≈ 0.1798` of `G(e) = 1` for `benchMarket`. -/
def benchE1 : ℝ := (7 - Real.sqrt 17) / 16

/-- Exact upper root `e₂ = (7 + √17) / 16 ≈ 0.6952` of `G(e) = 1` for `benchMarket`. -/
def benchE2 : ℝ := (7 + Real.sqrt 17) / 16

/-- Exact specification of `benchE1`: `benchE1 ∈ (1/10, 18/100) ⊆ (0, 3/10)` and `G(benchE1) = 1`. -/
theorem benchE1_spec :
    benchE1 ∈ Ioo (1 / 10 : ℝ) (18 / 100) ∧ G (bLin (1 / 2) 4) 1 benchE1 = 1 := by
  have hsqrt_pos : 0 < Real.sqrt 17 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_sq : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hlo : 206 / 50 < Real.sqrt 17 := by nlinarith
  have hhi : Real.sqrt 17 < 54 / 10 := by nlinarith
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · unfold benchE1; linarith
  · unfold benchE1; linarith
  · unfold G bLin benchE1
    have hmul : (1 / 2 + 4 * ((7 - Real.sqrt 17) / 16)) * (1 - (7 - Real.sqrt 17) / 16 / 1) =
        1 + (17 - Real.sqrt 17 ^ 2) / 64 := by ring
    rw [hmul, hsqrt_sq]
    norm_num

/-- Exact specification of `benchE2`: `benchE2 ∈ (3/10, 7/10)` and `G(benchE2) = 1`. -/
theorem benchE2_spec :
    benchE2 ∈ Ioo (3 / 10 : ℝ) (7 / 10) ∧ G (bLin (1 / 2) 4) 1 benchE2 = 1 := by
  have hsqrt_pos : 0 < Real.sqrt 17 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_sq : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hhi : Real.sqrt 17 < 42 / 10 := by nlinarith
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · unfold benchE2; linarith
  · unfold benchE2; linarith
  · unfold G bLin benchE2
    have hmul : (1 / 2 + 4 * ((7 + Real.sqrt 17) / 16)) * (1 - (7 + Real.sqrt 17) / 16 / 1) =
        1 + (17 - Real.sqrt 17 ^ 2) / 64 := by ring
    rw [hmul, hsqrt_sq]
    norm_num

/-- On `[benchE1, benchE2]` (and hence on `[benchE1, 3/10]`), `G(e) ≥ 1`. -/
theorem benchG_ge_one_on_Icc (e : ℝ) (he : e ∈ Icc benchE1 benchE2) :
    1 ≤ G (bLin (1 / 2) 4) 1 e := by
  have hsqrt_sq : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hmul : -4 * (e - (7 - Real.sqrt 17) / 16) * (e - (7 + Real.sqrt 17) / 16) =
      -4 * e ^ 2 + (7 / 2) * e - (49 - Real.sqrt 17 ^ 2) / 64 := by ring
  rw [hsqrt_sq] at hmul
  have hfac : G (bLin (1 / 2) 4) 1 e - 1 = -4 * (e - benchE1) * (e - benchE2) := by
    unfold G bLin benchE1 benchE2
    linarith [hmul]
  have hprod : 0 ≤ -4 * (e - benchE1) * (e - benchE2) := by
    have h1 : 0 ≤ e - benchE1 := sub_nonneg.mpr he.1
    have h2 : e - benchE2 ≤ 0 := sub_nonpos.mpr he.2
    nlinarith
  linarith

/-- Exact algebraic certificate that `q(e) ≤ 99/1000` for all `e ∈ (0, benchE1)`,
proved via the single shift `u = e - 1/10` (no case split needed). -/
theorem bench_q_le_0099 (e : ℝ) (he : e ∈ Ioo 0 benchE1) :
    q (bLin (1 / 2) 4) 1 1 (3 / 10) e ≤ 99 / 1000 := by
  have he1_lt_018 : benchE1 < 18 / 100 := benchE1_spec.1.2
  have he_lt_e0 : e < 3 / 10 := by linarith [he.2, he1_lt_018]
  let u : ℝ := e - 1 / 10
  have hu_hi : u ≤ 2 / 25 := by dsimp [u]; linarith [he.2, he1_lt_018]
  have htheta_eq : Theta (bLin (1 / 2) 4) 1 1 (3 / 10) (99 / 1000) e =
      4 * u ^ 3 - (23 / 10) * u ^ 2 + (19 / 1000) * u - 1 / 1250 := by
    unfold Theta G bLin
    dsimp [u]
    ring
  have hcube : 4 * u ^ 3 ≤ (8 / 25) * u ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hu_hi (sq_nonneg u)
    nlinarith
  have hquad_neg : -(99 / 50) * u ^ 2 + (19 / 1000) * u - 1 / 1250 < 0 := by
    have hcomp : -(99 / 50) * u ^ 2 + (19 / 1000) * u - 1 / 1250 =
        -((99 / 50) * (u - 19 / 3960) ^ 2 + 239 / 316800) := by ring
    rw [hcomp]
    nlinarith [sq_nonneg (u - 19 / 3960)]
  have htheta_neg : Theta (bLin (1 / 2) 4) 1 1 (3 / 10) (99 / 1000) e < 0 := by
    linarith [htheta_eq, hcube, hquad_neg]
  rw [theta_eq_mul_q_sub_y (bLin (1 / 2) 4) 1 1 (3 / 10) (99 / 1000) e (ne_of_lt he_lt_e0)] at htheta_neg
  have hsub_pos : 0 < 3 / 10 - e := sub_pos.mpr he_lt_e0
  have hdiff_neg : q (bLin (1 / 2) 4) 1 1 (3 / 10) e - 99 / 1000 < 0 := by
    by_contra h
    have hge : 0 ≤ q (bLin (1 / 2) 4) 1 1 (3 / 10) e - 99 / 1000 := le_of_not_gt h
    nlinarith
  linarith

/-- Exact steady-state verification for benchmark row 2:
`b(3/10) = 17/10`, `G(3/10) = 119/100 > 1`, `f* = 7/17`, `x* = 19/170 > 0`.
Wired directly through `steadyX_eq_formula` and `steadyX_pos` from Part I. -/
theorem witness_steady_state :
    benchMarket.b benchMarket.e0 = 17 / 10 ∧
    G benchMarket.b benchMarket.v benchMarket.e0 = 119 / 100 ∧
    steadyF benchMarket = 7 / 17 ∧
    steadyX benchMarket = 19 / 170 ∧
    0 < steadyX benchMarket := by
  have hb_eq : benchMarket.b benchMarket.e0 = 17 / 10 := by
    simp only [benchMarket, bLin]; norm_num
  have hG_eq : G benchMarket.b benchMarket.v benchMarket.e0 = 119 / 100 := by
    simp only [benchMarket, G, bLin]; norm_num
  have hf_eq : steadyF benchMarket = 7 / 17 := by
    simp only [benchMarket, steadyF, bLin]; norm_num
  have hb_pos : 0 < benchMarket.b benchMarket.e0 := by linarith [hb_eq]
  have hG_gt : benchMarket.a < G benchMarket.b benchMarket.v benchMarket.e0 := by
    change (1 : ℝ) < G benchMarket.b benchMarket.v benchMarket.e0
    linarith [hG_eq]
  have hx_eq : steadyX benchMarket = 19 / 170 := by
    rw [steadyX_eq_formula benchMarket (ne_of_gt hb_pos), hG_eq, hb_eq]
    change (1 : ℝ) * (119 / 100 - 1) / (17 / 10) = 19 / 170
    norm_num
  have hx_pos : 0 < steadyX benchMarket := steadyX_pos benchMarket hb_pos hG_gt
  exact ⟨hb_eq, hG_eq, hf_eq, hx_eq, hx_pos⟩

/-- Additional Part I steady-state theorems instantiated on `benchMarket`:
`f* < v`, `f* > 0`, and zero belief drift at `(e₀, f*)`. -/
theorem witness_steady_state_corollaries :
    steadyF benchMarket < benchMarket.v ∧
    0 < steadyF benchMarket ∧
    steadyF benchMarket * (benchMarket.b benchMarket.e0 * (1 - steadyF benchMarket / benchMarket.v) - benchMarket.a) = 0 := by
  have hb_pos : 0 < benchMarket.b benchMarket.e0 := by
    rw [witness_steady_state.1]; norm_num
  have hG_gt : benchMarket.a < G benchMarket.b benchMarket.v benchMarket.e0 := by
    change (1 : ℝ) < G benchMarket.b benchMarket.v benchMarket.e0
    rw [witness_steady_state.2.1]; norm_num
  exact ⟨steadyF_lt_v benchMarket hb_pos,
    steadyF_pos benchMarket hb_pos hG_gt,
    steady_belief_drift_zero benchMarket (ne_of_gt hb_pos)⟩

/-- At `y = 4/100 = 0.04` (below `y₂ ≈ 0.0951`), the benchmark touch function has
two distinct roots in `(0, 3/10)` and a third root in `(3/10, 7/10)`.
Wired directly through `theta_lin_exists_two_roots_of_pos` and
`theta_lin_exists_root_gt_e0` from Part IV (using exact `benchE1` and `benchE2`). -/
theorem witness_y_004_roots :
    ∃ r₁ ∈ Ioo (0 : ℝ) (1 / 10), ∃ r₂ ∈ Ioo (1 / 10 : ℝ) (3 / 10),
    ∃ r₃ ∈ Ioo (3 / 10 : ℝ) (7 / 10),
      Theta (bLin (1 / 2) 4) 1 1 (3 / 10) (4 / 100) r₁ = 0 ∧
      Theta (bLin (1 / 2) 4) 1 1 (3 / 10) (4 / 100) r₂ = 0 ∧
      Theta (bLin (1 / 2) 4) 1 1 (3 / 10) (4 / 100) r₃ = 0 ∧
      r₁ < r₂ ∧ r₂ < r₃ := by
  have he1_lo : (1 / 10 : ℝ) < benchE1 := benchE1_spec.1.1
  have he1_hi : benchE1 < 3 / 10 := by linarith [benchE1_spec.1.2]
  have he2_lo : (3 / 10 : ℝ) < benchE2 := benchE2_spec.1.1
  have he2_hi : benchE2 < 7 / 10 := benchE2_spec.1.2
  have hpos_mid : 0 < Theta (bLin (1 / 2) 4) 1 1 (3 / 10) (4 / 100) (1 / 10) := by
    unfold Theta G bLin; norm_num
  have hG_e0 : (1 : ℝ) < G (bLin (1 / 2) 4) 1 (3 / 10) := by
    unfold G bLin; norm_num
  obtain ⟨r₁, hr₁, r₂, hr₂, hz₁, hz₂, hr₁₂⟩ :=
    theta_lin_exists_two_roots_of_pos (1 / 2) 4 1 1 (3 / 10) (4 / 100) benchE1 (1 / 10)
      (by norm_num) (by norm_num) (by norm_num)
      ⟨by norm_num, he1_lo⟩ he1_hi benchE1_spec.2 hpos_mid
  obtain ⟨r₃, hr₃, hz₃⟩ :=
    theta_lin_exists_root_gt_e0 (1 / 2) 4 1 1 (3 / 10) (4 / 100) benchE2
      (by norm_num) (by norm_num) (by norm_num)
      he2_lo hG_e0 benchE2_spec.2
  have hr₂' : r₂ ∈ Ioo (1 / 10 : ℝ) (3 / 10) := ⟨hr₂.1, lt_trans hr₂.2 he1_hi⟩
  have hr₃' : r₃ ∈ Ioo (3 / 10 : ℝ) (7 / 10) := ⟨hr₃.1, lt_trans hr₃.2 he2_hi⟩
  exact ⟨r₁, hr₁, r₂, hr₂', r₃, hr₃', hz₁, hz₂, hz₃, hr₁₂, lt_trans hr₂'.2 hr₃'.1⟩

/-- Exact simple-root witness from the Section 3 plot: at `y = 0.095 = 95/1000`,
`e = 1/10 = 0.1` is an exact simple root of `Θ(e) = 0` (NOT a tangency / double root,
since `95/1000 < y₂ ≈ 0.0951` and `deriv Θ (1/10) = 3/200 ≠ 0`).
Wired through `theta_eq_mul_q_sub_y` from Part III. -/
theorem witness_y_0095_exact_root :
    Theta (bLin (1 / 2) 4) 1 1 (3 / 10) (95 / 1000) (1 / 10) = 0 := by
  rw [theta_eq_mul_q_sub_y (bLin (1 / 2) 4) 1 1 (3 / 10) (95 / 1000) (1 / 10) (by norm_num)]
  have hq : q (bLin (1 / 2) 4) 1 1 (3 / 10) (1 / 10) = 95 / 1000 := by
    unfold q G bLin; norm_num
  rw [hq, sub_self, mul_zero]

/-- Companion certification that `(y, e) = (95/1000, 1/10)` lies in `(0, benchE1)`,
satisfies `q(1/10) = 95/1000` (via `touch_in_Ioo_and_eq_q`), and is a **simple** root
with `deriv Θ (1/10) = 3/200 ≠ 0` (via `hasDerivAt_theta_lin`). -/
theorem witness_y_0095_simple_root :
    (1 / 10 : ℝ) ∈ Ioo 0 benchE1 ∧
    (95 / 1000 : ℝ) = q (bLin (1 / 2) 4) 1 1 (3 / 10) (1 / 10) ∧
    deriv (Theta (bLin (1 / 2) 4) 1 1 (3 / 10) (95 / 1000)) (1 / 10) = 3 / 200 ∧
    deriv (Theta (bLin (1 / 2) 4) 1 1 (3 / 10) (95 / 1000)) (1 / 10) ≠ 0 := by
  have he1_hi : benchE1 < 3 / 10 := by linarith [benchE1_spec.1.2]
  have he2_lo : (3 / 10 : ℝ) < benchE2 := benchE2_spec.1.1
  have hG_ge : ∀ x ∈ Icc benchE1 (3 / 10), (1 : ℝ) ≤ G (bLin (1 / 2) 4) 1 x :=
    fun x hx => benchG_ge_one_on_Icc x ⟨hx.1, le_trans hx.2 (le_of_lt he2_lo)⟩
  have htouch :=
    touch_in_Ioo_and_eq_q (bLin (1 / 2) 4) 1 1 (3 / 10) (95 / 1000) benchE1 (1 / 10)
      (by norm_num) hG_ge ⟨by norm_num, by norm_num⟩ witness_y_0095_exact_root
  have hderiv : deriv (Theta (bLin (1 / 2) 4) 1 1 (3 / 10) (95 / 1000)) (1 / 10) = 3 / 200 := by
    rw [(hasDerivAt_theta_lin (1 / 2) 4 1 1 (3 / 10) (95 / 1000) (1 / 10) (by norm_num)).deriv]
    norm_num
  exact ⟨htouch.1, htouch.2, hderiv, by rw [hderiv]; norm_num⟩

/-- Exact tangency / double-root witness on `benchMarket`: instantiates
`theta_lin_tangency_exists` to obtain the true maximum `y₂ = max_{e ∈ (0, benchE1)} q(e)`
at an interior point `e* ∈ (0, benchE1)` with `Θ(e*, y₂) = 0` and `deriv Θ e* = 0`. -/
theorem witness_bench_tangency :
    ∃ e_star ∈ Ioo 0 benchE1, ∃ y2 : ℝ,
      y2 = q (bLin (1 / 2) 4) 1 1 (3 / 10) e_star ∧
      0 < y2 ∧
      (∀ e ∈ Ioo 0 benchE1, q (bLin (1 / 2) 4) 1 1 (3 / 10) e ≤ y2) ∧
      Theta (bLin (1 / 2) 4) 1 1 (3 / 10) y2 e_star = 0 ∧
      deriv (Theta (bLin (1 / 2) 4) 1 1 (3 / 10) y2) e_star = 0 := by
  have he1_pos : 0 < benchE1 := by linarith [benchE1_spec.1.1]
  have he1_lt : benchE1 < 3 / 10 := by linarith [benchE1_spec.1.2]
  have hG_lt : ∃ e ∈ Ioo 0 benchE1, G (bLin (1 / 2) 4) 1 e < 1 :=
    ⟨1 / 10, ⟨by norm_num, benchE1_spec.1.1⟩, by unfold G bLin; norm_num⟩
  exact theta_lin_tangency_exists (1 / 2) 4 1 1 (3 / 10) benchE1
    (by norm_num) he1_pos he1_lt benchE1_spec.2 hG_lt

/-- Nonvacuous blocking witness: at `y = 1/10 = 0.10 > y₂ ≈ 0.0951`,
`Θ(e) ≠ 0` on `(0, 3/10)`. Wired directly through `no_touch_above_y2` from Part III
using the certified upper bound `y₂ ≤ 99/1000` (`bench_q_le_0099`). -/
theorem witness_y_010_no_touch :
    ∀ e ∈ Ioo (0 : ℝ) (3 / 10), Theta (bLin (1 / 2) 4) 1 1 (3 / 10) (1 / 10) e ≠ 0 := by
  have he1_le : benchE1 ≤ 3 / 10 := by linarith [benchE1_spec.1.2]
  have he2_lo : (3 / 10 : ℝ) < benchE2 := benchE2_spec.1.1
  have hG_ge : ∀ x ∈ Icc benchE1 (3 / 10), (1 : ℝ) ≤ G (bLin (1 / 2) 4) 1 x :=
    fun x hx => benchG_ge_one_on_Icc x ⟨hx.1, le_trans hx.2 (le_of_lt he2_lo)⟩
  exact no_touch_above_y2 (bLin (1 / 2) 4) 1 1 (3 / 10) (1 / 10) (99 / 1000) benchE1
    (by norm_num) he1_le hG_ge bench_q_le_0099 (by norm_num)

/-- Nonvacuous blocking witness: at `y = 1/10 = 0.10 > y₂ ≈ 0.0951`,
`Θ(e) < 0` strictly for ALL `e ∈ [0, 3/10]`.
Wired directly through `theta_zero_neg`, `theta_neg_of_gt_y2` (with `bench_q_le_0099`),
and `theta_neg_of_G_ge_a` (with `benchG_ge_one_on_Icc`) from Part III. -/
theorem witness_y_010_strictly_neg (e : ℝ) (he : e ∈ Icc (0 : ℝ) (3 / 10)) :
    Theta (bLin (1 / 2) 4) 1 1 (3 / 10) (1 / 10) e < 0 := by
  have he1_le : benchE1 ≤ 3 / 10 := by linarith [benchE1_spec.1.2]
  have he2_lo : (3 / 10 : ℝ) < benchE2 := benchE2_spec.1.1
  by_cases h0 : e = 0
  · rw [h0]
    exact theta_zero_neg (bLin (1 / 2) 4) 1 1 (3 / 10) (1 / 10) (by norm_num) (by norm_num)
  · have he_pos : 0 < e := lt_of_le_of_ne he.1 (Ne.symm h0)
    by_cases hlt1 : e < benchE1
    · exact theta_neg_of_gt_y2 (bLin (1 / 2) 4) 1 1 (3 / 10) (1 / 10) (99 / 1000) benchE1
        he1_le bench_q_le_0099 (by norm_num) e ⟨he_pos, hlt1⟩
    · have hge1 : benchE1 ≤ e := le_of_not_gt hlt1
      by_cases hlt0 : e < 3 / 10
      · exact theta_neg_of_G_ge_a (bLin (1 / 2) 4) 1 1 (3 / 10) (1 / 10) e
          (by norm_num) (le_of_lt he_pos) hlt0
          (benchG_ge_one_on_Icc e ⟨hge1, le_trans he.2 (le_of_lt he2_lo)⟩)
      · have he_eq : e = 3 / 10 := le_antisymm he.2 (le_of_not_gt hlt0)
        rw [he_eq]
        unfold Theta G bLin
        norm_num

/-! ## Axiom audit -/

-- Part I (all theorems)
#print axioms steadyX_eq_formula
#print axioms steadyF_lt_v
#print axioms steadyX_pos
#print axioms steadyF_pos
#print axioms steady_belief_drift_zero
#print axioms zero_stake_drift_eq

-- Part II (all theorems)
#print axioms hasDerivAt_discount_gap
#print axioms discount_gap_antitone
#print axioms no_arb_upper_bound
#print axioms discount_gap_const
#print axioms above_e0_no_uniform_bound

-- Part III (all theorems)
#print axioms theta_eq_zero_iff
#print axioms theta_eq_mul_q_sub_y
#print axioms theta_zero_neg
#print axioms theta_neg_of_G_ge_a
#print axioms theta_e1_neg
#print axioms theta_neg_of_gt_y2
#print axioms no_touch_above_y2
#print axioms touch_in_Ioo_and_eq_q
#print axioms theta_tangency_exists

-- Part IV (all theorems)
#print axioms thetaPoly_eval
#print axioms thetaPoly_natDegree_le_three
#print axioms thetaPoly_ne_zero
#print axioms hasDerivAt_theta_lin
#print axioms theta_lin_tangency_exists
#print axioms theta_lin_exists_root_gt_e0
#print axioms theta_lin_at_most_two_roots_lt_e0
#print axioms theta_lin_exists_two_roots_of_pos

-- Part V (all theorems)
#print axioms inv_one_sub_le_chord
#print axioms otherside_G_gt
#print axioms otherside_drift_pos

-- Part VI (all theorems)
#print axioms one_sub_le_exp_neg
#print axioms waiting_bound_pointwise
#print axioms contagion_step_ineq

-- Part VII (all witnesses and benchmark helpers)
#print axioms benchE1_spec
#print axioms benchE2_spec
#print axioms benchG_ge_one_on_Icc
#print axioms bench_q_le_0099
#print axioms witness_steady_state
#print axioms witness_steady_state_corollaries
#print axioms witness_y_004_roots
#print axioms witness_y_0095_exact_root
#print axioms witness_y_0095_simple_root
#print axioms witness_bench_tangency
#print axioms witness_y_010_no_touch
#print axioms witness_y_010_strictly_neg

end Result16
