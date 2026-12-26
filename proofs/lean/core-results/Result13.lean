/-
  Result13_upgraded.lean — Upgraded formalization of Result 13:
  "Condition for a wrong price to stand still"
  from *The Price of Being Right* (Sebastian Sonntag, Tampere University).

  Sources verified against live MathML:
    - wave218-big-results/core-lean/sources/result-13-condition-wrong-price-stands-still.txt
    - wave218-big-results/core-lean/sources/result-13-condition-wrong-price-stands-still.html
  Numerical & symbolic companion check:
    - check_result13.py -> check_result13.txt (ALL CHECKS PASSED)

  Upgrades over Result13.lean (mapped to STATEMENT_CHECK.md):
    - Keeps every existing proved theorem, definition, and witness intact.
    - Note 2: Adds `positive_stake_steady_state_iff` (drops `s.e ≤ p.e_c` from the LHS
      when `0 < s.x`) plus `witness_positive_stake_iff_inst`.
    - Note 3: Adds `dw_dt_rest_neg_of_lt_ec`, `dw_dt_rest_zero_iff`,
      `w_zero_of_dw_zero_of_lt_ec`, `x_zero_of_dw_zero_of_lt_ec`,
      `dw_dt_exact_eq_of_x_eq_Lw`, and `positive_steady_state_sufficiency_exact`.
    - Note 4: Adds `standing_error_of_R0_gt_one_strong` (drops unused `c 0 = 0`).
    - Note 1 (supporting ingredients only; full ODE convergence remains out of scope):
      Adds `one_sub_Lx_ge_one_sub_Lv`, `dx_dt_pos_of_e_gt_and_dB_nonpos`,
      `dx_dt_neg_of_e_lt_and_dB_nonneg`, `lyapunov_deriv_pos_of_e_gt`,
      `lyapunov_deriv_neg_of_e_lt`, `lyapunov_deriv_zero_iff`, and `rest_point_eq_iff_G_eq`.
    - Emits `#print axioms` for every existing main theorem, every new theorem/lemma,
      and the key `Params` lemmas referenced in STATEMENT_CHECK.md.

  Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
  STATUS: Compiled cleanly via `lean_slot.sh` (Lean 4.36 / Mathlib).
-/
import Mathlib

namespace Result13

open Set Filter Topology

/-! ## 1. Model parameters and key functions -/

/-- Parameters for the deterministic visible-error market model (Result 13,
Theorems `z:thm:cond`, `wl:thm:cond`, and `z:thm:amount`).

- `v > 0`: maximum price push if everybody believes
- `a > 0`: give-up rate of believers
- `h ≥ 0`: annual bill per unit bet against the error
- `y > 0`: payout factor (bet earns `y * e`)
- `L > 0`: leverage (units held per unit of corrector money)
- `δ ≥ 0`: annual drain rate of corrector money
- `b(e)`: word-of-mouth recruitment rate (continuous, nondecreasing, nonnegative)
- `c(e)`: direct price-driven recruitment rate (continuous, nonnegative; `c = 0` in the base form)
- `N(e)`: long-run supply price reduction (continuous, nonnegative on `[0, ∞)`)
-/
structure Params where
  v : ℝ
  a : ℝ
  h : ℝ
  y : ℝ
  L : ℝ
  δ : ℝ
  b : ℝ → ℝ
  c : ℝ → ℝ
  N : ℝ → ℝ
  v_pos : 0 < v
  a_pos : 0 < a
  h_nonneg : 0 ≤ h
  y_pos : 0 < y
  L_pos : 0 < L
  δ_nonneg : 0 ≤ δ
  b_cont : Continuous b
  b_mono : Monotone b
  b_nonneg : ∀ e, 0 ≤ e → 0 ≤ b e
  c_cont : Continuous c
  c_nonneg : ∀ e, 0 ≤ e → 0 ≤ c e
  N_cont : Continuous N
  N_nonneg : ∀ e, 0 ≤ e → 0 ≤ N e

namespace Params

/-- Break-even / constant-wealth error threshold:
`e_c = (h + δ / L) / y`. -/
noncomputable def e_c (p : Params) : ℝ :=
  (p.h + p.δ / p.L) / p.y

/-- Zero-drain break-even error `e_0 = h / y`. -/
noncomputable def e_0 (p : Params) : ℝ :=
  p.h / p.y

/-- Steady-state recruitment rate as a function of believer push `F` at error `e`:
`g(e, F) = (b(e) + c(e) / F) * (1 - F / v)`. -/
noncomputable def g (p : Params) (e F : ℝ) : ℝ :=
  (p.b e + p.c e / F) * (1 - F / p.v)

/-- Net recruitment rate when believers alone carry error `e` and long-run supply `N(e)`:
`G(e) = g(e, e + N(e)) = (b(e) + c(e) / (e + N(e))) * (1 - (e + N(e)) / v)`. -/
noncomputable def G (p : Params) (e : ℝ) : ℝ :=
  p.g e (e + p.N e)

lemma e_c_nonneg (p : Params) : 0 ≤ p.e_c := by
  unfold e_c
  have h1 : 0 ≤ p.h + p.δ / p.L := add_nonneg p.h_nonneg (div_nonneg p.δ_nonneg p.L_pos.le)
  exact div_nonneg h1 p.y_pos.le

lemma e_c_eq_e_0_of_δ_zero (p : Params) (hδ : p.δ = 0) : p.e_c = p.e_0 := by
  unfold e_c e_0
  rw [hδ, zero_div, add_zero]

lemma g_self_eq_zero (p : Params) (e : ℝ) : p.g e p.v = 0 := by
  unfold g
  rw [div_self p.v_pos.ne', sub_self, mul_zero]

lemma e_add_N_pos (p : Params) {e : ℝ} (he : 0 < e) : 0 < e + p.N e := by
  linarith [p.N_nonneg e he.le]

lemma G_le_zero_of_ge_v (p : Params) {e : ℝ} (he : 0 ≤ e) (hge : p.v ≤ e + p.N e) :
    p.G e ≤ 0 := by
  unfold G g
  have hF_nonneg : 0 ≤ e + p.N e := add_nonneg he (p.N_nonneg e he)
  have h1 : 0 ≤ p.b e + p.c e / (e + p.N e) :=
    add_nonneg (p.b_nonneg e he) (div_nonneg (p.c_nonneg e he) hF_nonneg)
  have h2 : 1 - (e + p.N e) / p.v ≤ 0 := by
    have hdiv : 1 ≤ (e + p.N e) / p.v := (one_le_div p.v_pos).mpr hge
    linarith
  exact mul_nonpos_of_nonneg_of_nonpos h1 h2

lemma G_lt_a_implies_e_add_N_lt_v (p : Params) {e : ℝ} (he : 0 ≤ e) (hGa : p.a ≤ p.G e) :
    e + p.N e < p.v := by
  by_contra h
  push Not at h
  have hle : p.G e ≤ 0 := p.G_le_zero_of_ge_v he h
  linarith [p.a_pos]

/-- Algebraic identity for corrector wealth drift when `de/dt = 0` and `x = L * w`. -/
lemma dw_dt_rest_eq (p : Params) (e w : ℝ) :
    p.L * w * (p.y * e - p.h) - p.δ * w = p.L * p.y * w * (e - p.e_c) := by
  unfold e_c
  have hL : p.L ≠ 0 := p.L_pos.ne'
  have hy : p.y ≠ 0 := p.y_pos.ne'
  field_simp [hL, hy]
  ring

/-- Above `e_c`, positive corrector wealth grows strictly at rest (`de/dt = 0`). -/
lemma wealth_grows_above_ec (p : Params) {e w : ℝ} (he : p.e_c < e) (hw : 0 < w) :
    0 < p.L * w * (p.y * e - p.h) - p.δ * w := by
  rw [p.dw_dt_rest_eq e w]
  have h1 : 0 < p.L * p.y * w := mul_pos (mul_pos p.L_pos p.y_pos) hw
  have h2 : 0 < e - p.e_c := sub_pos.mpr he
  exact mul_pos h1 h2

/-- Below `e_c`, positive corrector wealth shrinks strictly at rest (`de/dt = 0`). -/
lemma dw_dt_rest_neg_of_lt_ec (p : Params) {e w : ℝ} (he : e < p.e_c) (hw : 0 < w) :
    p.L * w * (p.y * e - p.h) - p.δ * w < 0 := by
  rw [p.dw_dt_rest_eq e w]
  have h1 : 0 < p.L * p.y * w := mul_pos (mul_pos p.L_pos p.y_pos) hw
  have h2 : e - p.e_c < 0 := sub_neg.mpr he
  exact mul_neg_of_pos_of_neg h1 h2

/-- For positive corrector wealth `w > 0`, rest-state wealth drift vanishes iff `e = e_c`. -/
lemma dw_dt_rest_zero_iff (p : Params) {e w : ℝ} (hw : 0 < w) :
    p.L * w * (p.y * e - p.h) - p.δ * w = 0 ↔ e = p.e_c := by
  rw [p.dw_dt_rest_eq e w]
  have hcoef : p.L * p.y * w ≠ 0 := (mul_pos (mul_pos p.L_pos p.y_pos) hw).ne'
  constructor
  · intro h
    have hsub : e - p.e_c = 0 := (mul_eq_zero.mp h).resolve_left hcoef
    linarith
  · intro h
    rw [h, sub_self, mul_zero]

/-- Justifies `x_zero_of_lt` (STATEMENT_CHECK Note 3): if `e < e_c` and rest-state wealth drift
vanishes for nonnegative wealth `w ≥ 0`, then `w = 0`. -/
lemma w_zero_of_dw_zero_of_lt_ec (p : Params) {e w : ℝ}
    (he : e < p.e_c) (hw : 0 ≤ w)
    (hdw : p.L * w * (p.y * e - p.h) - p.δ * w = 0) :
    w = 0 := by
  rcases eq_or_lt_of_le hw with hw0 | hwpos
  · exact hw0.symm
  · linarith [p.dw_dt_rest_neg_of_lt_ec he hwpos]

/-- Justifies `x_zero_of_lt` (STATEMENT_CHECK Note 3): if `e < e_c`, `0 ≤ x ≤ L * w`, `w ≥ 0`,
and rest-state wealth drift vanishes, then `x = 0`. -/
lemma x_zero_of_dw_zero_of_lt_ec (p : Params) {e x w : ℝ}
    (he : e < p.e_c) (hx : 0 ≤ x) (hw : 0 ≤ w) (hxLw : x ≤ p.L * w)
    (hdw : p.L * w * (p.y * e - p.h) - p.δ * w = 0) :
    x = 0 := by
  have hw0 : w = 0 := p.w_zero_of_dw_zero_of_lt_ec he hw hdw
  rw [hw0, mul_zero] at hxLw
  linarith

/-- Justifies `dw_zero_of_x_pos` (STATEMENT_CHECK Note 3): when correctors are fully leveraged
(`x = L * w`), the exact wealth drift `x * (y * e - h) - δ * w` agrees identically with the
`L * w` form. -/
lemma dw_dt_exact_eq_of_x_eq_Lw (p : Params) {e x w : ℝ} (h : x = p.L * w) :
    x * (p.y * e - p.h) - p.δ * w = p.L * w * (p.y * e - p.h) - p.δ * w := by
  rw [h]

/-- Equivalence between the believer steady-state equation (with `F = v * B > 0`)
and `g(e, F) = a`. -/
lemma believer_rest_iff_g_eq (p : Params) {e B : ℝ} (hB : 0 < B) :
    (p.b e * B + p.c e / p.v) * (1 - B) = p.a * B ↔ p.g e (p.v * B) = p.a := by
  unfold g
  have hv : p.v ≠ 0 := p.v_pos.ne'
  have hBne : B ≠ 0 := hB.ne'
  constructor
  · intro h
    field_simp [hv, hBne] at h ⊢
    nlinarith
  · intro h
    field_simp [hv, hBne] at h ⊢
    nlinarith

/-- Strict antitonicity of `g(e, ·)` wherever it is positive:
if `0 < F₁ < F₂ ≤ v` and `g(e, F₂) > 0`, then `g(e, F₂) < g(e, F₁)`. -/
lemma g_strict_anti_of_pos (p : Params) {e F₁ F₂ : ℝ}
    (he : 0 ≤ e) (hF₁ : 0 < F₁) (hlt : F₁ < F₂) (hF₂_le : F₂ ≤ p.v)
    (hg₂ : 0 < p.g e F₂) :
    p.g e F₂ < p.g e F₁ := by
  unfold g at hg₂ ⊢
  have hF₂ : 0 < F₂ := lt_trans hF₁ hlt
  have hfac1_nonneg₂ : 0 ≤ p.b e + p.c e / F₂ :=
    add_nonneg (p.b_nonneg e he) (div_nonneg (p.c_nonneg e he) hF₂.le)
  have hfac2_lt : 1 - F₂ / p.v < 1 - F₁ / p.v := by
    have : F₁ / p.v < F₂ / p.v := div_lt_div_of_pos_right hlt p.v_pos
    linarith
  have hfac2_nonneg₂ : 0 ≤ 1 - F₂ / p.v := by
    have : F₂ / p.v ≤ 1 := (div_le_one p.v_pos).mpr hF₂_le
    linarith
  have hfac1_pos₂ : 0 < p.b e + p.c e / F₂ := by
    by_contra h
    push Not at h
    have : (p.b e + p.c e / F₂) * (1 - F₂ / p.v) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h hfac2_nonneg₂
    linarith
  have hfac1_le : p.b e + p.c e / F₂ ≤ p.b e + p.c e / F₁ := by
    have hdiv : p.c e / F₂ ≤ p.c e / F₁ :=
      div_le_div_of_nonneg_left (p.c_nonneg e he) hF₁ hlt.le
    linarith
  have hfac2_pos₁ : 0 < 1 - F₁ / p.v := lt_of_le_of_lt hfac2_nonneg₂ hfac2_lt
  have hstep1 : (p.b e + p.c e / F₂) * (1 - F₂ / p.v) <
      (p.b e + p.c e / F₂) * (1 - F₁ / p.v) :=
    mul_lt_mul_of_pos_left hfac2_lt hfac1_pos₂
  have hstep2 : (p.b e + p.c e / F₂) * (1 - F₁ / p.v) ≤
      (p.b e + p.c e / F₁) * (1 - F₁ / p.v) :=
    mul_le_mul_of_nonneg_right hfac1_le hfac2_pos₁.le
  exact lt_of_lt_of_le hstep1 hstep2

/-- Continuity of `F ↦ g(e, F)` on any closed interval `[F₁, F₂]` with `0 < F₁`. -/
lemma continuousOn_g_right (p : Params) (e : ℝ) {F₁ F₂ : ℝ} (hF₁ : 0 < F₁) :
    ContinuousOn (fun F => p.g e F) (Icc F₁ F₂) := by
  unfold g
  have hconst : ContinuousOn (fun _ : ℝ => p.b e) (Icc F₁ F₂) := continuousOn_const
  have hdiv : ContinuousOn (fun F : ℝ => p.c e / F) (Icc F₁ F₂) :=
    continuousOn_const.div continuousOn_id (fun F hF => (lt_of_lt_of_le hF₁ hF.1).ne')
  have hlin : ContinuousOn (fun F : ℝ => 1 - F / p.v) (Icc F₁ F₂) :=
    continuousOn_const.sub (continuousOn_id.div_const p.v)
  exact (hconst.add hdiv).mul hlin

/-- Continuity of `G` on any closed interval `[e₁, e₂]` with `0 < e₁`. -/
lemma continuousOn_G (p : Params) {e₁ e₂ : ℝ} (he₁ : 0 < e₁) :
    ContinuousOn p.G (Icc e₁ e₂) := by
  unfold G g
  have hdenom_cont : ContinuousOn (fun e : ℝ => e + p.N e) (Icc e₁ e₂) :=
    continuousOn_id.add p.N_cont.continuousOn
  have hdenom_ne : ∀ e ∈ Icc e₁ e₂, e + p.N e ≠ 0 := by
    intro e he
    exact (p.e_add_N_pos (lt_of_lt_of_le he₁ he.1)).ne'
  have hfac1 : ContinuousOn (fun e : ℝ => p.b e + p.c e / (e + p.N e)) (Icc e₁ e₂) :=
    p.b_cont.continuousOn.add (p.c_cont.continuousOn.div hdenom_cont hdenom_ne)
  have hfac2 : ContinuousOn (fun e : ℝ => 1 - (e + p.N e) / p.v) (Icc e₁ e₂) :=
    continuousOn_const.sub (hdenom_cont.div_const p.v)
  exact hfac1.mul hfac2

end Params

/-! ## 2. Steady states and the main iff theorem (`z:thm:cond`, `wl:thm:cond`) -/

/-- A positive steady state `(e, F, x, w)` of the deterministic visible-error model
with long-run supply `V = N(e)` and the myopic betting rule. -/
structure SteadyState (p : Params) where
  e : ℝ
  F : ℝ
  x : ℝ
  w : ℝ
  e_pos : 0 < e
  F_eq : F = e + p.N e + x
  F_le_v : F ≤ p.v
  x_nonneg : 0 ≤ x
  w_nonneg : 0 ≤ w
  g_eq_a : p.g e F = p.a
  x_le_Lw : x ≤ p.L * w
  x_zero_of_lt : e < p.e_c → x = 0
  dw_zero_of_gt : p.e_c < e → p.L * w * (p.y * e - p.h) - p.δ * w = 0
  dw_zero_of_x_pos : 0 < x → p.L * w * (p.y * e - p.h) - p.δ * w = 0

/-- If correctors have positive wealth (`0 < s.w`), no steady state can lie above `e_c`. -/
theorem steady_state_e_le_ec {p : Params} (s : SteadyState p) (hw : 0 < s.w) :
    s.e ≤ p.e_c := by
  by_contra h
  push Not at h
  have hgrow : 0 < p.L * s.w * (p.y * s.e - p.h) - p.δ * s.w :=
    p.wealth_grows_above_ec h hw
  have hzero : p.L * s.w * (p.y * s.e - p.h) - p.δ * s.w = 0 :=
    s.dw_zero_of_gt h
  linarith

/-- If correctors hold a positive stake (`0 < s.x`), the steady state must sit
at the break-even error `s.e = p.e_c`. -/
theorem steady_state_e_eq_ec_of_x_pos {p : Params} (s : SteadyState p) (hx : 0 < s.x) :
    s.e = p.e_c := by
  have hw : 0 < s.w := by
    have hLw : 0 < p.L * s.w := lt_of_lt_of_le hx s.x_le_Lw
    nlinarith [p.L_pos]
  have hzero : p.L * s.w * (p.y * s.e - p.h) - p.δ * s.w = 0 := s.dw_zero_of_x_pos hx
  rw [p.dw_dt_rest_eq s.e s.w] at hzero
  have hcoef : p.L * p.y * s.w ≠ 0 := (mul_pos (mul_pos p.L_pos p.y_pos) hw).ne'
  have hsub : s.e - p.e_c = 0 := by
    exact (mul_eq_zero.mp hzero).resolve_left hcoef
  linarith

/-- **Result 13 — Necessity** (`z:thm:cond`, `wl:thm:cond`):
any positive steady state with `e ≤ e_c` implies `G(e) ≥ a` at that error. -/
theorem positive_steady_state_necessity {p : Params} (s : SteadyState p) (hle : s.e ≤ p.e_c) :
    ∃ e, 0 < e ∧ e ≤ p.e_c ∧ p.a ≤ p.G e := by
  refine ⟨s.e, s.e_pos, hle, ?_⟩
  rcases eq_or_lt_of_le s.x_nonneg with hx0 | hxpos
  · -- Case x = 0: F = e + N(e), so G(e) = g(e, F) = a.
    have hF : s.F = s.e + p.N s.e := by linarith [s.F_eq, hx0]
    unfold Params.G
    rw [← hF, s.g_eq_a]
  · -- Case x > 0: F = e + N(e) + x > e + N(e), and strict antitonicity gives G(e) > g(e, F) = a.
    have hF1 : 0 < s.e + p.N s.e := p.e_add_N_pos s.e_pos
    have hlt : s.e + p.N s.e < s.F := by linarith [s.F_eq]
    have hgpos : 0 < p.g s.e s.F := by rw [s.g_eq_a]; exact p.a_pos
    have hstrict : p.g s.e s.F < p.g s.e (s.e + p.N s.e) :=
      p.g_strict_anti_of_pos s.e_pos.le hF1 hlt s.F_le_v hgpos
    unfold Params.G
    linarith [s.g_eq_a]

/-- Necessity corollary when correctors carry positive wealth (`0 < s.w`):
`e ≤ e_c` is derived from `dw/dt = 0`, not assumed. -/
theorem positive_money_steady_state_necessity {p : Params} (s : SteadyState p) (hw : 0 < s.w) :
    ∃ e, 0 < e ∧ e ≤ p.e_c ∧ p.a ≤ p.G e :=
  positive_steady_state_necessity s (steady_state_e_le_ec s hw)

/-- **Result 13 — Sufficiency** (`z:thm:cond`, `wl:thm:cond`):
if `G(e_hat) ≥ a` for some `e_hat ∈ (0, e_c]`, then a positive steady state
with `0 < e ≤ e_c` exists. -/
theorem positive_steady_state_sufficiency {p : Params}
    (hex : ∃ e, 0 < e ∧ e ≤ p.e_c ∧ p.a ≤ p.G e) :
    ∃ s : SteadyState p, s.e ≤ p.e_c := by
  rcases hex with ⟨e_hat, he_pos, he_le, hGe⟩
  have hec_pos : 0 < p.e_c := lt_of_lt_of_le he_pos he_le
  by_cases hGec : p.a ≤ p.G p.e_c
  · -- Branch 1: G(e_c) ≥ a. Find F* ∈ [e_c + N(e_c), v] with g(e_c, F*) = a via IVT.
    have hF0_pos : 0 < p.e_c + p.N p.e_c := p.e_add_N_pos hec_pos
    have hF0_lt_v : p.e_c + p.N p.e_c < p.v := p.G_lt_a_implies_e_add_N_lt_v hec_pos.le hGec
    have hcont : ContinuousOn (fun F => p.g p.e_c F) (Icc (p.e_c + p.N p.e_c) p.v) :=
      p.continuousOn_g_right p.e_c hF0_pos
    have hmem : p.a ∈ Icc (p.g p.e_c p.v) (p.g p.e_c (p.e_c + p.N p.e_c)) := by
      rw [p.g_self_eq_zero p.e_c]
      exact ⟨p.a_pos.le, hGec⟩
    obtain ⟨F_star, hF_mem, hF_eq_a⟩ := intermediate_value_Icc' hF0_lt_v.le hcont hmem
    let x_star : ℝ := F_star - (p.e_c + p.N p.e_c)
    let w_star : ℝ := x_star / p.L
    have hx_nonneg : 0 ≤ x_star := sub_nonneg.mpr hF_mem.1
    have hw_nonneg : 0 ≤ w_star := div_nonneg hx_nonneg p.L_pos.le
    have hx_eq_Lw : x_star = p.L * w_star := by
      change x_star = p.L * (x_star / p.L)
      field_simp [p.L_pos.ne']
    have hdw_zero : p.L * w_star * (p.y * p.e_c - p.h) - p.δ * w_star = 0 := by
      rw [p.dw_dt_rest_eq p.e_c w_star, sub_self, mul_zero]
    refine ⟨{
      e := p.e_c
      F := F_star
      x := x_star
      w := w_star
      e_pos := hec_pos
      F_eq := by change F_star = p.e_c + p.N p.e_c + (F_star - (p.e_c + p.N p.e_c)); ring
      F_le_v := hF_mem.2
      x_nonneg := hx_nonneg
      w_nonneg := hw_nonneg
      g_eq_a := hF_eq_a
      x_le_Lw := hx_eq_Lw.le
      x_zero_of_lt := fun hlt => (lt_irrefl p.e_c hlt).elim
      dw_zero_of_gt := fun hgt => (lt_irrefl p.e_c hgt).elim
      dw_zero_of_x_pos := fun _ => hdw_zero
    }, le_rfl⟩
  · -- Branch 2: G(e_c) < a ≤ G(e_hat). Find e* ∈ [e_hat, e_c] with G(e*) = a via IVT.
    push Not at hGec
    have hcont : ContinuousOn p.G (Icc e_hat p.e_c) := p.continuousOn_G he_pos
    have hmem : p.a ∈ Icc (p.G p.e_c) (p.G e_hat) := ⟨hGec.le, hGe⟩
    obtain ⟨e_star, he_mem, he_eq_a⟩ := intermediate_value_Icc' he_le hcont hmem
    have he_star_pos : 0 < e_star := lt_of_lt_of_le he_pos he_mem.1
    have hF_le_v : e_star + p.N e_star ≤ p.v :=
      (p.G_lt_a_implies_e_add_N_lt_v he_star_pos.le he_eq_a.symm.le).le
    refine ⟨{
      e := e_star
      F := e_star + p.N e_star
      x := 0
      w := 0
      e_pos := he_star_pos
      F_eq := by ring
      F_le_v := hF_le_v
      x_nonneg := le_rfl
      w_nonneg := le_rfl
      g_eq_a := he_eq_a
      x_le_Lw := by simp
      x_zero_of_lt := fun _ => rfl
      dw_zero_of_gt := fun hgt => (not_lt.mpr he_mem.2 hgt).elim
      dw_zero_of_x_pos := fun hx => (lt_irrefl 0 hx).elim
    }, he_mem.2⟩

/-- **Result 13 — Exact-Leverage Sufficiency** (addresses STATEMENT_CHECK Note 3):
when `∃ e ∈ (0, e_c]` with `G(e) ≥ a`, the constructed steady state additionally
satisfies full leverage `s.x = p.L * s.w` and the exact wealth equilibrium equation
`s.x * (p.y * s.e - p.h) - p.δ * s.w = 0`. -/
theorem positive_steady_state_sufficiency_exact {p : Params}
    (hex : ∃ e, 0 < e ∧ e ≤ p.e_c ∧ p.a ≤ p.G e) :
    ∃ s : SteadyState p, s.e ≤ p.e_c ∧ s.x = p.L * s.w ∧
      s.x * (p.y * s.e - p.h) - p.δ * s.w = 0 := by
  rcases hex with ⟨e_hat, he_pos, he_le, hGe⟩
  have hec_pos : 0 < p.e_c := lt_of_lt_of_le he_pos he_le
  by_cases hGec : p.a ≤ p.G p.e_c
  · have hF0_pos : 0 < p.e_c + p.N p.e_c := p.e_add_N_pos hec_pos
    have hF0_lt_v : p.e_c + p.N p.e_c < p.v := p.G_lt_a_implies_e_add_N_lt_v hec_pos.le hGec
    have hcont : ContinuousOn (fun F => p.g p.e_c F) (Icc (p.e_c + p.N p.e_c) p.v) :=
      p.continuousOn_g_right p.e_c hF0_pos
    have hmem : p.a ∈ Icc (p.g p.e_c p.v) (p.g p.e_c (p.e_c + p.N p.e_c)) := by
      rw [p.g_self_eq_zero p.e_c]
      exact ⟨p.a_pos.le, hGec⟩
    obtain ⟨F_star, hF_mem, hF_eq_a⟩ := intermediate_value_Icc' hF0_lt_v.le hcont hmem
    let x_star : ℝ := F_star - (p.e_c + p.N p.e_c)
    let w_star : ℝ := x_star / p.L
    have hx_nonneg : 0 ≤ x_star := sub_nonneg.mpr hF_mem.1
    have hw_nonneg : 0 ≤ w_star := div_nonneg hx_nonneg p.L_pos.le
    have hx_eq_Lw : x_star = p.L * w_star := by
      change x_star = p.L * (x_star / p.L)
      field_simp [p.L_pos.ne']
    have hdw_zero : p.L * w_star * (p.y * p.e_c - p.h) - p.δ * w_star = 0 := by
      rw [p.dw_dt_rest_eq p.e_c w_star, sub_self, mul_zero]
    have hdw_exact : x_star * (p.y * p.e_c - p.h) - p.δ * w_star = 0 := by
      rw [p.dw_dt_exact_eq_of_x_eq_Lw hx_eq_Lw]
      exact hdw_zero
    refine ⟨{
      e := p.e_c
      F := F_star
      x := x_star
      w := w_star
      e_pos := hec_pos
      F_eq := by change F_star = p.e_c + p.N p.e_c + (F_star - (p.e_c + p.N p.e_c)); ring
      F_le_v := hF_mem.2
      x_nonneg := hx_nonneg
      w_nonneg := hw_nonneg
      g_eq_a := hF_eq_a
      x_le_Lw := hx_eq_Lw.le
      x_zero_of_lt := fun hlt => (lt_irrefl p.e_c hlt).elim
      dw_zero_of_gt := fun hgt => (lt_irrefl p.e_c hgt).elim
      dw_zero_of_x_pos := fun _ => hdw_zero
    }, le_rfl, hx_eq_Lw, hdw_exact⟩
  · push Not at hGec
    have hcont : ContinuousOn p.G (Icc e_hat p.e_c) := p.continuousOn_G he_pos
    have hmem : p.a ∈ Icc (p.G p.e_c) (p.G e_hat) := ⟨hGec.le, hGe⟩
    obtain ⟨e_star, he_mem, he_eq_a⟩ := intermediate_value_Icc' he_le hcont hmem
    have he_star_pos : 0 < e_star := lt_of_lt_of_le he_pos he_mem.1
    have hF_le_v : e_star + p.N e_star ≤ p.v :=
      (p.G_lt_a_implies_e_add_N_lt_v he_star_pos.le he_eq_a.symm.le).le
    refine ⟨{
      e := e_star
      F := e_star + p.N e_star
      x := 0
      w := 0
      e_pos := he_star_pos
      F_eq := by ring
      F_le_v := hF_le_v
      x_nonneg := le_rfl
      w_nonneg := le_rfl
      g_eq_a := he_eq_a
      x_le_Lw := by simp
      x_zero_of_lt := fun _ => rfl
      dw_zero_of_gt := fun hgt => (not_lt.mpr he_mem.2 hgt).elim
      dw_zero_of_x_pos := fun hx => (lt_irrefl 0 hx).elim
    }, he_mem.2, by simp, by simp⟩

/-- **Result 13 — Main Theorem** (`z:thm:cond`, `wl:thm:cond`):
a positive steady state with `e ≤ e_c` exists if and only if
`G(e) ≥ a` for some `e ∈ (0, e_c]`.
Note (STATEMENT_CHECK Note 2): `s.e ≤ p.e_c` cannot be dropped while `SteadyState`
permits `w = 0`; see `positive_money_steady_state_necessity` (where `s.e ≤ p.e_c`
is derived from `0 < s.w`) and `positive_stake_steady_state_iff` (where `s.e = p.e_c`
is derived from `0 < s.x` with no `s.e ≤ p.e_c` hypothesis on the LHS). -/
theorem positive_steady_state_iff (p : Params) :
    (∃ s : SteadyState p, s.e ≤ p.e_c) ↔ ∃ e, 0 < e ∧ e ≤ p.e_c ∧ p.a ≤ p.G e := by
  constructor
  · rintro ⟨s, hle⟩
    exact positive_steady_state_necessity s hle
  · exact positive_steady_state_sufficiency

/-- **Result 13 — Tightened Positive-Stake Equivalence** (addresses STATEMENT_CHECK Note 2):
without assuming `s.e ≤ p.e_c` on the left-hand side, a steady state with strictly positive
corrector stake (`0 < s.x`) exists if and only if `0 < p.e_c` and `p.a < p.G p.e_c`. -/
theorem positive_stake_steady_state_iff (p : Params) :
    (∃ s : SteadyState p, 0 < s.x) ↔ 0 < p.e_c ∧ p.a < p.G p.e_c := by
  constructor
  · rintro ⟨s, hx⟩
    have he_eq : s.e = p.e_c := steady_state_e_eq_ec_of_x_pos s hx
    have hec_pos : 0 < p.e_c := he_eq ▸ s.e_pos
    have hF1 : 0 < s.e + p.N s.e := p.e_add_N_pos s.e_pos
    have hlt : s.e + p.N s.e < s.F := by linarith [s.F_eq]
    have hgpos : 0 < p.g s.e s.F := by rw [s.g_eq_a]; exact p.a_pos
    have hstrict : p.g s.e s.F < p.g s.e (s.e + p.N s.e) :=
      p.g_strict_anti_of_pos s.e_pos.le hF1 hlt s.F_le_v hgpos
    refine ⟨hec_pos, ?_⟩
    unfold Params.G
    rw [← he_eq]
    linarith [s.g_eq_a]
  · rintro ⟨hec_pos, hGec⟩
    have hF0_pos : 0 < p.e_c + p.N p.e_c := p.e_add_N_pos hec_pos
    have hF0_lt_v : p.e_c + p.N p.e_c < p.v := p.G_lt_a_implies_e_add_N_lt_v hec_pos.le hGec.le
    have hcont : ContinuousOn (fun F => p.g p.e_c F) (Icc (p.e_c + p.N p.e_c) p.v) :=
      p.continuousOn_g_right p.e_c hF0_pos
    have hmem : p.a ∈ Icc (p.g p.e_c p.v) (p.g p.e_c (p.e_c + p.N p.e_c)) := by
      rw [p.g_self_eq_zero p.e_c]
      exact ⟨p.a_pos.le, hGec.le⟩
    obtain ⟨F_star, hF_mem, hF_eq_a⟩ := intermediate_value_Icc' hF0_lt_v.le hcont hmem
    have hF_gt : p.e_c + p.N p.e_c < F_star := by
      rcases eq_or_lt_of_le hF_mem.1 with heq | hlt
      · exfalso
        have hga : p.G p.e_c = p.a := by
          unfold Params.G
          rw [heq]
          exact hF_eq_a
        linarith
      · exact hlt
    let x_star : ℝ := F_star - (p.e_c + p.N p.e_c)
    let w_star : ℝ := x_star / p.L
    have hx_pos : 0 < x_star := sub_pos.mpr hF_gt
    have hw_nonneg : 0 ≤ w_star := div_nonneg hx_pos.le p.L_pos.le
    have hx_eq_Lw : x_star = p.L * w_star := by
      change x_star = p.L * (x_star / p.L)
      field_simp [p.L_pos.ne']
    have hdw_zero : p.L * w_star * (p.y * p.e_c - p.h) - p.δ * w_star = 0 := by
      rw [p.dw_dt_rest_eq p.e_c w_star, sub_self, mul_zero]
    refine ⟨{
      e := p.e_c
      F := F_star
      x := x_star
      w := w_star
      e_pos := hec_pos
      F_eq := by change F_star = p.e_c + p.N p.e_c + (F_star - (p.e_c + p.N p.e_c)); ring
      F_le_v := hF_mem.2
      x_nonneg := hx_pos.le
      w_nonneg := hw_nonneg
      g_eq_a := hF_eq_a
      x_le_Lw := hx_eq_Lw.le
      x_zero_of_lt := fun hlt => (lt_irrefl p.e_c hlt).elim
      dw_zero_of_gt := fun hgt => (lt_irrefl p.e_c hgt).elim
      dw_zero_of_x_pos := fun _ => hdw_zero
    }, hx_pos⟩

/-- **Corollary (`z:thm:small`)**:
if `G(0) > a` (i.e. `R₀ > 1` near the right price, with `N(0) = 0`) and `e_c > 0`,
then a positive steady state exists regardless of how small `e_c` is. -/
theorem standing_error_of_R0_gt_one (p : Params)
    (hec_pos : 0 < p.e_c) (hN0 : p.N 0 = 0) (_hc0 : p.c 0 = 0) (hb0 : p.a < p.b 0) :
    ∃ s : SteadyState p, s.e ≤ p.e_c := by
  -- Use continuity of e ↦ b(e) * (1 - (e + N(e)) / v) at 0, which is ≤ G(e) for e > 0.
  let G0 : ℝ → ℝ := fun e => p.b e * (1 - (e + p.N e) / p.v)
  have hG0_cont : Continuous G0 := by
    exact p.b_cont.mul (continuous_const.sub ((continuous_id.add p.N_cont).div_const p.v))
  have hG0_at0 : G0 0 = p.b 0 := by
    simp [G0, hN0]
  have hev : ∀ᶠ e in 𝓝 0, p.a < G0 e :=
    hG0_cont.continuousAt.eventually (by rw [hG0_at0]; exact lt_mem_nhds hb0)
  rw [Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨r, hr_pos, hr⟩
  let e_hat : ℝ := min (r / 2) p.e_c
  have he_hat_pos : 0 < e_hat := lt_min (by linarith) hec_pos
  have he_hat_le_ec : e_hat ≤ p.e_c := min_le_right _ _
  have hdist : dist e_hat 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos he_hat_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hG0_gt : p.a < G0 e_hat := hr hdist
  have hG0_le_G : G0 e_hat ≤ p.G e_hat := by
    unfold G0 Params.G Params.g
    have hF_pos : 0 < e_hat + p.N e_hat := p.e_add_N_pos he_hat_pos
    have hfac2_pos : 0 < 1 - (e_hat + p.N e_hat) / p.v := by
      have hb_pos : 0 < p.b e_hat := lt_of_lt_of_le (lt_trans p.a_pos hb0) (p.b_mono he_hat_pos.le)
      by_contra h
      push Not at h
      have : G0 e_hat ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb_pos.le h
      linarith [p.a_pos]
    have hdiv_nonneg : 0 ≤ p.c e_hat / (e_hat + p.N e_hat) :=
      div_nonneg (p.c_nonneg e_hat he_hat_pos.le) hF_pos.le
    exact mul_le_mul_of_nonneg_right (by linarith) hfac2_pos.le
  exact positive_steady_state_sufficiency ⟨e_hat, he_hat_pos, he_hat_le_ec, (lt_of_lt_of_le hG0_gt hG0_le_G).le⟩

/-- **Corollary (`z:thm:small`, sharpened)** (addresses STATEMENT_CHECK Note 4):
drops the unused hypothesis `_hc0 : p.c 0 = 0` from `standing_error_of_R0_gt_one`. -/
theorem standing_error_of_R0_gt_one_strong (p : Params)
    (hec_pos : 0 < p.e_c) (hN0 : p.N 0 = 0) (hb0 : p.a < p.b 0) :
    ∃ s : SteadyState p, s.e ≤ p.e_c := by
  let G0 : ℝ → ℝ := fun e => p.b e * (1 - (e + p.N e) / p.v)
  have hG0_cont : Continuous G0 := by
    exact p.b_cont.mul (continuous_const.sub ((continuous_id.add p.N_cont).div_const p.v))
  have hG0_at0 : G0 0 = p.b 0 := by
    simp [G0, hN0]
  have hev : ∀ᶠ e in 𝓝 0, p.a < G0 e :=
    hG0_cont.continuousAt.eventually (by rw [hG0_at0]; exact lt_mem_nhds hb0)
  rw [Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨r, hr_pos, hr⟩
  let e_hat : ℝ := min (r / 2) p.e_c
  have he_hat_pos : 0 < e_hat := lt_min (by linarith) hec_pos
  have he_hat_le_ec : e_hat ≤ p.e_c := min_le_right _ _
  have hdist : dist e_hat 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos he_hat_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hG0_gt : p.a < G0 e_hat := hr hdist
  have hG0_le_G : G0 e_hat ≤ p.G e_hat := by
    unfold G0 Params.G Params.g
    have hF_pos : 0 < e_hat + p.N e_hat := p.e_add_N_pos he_hat_pos
    have hfac2_pos : 0 < 1 - (e_hat + p.N e_hat) / p.v := by
      have hb_pos : 0 < p.b e_hat := lt_of_lt_of_le (lt_trans p.a_pos hb0) (p.b_mono he_hat_pos.le)
      by_contra h
      push Not at h
      have : G0 e_hat ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb_pos.le h
      linarith [p.a_pos]
    have hdiv_nonneg : 0 ≤ p.c e_hat / (e_hat + p.N e_hat) :=
      div_nonneg (p.c_nonneg e_hat he_hat_pos.le) hF_pos.le
    exact mul_le_mul_of_nonneg_right (by linarith) hfac2_pos.le
  exact positive_steady_state_sufficiency ⟨e_hat, he_hat_pos, he_hat_le_ec, (lt_of_lt_of_le hG0_gt hG0_le_G).le⟩

/-! ## 3. Lasting money and fixed units (`z:thm:amount`) -/

/-- Exact algebraic ODE identity when `δ = 0`, `N = 0`, `c = 0`, and `x = L * w`:
from `dx/dt = L * x * (y * e - h - (v * dB/dt - dx/dt))`, we obtain
`(1 - L * x) * dx/dt = x * (L * y * (e - e_0) - L * v * dB/dt)`. -/
theorem fixed_unit_dx_identity {L y h v x e dB_dt dx_dt : ℝ}
    (hy : y ≠ 0)
    (hode : dx_dt = L * x * (y * e - h - (v * dB_dt - dx_dt))) :
    (1 - L * x) * dx_dt = x * (L * y * (e - h / y) - L * v * dB_dt) := by
  have h1 : (1 - L * x) * dx_dt = L * x * (y * e - h - v * dB_dt) := by linarith [hode]
  rw [h1]
  field_simp [hy]

/-- When `L * v < 1` and `x ≤ v` with `L > 0`, the gearing denominator `1 - L * x` is strictly positive. -/
theorem one_sub_Lx_pos {L v x : ℝ} (hL : 0 < L) (hLv : L * v < 1) (hx : x ≤ v) :
    0 < 1 - L * x := by
  nlinarith

/-- Uniform lower bound on the gearing denominator `1 - L * x` when `L > 0` and `x ≤ v`. -/
theorem one_sub_Lx_ge_one_sub_Lv {L v x : ℝ} (hL : 0 < L) (hx : x ≤ v) :
    1 - L * v ≤ 1 - L * x := by
  nlinarith

/-- Sign corollary of `fixed_unit_dx_identity`: above `e₀ = h / y`, whenever believers
are not growing (`dB_dt ≤ 0`) and `0 < x ≤ v` with `L * v < 1`, corrector holdings
increase strictly (`0 < dx_dt`). -/
theorem dx_dt_pos_of_e_gt_and_dB_nonpos {L y h v x e dB_dt dx_dt : ℝ}
    (hL : 0 < L) (hy : 0 < y) (hv : 0 < v) (hLv : L * v < 1)
    (hx_pos : 0 < x) (hx_le : x ≤ v)
    (he_gt : h / y < e) (hdB : dB_dt ≤ 0)
    (hode : dx_dt = L * x * (y * e - h - (v * dB_dt - dx_dt))) :
    0 < dx_dt := by
  have hid := fixed_unit_dx_identity hy.ne' hode
  have hden : 0 < 1 - L * x := one_sub_Lx_pos hL hLv hx_le
  have hterm1 : 0 < L * y * (e - h / y) := mul_pos (mul_pos hL hy) (sub_pos.mpr he_gt)
  have hterm2 : L * v * dB_dt ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_pos hL hv).le hdB
  have hrhs : 0 < x * (L * y * (e - h / y) - L * v * dB_dt) :=
    mul_pos hx_pos (by linarith)
  have hprod : 0 < (1 - L * x) * dx_dt := by linarith [hid, hrhs]
  exact pos_of_mul_pos_right hprod hden.le

/-- Dual sign corollary of `fixed_unit_dx_identity`: below `e₀ = h / y`, whenever believers
are not shrinking (`0 ≤ dB_dt`) and `0 < x ≤ v` with `L * v < 1`, corrector holdings
decrease strictly (`dx_dt < 0`). -/
theorem dx_dt_neg_of_e_lt_and_dB_nonneg {L y h v x e dB_dt dx_dt : ℝ}
    (hL : 0 < L) (hy : 0 < y) (hv : 0 < v) (hLv : L * v < 1)
    (hx_pos : 0 < x) (hx_le : x ≤ v)
    (he_lt : e < h / y) (hdB : 0 ≤ dB_dt)
    (hode : dx_dt = L * x * (y * e - h - (v * dB_dt - dx_dt))) :
    dx_dt < 0 := by
  have hid := fixed_unit_dx_identity hy.ne' hode
  have hden : 0 < 1 - L * x := one_sub_Lx_pos hL hLv hx_le
  have hterm1 : L * y * (e - h / y) < 0 := mul_neg_of_pos_of_neg (mul_pos hL hy) (sub_neg.mpr he_lt)
  have hterm2 : 0 ≤ L * v * dB_dt := mul_nonneg (mul_pos hL hv).le hdB
  have hrhs : x * (L * y * (e - h / y) - L * v * dB_dt) < 0 :=
    mul_neg_of_pos_of_neg hx_pos (by linarith)
  have hprod : (1 - L * x) * dx_dt < 0 := by linarith [hid, hrhs]
  by_contra h
  push Not at h
  have : 0 ≤ (1 - L * x) * dx_dt := mul_nonneg hden.le h
  linarith

/-- Lyapunov-like drift identity (`z:thm:amount`):
when `e > e_0`, `x = L * w`, `δ = 0`, and `w > 0`, the quantity
`u(t) = log(w(t)) + L * e(t)` has exact derivative `L * y * (e(t) - h / y)`. -/
theorem lyapunov_deriv_eq {w e : ℝ → ℝ} {t dw de L y h : ℝ}
    (hy : y ≠ 0)
    (hw_pos : 0 < w t)
    (hw : HasDerivAt w dw t)
    (he : HasDerivAt e de t)
    (hode : dw = L * w t * (y * e t - h - de)) :
    HasDerivAt (fun s => Real.log (w s) + L * e s) (L * y * (e t - h / y)) t := by
  have hlog : HasDerivAt (fun s => Real.log (w s)) (dw / w t) t := hw.log hw_pos.ne'
  have hlin : HasDerivAt (fun s => L * e s) (L * de) t := he.const_mul L
  have hsum : HasDerivAt (fun s => Real.log (w s) + L * e s) (dw / w t + L * de) t :=
    hlog.add hlin
  have hval : dw / w t + L * de = L * y * (e t - h / y) := by
    rw [hode]
    field_simp [hw_pos.ne', hy]
    ring
  rw [← hval]
  exact hsum

/-- Positivity corollary of `lyapunov_deriv_eq`: whenever `e(t) > e₀ = h / y`,
the Lyapunov function `u(t) = log(w(t)) + L * e(t)` has strictly positive derivative. -/
theorem lyapunov_deriv_pos_of_e_gt {w e : ℝ → ℝ} {t dw de L y h : ℝ}
    (hL : 0 < L) (hy : 0 < y)
    (hw_pos : 0 < w t)
    (hw : HasDerivAt w dw t)
    (he : HasDerivAt e de t)
    (he_gt : h / y < e t)
    (hode : dw = L * w t * (y * e t - h - de)) :
    ∃ d : ℝ, 0 < d ∧ HasDerivAt (fun s => Real.log (w s) + L * e s) d t := by
  refine ⟨L * y * (e t - h / y), mul_pos (mul_pos hL hy) (sub_pos.mpr he_gt), ?_⟩
  exact lyapunov_deriv_eq hy.ne' hw_pos hw he hode

/-- Negativity corollary of `lyapunov_deriv_eq`: whenever `e(t) < e₀ = h / y`,
the Lyapunov function `u(t) = log(w(t)) + L * e(t)` has strictly negative derivative. -/
theorem lyapunov_deriv_neg_of_e_lt {w e : ℝ → ℝ} {t dw de L y h : ℝ}
    (hL : 0 < L) (hy : 0 < y)
    (hw_pos : 0 < w t)
    (hw : HasDerivAt w dw t)
    (he : HasDerivAt e de t)
    (he_lt : e t < h / y)
    (hode : dw = L * w t * (y * e t - h - de)) :
    ∃ d : ℝ, d < 0 ∧ HasDerivAt (fun s => Real.log (w s) + L * e s) d t := by
  refine ⟨L * y * (e t - h / y), mul_neg_of_pos_of_neg (mul_pos hL hy) (sub_neg.mpr he_lt), ?_⟩
  exact lyapunov_deriv_eq hy.ne' hw_pos hw he hode

/-- The Lyapunov drift `L * y * (e - h / y)` vanishes if and only if `e = h / y`
(for `L > 0`, `y > 0`). -/
theorem lyapunov_deriv_zero_iff {L y h e : ℝ} (hL : 0 < L) (hy : 0 < y) :
    L * y * (e - h / y) = 0 ↔ e = h / y := by
  have hcoef : L * y ≠ 0 := (mul_pos hL hy).ne'
  constructor
  · intro hz
    have hsub : e - h / y = 0 := (mul_eq_zero.mp hz).resolve_left hcoef
    linarith
  · intro heq
    rw [heq, sub_self, mul_zero]

/-- On `F ≥ e_0` with `e = e_0` (`c = 0`, `N = 0`), the believer rest point `1 - a / b(e_0)`
exceeds `e_0 / v` if and only if `G(e_0) = b(e_0) * (1 - e_0 / v) > a`. -/
theorem rest_point_gt_iff_G_gt {a v e₀ b₀ : ℝ} (hv : 0 < v) (hb : 0 < b₀) :
    e₀ / v < 1 - a / b₀ ↔ a < b₀ * (1 - e₀ / v) := by
  have h1 : b₀ * ((1 - a / b₀) - e₀ / v) = b₀ * (1 - e₀ / v) - a := by
    field_simp [hb.ne']
    ring
  constructor
  · intro h
    have : 0 < b₀ * ((1 - a / b₀) - e₀ / v) := mul_pos hb (sub_pos.mpr h)
    linarith
  · intro h
    have : 0 < b₀ * ((1 - a / b₀) - e₀ / v) := by linarith
    have : 0 < (1 - a / b₀) - e₀ / v := pos_of_mul_pos_right this hb.le
    linarith

/-- Exact equality companion to `rest_point_gt_iff_G_gt`:
the believer rest point `1 - a / b(e₀)` equals `e₀ / v` iff `b(e₀) * (1 - e₀ / v) = a`. -/
theorem rest_point_eq_iff_G_eq {a v e₀ b₀ : ℝ} (hb : 0 < b₀) :
    e₀ / v = 1 - a / b₀ ↔ b₀ * (1 - e₀ / v) = a := by
  have h1 : b₀ * ((1 - a / b₀) - e₀ / v) = b₀ * (1 - e₀ / v) - a := by
    field_simp [hb.ne']
    ring
  constructor
  · intro h
    have hz : b₀ * ((1 - a / b₀) - e₀ / v) = 0 := by rw [h, sub_self, mul_zero]
    linarith
  · intro h
    have hz : b₀ * ((1 - a / b₀) - e₀ / v) = 0 := by linarith
    have hsub : (1 - a / b₀) - e₀ / v = 0 := (mul_eq_zero.mp hz).resolve_left hb.ne'
    linarith

/-! ## 4. Nonvacuous concrete witnesses (Section 2 & Section 3 benchmark) -/

/-- Exact benchmark parameters with standing error (`a = 1, v = 1, N = 0, c = 0,
b(e) = 1/2 + 4e, h = 3/10, y = 1, L = 1/2, δ = 0`; `Lv = 1/2 < 1`, `e_c = 3/10`). -/
noncomputable def benchmarkStanding : Params where
  v := 1
  a := 1
  h := 3 / 10
  y := 1
  L := 1 / 2
  δ := 0
  b := fun e => 1 / 2 + 4 * e
  c := fun _ => 0
  N := fun _ => 0
  v_pos := by norm_num
  a_pos := by norm_num
  h_nonneg := by norm_num
  y_pos := by norm_num
  L_pos := by norm_num
  δ_nonneg := by norm_num
  b_cont := continuous_const.add (continuous_const.mul continuous_id)
  b_mono := fun _ _ hle => by linarith
  b_nonneg := fun _ he => by linarith
  c_cont := continuous_const
  c_nonneg := fun _ _ => le_rfl
  N_cont := continuous_const
  N_nonneg := fun _ _ => le_rfl

/-- Witness 1: instantiates `positive_steady_state_iff` on `benchmarkStanding`
(`e_c = 3/10`, `G(3/10) = 119/100 > 1`). -/
theorem witness_standing_error_exists :
    ∃ s : SteadyState benchmarkStanding, s.e ≤ benchmarkStanding.e_c := by
  rw [positive_steady_state_iff]
  refine ⟨3 / 10, by norm_num, ?_, ?_⟩
  · unfold Params.e_c benchmarkStanding; norm_num
  · unfold Params.G Params.g benchmarkStanding; norm_num

/-- Witness 2: explicit positive-money steady state on `benchmarkStanding`
at `e* = 3/10`, `F* = 7/17`, `x* = 19/170 > 0`, `w* = 19/85 > 0`. -/
noncomputable def witnessSteadyState : SteadyState benchmarkStanding where
  e := 3 / 10
  F := 7 / 17
  x := 19 / 170
  w := 19 / 85
  e_pos := by norm_num
  F_eq := by unfold benchmarkStanding; norm_num
  F_le_v := by unfold benchmarkStanding; norm_num
  x_nonneg := by norm_num
  w_nonneg := by norm_num
  g_eq_a := by unfold Params.g benchmarkStanding; norm_num
  x_le_Lw := by unfold benchmarkStanding; norm_num
  x_zero_of_lt := fun hlt => by
    exfalso
    unfold Params.e_c benchmarkStanding at hlt
    norm_num at hlt
  dw_zero_of_gt := fun _ => by unfold benchmarkStanding; norm_num
  dw_zero_of_x_pos := fun _ => by unfold benchmarkStanding; norm_num

/-- Instantiates `positive_money_steady_state_necessity` on `witnessSteadyState`. -/
theorem witness_standing_error_necessity_inst :
    ∃ e, 0 < e ∧ e ≤ benchmarkStanding.e_c ∧ benchmarkStanding.a ≤ benchmarkStanding.G e :=
  positive_money_steady_state_necessity witnessSteadyState (by norm_num [witnessSteadyState])

/-- Witness 5: instantiates the tightened `positive_stake_steady_state_iff`
on `benchmarkStanding` (no `s.e ≤ p.e_c` hypothesis on the LHS). -/
theorem witness_positive_stake_iff_inst :
    0 < benchmarkStanding.e_c ∧ benchmarkStanding.a < benchmarkStanding.G benchmarkStanding.e_c := by
  rw [← positive_stake_steady_state_iff]
  exact ⟨witnessSteadyState, by norm_num [witnessSteadyState]⟩

/-- Exact benchmark parameters with collapse (`e_c = 9/100 < e₁ ≈ 0.1798`). -/
noncomputable def benchmarkCollapse : Params where
  v := 1
  a := 1
  h := 9 / 100
  y := 1
  L := 1 / 2
  δ := 0
  b := fun e => 1 / 2 + 4 * e
  c := fun _ => 0
  N := fun _ => 0
  v_pos := by norm_num
  a_pos := by norm_num
  h_nonneg := by norm_num
  y_pos := by norm_num
  L_pos := by norm_num
  δ_nonneg := by norm_num
  b_cont := continuous_const.add (continuous_const.mul continuous_id)
  b_mono := fun _ _ hle => by linarith
  b_nonneg := fun _ he => by linarith
  c_cont := continuous_const
  c_nonneg := fun _ _ => le_rfl
  N_cont := continuous_const
  N_nonneg := fun _ _ => le_rfl

/-- Witness 3: instantiates `positive_steady_state_iff` on `benchmarkCollapse`
(`e_c = 9/100`): no positive steady state with `e ≤ e_c` exists because
`G(e) = (1/2 + 4e)(1 - e) < 1` everywhere on `[0, 9/100]`. -/
theorem witness_collapse_no_steady_state :
    ¬ ∃ s : SteadyState benchmarkCollapse, s.e ≤ benchmarkCollapse.e_c := by
  rw [positive_steady_state_iff]
  rintro ⟨e, he_pos, he_le, hGe⟩
  have he_le' : e ≤ 9 / 100 := by
    unfold Params.e_c benchmarkCollapse at he_le
    linarith
  have hG_lt : benchmarkCollapse.G e < 1 := by
    unfold Params.G Params.g benchmarkCollapse
    have hfac : 0 ≤ (9 / 100 - e) * (7 / 2 - 4 * (e + 9 / 100)) :=
      mul_nonneg (by linarith) (by linarith)
    have heq : 3913 / 5000 - (1 / 2 + 4 * e) * (1 - e) =
        (9 / 100 - e) * (7 / 2 - 4 * (e + 9 / 100)) := by ring
    simp only [zero_div, add_zero, div_one]
    linarith
  have ha : benchmarkCollapse.a = 1 := rfl
  linarith

/-- Section 2 reinforcement parameters: `ρ = 1/5` and `e_c = 19/100`. -/
noncomputable def reinforcementBoth : Params where
  v := 1
  a := 1
  h := 19 / 100
  y := 1
  L := 1 / 2
  δ := 0
  b := fun e => 1 / 2 + 4 * e
  c := fun _ => 0
  N := fun e => (1 / 5) * e
  v_pos := by norm_num
  a_pos := by norm_num
  h_nonneg := by norm_num
  y_pos := by norm_num
  L_pos := by norm_num
  δ_nonneg := by norm_num
  b_cont := continuous_const.add (continuous_const.mul continuous_id)
  b_mono := fun _ _ hle => by linarith
  b_nonneg := fun _ he => by linarith
  c_cont := continuous_const
  c_nonneg := fun _ _ => le_rfl
  N_cont := continuous_const.mul continuous_id
  N_nonneg := fun _ he => by linarith

/-- Witness 4 (Section 2 reinforcement): with `b(e) = 1/2 + 4e`, `ρ = 1/5`, `e_c = 19/100`:
- supply alone allows `G_sup(2/5) = 273/250 > 1`,
- correctors alone allow `G_cor(19/100) = 5103/5000 > 1`,
- together no positive steady state with `e ≤ 19/100` exists (`G_both(e) ≤ 12159/12500 < 1`). -/
theorem witness_reinforcement :
    1 < (1 / 2 + 4 * (2 / 5 : ℝ)) * (1 - (6 / 5 : ℝ) * (2 / 5)) ∧
    1 < (1 / 2 + 4 * (19 / 100 : ℝ)) * (1 - (19 / 100 : ℝ)) ∧
    ¬ ∃ s : SteadyState reinforcementBoth, s.e ≤ reinforcementBoth.e_c := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [positive_steady_state_iff]
  rintro ⟨e, he_pos, he_le, hGe⟩
  have he_le' : e ≤ 19 / 100 := by
    unfold Params.e_c reinforcementBoth at he_le
    linarith
  have hG_lt : reinforcementBoth.G e < 1 := by
    unfold Params.G Params.g reinforcementBoth
    have hfac : 0 ≤ (19 / 100 - e) * (17 / 5 - 24 / 5 * (e + 19 / 100)) :=
      mul_nonneg (by linarith) (by linarith)
    have heq : 12159 / 12500 - (1 / 2 + 4 * e) * (1 - 6 / 5 * e) =
        (19 / 100 - e) * (17 / 5 - 24 / 5 * (e + 19 / 100)) := by ring
    have hsimp : (1 / 2 + 4 * e + 0 / (e + 1 / 5 * e)) * (1 - (e + 1 / 5 * e) / 1) =
        (1 / 2 + 4 * e) * (1 - 6 / 5 * e) := by ring
    linarith
  have ha : reinforcementBoth.a = 1 := rfl
  linarith

end Result13

-- Key Params helper lemmas
#print axioms Result13.Params.G_lt_a_implies_e_add_N_lt_v
#print axioms Result13.Params.dw_dt_rest_eq
#print axioms Result13.Params.wealth_grows_above_ec
#print axioms Result13.Params.dw_dt_rest_neg_of_lt_ec
#print axioms Result13.Params.dw_dt_rest_zero_iff
#print axioms Result13.Params.w_zero_of_dw_zero_of_lt_ec
#print axioms Result13.Params.x_zero_of_dw_zero_of_lt_ec
#print axioms Result13.Params.dw_dt_exact_eq_of_x_eq_Lw
#print axioms Result13.Params.believer_rest_iff_g_eq
#print axioms Result13.Params.g_strict_anti_of_pos
#print axioms Result13.Params.continuousOn_g_right
#print axioms Result13.Params.continuousOn_G

-- Main theorems and corollaries
#print axioms Result13.steady_state_e_le_ec
#print axioms Result13.steady_state_e_eq_ec_of_x_pos
#print axioms Result13.positive_steady_state_necessity
#print axioms Result13.positive_money_steady_state_necessity
#print axioms Result13.positive_steady_state_sufficiency
#print axioms Result13.positive_steady_state_sufficiency_exact
#print axioms Result13.positive_steady_state_iff
#print axioms Result13.positive_stake_steady_state_iff
#print axioms Result13.standing_error_of_R0_gt_one
#print axioms Result13.standing_error_of_R0_gt_one_strong

-- Section 3 (z:thm:amount) algebraic, positivity, Lyapunov, and rest-point lemmas
#print axioms Result13.fixed_unit_dx_identity
#print axioms Result13.one_sub_Lx_pos
#print axioms Result13.one_sub_Lx_ge_one_sub_Lv
#print axioms Result13.dx_dt_pos_of_e_gt_and_dB_nonpos
#print axioms Result13.dx_dt_neg_of_e_lt_and_dB_nonneg
#print axioms Result13.lyapunov_deriv_eq
#print axioms Result13.lyapunov_deriv_pos_of_e_gt
#print axioms Result13.lyapunov_deriv_neg_of_e_lt
#print axioms Result13.lyapunov_deriv_zero_iff
#print axioms Result13.rest_point_gt_iff_G_gt
#print axioms Result13.rest_point_eq_iff_G_eq

-- Concrete witnesses
#print axioms Result13.witness_standing_error_exists
#print axioms Result13.witness_standing_error_necessity_inst
#print axioms Result13.witness_positive_stake_iff_inst
#print axioms Result13.witness_collapse_no_steady_state
#print axioms Result13.witness_reinforcement
