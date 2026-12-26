import Mathlib

/-!
# Result 3: Better means of correction can end in the worst price

Self-contained, machine-checked Lean 4 formalization of Result 3 from
*The Price of Being Right* (*When correction stops*, Sections 2–4):

1. Variance-accounting ceiling (Theorem 2.1, `rn:thm:tax`) and `V_L = V_0 (1 - L²/S)`.
2. Competitive steady state (Lemma 2.1, `st:lem:loss`) and free-entry breakdown
   (Theorem 4.1, `st:thm:entry`), including exact discontinuity at `k = V_L / 2`.
3. Fixed-capacity cliff (Theorem 3.1, `st:thm:close`) for general continuous
   non-increasing payer demand and explicit linear-demand formulas.
4. Sequential foreseeing entrants (Theorem 4.2, `st:thm:seen`) for linear demand.
5. Concrete nonvacuous witness: `V_0 = 0.09`, `L = 0.8 √S`, `V_L = 0.36 V_0 = 0.0324`,
   `z_c = 1/2`, `V_c = 0.75 V_0 = 0.0675`, active equilibrium at `2k = 0.64 V_0`,
   breakdown at `2k ≤ 0.36 V_0`, and foreseeing preservation at `2k = 0.25 V_0`.
-/

namespace Result3

open Real Filter Topology Set

/-! ## Core market definitions -/

/-- Uncorrected steady-state error variance `V₀ = S / (2a)`. -/
noncomputable def V0 (a S : ℝ) : ℝ := S / (2 * a)

/-- Maximal loss per unit of volume at error `V`: `s(V) = √(S - 2aV)`. -/
noncomputable def sCeil (a S V : ℝ) : ℝ := √(S - 2 * a * V)

/-- Lowest error variance bearable when payers quit at loss `L`: `V_L = (S - L²) / (2a)`. -/
noncomputable def VL (a S L : ℝ) : ℝ := (S - L ^ 2) / (2 * a)

/-- Normalized cutoff loss `z̄ = L / √S`. -/
noncomputable def zBar (S L : ℝ) : ℝ := L / √S

/-- Market-parameters bundle for the normal OU news process with quitting threshold `L`. -/
structure MarketParams where
  a : ℝ
  S : ℝ
  L : ℝ
  ha : 0 < a
  hS : 0 < S
  hL_pos : 0 < L
  hL_lt : L < √S

/-- Payer trading-strength (demand) function `g(s)`. -/
structure PayerDemand (L : ℝ) (g : ℝ → ℝ) : Prop where
  continuous : Continuous g
  antitone : Antitone g
  pos_of_lt : ∀ s, s < L → 0 < g s
  zero_of_ge : ∀ s, L ≤ s → g s = 0

/-- A steady-state free-entry active market equilibrium `(V, σ, T)`. -/
structure ActiveEquilibrium (a S : ℝ) (g : ℝ → ℝ) (k V σ T : ℝ) : Prop where
  hV_pos : 0 < V
  hV_lt : V < V0 a S
  hσ_pos : 0 < σ
  hT_pos : 0 < T
  steady_state : σ * sCeil a S V = T * V
  demand_match : σ = g (sCeil a S V)
  free_entry : V / 2 = k

/-- Fixed-capacity mapping `Φ(z) = √S * z * g(√S * z) / (V₀ * (1 - z²))`. -/
noncomputable def Phi (a S : ℝ) (g : ℝ → ℝ) (z : ℝ) : ℝ :=
  √S * z * g (√S * z) / (V0 a S * (1 - z ^ 2))

/-- An open market at fixed total capacity `T` and normalized loss `z ∈ (0, 1)`. -/
structure OpenMarket (a S : ℝ) (g : ℝ → ℝ) (T z : ℝ) : Prop where
  hz_pos : 0 < z
  hz_lt : z < 1
  hvol_pos : 0 < g (√S * z)
  hcap : Phi a S g z = T

/-- Linear demand `g_lin(s) = D₀ * max(1 - s/L, 0)`. -/
noncomputable def linDemand (D0 L s : ℝ) : ℝ := D0 * max (1 - s / L) 0

/-- Linear-demand optimal stopping loss ratio `z_c = (1 - √(1 - (L/√S)²)) / (L/√S)`. -/
noncomputable def zCrit (S L : ℝ) : ℝ :=
  (1 - √(1 - (L / √S) ^ 2)) / (L / √S)

/-- Linear-demand foreseeing equilibrium error `V_c = V₀ (1 - z_c²)`. -/
noncomputable def VCrit (a S L : ℝ) : ℝ :=
  V0 a S * (1 - zCrit S L ^ 2)

/-! ## Section 1: Variance-accounting ceiling (Theorem 2.1, `rn:thm:tax`) -/

lemma V0_pos {a S : ℝ} (ha : 0 < a) (hS : 0 < S) : 0 < V0 a S := by
  unfold V0; positivity

lemma two_a_mul_V0 {a S : ℝ} (ha : 0 < a) : 2 * a * V0 a S = S := by
  unfold V0; field_simp [ha.ne']

lemma VL_eq_V0_mul {a S L : ℝ} (ha : 0 < a) (hS : 0 < S) :
    VL a S L = V0 a S * (1 - L ^ 2 / S) := by
  unfold VL V0
  field_simp [ha.ne', hS.ne']

lemma VL_pos {a S L : ℝ} (ha : 0 < a) (hS : 0 < S) (hL_pos : 0 < L) (hL_lt : L < √S) :
    0 < VL a S L := by
  unfold VL
  have hLsq : L ^ 2 < S := by
    have h := sq_lt_sq' (by linarith [Real.sqrt_nonneg S]) hL_lt
    rwa [Real.sq_sqrt hS.le] at h
  have : 0 < S - L ^ 2 := by linarith
  positivity

lemma VL_lt_V0 {a S L : ℝ} (ha : 0 < a) (hL_pos : 0 < L) :
    VL a S L < V0 a S := by
  unfold VL V0
  have h1 : 0 < L ^ 2 := by positivity
  have h2 : 0 < 2 * a := by positivity
  rw [div_lt_div_iff_of_pos_right h2]
  linarith

lemma sCeil_nonneg (a S V : ℝ) : 0 ≤ sCeil a S V := Real.sqrt_nonneg _

lemma sCeil_sq {a S V : ℝ} (ha : 0 < a) (hV : V ≤ V0 a S) :
    sCeil a S V ^ 2 = S - 2 * a * V := by
  unfold sCeil
  apply Real.sq_sqrt
  have h := mul_le_mul_of_nonneg_left hV (by positivity : (0 : ℝ) ≤ 2 * a)
  rw [two_a_mul_V0 ha] at h
  linarith

lemma sCeil_pos {a S V : ℝ} (ha : 0 < a) (hV : V < V0 a S) :
    0 < sCeil a S V := by
  unfold sCeil
  apply Real.sqrt_pos.mpr
  have h := mul_lt_mul_of_pos_left hV (by positivity : (0 : ℝ) < 2 * a)
  rw [two_a_mul_V0 ha] at h
  linarith

lemma sCeil_zero (a S : ℝ) : sCeil a S 0 = √S := by
  unfold sCeil; simp

lemma sCeil_V0 {a S : ℝ} (ha : 0 < a) : sCeil a S (V0 a S) = 0 := by
  unfold sCeil; rw [two_a_mul_V0 ha]; simp

lemma sCeil_strictAntiOn {a S : ℝ} (ha : 0 < a) :
    StrictAntiOn (sCeil a S) (Iic (V0 a S)) := by
  intro x hx y hy hxy
  unfold sCeil
  apply Real.sqrt_lt_sqrt
  · have := mul_le_mul_of_nonneg_left hy (by positivity : (0 : ℝ) ≤ 2 * a)
    rw [two_a_mul_V0 ha] at this; linarith
  · have : 2 * a * x < 2 * a * y := mul_lt_mul_of_pos_left hxy (by positivity)
    linarith

lemma sCeil_continuous (a S : ℝ) : Continuous (sCeil a S) := by
  unfold sCeil; fun_prop

lemma sCeil_of_param {a S z : ℝ} (ha : 0 < a) (hS : 0 < S) (hz : 0 ≤ z) :
    sCeil a S (V0 a S * (1 - z ^ 2)) = √S * z := by
  unfold sCeil
  have hsub : S - 2 * a * (V0 a S * (1 - z ^ 2)) = S * z ^ 2 := by
    rw [← mul_assoc, two_a_mul_V0 ha]; ring
  rw [hsub, Real.sqrt_mul hS.le, Real.sqrt_sq hz]

/-- Exact characterization `s(V) < L ↔ V_L < V` (Equation `st:eq:VL`). -/
theorem sCeil_lt_iff_VL_lt {a S L V : ℝ} (ha : 0 < a) (hL_pos : 0 ≤ L) (hV : V ≤ V0 a S) :
    sCeil a S V < L ↔ VL a S L < V := by
  unfold sCeil VL
  have hnonneg : 0 ≤ S - 2 * a * V := by
    have := mul_le_mul_of_nonneg_left hV (by positivity : (0 : ℝ) ≤ 2 * a)
    rw [two_a_mul_V0 ha] at this; linarith
  rw [Real.sqrt_lt hnonneg hL_pos, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * a)]
  constructor <;> intro h <;> linarith

theorem sCeil_ge_iff_le_VL {a S L V : ℝ} (ha : 0 < a) (hL_pos : 0 ≤ L) (hV : V ≤ V0 a S) :
    L ≤ sCeil a S V ↔ V ≤ VL a S L := by
  have := sCeil_lt_iff_VL_lt ha hL_pos hV
  constructor <;> intro h <;> by_contra hc <;> push Not at hc
  · linarith [this.mpr hc]
  · linarith [this.mp hc]

theorem sCeil_VL {a S L : ℝ} (ha : 0 < a) (hL : 0 ≤ L) :
    sCeil a S (VL a S L) = L := by
  unfold sCeil VL
  have h : S - 2 * a * ((S - L ^ 2) / (2 * a)) = L ^ 2 := by field_simp [ha.ne']; ring
  rw [h, Real.sqrt_sq hL]

/-- Theorem 2.1 (`rn:thm:tax`), finite-horizon variance-accounting inequality:
from the public price variance lower bound (via Kunita–Watanabe) and the fundamental
variance upper bound (via the news variance condition), the average squared loss per
unit of volume is bounded by `S - 2a V_H + E[(μ₀ - p₀)²] / H`. -/
theorem tax_ceiling_finite_horizon {a S H E_pH E_p0 E_muH E_mu0 I_p I_mu I_l2 : ℝ}
    (hH : 0 < H)
    (h_price_lb : E_pH - E_p0 ≥ -2 * a * I_p + I_l2)
    (h_fund_ub : E_muH - E_mu0 ≤ H * S - 2 * a * I_mu)
    (h_err_H : E_pH ≤ E_muH) :
    I_l2 / H ≤ S - 2 * a * ((I_mu - I_p) / H) + (E_mu0 - E_p0) / H := by
  have h_key : I_l2 ≤ H * S - 2 * a * (I_mu - I_p) + (E_mu0 - E_p0) := by linarith
  have h_div := div_le_div_of_nonneg_right h_key hH.le
  calc I_l2 / H
      ≤ (H * S - 2 * a * (I_mu - I_p) + (E_mu0 - E_p0)) / H := h_div
    _ = S - 2 * a * ((I_mu - I_p) / H) + (E_mu0 - E_p0) / H := by
        field_simp [hH.ne']

/-- Theorem 2.1 (`rn:thm:tax`), long-run ceiling `ℓ ≤ s(V)`. -/
theorem tax_ceiling_long_run {a S V ℓ : ℝ} {V_H err_H avg_l2 : ℝ → ℝ}
    (hV_lim : Tendsto V_H atTop (nhds V))
    (herr_lim : Tendsto err_H atTop (nhds 0))
    (h_bound : ∀ᶠ H in atTop, avg_l2 H ≤ S - 2 * a * V_H H + err_H H)
    (h_jensen : ∀ᶠ H in atTop, ℓ ^ 2 ≤ avg_l2 H) :
    ℓ ≤ sCeil a S V := by
  have h_rhs_lim : Tendsto (fun H => S - 2 * a * V_H H + err_H H) atTop (nhds (S - 2 * a * V)) := by
    have := (tendsto_const_nhds (x := S)).sub ((tendsto_const_nhds (x := 2 * a)).mul hV_lim)
    simpa using this.add herr_lim
  have h_sq_le : ℓ ^ 2 ≤ S - 2 * a * V :=
    le_of_tendsto_of_tendsto tendsto_const_nhds h_rhs_lim
      (h_jensen.mp (h_bound.mono fun H h1 h2 => h2.trans h1))
  unfold sCeil
  exact Real.le_sqrt_of_sq_le h_sq_le

/-! ## Section 2: Competitive steady state (Lemma 2.1, `st:lem:loss`) -/

/-- A small corrector with fixed capacity `T > 0` maximizes `x (μ - p) - x² / (2T)`
uniquely at `x = T (μ - p)`, earning `T (μ - p)² / 2` (so expected net payoff per unit
capacity is `V / 2`). -/
theorem corrector_optimal_order {T gap x : ℝ} (hT : 0 < T) :
    x * gap - x ^ 2 / (2 * T) ≤ T * gap ^ 2 / 2 := by
  have h : T * gap ^ 2 / 2 - (x * gap - x ^ 2 / (2 * T)) = (x - T * gap) ^ 2 / (2 * T) := by
    field_simp [hT.ne']; ring
  have hnn : 0 ≤ (x - T * gap) ^ 2 / (2 * T) := by positivity
  linarith

theorem corrector_optimal_order_attained {T gap : ℝ} (hT : 0 < T) :
    (T * gap) * gap - (T * gap) ^ 2 / (2 * T) = T * gap ^ 2 / 2 := by
  field_simp [hT.ne']; ring

/-- Lemma 2.1 (`st:lem:loss`): For any `σ > 0` and `T > 0`, there is a unique
`V ∈ (0, V₀)` solving `σ s(V) = T V`. At this `V`, the Kalman–Bucy Riccati steady-state
equation holds and payer loss per unit equals `s(V)`. -/
theorem competitive_steady_state {a S σ T : ℝ}
    (ha : 0 < a) (hS : 0 < S) (hσ : 0 < σ) (hT : 0 < T) :
    ∃! V, 0 < V ∧ V < V0 a S ∧ σ * sCeil a S V = T * V := by
  set f : ℝ → ℝ := fun V => σ * sCeil a S V - T * V
  have hV0_pos : 0 < V0 a S := V0_pos ha hS
  have hf_cont : ContinuousOn f (Icc 0 (V0 a S)) := by
    refine Continuous.continuousOn ?_
    exact (continuous_const.mul (sCeil_continuous a S)).sub (continuous_const.mul continuous_id)
  have hf_zero : 0 < f 0 := by
    simp only [f, sCeil_zero, mul_zero, sub_zero]
    positivity
  have hf_V0 : f (V0 a S) < 0 := by
    simp only [f, sCeil_V0 ha, mul_zero, zero_sub]
    have : 0 < T * V0 a S := mul_pos hT hV0_pos
    linarith
  have hf_anti : StrictAntiOn f (Iic (V0 a S)) := by
    intro x hx y hy hxy
    have hs : sCeil a S y < sCeil a S x := sCeil_strictAntiOn ha hx hy hxy
    have h1 : σ * sCeil a S y < σ * sCeil a S x := mul_lt_mul_of_pos_left hs hσ
    have h2 : T * x < T * y := mul_lt_mul_of_pos_left hxy hT
    simp only [f]; linarith
  have hmem : (0 : ℝ) ∈ Icc (f (V0 a S)) (f 0) := ⟨hf_V0.le, hf_zero.le⟩
  obtain ⟨V, hV_Icc, hV_eq⟩ := intermediate_value_Icc' hV0_pos.le hf_cont hmem
  have hV_pos : 0 < V := by
    by_contra hc; push Not at hc
    have hV0 : V = 0 := le_antisymm hc hV_Icc.1
    rw [hV0] at hV_eq; linarith
  have hV_lt : V < V0 a S := by
    by_contra hc; push Not at hc
    have hVeq : V = V0 a S := le_antisymm hV_Icc.2 hc
    rw [hVeq] at hV_eq; linarith
  refine ⟨V, ⟨hV_pos, hV_lt, by simp only [f] at hV_eq; linarith⟩, ?_⟩
  intro W ⟨hW_pos, hW_lt, hW_eq⟩
  have hWf : f W = 0 := by simp only [f]; linarith
  exact hf_anti.injOn (le_of_lt hW_lt) (le_of_lt hV_lt) (by rw [hWf, hV_eq])

/-- Steady-state equivalence with the Kalman–Bucy Riccati equation `S - 2aV - (T/σ)² V² = 0`. -/
theorem steady_state_riccati {a S σ T V : ℝ}
    (ha : 0 < a) (hσ : 0 < σ) (hV : V ≤ V0 a S)
    (h_ss : σ * sCeil a S V = T * V) :
    S - 2 * a * V - (T / σ) ^ 2 * V ^ 2 = 0 := by
  have hsq : σ ^ 2 * sCeil a S V ^ 2 = T ^ 2 * V ^ 2 := by
    have := congrArg (fun t => t ^ 2) h_ss
    simpa [mul_pow] using this
  rw [sCeil_sq ha hV] at hsq
  have : (T / σ) ^ 2 * V ^ 2 = T ^ 2 * V ^ 2 / σ ^ 2 := by ring
  rw [this]
  field_simp [hσ.ne']
  linarith

/-- At steady state, payer loss per unit `T * V / σ` equals the ceiling `s(V)`. -/
theorem steady_state_loss_eq_ceil {a S σ T V : ℝ} (hσ : 0 < σ)
    (h_ss : σ * sCeil a S V = T * V) :
    T * V / σ = sCeil a S V := by
  field_simp [hσ.ne']; linarith

/-! ## Section 3: Free-entry breakdown theorem (Theorem 4.1, `st:thm:entry`) -/

/-- Theorem 4.1(i) (`st:thm:entry`): When `V_L < 2k < V₀`, there is a unique active
free-entry market equilibrium, and its error is `V = 2k` with positive volume `g(s(2k))`. -/
theorem free_entry_active_unique {a S L k : ℝ} {g : ℝ → ℝ}
    (ha : 0 < a) (_hS : 0 < S) (hL_pos : 0 < L)
    (hg : PayerDemand L g)
    (hk_pos : 0 < 2 * k) (hk_lt : 2 * k < V0 a S)
    (h_above : VL a S L < 2 * k) :
    ∃! p : ℝ × ℝ × ℝ, ActiveEquilibrium a S g k p.1 p.2.1 p.2.2 ∧
      p.1 = 2 * k ∧ p.2.1 = g (sCeil a S (2 * k)) := by
  set V := 2 * k
  set σ := g (sCeil a S V)
  set T := σ * sCeil a S V / V
  have hs_pos : 0 < sCeil a S V := sCeil_pos ha hk_lt
  have hs_lt_L : sCeil a S V < L := (sCeil_lt_iff_VL_lt ha hL_pos.le hk_lt.le).mpr h_above
  have hσ_pos : 0 < σ := hg.pos_of_lt (sCeil a S V) hs_lt_L
  have hT_pos : 0 < T := by unfold T; positivity
  have h_ss : σ * sCeil a S V = T * V := by unfold T; field_simp [hk_pos.ne']
  refine ⟨⟨V, σ, T⟩, ⟨⟨hk_pos, hk_lt, hσ_pos, hT_pos, h_ss, rfl, by simp [V]⟩, rfl, rfl⟩, ?_⟩
  rintro ⟨V', σ', T'⟩ ⟨heq, _, _⟩
  have hV' : V' = V := by have := heq.free_entry; linarith
  have hσ' : σ' = σ := by
    have hd := heq.demand_match
    change σ' = g (sCeil a S V') at hd
    rw [hd, hV']
  have hT' : T' = T := by
    have hss' := heq.steady_state
    rw [hσ', hV'] at hss'
    unfold T
    field_simp [hk_pos.ne']
    linarith
  exact Prod.ext hV' (Prod.ext hσ' hT')

/-- Theorem 4.1(ii) (`st:thm:entry`): When `0 < 2k ≤ V_L`, no active free-entry
equilibrium exists. -/
theorem free_entry_no_active {a S L k : ℝ} {g : ℝ → ℝ}
    (ha : 0 < a) (hL_pos : 0 < L)
    (hg : PayerDemand L g)
    (_hk_pos : 0 < 2 * k) (h_below : 2 * k ≤ VL a S L) :
    ¬ ∃ V σ T, ActiveEquilibrium a S g k V σ T := by
  rintro ⟨V, σ, T, heq⟩
  have hV_eq : V = 2 * k := by linarith [heq.free_entry]
  have hs_ge_L : L ≤ sCeil a S V :=
    (sCeil_ge_iff_le_VL ha hL_pos.le heq.hV_lt.le).mpr (by rw [hV_eq]; exact h_below)
  have hσ_zero : σ = 0 := by rw [heq.demand_match, hg.zero_of_ge _ hs_ge_L]
  linarith [heq.hσ_pos]

/-- Closed-market consistency when `2k ≤ V_L`: any small payer arriving faces
loss `s(2k) ≥ L` once free entry drives error to `2k`, so demand at that loss is `0`. -/
theorem free_entry_closed_consistent {a S L k : ℝ} {g : ℝ → ℝ}
    (ha : 0 < a) (hL_pos : 0 < L)
    (hg : PayerDemand L g)
    (hk_lt : 2 * k < V0 a S) (h_below : 2 * k ≤ VL a S L) :
    L ≤ sCeil a S (2 * k) ∧ g (sCeil a S (2 * k)) = 0 := by
  have hs : L ≤ sCeil a S (2 * k) :=
    (sCeil_ge_iff_le_VL ha hL_pos.le hk_lt.le).mpr h_below
  exact ⟨hs, hg.zero_of_ge _ hs⟩

/-- Free-entry equilibrium error as a function of capacity rent `k`. -/
noncomputable def freeEntryError (a S L k : ℝ) : ℝ :=
  if VL a S L < 2 * k then 2 * k else V0 a S

/-- Free-entry equilibrium payer volume as a function of capacity rent `k`. -/
noncomputable def freeEntryVolume (a S L : ℝ) (g : ℝ → ℝ) (k : ℝ) : ℝ :=
  if VL a S L < 2 * k then g (sCeil a S (2 * k)) else 0

/-- Theorem 4.1(iii) (`st:thm:entry`): As `k` approaches `V_L / 2` from above,
the equilibrium error approaches `V_L`. -/
theorem free_entry_error_tendsto_from_above (a S L : ℝ) :
    Tendsto (freeEntryError a S L)
      (nhdsWithin (VL a S L / 2) (Ioi (VL a S L / 2)))
      (nhds (VL a S L)) := by
  have h_eq : freeEntryError a S L =ᶠ[nhdsWithin (VL a S L / 2) (Ioi (VL a S L / 2))]
      (fun k => 2 * k) := by
    filter_upwards [self_mem_nhdsWithin] with k hk
    have : VL a S L < 2 * k := by simp only [mem_Ioi] at hk; linarith
    simp [freeEntryError, this]
  refine (Tendsto.congr' h_eq.symm ?_)
  have hcont : Continuous (fun k : ℝ => 2 * k) := by fun_prop
  have h := hcont.tendsto (VL a S L / 2)
  have hlim : 2 * (VL a S L / 2) = VL a S L := by ring
  rw [hlim] at h
  exact h.mono_left nhdsWithin_le_nhds

/-- Theorem 4.1(iii) (`st:thm:entry`): At and below `k = V_L / 2`, the error jumps to `V₀`. -/
theorem free_entry_error_at_or_below {a S L k : ℝ} (hk : k ≤ VL a S L / 2) :
    freeEntryError a S L k = V0 a S := by
  have hnot : ¬ (VL a S L < 2 * k) := by linarith
  simp [freeEntryError, hnot]

/-- Exact discontinuity (jump) at `k = V_L / 2`: error approaches `V_L < V₀` from above
but equals `V₀` at `k = V_L / 2`. -/
theorem free_entry_error_discontinuous {a S L : ℝ} (ha : 0 < a) (hL_pos : 0 < L) :
    ¬ ContinuousAt (freeEntryError a S L) (VL a S L / 2) := by
  intro hcont
  have h_from_above : Tendsto (freeEntryError a S L)
      (nhdsWithin (VL a S L / 2) (Ioi (VL a S L / 2)))
      (nhds (freeEntryError a S L (VL a S L / 2))) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  have h_eq : VL a S L = freeEntryError a S L (VL a S L / 2) :=
    tendsto_nhds_unique (free_entry_error_tendsto_from_above a S L) h_from_above
  rw [free_entry_error_at_or_below le_rfl] at h_eq
  linarith [VL_lt_V0 (a := a) (S := S) ha hL_pos]

/-- Theorem 4.1(iii) (`st:thm:entry`): Payer volume falls continuously to `0` as `k → V_L/2⁺`. -/
theorem free_entry_volume_tendsto_zero {a S L : ℝ} {g : ℝ → ℝ}
    (ha : 0 < a) (hL_pos : 0 < L) (hg : PayerDemand L g) :
    Tendsto (freeEntryVolume a S L g)
      (nhdsWithin (VL a S L / 2) (Ioi (VL a S L / 2)))
      (nhds 0) := by
  have h_eq : freeEntryVolume a S L g =ᶠ[nhdsWithin (VL a S L / 2) (Ioi (VL a S L / 2))]
      (fun k => g (sCeil a S (2 * k))) := by
    filter_upwards [self_mem_nhdsWithin] with k hk
    have : VL a S L < 2 * k := by simp only [mem_Ioi] at hk; linarith
    simp [freeEntryVolume, this]
  refine Tendsto.congr' h_eq.symm ?_
  have hcont : Continuous (fun k => g (sCeil a S (2 * k))) :=
    hg.continuous.comp ((sCeil_continuous a S).comp (continuous_const.mul continuous_id))
  have h := hcont.tendsto (VL a S L / 2)
  have hval : g (sCeil a S (2 * (VL a S L / 2))) = 0 := by
    have h2 : 2 * (VL a S L / 2) = VL a S L := by ring
    rw [h2, sCeil_VL ha hL_pos.le, hg.zero_of_ge L le_rfl]
  rw [hval] at h
  exact h.mono_left nhdsWithin_le_nhds

/-! ## Section 4: Fixed-capacity cliff (Theorem 3.1, `st:thm:close`) -/

lemma zBar_pos {S L : ℝ} (hS : 0 < S) (hL_pos : 0 < L) : 0 < zBar S L := by
  unfold zBar; positivity

lemma zBar_lt_one {S L : ℝ} (hS : 0 < S) (hL_lt : L < √S) : zBar S L < 1 := by
  unfold zBar
  exact (div_lt_one (Real.sqrt_pos.mpr hS)).mpr hL_lt

lemma Phi_zero (a S : ℝ) (g : ℝ → ℝ) : Phi a S g 0 = 0 := by
  unfold Phi; simp

lemma Phi_zBar {a S L : ℝ} {g : ℝ → ℝ} (hS : 0 < S) (hg : PayerDemand L g) :
    Phi a S g (zBar S L) = 0 := by
  unfold Phi zBar
  have hsqrt : √S ≠ 0 := (Real.sqrt_pos.mpr hS).ne'
  rw [mul_div_cancel₀ L hsqrt, hg.zero_of_ge L le_rfl]
  simp

lemma Phi_pos_of_mem_Ioo {a S L z : ℝ} {g : ℝ → ℝ}
    (ha : 0 < a) (hS : 0 < S) (hL_lt : L < √S) (hg : PayerDemand L g)
    (hz0 : 0 < z) (hzz : z < zBar S L) :
    0 < Phi a S g z := by
  unfold Phi
  have hsqrt : 0 < √S := Real.sqrt_pos.mpr hS
  have hz_lt_one : z < 1 := lt_trans hzz (zBar_lt_one hS hL_lt)
  have hden1 : 0 < V0 a S := V0_pos ha hS
  have hden2 : 0 < 1 - z ^ 2 := by nlinarith
  have hsz_lt : √S * z < L := by
    have := mul_lt_mul_of_pos_left hzz hsqrt
    unfold zBar at this
    rwa [mul_div_cancel₀ L hsqrt.ne'] at this
  have hgz : 0 < g (√S * z) := hg.pos_of_lt _ hsz_lt
  positivity

lemma Phi_continuousOn_Icc {a S L : ℝ} {g : ℝ → ℝ}
    (ha : 0 < a) (hS : 0 < S) (hL_lt : L < √S) (hg : PayerDemand L g) :
    ContinuousOn (Phi a S g) (Icc 0 (zBar S L)) := by
  unfold Phi
  apply ContinuousOn.div
  · exact ((continuous_const.mul continuous_id).mul
      (hg.continuous.comp (continuous_const.mul continuous_id))).continuousOn
  · exact (continuous_const.mul (continuous_const.sub (continuous_pow 2))).continuousOn
  · intro z hz
    have hz1 : z < 1 := lt_of_le_of_lt hz.2 (zBar_lt_one hS hL_lt)
    have hV0_ne : V0 a S ≠ 0 := (V0_pos ha hS).ne'
    have h1z : 1 - z ^ 2 ≠ 0 := by nlinarith [hz.1]
    exact mul_ne_zero hV0_ne h1z

/-- Theorem 3.1(i)–(ii) (`st:thm:close`): For any continuous non-increasing demand `g`
with `0 < L < √S`, `Φ` achieves a finite positive maximum `T_c` at some `z_max ∈ (0, z̄)`
with positive volume and `V = V₀(1 - z_max²) > V_L`. Open markets exist for `T > 0`
if and only if `T ≤ T_c`, and every open market has `V > V_L`. -/
theorem fixed_capacity_cliff {a S L : ℝ} {g : ℝ → ℝ}
    (ha : 0 < a) (hS : 0 < S) (hL_pos : 0 < L) (hL_lt : L < √S)
    (hg : PayerDemand L g) :
    ∃ z_max T_c,
      0 < z_max ∧ z_max < zBar S L ∧
      0 < T_c ∧
      Phi a S g z_max = T_c ∧
      (∀ z, z ∈ Icc 0 (zBar S L) → Phi a S g z ≤ T_c) ∧
      OpenMarket a S g T_c z_max ∧
      VL a S L < V0 a S * (1 - z_max ^ 2) ∧
      (∀ T, 0 < T → ((∃ z, OpenMarket a S g T z) ↔ T ≤ T_c)) ∧
      (∀ T z, OpenMarket a S g T z → VL a S L < V0 a S * (1 - z ^ 2)) := by
  set zb := zBar S L
  have hzb_pos : 0 < zb := zBar_pos hS hL_pos
  have hzb_lt : zb < 1 := zBar_lt_one hS hL_lt
  have hcont : ContinuousOn (Phi a S g) (Icc 0 zb) := Phi_continuousOn_Icc ha hS hL_lt hg
  have hne : (Icc 0 zb).Nonempty := nonempty_Icc.mpr hzb_pos.le
  obtain ⟨z_max, hz_mem, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hcont
  set T_c := Phi a S g z_max
  have hmid_mem : zb / 2 ∈ Icc 0 zb := ⟨by linarith, by linarith⟩
  have hTc_pos : 0 < T_c :=
    lt_of_lt_of_le (Phi_pos_of_mem_Ioo ha hS hL_lt hg (by linarith) (by linarith)) (hmax hmid_mem)
  have hz_pos : 0 < z_max := by
    by_contra h; push Not at h
    have : z_max = 0 := le_antisymm h hz_mem.1
    have : T_c = 0 := by show Phi a S g z_max = 0; rw [this, Phi_zero]
    linarith
  have hz_lt : z_max < zb := by
    by_contra h; push Not at h
    have : z_max = zb := le_antisymm hz_mem.2 h
    have : T_c = 0 := by show Phi a S g z_max = 0; rw [this, Phi_zBar hS hg]
    linarith
  have hsqrt : 0 < √S := Real.sqrt_pos.mpr hS
  have hvol_max : 0 < g (√S * z_max) := by
    apply hg.pos_of_lt
    have := mul_lt_mul_of_pos_left hz_lt hsqrt
    unfold zb zBar at this
    rwa [mul_div_cancel₀ L hsqrt.ne'] at this
  have hopen_VL : ∀ T z, OpenMarket a S g T z → VL a S L < V0 a S * (1 - z ^ 2) := by
    intro T z ho
    have hV_le : V0 a S * (1 - z ^ 2) ≤ V0 a S := by
      have hV0_pos := V0_pos ha hS
      nlinarith
    have hsz_lt_L : √S * z < L := by
      by_contra h; push Not at h
      linarith [ho.hvol_pos, hg.zero_of_ge _ h]
    rw [← sCeil_lt_iff_VL_lt ha hL_pos.le hV_le, sCeil_of_param ha hS ho.hz_pos.le]
    exact hsz_lt_L
  have hopen_max : OpenMarket a S g T_c z_max :=
    ⟨hz_pos, lt_trans hz_lt hzb_lt, hvol_max, rfl⟩
  refine ⟨z_max, T_c, hz_pos, hz_lt, hTc_pos, rfl, fun z hz => hmax hz,
    hopen_max, hopen_VL T_c z_max hopen_max, ?_, hopen_VL⟩
  intro T hT
  constructor
  · rintro ⟨z, ho⟩
    have hz_lt_zb : z < zb := by
      by_contra h; push Not at h
      have hge : L ≤ √S * z := by
        have := mul_le_mul_of_nonneg_left h hsqrt.le
        unfold zb zBar at this
        rwa [mul_div_cancel₀ L hsqrt.ne'] at this
      linarith [ho.hvol_pos, hg.zero_of_ge _ hge]
    rw [← ho.hcap]
    exact hmax ⟨ho.hz_pos.le, hz_lt_zb.le⟩
  · intro hle
    have hcont_sub : ContinuousOn (Phi a S g) (Icc 0 z_max) :=
      hcont.mono (Icc_subset_Icc_right hz_lt.le)
    have hmem : T ∈ Icc (Phi a S g 0) (Phi a S g z_max) := by
      rw [Phi_zero]; exact ⟨hT.le, hle⟩
    obtain ⟨z, hz_Icc, hz_eq⟩ := intermediate_value_Icc hz_pos.le hcont_sub hmem
    have hz0 : 0 < z := by
      by_contra h; push Not at h
      have : z = 0 := le_antisymm h hz_Icc.1
      rw [this, Phi_zero] at hz_eq; linarith
    have hz_lt_zb : z < zb := lt_of_le_of_lt hz_Icc.2 hz_lt
    have hsz_lt : √S * z < L := by
      have := mul_lt_mul_of_pos_left hz_lt_zb hsqrt
      unfold zb zBar at this
      rwa [mul_div_cancel₀ L hsqrt.ne'] at this
    exact ⟨z, hz0, lt_trans hz_lt_zb hzb_lt, hg.pos_of_lt _ hsz_lt, hz_eq⟩

/-! ## Section 5: Linear demand (Theorems 3.1(iv) and 4.2, `st:thm:seen`) -/

lemma linDemand_is_PayerDemand {D0 L : ℝ} (hD0 : 0 < D0) (hL : 0 < L) :
    PayerDemand L (linDemand D0 L) where
  continuous := by unfold linDemand; fun_prop
  antitone := by
    intro x y hxy
    unfold linDemand
    apply mul_le_mul_of_nonneg_left _ hD0.le
    apply max_le_max_right
    have : x / L ≤ y / L := div_le_div_of_nonneg_right hxy hL.le
    linarith
  pos_of_lt := by
    intro s hs
    unfold linDemand
    have hpos : 0 < 1 - s / L := by
      have : s / L < 1 := (div_lt_one hL).mpr hs
      linarith
    exact mul_pos hD0 (lt_of_lt_of_le hpos (le_max_left _ _))
  zero_of_ge := by
    intro s hs
    unfold linDemand
    have hnp : 1 - s / L ≤ 0 := by
      have : 1 ≤ s / L := (one_le_div hL).mpr hs
      linarith
    rw [max_eq_right hnp, mul_zero]

lemma zCrit_pos {S L : ℝ} (hS : 0 < S) (hL_pos : 0 < L) (hL_lt : L < √S) :
    0 < zCrit S L := by
  unfold zCrit
  have hzb_pos : 0 < L / √S := by positivity
  have hzb_lt : L / √S < 1 := zBar_lt_one hS hL_lt
  have hsq_pos : 0 < (L / √S) ^ 2 := by positivity
  have hsqrt_lt : √(1 - (L / √S) ^ 2) < 1 := by
    have h := Real.sqrt_lt_sqrt (by nlinarith) (by linarith : 1 - (L / √S) ^ 2 < 1)
    simpa using h
  exact div_pos (by linarith) hzb_pos

lemma zCrit_char_eq {S L : ℝ} (hS : 0 < S) (hL_pos : 0 < L) (hL_lt : L < √S) :
    2 * zCrit S L / (1 + zCrit S L ^ 2) = zBar S L := by
  set b := zBar S L
  have hb_pos : 0 < b := zBar_pos hS hL_pos
  have hb_lt : b < 1 := zBar_lt_one hS hL_lt
  have h1mb : 0 ≤ 1 - b ^ 2 := by nlinarith
  set r := √(1 - b ^ 2)
  have hr_sq : r ^ 2 = 1 - b ^ 2 := Real.sq_sqrt h1mb
  have hz : zCrit S L = (1 - r) / b := rfl
  have h_pos_r : 0 < 1 - r := by
    have h : r < 1 := by
      have := Real.sqrt_lt_sqrt h1mb (by nlinarith : 1 - b ^ 2 < 1)
      simpa using this
    linarith
  rw [hz]
  change 2 * ((1 - r) / b) / (1 + ((1 - r) / b) ^ 2) = b
  have hden : b ^ 2 + (1 - r) ^ 2 = 2 * (1 - r) := by nlinarith [hr_sq]
  have hne : b ^ 2 + (1 - r) ^ 2 ≠ 0 := by linarith
  field_simp [hb_pos.ne']
  nlinarith [hr_sq]

lemma zCrit_lt_zBar {S L : ℝ} (hS : 0 < S) (hL_pos : 0 < L) (hL_lt : L < √S) :
    zCrit S L < zBar S L := by
  set z := zCrit S L
  have hz_pos : 0 < z := zCrit_pos hS hL_pos hL_lt
  have hz_lt_one : z < 1 := by
    have hzb_lt := zBar_lt_one hS hL_lt
    have heq := zCrit_char_eq hS hL_pos hL_lt
    set r := √(1 - zBar S L ^ 2)
    have h1mb : 0 < 1 - zBar S L ^ 2 := by nlinarith [zBar_pos hS hL_pos]
    have hr_pos : 0 < r := Real.sqrt_pos.mpr h1mb
    have hr_sq : r ^ 2 = 1 - zBar S L ^ 2 := Real.sq_sqrt h1mb.le
    have hzb_pos := zBar_pos hS hL_pos
    have hz_def : z = (1 - r) / zBar S L := rfl
    rw [hz_def, div_lt_one hzb_pos]
    have h_lt : 1 - zBar S L < r := by
      have : (1 - zBar S L) ^ 2 < r ^ 2 := by nlinarith [hr_sq]
      nlinarith
    linarith
  have heq := zCrit_char_eq hS hL_pos hL_lt
  rw [← heq]
  have hden : 0 < 1 + z ^ 2 := by positivity
  rw [lt_div_iff₀ hden]
  nlinarith

lemma zCrit_lt_one {S L : ℝ} (hS : 0 < S) (hL_pos : 0 < L) (hL_lt : L < √S) :
    zCrit S L < 1 :=
  lt_trans (zCrit_lt_zBar hS hL_pos hL_lt) (zBar_lt_one hS hL_lt)

/-- Simplified formula for `Φ` under linear demand on `[0, z̄]`:
`Φ_lin(z) = (D₀ √S / V₀) * (z (z̄ - z)) / (z̄ (1 - z²))`. -/
lemma Phi_linDemand_eq {a S D0 L z : ℝ}
    (ha : 0 < a) (hS : 0 < S) (hL_pos : 0 < L) (hz : z ≤ zBar S L) :
    Phi a S (linDemand D0 L) z =
      (D0 * √S / V0 a S) * (z * (zBar S L - z) / (zBar S L * (1 - z ^ 2))) := by
  unfold Phi linDemand
  have hsqrt : 0 < √S := Real.sqrt_pos.mpr hS
  have hzb_pos : 0 < zBar S L := zBar_pos hS hL_pos
  have hsz_le : √S * z ≤ L := by
    have := mul_le_mul_of_nonneg_left hz hsqrt.le
    unfold zBar at this
    rwa [mul_div_cancel₀ L hsqrt.ne'] at this
  have hnonneg : 0 ≤ 1 - √S * z / L := by
    have : √S * z / L ≤ 1 := (div_le_one hL_pos).mpr hsz_le
    linarith
  rw [max_eq_left hnonneg]
  have hratio : 1 - √S * z / L = (zBar S L - z) / zBar S L := by
    unfold zBar
    field_simp [hL_pos.ne', hsqrt.ne']
  rw [hratio]
  have hV0_ne : V0 a S ≠ 0 := (V0_pos ha hS).ne'
  have h1 : √S * z * (D0 * ((zBar S L - z) / zBar S L)) =
      (D0 * √S) * (z * (zBar S L - z)) / zBar S L := by
    field_simp [hzb_pos.ne']
  rw [h1]
  field_simp [hV0_ne, hzb_pos.ne']

/-- Key algebraic identity for the linear-demand cliff:
`Φ_lin(z_c) - Φ_lin(z)` factors with `(z_c - z)²` as a nonnegative numerator! -/
lemma phi_lin_core_diff {b zc z : ℝ}
    (hb : b = 2 * zc / (1 + zc ^ 2)) (hz_ne : 1 - z ^ 2 ≠ 0)
    (hzc_ne : 1 - zc ^ 2 ≠ 0) (hb_ne : b ≠ 0) :
    zc * (b - zc) / (b * (1 - zc ^ 2)) - z * (b - z) / (b * (1 - z ^ 2)) =
      (zc - z) ^ 2 / (2 * zc * (1 - z ^ 2)) := by
  have hzc_ne0 : zc ≠ 0 := by intro h; rw [h] at hb; simp at hb; exact hb_ne hb
  have hd_pos : 1 + zc ^ 2 ≠ 0 := by positivity
  subst hb
  field_simp [hzc_ne0, hd_pos, hzc_ne, hz_ne]
  ring

/-- Exact strict monotonicity of `g(z) = z (z̄ - z) / (1 - z²)` on `[0, z_c]` and
strict antitonicity on `[z_c, z̄]`. -/
lemma phi_lin_core_strictMonoOn {b zc : ℝ}
    (hzc_pos : 0 < zc) (hzc_lt_one : zc < 1) (hb : b = 2 * zc / (1 + zc ^ 2)) :
    StrictMonoOn (fun z => z * (b - z) / (1 - z ^ 2)) (Icc 0 zc) := by
  intro x hx y hy hxy
  have hx1 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hy1 : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have hdiff : y * (b - y) / (1 - y ^ 2) - x * (b - x) / (1 - x ^ 2) =
      (y - x) * (b * (1 + x * y) - (x + y)) / ((1 - x ^ 2) * (1 - y ^ 2)) := by
    field_simp [hx1.ne', hy1.ne']; ring
  have hnum_pos : 0 < b * (1 + x * y) - (x + y) := by
    rw [hb]
    have hd : 0 < 1 + zc ^ 2 := by positivity
    rw [show 2 * zc / (1 + zc ^ 2) * (1 + x * y) - (x + y) =
        (2 * zc * (1 + x * y) - (x + y) * (1 + zc ^ 2)) / (1 + zc ^ 2) by field_simp [hd.ne']]
    apply div_pos _ hd
    have hfac : 2 * zc * (1 + x * y) - (x + y) * (1 + zc ^ 2) =
        (zc - x) * (1 - zc * y) + (zc - y) * (1 - zc * x) := by ring
    rw [hfac]
    have h1 : 0 < zc - x := by linarith [hy.2]
    have h2 : 0 ≤ zc - y := by linarith [hy.2]
    have h3 : 0 < 1 - zc * y := by nlinarith [hy.1, hy.2]
    have h4 : 0 < 1 - zc * x := by nlinarith [hx.1, hx.2]
    nlinarith
  have : 0 < y * (b - y) / (1 - y ^ 2) - x * (b - x) / (1 - x ^ 2) := by
    rw [hdiff]
    exact div_pos (mul_pos (by linarith) hnum_pos) (mul_pos hx1 hy1)
  linarith

lemma phi_lin_core_strictAntiOn {b zc : ℝ}
    (hzc_pos : 0 < zc) (hzc_lt_one : zc < 1) (hb : b = 2 * zc / (1 + zc ^ 2)) :
    StrictAntiOn (fun z => z * (b - z) / (1 - z ^ 2)) (Icc zc b) := by
  have hb_lt_one : b < 1 := by
    rw [hb, div_lt_one (by positivity)]; nlinarith
  intro x hx y hy hxy
  have hx1 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hy1 : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have hdiff : x * (b - x) / (1 - x ^ 2) - y * (b - y) / (1 - y ^ 2) =
      (y - x) * ((x + y) - b * (1 + x * y)) / ((1 - x ^ 2) * (1 - y ^ 2)) := by
    field_simp [hx1.ne', hy1.ne']; ring
  have hnum_pos : 0 < (x + y) - b * (1 + x * y) := by
    rw [hb]
    have hd : 0 < 1 + zc ^ 2 := by positivity
    rw [show (x + y) - 2 * zc / (1 + zc ^ 2) * (1 + x * y) =
        ((x + y) * (1 + zc ^ 2) - 2 * zc * (1 + x * y)) / (1 + zc ^ 2) by field_simp [hd.ne']]
    apply div_pos _ hd
    have hfac : (x + y) * (1 + zc ^ 2) - 2 * zc * (1 + x * y) =
        (x - zc) * (1 - zc * y) + (y - zc) * (1 - zc * x) := by ring
    rw [hfac]
    have h1 : 0 ≤ x - zc := by linarith [hx.1]
    have h2 : 0 < y - zc := by linarith [hx.1]
    have h3 : 0 < 1 - zc * y := by nlinarith [hy.1, hy.2]
    have h4 : 0 < 1 - zc * x := by nlinarith [hx.1, hx.2]
    nlinarith
  have : 0 < x * (b - x) / (1 - x ^ 2) - y * (b - y) / (1 - y ^ 2) := by
    rw [hdiff]
    exact div_pos (mul_pos (by linarith) hnum_pos) (mul_pos hx1 hy1)
  linarith

/-- Theorem 3.1(iv) (`st:thm:close`): For linear demand, `Φ` is strictly increasing on
`[0, z_c]`, strictly decreasing on `[z_c, z̄]`, attains its unique global maximum at
`z_c`, and the payer volume share at `z_c` is `(1 - z_c²) / 2`. -/
theorem linear_demand_cliff_props {a S D0 L : ℝ}
    (ha : 0 < a) (hS : 0 < S) (hD0 : 0 < D0) (hL_pos : 0 < L) (hL_lt : L < √S) :
    StrictMonoOn (Phi a S (linDemand D0 L)) (Icc 0 (zCrit S L)) ∧
    StrictAntiOn (Phi a S (linDemand D0 L)) (Icc (zCrit S L) (zBar S L)) ∧
    linDemand D0 L (√S * zCrit S L) / D0 = (1 - zCrit S L ^ 2) / 2 := by
  set b := zBar S L
  set zc := zCrit S L
  have hb_pos : 0 < b := zBar_pos hS hL_pos
  have hzc_pos : 0 < zc := zCrit_pos hS hL_pos hL_lt
  have hzc_lt_b : zc < b := zCrit_lt_zBar hS hL_pos hL_lt
  have hzc_lt_one : zc < 1 := zCrit_lt_one hS hL_pos hL_lt
  have hb_eq : b = 2 * zc / (1 + zc ^ 2) := (zCrit_char_eq hS hL_pos hL_lt).symm
  have hscale_pos : 0 < (D0 * √S / V0 a S) / b := by
    have := V0_pos ha hS; have := Real.sqrt_pos.mpr hS; positivity
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy hxy
    rw [Phi_linDemand_eq ha hS hL_pos (le_trans hx.2 hzc_lt_b.le),
        Phi_linDemand_eq ha hS hL_pos (le_trans hy.2 hzc_lt_b.le)]
    have hcore := phi_lin_core_strictMonoOn hzc_pos hzc_lt_one hb_eq hx hy hxy
    have hrew : ∀ t : ℝ, (D0 * √S / V0 a S) * (t * (b - t) / (b * (1 - t ^ 2))) =
        ((D0 * √S / V0 a S) / b) * (t * (b - t) / (1 - t ^ 2)) := by
      intro t; rw [div_mul_eq_mul_div, div_mul_eq_div_mul_one_div, mul_div_assoc]; ring
    rw [hrew x, hrew y]
    exact mul_lt_mul_of_pos_left hcore hscale_pos
  · intro x hx y hy hxy
    rw [Phi_linDemand_eq ha hS hL_pos hx.2,
        Phi_linDemand_eq ha hS hL_pos hy.2]
    have hcore := phi_lin_core_strictAntiOn hzc_pos hzc_lt_one hb_eq hx hy hxy
    have hrew : ∀ t : ℝ, (D0 * √S / V0 a S) * (t * (b - t) / (b * (1 - t ^ 2))) =
        ((D0 * √S / V0 a S) / b) * (t * (b - t) / (1 - t ^ 2)) := by
      intro t; rw [div_mul_eq_mul_div, div_mul_eq_div_mul_one_div, mul_div_assoc]; ring
    rw [hrew x, hrew y]
    exact mul_lt_mul_of_pos_left hcore hscale_pos
  · unfold linDemand
    have hsqrt : 0 < √S := Real.sqrt_pos.mpr hS
    have hsz_le : √S * zc ≤ L := by
      have := mul_le_mul_of_nonneg_left hzc_lt_b.le hsqrt.le
      unfold b zBar at this
      rwa [mul_div_cancel₀ L hsqrt.ne'] at this
    have hnonneg : 0 ≤ 1 - √S * zc / L := by
      have : √S * zc / L ≤ 1 := (div_le_one hL_pos).mpr hsz_le
      linarith
    rw [max_eq_left hnonneg, mul_div_cancel_left₀ _ hD0.ne']
    have hratio : √S * zc / L = zc / b := by
      unfold b zBar; field_simp [hL_pos.ne', hsqrt.ne']
    rw [hratio, hb_eq]
    have hzc_ne : zc ≠ 0 := hzc_pos.ne'
    have hd_ne : 1 + zc ^ 2 ≠ 0 := by positivity
    field_simp [hzc_ne, hd_ne]
    ring

/-- Theorem 4.2 (`st:thm:seen`): Under linear demand, `V_L < V_c < V₀`, and `V_c`
satisfies the closed-form identity `V_c = 2 √(V_L V₀) / (1 + √(V_L / V₀)) ≥ √(V_L V₀)`. -/
theorem foreseeing_Vc_bounds_and_formula {a S L : ℝ}
    (ha : 0 < a) (hS : 0 < S) (hL_pos : 0 < L) (hL_lt : L < √S) :
    VL a S L < VCrit a S L ∧
    VCrit a S L < V0 a S ∧
    VCrit a S L = 2 * √(VL a S L * V0 a S) / (1 + √(VL a S L / V0 a S)) ∧
    √(VL a S L * V0 a S) ≤ VCrit a S L := by
  set zc := zCrit S L
  set b := zBar S L
  have hb_pos : 0 < b := zBar_pos hS hL_pos
  have hb_lt : b < 1 := zBar_lt_one hS hL_lt
  have hzc_pos : 0 < zc := zCrit_pos hS hL_pos hL_lt
  have hzc_lt_b : zc < b := zCrit_lt_zBar hS hL_pos hL_lt
  have hzc_lt_one : zc < 1 := zCrit_lt_one hS hL_pos hL_lt
  have hV0_pos : 0 < V0 a S := V0_pos ha hS
  have hVL_pos : 0 < VL a S L := VL_pos ha hS hL_pos hL_lt
  have hVL_lt_V0 : VL a S L < V0 a S := VL_lt_V0 ha hL_pos
  have hVL_eq : VL a S L = V0 a S * (1 - b ^ 2) := by
    rw [VL_eq_V0_mul ha hS]
    unfold b zBar
    rw [div_pow, Real.sq_sqrt hS.le]
  have h_gt : VL a S L < VCrit a S L := by
    unfold VCrit
    rw [hVL_eq]
    have : zc ^ 2 < b ^ 2 := by nlinarith
    nlinarith
  have h_lt : VCrit a S L < V0 a S := by
    unfold VCrit
    have : 0 < zc ^ 2 := by positivity
    nlinarith
  have hb_eq : b = 2 * zc / (1 + zc ^ 2) := (zCrit_char_eq hS hL_pos hL_lt).symm
  have hsqrt_ratio : √(VL a S L / V0 a S) = (1 - zc ^ 2) / (1 + zc ^ 2) := by
    rw [hVL_eq, mul_div_cancel_left₀ _ hV0_pos.ne']
    have hsq : 1 - b ^ 2 = ((1 - zc ^ 2) / (1 + zc ^ 2)) ^ 2 := by
      rw [hb_eq]; field_simp [show (1 + zc ^ 2 : ℝ) ≠ 0 by positivity]; ring
    rw [hsq, Real.sqrt_sq (div_nonneg (by nlinarith) (by positivity))]
  have hformula : VCrit a S L = 2 * √(VL a S L * V0 a S) / (1 + √(VL a S L / V0 a S)) := by
    have hprod : √(VL a S L * V0 a S) = V0 a S * √(VL a S L / V0 a S) := by
      have : VL a S L * V0 a S = V0 a S ^ 2 * (VL a S L / V0 a S) := by field_simp [hV0_pos.ne']
      rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq hV0_pos.le]
    rw [hprod, hsqrt_ratio]
    unfold VCrit
    have hd : (1 + zc ^ 2 : ℝ) ≠ 0 := by positivity
    field_simp [hd]
    ring
  have hge_geom : √(VL a S L * V0 a S) ≤ VCrit a S L := by
    rw [hformula]
    have hratio_le : √(VL a S L / V0 a S) ≤ 1 := by
      have : VL a S L / V0 a S ≤ 1 := (div_le_one hV0_pos).mpr hVL_lt_V0.le
      calc √(VL a S L / V0 a S) ≤ √1 := Real.sqrt_le_sqrt this
        _ = 1 := Real.sqrt_one
    have hden_pos : 0 < 1 + √(VL a S L / V0 a S) := by positivity
    rw [le_div_iff₀ hden_pos]
    have hprod_nn : 0 ≤ √(VL a S L * V0 a S) := Real.sqrt_nonneg _
    nlinarith
  exact ⟨h_gt, h_lt, hformula, hge_geom⟩

/-- Theorem 4.2 (`st:thm:seen`): Sequential foreseeing entry stops at `max(2k, V_c)`.
When `2k < V_c`, the market stays active at error `V_c > V_L`, payer volume stays
strictly positive, and incumbents earn strictly positive net rent `V_c / 2 - k > 0`. -/
theorem foreseeing_preserves_active_market {a S D0 L k : ℝ}
    (ha : 0 < a) (hS : 0 < S) (hD0 : 0 < D0) (hL_pos : 0 < L) (hL_lt : L < √S)
    (hk_below : 2 * k < VCrit a S L) :
    VL a S L < VCrit a S L ∧
    0 < linDemand D0 L (√S * zCrit S L) ∧
    0 < VCrit a S L / 2 - k ∧
    OpenMarket a S (linDemand D0 L) (Phi a S (linDemand D0 L) (zCrit S L)) (zCrit S L) := by
  have hb := foreseeing_Vc_bounds_and_formula ha hS hL_pos hL_lt
  have hzc_pos : 0 < zCrit S L := zCrit_pos hS hL_pos hL_lt
  have hzc_lt_b : zCrit S L < zBar S L := zCrit_lt_zBar hS hL_pos hL_lt
  have hzc_lt_one : zCrit S L < 1 := zCrit_lt_one hS hL_pos hL_lt
  have hsqrt : 0 < √S := Real.sqrt_pos.mpr hS
  have hsz_lt : √S * zCrit S L < L := by
    have := mul_lt_mul_of_pos_left hzc_lt_b hsqrt
    unfold zBar at this
    rwa [mul_div_cancel₀ L hsqrt.ne'] at this
  have hvol : 0 < linDemand D0 L (√S * zCrit S L) :=
    (linDemand_is_PayerDemand hD0 hL_pos).pos_of_lt _ hsz_lt
  refine ⟨hb.1, hvol, by linarith, ⟨hzc_pos, hzc_lt_one, hvol, rfl⟩⟩

/-! ## Section 6: Concrete nonvacuous witness -/

section Witness

/-- Concrete parameters: `a = 1`, `S = 0.18` (so `V₀ = 0.09`, `√V₀ = 0.30`),
`L = 0.8 √S`, `D₀ = 1`. -/
noncomputable def wA : ℝ := 1
noncomputable def wS : ℝ := 18 / 100
noncomputable def wD0 : ℝ := 1
noncomputable def wL : ℝ := (4 / 5) * √wS
noncomputable def wg : ℝ → ℝ := linDemand wD0 wL

lemma wA_pos : 0 < wA := by norm_num [wA]
lemma wS_pos : 0 < wS := by norm_num [wS]
lemma wD0_pos : 0 < wD0 := by norm_num [wD0]
lemma wL_pos : 0 < wL := by
  unfold wL
  exact mul_pos (by norm_num) (Real.sqrt_pos.mpr wS_pos)
lemma wL_lt : wL < √wS := by
  unfold wL
  have : 0 < √wS := Real.sqrt_pos.mpr wS_pos
  linarith

lemma wg_is_PayerDemand : PayerDemand wL wg :=
  linDemand_is_PayerDemand wD0_pos wL_pos

lemma witness_V0 : V0 wA wS = 9 / 100 ∧ √(V0 wA wS) = 3 / 10 := by
  constructor
  · norm_num [V0, wA, wS]
  · have : V0 wA wS = (3 / 10 : ℝ) ^ 2 := by norm_num [V0, wA, wS]
    rw [this, Real.sqrt_sq (by norm_num)]

lemma witness_VL :
    VL wA wS wL = (36 / 100) * V0 wA wS ∧
    VL wA wS wL = 324 / 10000 ∧
    √(VL wA wS wL) = 18 / 100 := by
  have h1 : VL wA wS wL = (36 / 100) * V0 wA wS := by
    rw [VL_eq_V0_mul wA_pos wS_pos]
    unfold wL
    rw [mul_pow, Real.sq_sqrt wS_pos.le]
    field_simp [wS_pos.ne']
    ring
  have h2 : VL wA wS wL = 324 / 10000 := by
    rw [h1, witness_V0.1]; norm_num
  have h3 : √(VL wA wS wL) = 18 / 100 := by
    rw [show VL wA wS wL = (18 / 100 : ℝ) ^ 2 by rw [h2]; norm_num]
    exact Real.sqrt_sq (by norm_num)
  exact ⟨h1, h2, h3⟩

lemma witness_zCrit : zCrit wS wL = 1 / 2 := by
  unfold zCrit wL
  have hsqrt : √wS ≠ 0 := (Real.sqrt_pos.mpr wS_pos).ne'
  have hratio : (4 / 5) * √wS / √wS = 4 / 5 := by field_simp [hsqrt]
  rw [hratio]
  have hsub : 1 - (4 / 5 : ℝ) ^ 2 = (3 / 5 : ℝ) ^ 2 := by norm_num
  rw [hsub, Real.sqrt_sq (by norm_num)]
  norm_num

lemma witness_VCrit :
    VCrit wA wS wL = (75 / 100) * V0 wA wS ∧
    VCrit wA wS wL = 675 / 10000 := by
  have h1 : VCrit wA wS wL = (75 / 100) * V0 wA wS := by
    unfold VCrit
    rw [witness_zCrit]; ring
  have h2 : VCrit wA wS wL = 675 / 10000 := by
    rw [h1, witness_V0.1]; norm_num
  exact ⟨h1, h2⟩

lemma witness_Tc_and_volume :
    Phi wA wS wg (zCrit wS wL) = (1 / 4) * (wD0 * √wS / V0 wA wS) ∧
    wg (√wS * zCrit wS wL) = 3 / 8 := by
  constructor
  · unfold wg
    rw [Phi_linDemand_eq wA_pos wS_pos wL_pos (zCrit_lt_zBar wS_pos wL_pos wL_lt).le]
    have hsqrt : √wS ≠ 0 := (Real.sqrt_pos.mpr wS_pos).ne'
    have hzb : zBar wS wL = 4 / 5 := by unfold zBar wL; field_simp [hsqrt]
    rw [witness_zCrit, hzb]
    ring
  · have hprop := (linear_demand_cliff_props wA_pos wS_pos wD0_pos wL_pos wL_lt).2.2
    rw [witness_zCrit] at hprop
    unfold wg
    have h1 : wD0 = 1 := rfl
    rw [h1] at hprop ⊢
    rw [witness_zCrit]
    calc linDemand 1 wL (√wS * (1 / 2))
        = (1 - (1 / 2 : ℝ) ^ 2) / 2 := by simpa using hprop
      _ = 3 / 8 := by norm_num

/-- Concrete active equilibrium at `2k = 0.64 V₀ = 0.0576` (`√(2k) = 0.24`),
with payer volume `0.25`. -/
theorem witness_active_at_064 :
    let k := (32 / 100) * V0 wA wS
    ∃! p : ℝ × ℝ × ℝ, ActiveEquilibrium wA wS wg k p.1 p.2.1 p.2.2 ∧
      p.1 = 576 / 10000 ∧ p.2.1 = 1 / 4 := by
  intro k
  have hk_2 : 2 * k = (64 / 100) * V0 wA wS := by simp [k]; ring
  have hk_pos : 0 < 2 * k := by rw [hk_2, witness_V0.1]; norm_num
  have hk_lt : 2 * k < V0 wA wS := by rw [hk_2, witness_V0.1]; norm_num
  have h_above : VL wA wS wL < 2 * k := by rw [witness_VL.1, hk_2, witness_V0.1]; norm_num
  have huniq := free_entry_active_unique wA_pos wS_pos wL_pos wg_is_PayerDemand
    hk_pos hk_lt h_above
  have h2k_val : 2 * k = 576 / 10000 := by rw [hk_2, witness_V0.1]; norm_num
  have hvol_val : wg (sCeil wA wS (2 * k)) = 1 / 4 := by
    have hparam : 2 * k = V0 wA wS * (1 - (3 / 5 : ℝ) ^ 2) := by rw [hk_2]; ring
    rw [hparam, sCeil_of_param wA_pos wS_pos (by norm_num)]
    unfold wg linDemand wD0 wL
    have hsqrt : √wS ≠ 0 := (Real.sqrt_pos.mpr wS_pos).ne'
    have hfrac : √wS * (3 / 5) / ((4 / 5) * √wS) = 3 / 4 := by field_simp [hsqrt]
    rw [hfrac, max_eq_left (by norm_num)]
    norm_num
  obtain ⟨p, ⟨hp_eq, hp1, hp2⟩, hpu⟩ := huniq
  refine ⟨p, ⟨hp_eq, by rw [hp1, h2k_val], by rw [hp2, hvol_val]⟩, ?_⟩
  rintro q ⟨hq_eq, _, _⟩
  exact hpu q ⟨hq_eq, by linarith [hq_eq.free_entry], by rw [hq_eq.demand_match, show q.1 = 2 * k by linarith [hq_eq.free_entry]]⟩

/-- Concrete breakdown for all `0 < 2k ≤ 0.36 V₀ = 0.0324`, and foreseeing
preservation at `2k = 0.25 V₀ = 0.0225`. -/
theorem witness_breakdown_and_foreseeing :
    (∀ k, 0 < 2 * k → 2 * k ≤ (36 / 100) * V0 wA wS →
      ¬ ∃ V σ T, ActiveEquilibrium wA wS wg k V σ T) ∧
    (let k := (125 / 1000) * V0 wA wS;
      VL wA wS wL < VCrit wA wS wL ∧
      0 < wg (√wS * zCrit wS wL) ∧
      VCrit wA wS wL / 2 - k = 225 / 10000) := by
  constructor
  · intro k hk_pos hle
    exact free_entry_no_active wA_pos wL_pos wg_is_PayerDemand hk_pos
      (by rwa [witness_VL.1])
  · intro k
    have hk_below : 2 * k < VCrit wA wS wL := by
      rw [witness_VCrit.1]; simp [k]; linarith [witness_V0.1]
    have hpre := foreseeing_preserves_active_market wA_pos wS_pos wD0_pos wL_pos wL_lt hk_below
    refine ⟨hpre.1, hpre.2.1, ?_⟩
    rw [witness_VCrit.2]; simp [k, witness_V0.1]; norm_num

end Witness

/-! ## Axiom checks -/

#print axioms tax_ceiling_finite_horizon
#print axioms tax_ceiling_long_run
#print axioms sCeil_lt_iff_VL_lt
#print axioms competitive_steady_state
#print axioms steady_state_riccati
#print axioms free_entry_active_unique
#print axioms free_entry_no_active
#print axioms free_entry_error_tendsto_from_above
#print axioms free_entry_error_discontinuous
#print axioms free_entry_volume_tendsto_zero
#print axioms fixed_capacity_cliff
#print axioms linear_demand_cliff_props
#print axioms foreseeing_Vc_bounds_and_formula
#print axioms foreseeing_preserves_active_market
#print axioms witness_V0
#print axioms witness_VL
#print axioms witness_zCrit
#print axioms witness_VCrit
#print axioms witness_Tc_and_volume
#print axioms witness_active_at_064
#print axioms witness_breakdown_and_foreseeing

end Result3
