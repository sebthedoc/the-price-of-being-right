import Mathlib

/-!
# Result 6: A gap can be too slow to be worth correcting

Self-contained Lean 4 (4.36 / Mathlib) formalization of the deterministic,
algebraic, variational, Riccati, and supremum-bound core of Result 6:
- Theorem 4.1 (`vi:thm:ceiling`): no-news ceiling `ν / (2 * (1 + √γ))`,
  independence of gap size `v_f`, short-stay floor `ν / (4 * γ)`, and
  independent payout rate bound `+ d / (γ - 1)`.
- Proposition 4.2 (`vi:prop:news`): variance share `ρ = s² / (s² + w²)`,
  asymptotic worth `R(ρ)`, strict monotonicity in `ρ ∈ (0, 1]`, and
  `R(ρ) ≤ R(1) = ν / (2 * (1 + √γ))`.
- Lemma A.1 (`vi:lem:drift`): exact quadratic optimization (completing the
  square) for both CRRA (power) and CARA utilities.
- Riccati ODE (`vi:eq:Y`) and PDE coefficient matching (`vi:eq:J`).
- Exact algebraic cancellation `U * v_f = (Y - 1) / 2` showing `v_f = s² / (2ν)`
  drops out of the Gaussian initial-gap factor in `N(H)` (`vi:eq:N`).
- Explicit closed-form Riccati ODE solution `riccatiY` (`vi:eq:Y`), proved to
  satisfy `HasDerivAt`, `riccatiY ν β 0 = 1`, `1 < riccatiY ν β t < 1/√(1-β)`
  for `t > 0`, and `riccatiY' > 0`.
- Exact closed-form integral `riccatiN` (`vi:eq:N`) with `HasDerivAt`, proving
  via the Mean Value Theorem (`exists_deriv_eq_slope`) with NO smuggled bounds:
  `ν * ρ / (4 * γ) < riccatiN ν β H / ((γ - 1) * H) < R(ρ) ≤ ceiling ν γ`,
  and for `χ ≥ ceiling ν γ`, `exp((γ - 1) * (χ - P(H)) * H) > 1`.
- Finite-stay convexity identity, always-on lower bound `N₁' ≥ β / 4`,
  independent payout-hazard exponential bound (Theorem 4.1(c)),
  and flattening coefficient negativity (Lemma A.2, `vi:lem:flat`).
- Concrete non-vacuous witnesses (`ν = 1/5`, `γ = 3`, ceiling `< 4/100`,
  `ρ = 1` vs `ρ = 366/1000` and exact `ρ = 72/197 ≈ 0.36548` for `√v_f = 30%`, `w = 25%`).

Scope relative to `sources/result-6-gap-too-slow-to-correct.txt` and
`sources/how-long/{a1_waiting,s4_waiting}.tex`:
- **Proved directly in Lean:** all algebraic identities, square completion,
  Riccati/PDE coefficient matching, monotonicity/ceiling/floor/payout bounds,
  flattening coefficient negativity, and concrete witnesses below.
- **Outside Lean (stochastic Itô/Beneš bridge):** Itô's formula, Beneš
  martingale criterion, supermartingale duality (`vi:prop:known`), Gaussian
  initial-gap integration (`vi:eq:N`), conditional expectation over independent
  exit times, Lemma A.3 (`vi:lem:onlywhile`), and CARA surprise-exit
  `√((1/3)ln(νT))` (`vi:eq:surprise`). See `PROOF_MAP.md`.

Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
-/

noncomputable section

namespace Result6

open Real

/-! ## 1. Parameters and Variance Share -/

/-- Total instantaneous variance of a unit position against the gap: `σ² = s² + w²`. -/
def sigma2 (s w : ℝ) : ℝ := s ^ 2 + w ^ 2

/-- Share of variance coming from the gap itself: `ρ = s² / (s² + w²)`. -/
def rho (s w : ℝ) : ℝ := s ^ 2 / sigma2 s w

/-- Effective parameter `β = (γ - 1) ρ / γ` for power utility (CRRA). -/
def betaCRRA (γ r : ℝ) : ℝ := (γ - 1) * r / γ

lemma sigma2_pos {s : ℝ} (hs : 0 < s) (w : ℝ) : 0 < sigma2 s w := by
  unfold sigma2
  positivity

lemma rho_pos {s : ℝ} (hs : 0 < s) (w : ℝ) : 0 < rho s w := by
  unfold rho
  exact div_pos (sq_pos_of_pos hs) (sigma2_pos hs w)

lemma rho_le_one {s : ℝ} (hs : 0 < s) (w : ℝ) : rho s w ≤ 1 := by
  unfold rho sigma2
  rw [div_le_one (by positivity : 0 < s ^ 2 + w ^ 2)]
  linarith [sq_nonneg w]

lemma rho_no_news {s : ℝ} (hs : 0 < s) : rho s 0 = 1 := by
  unfold rho sigma2
  have hs2 : s ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hs)
  field_simp [hs2]
  ring

lemma betaCRRA_pos {γ r : ℝ} (hγ : 1 < γ) (hr : 0 < r) : 0 < betaCRRA γ r := by
  unfold betaCRRA
  exact div_pos (mul_pos (by linarith) hr) (by linarith)

lemma betaCRRA_lt_one {γ r : ℝ} (hγ : 1 < γ) (hr : r ≤ 1) : betaCRRA γ r < 1 := by
  unfold betaCRRA
  rw [div_lt_one (by linarith : 0 < γ)]
  nlinarith

lemma betaCRRA_strictMono {γ : ℝ} (hγ : 1 < γ) : StrictMono (betaCRRA γ) := by
  intro r₁ r₂ h
  unfold betaCRRA
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h (by linarith)) (by linarith)

/-! ## 2. Drift Operator and Exact Quadratic Optimization (Lemma A.1) -/

/-- Parameter identity for power utility: `b / (γ σ²) = β / s²`, where `b = γ - 1`. -/
lemma param_id_crra {γ s : ℝ} (hγ : γ ≠ 0) (hs : s ≠ 0) (w : ℝ)
    (hσ : sigma2 s w ≠ 0) :
    (γ - 1) / (γ * sigma2 s w) = betaCRRA γ (rho s w) / s ^ 2 := by
  unfold betaCRRA rho
  have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
  field_simp [hγ, hs2, hσ]

/-- Parameter identity for CARA utility: `1 / σ² = ρ / s²`. -/
lemma param_id_cara {s : ℝ} (hs : s ≠ 0) (w : ℝ) (hσ : sigma2 s w ≠ 0) :
    1 / sigma2 s w = rho s w / s ^ 2 := by
  unfold rho
  have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
  field_simp [hs2, hσ]

/-- Nonlinear differential operator `Lψ` from eq. (`vi:eq:Lop`). -/
def operatorL (ν s β e ψ' ψ'' : ℝ) : ℝ :=
  (1 / 2) * s ^ 2 * (ψ'' + ψ' ^ 2) - ν * e * ψ' - (β / (2 * s ^ 2)) * (ν * e - s ^ 2 * ψ') ^ 2

/-- Optimal portfolio weight `θ_ψ = (ν e - s² ψ') / (γ σ²)` for CRRA utility. -/
def thetaOpt (ν γ s w e ψ' : ℝ) : ℝ :=
  (ν * e - s ^ 2 * ψ') / (γ * sigma2 s w)

/-- Optimal money position `n_ψ = (ν e - s² ψ') / (g σ²)` for CARA utility. -/
def nOpt (ν g s w e ψ' : ℝ) : ℝ :=
  (ν * e - s ^ 2 * ψ') / (g * sigma2 s w)

/-- Full relative drift of `V^{-b} e^{ψ(e)}` under arbitrary weight `θ` (Lemma A.1, CRRA). -/
def crraDrift (ν γ s w e ψ' ψ'' θ : ℝ) : ℝ :=
  let b := γ - 1
  (1 / 2) * s ^ 2 * (ψ'' + ψ' ^ 2) - ν * e * ψ'
    + (1 / 2) * b * γ * sigma2 s w * θ ^ 2 - b * θ * (ν * e - s ^ 2 * ψ')

/-- Full relative drift of `e^{-gG + ψ(e)}` under arbitrary position `n` (Lemma A.1, CARA). -/
def caraDrift (ν g s w e ψ' ψ'' n : ℝ) : ℝ :=
  (1 / 2) * s ^ 2 * (ψ'' + ψ' ^ 2) - ν * e * ψ'
    + (1 / 2) * g ^ 2 * sigma2 s w * n ^ 2 - g * n * (ν * e - s ^ 2 * ψ')

/-- Exact square completion for CRRA utility (Lemma A.1, `vi:lem:drift`). -/
theorem crra_drift_completing_square {ν γ s w e ψ' ψ'' θ : ℝ}
    (hγ : 1 < γ) (hs : 0 < s) :
    crraDrift ν γ s w e ψ' ψ'' θ =
      operatorL ν s (betaCRRA γ (rho s w)) e ψ' ψ''
        + (1 / 2) * (γ - 1) * γ * sigma2 s w * (θ - thetaOpt ν γ s w e ψ') ^ 2 := by
  unfold crraDrift operatorL thetaOpt betaCRRA rho
  have hγ0 : γ ≠ 0 := by linarith
  have hs2 : s ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hs)
  have hσ : sigma2 s w ≠ 0 := ne_of_gt (sigma2_pos hs w)
  field_simp [hγ0, hs2, hσ]
  ring

/-- The drift is minimized over all portfolio weights `θ` at `θ = thetaOpt`. -/
theorem crra_drift_ge_operatorL {ν γ s w e ψ' ψ'' θ : ℝ}
    (hγ : 1 < γ) (hs : 0 < s) :
    operatorL ν s (betaCRRA γ (rho s w)) e ψ' ψ'' ≤ crraDrift ν γ s w e ψ' ψ'' θ := by
  rw [crra_drift_completing_square hγ hs]
  have hpos : 0 ≤ (1 / 2) * (γ - 1) * γ * sigma2 s w * (θ - thetaOpt ν γ s w e ψ') ^ 2 := by
    have hb : 0 < γ - 1 := by linarith
    have hγp : 0 < γ := by linarith
    have hσp : 0 < sigma2 s w := sigma2_pos hs w
    positivity
  linarith

/-- Exact square completion for CARA utility (Lemma A.1, `vi:lem:drift`). -/
theorem cara_drift_completing_square {ν g s w e ψ' ψ'' n : ℝ}
    (hg : 0 < g) (hs : 0 < s) :
    caraDrift ν g s w e ψ' ψ'' n =
      operatorL ν s (rho s w) e ψ' ψ''
        + (1 / 2) * g ^ 2 * sigma2 s w * (n - nOpt ν g s w e ψ') ^ 2 := by
  unfold caraDrift operatorL nOpt rho
  have hg0 : g ≠ 0 := ne_of_gt hg
  have hs2 : s ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hs)
  have hσ : sigma2 s w ≠ 0 := ne_of_gt (sigma2_pos hs w)
  field_simp [hg0, hs2, hσ]
  ring

/-! ## 3. Riccati ODE and PDE Coefficient Matching (`vi:eq:Y`, `vi:eq:J`) -/

/-- Exact algebraic equivalence in the derivation of the Riccati ODE (`vi:eq:Y`). -/
lemma riccati_coeff_match (β Y : ℝ) :
    -((Y - 1) ^ 2 + 2 * (Y - 1) - β * Y ^ 2) = 1 - (1 - β) * Y ^ 2 := by
  ring

/-- Constant term match in `∂_t ln J = L ln J`. -/
lemma pde_match_const {ν s Y : ℝ} (hs : s ≠ 0) :
    -(1 / 2) * s ^ 2 * (ν / s ^ 2 * (Y - 1)) = -(1 / 2) * ν * (Y - 1) := by
  have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
  field_simp [hs2]

/-- Quadratic (`e²`) coefficient match between `U = (ν/s²)(Y - 1)` and the Riccati ODE. -/
theorem pde_match_e2 {ν s β Y Y' : ℝ} (hν : ν ≠ 0) (hs : s ≠ 0) :
    let U := ν / s ^ 2 * (Y - 1)
    let U' := ν / s ^ 2 * Y'
    (-(1 / 2) * U' = (1 / 2) * s ^ 2 * U ^ 2 + ν * U - β * ν ^ 2 * Y ^ 2 / (2 * s ^ 2)) ↔
      (Y' = ν * (1 - (1 - β) * Y ^ 2)) := by
  dsimp only
  have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
  constructor <;> intro h
  · have hmul : -2 * s ^ 2 / ν * (-(1 / 2) * (ν / s ^ 2 * Y')) =
        -2 * s ^ 2 / ν * ((1 / 2) * s ^ 2 * (ν / s ^ 2 * (Y - 1)) ^ 2 +
          ν * (ν / s ^ 2 * (Y - 1)) - β * ν ^ 2 * Y ^ 2 / (2 * s ^ 2)) := by
      rw [h]
    field_simp [hν, hs2] at hmul
    rw [hmul]
    ring
  · rw [h]
    field_simp [hs2]
    ring

/-- For `0 < β < 1` and `Y > 0`, `1 - (1 - β) Y² > 0 ↔ Y < 1 / √(1 - β)`. -/
lemma riccati_rhs_pos_iff {β Y : ℝ} (hβ1 : β < 1) (hY : 0 < Y) :
    0 < 1 - (1 - β) * Y ^ 2 ↔ Y < 1 / Real.sqrt (1 - β) := by
  have hk : 0 < 1 - β := by linarith
  have hsq : 0 < Real.sqrt (1 - β) := Real.sqrt_pos.mpr hk
  rw [lt_div_iff₀ hsq]
  constructor
  · intro h
    have hlt : (Y * Real.sqrt (1 - β)) ^ 2 < 1 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt hk)]
      linarith
    nlinarith [mul_pos hY hsq]
  · intro h
    have hlt : (Y * Real.sqrt (1 - β)) ^ 2 < 1 ^ 2 := by
      nlinarith [mul_pos hY hsq]
    rw [mul_pow, Real.sq_sqrt (le_of_lt hk)] at hlt
    linarith

/-! ## 4. The Ceiling (Theorem 4.1) and News (Proposition 4.2) -/

/-- No-news ceiling `χ_max = ν / (2 * (1 + √γ))` (Theorem 4.1, eq. `vi:eq:ceiling`). -/
def ceiling (ν γ : ℝ) : ℝ := ν / (2 * (1 + Real.sqrt γ))

/-- Asymptotic worth `R(ρ)` with gap variance share `ρ` (Proposition 4.2, eq. `vi:eq:Rrho`). -/
def asymptoticWorth (ν γ r : ℝ) : ℝ :=
  ν / (2 * (γ - 1)) * (Real.sqrt (γ / (γ - (γ - 1) * r)) - 1)

lemma ceiling_pos {ν γ : ℝ} (hν : 0 < ν) (hγ : 1 < γ) : 0 < ceiling ν γ := by
  unfold ceiling
  have hsq : 0 < Real.sqrt γ := Real.sqrt_pos.mpr (by linarith)
  positivity

/-- The ceiling equals `R(1)`: `ν (√γ - 1) / (2 (γ - 1)) = ν / (2 (1 + √γ))`. -/
theorem ceiling_eq_asymptoticWorth_one {ν γ : ℝ} (hγ : 1 < γ) :
    asymptoticWorth ν γ 1 = ceiling ν γ := by
  unfold asymptoticWorth ceiling
  have hsub : γ - (γ - 1) * 1 = 1 := by ring
  rw [hsub, div_one]
  have hγ_pos : 0 < γ := by linarith
  have hsq_pos : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ_pos
  have hb_ne : γ - 1 ≠ 0 := by linarith
  have h1_ne : 1 + Real.sqrt γ ≠ 0 := by linarith
  have hsq_eq : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt (le_of_lt hγ_pos)
  field_simp [hb_ne, h1_ne]
  rw [show ν * (Real.sqrt γ - 1) * (1 + Real.sqrt γ) = ν * (Real.sqrt γ ^ 2 - 1) by ring, hsq_eq]

/-- `R(ρ) > 0` for `ν > 0`, `γ > 1`, `ρ ∈ (0, 1]`. -/
lemma asymptoticWorth_pos {ν γ r : ℝ} (hν : 0 < ν) (hγ : 1 < γ)
    (hr0 : 0 < r) (hr1 : r ≤ 1) : 0 < asymptoticWorth ν γ r := by
  unfold asymptoticWorth
  have hden : 0 < γ - (γ - 1) * r := by nlinarith
  have hfrac : 1 < γ / (γ - (γ - 1) * r) := by
    rw [one_lt_div hden]
    nlinarith
  have hsqrt : 1 < Real.sqrt (γ / (γ - (γ - 1) * r)) :=
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (γ / (γ - (γ - 1) * r)) := Real.sqrt_lt_sqrt (by norm_num) hfrac
  exact mul_pos (div_pos hν (by linarith)) (by linarith)

/-- `R(ρ)` is strictly increasing on `ρ ∈ (0, 1]` (Proposition 4.2, `vi:prop:news`). -/
theorem asymptoticWorth_strictMonoOn {ν γ : ℝ} (hν : 0 < ν) (hγ : 1 < γ) :
    StrictMonoOn (asymptoticWorth ν γ) (Set.Ioc 0 1) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  unfold asymptoticWorth
  have hden1 : 0 < γ - (γ - 1) * r₁ := by nlinarith [hr₁.2]
  have hden2 : 0 < γ - (γ - 1) * r₂ := by nlinarith [hr₂.2]
  have hden_lt : γ - (γ - 1) * r₂ < γ - (γ - 1) * r₁ := by nlinarith
  have hfrac_lt : γ / (γ - (γ - 1) * r₁) < γ / (γ - (γ - 1) * r₂) :=
    div_lt_div_of_pos_left (by linarith) hden2 hden_lt
  have hsqrt_lt : Real.sqrt (γ / (γ - (γ - 1) * r₁)) <
      Real.sqrt (γ / (γ - (γ - 1) * r₂)) :=
    Real.sqrt_lt_sqrt (le_of_lt (div_pos (by linarith) hden1)) hfrac_lt
  exact mul_lt_mul_of_pos_left (by linarith) (div_pos hν (by linarith))

/-- For any variance share `ρ ∈ (0, 1]`, `R(ρ) ≤ ceiling ν γ`. -/
theorem asymptoticWorth_le_ceiling {ν γ r : ℝ} (hν : 0 < ν) (hγ : 1 < γ)
    (hr0 : 0 < r) (hr1 : r ≤ 1) : asymptoticWorth ν γ r ≤ ceiling ν γ := by
  rw [← ceiling_eq_asymptoticWorth_one hγ]
  have hmono := asymptoticWorth_strictMonoOn hν hγ
  exact hmono.monotoneOn ⟨hr0, hr1⟩ ⟨by norm_num, le_rfl⟩ hr1

/-- Strict version: any nonzero news (`ρ < 1`) lowers the asymptotic worth strictly. -/
theorem asymptoticWorth_lt_ceiling_of_news {ν γ r : ℝ} (hν : 0 < ν) (hγ : 1 < γ)
    (hr0 : 0 < r) (hr1 : r < 1) : asymptoticWorth ν γ r < ceiling ν γ := by
  rw [← ceiling_eq_asymptoticWorth_one hγ]
  exact asymptoticWorth_strictMonoOn hν hγ ⟨hr0, le_of_lt hr1⟩ ⟨by norm_num, le_rfl⟩ hr1

/-- Stationary variance of the gap process: `v_f = s² / (2ν)`. -/
def vf (ν s : ℝ) : ℝ := s ^ 2 / (2 * ν)

/-- Riccati quadratic coefficient `U = (ν / s²) * (Y - 1)` from eq. (`vi:eq:J`). -/
def Ucoeff (ν s Y : ℝ) : ℝ := ν / s ^ 2 * (Y - 1)

/-- `U = (Y - 1) / (2 * v_f)`. -/
lemma Ucoeff_eq_div_two_vf {ν s Y : ℝ} (hν : ν ≠ 0) (hs : s ≠ 0) :
    Ucoeff ν s Y = (Y - 1) / (2 * vf ν s) := by
  unfold Ucoeff vf
  have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
  field_simp [hν, hs2]

/-- Exact variance cancellation `U * v_f = (Y - 1) / 2` in eq. (`vi:eq:N`). -/
theorem Ucoeff_mul_vf {ν s Y : ℝ} (hν : ν ≠ 0) (hs : s ≠ 0) :
    Ucoeff ν s Y * vf ν s = (Y - 1) / 2 := by
  unfold Ucoeff vf
  have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
  field_simp [hν, hs2]

/-- The gap variance `v_f = s² / (2ν)` cancels out of the Gaussian initial-gap factor
    `(1 + U * v_f)^{-1/2} = ((1 + Y) / 2)^{-1/2}` (eq. `vi:eq:N`, Theorem 4.1(a)). -/
theorem vf_cancels_in_gaussian_factor {ν s Y : ℝ} (hν : ν ≠ 0) (hs : s ≠ 0) :
    1 / Real.sqrt (1 + Ucoeff ν s Y * vf ν s) = 1 / Real.sqrt ((1 + Y) / 2) := by
  rw [Ucoeff_mul_vf hν hs]
  congr 2
  ring

/-- Short-stay floor strictly below ceiling: `ν / (4 γ) < ν / (2 (1 + √γ))` for `γ > 1`. -/
theorem short_stay_bound_lt_ceiling {ν γ : ℝ} (hν : 0 < ν) (hγ : 1 < γ) :
    ν / (4 * γ) < ceiling ν γ := by
  unfold ceiling
  have hγ_pos : 0 < γ := by linarith
  have hsq : 1 < Real.sqrt γ := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) hγ
  have hsq_sq : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt (le_of_lt hγ_pos)
  have hden1 : 0 < 2 * (1 + Real.sqrt γ) := by linarith
  have hden2 : 0 < 4 * γ := by linarith
  have hden_lt : 2 * (1 + Real.sqrt γ) < 4 * γ := by nlinarith
  exact div_lt_div_of_pos_left hν hden1 hden_lt

/-- Ratio between the ceiling and the short-stay floor: `2 γ / (1 + √γ)`. -/
theorem short_stay_factor {ν γ : ℝ} (hν : ν ≠ 0) (hγ : 1 < γ) :
    ceiling ν γ / (ν / (4 * γ)) = 2 * γ / (1 + Real.sqrt γ) := by
  unfold ceiling
  have hγ_pos : 0 < γ := by linarith
  have hγ_ne : γ ≠ 0 := ne_of_gt hγ_pos
  have h1_ne : 1 + Real.sqrt γ ≠ 0 := by
    linarith [Real.sqrt_pos.mpr hγ_pos]
  field_simp [hν, hγ_ne, h1_ne]
  ring

/-- Theorem 4.1(c): an independent payout hazard `d ≥ 0` satisfies
    `exp(-d * H) * exp(-(γ - 1) * P * H) = exp(-(γ - 1) * (P + d / (γ - 1)) * H)`. -/
theorem payout_rate_exp_eq {γ d P H : ℝ} (hγ : 1 < γ) :
    Real.exp (-d * H) * Real.exp (-(γ - 1) * P * H) =
      Real.exp (-(γ - 1) * (P + d / (γ - 1)) * H) := by
  rw [← Real.exp_add]
  congr 1
  have hb : γ - 1 ≠ 0 := by linarith
  field_simp [hb]
  ring

/-- Theorem 4.1(c): if the standing bill satisfies `χ ≥ ceiling ν γ + d / (γ - 1)`
    and `P < ceiling ν γ`, then for every horizon `H > 0`,
    `exp((γ - 1) * χ * H) * (exp(-d * H) * exp(-(γ - 1) * P * H)) > 1`. -/
theorem payout_rate_add_bound {ν γ d P χ H : ℝ} (hγ : 1 < γ) (hH : 0 < H)
    (hP : P < ceiling ν γ) (hχ : ceiling ν γ + d / (γ - 1) ≤ χ) :
    1 < Real.exp ((γ - 1) * χ * H) *
      (Real.exp (-d * H) * Real.exp (-(γ - 1) * P * H)) := by
  rw [payout_rate_exp_eq hγ, ← Real.exp_add]
  have hb : 0 < γ - 1 := by linarith
  have hdiff : 0 < χ - (P + d / (γ - 1)) := by linarith
  have hpos : 0 < (γ - 1) * χ * H + -(γ - 1) * (P + d / (γ - 1)) * H := by
    have heq : (γ - 1) * χ * H + -(γ - 1) * (P + d / (γ - 1)) * H =
        (γ - 1) * (χ - (P + d / (γ - 1))) * H := by ring
    rw [heq]
    positivity
  exact Real.one_lt_exp_iff.mpr hpos

/-! ## 5. Finite-Stay Convexity, Always-On Bound, and Flattening -/

/-- Exact algebraic identity in the strict convexity proof for `N(H)` (`a1_waiting.tex`,
    normalized units `ν = 1`, `ρ = 1`, `1 - β = 1/γ`, `Y' = 1 - Y²/γ`). -/
lemma convexity_identity {γ Y : ℝ} (hγ : γ ≠ 0) :
    -2 * Y * (1 + Y) / γ - (1 - Y ^ 2 / γ) + (1 + Y) ^ 2 =
      (1 - 1 / γ) * (2 * Y + Y ^ 2) := by
  field_simp [hγ]
  ring

/-- Strict positivity of the numerator of `N''` for `γ > 1` and `Y > 0`. -/
lemma convexity_rhs_pos {γ Y : ℝ} (hγ : 1 < γ) (hY : 0 < Y) :
    0 < (1 - 1 / γ) * (2 * Y + Y ^ 2) := by
  have h1 : 0 < 1 - 1 / γ := by
    have : 1 / γ < 1 := by
      rw [div_lt_one (by linarith : 0 < γ)]
      linarith
    linarith
  have h2 : 0 < 2 * Y + Y ^ 2 := by positivity
  exact mul_pos h1 h2

/-- Normalized initial worth at `H → 0+`: `N'(0) / (γ - 1) = 1 / (4 γ)`. -/
lemma finite_stay_slope_zero {γ : ℝ} (hγ : 1 < γ) :
    ((1 / 4) * (1 - 1 / γ)) / (γ - 1) = 1 / (4 * γ) := by
  have hγ0 : γ ≠ 0 := by linarith
  have hb0 : γ - 1 ≠ 0 := by linarith
  field_simp [hγ0, hb0]

/-- Always-on strategy ODE identity (`a1_waiting.tex`, proof of Theorem 4.1(b)). -/
lemma always_on_worth_deriv_eq {β p : ℝ} (hp : 0 ≤ p) :
    let p' := β - 2 * (1 - β) * p - p ^ 2
    p / 2 + p' / (2 * (2 + p)) = (β + 2 * β * p) / (2 * (2 + p)) := by
  dsimp only
  have hden : 2 * (2 + p) ≠ 0 := by linarith
  field_simp [hden]
  ring

/-- Always-on strategy lower bound: `N₁'(t) ≥ β / 4` for `β > 0, p ≥ 0`. -/
theorem always_on_worth_deriv_ge {β p : ℝ} (hβ : 0 < β) (hp : 0 ≤ p) :
    β / 4 ≤ (β + 2 * β * p) / (2 * (2 + p)) := by
  have hden : 0 < 2 * (2 + p) := by linarith
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) hden]
  nlinarith

/-- Explicit closed-form solution to the Riccati ODE (`vi:eq:Y`):
    `Y' = ν * (1 - (1 - β) * Y²)`, `Y(0) = 1`, for `0 < β < 1`.
    With `a = √(1 - β)` and `c₀ = (1 + a) / (1 - a)`,
    `Y(t) = (1 / a) * (1 - 2 / (c₀ * exp(2 a ν t) + 1))`. -/
def riccatiY (ν β t : ℝ) : ℝ :=
  let a := Real.sqrt (1 - β)
  let c0 := (1 + a) / (1 - a)
  (1 / a) * (1 - 2 / (c0 * Real.exp (2 * a * ν * t) + 1))

/-- Exact closed-form of the integral term `(ν / 2) * ∫₀ᴴ (Y(t) - 1) dt` in eq. (`vi:eq:N`). -/
def riccatiIntTerm (ν β H : ℝ) : ℝ :=
  let a := Real.sqrt (1 - β)
  let c0 := (1 + a) / (1 - a)
  (-(ν * (1 + a) / (2 * a))) * H +
    (1 / (2 * a ^ 2)) * Real.log ((c0 * Real.exp (2 * a * ν * H) + 1) / (c0 + 1))

/-- Exact value function `N(H) = (1/2) * ln((1 + Y(H)) / 2) + (ν/2) * ∫₀ᴴ (Y(t) - 1) dt`
    from eq. (`vi:eq:N`), with no abstract placeholder. -/
def riccatiN (ν β H : ℝ) : ℝ :=
  (1 / 2) * Real.log ((1 + riccatiY ν β H) / 2) + riccatiIntTerm ν β H

lemma riccati_a_pos {β : ℝ} (hβ1 : β < 1) : 0 < Real.sqrt (1 - β) :=
  Real.sqrt_pos.mpr (by linarith)

lemma riccati_a_lt_one {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) : Real.sqrt (1 - β) < 1 := by
  calc Real.sqrt (1 - β) < Real.sqrt 1 := Real.sqrt_lt_sqrt (by linarith) (by linarith)
    _ = 1 := Real.sqrt_one

lemma riccati_c0_pos {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    0 < (1 + Real.sqrt (1 - β)) / (1 - Real.sqrt (1 - β)) := by
  have ha0 : 0 < Real.sqrt (1 - β) := riccati_a_pos hβ1
  have ha1 : Real.sqrt (1 - β) < 1 := riccati_a_lt_one hβ0 hβ1
  exact div_pos (by linarith) (by linarith)

/-- Initial condition: `riccatiY ν β 0 = 1`. -/
theorem riccatiY_zero {ν β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    riccatiY ν β 0 = 1 := by
  unfold riccatiY
  dsimp only
  have ha0 : Real.sqrt (1 - β) ≠ 0 := ne_of_gt (riccati_a_pos hβ1)
  have h1a : 1 - Real.sqrt (1 - β) ≠ 0 := by linarith [riccati_a_lt_one hβ0 hβ1]
  simp only [mul_zero, Real.exp_zero, mul_one]
  have hden : (1 + Real.sqrt (1 - β)) / (1 - Real.sqrt (1 - β)) + 1 ≠ 0 := by
    linarith [riccati_c0_pos hβ0 hβ1]
  field_simp [ha0, h1a, hden]
  ring

/-- Upper bound: `riccatiY ν β t < 1 / √(1 - β)` for all `t`. -/
theorem riccatiY_lt_asymp {ν β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (t : ℝ) :
    riccatiY ν β t < 1 / Real.sqrt (1 - β) := by
  unfold riccatiY
  dsimp only
  have ha0 : 0 < Real.sqrt (1 - β) := riccati_a_pos hβ1
  have hc0 : 0 < (1 + Real.sqrt (1 - β)) / (1 - Real.sqrt (1 - β)) := riccati_c0_pos hβ0 hβ1
  have hden : 0 < (1 + Real.sqrt (1 - β)) / (1 - Real.sqrt (1 - β)) *
      Real.exp (2 * Real.sqrt (1 - β) * ν * t) + 1 := by positivity
  have hfrac : 0 < 2 / ((1 + Real.sqrt (1 - β)) / (1 - Real.sqrt (1 - β)) *
      Real.exp (2 * Real.sqrt (1 - β) * ν * t) + 1) := div_pos (by norm_num) hden
  have hlt : 1 - 2 / ((1 + Real.sqrt (1 - β)) / (1 - Real.sqrt (1 - β)) *
      Real.exp (2 * Real.sqrt (1 - β) * ν * t) + 1) < 1 := by linarith
  calc (1 / Real.sqrt (1 - β)) * (1 - 2 / ((1 + Real.sqrt (1 - β)) / (1 - Real.sqrt (1 - β)) *
          Real.exp (2 * Real.sqrt (1 - β) * ν * t) + 1))
      < (1 / Real.sqrt (1 - β)) * 1 := mul_lt_mul_of_pos_left hlt (div_pos (by norm_num) ha0)
    _ = 1 / Real.sqrt (1 - β) := mul_one _

/-- Strict lower bound: `1 < riccatiY ν β t` for all `t > 0`. -/
theorem one_lt_riccatiY {ν β t : ℝ} (hν : 0 < ν) (hβ0 : 0 < β) (hβ1 : β < 1) (ht : 0 < t) :
    1 < riccatiY ν β t := by
  unfold riccatiY
  dsimp only
  have ha0 : 0 < Real.sqrt (1 - β) := riccati_a_pos hβ1
  have ha1 : Real.sqrt (1 - β) < 1 := riccati_a_lt_one hβ0 hβ1
  have hc0 : 0 < (1 + Real.sqrt (1 - β)) / (1 - Real.sqrt (1 - β)) := riccati_c0_pos hβ0 hβ1
  have hexp : 1 < Real.exp (2 * Real.sqrt (1 - β) * ν * t) :=
    Real.one_lt_exp_iff.mpr (by positivity)
  have hden0 : 0 < (1 + Real.sqrt (1 - β)) / (1 - Real.sqrt (1 - β)) + 1 := by linarith
  have hden_lt : (1 + Real.sqrt (1 - β)) / (1 - Real.sqrt (1 - β)) + 1 <
      (1 + Real.sqrt (1 - β)) / (1 - Real.sqrt (1 - β)) *
        Real.exp (2 * Real.sqrt (1 - β) * ν * t) + 1 := by nlinarith
  have hfrac_lt : 2 / ((1 + Real.sqrt (1 - β)) / (1 - Real.sqrt (1 - β)) *
        Real.exp (2 * Real.sqrt (1 - β) * ν * t) + 1) <
      2 / ((1 + Real.sqrt (1 - β)) / (1 - Real.sqrt (1 - β)) + 1) :=
    div_lt_div_of_pos_left (by norm_num) hden0 hden_lt
  have hfrac0 : 2 / ((1 + Real.sqrt (1 - β)) / (1 - Real.sqrt (1 - β)) + 1) =
      1 - Real.sqrt (1 - β) := by
    have h1a : 1 - Real.sqrt (1 - β) ≠ 0 := by linarith
    have hden0' : (1 + Real.sqrt (1 - β)) / (1 - Real.sqrt (1 - β)) + 1 ≠ 0 := ne_of_gt hden0
    field_simp [h1a, hden0']
    ring
  rw [hfrac0] at hfrac_lt
  have hmul : (1 / Real.sqrt (1 - β)) * Real.sqrt (1 - β) <
      (1 / Real.sqrt (1 - β)) * (1 - 2 / ((1 + Real.sqrt (1 - β)) / (1 - Real.sqrt (1 - β)) *
        Real.exp (2 * Real.sqrt (1 - β) * ν * t) + 1)) :=
    mul_lt_mul_of_pos_left (by linarith) (div_pos (by norm_num) ha0)
  have hcancel : (1 / Real.sqrt (1 - β)) * Real.sqrt (1 - β) = 1 := by
    field_simp [ne_of_gt ha0]
  linarith

/-- Non-strict lower bound: `1 ≤ riccatiY ν β t` for all `t ≥ 0`. -/
theorem one_le_riccatiY {ν β t : ℝ} (hν : 0 < ν) (hβ0 : 0 < β) (hβ1 : β < 1) (ht : 0 ≤ t) :
    1 ≤ riccatiY ν β t := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · exact le_of_eq (riccatiY_zero hβ0 hβ1).symm
  · exact le_of_lt (one_lt_riccatiY hν hβ0 hβ1 hpos)

/-- Exact derivative of `riccatiY`: it satisfies the Riccati ODE (`vi:eq:Y`)
    `Y'(t) = ν * (1 - (1 - β) * Y(t)²)` everywhere. -/
theorem hasDerivAt_riccatiY {ν β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (t : ℝ) :
    HasDerivAt (riccatiY ν β) (ν * (1 - (1 - β) * (riccatiY ν β t) ^ 2)) t := by
  unfold riccatiY
  dsimp only
  set a := Real.sqrt (1 - β)
  set c0 := (1 + a) / (1 - a)
  set E := Real.exp (2 * a * ν * t)
  have ha0 : 0 < a := riccati_a_pos hβ1
  have ha_sq : a ^ 2 = 1 - β := Real.sq_sqrt (by linarith)
  have hc0 : 0 < c0 := riccati_c0_pos hβ0 hβ1
  have hE_pos : 0 < E := Real.exp_pos _
  have hden_ne : c0 * E + 1 ≠ 0 := by positivity
  have h_lin : HasDerivAt (fun x : ℝ => 2 * a * ν * x) (2 * a * ν) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * a * ν)
  have h_exp : HasDerivAt (fun x : ℝ => Real.exp (2 * a * ν * x)) (E * (2 * a * ν)) t :=
    h_lin.exp
  have h_den : HasDerivAt (fun x : ℝ => c0 * Real.exp (2 * a * ν * x) + 1)
      (c0 * (E * (2 * a * ν))) t := by
    simpa using (h_exp.const_mul c0).add_const 1
  have h_div : HasDerivAt (fun x : ℝ => 2 / (c0 * Real.exp (2 * a * ν * x) + 1))
      (-(2 * (c0 * (E * (2 * a * ν)))) / (c0 * E + 1) ^ 2) t := by
    convert (h_den.inv hden_ne).const_mul 2 using 1
    · ext x; simp [div_eq_mul_inv]
    · ring
  have h_inner : HasDerivAt (fun x : ℝ => 1 - 2 / (c0 * Real.exp (2 * a * ν * x) + 1))
      (0 - (-(2 * (c0 * (E * (2 * a * ν)))) / (c0 * E + 1) ^ 2)) t :=
    (hasDerivAt_const t (1 : ℝ)).sub h_div
  have h_full := h_inner.const_mul (1 / a)
  convert h_full using 1
  have ha_ne : a ≠ 0 := ne_of_gt ha0
  rw [← ha_sq]
  field_simp [ha_ne, hden_ne]
  ring

/-- Strictly positive derivative `Y'(t) > 0` for `ν > 0`, `0 < β < 1`, and `t ≥ 0`. -/
theorem riccatiY_deriv_pos {ν β t : ℝ} (hν : 0 < ν) (hβ0 : 0 < β) (hβ1 : β < 1) (ht : 0 ≤ t) :
    0 < ν * (1 - (1 - β) * (riccatiY ν β t) ^ 2) := by
  have hY_pos : 0 < riccatiY ν β t := by linarith [one_le_riccatiY hν hβ0 hβ1 ht]
  exact mul_pos hν ((riccati_rhs_pos_iff hβ1 hY_pos).mpr (riccatiY_lt_asymp hβ0 hβ1 t))

/-- Initial value of `riccatiIntTerm`: `0`. -/
lemma riccatiIntTerm_zero {ν β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    riccatiIntTerm ν β 0 = 0 := by
  unfold riccatiIntTerm
  dsimp only
  have hc0 : 0 < (1 + Real.sqrt (1 - β)) / (1 - Real.sqrt (1 - β)) := riccati_c0_pos hβ0 hβ1
  simp only [mul_zero, Real.exp_zero, mul_one, div_self (by linarith :
    (1 + Real.sqrt (1 - β)) / (1 - Real.sqrt (1 - β)) + 1 ≠ 0), Real.log_one, zero_add]

/-- Initial value of `riccatiN`: `0`. -/
theorem riccatiN_zero {ν β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    riccatiN ν β 0 = 0 := by
  unfold riccatiN
  rw [riccatiY_zero hβ0 hβ1, riccatiIntTerm_zero hβ0 hβ1]
  norm_num

/-- Exact derivative of the integral term: `(ν / 2) * (Y(t) - 1)`. -/
theorem hasDerivAt_riccatiIntTerm {ν β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (t : ℝ) :
    HasDerivAt (riccatiIntTerm ν β) ((ν / 2) * (riccatiY ν β t - 1)) t := by
  unfold riccatiIntTerm riccatiY
  dsimp only
  set a := Real.sqrt (1 - β)
  set c0 := (1 + a) / (1 - a)
  set E := Real.exp (2 * a * ν * t)
  have ha0 : 0 < a := riccati_a_pos hβ1
  have hc0 : 0 < c0 := riccati_c0_pos hβ0 hβ1
  have hE_pos : 0 < E := Real.exp_pos _
  have hden_ne : c0 * E + 1 ≠ 0 := by positivity
  have hc1_ne : c0 + 1 ≠ 0 := by positivity
  have h_lin : HasDerivAt (fun x : ℝ => 2 * a * ν * x) (2 * a * ν) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * a * ν)
  have h_exp : HasDerivAt (fun x : ℝ => Real.exp (2 * a * ν * x)) (E * (2 * a * ν)) t :=
    h_lin.exp
  have h_num : HasDerivAt (fun x : ℝ => (c0 * Real.exp (2 * a * ν * x) + 1) / (c0 + 1))
      ((c0 * (E * (2 * a * ν))) / (c0 + 1)) t := by
    simpa using ((h_exp.const_mul c0).add_const 1).div_const (c0 + 1)
  have h_log : HasDerivAt (fun x : ℝ => Real.log ((c0 * Real.exp (2 * a * ν * x) + 1) / (c0 + 1)))
      (((c0 * (E * (2 * a * ν))) / (c0 + 1)) / ((c0 * E + 1) / (c0 + 1))) t :=
    h_num.log (ne_of_gt (div_pos (by positivity) (by positivity)))
  have h_t1 : HasDerivAt (fun x : ℝ => -(ν * (1 + a) / (2 * a)) * x)
      (-(ν * (1 + a) / (2 * a))) t := by
    simpa using (hasDerivAt_id t).const_mul (-(ν * (1 + a) / (2 * a)))
  have h_full := h_t1.add (h_log.const_mul (1 / (2 * a ^ 2)))
  convert h_full using 1
  have ha_ne : a ≠ 0 := ne_of_gt ha0
  field_simp [ha_ne, hden_ne, hc1_ne]
  ring

/-- Exact derivative of `riccatiN(t)`:
    `N'(t) = (ν / 2) * (β * Y(t)² / (1 + Y(t)))`. -/
theorem hasDerivAt_riccatiN {ν β t : ℝ} (hν : 0 < ν) (hβ0 : 0 < β) (hβ1 : β < 1) (ht : 0 ≤ t) :
    HasDerivAt (riccatiN ν β)
      ((ν / 2) * (β * (riccatiY ν β t) ^ 2 / (1 + riccatiY ν β t))) t := by
  unfold riccatiN
  have hY1 : 1 ≤ riccatiY ν β t := one_le_riccatiY hν hβ0 hβ1 ht
  have h1Y : 0 < 1 + riccatiY ν β t := by linarith
  have hY := hasDerivAt_riccatiY (ν := ν) (β := β) hβ0 hβ1 t
  have h_log_arg : HasDerivAt (fun x => (1 + riccatiY ν β x) / 2)
      ((ν * (1 - (1 - β) * (riccatiY ν β t) ^ 2)) / 2) t := by
    simpa using (hY.const_add 1).div_const 2
  have h_log : HasDerivAt (fun x => (1 / 2) * Real.log ((1 + riccatiY ν β x) / 2))
      ((1 / 2) * (((ν * (1 - (1 - β) * (riccatiY ν β t) ^ 2)) / 2) /
        ((1 + riccatiY ν β t) / 2))) t :=
    (h_log_arg.log (ne_of_gt (by linarith))).const_mul (1 / 2)
  have h_int := hasDerivAt_riccatiIntTerm (ν := ν) (β := β) hβ0 hβ1 t
  have h_full := h_log.add h_int
  convert h_full using 1
  have h1Y_ne : 1 + riccatiY ν β t ≠ 0 := ne_of_gt h1Y
  field_simp [h1Y_ne]
  ring

/-- Key identity connecting `(ν / 2) * (1 / √(1 - β) - 1)` to `(γ - 1) * R(ρ)`. -/
lemma asymp_rate_eq_b_mul_R {ν γ r : ℝ} (hγ : 1 < γ) (hr1 : r ≤ 1) :
    (ν / 2) * (1 / Real.sqrt (1 - betaCRRA γ r) - 1) = (γ - 1) * asymptoticWorth ν γ r := by
  unfold asymptoticWorth betaCRRA
  have hγ0 : 0 < γ := by linarith
  have hb0 : γ - 1 ≠ 0 := by linarith
  have hden : 0 < γ - (γ - 1) * r := by nlinarith
  have h1b : 1 - (γ - 1) * r / γ = (γ - (γ - 1) * r) / γ := by
    field_simp [ne_of_gt hγ0]
  rw [h1b, Real.sqrt_div (le_of_lt hden), one_div_div,
    ← Real.sqrt_div (le_of_lt hγ0)]
  field_simp [hb0]

/-- Pointwise strict bounds on `N'(t)` for every `t > 0`:
    `ν * β / 4 < N'(t) < (ν / 2) * (1 / √(1 - β) - 1)`. -/
theorem riccatiN_deriv_bounds {ν β t : ℝ} (hν : 0 < ν) (hβ0 : 0 < β) (hβ1 : β < 1) (ht : 0 < t) :
    ν * β / 4 < (ν / 2) * (β * (riccatiY ν β t) ^ 2 / (1 + riccatiY ν β t)) ∧
      (ν / 2) * (β * (riccatiY ν β t) ^ 2 / (1 + riccatiY ν β t)) <
        (ν / 2) * (1 / Real.sqrt (1 - β) - 1) := by
  set Y := riccatiY ν β t
  set a := Real.sqrt (1 - β)
  have hY_gt : 1 < Y := one_lt_riccatiY hν hβ0 hβ1 ht
  have hY_lt : Y < 1 / a := riccatiY_lt_asymp hβ0 hβ1 t
  have ha0 : 0 < a := riccati_a_pos hβ1
  have ha1 : a < 1 := riccati_a_lt_one hβ0 hβ1
  have ha_sq : a ^ 2 = 1 - β := Real.sq_sqrt (by linarith)
  have h1Y : 0 < 1 + Y := by linarith
  have hν2 : 0 < ν / 2 := by linarith
  constructor
  · have hstep : (1 : ℝ) / 2 < Y ^ 2 / (1 + Y) := by
      rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) h1Y]
      nlinarith
    have hmul := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hstep hβ0) hν2
    convert hmul using 1 <;> ring
  · have haY : a * Y < 1 := by
      rw [← lt_div_iff₀' ha0]
      exact hY_lt
    have hdiff_pos : 0 < 1 / a - 1 - β * Y ^ 2 / (1 + Y) := by
      have hβ_eq : β = 1 - a ^ 2 := by linarith [ha_sq]
      rw [hβ_eq]
      have hfactor : 1 / a - 1 - (1 - a ^ 2) * Y ^ 2 / (1 + Y) =
          (1 - a) * (1 - a * Y) * (1 + (1 + a) * Y) / (a * (1 + Y)) := by
        field_simp [ne_of_gt ha0, ne_of_gt h1Y]
        ring
      rw [hfactor]
      positivity
    have hmul := mul_lt_mul_of_pos_left hdiff_pos hν2
    linarith

/-- Unconditional finite-stay worth bounds directly from the explicit Riccati
    solution `riccatiY` and exact value function `riccatiN` (`vi:eq:N`), proved
    via the Mean Value Theorem (`exists_deriv_eq_slope`) with zero smuggled bounds:
    `ν * ρ / (4 * γ) < N(H) / ((γ - 1) * H) < R(ρ) ≤ ceiling ν γ`. -/
theorem worth_strict_bounds {ν γ r H : ℝ}
    (hν : 0 < ν) (hγ : 1 < γ) (hr0 : 0 < r) (hr1 : r ≤ 1) (hH : 0 < H) :
    let β := betaCRRA γ r
    ν * r / (4 * γ) < riccatiN ν β H / ((γ - 1) * H) ∧
      riccatiN ν β H / ((γ - 1) * H) < asymptoticWorth ν γ r ∧
      asymptoticWorth ν γ r ≤ ceiling ν γ := by
  dsimp only
  set β := betaCRRA γ r
  have hβ0 : 0 < β := betaCRRA_pos hγ hr0
  have hβ1 : β < 1 := betaCRRA_lt_one hγ hr1
  have hcont : ContinuousOn (riccatiN ν β) (Set.Icc 0 H) := by
    intro t ht
    exact (hasDerivAt_riccatiN hν hβ0 hβ1 ht.1).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (riccatiN ν β) (Set.Ioo 0 H) := by
    intro t ht
    exact (hasDerivAt_riccatiN hν hβ0 hβ1 (le_of_lt ht.1)).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (riccatiN ν β) hH hcont hdiff
  have hderiv_c : deriv (riccatiN ν β) c =
      (ν / 2) * (β * (riccatiY ν β c) ^ 2 / (1 + riccatiY ν β c)) :=
    (hasDerivAt_riccatiN hν hβ0 hβ1 (le_of_lt hc.1)).deriv
  rw [hderiv_c, riccatiN_zero hβ0 hβ1, sub_zero, sub_zero] at hslope
  have ⟨hlow, hhigh⟩ := riccatiN_deriv_bounds hν hβ0 hβ1 hc.1
  rw [hslope] at hlow hhigh
  have hb : 0 < γ - 1 := by linarith
  have heq : riccatiN ν β H / ((γ - 1) * H) = (riccatiN ν β H / H) / (γ - 1) := by
    field_simp [ne_of_gt hb, ne_of_gt hH]
  refine ⟨?_, ?_, asymptoticWorth_le_ceiling hν hγ hr0 hr1⟩
  · rw [heq]
    have h1 := div_lt_div_of_pos_right hlow hb
    have hsimp : (ν * β / 4) / (γ - 1) = ν * r / (4 * γ) := by
      simp only [β, betaCRRA]
      have hγ0 : γ ≠ 0 := by linarith
      field_simp [ne_of_gt hb, hγ0]
    rwa [hsimp] at h1
  · rw [heq]
    have h1 := div_lt_div_of_pos_right hhigh hb
    rw [asymp_rate_eq_b_mul_R hγ hr1] at h1
    have hsimp : (γ - 1) * asymptoticWorth ν γ r / (γ - 1) = asymptoticWorth ν γ r := by
      field_simp [ne_of_gt hb]
    rwa [hsimp] at h1

/-- Non-profitability at the ceiling (Theorem 4.1(a), known-stay deterministic step):
    for any standing bill `χ ≥ ceiling ν γ`, variance share `ρ ∈ (0, 1]`, and finite
    stay `H > 0`, `exp((γ - 1) * (χ - P(H)) * H) > 1` (i.e. expected utility loss
    strictly exceeds staying out). -/
theorem ceiling_unprofitable {ν γ r χ H : ℝ}
    (hν : 0 < ν) (hγ : 1 < γ) (hr0 : 0 < r) (hr1 : r ≤ 1) (hH : 0 < H)
    (hχ : ceiling ν γ ≤ χ) :
    1 < Real.exp ((γ - 1) * (χ - riccatiN ν (betaCRRA γ r) H / ((γ - 1) * H)) * H) := by
  have ⟨_, hltR, hRle⟩ := worth_strict_bounds hν hγ hr0 hr1 hH
  have hb : 0 < γ - 1 := by linarith
  have hdiff : 0 < χ - riccatiN ν (betaCRRA γ r) H / ((γ - 1) * H) := by linarith
  exact Real.one_lt_exp_iff.mpr (by positivity)

/-- Quadratic coefficient `c(k)` in Lemma A.2 (`vi:lem:flat`) is strictly negative
    for all `0 ≤ k < k_∞` where `s² k_∞ / 2 = (ν / 2) * (1 / √(1 - β) - 1)`. -/
theorem flat_c_neg {ν s β k : ℝ}
    (hν : 0 < ν) (hs : 0 < s) (hβ1 : β < 1)
    (hk0 : 0 ≤ k)
    (hk_lt : s ^ 2 * k / 2 < (ν / 2) * (1 / Real.sqrt (1 - β) - 1)) :
    -(ν ^ 2 / (2 * s ^ 2)) * (1 - (1 - β) * (1 + s ^ 2 * k / ν) ^ 2) < 0 := by
  have hY_pos : 0 < 1 + s ^ 2 * k / ν := by positivity
  have hY_lt : 1 + s ^ 2 * k / ν < 1 / Real.sqrt (1 - β) := by
    have hmul : s ^ 2 * k < ν * (1 / Real.sqrt (1 - β) - 1) := by linarith
    have hdiv : s ^ 2 * k / ν < 1 / Real.sqrt (1 - β) - 1 := by
      rw [div_lt_iff₀ hν]
      linarith
    linarith
  have hbr : 0 < 1 - (1 - β) * (1 + s ^ 2 * k / ν) ^ 2 :=
    (riccati_rhs_pos_iff hβ1 hY_pos).mpr hY_lt
  have hpref : 0 < ν ^ 2 / (2 * s ^ 2) := by positivity
  linarith [mul_pos hpref hbr]

/-! ## 6. Concrete Non-Vacuous Witnesses -/

/-- Exact value of the ceiling for the worked example `ν = 1/5`, `γ = 3`. -/
theorem witness_ceiling_value :
    ceiling (1 / 5 : ℝ) 3 = 1 / (10 * (1 + Real.sqrt 3)) := by
  unfold ceiling
  have h1 : 1 + Real.sqrt 3 ≠ 0 := by
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
  field_simp [h1]
  ring

/-- For `ν = 1/5` and `γ = 3`, the ceiling is strictly below `4%` (`4/100`). -/
theorem witness_ceiling_lt :
    ceiling (1 / 5 : ℝ) 3 < 4 / 100 := by
  rw [witness_ceiling_value]
  have hsq3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hden_pos : 0 < 10 * (1 + Real.sqrt 3) := by linarith
  rw [div_lt_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 100)]
  have hsq3_gt : (3 / 2 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    norm_num
  linarith

/-- For `ν = 1/5` and `γ = 3`, the ceiling is strictly above `3%` (`3/100`). -/
theorem witness_ceiling_gt :
    3 / 100 < ceiling (1 / 5 : ℝ) 3 := by
  rw [witness_ceiling_value]
  have hsq3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hden_pos : 0 < 10 * (1 + Real.sqrt 3) := by linarith
  rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 100) hden_pos]
  have hsq3_lt : Real.sqrt 3 < 7 / 3 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 7 / 3)]
    norm_num
  linarith

/-- Witness comparing `ρ = 1` (no news, `3.66%`) vs `ρ = 0.366` (single share, `< 1%`). -/
theorem witness_news_drops_below_one_pct :
    asymptoticWorth (1 / 5 : ℝ) 3 (366 / 1000 : ℝ) < 1 / 100 ∧
      asymptoticWorth (1 / 5 : ℝ) 3 (366 / 1000 : ℝ) < asymptoticWorth (1 / 5 : ℝ) 3 1 := by
  constructor
  · unfold asymptoticWorth
    have hfrac : (3 : ℝ) / (3 - (3 - 1) * (366 / 1000)) = 250 / 189 := by norm_num
    rw [hfrac]
    have hsqrt_lt : Real.sqrt (250 / 189 : ℝ) < 6 / 5 := by
      rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 6 / 5)]
      norm_num
    linarith
  · exact asymptoticWorth_strictMonoOn (by norm_num) (by norm_num)
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)

/-- Witness comparing `ρ = 1` (no news, `3.66%`) vs exact single-share
    `ρ = s²/(s² + w²) = 72/197 ≈ 0.36548` (`ν = 1/5`, `√v_f = 3/10`, `w = 1/4`). -/
theorem witness_news_exact_single_share :
    let s := Real.sqrt (9 / 250 : ℝ)
    let w : ℝ := 1 / 4
    0 < s ∧ rho s w = 72 / 197 ∧
      365 / 1000 < rho s w ∧ rho s w < 366 / 1000 ∧
      asymptoticWorth (1 / 5 : ℝ) 3 (rho s w) < 1 / 100 ∧
      asymptoticWorth (1 / 5 : ℝ) 3 (rho s w) < asymptoticWorth (1 / 5 : ℝ) 3 1 := by
  dsimp only
  have hs_pos : 0 < Real.sqrt (9 / 250 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hrho : rho (Real.sqrt (9 / 250 : ℝ)) (1 / 4 : ℝ) = 72 / 197 := by
    unfold rho sigma2
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 9 / 250)]
    norm_num
  refine ⟨hs_pos, hrho, ?_, ?_, ?_, ?_⟩
  · rw [hrho]; norm_num
  · rw [hrho]; norm_num
  · rw [hrho]
    unfold asymptoticWorth
    have hfrac : (3 : ℝ) / (3 - (3 - 1) * (72 / 197)) = 197 / 149 := by norm_num
    rw [hfrac]
    have hsqrt_lt : Real.sqrt (197 / 149 : ℝ) < 6 / 5 := by
      rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 6 / 5)]
      norm_num
    linarith
  · rw [hrho]
    exact asymptoticWorth_strictMonoOn (by norm_num) (by norm_num)
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)

/-- Witness for short-stay floor vs ceiling at `ν = 1/5`, `γ = 3`. -/
theorem witness_short_stay_vs_ceiling :
    (1 / 5 : ℝ) / (4 * 3) < ceiling (1 / 5 : ℝ) 3 ∧ ceiling (1 / 5 : ℝ) 3 < 4 / 100 :=
  ⟨short_stay_bound_lt_ceiling (by norm_num) (by norm_num), witness_ceiling_lt⟩

/-- Witness for Theorem 4.1(c): a `2%/yr` payout hazard adds at most `1%/yr` at `γ = 3`. -/
theorem witness_payout_rate :
    ceiling (1 / 5 : ℝ) 3 + (1 / 50 : ℝ) / (3 - 1) < 5 / 100 := by
  linarith [witness_ceiling_lt]

/-! ## 7. Axiom Audit -/

#print axioms crra_drift_completing_square
#print axioms crra_drift_ge_operatorL
#print axioms cara_drift_completing_square
#print axioms pde_match_e2
#print axioms ceiling_eq_asymptoticWorth_one
#print axioms asymptoticWorth_strictMonoOn
#print axioms asymptoticWorth_le_ceiling
#print axioms asymptoticWorth_lt_ceiling_of_news
#print axioms Ucoeff_eq_div_two_vf
#print axioms Ucoeff_mul_vf
#print axioms vf_cancels_in_gaussian_factor
#print axioms short_stay_bound_lt_ceiling
#print axioms short_stay_factor
#print axioms payout_rate_exp_eq
#print axioms payout_rate_add_bound
#print axioms always_on_worth_deriv_ge
#print axioms riccatiY_zero
#print axioms riccatiY_lt_asymp
#print axioms one_lt_riccatiY
#print axioms hasDerivAt_riccatiY
#print axioms riccatiY_deriv_pos
#print axioms riccatiN_zero
#print axioms hasDerivAt_riccatiIntTerm
#print axioms hasDerivAt_riccatiN
#print axioms riccatiN_deriv_bounds
#print axioms worth_strict_bounds
#print axioms ceiling_unprofitable
#print axioms flat_c_neg
#print axioms witness_ceiling_value
#print axioms witness_ceiling_lt
#print axioms witness_ceiling_gt
#print axioms witness_news_drops_below_one_pct
#print axioms witness_news_exact_single_share
#print axioms witness_short_stay_vs_ceiling
#print axioms witness_payout_rate

end Result6
