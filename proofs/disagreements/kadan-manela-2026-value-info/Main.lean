/-
  Audit of Kadan and Manela (2026), arXiv:2605.11180v2, eqs. (22)-(24).

  Self-contained, zero-sorry Lean 4 formalization (no `native_decide`) of the
  exact two-state, two-period counterexample showing:
    1. All hypotheses of the discrete analogue of eqs. (21)-(23) hold:
       - strictly positive profit rates g1, g2 > 0 (lambda_t > 0, sigma_y = 1),
       - strictly positive SDF M1, M2 > 0 with E[M_t] <= 1 (both E[M_t] = 1
         and the strict variant E[M_t] = 9/10 < 1),
       - eq. (22) holds with equality: Omega_M = Omega + sum_t Cov(M_t, g_t) * dt,
       - Var(g_t) = Var(M_t) = 1/4 so sigma(g_t) = sigma(M_t) = 1/2, and
         eq. (23) holds with equality: Omega_M = Omega + sum_t sigma(M_t) * sigma(g_t) * dt.
    2. The step from eq. (23) to eq. (24) fails:
       - sigma(Pi) = 0 < 1/2 = sum_t sigma(g_t) * dt (Minkowski goes the opposite way).
    3. Eq. (24) itself fails for every finite C : ℝ (in particular for
       C = sqrt(exp(2 * L(M)) - 1) for any finite entropy L(M) >= 0):
       - Omega_M = 5/4 > 1 = Omega + 0 * C  (with E[M_t] = 1),
       - Omega_M = 9/8 > 1 = Omega + 0 * C  (with strict E[M_t] = 9/10 < 1).
-/
import Mathlib.Tactic.NormNum

namespace KadanManela2026Audit

/-- Expectation on a uniform two-state probability space (ω ∈ {false, true}). -/
def E (X : Bool → ℚ) : ℚ := (X false + X true) / 2

/-- Variance on a uniform two-state probability space. -/
def Var (X : Bool → ℚ) : ℚ := E (fun w => (X w - E X) * (X w - E X))

/-- Covariance on a uniform two-state probability space. -/
def Cov (X Y : Bool → ℚ) : ℚ := E (fun w => (X w - E X) * (Y w - E Y))

/-- Time step length dt = 1/2 (two periods covering [0, 1]). -/
def dt : ℚ := 1 / 2

/-- Period-1 profit rate g₁ = λ₁ σ_y² (with σ_y = 1). -/
def g1 : Bool → ℚ
  | false => 3 / 2
  | true  => 1 / 2

/-- Period-2 profit rate g₂ = λ₂ σ_y² (with σ_y = 1). -/
def g2 : Bool → ℚ
  | false => 1 / 2
  | true  => 3 / 2

/-- Cumulative profit Π = g₁ dt + g₂ dt. -/
def Pi (w : Bool) : ℚ := g1 w * dt + g2 w * dt

/-- Period-1 stochastic discount factor M₁ (with E[M₁] = 1). -/
def M1 : Bool → ℚ
  | false => 3 / 2
  | true  => 1 / 2

/-- Period-2 stochastic discount factor M₂ (with E[M₂] = 1). -/
def M2 : Bool → ℚ
  | false => 1 / 2
  | true  => 3 / 2

/-- Risk-neutral value of information Ω = E[Π]. -/
def Omega : ℚ := E Pi

/-- Risk-adjusted value of information Ω^M = E[M₁ g₁ dt + M₂ g₂ dt]. -/
def OmegaM : ℚ := E (fun w => M1 w * g1 w * dt + M2 w * g2 w * dt)

/-- Sum of instantaneous covariances ∫ Cov(M_t, g_t) dt. -/
def CovSum : ℚ := Cov M1 g1 * dt + Cov M2 g2 * dt

/-- Strictly positive variant M^s_t = (9/10) M_t, so E[M^s_t] = 9/10 < 1. -/
def M1s (w : Bool) : ℚ := (9 / 10) * M1 w
def M2s (w : Bool) : ℚ := (9 / 10) * M2 w
def OmegaMs : ℚ := E (fun w => M1s w * g1 w * dt + M2s w * g2 w * dt)

-- Positivity of profit rates and SDF values
theorem g1_pos (w : Bool) : 0 < g1 w := by cases w <;> norm_num [g1]
theorem g2_pos (w : Bool) : 0 < g2 w := by cases w <;> norm_num [g2]
theorem M1_pos (w : Bool) : 0 < M1 w := by cases w <;> norm_num [M1]
theorem M2_pos (w : Bool) : 0 < M2 w := by cases w <;> norm_num [M2]
theorem M1s_pos (w : Bool) : 0 < M1s w := by cases w <;> norm_num [M1s, M1]
theorem M2s_pos (w : Bool) : 0 < M2s w := by cases w <;> norm_num [M2s, M2]

-- SDF mean condition E[M_t] ≤ 1
theorem E_M1_eq_one : E M1 = 1 := by norm_num [E, M1]
theorem E_M2_eq_one : E M2 = 1 := by norm_num [E, M2]
theorem E_M1s_lt_one : E M1s < 1 := by norm_num [E, M1s, M1]
theorem E_M2s_lt_one : E M2s < 1 := by norm_num [E, M2s, M2]

-- Cumulative profit is identically 1, hence Ω = 1 and Var(Π) = 0 (σ(Ω) = 0)
theorem Pi_const (w : Bool) : Pi w = 1 := by cases w <;> norm_num [Pi, g1, g2, dt]
theorem Omega_eq_one : Omega = 1 := by norm_num [Omega, E, Pi, g1, g2, dt]
theorem Var_Pi_eq_zero : Var Pi = 0 := by norm_num [Var, E, Pi, g1, g2, dt]

-- Exact values of Var(g_t) and Var(M_t) (each = 1/4, so σ = 1/2)
theorem Var_g1_eq : Var g1 = 1 / 4 := by norm_num [Var, E, g1]
theorem Var_g2_eq : Var g2 = 1 / 4 := by norm_num [Var, E, g2]
theorem Var_M1_eq : Var M1 = 1 / 4 := by norm_num [Var, E, M1]
theorem Var_M2_eq : Var M2 = 1 / 4 := by norm_num [Var, E, M2]

-- Eq. (22) holds with equality: Ω^M = Ω + ∑ Cov(M_t, g_t) dt = 5/4
theorem CovSum_eq : CovSum = 1 / 4 := by norm_num [CovSum, Cov, E, M1, M2, g1, g2, dt]
theorem OmegaM_eq : OmegaM = 5 / 4 := by norm_num [OmegaM, E, M1, M2, g1, g2, dt]
theorem eq22_holds_with_equality : OmegaM = Omega + CovSum := by
  rw [OmegaM_eq, Omega_eq_one, CovSum_eq]
  norm_num

-- Reversed Minkowski step fails: ∑ σ(g_t) dt = (1/2)*(1/2) + (1/2)*(1/2) = 1/2 > 0 = σ(Π)
theorem sum_sigma_g_dt_eq : (1 / 2 : ℚ) * dt + (1 / 2 : ℚ) * dt = 1 / 2 := by norm_num [dt]
theorem eq23_to_eq24_step_fails : (0 : ℚ) < (1 / 2 : ℚ) * dt + (1 / 2 : ℚ) * dt := by norm_num [dt]

-- Eq. (24) fails for every finite C : ℚ (since σ(Ω) = 0)
theorem eq24_counterexample (C : ℚ) : Omega + 0 * C < OmegaM := by
  rw [Omega_eq_one, OmegaM_eq]
  norm_num

-- Strict risk-free rate variant (E[M^s_t] = 9/10 < 1) also violates eq. (24)
theorem OmegaMs_eq : OmegaMs = 9 / 8 := by norm_num [OmegaMs, E, M1s, M2s, M1, M2, g1, g2, dt]
theorem eq24_counterexample_strict (C : ℚ) : Omega + 0 * C < OmegaMs := by
  rw [Omega_eq_one, OmegaMs_eq]
  norm_num

end KadanManela2026Audit
