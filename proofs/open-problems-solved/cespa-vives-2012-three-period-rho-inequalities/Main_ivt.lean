import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Formal Refutation of Cespa & Vives (REStud 2012, Section 5, N = 3)

Source: Giovanni Cespa and Xavier Vives,
"Dynamic Trading and Asset Prices: Keynes vs. Hayek",
*Review of Economic Studies* 79(2) (2012), pp. 539–580 (DOI `10.1093/restud/rdr040`).

## Main Theorems (zero `sorry`, zero `admit`, zero `native_decide`, standard axioms only)

At the exact rational parameter vector
`(τ_v, τ_u, τ¹, τ², τ³, τ_δ, γ, β) = (1/10, 2, 1/10, 0, 0, 10, 3, 9/10)`,
which lies strictly inside **Footnote 23's exact simulation box**
(`τ² = τ³ = 0`, `β ∈ (0, 1)`, `τ_δ⁻¹ = 1/10 > 0`):

1. **`refutes_restud2012_rho1_ge_rho2_fn23`:**
   There exists an exact positive 3-period linear rational expectations equilibrium
   `(a₁, a₂, a₃)` (all three fixed-point equations satisfied exactly, both period-2 and
   period-1 SOCs strictly positive: `det S₂ > 0`, `h₂,₁₁ > 0`, `det Q₁ > 0`,
   `b₁ᵀ Q₁⁻¹ b₁ > 0`, `α_{P_n} > 0`, `λ₁ > 0`, `λ₂ > 0`, `λ₃ < 0`) with:
   - **`ρ₁ < ρ₂`** (refuting the printed numerical claim `ρ₁ ≥ ρ₂ > 1`, ms p. 22 / PDF p. 23),
   - **`α_{P₁} < α_{E₁}`** (refuting Table 1's `α_{P₁} > α_{E₁}`).

2. **`refutes_restud2012_uniqueness_fn23`:**
   At the **exact same** parameter vector `fn23Params`, there exists a **second distinct**
   exact positive linear equilibrium `(a₁', a₂', a₃')` with `a₁' < a₁` and `a₂' < a₂`,
   all SOCs strictly positive, `λ₁', λ₂', λ₃' > 0`, `α_{P₁}' < α_{E₁}'`, and `ρ₁' > ρ₂' > 1`.
   Together, Theorems 1 and 2 prove **multiplicity** of positive linear equilibria strictly
   inside Footnote 23's box.

## Proof Method

Pure exact rational **interval arithmetic** (soundness proved via `linarith` / `nlinarith`,
bounds verified by `norm_num`) combined with Mathlib's `intermediate_value_Icc` over `ℝ`
(nested 1D IVT along the strictly monotone period-2 curve `a₂*(a₁)` via `HasDerivAt` and
`strictMonoOn_of_deriv_pos`). No floating point, no `native_decide`, no external axioms.
-/

namespace CespaVives2012

/-- Parameters of the 3-period Cespa–Vives (2012) model
(matching `wave216-open-problem/night/cespa-vives-2012-three-period-rho-inequalities/Main.lean`). -/
structure Params where
  τv : ℝ
  τu : ℝ
  τ1 : ℝ
  τ2 : ℝ
  τ3 : ℝ
  τδ : ℝ
  γ : ℝ
  β : ℝ
  hτv : 0 < τv
  hτu : 0 < τu
  hτ1 : 0 < τ1
  hτ2 : 0 ≤ τ2
  hτ3 : 0 ≤ τ3
  hτδ : 0 < τδ
  hγ : 0 < γ
  hβ0 : 0 ≤ β
  hβ1 : β ≤ 1

/-- Footnote-23-interior rational witness:
`(τ_v, τ_u, τ¹, τ², τ³, τ_δ, γ, β) = (1/10, 2, 1/10, 0, 0, 10, 3, 9/10)`. -/
noncomputable def fn23Params : Params where
  τv := 1 / 10
  τu := 2
  τ1 := 1 / 10
  τ2 := 0
  τ3 := 0
  τδ := 10
  γ := 3
  β := 9 / 10
  hτv := by norm_num
  hτu := by norm_num
  hτ1 := by norm_num
  hτ2 := by norm_num
  hτ3 := by norm_num
  hτδ := by norm_num
  hγ := by norm_num
  hβ0 := by norm_num
  hβ1 := by norm_num

/-! ### Exact 3-period Bellman equations for the Section 5 slice `τ² = τ³ = 0` -/

/-- Period-3 cubic residual `f₃(a₁, a₂, a₃) = a₃ (τ_δ + τ_i3) - γ τ_δ τ¹` (for `τ² = τ³ = 0`). -/
def f3T23Z (p : Params) (a1 a2 a3 : ℝ) : ℝ :=
  let da1 := a1
  let da2 := a2 - p.β * a1
  let da3 := a3 - p.β * a2
  let tau1 := p.τv + p.τu * da1 ^ 2
  let tau2 := tau1 + p.τu * da2 ^ 2
  let tau3 := tau2 + p.τu * da3 ^ 2
  let ti3 := tau3 + p.τ1
  a3 * (p.τδ + ti3) - p.γ * p.τδ * p.τ1

/-- Closed-form period-2 residual `a₂ - F₂(a₁, a₂, a₃)` on `τ² = τ³ = 0`. -/
noncomputable def r2Raw (p : Params) (a1 a2 a3 : ℝ) : ℝ :=
  let da1 := a1
  let da2 := a2 - p.β * a1
  let da3 := a3 - p.β * a2
  let tau1 := p.τv + p.τu * da1 ^ 2
  let tau2 := tau1 + p.τu * da2 ^ 2
  let tau3 := tau2 + p.τu * da3 ^ 2
  let ti3 := tau3 + p.τ1
  let kap := ti3 * p.τδ⁻¹
  let den := 1 + kap + p.γ * p.τu * da3
  a2 - p.γ * p.τ1 * (1 - kap * den⁻¹)

/-- Denominator `1 + κ + γ τ_u Δa₃`. -/
noncomputable def den2Raw (p : Params) (a1 a2 a3 : ℝ) : ℝ :=
  let da1 := a1
  let da2 := a2 - p.β * a1
  let da3 := a3 - p.β * a2
  let tau1 := p.τv + p.τu * da1 ^ 2
  let tau2 := tau1 + p.τu * da2 ^ 2
  let tau3 := tau2 + p.τu * da3 ^ 2
  let ti3 := tau3 + p.τ1
  let kap := ti3 * p.τδ⁻¹
  kap + (1 + p.γ * p.τu * da3)

/-- Partial derivative `∂f₃/∂a₃`. -/
def df3da3 (p : Params) (a1 a2 a3 : ℝ) : ℝ :=
  let da1 := a1
  let da2 := a2 - p.β * a1
  let da3 := a3 - p.β * a2
  let tau1 := p.τv + p.τu * da1 ^ 2
  let tau2 := tau1 + p.τu * da2 ^ 2
  let tau3 := tau2 + p.τu * da3 ^ 2
  let ti3 := tau3 + p.τ1
  p.τδ + ti3 + 2 * a3 * p.τu * da3

/-- Total derivative `d/da₂ [r₂(a₁, a₂, a₃(a₁, a₂))]`. -/
noncomputable def dr2Raw (p : Params) (a1 a2 a3 : ℝ) : ℝ :=
  let da1 := a1
  let da2 := a2 - p.β * a1
  let da3 := a3 - p.β * a2
  let tau1 := p.τv + p.τu * da1 ^ 2
  let tau2 := tau1 + p.τu * da2 ^ 2
  let tau3 := tau2 + p.τu * da3 ^ 2
  let ti3 := tau3 + p.τ1
  let kap := ti3 * p.τδ⁻¹
  let df3_da2 := 2 * a3 * p.τu * (da2 - p.β * da3)
  let df3_da3 := p.τδ + ti3 + 2 * a3 * p.τu * da3
  let da3_da2 := -(df3_da2 * df3_da3⁻¹)
  let num := 1 + p.γ * p.τu * da3
  let den := kap + num
  let d_da3 := da3_da2 - p.β
  let dk := 2 * p.τu * p.τδ⁻¹ * (da2 + da3 * d_da3)
  let dnum := p.γ * p.τu * d_da3
  1 - -(p.γ * p.τ1) * ((dk * num - kap * dnum) * (den ^ 2)⁻¹)

/-- Period-1 consensus weight `α_{E₁}`. -/
noncomputable def aE1Raw (p : Params) (a1 : ℝ) : ℝ :=
  let tau1 := p.τv + p.τu * a1 ^ 2
  let ti1 := tau1 + p.τ1
  p.τ1 * ti1⁻¹

/-- Period-2 consensus weight `α_{E₂}`. -/
noncomputable def aE2Raw (p : Params) (a1 a2 : ℝ) : ℝ :=
  let da1 := a1
  let da2 := a2 - p.β * a1
  let tau1 := p.τv + p.τu * da1 ^ 2
  let tau2 := tau1 + p.τu * da2 ^ 2
  let ti2 := tau2 + p.τ1
  p.τ1 * ti2⁻¹

/-- Period-3 price weight `α_{P₃}`. -/
noncomputable def aP3Raw (p : Params) (a1 a2 a3 : ℝ) : ℝ :=
  let da1 := a1
  let da2 := a2 - p.β * a1
  let da3 := a3 - p.β * a2
  let tau1 := p.τv + p.τu * da1 ^ 2
  let tau2 := tau1 + p.τu * da2 ^ 2
  let tau3 := tau2 + p.τu * da3 ^ 2
  let ti3 := tau3 + p.τ1
  p.τ1 * ti3⁻¹

/-- Period-3 price impact `λ₃`. -/
noncomputable def lam3Raw (p : Params) (a1 a2 a3 : ℝ) : ℝ :=
  let da1 := a1
  let da2 := a2 - p.β * a1
  let da3 := a3 - p.β * a2
  let tau1 := p.τv + p.τu * da1 ^ 2
  let tau2 := tau1 + p.τu * da2 ^ 2
  let tau3 := tau2 + p.τu * da3 ^ 2
  let ti3 := tau3 + p.τ1
  let aP3 := p.τ1 * ti3⁻¹
  aP3 * a3⁻¹ + (1 - aP3) * da3 * p.τu * tau3⁻¹


/-- Exact Period-2 Bellman RHS `γ α_{E₂} C_v` (from the 2×2 Schur complement `H₂ = S₂⁻¹`). -/
noncomputable def a2RhsBellman (p : Params) (a1 a2 a3 : ℝ) : ℝ :=
  let da1 := a1
  let da2 := a2 - p.β * a1
  let da3 := a3 - p.β * a2
  let tau1 := p.τv + p.τu * da1 ^ 2
  let tau2 := tau1 + p.τu * da2 ^ 2
  let tau3 := tau2 + p.τu * da3 ^ 2
  let ti2 := tau2 + p.τ1
  let ti3 := tau3 + p.τ1
  let kap := ti3 * p.τδ⁻¹
  let aE2 := p.τ1 * ti2⁻¹
  let aP3 := p.τ1 * ti3⁻¹
  let lam3 := aP3 * a3⁻¹ + (1 - aP3) * da3 * p.τu * tau3⁻¹
  let V3 := (1 + kap) * ti3⁻¹
  let c_u := p.τu * da3 * ti3⁻¹ - lam3
  let c_v := c_u * da3
  let cSc := c_v ^ 2 * ti2⁻¹ + c_u ^ 2 * p.τu⁻¹
  let bSb := lam3 ^ 2 * (da3 ^ 2 * ti2⁻¹ + p.τu⁻¹)
  let bSc := lam3 * (da3 * c_v * ti2⁻¹ + c_u * p.τu⁻¹)
  let s00 := V3 + cSc
  let detS2 := s00 * bSb - bSc ^ 2
  let h2_01 := -bSc * detS2⁻¹
  let h2_11 := s00 * detS2⁻¹
  let C_v := h2_01 * (1 - lam3 * da3) + h2_11 * lam3 * da3
  p.γ * aE2 * C_v


/-! ### Modular Period-2 and Period-1 equilibrium quantities (O(1) kernel sharing) -/

noncomputable def da2D (p : Params) (a1 a2 : ℝ) : ℝ := a2 - p.β * a1
noncomputable def da3D (p : Params) (a2 a3 : ℝ) : ℝ := a3 - p.β * a2
noncomputable def tau1D (p : Params) (a1 : ℝ) : ℝ := p.τv + p.τu * a1 ^ 2
noncomputable def tau2D (p : Params) (a1 a2 : ℝ) : ℝ := tau1D p a1 + p.τu * (da2D p a1 a2) ^ 2
noncomputable def tau3D (p : Params) (a1 a2 a3 : ℝ) : ℝ := tau2D p a1 a2 + p.τu * (da3D p a2 a3) ^ 2
noncomputable def ti1D (p : Params) (a1 : ℝ) : ℝ := tau1D p a1 + p.τ1
noncomputable def ti2D (p : Params) (a1 a2 : ℝ) : ℝ := tau2D p a1 a2 + p.τ1
noncomputable def ti3D (p : Params) (a1 a2 a3 : ℝ) : ℝ := tau3D p a1 a2 a3 + p.τ1
noncomputable def kapD (p : Params) (a1 a2 a3 : ℝ) : ℝ := ti3D p a1 a2 a3 * p.τδ⁻¹

noncomputable def p3rD (p : Params) (a1 a2 a3 : ℝ) : ℝ := aP3Raw p a1 a2 a3 * a3⁻¹
noncomputable def V3D (p : Params) (a1 a2 a3 : ℝ) : ℝ := (1 + kapD p a1 a2 a3) * (ti3D p a1 a2 a3)⁻¹
noncomputable def cuD (p : Params) (a1 a2 a3 : ℝ) : ℝ :=
  p.τu * da3D p a2 a3 * (ti3D p a1 a2 a3)⁻¹ - lam3Raw p a1 a2 a3
noncomputable def cvD (p : Params) (a1 a2 a3 : ℝ) : ℝ := cuD p a1 a2 a3 * da3D p a2 a3
noncomputable def cScD (p : Params) (a1 a2 a3 : ℝ) : ℝ :=
  (cvD p a1 a2 a3) ^ 2 * (ti2D p a1 a2)⁻¹ + (cuD p a1 a2 a3) ^ 2 * p.τu⁻¹
noncomputable def bSbD (p : Params) (a1 a2 a3 : ℝ) : ℝ :=
  (lam3Raw p a1 a2 a3) ^ 2 * ((da3D p a2 a3) ^ 2 * (ti2D p a1 a2)⁻¹ + p.τu⁻¹)
noncomputable def bScD (p : Params) (a1 a2 a3 : ℝ) : ℝ :=
  lam3Raw p a1 a2 a3 * (da3D p a2 a3 * cvD p a1 a2 a3 * (ti2D p a1 a2)⁻¹ + cuD p a1 a2 a3 * p.τu⁻¹)
noncomputable def s00D (p : Params) (a1 a2 a3 : ℝ) : ℝ := V3D p a1 a2 a3 + cScD p a1 a2 a3

/-- Period-2 covariance determinant `det S₂`. -/
noncomputable def detS2Raw (p : Params) (a1 a2 a3 : ℝ) : ℝ :=
  s00D p a1 a2 a3 * bSbD p a1 a2 a3 - (bScD p a1 a2 a3) ^ 2

noncomputable def h200D (p : Params) (a1 a2 a3 : ℝ) : ℝ := bSbD p a1 a2 a3 * (detS2Raw p a1 a2 a3)⁻¹
noncomputable def h201D (p : Params) (a1 a2 a3 : ℝ) : ℝ := -(bScD p a1 a2 a3) * (detS2Raw p a1 a2 a3)⁻¹

/-- Period-2 precision entry `h₂,₁₁ = s₀₀ / det S₂`. -/
noncomputable def h211Raw (p : Params) (a1 a2 a3 : ℝ) : ℝ := s00D p a1 a2 a3 * (detS2Raw p a1 a2 a3)⁻¹

noncomputable def Cz0D (p : Params) (a1 a2 a3 : ℝ) : ℝ :=
  (h211Raw p a1 a2 a3 - h201D p a1 a2 a3) * (p.β * p3rD p a1 a2 a3)

/-- Period-2 price weight `α_{P₂}`. -/
noncomputable def aP2Raw (p : Params) (a1 a2 a3 : ℝ) : ℝ :=
  a2 * (Cz0D p a1 a2 a3 + p.γ⁻¹) * (h211Raw p a1 a2 a3)⁻¹

noncomputable def p2rD (p : Params) (a1 a2 a3 : ℝ) : ℝ := aP2Raw p a1 a2 a3 * a2⁻¹

/-- Period-2 price impact `λ₂`. -/
noncomputable def lam2Raw (p : Params) (a1 a2 a3 : ℝ) : ℝ :=
  p2rD p a1 a2 a3 + (1 - aP2Raw p a1 a2 a3) * da2D p a1 a2 * p.τu * (tau2D p a1 a2)⁻¹

noncomputable def m00D (p : Params) (a1 a2 a3 : ℝ) : ℝ := 1 - lam3Raw p a1 a2 a3 * da3D p a2 a3
noncomputable def m01D (p : Params) (a1 a2 a3 : ℝ) : ℝ := -(p.β * p3rD p a1 a2 a3)
noncomputable def m10D (p : Params) (a1 a2 a3 : ℝ) : ℝ := lam3Raw p a1 a2 a3 * da3D p a2 a3
noncomputable def m11D (p : Params) (a1 a2 a3 : ℝ) : ℝ := p.β * p3rD p a1 a2 a3 - p2rD p a1 a2 a3
noncomputable def kudD (p : Params) (a1 a2 : ℝ) : ℝ :=
  p.τu * da2D p a1 a2 * (ti2D p a1 a2)⁻¹ - p.τu * da2D p a1 a2 * (tau2D p a1 a2)⁻¹
noncomputable def kvdD (p : Params) (a1 a2 : ℝ) : ℝ := da2D p a1 a2 * kudD p a1 a2
noncomputable def zfacD (p : Params) (a1 a2 : ℝ) : ℝ :=
  1 - a2 * p.τu * da2D p a1 a2 * (tau2D p a1 a2)⁻¹

noncomputable def c00D (p : Params) (a1 a2 a3 : ℝ) : ℝ :=
  m00D p a1 a2 a3 * kvdD p a1 a2 + m01D p a1 a2 a3 * zfacD p a1 a2 * da2D p a1 a2
noncomputable def c01D (p : Params) (a1 a2 a3 : ℝ) : ℝ :=
  m00D p a1 a2 a3 * kudD p a1 a2 + m01D p a1 a2 a3 * zfacD p a1 a2
noncomputable def c10D (p : Params) (a1 a2 a3 : ℝ) : ℝ :=
  m10D p a1 a2 a3 * kvdD p a1 a2 + m11D p a1 a2 a3 * zfacD p a1 a2 * da2D p a1 a2
noncomputable def c11D (p : Params) (a1 a2 a3 : ℝ) : ℝ :=
  m10D p a1 a2 a3 * kudD p a1 a2 + m11D p a1 a2 a3 * zfacD p a1 a2

noncomputable def hc00D (p : Params) (a1 a2 a3 : ℝ) : ℝ :=
  h200D p a1 a2 a3 * c00D p a1 a2 a3 + h201D p a1 a2 a3 * c10D p a1 a2 a3
noncomputable def hc01D (p : Params) (a1 a2 a3 : ℝ) : ℝ :=
  h200D p a1 a2 a3 * c01D p a1 a2 a3 + h201D p a1 a2 a3 * c11D p a1 a2 a3
noncomputable def hc10D (p : Params) (a1 a2 a3 : ℝ) : ℝ :=
  h201D p a1 a2 a3 * c00D p a1 a2 a3 + h211Raw p a1 a2 a3 * c10D p a1 a2 a3
noncomputable def hc11D (p : Params) (a1 a2 a3 : ℝ) : ℝ :=
  h201D p a1 a2 a3 * c01D p a1 a2 a3 + h211Raw p a1 a2 a3 * c11D p a1 a2 a3

noncomputable def q00D (p : Params) (a1 a2 a3 : ℝ) : ℝ :=
  ti1D p a1 + (c00D p a1 a2 a3 * hc00D p a1 a2 a3 + c10D p a1 a2 a3 * hc10D p a1 a2 a3)
noncomputable def q01D (p : Params) (a1 a2 a3 : ℝ) : ℝ :=
  c00D p a1 a2 a3 * hc01D p a1 a2 a3 + c10D p a1 a2 a3 * hc11D p a1 a2 a3
noncomputable def q11D (p : Params) (a1 a2 a3 : ℝ) : ℝ :=
  p.τu + (c01D p a1 a2 a3 * hc01D p a1 a2 a3 + c11D p a1 a2 a3 * hc11D p a1 a2 a3)

/-- Period-1 precision matrix determinant `det Q₁`. -/
noncomputable def detQ1Raw (p : Params) (a1 a2 a3 : ℝ) : ℝ :=
  q00D p a1 a2 a3 * q11D p a1 a2 a3 - (q01D p a1 a2 a3) ^ 2

noncomputable def b0D (p : Params) (a1 a2 a3 : ℝ) : ℝ := lam2Raw p a1 a2 a3 * da2D p a1 a2
noncomputable def bq0D (p : Params) (a1 a2 a3 : ℝ) : ℝ :=
  (q11D p a1 a2 a3 * b0D p a1 a2 a3 - q01D p a1 a2 a3 * lam2Raw p a1 a2 a3) * (detQ1Raw p a1 a2 a3)⁻¹
noncomputable def bq1D (p : Params) (a1 a2 a3 : ℝ) : ℝ :=
  (-(q01D p a1 a2 a3) * b0D p a1 a2 a3 + q00D p a1 a2 a3 * lam2Raw p a1 a2 a3) * (detQ1Raw p a1 a2 a3)⁻¹

/-- Period-1 SOC quadratic form `denom₁ = b₁ᵀ Q₁⁻¹ b₁`. -/
noncomputable def denom1Raw (p : Params) (a1 a2 a3 : ℝ) : ℝ :=
  b0D p a1 a2 a3 * bq0D p a1 a2 a3 + lam2Raw p a1 a2 a3 * bq1D p a1 a2 a3

noncomputable def h1D (p : Params) (a1 a2 a3 : ℝ) : ℝ := (denom1Raw p a1 a2 a3)⁻¹
noncomputable def t0D (p : Params) (a1 a2 a3 : ℝ) : ℝ :=
  c00D p a1 a2 a3 * bq0D p a1 a2 a3 + c01D p a1 a2 a3 * bq1D p a1 a2 a3
noncomputable def t1vD (p : Params) (a1 a2 a3 : ℝ) : ℝ :=
  c10D p a1 a2 a3 * bq0D p a1 a2 a3 + c11D p a1 a2 a3 * bq1D p a1 a2 a3
noncomputable def ht0D (p : Params) (a1 a2 a3 : ℝ) : ℝ :=
  h200D p a1 a2 a3 * t0D p a1 a2 a3 + h201D p a1 a2 a3 * t1vD p a1 a2 a3
noncomputable def ht1D (p : Params) (a1 a2 a3 : ℝ) : ℝ :=
  h201D p a1 a2 a3 * t0D p a1 a2 a3 + h211Raw p a1 a2 a3 * t1vD p a1 a2 a3
noncomputable def g00D (p : Params) (a1 a2 : ℝ) : ℝ := tau1D p a1 * (tau2D p a1 a2)⁻¹
noncomputable def g10D (p : Params) (a1 a2 : ℝ) : ℝ := zfacD p a1 a2 * da2D p a1 a2
noncomputable def qb00D (p : Params) (a1 a2 a3 : ℝ) : ℝ :=
  m00D p a1 a2 a3 * g00D p a1 a2 + m01D p a1 a2 a3 * g10D p a1 a2
noncomputable def qb10D (p : Params) (a1 a2 a3 : ℝ) : ℝ :=
  m10D p a1 a2 a3 * g00D p a1 a2 + m11D p a1 a2 a3 * g10D p a1 a2
noncomputable def w0D (p : Params) (a1 a2 a3 : ℝ) : ℝ :=
  h1D p a1 a2 a3 * (lam2Raw p a1 a2 a3 * da2D p a1 a2 -
    (qb00D p a1 a2 a3 * ht0D p a1 a2 a3 + qb10D p a1 a2 a3 * ht1D p a1 a2 a3))

/-- Exact Period-1 residual `a₁ - a₁_rhs(a₁, a₂, a₃)` on `τ² = τ³ = 0`. -/
noncomputable def r1Raw (p : Params) (a1 a2 a3 : ℝ) : ℝ :=
  a1 - p.γ * aE1Raw p a1 * w0D p a1 a2 a3

noncomputable def qb01D (p : Params) (a1 a2 a3 : ℝ) : ℝ := m01D p a1 a2 a3 * p.β
noncomputable def qb11D (p : Params) (a1 a2 a3 : ℝ) : ℝ := m11D p a1 a2 a3 * p.β
noncomputable def w1D (p : Params) (a1 a2 a3 : ℝ) : ℝ :=
  h1D p a1 a2 a3 * (p.β * p2rD p a1 a2 a3 -
    (qb01D p a1 a2 a3 * ht0D p a1 a2 a3 + qb11D p a1 a2 a3 * ht1D p a1 a2 a3))

/-- Period-1 price weight `α_{P₁}`. -/
noncomputable def aP1Raw (p : Params) (a1 a2 a3 : ℝ) : ℝ :=
  a1 * (w1D p a1 a2 a3 + p.γ⁻¹) * (h1D p a1 a2 a3)⁻¹

/-- Period-1 price impact `λ₁`. -/
noncomputable def lam1Raw (p : Params) (a1 a2 a3 : ℝ) : ℝ :=
  let aP1 := aP1Raw p a1 a2 a3
  aP1 * a1⁻¹ + (1 - aP1) * a1 * p.τu * (tau1D p a1)⁻¹

/-- Signal-responsiveness ratio `ρ_n = a_n (1 + κ) / (γ τ¹)` (for `τ² = τ³ = 0`). -/
noncomputable def rhoRaw (p : Params) (a1 a2 a3 an : ℝ) : ℝ :=
  an * (1 + kapD p a1 a2 a3) / (p.γ * p.τ1)


/-- Full equilibrium predicate on `τ² = τ³ = 0` matching `cv2012_sweep.py` and REStud 2012. -/
def IsLinearEqT23Z (p : Params) (a1 a2 a3 : ℝ) : Prop :=
  0 < a1 ∧ 0 < a2 ∧ 0 < a3 ∧
  f3T23Z p a1 a2 a3 = 0 ∧
  a2 = a2RhsBellman p a1 a2 a3 ∧
  r1Raw p a1 a2 a3 = 0 ∧
  0 < detS2Raw p a1 a2 a3 ∧
  0 < h211Raw p a1 a2 a3 ∧
  0 < detQ1Raw p a1 a2 a3 ∧
  0 < denom1Raw p a1 a2 a3 ∧
  0 < aP1Raw p a1 a2 a3 ∧
  0 < aP2Raw p a1 a2 a3 ∧
  0 < aP3Raw p a1 a2 a3

/-- Pure algebraic identity simplifying the Period-2 Schur-complement coefficient `C_v`. -/
private lemma cv_alg_id (t2 t1 tu td γ da3 : ℝ)
    (hti2 : t2 + t1 ≠ 0) (htu : tu ≠ 0) (hγ : γ ≠ 0)
    (hti3 : t2 + t1 + tu * da3 ^ 2 ≠ 0)
    (h1k : 1 + (t2 + t1 + tu * da3 ^ 2) * td⁻¹ ≠ 0)
    (hden : 1 + (t2 + t1 + tu * da3 ^ 2) * td⁻¹ + γ * tu * da3 ≠ 0) :
    let ti3 := t2 + t1 + tu * da3 ^ 2
    let lam3 := (1 + ti3 * td⁻¹ + γ * tu * da3) / (γ * ti3)
    let cu := -((1 + ti3 * td⁻¹) / (γ * ti3))
    let V3 := (1 + ti3 * td⁻¹) * ti3⁻¹
    let q := da3 ^ 2 * (t2 + t1)⁻¹ + tu⁻¹
    (V3 * da3 - cu * q * (1 - da3 * (lam3 + cu))) / (lam3 * V3 * q) =
      (t2 + t1) * (1 + γ * tu * da3) / (1 + ti3 * td⁻¹ + γ * tu * da3) := by
  intro ti3 lam3 cu V3 q
  have hq : q = ti3 / ((t2 + t1) * tu) := by
    dsimp only [q, ti3]; field_simp [hti2, htu]; ring
  have hlc : lam3 + cu = tu * da3 / ti3 := by
    dsimp only [lam3, cu]; field_simp [hγ, hti3]; ring
  have hqt : q * (1 - da3 * (lam3 + cu)) = tu⁻¹ := by
    rw [hq, hlc]
    have h1 : 1 - da3 * (tu * da3 / ti3) = (t2 + t1) / ti3 := by
      have hsub : ti3 - da3 ^ 2 * tu = t2 + t1 := by dsimp [ti3]; ring
      rw [show da3 * (tu * da3 / ti3) = (da3 ^ 2 * tu) / ti3 by ring]
      rw [← hsub, sub_div, div_self hti3]
    rw [h1]
    field_simp [hti2, htu, hti3]
    exact div_self hti3
  have hnum : V3 * da3 - cu * q * (1 - da3 * (lam3 + cu)) =
      (1 + ti3 * td⁻¹) * (1 + γ * tu * da3) / (γ * tu * ti3) := by
    rw [mul_assoc cu, hqt]
    dsimp only [V3, cu]
    field_simp [hγ, hti3, htu]
    ring
  have hden_eq : lam3 * V3 * q =
      (1 + ti3 * td⁻¹ + γ * tu * da3) * (1 + ti3 * td⁻¹) / (γ * tu * ti3 * (t2 + t1)) := by
    rw [hq]
    dsimp only [lam3, V3]
    field_simp [hγ, hti3, hti2, htu]
  rw [hnum, hden_eq]
  have hS : γ * tu * ti3 ≠ 0 := mul_ne_zero (mul_ne_zero hγ htu) hti3
  have hgoal : ∀ (a b c d e : ℝ), a ≠ 0 → c ≠ 0 → d ≠ 0 → e ≠ 0 →
      (a * b / c) / (d * a / (c * e)) = e * b / d := by
    intro a b c d e ha hc hd he; field_simp [ha, hc, hd, he]
  exact hgoal (1 + ti3 * td⁻¹) (1 + γ * tu * da3) (γ * tu * ti3)
    (1 + ti3 * td⁻¹ + γ * tu * da3) (t2 + t1) h1k hS hden hti2

/-- **Exact algebraic identity:** whenever `f₃ = 0`, `det S₂ > 0`, `1 + κ + γ τ_u Δa₃ ≠ 0`,
and `a₃ > 0`, the closed-form `r₂ = 0` equals the full 2×2 Schur-complement Bellman equation
`a₂ = a2RhsBellman p a1 a2 a3`. -/
theorem r2Raw_zero_iff_bellman (p : Params) (a1 a2 a3 : ℝ)
    (ha3 : 0 < a3) (hf3 : f3T23Z p a1 a2 a3 = 0)
    (hdet : 0 < detS2Raw p a1 a2 a3)
    (hden : den2Raw p a1 a2 a3 ≠ 0) :
    r2Raw p a1 a2 a3 = 0 → a2 = a2RhsBellman p a1 a2 a3 := by
  intro hr2
  unfold f3T23Z at hf3
  unfold r2Raw at hr2
  unfold detS2Raw s00D V3D cScD bSbD bScD cvD cuD kapD ti3D ti2D tau3D tau2D tau1D da3D lam3Raw at hdet
  unfold den2Raw at hden
  unfold a2RhsBellman
  dsimp only at hf3 hr2 hdet hden ⊢
  set tau1 := p.τv + p.τu * a1 ^ 2
  set tau2 := tau1 + p.τu * (a2 - p.β * a1) ^ 2
  set tau3 := tau2 + p.τu * (a3 - p.β * a2) ^ 2
  set ti3 := tau3 + p.τ1
  set da3 := a3 - p.β * a2
  have htau2_pos : 0 < tau2 := by
    have : 0 < p.τv := p.hτv; have : 0 < p.τu := p.hτu; positivity
  have htau3_pos : 0 < tau3 := by
    have : 0 < p.τu := p.hτu; positivity
  have hti2_pos : 0 < tau2 + p.τ1 := by linarith [p.hτ1]
  have hti3_pos : 0 < ti3 := by linarith [p.hτ1]
  have hτδ_ne : p.τδ ≠ 0 := ne_of_gt p.hτδ
  have hτu_ne : p.τu ≠ 0 := ne_of_gt p.hτu
  have ha3_ne : a3 ≠ 0 := ne_of_gt ha3
  have htau3_ne : tau3 ≠ 0 := ne_of_gt htau3_pos
  have hti2_ne : tau2 + p.τ1 ≠ 0 := ne_of_gt hti2_pos
  have hti3_ne : ti3 ≠ 0 := ne_of_gt hti3_pos
  have hdet_ne : ((1 + ti3 * p.τδ⁻¹) * ti3⁻¹ +
      (((p.τu * da3 * ti3⁻¹ - (p.τ1 * ti3⁻¹ * a3⁻¹ + (1 - p.τ1 * ti3⁻¹) * da3 * p.τu * tau3⁻¹)) * da3) ^ 2 * (tau2 + p.τ1)⁻¹ +
        (p.τu * da3 * ti3⁻¹ - (p.τ1 * ti3⁻¹ * a3⁻¹ + (1 - p.τ1 * ti3⁻¹) * da3 * p.τu * tau3⁻¹)) ^ 2 * p.τu⁻¹)) *
      ((p.τ1 * ti3⁻¹ * a3⁻¹ + (1 - p.τ1 * ti3⁻¹) * da3 * p.τu * tau3⁻¹) ^ 2 * (da3 ^ 2 * (tau2 + p.τ1)⁻¹ + p.τu⁻¹)) -
      ((p.τ1 * ti3⁻¹ * a3⁻¹ + (1 - p.τ1 * ti3⁻¹) * da3 * p.τu * tau3⁻¹) *
        (da3 * ((p.τu * da3 * ti3⁻¹ - (p.τ1 * ti3⁻¹ * a3⁻¹ + (1 - p.τ1 * ti3⁻¹) * da3 * p.τu * tau3⁻¹)) * da3) * (tau2 + p.τ1)⁻¹ +
          (p.τu * da3 * ti3⁻¹ - (p.τ1 * ti3⁻¹ * a3⁻¹ + (1 - p.τ1 * ti3⁻¹) * da3 * p.τu * tau3⁻¹)) * p.τu⁻¹)) ^ 2 ≠ 0 :=
    ne_of_gt hdet
  have hden' : 1 + ti3 * p.τδ⁻¹ + p.γ * p.τu * da3 ≠ 0 := by intro h; exact hden (by linarith)
  have hτ1_val : p.γ * p.τ1 = a3 * (1 + ti3 * p.τδ⁻¹) := by
    have h1 : a3 * (p.τδ + ti3) = p.γ * p.τδ * p.τ1 := by linarith
    have h2 : a3 * (p.τδ + ti3) * p.τδ⁻¹ = p.γ * p.τδ * p.τ1 * p.τδ⁻¹ := congrArg (· * p.τδ⁻¹) h1
    field_simp [hτδ_ne] at h2 ⊢
    linarith
  have hlam3_eq : p.τ1 * ti3⁻¹ * a3⁻¹ + (1 - p.τ1 * ti3⁻¹) * da3 * p.τu * tau3⁻¹ =
      (1 + ti3 * p.τδ⁻¹ + p.γ * p.τu * da3) / (p.γ * ti3) := by
    have hγ_ne : p.γ ≠ 0 := ne_of_gt p.hγ
    have htau3_ti3 : ti3 - p.τ1 = tau3 := by dsimp [ti3]; ring
    have hterm1 : p.τ1 * ti3⁻¹ * a3⁻¹ = (1 + ti3 * p.τδ⁻¹) / (p.γ * ti3) := by
      field_simp [hγ_ne, hti3_ne, ha3_ne, hτδ_ne]
      linarith
    have hterm2 : (1 - p.τ1 * ti3⁻¹) * da3 * p.τu * tau3⁻¹ = p.τu * da3 / ti3 := by
      field_simp [hti3_ne, htau3_ne]
      rw [← htau3_ti3]; ring
    rw [hterm1, hterm2]
    field_simp [hγ_ne, hti3_ne]
  have hlam3_ne : (1 + ti3 * p.τδ⁻¹ + p.γ * p.τu * da3) / (p.γ * ti3) ≠ 0 :=
    div_ne_zero hden' (mul_ne_zero (ne_of_gt p.hγ) hti3_ne)
  rw [sub_eq_zero] at hr2
  rw [hr2]
  set lam3 := p.τ1 * ti3⁻¹ * a3⁻¹ + (1 - p.τ1 * ti3⁻¹) * da3 * p.τu * tau3⁻¹
  have hlam3_val : lam3 = (1 + ti3 * p.τδ⁻¹ + p.γ * p.τu * da3) / (p.γ * ti3) := hlam3_eq
  have hcu_val : p.τu * da3 * ti3⁻¹ - lam3 = -((1 + ti3 * p.τδ⁻¹) / (p.γ * ti3)) := by
    rw [hlam3_val]; have hγ_ne : p.γ ≠ 0 := ne_of_gt p.hγ; field_simp [hγ_ne, hti3_ne]; ring
  have hdet_simp : ((1 + ti3 * p.τδ⁻¹) * ti3⁻¹ +
      (((p.τu * da3 * ti3⁻¹ - lam3) * da3) ^ 2 * (tau2 + p.τ1)⁻¹ +
        (p.τu * da3 * ti3⁻¹ - lam3) ^ 2 * p.τu⁻¹)) *
      (lam3 ^ 2 * (da3 ^ 2 * (tau2 + p.τ1)⁻¹ + p.τu⁻¹)) -
      (lam3 * (da3 * ((p.τu * da3 * ti3⁻¹ - lam3) * da3) * (tau2 + p.τ1)⁻¹ +
        (p.τu * da3 * ti3⁻¹ - lam3) * p.τu⁻¹)) ^ 2 =
      lam3 ^ 2 * (1 + ti3 * p.τδ⁻¹) * ti3⁻¹ * (da3 ^ 2 * (tau2 + p.τ1)⁻¹ + p.τu⁻¹) := by
    ring
  rw [hdet_simp]
  have h1k_pos : 0 < 1 + ti3 * p.τδ⁻¹ := by
    have : 0 < ti3 * p.τδ⁻¹ := mul_pos hti3_pos (inv_pos.mpr p.hτδ)
    linarith
  have hq_pos : 0 < da3 ^ 2 * (tau2 + p.τ1)⁻¹ + p.τu⁻¹ := by
    have : 0 ≤ da3 ^ 2 * (tau2 + p.τ1)⁻¹ := by positivity
    have : 0 < p.τu⁻¹ := inv_pos.mpr p.hτu
    linarith
  have hlam3_nz : lam3 ≠ 0 := by rw [hlam3_val]; exact hlam3_ne
  have hγ_ne : p.γ ≠ 0 := ne_of_gt p.hγ
  have h1k_ne : 1 + ti3 * p.τδ⁻¹ ≠ 0 := ne_of_gt h1k_pos
  have hq_ne : da3 ^ 2 * (tau2 + p.τ1)⁻¹ + p.τu⁻¹ ≠ 0 := ne_of_gt hq_pos
  set cu := p.τu * da3 * ti3⁻¹ - lam3
  set q := da3 ^ 2 * (tau2 + p.τ1)⁻¹ + p.τu⁻¹
  have hC_num :
      (-(lam3 * (da3 * (cu * da3) * (tau2 + p.τ1)⁻¹ + cu * p.τu⁻¹))) * (1 - lam3 * da3) +
      ((1 + ti3 * p.τδ⁻¹) * ti3⁻¹ + ((cu * da3) ^ 2 * (tau2 + p.τ1)⁻¹ + cu ^ 2 * p.τu⁻¹)) * lam3 * da3 =
      lam3 * ((1 + ti3 * p.τδ⁻¹) * ti3⁻¹ * da3 - cu * q * (1 - da3 * (lam3 + cu))) := by
    dsimp only [q]; ring
  have hfac :
      (-(lam3 * (da3 * (cu * da3) * (tau2 + p.τ1)⁻¹ + cu * p.τu⁻¹)) *
          (lam3 ^ 2 * (1 + ti3 * p.τδ⁻¹) * ti3⁻¹ * q)⁻¹) * (1 - lam3 * da3) +
        (((1 + ti3 * p.τδ⁻¹) * ti3⁻¹ + ((cu * da3) ^ 2 * (tau2 + p.τ1)⁻¹ + cu ^ 2 * p.τu⁻¹)) *
          (lam3 ^ 2 * (1 + ti3 * p.τδ⁻¹) * ti3⁻¹ * q)⁻¹) * lam3 * da3 =
      ((1 + ti3 * p.τδ⁻¹) * ti3⁻¹ * da3 - cu * q * (1 - da3 * (lam3 + cu))) /
        (lam3 * ((1 + ti3 * p.τδ⁻¹) * ti3⁻¹) * q) := by
    have h1 : (-(lam3 * (da3 * (cu * da3) * (tau2 + p.τ1)⁻¹ + cu * p.τu⁻¹)) *
          (lam3 ^ 2 * (1 + ti3 * p.τδ⁻¹) * ti3⁻¹ * q)⁻¹) * (1 - lam3 * da3) +
        (((1 + ti3 * p.τδ⁻¹) * ti3⁻¹ + ((cu * da3) ^ 2 * (tau2 + p.τ1)⁻¹ + cu ^ 2 * p.τu⁻¹)) *
          (lam3 ^ 2 * (1 + ti3 * p.τδ⁻¹) * ti3⁻¹ * q)⁻¹) * lam3 * da3 =
      ((-(lam3 * (da3 * (cu * da3) * (tau2 + p.τ1)⁻¹ + cu * p.τu⁻¹))) * (1 - lam3 * da3) +
        ((1 + ti3 * p.τδ⁻¹) * ti3⁻¹ + ((cu * da3) ^ 2 * (tau2 + p.τ1)⁻¹ + cu ^ 2 * p.τu⁻¹)) * lam3 * da3) *
        (lam3 ^ 2 * (1 + ti3 * p.τδ⁻¹) * ti3⁻¹ * q)⁻¹ := by ring
    rw [h1, hC_num]
    field_simp [hlam3_nz, h1k_ne, hti3_ne, hq_ne]
  have hCv_eq : ((1 + ti3 * p.τδ⁻¹) * ti3⁻¹ * da3 - cu * q * (1 - da3 * (lam3 + cu))) /
      (lam3 * ((1 + ti3 * p.τδ⁻¹) * ti3⁻¹) * q) =
      (tau2 + p.τ1) * (1 + p.γ * p.τu * da3) / (1 + ti3 * p.τδ⁻¹ + p.γ * p.τu * da3) := by
    rw [hcu_val, hlam3_val]
    have hti3_eq : ti3 = tau2 + p.τ1 + p.τu * da3 ^ 2 := by dsimp [ti3, tau3]; ring
    have hcv := cv_alg_id tau2 p.τ1 p.τu p.τδ p.γ da3 hti2_ne hτu_ne hγ_ne
      (hti3_eq ▸ hti3_ne) (hti3_eq ▸ h1k_ne) (hti3_eq ▸ hden')
    rw [← hti3_eq] at hcv
    exact hcv
  change p.γ * p.τ1 * (1 - ti3 * p.τδ⁻¹ * (1 + ti3 * p.τδ⁻¹ + p.γ * p.τu * da3)⁻¹) =
    p.γ * (p.τ1 * (tau2 + p.τ1)⁻¹) *
      ((-(lam3 * (da3 * (cu * da3) * (tau2 + p.τ1)⁻¹ + cu * p.τu⁻¹)) *
          (lam3 ^ 2 * (1 + ti3 * p.τδ⁻¹) * ti3⁻¹ * q)⁻¹) * (1 - lam3 * da3) +
        (((1 + ti3 * p.τδ⁻¹) * ti3⁻¹ + ((cu * da3) ^ 2 * (tau2 + p.τ1)⁻¹ + cu ^ 2 * p.τu⁻¹)) *
          (lam3 ^ 2 * (1 + ti3 * p.τδ⁻¹) * ti3⁻¹ * q)⁻¹) * lam3 * da3)
  rw [hfac, hCv_eq]
  have hD : 1 + ti3 * p.τδ⁻¹ + p.γ * p.τu * da3 ≠ 0 := hden'
  have hlhs : 1 - ti3 * p.τδ⁻¹ * (1 + ti3 * p.τδ⁻¹ + p.γ * p.τu * da3)⁻¹ =
      (1 + p.γ * p.τu * da3) / (1 + ti3 * p.τδ⁻¹ + p.γ * p.τu * da3) := by
    have hmul : (1 + ti3 * p.τδ⁻¹ + p.γ * p.τu * da3) - ti3 * p.τδ⁻¹ = 1 + p.γ * p.τu * da3 := by ring
    rw [← hmul, sub_div, div_self hD, div_eq_mul_inv]
  rw [hlhs]
  field_simp [hti2_ne, hD]

/-! ### Exact rational interval arithmetic (soundness proved via `linarith` / `nlinarith`) -/

structure Iv where
  lo : ℚ
  hi : ℚ

def Iv.mem (I : Iv) (x : ℝ) : Prop := (I.lo : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ)

lemma Iv.mem_pt (q : ℚ) : Iv.mem ⟨q, q⟩ (q : ℝ) := ⟨le_rfl, le_rfl⟩

lemma Iv.mem_pt_r (q : ℚ) (r : ℝ) (h : (q : ℝ) = r) : Iv.mem ⟨q, q⟩ r := h ▸ Iv.mem_pt q

lemma Iv.mem_add_b {a b : Iv} {x y : ℝ} {lo hi : ℚ}
    (ha : a.mem x) (hb : b.mem y) (hlo : lo ≤ a.lo + b.lo) (hhi : a.hi + b.hi ≤ hi) :
    Iv.mem ⟨lo, hi⟩ (x + y) := by
  have h1 : (lo : ℝ) ≤ (a.lo : ℝ) + (b.lo : ℝ) := by exact_mod_cast hlo
  have h2 : (a.hi : ℝ) + (b.hi : ℝ) ≤ (hi : ℝ) := by exact_mod_cast hhi
  exact ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩

lemma Iv.mem_sub_b {a b : Iv} {x y : ℝ} {lo hi : ℚ}
    (ha : a.mem x) (hb : b.mem y) (hlo : lo ≤ a.lo - b.hi) (hhi : a.hi - b.lo ≤ hi) :
    Iv.mem ⟨lo, hi⟩ (x - y) := by
  have h1 : (lo : ℝ) ≤ (a.lo : ℝ) - (b.hi : ℝ) := by exact_mod_cast hlo
  have h2 : (a.hi : ℝ) - (b.lo : ℝ) ≤ (hi : ℝ) := by exact_mod_cast hhi
  exact ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩

lemma Iv.mem_neg {a : Iv} {x : ℝ} (ha : a.mem x) : Iv.mem ⟨-a.hi, -a.lo⟩ (-x) := by
  constructor <;> push_cast <;> linarith [ha.1, ha.2]

lemma Iv.mem_neg_b {a : Iv} {x : ℝ} {lo hi : ℚ}
    (ha : a.mem x) (hlo : lo ≤ -a.hi) (hhi : -a.lo ≤ hi) :
    Iv.mem ⟨lo, hi⟩ (-x) := by
  have r1 : (lo : ℝ) ≤ -(a.hi : ℝ) := by exact_mod_cast hlo
  have r2 : -(a.lo : ℝ) ≤ (hi : ℝ) := by exact_mod_cast hhi
  exact ⟨by linarith [ha.2], by linarith [ha.1]⟩

lemma Iv.mem_mul_b {a b : Iv} {x y : ℝ} {lo hi : ℚ}
    (ha : a.mem x) (hb : b.mem y)
    (h1 : lo ≤ a.lo * b.lo) (h2 : lo ≤ a.lo * b.hi)
    (h3 : lo ≤ a.hi * b.lo) (h4 : lo ≤ a.hi * b.hi)
    (h5 : a.lo * b.lo ≤ hi) (h6 : a.lo * b.hi ≤ hi)
    (h7 : a.hi * b.lo ≤ hi) (h8 : a.hi * b.hi ≤ hi) :
    Iv.mem ⟨lo, hi⟩ (x * y) := by
  have r1 : (lo : ℝ) ≤ (a.lo : ℝ) * (b.lo : ℝ) := by exact_mod_cast h1
  have r2 : (lo : ℝ) ≤ (a.lo : ℝ) * (b.hi : ℝ) := by exact_mod_cast h2
  have r3 : (lo : ℝ) ≤ (a.hi : ℝ) * (b.lo : ℝ) := by exact_mod_cast h3
  have r4 : (lo : ℝ) ≤ (a.hi : ℝ) * (b.hi : ℝ) := by exact_mod_cast h4
  have r5 : (a.lo : ℝ) * (b.lo : ℝ) ≤ (hi : ℝ) := by exact_mod_cast h5
  have r6 : (a.lo : ℝ) * (b.hi : ℝ) ≤ (hi : ℝ) := by exact_mod_cast h6
  have r7 : (a.hi : ℝ) * (b.lo : ℝ) ≤ (hi : ℝ) := by exact_mod_cast h7
  have r8 : (a.hi : ℝ) * (b.hi : ℝ) ≤ (hi : ℝ) := by exact_mod_cast h8
  have h1' : (a.lo : ℝ) ≤ x := ha.1; have h2' : x ≤ (a.hi : ℝ) := ha.2
  have h3' : (b.lo : ℝ) ≤ y := hb.1; have h4' : y ≤ (b.hi : ℝ) := hb.2
  have hm1 : (a.lo : ℝ) * y ≤ x * y ∨ x * y ≤ (a.lo : ℝ) * y := by
    by_cases hy : 0 ≤ y
    · left; exact mul_le_mul_of_nonneg_right h1' hy
    · right; exact mul_le_mul_of_nonpos_right h1' (le_of_not_ge hy)
  constructor
  · by_cases hx : 0 ≤ x
    · have : x * (b.lo : ℝ) ≤ x * y := mul_le_mul_of_nonneg_left h3' hx
      by_cases hbl : 0 ≤ (b.lo : ℝ)
      · nlinarith
      · nlinarith
    · have : x * (b.hi : ℝ) ≤ x * y := mul_le_mul_of_nonpos_left h4' (le_of_not_ge hx)
      by_cases hbh : 0 ≤ (b.hi : ℝ)
      · nlinarith
      · nlinarith
  · by_cases hx : 0 ≤ x
    · have : x * y ≤ x * (b.hi : ℝ) := mul_le_mul_of_nonneg_left h4' hx
      by_cases hbh : 0 ≤ (b.hi : ℝ)
      · nlinarith
      · nlinarith
    · have : x * y ≤ x * (b.lo : ℝ) := mul_le_mul_of_nonpos_left h3' (le_of_not_ge hx)
      by_cases hbl : 0 ≤ (b.lo : ℝ)
      · nlinarith
      · nlinarith

lemma Iv.mem_mul_pp {a b : Iv} {x y : ℝ} {lo hi : ℚ}
    (ha : a.mem x) (hb : b.mem y) (ha0 : 0 ≤ a.lo) (hb0 : 0 ≤ b.lo)
    (hlo : lo ≤ a.lo * b.lo) (hhi : a.hi * b.hi ≤ hi) :
    Iv.mem ⟨lo, hi⟩ (x * y) := by
  have h1 : (0 : ℝ) ≤ (a.lo : ℝ) := by exact_mod_cast ha0
  have h2 : (0 : ℝ) ≤ (b.lo : ℝ) := by exact_mod_cast hb0
  have r1 : (lo : ℝ) ≤ (a.lo : ℝ) * (b.lo : ℝ) := by exact_mod_cast hlo
  have r2 : (a.hi : ℝ) * (b.hi : ℝ) ≤ (hi : ℝ) := by exact_mod_cast hhi
  exact ⟨by nlinarith [ha.1, hb.1], by nlinarith [ha.1, ha.2, hb.1, hb.2]⟩

lemma Iv.mem_mul_np {a b : Iv} {x y : ℝ} {lo hi : ℚ}
    (ha : a.mem x) (hb : b.mem y) (ha0 : a.hi ≤ 0) (hb0 : 0 ≤ b.lo)
    (hlo : lo ≤ a.lo * b.hi) (hhi : a.hi * b.lo ≤ hi) :
    Iv.mem ⟨lo, hi⟩ (x * y) := by
  have h1 : (a.hi : ℝ) ≤ 0 := by exact_mod_cast ha0
  have h2 : (0 : ℝ) ≤ (b.lo : ℝ) := by exact_mod_cast hb0
  have r1 : (lo : ℝ) ≤ (a.lo : ℝ) * (b.hi : ℝ) := by exact_mod_cast hlo
  have r2 : (a.hi : ℝ) * (b.lo : ℝ) ≤ (hi : ℝ) := by exact_mod_cast hhi
  exact ⟨by nlinarith [ha.1, ha.2, hb.1, hb.2], by nlinarith [ha.1, ha.2, hb.1, hb.2]⟩

lemma Iv.mem_mul_pn {a b : Iv} {x y : ℝ} {lo hi : ℚ}
    (ha : a.mem x) (hb : b.mem y) (ha0 : 0 ≤ a.lo) (hb0 : b.hi ≤ 0)
    (hlo : lo ≤ a.hi * b.lo) (hhi : a.lo * b.hi ≤ hi) :
    Iv.mem ⟨lo, hi⟩ (x * y) := by
  have h1 : (0 : ℝ) ≤ (a.lo : ℝ) := by exact_mod_cast ha0
  have h2 : (b.hi : ℝ) ≤ 0 := by exact_mod_cast hb0
  have r1 : (lo : ℝ) ≤ (a.hi : ℝ) * (b.lo : ℝ) := by exact_mod_cast hlo
  have r2 : (a.lo : ℝ) * (b.hi : ℝ) ≤ (hi : ℝ) := by exact_mod_cast hhi
  exact ⟨by nlinarith [ha.1, ha.2, hb.1, hb.2], by nlinarith [ha.1, ha.2, hb.1, hb.2]⟩

lemma Iv.mem_mul_nn {a b : Iv} {x y : ℝ} {lo hi : ℚ}
    (ha : a.mem x) (hb : b.mem y) (ha0 : a.hi ≤ 0) (hb0 : b.hi ≤ 0)
    (hlo : lo ≤ a.hi * b.hi) (hhi : a.lo * b.lo ≤ hi) :
    Iv.mem ⟨lo, hi⟩ (x * y) := by
  have h1 : (a.hi : ℝ) ≤ 0 := by exact_mod_cast ha0
  have h2 : (b.hi : ℝ) ≤ 0 := by exact_mod_cast hb0
  have r1 : (lo : ℝ) ≤ (a.hi : ℝ) * (b.hi : ℝ) := by exact_mod_cast hlo
  have r2 : (a.lo : ℝ) * (b.lo : ℝ) ≤ (hi : ℝ) := by exact_mod_cast hhi
  exact ⟨by nlinarith [ha.1, ha.2, hb.1, hb.2], by nlinarith [ha.1, ha.2, hb.1, hb.2]⟩

lemma Iv.mem_sq_nn {a : Iv} {x : ℝ} {lo hi : ℚ}
    (ha : a.mem x) (hpos : 0 ≤ a.lo) (hlo : lo ≤ a.lo ^ 2) (hhi : a.hi ^ 2 ≤ hi) :
    Iv.mem ⟨lo, hi⟩ (x ^ 2) := by
  have hp : 0 ≤ (a.lo : ℝ) := by exact_mod_cast hpos
  have r1 : (lo : ℝ) ≤ (a.lo : ℝ) ^ 2 := by exact_mod_cast hlo
  have r2 : (a.hi : ℝ) ^ 2 ≤ (hi : ℝ) := by exact_mod_cast hhi
  exact ⟨by nlinarith [ha.1, ha.2], by nlinarith [ha.1, ha.2]⟩

lemma Iv.mem_sq_np {a : Iv} {x : ℝ} {lo hi : ℚ}
    (ha : a.mem x) (hneg : a.hi ≤ 0) (hlo : lo ≤ a.hi ^ 2) (hhi : a.lo ^ 2 ≤ hi) :
    Iv.mem ⟨lo, hi⟩ (x ^ 2) := by
  have hn : (a.hi : ℝ) ≤ 0 := by exact_mod_cast hneg
  have r1 : (lo : ℝ) ≤ (a.hi : ℝ) ^ 2 := by exact_mod_cast hlo
  have r2 : (a.lo : ℝ) ^ 2 ≤ (hi : ℝ) := by exact_mod_cast hhi
  exact ⟨by nlinarith [ha.1, ha.2], by nlinarith [ha.1, ha.2]⟩

lemma Iv.mem_sq_mix {a : Iv} {x : ℝ} {lo hi : ℚ}
    (ha : a.mem x) (hlo : lo ≤ 0) (h1 : a.lo ^ 2 ≤ hi) (h2 : a.hi ^ 2 ≤ hi) :
    Iv.mem ⟨lo, hi⟩ (x ^ 2) := by
  have r0 : (lo : ℝ) ≤ 0 := by exact_mod_cast hlo
  have r1 : (a.lo : ℝ) ^ 2 ≤ (hi : ℝ) := by exact_mod_cast h1
  have r2 : (a.hi : ℝ) ^ 2 ≤ (hi : ℝ) := by exact_mod_cast h2
  constructor
  · linarith [sq_nonneg x]
  · by_cases hx : 0 ≤ x
    · nlinarith [ha.2]
    · nlinarith [ha.1]

lemma Iv.mem_inv_pos_b {a : Iv} {x : ℝ} {lo hi : ℚ}
    (ha : a.mem x) (hpos : 0 < a.lo) (hlo : lo ≤ a.hi⁻¹) (hhi : a.lo⁻¹ ≤ hi) :
    Iv.mem ⟨lo, hi⟩ x⁻¹ := by
  have hp : 0 < (a.lo : ℝ) := by exact_mod_cast hpos
  have hx : 0 < x := lt_of_lt_of_le hp ha.1
  have r1 : (lo : ℝ) ≤ (a.hi : ℝ)⁻¹ := by exact_mod_cast hlo
  have r2 : (a.lo : ℝ)⁻¹ ≤ (hi : ℝ) := by exact_mod_cast hhi
  exact ⟨le_trans r1 (inv_anti₀ hx ha.2), le_trans (inv_anti₀ hp ha.1) r2⟩

lemma Iv.mem_inv_neg_b {a : Iv} {x : ℝ} {lo hi : ℚ}
    (ha : a.mem x) (hneg : a.hi < 0) (hlo : lo ≤ a.hi⁻¹) (hhi : a.lo⁻¹ ≤ hi) :
    Iv.mem ⟨lo, hi⟩ x⁻¹ := by
  have hn : (a.hi : ℝ) < 0 := by exact_mod_cast hneg
  have hx : x < 0 := lt_of_le_of_lt ha.2 hn
  have h1 : (a.hi : ℝ)⁻¹ ≤ x⁻¹ := by
    have : 0 < -x := by linarith
    have : (-x)⁻¹ ≤ (-(a.hi : ℝ))⁻¹ := inv_anti₀ (by linarith : 0 < -(a.hi : ℝ)) (by linarith [ha.2])
    rw [inv_neg, inv_neg] at this; linarith
  have h2 : x⁻¹ ≤ (a.lo : ℝ)⁻¹ := by
    have : 0 < -(a.hi : ℝ) := by linarith
    have : (-(a.lo : ℝ))⁻¹ ≤ (-x)⁻¹ := inv_anti₀ (by linarith [ha.2]) (by linarith [ha.1])
    rw [inv_neg, inv_neg] at this; linarith
  have r1 : (lo : ℝ) ≤ (a.hi : ℝ)⁻¹ := by exact_mod_cast hlo
  have r2 : (a.lo : ℝ)⁻¹ ≤ (hi : ℝ) := by exact_mod_cast hhi
  exact ⟨le_trans r1 h1, le_trans h2 r2⟩

/-! ### General 2D root existence via nested `intermediate_value_Icc` -/

/-- Nested 1D IVT theorem: on a rectangle `[x₀, x₁] × [y₀, y₁]`, if `r₂(x, ·)` is continuous,
strictly increasing, and changes sign from `< 0` at `y₀` to `> 0` at `y₁` for every
`x ∈ [x₀, x₁]`, then it defines a continuous curve `y*(x) ∈ (y₀, y₁)` with `r₂(x, y*(x)) = 0`.
If moreover `r₁(x₀, y*(x₀)) < 0 < r₁(x₁, y*(x₁))` (or reversed), there is a joint root
`(x*, y*) ∈ [x₀, x₁] × [y₀, y₁]` with `r₁(x*, y*) = 0` and `r₂(x*, y*) = 0`. -/
theorem exists_root_2d_box {r1 r2 : ℝ → ℝ → ℝ} {x0 x1 y0 y1 : ℝ}
    (hx : x0 ≤ x1) (hy : y0 < y1)
    (hr1_cont : ContinuousOn (fun q : ℝ × ℝ => r1 q.1 q.2) (Set.Icc x0 x1 ×ˢ Set.Icc y0 y1))
    (hr2_cont : ContinuousOn (fun q : ℝ × ℝ => r2 q.1 q.2) (Set.Icc x0 x1 ×ˢ Set.Icc y0 y1))
    (hr2_mono : ∀ x ∈ Set.Icc x0 x1, StrictMonoOn (r2 x) (Set.Icc y0 y1))
    (hr2_lo : ∀ x ∈ Set.Icc x0 x1, r2 x y0 < 0)
    (hr2_hi : ∀ x ∈ Set.Icc x0 x1, 0 < r2 x y1)
    (hr1_lo : ∀ y ∈ Set.Icc y0 y1, r2 x0 y = 0 → r1 x0 y < 0)
    (hr1_hi : ∀ y ∈ Set.Icc y0 y1, r2 x1 y = 0 → 0 < r1 x1 y) :
    ∃ x ∈ Set.Icc x0 x1, ∃ y ∈ Set.Icc y0 y1, r1 x y = 0 ∧ r2 x y = 0 := by
  have hex : ∀ x ∈ Set.Icc x0 x1, ∃ y ∈ Set.Icc y0 y1, r2 x y = 0 := by
    intro x hx_mem
    have hcont_y : ContinuousOn (r2 x) (Set.Icc y0 y1) :=
      hr2_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun y hy => ⟨hx_mem, hy⟩)
    exact intermediate_value_Icc (le_of_lt hy) hcont_y
      ⟨le_of_lt (hr2_lo x hx_mem), le_of_lt (hr2_hi x hx_mem)⟩
  let yStar : ℝ → ℝ := fun x => if h : x ∈ Set.Icc x0 x1 then (hex x h).choose else y0
  have hyStar_mem : ∀ x ∈ Set.Icc x0 x1, yStar x ∈ Set.Icc y0 y1 := by
    intro x h; simp only [yStar, dite_eq_left h]; exact (hex x h).choose_spec.1
  have hyStar_eq : ∀ x ∈ Set.Icc x0 x1, r2 x (yStar x) = 0 := by
    intro x h; simp only [yStar, dite_eq_left h]; exact (hex x h).choose_spec.2
  have hyStar_uniq : ∀ x ∈ Set.Icc x0 x1, ∀ y ∈ Set.Icc y0 y1, r2 x y = 0 → y = yStar x := by
    intro x hx_m y hy_m hy_eq
    have hm := hr2_mono x hx_m
    have h0 := hyStar_eq x hx_m
    have hs := hyStar_mem x hx_m
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · linarith [hm hy_m hs h]
    · linarith [hm hs hy_m h]
  have hyStar_cont : ContinuousOn yStar (Set.Icc x0 x1) := by
    intro x hx_m
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hs := hyStar_mem x hx_m
    have hgt : y0 < yStar x := by
      rcases lt_or_eq_of_le hs.1 with h | h
      · exact h
      · exfalso; linarith [hr2_lo x hx_m, hyStar_eq x hx_m, h ▸ hyStar_eq x hx_m]
    have hlt : yStar x < y1 := by
      rcases lt_or_eq_of_le hs.2 with h | h
      · exact h
      · exfalso; linarith [hr2_hi x hx_m, hyStar_eq x hx_m, h ▸ hyStar_eq x hx_m]
    let L := max y0 (yStar x - ε / 2)
    let R := min y1 (yStar x + ε / 2)
    have hL_mem : L ∈ Set.Icc y0 y1 := ⟨le_max_left _ _, le_trans (max_le (le_of_lt hy) (by linarith)) le_rfl⟩
    have hR_mem : R ∈ Set.Icc y0 y1 := ⟨le_trans le_rfl (le_min (le_of_lt hy) (by linarith)), min_le_left _ _⟩
    have hL_lt : L < yStar x := max_lt hgt (by linarith)
    have hR_gt : yStar x < R := lt_min hlt (by linarith)
    have hr2L : r2 x L < 0 := by linarith [hr2_mono x hx_m hL_mem hs hL_lt, hyStar_eq x hx_m]
    have hr2R : 0 < r2 x R := by linarith [hr2_mono x hx_m hs hR_mem hR_gt, hyStar_eq x hx_m]
    have hcontL : ContinuousWithinAt (fun t => r2 t L) (Set.Icc x0 x1) x :=
      (hr2_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun t ht => ⟨ht, hL_mem⟩)) x hx_m
    have hcontR : ContinuousWithinAt (fun t => r2 t R) (Set.Icc x0 x1) x :=
      (hr2_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun t ht => ⟨ht, hR_mem⟩)) x hx_m
    obtain ⟨δ1, hδ1, hc1⟩ := Metric.continuousWithinAt_iff.mp hcontL (-r2 x L) (by linarith)
    obtain ⟨δ2, hδ2, hc2⟩ := Metric.continuousWithinAt_iff.mp hcontR (r2 x R) (by linarith)
    refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun t ht hdist => ?_⟩
    have h1 := hc1 ht (lt_of_lt_of_le hdist (min_le_left _ _))
    have h2 := hc2 ht (lt_of_lt_of_le hdist (min_le_right _ _))
    rw [Real.dist_eq] at h1 h2
    have hL_neg : r2 t L < 0 := by linarith [(abs_lt.mp h1).2]
    have hR_pos : 0 < r2 t R := by linarith [(abs_lt.mp h2).1]
    have hcont_t : ContinuousOn (r2 t) (Set.Icc L R) :=
      hr2_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun y hy_lr => ⟨ht, ⟨le_trans hL_mem.1 hy_lr.1, le_trans hy_lr.2 hR_mem.2⟩⟩)
    obtain ⟨y', hy'_lr, hy'_eq⟩ :=
      intermediate_value_Icc (le_of_lt (lt_trans hL_lt hR_gt)) hcont_t
        ⟨le_of_lt hL_neg, le_of_lt hR_pos⟩
    have hy'_box : y' ∈ Set.Icc y0 y1 := ⟨le_trans hL_mem.1 hy'_lr.1, le_trans hy'_lr.2 hR_mem.2⟩
    have heq : y' = yStar t := hyStar_uniq t ht y' hy'_box hy'_eq
    rw [← heq, Real.dist_eq]
    have hlb : yStar x - ε / 2 ≤ L := le_max_right _ _
    have hub : R ≤ yStar x + ε / 2 := min_le_right _ _
    rw [abs_lt]; constructor <;> linarith [hy'_lr.1, hy'_lr.2]
  have hcomp_cont : ContinuousOn (fun x => r1 x (yStar x)) (Set.Icc x0 x1) :=
    hr1_cont.comp (continuousOn_id.prodMk hyStar_cont) (fun x hx_m => ⟨hx_m, hyStar_mem x hx_m⟩)
  have hx0_mem : x0 ∈ Set.Icc x0 x1 := ⟨le_rfl, hx⟩
  have hx1_mem : x1 ∈ Set.Icc x0 x1 := ⟨hx, le_rfl⟩
  have hlo1 : r1 x0 (yStar x0) < 0 := hr1_lo (yStar x0) (hyStar_mem x0 hx0_mem) (hyStar_eq x0 hx0_mem)
  have hhi1 : 0 < r1 x1 (yStar x1) := hr1_hi (yStar x1) (hyStar_mem x1 hx1_mem) (hyStar_eq x1 hx1_mem)
  obtain ⟨x, hx_m, hx_eq⟩ := intermediate_value_Icc hx hcomp_cont ⟨le_of_lt hlo1, le_of_lt hhi1⟩
  exact ⟨x, hx_m, yStar x, hyStar_mem x hx_m, hx_eq, hyStar_eq x hx_m⟩

/-! ### Implicit period-3 root `a₃(a₁, a₂)` with `HasDerivAt` and strict monotonicity of `r₂` -/

lemma continuous_a3_on_box {p : Params} {x0 x1 y0 y1 z0 z1 : ℝ}
    (hz : z0 < z1)
    (hf3_lo : ∀ a1 ∈ Set.Icc x0 x1, ∀ a2 ∈ Set.Icc y0 y1, f3T23Z p a1 a2 z0 < 0)
    (hf3_hi : ∀ a1 ∈ Set.Icc x0 x1, ∀ a2 ∈ Set.Icc y0 y1, 0 < f3T23Z p a1 a2 z1)
    (hdf3_pos : ∀ a1 ∈ Set.Icc x0 x1, ∀ a2 ∈ Set.Icc y0 y1, ∀ a3 ∈ Set.Icc z0 z1,
      0 < df3da3 p a1 a2 a3) :
    ∃ a3Fn : ℝ → ℝ → ℝ,
      (∀ a1 ∈ Set.Icc x0 x1, ∀ a2 ∈ Set.Icc y0 y1,
        a3Fn a1 a2 ∈ Set.Icc z0 z1 ∧ f3T23Z p a1 a2 (a3Fn a1 a2) = 0) ∧
      (∀ a1 ∈ Set.Icc x0 x1, ∀ a2 ∈ Set.Icc y0 y1, ∀ z ∈ Set.Icc z0 z1,
        f3T23Z p a1 a2 z = 0 → z = a3Fn a1 a2) ∧
      ContinuousOn (fun q : ℝ × ℝ => a3Fn q.1 q.2) (Set.Icc x0 x1 ×ˢ Set.Icc y0 y1) ∧
      (∀ a1 ∈ Set.Icc x0 x1, ∀ a2 ∈ Set.Icc y0 y1,
        HasDerivWithinAt (fun y => a3Fn a1 y)
          (-(2 * a3Fn a1 a2 * p.τu * ((a2 - p.β * a1) - p.β * (a3Fn a1 a2 - p.β * a2)) *
              (df3da3 p a1 a2 (a3Fn a1 a2))⁻¹))
          (Set.Icc y0 y1) a2) := by
  have hmono : ∀ a1 ∈ Set.Icc x0 x1, ∀ a2 ∈ Set.Icc y0 y1,
      StrictMonoOn (fun z => f3T23Z p a1 a2 z) (Set.Icc z0 z1) := by
    intro a1 h1 a2 h2
    refine strictMonoOn_of_deriv_pos (convex_Icc z0 z1) ?_ ?_
    · unfold f3T23Z; fun_prop
    · intro z hz_int
      have hz_mem : z ∈ Set.Icc z0 z1 := interior_subset hz_int
      have hd : HasDerivAt (fun t => f3T23Z p a1 a2 t) (df3da3 p a1 a2 z) z := by
        unfold f3T23Z df3da3
        dsimp only
        have h1d : HasDerivAt (fun t : ℝ => t) 1 z := hasDerivAt_id z
        have hda3 : HasDerivAt (fun t : ℝ => t - p.β * a2) 1 z := h1d.sub_const _
        have hsq : HasDerivAt (fun t : ℝ => (t - p.β * a2) ^ 2) (2 * (z - p.β * a2) * 1) z := by
          have hm := hda3.fun_mul hda3
          convert hm using 1
          · ext t; ring
          · ring
        have hti3 : HasDerivAt (fun t : ℝ => p.τδ + (p.τv + p.τu * a1 ^ 2 +
            p.τu * (a2 - p.β * a1) ^ 2 + p.τu * (t - p.β * a2) ^ 2 + p.τ1))
            (p.τu * (2 * (z - p.β * a2) * 1)) z := by
          have ha := (((hsq.const_mul p.τu).const_add (p.τv + p.τu * a1 ^ 2 +
            p.τu * (a2 - p.β * a1) ^ 2)).add_const p.τ1).const_add p.τδ
          exact ha
        have hprod := h1d.mul hti3
        convert hprod.sub_const (p.γ * p.τδ * p.τ1) using 1
        ring
      rw [hd.deriv]
      exact hdf3_pos a1 h1 a2 h2 z hz_mem
  have hex : ∀ a1 ∈ Set.Icc x0 x1, ∀ a2 ∈ Set.Icc y0 y1,
      ∃ z ∈ Set.Icc z0 z1, f3T23Z p a1 a2 z = 0 := by
    intro a1 h1 a2 h2
    have hcont : ContinuousOn (fun z => f3T23Z p a1 a2 z) (Set.Icc z0 z1) := by
      unfold f3T23Z; fun_prop
    exact intermediate_value_Icc (le_of_lt hz) hcont
      ⟨le_of_lt (hf3_lo a1 h1 a2 h2), le_of_lt (hf3_hi a1 h1 a2 h2)⟩
  let a3Fn : ℝ → ℝ → ℝ := fun a1 a2 =>
    if h : a1 ∈ Set.Icc x0 x1 ∧ a2 ∈ Set.Icc y0 y1 then (hex a1 h.1 a2 h.2).choose else z0
  have hspec : ∀ a1 ∈ Set.Icc x0 x1, ∀ a2 ∈ Set.Icc y0 y1,
      a3Fn a1 a2 ∈ Set.Icc z0 z1 ∧ f3T23Z p a1 a2 (a3Fn a1 a2) = 0 := by
    intro a1 h1 a2 h2
    have hcond : a1 ∈ Set.Icc x0 x1 ∧ a2 ∈ Set.Icc y0 y1 := ⟨h1, h2⟩
    change (if h : a1 ∈ Set.Icc x0 x1 ∧ a2 ∈ Set.Icc y0 y1 then (hex a1 h.1 a2 h.2).choose else z0) ∈ Set.Icc z0 z1 ∧
      f3T23Z p a1 a2 (if h : a1 ∈ Set.Icc x0 x1 ∧ a2 ∈ Set.Icc y0 y1 then (hex a1 h.1 a2 h.2).choose else z0) = 0
    simp only [hcond]
    exact (hex a1 h1 a2 h2).choose_spec
  have huniq : ∀ a1 ∈ Set.Icc x0 x1, ∀ a2 ∈ Set.Icc y0 y1, ∀ z ∈ Set.Icc z0 z1,
      f3T23Z p a1 a2 z = 0 → z = a3Fn a1 a2 := by
    intro a1 h1 a2 h2 z hz_m hz_eq
    have hm := hmono a1 h1 a2 h2
    have hs := hspec a1 h1 a2 h2
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · linarith [hm hz_m hs.1 h, hs.2]
    · linarith [hm hs.1 hz_m h, hs.2]
  have hcont : ContinuousOn (fun q : ℝ × ℝ => a3Fn q.1 q.2) (Set.Icc x0 x1 ×ˢ Set.Icc y0 y1) := by
    intro q hq
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hs := hspec q.1 hq.1 q.2 hq.2
    have hgt : z0 < a3Fn q.1 q.2 := by
      rcases lt_or_eq_of_le hs.1.1 with h | h
      · exact h
      · exfalso; linarith [hf3_lo q.1 hq.1 q.2 hq.2, hs.2, h ▸ hs.2]
    have hlt : a3Fn q.1 q.2 < z1 := by
      rcases lt_or_eq_of_le hs.1.2 with h | h
      · exact h
      · exfalso; linarith [hf3_hi q.1 hq.1 q.2 hq.2, hs.2, h ▸ hs.2]
    let L := max z0 (a3Fn q.1 q.2 - ε / 2)
    let R := min z1 (a3Fn q.1 q.2 + ε / 2)
    have hL_mem : L ∈ Set.Icc z0 z1 := ⟨le_max_left _ _, le_trans (max_le (le_of_lt hz) (by linarith)) le_rfl⟩
    have hR_mem : R ∈ Set.Icc z0 z1 := ⟨le_trans le_rfl (le_min (le_of_lt hz) (by linarith)), min_le_left _ _⟩
    have hL_lt : L < a3Fn q.1 q.2 := max_lt hgt (by linarith)
    have hR_gt : a3Fn q.1 q.2 < R := lt_min hlt (by linarith)
    have hm := hmono q.1 hq.1 q.2 hq.2
    have hfL : f3T23Z p q.1 q.2 L < 0 := by linarith [hm hL_mem hs.1 hL_lt, hs.2]
    have hfR : 0 < f3T23Z p q.1 q.2 R := by linarith [hm hs.1 hR_mem hR_gt, hs.2]
    have hcontL : Continuous (fun r : ℝ × ℝ => f3T23Z p r.1 r.2 L) := by unfold f3T23Z; fun_prop
    have hcontR : Continuous (fun r : ℝ × ℝ => f3T23Z p r.1 r.2 R) := by unfold f3T23Z; fun_prop
    obtain ⟨δ1, hδ1, hc1⟩ := Metric.continuousAt_iff.mp (hcontL.continuousAt (x := q)) (-f3T23Z p q.1 q.2 L) (by linarith)
    obtain ⟨δ2, hδ2, hc2⟩ := Metric.continuousAt_iff.mp (hcontR.continuousAt (x := q)) (f3T23Z p q.1 q.2 R) (by linarith)
    refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun r hr hdist => ?_⟩
    have h1 := hc1 (lt_of_lt_of_le hdist (min_le_left _ _))
    have h2 := hc2 (lt_of_lt_of_le hdist (min_le_right _ _))
    rw [Real.dist_eq] at h1 h2
    have hLn : f3T23Z p r.1 r.2 L < 0 := by linarith [(abs_lt.mp h1).2]
    have hRp : 0 < f3T23Z p r.1 r.2 R := by linarith [(abs_lt.mp h2).1]
    have hcr : ContinuousOn (fun z => f3T23Z p r.1 r.2 z) (Set.Icc L R) := by unfold f3T23Z; fun_prop
    obtain ⟨z', hz'_lr, hz'_eq⟩ :=
      intermediate_value_Icc (le_of_lt (lt_trans hL_lt hR_gt)) hcr ⟨le_of_lt hLn, le_of_lt hRp⟩
    have hz'_box : z' ∈ Set.Icc z0 z1 := ⟨le_trans hL_mem.1 hz'_lr.1, le_trans hz'_lr.2 hR_mem.2⟩
    have heq : z' = a3Fn r.1 r.2 := huniq r.1 hr.1 r.2 hr.2 z' hz'_box hz'_eq
    rw [← heq, Real.dist_eq, abs_lt]
    exact ⟨by linarith [le_max_right z0 (a3Fn q.1 q.2 - ε / 2), hz'_lr.1],
           by linarith [min_le_right z1 (a3Fn q.1 q.2 + ε / 2), hz'_lr.2]⟩
  have hderiv : ∀ a1 ∈ Set.Icc x0 x1, ∀ a2 ∈ Set.Icc y0 y1,
      HasDerivWithinAt (fun y => a3Fn a1 y)
        (-(2 * a3Fn a1 a2 * p.τu * ((a2 - p.β * a1) - p.β * (a3Fn a1 a2 - p.β * a2)) *
            (df3da3 p a1 a2 (a3Fn a1 a2))⁻¹))
        (Set.Icc y0 y1) a2 := by
    intro a1 h1 a2 h2
    -- Use the algebraic difference identity:
    -- 0 = f3(a1, y, a3(y)) - f3(a1, a2, a3(a2))
    --   = A(y) * (a3(y) - a3(a2)) + B(y) * (y - a2)
    -- where A(y) → df3da3(a1, a2, a3(a2)) > 0 and B(y) → df3da2(a1, a2, a3(a2))!
    let z := a3Fn a1 a2
    have hcont_y : ContinuousWithinAt (fun y => a3Fn a1 y) (Set.Icc y0 y1) a2 :=
      (hcont.comp (continuous_const.prodMk continuous_id).continuousOn (fun y hy => ⟨h1, hy⟩)) a2 h2
    have hD_pos : 0 < df3da3 p a1 a2 z := hdf3_pos a1 h1 a2 h2 z (hspec a1 h1 a2 h2).1
    have hD_ne : df3da3 p a1 a2 z ≠ 0 := ne_of_gt hD_pos
    let A : ℝ → ℝ := fun y =>
      let w := a3Fn a1 y
      p.τδ + p.τv + p.τ1 + p.τu * (a1 ^ 2 + (y - p.β * a1) ^ 2 +
        (w ^ 2 + w * z + z ^ 2) - 2 * p.β * y * (w + z) + p.β ^ 2 * y ^ 2)
    let B : ℝ → ℝ := fun y =>
      z * p.τu * ((y + a2 - 2 * p.β * a1) + (p.β ^ 2 * (y + a2) - 2 * p.β * z))
    have hAB_eq : ∀ y ∈ Set.Icc y0 y1,
        A y * (a3Fn a1 y - z) + B y * (y - a2) = 0 := by
      intro y hy
      have h0 : f3T23Z p a1 y (a3Fn a1 y) - f3T23Z p a1 a2 z = 0 := by
        rw [(hspec a1 h1 y hy).2, (hspec a1 h1 a2 h2).2, sub_self]
      rw [← h0]
      unfold f3T23Z
      dsimp only [A, B, z]
      ring
    have hA_lim : Filter.Tendsto A (nhdsWithin a2 (Set.Icc y0 y1)) (nhds (df3da3 p a1 a2 z)) := by
      have hA_cont : ContinuousWithinAt A (Set.Icc y0 y1) a2 := by
        dsimp only [A]
        exact ((((continuousWithinAt_const.add
          (continuousWithinAt_const.mul
            ((((continuousWithinAt_const.add ((continuousWithinAt_id.sub continuousWithinAt_const).pow 2)).add
              (((hcont_y.pow 2).add (hcont_y.mul continuousWithinAt_const)).add continuousWithinAt_const)).sub
              ((continuousWithinAt_const.mul continuousWithinAt_id).mul (hcont_y.add continuousWithinAt_const))).add
              (continuousWithinAt_const.mul (continuousWithinAt_id.pow 2))))))) :
          ContinuousWithinAt A (Set.Icc y0 y1) a2)
      have hAa2 : A a2 = df3da3 p a1 a2 z := by
        dsimp only [A, df3da3, z]; ring
      rw [← hAa2]; exact hA_cont
    have hB_lim : Filter.Tendsto B (nhdsWithin a2 (Set.Icc y0 y1))
        (nhds (2 * z * p.τu * ((a2 - p.β * a1) - p.β * (z - p.β * a2)))) := by
      have hB_cont : Continuous B := by dsimp only [B]; fun_prop
      have hBa2 : B a2 = 2 * z * p.τu * ((a2 - p.β * a1) - p.β * (z - p.β * a2)) := by
        dsimp only [B]; ring
      rw [← hBa2]; exact hB_cont.continuousAt.continuousWithinAt
    have hquot : Filter.Tendsto (fun y => -(B y * (A y)⁻¹)) (nhdsWithin a2 (Set.Icc y0 y1))
        (nhds (-(2 * z * p.τu * ((a2 - p.β * a1) - p.β * (z - p.β * a2)) * (df3da3 p a1 a2 z)⁻¹))) := by
      exact (hB_lim.mul (hA_lim.inv₀ hD_ne)).neg
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have hquot' := hquot.mono_left (nhdsWithin_mono a2 (Set.sdiff_subset (s := Set.Icc y0 y1) (t := {a2})))
    refine hquot'.congr' ?_
    have hA_ev : ∀ᶠ y in nhdsWithin a2 (Set.Icc y0 y1 \ {a2}), A y ≠ 0 :=
      (nhdsWithin_mono a2 (Set.sdiff_subset (s := Set.Icc y0 y1) (t := {a2})))
        (hA_lim.eventually (isOpen_ne.mem_nhds hD_ne))
    filter_upwards [hA_ev, self_mem_nhdsWithin] with y hAy hy_mem
    have hy_eq := hAB_eq y hy_mem.1
    simp only [slope_def_field]
    by_cases hya : y = a2
    · exfalso; exact hy_mem.2 hya
    · have hne : y - a2 ≠ 0 := sub_ne_zero.mpr hya
      have hdiff : a3Fn a1 y - z = -(B y * (A y)⁻¹) * (y - a2) := by
        field_simp [hAy]; linarith
      rw [hdiff]
      field_simp [hne]
  exact ⟨a3Fn, hspec, huniq, hcont, hderiv⟩

/-- Pure algebraic identity matching the quotient-rule derivative of `r2Raw`. -/
private lemma r2_deriv_alg (g t1 tu td da2 da3 kap dd : ℝ) (hden : kap + (1 + g * tu * da3) ≠ 0) :
    1 - g * t1 * (0 - ((tu * (2 * da2 * 1) + tu * (2 * da3 * dd)) * td⁻¹ *
      (kap + (1 + g * tu * da3))⁻¹ +
      kap * (-((tu * (2 * da2 * 1) + tu * (2 * da3 * dd)) * td⁻¹ + g * tu * dd) /
        (kap + (1 + g * tu * da3)) ^ 2))) =
    1 - -(g * t1) * (((2 * tu * td⁻¹ * (da2 + da3 * dd)) * (1 + g * tu * da3) -
      kap * (g * tu * dd)) * ((kap + (1 + g * tu * da3)) ^ 2)⁻¹) := by
  field_simp [hden]
  ring

set_option maxHeartbeats 800000 in
/-- Chain rule for `d/da₂ [r₂(a₁, a₂, a₃(a₁, a₂))] = dr2Raw(a₁, a₂, a₃(a₁, a₂))`. -/
lemma hasDerivWithinAt_r2_comp {p : Params} {a1 a2 y0 y1 : ℝ} {a3y : ℝ → ℝ}
    (ha3_d : HasDerivWithinAt a3y
      (-(2 * a3y a2 * p.τu * ((a2 - p.β * a1) - p.β * (a3y a2 - p.β * a2)) *
          (df3da3 p a1 a2 (a3y a2))⁻¹))
      (Set.Icc y0 y1) a2)
    (hden_ne : den2Raw p a1 a2 (a3y a2) ≠ 0) :
    HasDerivWithinAt (fun y => r2Raw p a1 y (a3y y)) (dr2Raw p a1 a2 (a3y a2))
      (Set.Icc y0 y1) a2 := by
  let da3p := -(2 * a3y a2 * p.τu * ((a2 - p.β * a1) - p.β * (a3y a2 - p.β * a2)) *
      (df3da3 p a1 a2 (a3y a2))⁻¹)
  have hda2 : HasDerivWithinAt (fun y => y - p.β * a1) 1 (Set.Icc y0 y1) a2 :=
    (hasDerivWithinAt_id a2 _).sub_const _
  have hda3 : HasDerivWithinAt (fun y => a3y y - p.β * y) (da3p - p.β) (Set.Icc y0 y1) a2 := by
    have h1 := ha3_d.fun_sub ((hasDerivWithinAt_id a2 _).const_mul p.β)
    convert h1 using 1
    · ext y; dsimp only [id]
    · dsimp only [da3p]; ring
  have hsq2 : HasDerivWithinAt (fun y => (y - p.β * a1) ^ 2) (2 * (a2 - p.β * a1) * 1) (Set.Icc y0 y1) a2 := by
    have hmul := hda2.fun_mul hda2
    convert hmul using 1
    · ext y; ring
    · ring
  have hsq3 : HasDerivWithinAt (fun y => (a3y y - p.β * y) ^ 2)
      (2 * (a3y a2 - p.β * a2) * (da3p - p.β)) (Set.Icc y0 y1) a2 := by
    have hmul := hda3.fun_mul hda3
    convert hmul using 1
    · ext y; ring
    · ring
  have hti3 : HasDerivWithinAt
      (fun y => p.τv + p.τu * a1 ^ 2 + p.τu * (y - p.β * a1) ^ 2 +
        p.τu * (a3y y - p.β * y) ^ 2 + p.τ1)
      (p.τu * (2 * (a2 - p.β * a1) * 1) + p.τu * (2 * (a3y a2 - p.β * a2) * (da3p - p.β)))
      (Set.Icc y0 y1) a2 := by
    exact (((hsq2.const_mul p.τu).const_add (p.τv + p.τu * a1 ^ 2)).fun_add
      (hsq3.const_mul p.τu)).add_const p.τ1
  have hkap := hti3.mul_const p.τδ⁻¹
  have hnum := (hda3.const_mul (p.γ * p.τu)).const_add 1
  have hden := hkap.fun_add hnum
  have hden_ne' :
      (p.τv + p.τu * a1 ^ 2 + p.τu * (a2 - p.β * a1) ^ 2 + p.τu * (a3y a2 - p.β * a2) ^ 2 + p.τ1) * p.τδ⁻¹ +
      (1 + p.γ * p.τu * (a3y a2 - p.β * a2)) ≠ 0 := by
    unfold den2Raw at hden_ne; dsimp only at hden_ne
    intro h; exact hden_ne (by linarith)
  have hinv_den : HasDerivWithinAt
      (fun y => ((p.τv + p.τu * a1 ^ 2 + p.τu * (y - p.β * a1) ^ 2 +
        p.τu * (a3y y - p.β * y) ^ 2 + p.τ1) * p.τδ⁻¹ +
        (1 + p.γ * p.τu * (a3y y - p.β * y)))⁻¹)
      (-((p.τu * (2 * (a2 - p.β * a1) * 1) + p.τu * (2 * (a3y a2 - p.β * a2) * (da3p - p.β))) * p.τδ⁻¹ +
        p.γ * p.τu * (da3p - p.β)) /
        ((p.τv + p.τu * a1 ^ 2 + p.τu * (a2 - p.β * a1) ^ 2 +
          p.τu * (a3y a2 - p.β * a2) ^ 2 + p.τ1) * p.τδ⁻¹ +
          (1 + p.γ * p.τu * (a3y a2 - p.β * a2))) ^ 2)
      (Set.Icc y0 y1) a2 :=
    by
      have h := (hasDerivAt_inv hden_ne').comp_hasDerivWithinAt a2 hden
      exact h.congr_deriv (by ring)
  have hfrac := hkap.fun_mul hinv_den
  have hF2 := (hfrac.const_sub 1).const_mul (p.γ * p.τ1)
  have hr2 := (hasDerivWithinAt_id a2 _).fun_sub hF2
  have hfun : (fun y => y - p.γ * p.τ1 * (1 - (p.τv + p.τu * a1 ^ 2 + p.τu * (y - p.β * a1) ^ 2 +
      p.τu * (a3y y - p.β * y) ^ 2 + p.τ1) * p.τδ⁻¹ *
      ((p.τv + p.τu * a1 ^ 2 + p.τu * (y - p.β * a1) ^ 2 +
        p.τu * (a3y y - p.β * y) ^ 2 + p.τ1) * p.τδ⁻¹ +
        (1 + p.γ * p.τu * (a3y y - p.β * y)))⁻¹)) =
      (fun y => r2Raw p a1 y (a3y y)) := by
    ext y; unfold r2Raw; dsimp only; ring_nf
  have hdrv : (1 - p.γ * p.τ1 * (0 - ((p.τu * (2 * (a2 - p.β * a1) * 1) +
        p.τu * (2 * (a3y a2 - p.β * a2) * (da3p - p.β))) * p.τδ⁻¹ *
        ((p.τv + p.τu * a1 ^ 2 + p.τu * (a2 - p.β * a1) ^ 2 +
          p.τu * (a3y a2 - p.β * a2) ^ 2 + p.τ1) * p.τδ⁻¹ +
          (1 + p.γ * p.τu * (a3y a2 - p.β * a2)))⁻¹ +
        (p.τv + p.τu * a1 ^ 2 + p.τu * (a2 - p.β * a1) ^ 2 +
          p.τu * (a3y a2 - p.β * a2) ^ 2 + p.τ1) * p.τδ⁻¹ *
        (-((p.τu * (2 * (a2 - p.β * a1) * 1) + p.τu * (2 * (a3y a2 - p.β * a2) * (da3p - p.β))) * p.τδ⁻¹ +
          p.γ * p.τu * (da3p - p.β)) /
          ((p.τv + p.τu * a1 ^ 2 + p.τu * (a2 - p.β * a1) ^ 2 +
            p.τu * (a3y a2 - p.β * a2) ^ 2 + p.τ1) * p.τδ⁻¹ +
            (1 + p.γ * p.τu * (a3y a2 - p.β * a2))) ^ 2)))) =
      dr2Raw p a1 a2 (a3y a2) := by
    exact r2_deriv_alg p.γ p.τ1 p.τu p.τδ (a2 - p.β * a1) (a3y a2 - p.β * a2)
      ((p.τv + p.τu * a1 ^ 2 + p.τu * (a2 - p.β * a1) ^ 2 +
        p.τu * (a3y a2 - p.β * a2) ^ 2 + p.τ1) * p.τδ⁻¹)
      (da3p - p.β) hden_ne'
  rw [← hfun, ← hdrv]
  simpa [zero_sub] using hr2

/-! ### Exact rational interval arithmetic (generated & verified by `norm_num`) -/






-- Witness 1: Footnote-23 Sol 2 (ρ₁ < ρ₂, refuting ρ₁ ≥ ρ₂ > 1 and Table 1)

set_option maxHeartbeats 800000 in
private lemma s2_f3_lo_op (a1 : ℝ) (a2 : ℝ)
    (hi_a1 : Iv.mem ⟨(14783999 / 50000000 : ℚ), (14784199 / 50000000 : ℚ)⟩ a1)
    (hi_a2 : Iv.mem ⟨(656623 / 1250000 : ℚ), (26264971 / 50000000 : ℚ)⟩ a2) :
    Iv.mem ⟨(-374936853 / 100000000000000 : ℚ), (-85294421 / 100000000000000 : ℚ)⟩ (((14176569 / 50000000 : ℝ) * ((10 : ℝ) + (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * (((14176569 / 50000000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ)))) - (((3 : ℝ) * (10 : ℝ)) * (1 / 10 : ℝ))) := by
  have h_c1 : Iv.mem ⟨(1 / 10 : ℚ), (1 / 10 : ℚ)⟩ (1 / 10 : ℝ) := Iv.mem_pt_r (1 / 10 : ℚ) (1 / 10 : ℝ) (by push_cast; norm_num)
  have h_c2 : Iv.mem ⟨(2 : ℚ), (2 : ℚ)⟩ (2 : ℝ) := Iv.mem_pt_r (2 : ℚ) (2 : ℝ) (by push_cast; norm_num)
  have h_c3 : Iv.mem ⟨(10 : ℚ), (10 : ℚ)⟩ (10 : ℝ) := Iv.mem_pt_r (10 : ℚ) (10 : ℝ) (by push_cast; norm_num)
  have h_c4 : Iv.mem ⟨(3 : ℚ), (3 : ℚ)⟩ (3 : ℝ) := Iv.mem_pt_r (3 : ℚ) (3 : ℝ) (by push_cast; norm_num)
  have h_c5 : Iv.mem ⟨(9 / 10 : ℚ), (9 / 10 : ℚ)⟩ (9 / 10 : ℝ) := Iv.mem_pt_r (9 / 10 : ℚ) (9 / 10 : ℝ) (by push_cast; norm_num)
  have h_c6 : Iv.mem ⟨(14176569 / 50000000 : ℚ), (14176569 / 50000000 : ℚ)⟩ (14176569 / 50000000 : ℝ) := Iv.mem_pt_r (14176569 / 50000000 : ℚ) (14176569 / 50000000 : ℝ) (by push_cast; norm_num)
  have h_m1 : Iv.mem ⟨(133055991 / 500000000 : ℚ), (133057791 / 500000000 : ℚ)⟩ ((9 / 10 : ℝ) * a1) := Iv.mem_mul_pp h_c5 hi_a1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s2 : Iv.mem ⟨(129591409 / 500000000 : ℚ), (129593719 / 500000000 : ℚ)⟩ (a2 - ((9 / 10 : ℝ) * a1)) := Iv.mem_sub_b hi_a2 h_m1 (by norm_num) (by norm_num)
  have h_m3 : Iv.mem ⟨(5909607 / 12500000 : ℚ), (236384739 / 500000000 : ℚ)⟩ ((9 / 10 : ℝ) * a2) := Iv.mem_mul_pp h_c5 hi_a2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s4 : Iv.mem ⟨(-94619049 / 500000000 : ℚ), (-9461859 / 50000000 : ℚ)⟩ ((14176569 / 50000000 : ℝ) - ((9 / 10 : ℝ) * a2)) := Iv.mem_sub_b h_c6 h_m3 (by norm_num) (by norm_num)
  have h_q5 : Iv.mem ⟨(1707551769 / 19531250000 : ℚ), (1748580320573 / 20000000000000 : ℚ)⟩ (a1 ^ 2) := Iv.mem_sq_nn hi_a1 (by norm_num) (by norm_num) (by norm_num)
  have h_m6 : Iv.mem ⟨(1707551769 / 9765625000 : ℚ), (1748580320573 / 10000000000000 : ℚ)⟩ ((2 : ℝ) * (a1 ^ 2)) := Iv.mem_mul_pp h_c2 h_q5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a7 : Iv.mem ⟨(2684114269 / 9765625000 : ℚ), (2748580320573 / 10000000000000 : ℚ)⟩ ((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) := Iv.mem_add_b h_c1 h_m6 (by norm_num) (by norm_num)
  have h_q8 : Iv.mem ⟨(3358786657321 / 50000000000000 : ℚ), (6717812801701 / 100000000000000 : ℚ)⟩ ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2) := Iv.mem_sq_nn h_s2 (by norm_num) (by norm_num) (by norm_num)
  have h_m9 : Iv.mem ⟨(3358786657321 / 25000000000000 : ℚ), (6717812801701 / 50000000000000 : ℚ)⟩ ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2)) := Iv.mem_mul_pp h_c2 h_q8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a10 : Iv.mem ⟨(10230119185961 / 25000000000000 : ℚ), (10230357202283 / 25000000000000 : ℚ)⟩ (((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) := Iv.mem_add_b h_a7 h_m9 (by norm_num) (by norm_num)
  have h_q11 : Iv.mem ⟨(716214205887 / 20000000000000 : ℚ), (1790552886733 / 50000000000000 : ℚ)⟩ (((14176569 / 50000000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2) := Iv.mem_sq_np h_s4 (by norm_num) (by norm_num) (by norm_num)
  have h_m12 : Iv.mem ⟨(716214205887 / 10000000000000 : ℚ), (1790552886733 / 25000000000000 : ℚ)⟩ ((2 : ℝ) * (((14176569 / 50000000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2)) := Iv.mem_mul_pp h_c2 h_q11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a13 : Iv.mem ⟨(24041309401357 / 50000000000000 : ℚ), (1502613761127 / 3125000000000 : ℚ)⟩ ((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * (((14176569 / 50000000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2))) := Iv.mem_add_b h_a10 h_m12 (by norm_num) (by norm_num)
  have h_a14 : Iv.mem ⟨(29041309401357 / 50000000000000 : ℚ), (1815113761127 / 3125000000000 : ℚ)⟩ (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * (((14176569 / 50000000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ)) := Iv.mem_add_b h_a13 h_c1 (by norm_num) (by norm_num)
  have h_a15 : Iv.mem ⟨(529041309401357 / 50000000000000 : ℚ), (33065113761127 / 3125000000000 : ℚ)⟩ ((10 : ℝ) + (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * (((14176569 / 50000000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ))) := Iv.mem_add_b h_c3 h_a14 (by norm_num) (by norm_num)
  have h_m16 : Iv.mem ⟨(299999625063147 / 100000000000000 : ℚ), (299999914705579 / 100000000000000 : ℚ)⟩ ((14176569 / 50000000 : ℝ) * ((10 : ℝ) + (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * (((14176569 / 50000000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ)))) := Iv.mem_mul_pp h_c6 h_a15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m17 : Iv.mem ⟨(30 : ℚ), (30 : ℚ)⟩ ((3 : ℝ) * (10 : ℝ)) := Iv.mem_mul_pp h_c4 h_c3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m18 : Iv.mem ⟨(3 : ℚ), (3 : ℚ)⟩ (((3 : ℝ) * (10 : ℝ)) * (1 / 10 : ℝ)) := Iv.mem_mul_pp h_m17 h_c1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s19 : Iv.mem ⟨(-374936853 / 100000000000000 : ℚ), (-85294421 / 100000000000000 : ℚ)⟩ (((14176569 / 50000000 : ℝ) * ((10 : ℝ) + (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * (((14176569 / 50000000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ)))) - (((3 : ℝ) * (10 : ℝ)) * (1 / 10 : ℝ))) := Iv.mem_sub_b h_m16 h_m18 (by norm_num) (by norm_num)
  exact h_s19
private lemma s2_f3_lo (a1 a2 : ℝ)
    (ha1 : Iv.mem ⟨(14783999 / 50000000 : ℚ), (14784199 / 50000000 : ℚ)⟩ a1)
    (ha2 : Iv.mem ⟨(656623 / 1250000 : ℚ), (26264971 / 50000000 : ℚ)⟩ a2) :
    f3T23Z fn23Params a1 a2 (14176569 / 50000000 : ℚ) < 0 := by
  have h := s2_f3_lo_op a1 a2 ha1 ha2
  unfold f3T23Z fn23Params; dsimp only; push_cast
  exact lt_of_le_of_lt h.2 (by norm_num)

set_option maxHeartbeats 800000 in
private lemma s2_f3_hi_op (a1 : ℝ) (a2 : ℝ)
    (hi_a1 : Iv.mem ⟨(14783999 / 50000000 : ℚ), (14784199 / 50000000 : ℚ)⟩ a1)
    (hi_a2 : Iv.mem ⟨(656623 / 1250000 : ℚ), (26264971 / 50000000 : ℚ)⟩ a2) :
    Iv.mem ⟨(5073517 / 6250000000000 : ℚ), (92704777 / 25000000000000 : ℚ)⟩ (((14176591 / 50000000 : ℝ) * ((10 : ℝ) + (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * (((14176591 / 50000000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ)))) - (((3 : ℝ) * (10 : ℝ)) * (1 / 10 : ℝ))) := by
  have h_c1 : Iv.mem ⟨(1 / 10 : ℚ), (1 / 10 : ℚ)⟩ (1 / 10 : ℝ) := Iv.mem_pt_r (1 / 10 : ℚ) (1 / 10 : ℝ) (by push_cast; norm_num)
  have h_c2 : Iv.mem ⟨(2 : ℚ), (2 : ℚ)⟩ (2 : ℝ) := Iv.mem_pt_r (2 : ℚ) (2 : ℝ) (by push_cast; norm_num)
  have h_c3 : Iv.mem ⟨(10 : ℚ), (10 : ℚ)⟩ (10 : ℝ) := Iv.mem_pt_r (10 : ℚ) (10 : ℝ) (by push_cast; norm_num)
  have h_c4 : Iv.mem ⟨(3 : ℚ), (3 : ℚ)⟩ (3 : ℝ) := Iv.mem_pt_r (3 : ℚ) (3 : ℝ) (by push_cast; norm_num)
  have h_c5 : Iv.mem ⟨(9 / 10 : ℚ), (9 / 10 : ℚ)⟩ (9 / 10 : ℝ) := Iv.mem_pt_r (9 / 10 : ℚ) (9 / 10 : ℝ) (by push_cast; norm_num)
  have h_c6 : Iv.mem ⟨(14176591 / 50000000 : ℚ), (14176591 / 50000000 : ℚ)⟩ (14176591 / 50000000 : ℝ) := Iv.mem_pt_r (14176591 / 50000000 : ℚ) (14176591 / 50000000 : ℝ) (by push_cast; norm_num)
  have h_m1 : Iv.mem ⟨(133055991 / 500000000 : ℚ), (133057791 / 500000000 : ℚ)⟩ ((9 / 10 : ℝ) * a1) := Iv.mem_mul_pp h_c5 hi_a1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s2 : Iv.mem ⟨(129591409 / 500000000 : ℚ), (129593719 / 500000000 : ℚ)⟩ (a2 - ((9 / 10 : ℝ) * a1)) := Iv.mem_sub_b hi_a2 h_m1 (by norm_num) (by norm_num)
  have h_m3 : Iv.mem ⟨(5909607 / 12500000 : ℚ), (236384739 / 500000000 : ℚ)⟩ ((9 / 10 : ℝ) * a2) := Iv.mem_mul_pp h_c5 hi_a2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s4 : Iv.mem ⟨(-94618829 / 500000000 : ℚ), (-9461837 / 50000000 : ℚ)⟩ ((14176591 / 50000000 : ℝ) - ((9 / 10 : ℝ) * a2)) := Iv.mem_sub_b h_c6 h_m3 (by norm_num) (by norm_num)
  have h_q5 : Iv.mem ⟨(1707551769 / 19531250000 : ℚ), (1748580320573 / 20000000000000 : ℚ)⟩ (a1 ^ 2) := Iv.mem_sq_nn hi_a1 (by norm_num) (by norm_num) (by norm_num)
  have h_m6 : Iv.mem ⟨(1707551769 / 9765625000 : ℚ), (1748580320573 / 10000000000000 : ℚ)⟩ ((2 : ℝ) * (a1 ^ 2)) := Iv.mem_mul_pp h_c2 h_q5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a7 : Iv.mem ⟨(2684114269 / 9765625000 : ℚ), (2748580320573 / 10000000000000 : ℚ)⟩ ((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) := Iv.mem_add_b h_c1 h_m6 (by norm_num) (by norm_num)
  have h_q8 : Iv.mem ⟨(3358786657321 / 50000000000000 : ℚ), (6717812801701 / 100000000000000 : ℚ)⟩ ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2) := Iv.mem_sq_nn h_s2 (by norm_num) (by norm_num) (by norm_num)
  have h_m9 : Iv.mem ⟨(3358786657321 / 25000000000000 : ℚ), (6717812801701 / 50000000000000 : ℚ)⟩ ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2)) := Iv.mem_mul_pp h_c2 h_q8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a10 : Iv.mem ⟨(10230119185961 / 25000000000000 : ℚ), (10230357202283 / 25000000000000 : ℚ)⟩ (((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) := Iv.mem_add_b h_a7 h_m9 (by norm_num) (by norm_num)
  have h_q11 : Iv.mem ⟨(1790527188291 / 50000000000000 : ℚ), (3581089120533 / 100000000000000 : ℚ)⟩ (((14176591 / 50000000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2) := Iv.mem_sq_np h_s4 (by norm_num) (by norm_num) (by norm_num)
  have h_m12 : Iv.mem ⟨(1790527188291 / 25000000000000 : ℚ), (3581089120533 / 50000000000000 : ℚ)⟩ ((2 : ℝ) * (((14176591 / 50000000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2)) := Iv.mem_mul_pp h_c2 h_q11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a13 : Iv.mem ⟨(3005161593563 / 6250000000000 : ℚ), (24041803525099 / 50000000000000 : ℚ)⟩ ((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * (((14176591 / 50000000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2))) := Iv.mem_add_b h_a10 h_m12 (by norm_num) (by norm_num)
  have h_a14 : Iv.mem ⟨(3630161593563 / 6250000000000 : ℚ), (29041803525099 / 50000000000000 : ℚ)⟩ (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * (((14176591 / 50000000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ)) := Iv.mem_add_b h_a13 h_c1 (by norm_num) (by norm_num)
  have h_a15 : Iv.mem ⟨(66130161593563 / 6250000000000 : ℚ), (529041803525099 / 50000000000000 : ℚ)⟩ ((10 : ℝ) + (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * (((14176591 / 50000000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ))) := Iv.mem_add_b h_c3 h_a14 (by norm_num) (by norm_num)
  have h_m16 : Iv.mem ⟨(18750005073517 / 6250000000000 : ℚ), (75000092704777 / 25000000000000 : ℚ)⟩ ((14176591 / 50000000 : ℝ) * ((10 : ℝ) + (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * (((14176591 / 50000000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ)))) := Iv.mem_mul_pp h_c6 h_a15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m17 : Iv.mem ⟨(30 : ℚ), (30 : ℚ)⟩ ((3 : ℝ) * (10 : ℝ)) := Iv.mem_mul_pp h_c4 h_c3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m18 : Iv.mem ⟨(3 : ℚ), (3 : ℚ)⟩ (((3 : ℝ) * (10 : ℝ)) * (1 / 10 : ℝ)) := Iv.mem_mul_pp h_m17 h_c1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s19 : Iv.mem ⟨(5073517 / 6250000000000 : ℚ), (92704777 / 25000000000000 : ℚ)⟩ (((14176591 / 50000000 : ℝ) * ((10 : ℝ) + (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * (((14176591 / 50000000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ)))) - (((3 : ℝ) * (10 : ℝ)) * (1 / 10 : ℝ))) := Iv.mem_sub_b h_m16 h_m18 (by norm_num) (by norm_num)
  exact h_s19
private lemma s2_f3_hi (a1 a2 : ℝ)
    (ha1 : Iv.mem ⟨(14783999 / 50000000 : ℚ), (14784199 / 50000000 : ℚ)⟩ a1)
    (ha2 : Iv.mem ⟨(656623 / 1250000 : ℚ), (26264971 / 50000000 : ℚ)⟩ a2) :
    0 < f3T23Z fn23Params a1 a2 (14176591 / 50000000 : ℚ) := by
  have h := s2_f3_hi_op a1 a2 ha1 ha2
  unfold f3T23Z fn23Params; dsimp only; push_cast
  exact lt_of_lt_of_le (by norm_num) h.1

set_option maxHeartbeats 800000 in
private lemma s2_r2_lo_op (a1 : ℝ) (a3 : ℝ)
    (hi_a1 : Iv.mem ⟨(14783999 / 50000000 : ℚ), (14784199 / 50000000 : ℚ)⟩ a1)
    (hi_a3 : Iv.mem ⟨(14176569 / 50000000 : ℚ), (14176591 / 50000000 : ℚ)⟩ a3) :
    Iv.mem ⟨(-59109349 / 4000000000000 : ℚ), (-55586899 / 50000000000000 : ℚ)⟩ ((656623 / 1250000 : ℝ) - (((3 : ℝ) * (1 / 10 : ℝ)) * ((1 : ℝ) - (((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((656623 / 1250000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (656623 / 1250000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) * ((((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((656623 / 1250000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (656623 / 1250000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (656623 / 1250000 : ℝ)))))⁻¹))))) := by
  have h_c1 : Iv.mem ⟨(1 / 10 : ℚ), (1 / 10 : ℚ)⟩ (1 / 10 : ℝ) := Iv.mem_pt_r (1 / 10 : ℚ) (1 / 10 : ℝ) (by push_cast; norm_num)
  have h_c2 : Iv.mem ⟨(2 : ℚ), (2 : ℚ)⟩ (2 : ℝ) := Iv.mem_pt_r (2 : ℚ) (2 : ℝ) (by push_cast; norm_num)
  have h_c3 : Iv.mem ⟨(10 : ℚ), (10 : ℚ)⟩ (10 : ℝ) := Iv.mem_pt_r (10 : ℚ) (10 : ℝ) (by push_cast; norm_num)
  have h_c4 : Iv.mem ⟨(3 : ℚ), (3 : ℚ)⟩ (3 : ℝ) := Iv.mem_pt_r (3 : ℚ) (3 : ℝ) (by push_cast; norm_num)
  have h_c5 : Iv.mem ⟨(9 / 10 : ℚ), (9 / 10 : ℚ)⟩ (9 / 10 : ℝ) := Iv.mem_pt_r (9 / 10 : ℚ) (9 / 10 : ℝ) (by push_cast; norm_num)
  have h_c6 : Iv.mem ⟨(1 : ℚ), (1 : ℚ)⟩ (1 : ℝ) := Iv.mem_pt_r (1 : ℚ) (1 : ℝ) (by push_cast; norm_num)
  have h_c7 : Iv.mem ⟨(656623 / 1250000 : ℚ), (656623 / 1250000 : ℚ)⟩ (656623 / 1250000 : ℝ) := Iv.mem_pt_r (656623 / 1250000 : ℚ) (656623 / 1250000 : ℝ) (by push_cast; norm_num)
  have h_m1 : Iv.mem ⟨(133055991 / 500000000 : ℚ), (133057791 / 500000000 : ℚ)⟩ ((9 / 10 : ℝ) * a1) := Iv.mem_mul_pp h_c5 hi_a1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s2 : Iv.mem ⟨(129591409 / 500000000 : ℚ), (129593209 / 500000000 : ℚ)⟩ ((656623 / 1250000 : ℝ) - ((9 / 10 : ℝ) * a1)) := Iv.mem_sub_b h_c7 h_m1 (by norm_num) (by norm_num)
  have h_m3 : Iv.mem ⟨(5909607 / 12500000 : ℚ), (5909607 / 12500000 : ℚ)⟩ ((9 / 10 : ℝ) * (656623 / 1250000 : ℝ)) := Iv.mem_mul_pp h_c5 h_c7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s4 : Iv.mem ⟨(-9461859 / 50000000 : ℚ), (-9461837 / 50000000 : ℚ)⟩ (a3 - ((9 / 10 : ℝ) * (656623 / 1250000 : ℝ))) := Iv.mem_sub_b hi_a3 h_m3 (by norm_num) (by norm_num)
  have h_q5 : Iv.mem ⟨(1707551769 / 19531250000 : ℚ), (1748580320573 / 20000000000000 : ℚ)⟩ (a1 ^ 2) := Iv.mem_sq_nn hi_a1 (by norm_num) (by norm_num) (by norm_num)
  have h_m6 : Iv.mem ⟨(1707551769 / 9765625000 : ℚ), (1748580320573 / 10000000000000 : ℚ)⟩ ((2 : ℝ) * (a1 ^ 2)) := Iv.mem_mul_pp h_c2 h_q5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a7 : Iv.mem ⟨(2684114269 / 9765625000 : ℚ), (2748580320573 / 10000000000000 : ℚ)⟩ ((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) := Iv.mem_add_b h_c1 h_m6 (by norm_num) (by norm_num)
  have h_q8 : Iv.mem ⟨(3358786657321 / 50000000000000 : ℚ), (419859995473 / 6250000000000 : ℚ)⟩ (((656623 / 1250000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2) := Iv.mem_sq_nn h_s2 (by norm_num) (by norm_num) (by norm_num)
  have h_m9 : Iv.mem ⟨(3358786657321 / 25000000000000 : ℚ), (419859995473 / 3125000000000 : ℚ)⟩ ((2 : ℝ) * (((656623 / 1250000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2)) := Iv.mem_mul_pp h_c2 h_q8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a10 : Iv.mem ⟨(10230119185961 / 25000000000000 : ℚ), (20460661530433 / 50000000000000 : ℚ)⟩ (((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((656623 / 1250000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) := Iv.mem_add_b h_a7 h_m9 (by norm_num) (by norm_num)
  have h_q11 : Iv.mem ⟨(1790527188291 / 50000000000000 : ℚ), (895267757359 / 25000000000000 : ℚ)⟩ ((a3 - ((9 / 10 : ℝ) * (656623 / 1250000 : ℝ))) ^ 2) := Iv.mem_sq_np h_s4 (by norm_num) (by norm_num) (by norm_num)
  have h_m12 : Iv.mem ⟨(1790527188291 / 25000000000000 : ℚ), (895267757359 / 12500000000000 : ℚ)⟩ ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (656623 / 1250000 : ℝ))) ^ 2)) := Iv.mem_mul_pp h_c2 h_q11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a13 : Iv.mem ⟨(3005161593563 / 6250000000000 : ℚ), (24041732559869 / 50000000000000 : ℚ)⟩ ((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((656623 / 1250000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (656623 / 1250000 : ℝ))) ^ 2))) := Iv.mem_add_b h_a10 h_m12 (by norm_num) (by norm_num)
  have h_a14 : Iv.mem ⟨(3630161593563 / 6250000000000 : ℚ), (29041732559869 / 50000000000000 : ℚ)⟩ (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((656623 / 1250000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (656623 / 1250000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) := Iv.mem_add_b h_a13 h_c1 (by norm_num) (by norm_num)
  have h_i15 : Iv.mem ⟨(1 / 10 : ℚ), (1 / 10 : ℚ)⟩ ((10 : ℝ)⁻¹) := Iv.mem_inv_pos_b h_c3 (by norm_num) (by norm_num) (by norm_num)
  have h_m16 : Iv.mem ⟨(58082585497 / 1000000000000 : ℚ), (2904173255987 / 50000000000000 : ℚ)⟩ ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((656623 / 1250000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (656623 / 1250000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) := Iv.mem_mul_pp h_a14 h_i15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a17 : Iv.mem ⟨(1058082585497 / 1000000000000 : ℚ), (52904173255987 / 50000000000000 : ℚ)⟩ ((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((656623 / 1250000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (656623 / 1250000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) := Iv.mem_add_b h_c6 h_m16 (by norm_num) (by norm_num)
  have h_m18 : Iv.mem ⟨(6 : ℚ), (6 : ℚ)⟩ ((3 : ℝ) * (2 : ℝ)) := Iv.mem_mul_pp h_c4 h_c2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m19 : Iv.mem ⟨(-28385577 / 25000000 : ℚ), (-28385511 / 25000000 : ℚ)⟩ (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (656623 / 1250000 : ℝ)))) := Iv.mem_mul_pn h_m18 h_s4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a20 : Iv.mem ⟨(-77340494503 / 1000000000000 : ℚ), (-3866848744013 / 50000000000000 : ℚ)⟩ (((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((656623 / 1250000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (656623 / 1250000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (656623 / 1250000 : ℝ))))) := Iv.mem_add_b h_a17 h_m19 (by norm_num) (by norm_num)
  have h_m21 : Iv.mem ⟨(3 / 10 : ℚ), (3 / 10 : ℚ)⟩ ((3 : ℝ) * (1 / 10 : ℝ)) := Iv.mem_mul_pp h_c4 h_c1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i22 : Iv.mem ⟨(-161630320029373 / 12500000000000 : ℚ), (-258596743252323 / 20000000000000 : ℚ)⟩ ((((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((656623 / 1250000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (656623 / 1250000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (656623 / 1250000 : ℝ)))))⁻¹) := Iv.mem_inv_neg_b h_a20 (by norm_num) (by norm_num) (by norm_num)
  have h_m23 : Iv.mem ⟨(-75104392445749 / 100000000000000 : ℚ), (-37549918622997 / 50000000000000 : ℚ)⟩ (((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((656623 / 1250000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (656623 / 1250000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) * ((((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((656623 / 1250000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (656623 / 1250000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (656623 / 1250000 : ℝ)))))⁻¹)) := Iv.mem_mul_pn h_m16 h_i22 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s24 : Iv.mem ⟨(87549918622997 / 50000000000000 : ℚ), (175104392445749 / 100000000000000 : ℚ)⟩ ((1 : ℝ) - (((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((656623 / 1250000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (656623 / 1250000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) * ((((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((656623 / 1250000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (656623 / 1250000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (656623 / 1250000 : ℝ)))))⁻¹))) := Iv.mem_sub_b h_c6 h_m23 (by norm_num) (by norm_num)
  have h_m25 : Iv.mem ⟨(26264975586899 / 50000000000000 : ℚ), (2101252709349 / 4000000000000 : ℚ)⟩ (((3 : ℝ) * (1 / 10 : ℝ)) * ((1 : ℝ) - (((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((656623 / 1250000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (656623 / 1250000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) * ((((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((656623 / 1250000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (656623 / 1250000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (656623 / 1250000 : ℝ)))))⁻¹)))) := Iv.mem_mul_pp h_m21 h_s24 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s26 : Iv.mem ⟨(-59109349 / 4000000000000 : ℚ), (-55586899 / 50000000000000 : ℚ)⟩ ((656623 / 1250000 : ℝ) - (((3 : ℝ) * (1 / 10 : ℝ)) * ((1 : ℝ) - (((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((656623 / 1250000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (656623 / 1250000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) * ((((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((656623 / 1250000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (656623 / 1250000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (656623 / 1250000 : ℝ)))))⁻¹))))) := Iv.mem_sub_b h_c7 h_m25 (by norm_num) (by norm_num)
  exact h_s26
private lemma s2_r2_lo (a1 a3 : ℝ)
    (ha1 : Iv.mem ⟨(14783999 / 50000000 : ℚ), (14784199 / 50000000 : ℚ)⟩ a1)
    (ha3 : Iv.mem ⟨(14176569 / 50000000 : ℚ), (14176591 / 50000000 : ℚ)⟩ a3) :
    r2Raw fn23Params a1 (656623 / 1250000 : ℚ) a3 < 0 := by
  have h := s2_r2_lo_op a1 a3 ha1 ha3
  unfold r2Raw fn23Params; dsimp only; push_cast
  exact lt_of_le_of_lt h.2 (by norm_num)

set_option maxHeartbeats 800000 in
private lemma s2_r2_hi_op (a1 : ℝ) (a3 : ℝ)
    (hi_a1 : Iv.mem ⟨(14783999 / 50000000 : ℚ), (14784199 / 50000000 : ℚ)⟩ a1)
    (hi_a3 : Iv.mem ⟨(14176569 / 50000000 : ℚ), (14176591 / 50000000 : ℚ)⟩ a3) :
    Iv.mem ⟨(109832277 / 100000000000000 : ℚ), (147623149 / 10000000000000 : ℚ)⟩ ((26264971 / 50000000 : ℝ) - (((3 : ℝ) * (1 / 10 : ℝ)) * ((1 : ℝ) - (((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((26264971 / 50000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (26264971 / 50000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) * ((((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((26264971 / 50000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (26264971 / 50000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (26264971 / 50000000 : ℝ)))))⁻¹))))) := by
  have h_c1 : Iv.mem ⟨(1 / 10 : ℚ), (1 / 10 : ℚ)⟩ (1 / 10 : ℝ) := Iv.mem_pt_r (1 / 10 : ℚ) (1 / 10 : ℝ) (by push_cast; norm_num)
  have h_c2 : Iv.mem ⟨(2 : ℚ), (2 : ℚ)⟩ (2 : ℝ) := Iv.mem_pt_r (2 : ℚ) (2 : ℝ) (by push_cast; norm_num)
  have h_c3 : Iv.mem ⟨(10 : ℚ), (10 : ℚ)⟩ (10 : ℝ) := Iv.mem_pt_r (10 : ℚ) (10 : ℝ) (by push_cast; norm_num)
  have h_c4 : Iv.mem ⟨(3 : ℚ), (3 : ℚ)⟩ (3 : ℝ) := Iv.mem_pt_r (3 : ℚ) (3 : ℝ) (by push_cast; norm_num)
  have h_c5 : Iv.mem ⟨(9 / 10 : ℚ), (9 / 10 : ℚ)⟩ (9 / 10 : ℝ) := Iv.mem_pt_r (9 / 10 : ℚ) (9 / 10 : ℝ) (by push_cast; norm_num)
  have h_c6 : Iv.mem ⟨(1 : ℚ), (1 : ℚ)⟩ (1 : ℝ) := Iv.mem_pt_r (1 : ℚ) (1 : ℝ) (by push_cast; norm_num)
  have h_c7 : Iv.mem ⟨(26264971 / 50000000 : ℚ), (26264971 / 50000000 : ℚ)⟩ (26264971 / 50000000 : ℝ) := Iv.mem_pt_r (26264971 / 50000000 : ℚ) (26264971 / 50000000 : ℝ) (by push_cast; norm_num)
  have h_m1 : Iv.mem ⟨(133055991 / 500000000 : ℚ), (133057791 / 500000000 : ℚ)⟩ ((9 / 10 : ℝ) * a1) := Iv.mem_mul_pp h_c5 hi_a1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s2 : Iv.mem ⟨(129591919 / 500000000 : ℚ), (129593719 / 500000000 : ℚ)⟩ ((26264971 / 50000000 : ℝ) - ((9 / 10 : ℝ) * a1)) := Iv.mem_sub_b h_c7 h_m1 (by norm_num) (by norm_num)
  have h_m3 : Iv.mem ⟨(236384739 / 500000000 : ℚ), (236384739 / 500000000 : ℚ)⟩ ((9 / 10 : ℝ) * (26264971 / 50000000 : ℝ)) := Iv.mem_mul_pp h_c5 h_c7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s4 : Iv.mem ⟨(-94619049 / 500000000 : ℚ), (-94618829 / 500000000 : ℚ)⟩ (a3 - ((9 / 10 : ℝ) * (26264971 / 50000000 : ℝ))) := Iv.mem_sub_b hi_a3 h_m3 (by norm_num) (by norm_num)
  have h_q5 : Iv.mem ⟨(1707551769 / 19531250000 : ℚ), (1748580320573 / 20000000000000 : ℚ)⟩ (a1 ^ 2) := Iv.mem_sq_nn hi_a1 (by norm_num) (by norm_num) (by norm_num)
  have h_m6 : Iv.mem ⟨(1707551769 / 9765625000 : ℚ), (1748580320573 / 10000000000000 : ℚ)⟩ ((2 : ℝ) * (a1 ^ 2)) := Iv.mem_mul_pp h_c2 h_q5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a7 : Iv.mem ⟨(2684114269 / 9765625000 : ℚ), (2748580320573 / 10000000000000 : ℚ)⟩ ((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) := Iv.mem_add_b h_c1 h_m6 (by norm_num) (by norm_num)
  have h_q8 : Iv.mem ⟨(6717626188041 / 100000000000000 : ℚ), (6717812801701 / 100000000000000 : ℚ)⟩ (((26264971 / 50000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2) := Iv.mem_sq_nn h_s2 (by norm_num) (by norm_num) (by norm_num)
  have h_m9 : Iv.mem ⟨(6717626188041 / 50000000000000 : ℚ), (6717812801701 / 50000000000000 : ℚ)⟩ ((2 : ℝ) * (((26264971 / 50000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2)) := Iv.mem_mul_pp h_c2 h_q8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a10 : Iv.mem ⟨(20460291245321 / 50000000000000 : ℚ), (10230357202283 / 25000000000000 : ℚ)⟩ (((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((26264971 / 50000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) := Iv.mem_add_b h_a7 h_m9 (by norm_num) (by norm_num)
  have h_q11 : Iv.mem ⟨(895272280133 / 25000000000000 : ℚ), (1790552886733 / 50000000000000 : ℚ)⟩ ((a3 - ((9 / 10 : ℝ) * (26264971 / 50000000 : ℝ))) ^ 2) := Iv.mem_sq_np h_s4 (by norm_num) (by norm_num) (by norm_num)
  have h_m12 : Iv.mem ⟨(895272280133 / 12500000000000 : ℚ), (1790552886733 / 25000000000000 : ℚ)⟩ ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (26264971 / 50000000 : ℝ))) ^ 2)) := Iv.mem_mul_pp h_c2 h_q11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a13 : Iv.mem ⟨(24041380365853 / 50000000000000 : ℚ), (1502613761127 / 3125000000000 : ℚ)⟩ ((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((26264971 / 50000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (26264971 / 50000000 : ℝ))) ^ 2))) := Iv.mem_add_b h_a10 h_m12 (by norm_num) (by norm_num)
  have h_a14 : Iv.mem ⟨(29041380365853 / 50000000000000 : ℚ), (1815113761127 / 3125000000000 : ℚ)⟩ (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((26264971 / 50000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (26264971 / 50000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) := Iv.mem_add_b h_a13 h_c1 (by norm_num) (by norm_num)
  have h_i15 : Iv.mem ⟨(1 / 10 : ℚ), (1 / 10 : ℚ)⟩ ((10 : ℝ)⁻¹) := Iv.mem_inv_pos_b h_c3 (by norm_num) (by norm_num) (by norm_num)
  have h_m16 : Iv.mem ⟨(580827607317 / 10000000000000 : ℚ), (5808364035607 / 100000000000000 : ℚ)⟩ ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((26264971 / 50000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (26264971 / 50000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) := Iv.mem_mul_pp h_a14 h_i15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a17 : Iv.mem ⟨(10580827607317 / 10000000000000 : ℚ), (105808364035607 / 100000000000000 : ℚ)⟩ ((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((26264971 / 50000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (26264971 / 50000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) := Iv.mem_add_b h_c6 h_m16 (by norm_num) (by norm_num)
  have h_m18 : Iv.mem ⟨(6 : ℚ), (6 : ℚ)⟩ ((3 : ℝ) * (2 : ℝ)) := Iv.mem_mul_pp h_c4 h_c2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m19 : Iv.mem ⟨(-283857147 / 250000000 : ℚ), (-283856487 / 250000000 : ℚ)⟩ (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (26264971 / 50000000 : ℝ)))) := Iv.mem_mul_pn h_m18 h_s4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a20 : Iv.mem ⟨(-773458272683 / 10000000000000 : ℚ), (-7734230764393 / 100000000000000 : ℚ)⟩ (((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((26264971 / 50000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (26264971 / 50000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (26264971 / 50000000 : ℝ))))) := Iv.mem_add_b h_a17 h_m19 (by norm_num) (by norm_num)
  have h_m21 : Iv.mem ⟨(3 / 10 : ℚ), (3 / 10 : ℚ)⟩ ((3 : ℝ) * (1 / 10 : ℝ)) := Iv.mem_mul_pp h_c4 h_c1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i22 : Iv.mem ⟨(-51718136190289 / 4000000000000 : ℚ), (-1292894568870747 / 100000000000000 : ℚ)⟩ ((((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((26264971 / 50000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (26264971 / 50000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (26264971 / 50000000 : ℝ)))))⁻¹) := Iv.mem_inv_neg_b h_a20 (by norm_num) (by norm_num) (by norm_num)
  have h_m23 : Iv.mem ⟨(-3003977622363 / 4000000000000 : ℚ), (-37547442947517 / 50000000000000 : ℚ)⟩ (((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((26264971 / 50000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (26264971 / 50000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) * ((((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((26264971 / 50000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (26264971 / 50000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (26264971 / 50000000 : ℝ)))))⁻¹)) := Iv.mem_mul_pn h_m16 h_i22 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s24 : Iv.mem ⟨(87547442947517 / 50000000000000 : ℚ), (7003977622363 / 4000000000000 : ℚ)⟩ ((1 : ℝ) - (((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((26264971 / 50000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (26264971 / 50000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) * ((((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((26264971 / 50000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (26264971 / 50000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (26264971 / 50000000 : ℝ)))))⁻¹))) := Iv.mem_sub_b h_c6 h_m23 (by norm_num) (by norm_num)
  have h_m25 : Iv.mem ⟨(5252846576851 / 10000000000000 : ℚ), (52529832167723 / 100000000000000 : ℚ)⟩ (((3 : ℝ) * (1 / 10 : ℝ)) * ((1 : ℝ) - (((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((26264971 / 50000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (26264971 / 50000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) * ((((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((26264971 / 50000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (26264971 / 50000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (26264971 / 50000000 : ℝ)))))⁻¹)))) := Iv.mem_mul_pp h_m21 h_s24 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s26 : Iv.mem ⟨(109832277 / 100000000000000 : ℚ), (147623149 / 10000000000000 : ℚ)⟩ ((26264971 / 50000000 : ℝ) - (((3 : ℝ) * (1 / 10 : ℝ)) * ((1 : ℝ) - (((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((26264971 / 50000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (26264971 / 50000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) * ((((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((26264971 / 50000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (26264971 / 50000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (26264971 / 50000000 : ℝ)))))⁻¹))))) := Iv.mem_sub_b h_c7 h_m25 (by norm_num) (by norm_num)
  exact h_s26
private lemma s2_r2_hi (a1 a3 : ℝ)
    (ha1 : Iv.mem ⟨(14783999 / 50000000 : ℚ), (14784199 / 50000000 : ℚ)⟩ a1)
    (ha3 : Iv.mem ⟨(14176569 / 50000000 : ℚ), (14176591 / 50000000 : ℚ)⟩ a3) :
    0 < r2Raw fn23Params a1 (26264971 / 50000000 : ℚ) a3 := by
  have h := s2_r2_hi_op a1 a3 ha1 ha3
  unfold r2Raw fn23Params; dsimp only; push_cast
  exact lt_of_lt_of_le (by norm_num) h.1

set_option maxHeartbeats 800000 in
private lemma s2dr_d1 (a1 : ℝ) (a2 : ℝ) (a3 : ℝ)
    (hi_a1 : Iv.mem ⟨(14783999 / 50000000 : ℚ), (14784199 / 50000000 : ℚ)⟩ a1)
    (hi_a2 : Iv.mem ⟨(656623 / 1250000 : ℚ), (26264971 / 50000000 : ℚ)⟩ a2)
    (hi_a3 : Iv.mem ⟨(14176569 / 50000000 : ℚ), (14176591 / 50000000 : ℚ)⟩ a3) :
    Iv.mem ⟨(129591409 / 500000000 : ℚ), (129593719 / 500000000 : ℚ)⟩ (a2 - ((9 / 10 : ℝ) * a1)) ∧
    Iv.mem ⟨(-94619049 / 500000000 : ℚ), (-9461837 / 50000000 : ℚ)⟩ (a3 - ((9 / 10 : ℝ) * a2)) ∧
    Iv.mem ⟨(3630161593563 / 6250000000000 : ℚ), (1815113761127 / 3125000000000 : ℚ)⟩ (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ)) ∧
    Iv.mem ⟨(58082585497 / 1000000000000 : ℚ), (5808364035607 / 100000000000000 : ℚ)⟩ ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) := by
  have h_c1 : Iv.mem ⟨(1 / 10 : ℚ), (1 / 10 : ℚ)⟩ (1 / 10 : ℝ) := Iv.mem_pt_r (1 / 10 : ℚ) (1 / 10 : ℝ) (by push_cast; norm_num)
  have h_c2 : Iv.mem ⟨(2 : ℚ), (2 : ℚ)⟩ (2 : ℝ) := Iv.mem_pt_r (2 : ℚ) (2 : ℝ) (by push_cast; norm_num)
  have h_c3 : Iv.mem ⟨(10 : ℚ), (10 : ℚ)⟩ (10 : ℝ) := Iv.mem_pt_r (10 : ℚ) (10 : ℝ) (by push_cast; norm_num)
  have h_c4 : Iv.mem ⟨(9 / 10 : ℚ), (9 / 10 : ℚ)⟩ (9 / 10 : ℝ) := Iv.mem_pt_r (9 / 10 : ℚ) (9 / 10 : ℝ) (by push_cast; norm_num)
  have h_m1 : Iv.mem ⟨(133055991 / 500000000 : ℚ), (133057791 / 500000000 : ℚ)⟩ ((9 / 10 : ℝ) * a1) := Iv.mem_mul_pp h_c4 hi_a1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s2 : Iv.mem ⟨(129591409 / 500000000 : ℚ), (129593719 / 500000000 : ℚ)⟩ (a2 - ((9 / 10 : ℝ) * a1)) := Iv.mem_sub_b hi_a2 h_m1 (by norm_num) (by norm_num)
  have h_m3 : Iv.mem ⟨(5909607 / 12500000 : ℚ), (236384739 / 500000000 : ℚ)⟩ ((9 / 10 : ℝ) * a2) := Iv.mem_mul_pp h_c4 hi_a2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s4 : Iv.mem ⟨(-94619049 / 500000000 : ℚ), (-9461837 / 50000000 : ℚ)⟩ (a3 - ((9 / 10 : ℝ) * a2)) := Iv.mem_sub_b hi_a3 h_m3 (by norm_num) (by norm_num)
  have h_q5 : Iv.mem ⟨(1707551769 / 19531250000 : ℚ), (1748580320573 / 20000000000000 : ℚ)⟩ (a1 ^ 2) := Iv.mem_sq_nn hi_a1 (by norm_num) (by norm_num) (by norm_num)
  have h_m6 : Iv.mem ⟨(1707551769 / 9765625000 : ℚ), (1748580320573 / 10000000000000 : ℚ)⟩ ((2 : ℝ) * (a1 ^ 2)) := Iv.mem_mul_pp h_c2 h_q5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a7 : Iv.mem ⟨(2684114269 / 9765625000 : ℚ), (2748580320573 / 10000000000000 : ℚ)⟩ ((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) := Iv.mem_add_b h_c1 h_m6 (by norm_num) (by norm_num)
  have h_q8 : Iv.mem ⟨(3358786657321 / 50000000000000 : ℚ), (6717812801701 / 100000000000000 : ℚ)⟩ ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2) := Iv.mem_sq_nn h_s2 (by norm_num) (by norm_num) (by norm_num)
  have h_m9 : Iv.mem ⟨(3358786657321 / 25000000000000 : ℚ), (6717812801701 / 50000000000000 : ℚ)⟩ ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2)) := Iv.mem_mul_pp h_c2 h_q8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a10 : Iv.mem ⟨(10230119185961 / 25000000000000 : ℚ), (10230357202283 / 25000000000000 : ℚ)⟩ (((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) := Iv.mem_add_b h_a7 h_m9 (by norm_num) (by norm_num)
  have h_q11 : Iv.mem ⟨(1790527188291 / 50000000000000 : ℚ), (1790552886733 / 50000000000000 : ℚ)⟩ ((a3 - ((9 / 10 : ℝ) * a2)) ^ 2) := Iv.mem_sq_np h_s4 (by norm_num) (by norm_num) (by norm_num)
  have h_m12 : Iv.mem ⟨(1790527188291 / 25000000000000 : ℚ), (1790552886733 / 25000000000000 : ℚ)⟩ ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * a2)) ^ 2)) := Iv.mem_mul_pp h_c2 h_q11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a13 : Iv.mem ⟨(3005161593563 / 6250000000000 : ℚ), (1502613761127 / 3125000000000 : ℚ)⟩ ((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * a2)) ^ 2))) := Iv.mem_add_b h_a10 h_m12 (by norm_num) (by norm_num)
  have h_a14 : Iv.mem ⟨(3630161593563 / 6250000000000 : ℚ), (1815113761127 / 3125000000000 : ℚ)⟩ (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ)) := Iv.mem_add_b h_a13 h_c1 (by norm_num) (by norm_num)
  have h_i15 : Iv.mem ⟨(1 / 10 : ℚ), (1 / 10 : ℚ)⟩ ((10 : ℝ)⁻¹) := Iv.mem_inv_pos_b h_c3 (by norm_num) (by norm_num) (by norm_num)
  have h_m16 : Iv.mem ⟨(58082585497 / 1000000000000 : ℚ), (5808364035607 / 100000000000000 : ℚ)⟩ ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) := Iv.mem_mul_pp h_a14 h_i15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h_s2, h_s4, h_a14, h_m16⟩

set_option maxHeartbeats 800000 in
private lemma s2dr_d2 (a3 : ℝ) (da2 : ℝ) (da3 : ℝ) (ti3 : ℝ) (kap : ℝ)
    (hi_a3 : Iv.mem ⟨(14176569 / 50000000 : ℚ), (14176591 / 50000000 : ℚ)⟩ a3)
    (hi_da2 : Iv.mem ⟨(129591409 / 500000000 : ℚ), (129593719 / 500000000 : ℚ)⟩ da2)
    (hi_da3 : Iv.mem ⟨(-94619049 / 500000000 : ℚ), (-9461837 / 50000000 : ℚ)⟩ da3)
    (hi_ti3 : Iv.mem ⟨(3630161593563 / 6250000000000 : ℚ), (1815113761127 / 3125000000000 : ℚ)⟩ ti3)
    (hi_kap : Iv.mem ⟨(58082585497 / 1000000000000 : ℚ), (5808364035607 / 100000000000000 : ℚ)⟩ kap) :
    Iv.mem ⟨(64788786035081 / 6250000000000 : ℚ), (129577727342563 / 12500000000000 : ℚ)⟩ (((10 : ℝ) + ti3) + ((((2 : ℝ) * a3) * (2 : ℝ)) * da3)) ∧
    Iv.mem ⟨(-33857147 / 250000000 : ℚ), (-3385511 / 25000000 : ℚ)⟩ ((1 : ℝ) + (((3 : ℝ) * (2 : ℝ)) * da3)) ∧
    Iv.mem ⟨(-77346002503 / 1000000000000 : ℚ), (-7733679964393 / 100000000000000 : ℚ)⟩ (kap + ((1 : ℝ) + (((3 : ℝ) * (2 : ℝ)) * da3))) ∧
    Iv.mem ⟨(-23674753896229 / 25000000000000 : ℚ), (-94698938744807 / 100000000000000 : ℚ)⟩ ((-(((((2 : ℝ) * a3) * (2 : ℝ)) * (da2 - ((9 / 10 : ℝ) * da3))) * ((((10 : ℝ) + ti3) + ((((2 : ℝ) * a3) * (2 : ℝ)) * da3))⁻¹))) - (9 / 10 : ℝ)) := by
  have h_c1 : Iv.mem ⟨(2 : ℚ), (2 : ℚ)⟩ (2 : ℝ) := Iv.mem_pt_r (2 : ℚ) (2 : ℝ) (by push_cast; norm_num)
  have h_c2 : Iv.mem ⟨(10 : ℚ), (10 : ℚ)⟩ (10 : ℝ) := Iv.mem_pt_r (10 : ℚ) (10 : ℝ) (by push_cast; norm_num)
  have h_c3 : Iv.mem ⟨(3 : ℚ), (3 : ℚ)⟩ (3 : ℝ) := Iv.mem_pt_r (3 : ℚ) (3 : ℝ) (by push_cast; norm_num)
  have h_c4 : Iv.mem ⟨(9 / 10 : ℚ), (9 / 10 : ℚ)⟩ (9 / 10 : ℝ) := Iv.mem_pt_r (9 / 10 : ℚ) (9 / 10 : ℝ) (by push_cast; norm_num)
  have h_c5 : Iv.mem ⟨(1 : ℚ), (1 : ℚ)⟩ (1 : ℝ) := Iv.mem_pt_r (1 : ℚ) (1 : ℝ) (by push_cast; norm_num)
  have h_m1 : Iv.mem ⟨(14176569 / 25000000 : ℚ), (14176591 / 25000000 : ℚ)⟩ ((2 : ℝ) * a3) := Iv.mem_mul_pp h_c1 hi_a3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m2 : Iv.mem ⟨(14176569 / 12500000 : ℚ), (14176591 / 12500000 : ℚ)⟩ (((2 : ℝ) * a3) * (2 : ℝ)) := Iv.mem_mul_pp h_m1 h_c1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m3 : Iv.mem ⟨(-851571441 / 5000000000 : ℚ), (-85156533 / 500000000 : ℚ)⟩ ((9 / 10 : ℝ) * da3) := Iv.mem_mul_pn h_c4 hi_da3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s4 : Iv.mem ⟨(107373971 / 250000000 : ℚ), (2147508631 / 5000000000 : ℚ)⟩ (da2 - ((9 / 10 : ℝ) * da3)) := Iv.mem_sub_b hi_da2 h_m3 (by norm_num) (by norm_num)
  have h_m5 : Iv.mem ⟨(9742044855587 / 20000000000000 : ℚ), (12177740612263 / 25000000000000 : ℚ)⟩ ((((2 : ℝ) * a3) * (2 : ℝ)) * (da2 - ((9 / 10 : ℝ) * da3))) := Iv.mem_mul_pp h_m2 h_s4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a6 : Iv.mem ⟨(66130161593563 / 6250000000000 : ℚ), (33065113761127 / 3125000000000 : ℚ)⟩ ((10 : ℝ) + ti3) := Iv.mem_add_b h_c2 hi_ti3 (by norm_num) (by norm_num)
  have h_m7 : Iv.mem ⟨(14176569 / 25000000 : ℚ), (14176591 / 25000000 : ℚ)⟩ ((2 : ℝ) * a3) := Iv.mem_mul_pp h_c1 hi_a3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m8 : Iv.mem ⟨(14176569 / 12500000 : ℚ), (14176591 / 12500000 : ℚ)⟩ (((2 : ℝ) * a3) * (2 : ℝ)) := Iv.mem_mul_pp h_m7 h_c1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m9 : Iv.mem ⟨(-670687779241 / 3125000000000 : ℚ), (-536545540389 / 2500000000000 : ℚ)⟩ ((((2 : ℝ) * a3) * (2 : ℝ)) * da3) := Iv.mem_mul_pn h_m8 hi_da3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a10 : Iv.mem ⟨(64788786035081 / 6250000000000 : ℚ), (129577727342563 / 12500000000000 : ℚ)⟩ (((10 : ℝ) + ti3) + ((((2 : ℝ) * a3) * (2 : ℝ)) * da3)) := Iv.mem_add_b h_a6 h_m9 (by norm_num) (by norm_num)
  have h_i11 : Iv.mem ⟨(1929343916791 / 20000000000000 : ℚ), (964673114359 / 10000000000000 : ℚ)⟩ ((((10 : ℝ) + ti3) + ((((2 : ℝ) * a3) * (2 : ℝ)) * da3))⁻¹) := Iv.mem_inv_pos_b h_a10 (by norm_num) (by norm_num) (by norm_num)
  have h_m12 : Iv.mem ⟨(4698938744807 / 100000000000000 : ℚ), (1174753896229 / 25000000000000 : ℚ)⟩ (((((2 : ℝ) * a3) * (2 : ℝ)) * (da2 - ((9 / 10 : ℝ) * da3))) * ((((10 : ℝ) + ti3) + ((((2 : ℝ) * a3) * (2 : ℝ)) * da3))⁻¹)) := Iv.mem_mul_pp h_m5 h_i11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_n13 : Iv.mem ⟨(-1174753896229 / 25000000000000 : ℚ), (-4698938744807 / 100000000000000 : ℚ)⟩ (-(((((2 : ℝ) * a3) * (2 : ℝ)) * (da2 - ((9 / 10 : ℝ) * da3))) * ((((10 : ℝ) + ti3) + ((((2 : ℝ) * a3) * (2 : ℝ)) * da3))⁻¹))) := Iv.mem_neg_b h_m12 (by norm_num) (by norm_num)
  have h_m14 : Iv.mem ⟨(6 : ℚ), (6 : ℚ)⟩ ((3 : ℝ) * (2 : ℝ)) := Iv.mem_mul_pp h_c3 h_c1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m15 : Iv.mem ⟨(-283857147 / 250000000 : ℚ), (-28385511 / 25000000 : ℚ)⟩ (((3 : ℝ) * (2 : ℝ)) * da3) := Iv.mem_mul_pn h_m14 hi_da3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a16 : Iv.mem ⟨(-33857147 / 250000000 : ℚ), (-3385511 / 25000000 : ℚ)⟩ ((1 : ℝ) + (((3 : ℝ) * (2 : ℝ)) * da3)) := Iv.mem_add_b h_c5 h_m15 (by norm_num) (by norm_num)
  have h_a17 : Iv.mem ⟨(-77346002503 / 1000000000000 : ℚ), (-7733679964393 / 100000000000000 : ℚ)⟩ (kap + ((1 : ℝ) + (((3 : ℝ) * (2 : ℝ)) * da3))) := Iv.mem_add_b hi_kap h_a16 (by norm_num) (by norm_num)
  have h_s18 : Iv.mem ⟨(-23674753896229 / 25000000000000 : ℚ), (-94698938744807 / 100000000000000 : ℚ)⟩ ((-(((((2 : ℝ) * a3) * (2 : ℝ)) * (da2 - ((9 / 10 : ℝ) * da3))) * ((((10 : ℝ) + ti3) + ((((2 : ℝ) * a3) * (2 : ℝ)) * da3))⁻¹))) - (9 / 10 : ℝ)) := Iv.mem_sub_b h_n13 h_c4 (by norm_num) (by norm_num)
  exact ⟨h_a10, h_a16, h_a17, h_s18⟩

set_option maxHeartbeats 800000 in
private lemma s2dr_d3 (da2 : ℝ) (da3 : ℝ) (kap : ℝ) (num : ℝ) (den : ℝ) (d_da3 : ℝ)
    (hi_da2 : Iv.mem ⟨(129591409 / 500000000 : ℚ), (129593719 / 500000000 : ℚ)⟩ da2)
    (hi_da3 : Iv.mem ⟨(-94619049 / 500000000 : ℚ), (-9461837 / 50000000 : ℚ)⟩ da3)
    (hi_kap : Iv.mem ⟨(58082585497 / 1000000000000 : ℚ), (5808364035607 / 100000000000000 : ℚ)⟩ kap)
    (hi_num : Iv.mem ⟨(-33857147 / 250000000 : ℚ), (-3385511 / 25000000 : ℚ)⟩ num)
    (hi_den : Iv.mem ⟨(-77346002503 / 1000000000000 : ℚ), (-7733679964393 / 100000000000000 : ℚ)⟩ den)
    (hi_d_da3 : Iv.mem ⟨(-23674753896229 / 25000000000000 : ℚ), (-94698938744807 / 100000000000000 : ℚ)⟩ d_da3) :
    Iv.mem ⟨(81793487701589 / 5000000000000 : ℚ), (818137760863761 / 50000000000000 : ℚ)⟩ ((1 : ℝ) - ((-((3 : ℝ) * (1 / 10 : ℝ))) * (((((((2 : ℝ) * (2 : ℝ)) * ((10 : ℝ)⁻¹)) * (da2 + (da3 * d_da3))) * num) - (kap * (((3 : ℝ) * (2 : ℝ)) * d_da3))) * ((den ^ 2)⁻¹)))) := by
  have h_c1 : Iv.mem ⟨(2 : ℚ), (2 : ℚ)⟩ (2 : ℝ) := Iv.mem_pt_r (2 : ℚ) (2 : ℝ) (by push_cast; norm_num)
  have h_c2 : Iv.mem ⟨(10 : ℚ), (10 : ℚ)⟩ (10 : ℝ) := Iv.mem_pt_r (10 : ℚ) (10 : ℝ) (by push_cast; norm_num)
  have h_c3 : Iv.mem ⟨(3 : ℚ), (3 : ℚ)⟩ (3 : ℝ) := Iv.mem_pt_r (3 : ℚ) (3 : ℝ) (by push_cast; norm_num)
  have h_c4 : Iv.mem ⟨(1 / 10 : ℚ), (1 / 10 : ℚ)⟩ (1 / 10 : ℝ) := Iv.mem_pt_r (1 / 10 : ℚ) (1 / 10 : ℝ) (by push_cast; norm_num)
  have h_m1 : Iv.mem ⟨(4 : ℚ), (4 : ℚ)⟩ ((2 : ℝ) * (2 : ℝ)) := Iv.mem_mul_pp h_c1 h_c1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i2 : Iv.mem ⟨(1 / 10 : ℚ), (1 / 10 : ℚ)⟩ ((10 : ℝ)⁻¹) := Iv.mem_inv_pos_b h_c2 (by norm_num) (by norm_num) (by norm_num)
  have h_m3 : Iv.mem ⟨(2 / 5 : ℚ), (2 / 5 : ℚ)⟩ (((2 : ℝ) * (2 : ℝ)) * ((10 : ℝ)⁻¹)) := Iv.mem_mul_pp h_m1 h_i2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m4 : Iv.mem ⟨(8960259224763 / 50000000000000 : ℚ), (8960330795881 / 50000000000000 : ℚ)⟩ (da3 * d_da3) := Iv.mem_mul_nn hi_da3 hi_d_da3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a5 : Iv.mem ⟨(21919400124763 / 50000000000000 : ℚ), (21919702695881 / 50000000000000 : ℚ)⟩ (da2 + (da3 * d_da3)) := Iv.mem_add_b hi_da2 h_m4 (by norm_num) (by norm_num)
  have h_m6 : Iv.mem ⟨(1753552009981 / 10000000000000 : ℚ), (3507152431341 / 20000000000000 : ℚ)⟩ ((((2 : ℝ) * (2 : ℝ)) * ((10 : ℝ)⁻¹)) * (da2 + (da3 * d_da3))) := Iv.mem_mul_pp h_m3 h_a5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m7 : Iv.mem ⟨(6 : ℚ), (6 : ℚ)⟩ ((3 : ℝ) * (2 : ℝ)) := Iv.mem_mul_pp h_c3 h_c1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m8 : Iv.mem ⟨(-71024261688687 / 12500000000000 : ℚ), (-284096816234421 / 50000000000000 : ℚ)⟩ (((3 : ℝ) * (2 : ℝ)) * d_da3) := Iv.mem_mul_pn h_m7 hi_d_da3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_c5 : Iv.mem ⟨(1 : ℚ), (1 : ℚ)⟩ (1 : ℝ) := Iv.mem_pt_r (1 : ℚ) (1 : ℝ) (by push_cast; norm_num)
  have h_m9 : Iv.mem ⟨(3 / 10 : ℚ), (3 / 10 : ℚ)⟩ ((3 : ℝ) * (1 / 10 : ℝ)) := Iv.mem_mul_pp h_c3 h_c4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_n10 : Iv.mem ⟨(-3 / 10 : ℚ), (-3 / 10 : ℚ)⟩ (-((3 : ℝ) * (1 / 10 : ℝ))) := Iv.mem_neg_b h_m9 (by norm_num) (by norm_num)
  have h_m11 : Iv.mem ⟨(-2374843508387 / 100000000000000 : ℚ), (-474933569509 / 20000000000000 : ℚ)⟩ (((((2 : ℝ) * (2 : ℝ)) * ((10 : ℝ)⁻¹)) * (da2 + (da3 * d_da3))) * num) := Iv.mem_mul_pn h_m6 hi_num (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m12 : Iv.mem ⟨(-33002781379849 / 100000000000000 : ℚ), (-16501077618361 / 50000000000000 : ℚ)⟩ (kap * (((3 : ℝ) * (2 : ℝ)) * d_da3)) := Iv.mem_mul_pn hi_kap h_m8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s13 : Iv.mem ⟨(6125462345667 / 20000000000000 : ℚ), (1914257095769 / 6250000000000 : ℚ)⟩ ((((((2 : ℝ) * (2 : ℝ)) * ((10 : ℝ)⁻¹)) * (da2 + (da3 * d_da3))) * num) - (kap * (((3 : ℝ) * (2 : ℝ)) * d_da3))) := Iv.mem_sub_b h_m11 h_m12 (by norm_num) (by norm_num)
  have h_q14 : Iv.mem ⟨(149524514479 / 25000000000000 : ℚ), (7478005129 / 1250000000000 : ℚ)⟩ (den ^ 2) := Iv.mem_sq_np hi_den (by norm_num) (by norm_num) (by norm_num)
  have h_i15 : Iv.mem ⟨(3343137583986003 / 20000000000000 : ℚ), (4179916598811483 / 25000000000000 : ℚ)⟩ ((den ^ 2)⁻¹) := Iv.mem_inv_pos_b h_q14 (by norm_num) (by norm_num) (by norm_num)
  have h_m16 : Iv.mem ⟨(2559782923386301 / 50000000000000 : ℚ), (1280229601439601 / 25000000000000 : ℚ)⟩ (((((((2 : ℝ) * (2 : ℝ)) * ((10 : ℝ)⁻¹)) * (da2 + (da3 * d_da3))) * num) - (kap * (((3 : ℝ) * (2 : ℝ)) * d_da3))) * ((den ^ 2)⁻¹)) := Iv.mem_mul_pp h_s13 h_i15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m17 : Iv.mem ⟨(-768137760863761 / 50000000000000 : ℚ), (-76793487701589 / 5000000000000 : ℚ)⟩ ((-((3 : ℝ) * (1 / 10 : ℝ))) * (((((((2 : ℝ) * (2 : ℝ)) * ((10 : ℝ)⁻¹)) * (da2 + (da3 * d_da3))) * num) - (kap * (((3 : ℝ) * (2 : ℝ)) * d_da3))) * ((den ^ 2)⁻¹))) := Iv.mem_mul_np h_n10 h_m16 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s18 : Iv.mem ⟨(81793487701589 / 5000000000000 : ℚ), (818137760863761 / 50000000000000 : ℚ)⟩ ((1 : ℝ) - ((-((3 : ℝ) * (1 / 10 : ℝ))) * (((((((2 : ℝ) * (2 : ℝ)) * ((10 : ℝ)⁻¹)) * (da2 + (da3 * d_da3))) * num) - (kap * (((3 : ℝ) * (2 : ℝ)) * d_da3))) * ((den ^ 2)⁻¹)))) := Iv.mem_sub_b h_c5 h_m17 (by norm_num) (by norm_num)
  exact h_s18

private lemma s2_dr2_pos (a1 a2 a3 : ℝ)
    (ha1 : Iv.mem ⟨(14783999 / 50000000 : ℚ), (14784199 / 50000000 : ℚ)⟩ a1)
    (ha2 : Iv.mem ⟨(656623 / 1250000 : ℚ), (26264971 / 50000000 : ℚ)⟩ a2)
    (ha3 : Iv.mem ⟨(14176569 / 50000000 : ℚ), (14176591 / 50000000 : ℚ)⟩ a3) :
    0 < dr2Raw fn23Params a1 a2 a3 ∧ 0 < df3da3 fn23Params a1 a2 a3 ∧
    den2Raw fn23Params a1 a2 a3 ≠ 0 := by
  have ⟨hda2, hda3, hti3, hkap⟩ := s2dr_d1 a1 a2 a3 ha1 ha2 ha3
  have ⟨hdf3, hnum, hden, hdda3⟩ := s2dr_d2 a3 _ _ _ _ ha3 hda2 hda3 hti3 hkap
  have hdr2 := s2dr_d3 _ _ _ _ _ _ hda2 hda3 hkap hnum hden hdda3
  exact ⟨lt_of_lt_of_le (by norm_num) hdr2.1,
         lt_of_lt_of_le (by norm_num) hdf3.1,
         ne_of_lt (lt_of_le_of_lt hden.2 (by norm_num))⟩

set_option maxHeartbeats 800000 in
private lemma s2_left_f3_lo_op (a1 : ℝ) (a2 : ℝ)
    (hi_a1 : Iv.mem ⟨(14783999 / 50000000 : ℚ), (14783999 / 50000000 : ℚ)⟩ a1)
    (hi_a2 : Iv.mem ⟨(10505978116023 / 20000000000000 : ℚ), (10505978120023 / 20000000000000 : ℚ)⟩ a2) :
    Iv.mem ⟨(-15243 / 100000000000000 : ℚ), (-5499 / 100000000000000 : ℚ)⟩ (((1417658079131 / 5000000000000 : ℝ) * ((10 : ℝ) + (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * (((1417658079131 / 5000000000000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ)))) - (((3 : ℝ) * (10 : ℝ)) * (1 / 10 : ℝ))) := by
  have h_c1 : Iv.mem ⟨(1 / 10 : ℚ), (1 / 10 : ℚ)⟩ (1 / 10 : ℝ) := Iv.mem_pt_r (1 / 10 : ℚ) (1 / 10 : ℝ) (by push_cast; norm_num)
  have h_c2 : Iv.mem ⟨(2 : ℚ), (2 : ℚ)⟩ (2 : ℝ) := Iv.mem_pt_r (2 : ℚ) (2 : ℝ) (by push_cast; norm_num)
  have h_c3 : Iv.mem ⟨(10 : ℚ), (10 : ℚ)⟩ (10 : ℝ) := Iv.mem_pt_r (10 : ℚ) (10 : ℝ) (by push_cast; norm_num)
  have h_c4 : Iv.mem ⟨(3 : ℚ), (3 : ℚ)⟩ (3 : ℝ) := Iv.mem_pt_r (3 : ℚ) (3 : ℝ) (by push_cast; norm_num)
  have h_c5 : Iv.mem ⟨(9 / 10 : ℚ), (9 / 10 : ℚ)⟩ (9 / 10 : ℝ) := Iv.mem_pt_r (9 / 10 : ℚ) (9 / 10 : ℝ) (by push_cast; norm_num)
  have h_c6 : Iv.mem ⟨(1417658079131 / 5000000000000 : ℚ), (1417658079131 / 5000000000000 : ℚ)⟩ (1417658079131 / 5000000000000 : ℝ) := Iv.mem_pt_r (1417658079131 / 5000000000000 : ℚ) (1417658079131 / 5000000000000 : ℝ) (by push_cast; norm_num)
  have h_m1 : Iv.mem ⟨(133055991 / 500000000 : ℚ), (133055991 / 500000000 : ℚ)⟩ ((9 / 10 : ℝ) * a1) := Iv.mem_mul_pp h_c5 hi_a1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s2 : Iv.mem ⟨(5183738476023 / 20000000000000 : ℚ), (5183738480023 / 20000000000000 : ℚ)⟩ (a2 - ((9 / 10 : ℝ) * a1)) := Iv.mem_sub_b hi_a2 h_m1 (by norm_num) (by norm_num)
  have h_m3 : Iv.mem ⟨(47276901522103 / 100000000000000 : ℚ), (5909612692513 / 12500000000000 : ℚ)⟩ ((9 / 10 : ℝ) * a2) := Iv.mem_mul_pp h_c5 hi_a2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s4 : Iv.mem ⟨(-4730934989371 / 25000000000000 : ℚ), (-18923739939483 / 100000000000000 : ℚ)⟩ ((1417658079131 / 5000000000000 : ℝ) - ((9 / 10 : ℝ) * a2)) := Iv.mem_sub_b h_c6 h_m3 (by norm_num) (by norm_num)
  have h_q5 : Iv.mem ⟨(1707551769 / 19531250000 : ℚ), (8742665057281 / 100000000000000 : ℚ)⟩ (a1 ^ 2) := Iv.mem_sq_nn hi_a1 (by norm_num) (by norm_num) (by norm_num)
  have h_m6 : Iv.mem ⟨(1707551769 / 9765625000 : ℚ), (8742665057281 / 50000000000000 : ℚ)⟩ ((2 : ℝ) * (a1 ^ 2)) := Iv.mem_mul_pp h_c2 h_q5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a7 : Iv.mem ⟨(2684114269 / 9765625000 : ℚ), (13742665057281 / 50000000000000 : ℚ)⟩ ((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) := Iv.mem_add_b h_c1 h_m6 (by norm_num) (by norm_num)
  have h_q8 : Iv.mem ⟨(134355722939 / 2000000000000 : ℚ), (3358893078659 / 50000000000000 : ℚ)⟩ ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2) := Iv.mem_sq_nn h_s2 (by norm_num) (by norm_num) (by norm_num)
  have h_m9 : Iv.mem ⟨(134355722939 / 1000000000000 : ℚ), (3358893078659 / 25000000000000 : ℚ)⟩ ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2)) := Iv.mem_mul_pp h_c2 h_q8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a10 : Iv.mem ⟨(2046045120423 / 5000000000000 : ℚ), (20460451214599 / 50000000000000 : ℚ)⟩ (((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) := Iv.mem_add_b h_a7 h_m9 (by norm_num) (by norm_num)
  have h_q11 : Iv.mem ⟨(3581079332971 / 100000000000000 : ℚ), (716215867957 / 20000000000000 : ℚ)⟩ (((1417658079131 / 5000000000000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2) := Iv.mem_sq_np h_s4 (by norm_num) (by norm_num) (by norm_num)
  have h_m12 : Iv.mem ⟨(3581079332971 / 50000000000000 : ℚ), (716215867957 / 10000000000000 : ℚ)⟩ ((2 : ℝ) * (((1417658079131 / 5000000000000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2)) := Iv.mem_mul_pp h_c2 h_q11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a13 : Iv.mem ⟨(24041530537201 / 50000000000000 : ℚ), (1502595659649 / 3125000000000 : ℚ)⟩ ((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * (((1417658079131 / 5000000000000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2))) := Iv.mem_add_b h_a10 h_m12 (by norm_num) (by norm_num)
  have h_a14 : Iv.mem ⟨(29041530537201 / 50000000000000 : ℚ), (1815095659649 / 3125000000000 : ℚ)⟩ (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * (((1417658079131 / 5000000000000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ)) := Iv.mem_add_b h_a13 h_c1 (by norm_num) (by norm_num)
  have h_a15 : Iv.mem ⟨(529041530537201 / 50000000000000 : ℚ), (33065095659649 / 3125000000000 : ℚ)⟩ ((10 : ℝ) + (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * (((1417658079131 / 5000000000000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ))) := Iv.mem_add_b h_c3 h_a14 (by norm_num) (by norm_num)
  have h_m16 : Iv.mem ⟨(299999999984757 / 100000000000000 : ℚ), (299999999994501 / 100000000000000 : ℚ)⟩ ((1417658079131 / 5000000000000 : ℝ) * ((10 : ℝ) + (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * (((1417658079131 / 5000000000000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ)))) := Iv.mem_mul_pp h_c6 h_a15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m17 : Iv.mem ⟨(30 : ℚ), (30 : ℚ)⟩ ((3 : ℝ) * (10 : ℝ)) := Iv.mem_mul_pp h_c4 h_c3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m18 : Iv.mem ⟨(3 : ℚ), (3 : ℚ)⟩ (((3 : ℝ) * (10 : ℝ)) * (1 / 10 : ℝ)) := Iv.mem_mul_pp h_m17 h_c1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s19 : Iv.mem ⟨(-15243 / 100000000000000 : ℚ), (-5499 / 100000000000000 : ℚ)⟩ (((1417658079131 / 5000000000000 : ℝ) * ((10 : ℝ) + (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * (((1417658079131 / 5000000000000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ)))) - (((3 : ℝ) * (10 : ℝ)) * (1 / 10 : ℝ))) := Iv.mem_sub_b h_m16 h_m18 (by norm_num) (by norm_num)
  exact h_s19
private lemma s2_left_f3_lo (a1 a2 : ℝ)
    (ha1 : Iv.mem ⟨(14783999 / 50000000 : ℚ), (14783999 / 50000000 : ℚ)⟩ a1)
    (ha2 : Iv.mem ⟨(10505978116023 / 20000000000000 : ℚ), (10505978120023 / 20000000000000 : ℚ)⟩ a2) :
    f3T23Z fn23Params a1 a2 (1417658079131 / 5000000000000 : ℚ) < 0 := by
  have h := s2_left_f3_lo_op a1 a2 ha1 ha2
  unfold f3T23Z fn23Params; dsimp only; push_cast
  exact lt_of_le_of_lt h.2 (by norm_num)

set_option maxHeartbeats 800000 in
private lemma s2_left_f3_hi_op (a1 : ℝ) (a2 : ℝ)
    (hi_a1 : Iv.mem ⟨(14783999 / 50000000 : ℚ), (14783999 / 50000000 : ℚ)⟩ a1)
    (hi_a2 : Iv.mem ⟨(10505978116023 / 20000000000000 : ℚ), (10505978120023 / 20000000000000 : ℚ)⟩ a2) :
    Iv.mem ⟨(5489 / 100000000000000 : ℚ), (7617 / 50000000000000 : ℚ)⟩ (((1417658079231 / 5000000000000 : ℝ) * ((10 : ℝ) + (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * (((1417658079231 / 5000000000000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ)))) - (((3 : ℝ) * (10 : ℝ)) * (1 / 10 : ℝ))) := by
  have h_c1 : Iv.mem ⟨(1 / 10 : ℚ), (1 / 10 : ℚ)⟩ (1 / 10 : ℝ) := Iv.mem_pt_r (1 / 10 : ℚ) (1 / 10 : ℝ) (by push_cast; norm_num)
  have h_c2 : Iv.mem ⟨(2 : ℚ), (2 : ℚ)⟩ (2 : ℝ) := Iv.mem_pt_r (2 : ℚ) (2 : ℝ) (by push_cast; norm_num)
  have h_c3 : Iv.mem ⟨(10 : ℚ), (10 : ℚ)⟩ (10 : ℝ) := Iv.mem_pt_r (10 : ℚ) (10 : ℝ) (by push_cast; norm_num)
  have h_c4 : Iv.mem ⟨(3 : ℚ), (3 : ℚ)⟩ (3 : ℝ) := Iv.mem_pt_r (3 : ℚ) (3 : ℝ) (by push_cast; norm_num)
  have h_c5 : Iv.mem ⟨(9 / 10 : ℚ), (9 / 10 : ℚ)⟩ (9 / 10 : ℝ) := Iv.mem_pt_r (9 / 10 : ℚ) (9 / 10 : ℝ) (by push_cast; norm_num)
  have h_c6 : Iv.mem ⟨(1417658079231 / 5000000000000 : ℚ), (1417658079231 / 5000000000000 : ℚ)⟩ (1417658079231 / 5000000000000 : ℝ) := Iv.mem_pt_r (1417658079231 / 5000000000000 : ℚ) (1417658079231 / 5000000000000 : ℝ) (by push_cast; norm_num)
  have h_m1 : Iv.mem ⟨(133055991 / 500000000 : ℚ), (133055991 / 500000000 : ℚ)⟩ ((9 / 10 : ℝ) * a1) := Iv.mem_mul_pp h_c5 hi_a1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s2 : Iv.mem ⟨(5183738476023 / 20000000000000 : ℚ), (5183738480023 / 20000000000000 : ℚ)⟩ (a2 - ((9 / 10 : ℝ) * a1)) := Iv.mem_sub_b hi_a2 h_m1 (by norm_num) (by norm_num)
  have h_m3 : Iv.mem ⟨(47276901522103 / 100000000000000 : ℚ), (5909612692513 / 12500000000000 : ℚ)⟩ ((9 / 10 : ℝ) * a2) := Iv.mem_mul_pp h_c5 hi_a2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s4 : Iv.mem ⟨(-4730934988871 / 25000000000000 : ℚ), (-18923739937483 / 100000000000000 : ℚ)⟩ ((1417658079231 / 5000000000000 : ℝ) - ((9 / 10 : ℝ) * a2)) := Iv.mem_sub_b h_c6 h_m3 (by norm_num) (by norm_num)
  have h_q5 : Iv.mem ⟨(1707551769 / 19531250000 : ℚ), (8742665057281 / 100000000000000 : ℚ)⟩ (a1 ^ 2) := Iv.mem_sq_nn hi_a1 (by norm_num) (by norm_num) (by norm_num)
  have h_m6 : Iv.mem ⟨(1707551769 / 9765625000 : ℚ), (8742665057281 / 50000000000000 : ℚ)⟩ ((2 : ℝ) * (a1 ^ 2)) := Iv.mem_mul_pp h_c2 h_q5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a7 : Iv.mem ⟨(2684114269 / 9765625000 : ℚ), (13742665057281 / 50000000000000 : ℚ)⟩ ((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) := Iv.mem_add_b h_c1 h_m6 (by norm_num) (by norm_num)
  have h_q8 : Iv.mem ⟨(134355722939 / 2000000000000 : ℚ), (3358893078659 / 50000000000000 : ℚ)⟩ ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2) := Iv.mem_sq_nn h_s2 (by norm_num) (by norm_num) (by norm_num)
  have h_m9 : Iv.mem ⟨(134355722939 / 1000000000000 : ℚ), (3358893078659 / 25000000000000 : ℚ)⟩ ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2)) := Iv.mem_mul_pp h_c2 h_q8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a10 : Iv.mem ⟨(2046045120423 / 5000000000000 : ℚ), (20460451214599 / 50000000000000 : ℚ)⟩ (((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) := Iv.mem_add_b h_a7 h_m9 (by norm_num) (by norm_num)
  have h_q11 : Iv.mem ⟨(1790539666107 / 50000000000000 : ℚ), (895269834757 / 25000000000000 : ℚ)⟩ (((1417658079231 / 5000000000000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2) := Iv.mem_sq_np h_s4 (by norm_num) (by norm_num) (by norm_num)
  have h_m12 : Iv.mem ⟨(1790539666107 / 25000000000000 : ℚ), (895269834757 / 12500000000000 : ℚ)⟩ ((2 : ℝ) * (((1417658079231 / 5000000000000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2)) := Iv.mem_mul_pp h_c2 h_q11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a13 : Iv.mem ⟨(6010382634111 / 12500000000000 : ℚ), (24041530553627 / 50000000000000 : ℚ)⟩ ((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * (((1417658079231 / 5000000000000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2))) := Iv.mem_add_b h_a10 h_m12 (by norm_num) (by norm_num)
  have h_a14 : Iv.mem ⟨(7260382634111 / 12500000000000 : ℚ), (29041530553627 / 50000000000000 : ℚ)⟩ (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * (((1417658079231 / 5000000000000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ)) := Iv.mem_add_b h_a13 h_c1 (by norm_num) (by norm_num)
  have h_a15 : Iv.mem ⟨(132260382634111 / 12500000000000 : ℚ), (529041530553627 / 50000000000000 : ℚ)⟩ ((10 : ℝ) + (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * (((1417658079231 / 5000000000000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ))) := Iv.mem_add_b h_c3 h_a14 (by norm_num) (by norm_num)
  have h_m16 : Iv.mem ⟨(300000000005489 / 100000000000000 : ℚ), (150000000007617 / 50000000000000 : ℚ)⟩ ((1417658079231 / 5000000000000 : ℝ) * ((10 : ℝ) + (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * (((1417658079231 / 5000000000000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ)))) := Iv.mem_mul_pp h_c6 h_a15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m17 : Iv.mem ⟨(30 : ℚ), (30 : ℚ)⟩ ((3 : ℝ) * (10 : ℝ)) := Iv.mem_mul_pp h_c4 h_c3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m18 : Iv.mem ⟨(3 : ℚ), (3 : ℚ)⟩ (((3 : ℝ) * (10 : ℝ)) * (1 / 10 : ℝ)) := Iv.mem_mul_pp h_m17 h_c1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s19 : Iv.mem ⟨(5489 / 100000000000000 : ℚ), (7617 / 50000000000000 : ℚ)⟩ (((1417658079231 / 5000000000000 : ℝ) * ((10 : ℝ) + (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * (((1417658079231 / 5000000000000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ)))) - (((3 : ℝ) * (10 : ℝ)) * (1 / 10 : ℝ))) := Iv.mem_sub_b h_m16 h_m18 (by norm_num) (by norm_num)
  exact h_s19
private lemma s2_left_f3_hi (a1 a2 : ℝ)
    (ha1 : Iv.mem ⟨(14783999 / 50000000 : ℚ), (14783999 / 50000000 : ℚ)⟩ a1)
    (ha2 : Iv.mem ⟨(10505978116023 / 20000000000000 : ℚ), (10505978120023 / 20000000000000 : ℚ)⟩ a2) :
    0 < f3T23Z fn23Params a1 a2 (1417658079231 / 5000000000000 : ℚ) := by
  have h := s2_left_f3_hi_op a1 a2 ha1 ha2
  unfold f3T23Z fn23Params; dsimp only; push_cast
  exact lt_of_lt_of_le (by norm_num) h.1

set_option maxHeartbeats 800000 in
private lemma s2_left_r2_lo_op (a1 : ℝ) (a3 : ℝ)
    (hi_a1 : Iv.mem ⟨(14783999 / 50000000 : ℚ), (14783999 / 50000000 : ℚ)⟩ a1)
    (hi_a3 : Iv.mem ⟨(1417658079131 / 5000000000000 : ℚ), (1417658079231 / 5000000000000 : ℚ)⟩ a3) :
    Iv.mem ⟨(-173637 / 100000000000000 : ℚ), (-68811 / 50000000000000 : ℚ)⟩ ((10505978116023 / 20000000000000 : ℝ) - (((3 : ℝ) * (1 / 10 : ℝ)) * ((1 : ℝ) - (((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((10505978116023 / 20000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (10505978116023 / 20000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) * ((((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((10505978116023 / 20000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (10505978116023 / 20000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (10505978116023 / 20000000000000 : ℝ)))))⁻¹))))) := by
  have h_c1 : Iv.mem ⟨(1 / 10 : ℚ), (1 / 10 : ℚ)⟩ (1 / 10 : ℝ) := Iv.mem_pt_r (1 / 10 : ℚ) (1 / 10 : ℝ) (by push_cast; norm_num)
  have h_c2 : Iv.mem ⟨(2 : ℚ), (2 : ℚ)⟩ (2 : ℝ) := Iv.mem_pt_r (2 : ℚ) (2 : ℝ) (by push_cast; norm_num)
  have h_c3 : Iv.mem ⟨(10 : ℚ), (10 : ℚ)⟩ (10 : ℝ) := Iv.mem_pt_r (10 : ℚ) (10 : ℝ) (by push_cast; norm_num)
  have h_c4 : Iv.mem ⟨(3 : ℚ), (3 : ℚ)⟩ (3 : ℝ) := Iv.mem_pt_r (3 : ℚ) (3 : ℝ) (by push_cast; norm_num)
  have h_c5 : Iv.mem ⟨(9 / 10 : ℚ), (9 / 10 : ℚ)⟩ (9 / 10 : ℝ) := Iv.mem_pt_r (9 / 10 : ℚ) (9 / 10 : ℝ) (by push_cast; norm_num)
  have h_c6 : Iv.mem ⟨(1 : ℚ), (1 : ℚ)⟩ (1 : ℝ) := Iv.mem_pt_r (1 : ℚ) (1 : ℝ) (by push_cast; norm_num)
  have h_c7 : Iv.mem ⟨(10505978116023 / 20000000000000 : ℚ), (10505978116023 / 20000000000000 : ℚ)⟩ (10505978116023 / 20000000000000 : ℝ) := Iv.mem_pt_r (10505978116023 / 20000000000000 : ℚ) (10505978116023 / 20000000000000 : ℝ) (by push_cast; norm_num)
  have h_m1 : Iv.mem ⟨(133055991 / 500000000 : ℚ), (133055991 / 500000000 : ℚ)⟩ ((9 / 10 : ℝ) * a1) := Iv.mem_mul_pp h_c5 hi_a1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s2 : Iv.mem ⟨(5183738476023 / 20000000000000 : ℚ), (5183738476023 / 20000000000000 : ℚ)⟩ ((10505978116023 / 20000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) := Iv.mem_sub_b h_c7 h_m1 (by norm_num) (by norm_num)
  have h_m3 : Iv.mem ⟨(47276901522103 / 100000000000000 : ℚ), (5909612690263 / 12500000000000 : ℚ)⟩ ((9 / 10 : ℝ) * (10505978116023 / 20000000000000 : ℝ)) := Iv.mem_mul_pp h_c5 h_c7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s4 : Iv.mem ⟨(-4730934984871 / 25000000000000 : ℚ), (-18923739937483 / 100000000000000 : ℚ)⟩ (a3 - ((9 / 10 : ℝ) * (10505978116023 / 20000000000000 : ℝ))) := Iv.mem_sub_b hi_a3 h_m3 (by norm_num) (by norm_num)
  have h_q5 : Iv.mem ⟨(1707551769 / 19531250000 : ℚ), (8742665057281 / 100000000000000 : ℚ)⟩ (a1 ^ 2) := Iv.mem_sq_nn hi_a1 (by norm_num) (by norm_num) (by norm_num)
  have h_m6 : Iv.mem ⟨(1707551769 / 9765625000 : ℚ), (8742665057281 / 50000000000000 : ℚ)⟩ ((2 : ℝ) * (a1 ^ 2)) := Iv.mem_mul_pp h_c2 h_q5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a7 : Iv.mem ⟨(2684114269 / 9765625000 : ℚ), (13742665057281 / 50000000000000 : ℚ)⟩ ((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) := Iv.mem_add_b h_c1 h_m6 (by norm_num) (by norm_num)
  have h_q8 : Iv.mem ⟨(134355722939 / 2000000000000 : ℚ), (6717786146951 / 100000000000000 : ℚ)⟩ (((10505978116023 / 20000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2) := Iv.mem_sq_nn h_s2 (by norm_num) (by norm_num) (by norm_num)
  have h_m9 : Iv.mem ⟨(134355722939 / 1000000000000 : ℚ), (6717786146951 / 50000000000000 : ℚ)⟩ ((2 : ℝ) * (((10505978116023 / 20000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2)) := Iv.mem_mul_pp h_c2 h_q8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a10 : Iv.mem ⟨(2046045120423 / 5000000000000 : ℚ), (2557556400529 / 6250000000000 : ℚ)⟩ (((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((10505978116023 / 20000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) := Iv.mem_add_b h_a7 h_m9 (by norm_num) (by norm_num)
  have h_q11 : Iv.mem ⟨(1790539666107 / 50000000000000 : ℚ), (3581079332973 / 100000000000000 : ℚ)⟩ ((a3 - ((9 / 10 : ℝ) * (10505978116023 / 20000000000000 : ℝ))) ^ 2) := Iv.mem_sq_np h_s4 (by norm_num) (by norm_num) (by norm_num)
  have h_m12 : Iv.mem ⟨(1790539666107 / 25000000000000 : ℚ), (3581079332973 / 50000000000000 : ℚ)⟩ ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (10505978116023 / 20000000000000 : ℝ))) ^ 2)) := Iv.mem_mul_pp h_c2 h_q11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a13 : Iv.mem ⟨(6010382634111 / 12500000000000 : ℚ), (4808306107441 / 10000000000000 : ℚ)⟩ ((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((10505978116023 / 20000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (10505978116023 / 20000000000000 : ℝ))) ^ 2))) := Iv.mem_add_b h_a10 h_m12 (by norm_num) (by norm_num)
  have h_a14 : Iv.mem ⟨(7260382634111 / 12500000000000 : ℚ), (5808306107441 / 10000000000000 : ℚ)⟩ (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((10505978116023 / 20000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (10505978116023 / 20000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) := Iv.mem_add_b h_a13 h_c1 (by norm_num) (by norm_num)
  have h_i15 : Iv.mem ⟨(1 / 10 : ℚ), (1 / 10 : ℚ)⟩ ((10 : ℝ)⁻¹) := Iv.mem_inv_pos_b h_c3 (by norm_num) (by norm_num) (by norm_num)
  have h_m16 : Iv.mem ⟨(726038263411 / 12500000000000 : ℚ), (5808306107441 / 100000000000000 : ℚ)⟩ ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((10505978116023 / 20000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (10505978116023 / 20000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) := Iv.mem_mul_pp h_a14 h_i15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a17 : Iv.mem ⟨(13226038263411 / 12500000000000 : ℚ), (105808306107441 / 100000000000000 : ℚ)⟩ ((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((10505978116023 / 20000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (10505978116023 / 20000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) := Iv.mem_add_b h_c6 h_m16 (by norm_num) (by norm_num)
  have h_m18 : Iv.mem ⟨(6 : ℚ), (6 : ℚ)⟩ ((3 : ℝ) * (2 : ℝ)) := Iv.mem_mul_pp h_c4 h_c2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m19 : Iv.mem ⟨(-14192804954613 / 12500000000000 : ℚ), (-56771219812449 / 50000000000000 : ℚ)⟩ (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (10505978116023 / 20000000000000 : ℝ)))) := Iv.mem_mul_pn h_m18 h_s4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a20 : Iv.mem ⟨(-483383345601 / 6250000000000 : ℚ), (-7734133517457 / 100000000000000 : ℚ)⟩ (((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((10505978116023 / 20000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (10505978116023 / 20000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (10505978116023 / 20000000000000 : ℝ))))) := Iv.mem_add_b h_a17 h_m19 (by norm_num) (by norm_num)
  have h_m21 : Iv.mem ⟨(3 / 10 : ℚ), (3 / 10 : ℚ)⟩ ((3 : ℝ) * (1 / 10 : ℝ)) := Iv.mem_mul_pp h_c4 h_c1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i22 : Iv.mem ⟨(-323242415502287 / 25000000000000 : ℚ), (-646484829988221 / 50000000000000 : ℚ)⟩ ((((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((10505978116023 / 20000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (10505978116023 / 20000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (10505978116023 / 20000000000000 : ℝ)))))⁻¹) := Iv.mem_inv_neg_b h_a20 (by norm_num) (by norm_num) (by norm_num)
  have h_m23 : Iv.mem ⟨(-75099635845837 / 100000000000000 : ℚ), (-2346863616431 / 3125000000000 : ℚ)⟩ (((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((10505978116023 / 20000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (10505978116023 / 20000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) * ((((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((10505978116023 / 20000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (10505978116023 / 20000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (10505978116023 / 20000000000000 : ℝ)))))⁻¹)) := Iv.mem_mul_pn h_m16 h_i22 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s24 : Iv.mem ⟨(5471863616431 / 3125000000000 : ℚ), (175099635845837 / 100000000000000 : ℚ)⟩ ((1 : ℝ) - (((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((10505978116023 / 20000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (10505978116023 / 20000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) * ((((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((10505978116023 / 20000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (10505978116023 / 20000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (10505978116023 / 20000000000000 : ℝ)))))⁻¹))) := Iv.mem_sub_b h_c6 h_m23 (by norm_num) (by norm_num)
  have h_m25 : Iv.mem ⟨(52529890717737 / 100000000000000 : ℚ), (6566236344219 / 12500000000000 : ℚ)⟩ (((3 : ℝ) * (1 / 10 : ℝ)) * ((1 : ℝ) - (((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((10505978116023 / 20000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (10505978116023 / 20000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) * ((((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((10505978116023 / 20000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (10505978116023 / 20000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (10505978116023 / 20000000000000 : ℝ)))))⁻¹)))) := Iv.mem_mul_pp h_m21 h_s24 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s26 : Iv.mem ⟨(-173637 / 100000000000000 : ℚ), (-68811 / 50000000000000 : ℚ)⟩ ((10505978116023 / 20000000000000 : ℝ) - (((3 : ℝ) * (1 / 10 : ℝ)) * ((1 : ℝ) - (((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((10505978116023 / 20000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (10505978116023 / 20000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) * ((((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((10505978116023 / 20000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (10505978116023 / 20000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (10505978116023 / 20000000000000 : ℝ)))))⁻¹))))) := Iv.mem_sub_b h_c7 h_m25 (by norm_num) (by norm_num)
  exact h_s26
private lemma s2_left_r2_lo (a1 a3 : ℝ)
    (ha1 : Iv.mem ⟨(14783999 / 50000000 : ℚ), (14783999 / 50000000 : ℚ)⟩ a1)
    (ha3 : Iv.mem ⟨(1417658079131 / 5000000000000 : ℚ), (1417658079231 / 5000000000000 : ℚ)⟩ a3) :
    r2Raw fn23Params a1 (10505978116023 / 20000000000000 : ℚ) a3 < 0 := by
  have h := s2_left_r2_lo_op a1 a3 ha1 ha3
  unfold r2Raw fn23Params; dsimp only; push_cast
  exact lt_of_le_of_lt h.2 (by norm_num)

set_option maxHeartbeats 800000 in
private lemma s2_left_r2_hi_op (a1 : ℝ) (a3 : ℝ)
    (hi_a1 : Iv.mem ⟨(14783999 / 50000000 : ℚ), (14783999 / 50000000 : ℚ)⟩ a1)
    (hi_a3 : Iv.mem ⟨(1417658079131 / 5000000000000 : ℚ), (1417658079231 / 5000000000000 : ℚ)⟩ a3) :
    Iv.mem ⟨(27527 / 20000000000000 : ℚ), (3473 / 2000000000000 : ℚ)⟩ ((10505978120023 / 20000000000000 : ℝ) - (((3 : ℝ) * (1 / 10 : ℝ)) * ((1 : ℝ) - (((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((10505978120023 / 20000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (10505978120023 / 20000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) * ((((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((10505978120023 / 20000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (10505978120023 / 20000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (10505978120023 / 20000000000000 : ℝ)))))⁻¹))))) := by
  have h_c1 : Iv.mem ⟨(1 / 10 : ℚ), (1 / 10 : ℚ)⟩ (1 / 10 : ℝ) := Iv.mem_pt_r (1 / 10 : ℚ) (1 / 10 : ℝ) (by push_cast; norm_num)
  have h_c2 : Iv.mem ⟨(2 : ℚ), (2 : ℚ)⟩ (2 : ℝ) := Iv.mem_pt_r (2 : ℚ) (2 : ℝ) (by push_cast; norm_num)
  have h_c3 : Iv.mem ⟨(10 : ℚ), (10 : ℚ)⟩ (10 : ℝ) := Iv.mem_pt_r (10 : ℚ) (10 : ℝ) (by push_cast; norm_num)
  have h_c4 : Iv.mem ⟨(3 : ℚ), (3 : ℚ)⟩ (3 : ℝ) := Iv.mem_pt_r (3 : ℚ) (3 : ℝ) (by push_cast; norm_num)
  have h_c5 : Iv.mem ⟨(9 / 10 : ℚ), (9 / 10 : ℚ)⟩ (9 / 10 : ℝ) := Iv.mem_pt_r (9 / 10 : ℚ) (9 / 10 : ℝ) (by push_cast; norm_num)
  have h_c6 : Iv.mem ⟨(1 : ℚ), (1 : ℚ)⟩ (1 : ℝ) := Iv.mem_pt_r (1 : ℚ) (1 : ℝ) (by push_cast; norm_num)
  have h_c7 : Iv.mem ⟨(10505978120023 / 20000000000000 : ℚ), (10505978120023 / 20000000000000 : ℚ)⟩ (10505978120023 / 20000000000000 : ℝ) := Iv.mem_pt_r (10505978120023 / 20000000000000 : ℚ) (10505978120023 / 20000000000000 : ℝ) (by push_cast; norm_num)
  have h_m1 : Iv.mem ⟨(133055991 / 500000000 : ℚ), (133055991 / 500000000 : ℚ)⟩ ((9 / 10 : ℝ) * a1) := Iv.mem_mul_pp h_c5 hi_a1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s2 : Iv.mem ⟨(5183738480023 / 20000000000000 : ℚ), (5183738480023 / 20000000000000 : ℚ)⟩ ((10505978120023 / 20000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) := Iv.mem_sub_b h_c7 h_m1 (by norm_num) (by norm_num)
  have h_m3 : Iv.mem ⟨(47276901540103 / 100000000000000 : ℚ), (5909612692513 / 12500000000000 : ℚ)⟩ ((9 / 10 : ℝ) * (10505978120023 / 20000000000000 : ℝ)) := Iv.mem_mul_pp h_c5 h_c7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s4 : Iv.mem ⟨(-4730934989371 / 25000000000000 : ℚ), (-18923739955483 / 100000000000000 : ℚ)⟩ (a3 - ((9 / 10 : ℝ) * (10505978120023 / 20000000000000 : ℝ))) := Iv.mem_sub_b hi_a3 h_m3 (by norm_num) (by norm_num)
  have h_q5 : Iv.mem ⟨(1707551769 / 19531250000 : ℚ), (8742665057281 / 100000000000000 : ℚ)⟩ (a1 ^ 2) := Iv.mem_sq_nn hi_a1 (by norm_num) (by norm_num) (by norm_num)
  have h_m6 : Iv.mem ⟨(1707551769 / 9765625000 : ℚ), (8742665057281 / 50000000000000 : ℚ)⟩ ((2 : ℝ) * (a1 ^ 2)) := Iv.mem_mul_pp h_c2 h_q5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a7 : Iv.mem ⟨(2684114269 / 9765625000 : ℚ), (13742665057281 / 50000000000000 : ℚ)⟩ ((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) := Iv.mem_add_b h_c1 h_m6 (by norm_num) (by norm_num)
  have h_q8 : Iv.mem ⟨(6717786157317 / 100000000000000 : ℚ), (3358893078659 / 50000000000000 : ℚ)⟩ (((10505978120023 / 20000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2) := Iv.mem_sq_nn h_s2 (by norm_num) (by norm_num) (by norm_num)
  have h_m9 : Iv.mem ⟨(6717786157317 / 50000000000000 : ℚ), (3358893078659 / 25000000000000 : ℚ)⟩ ((2 : ℝ) * (((10505978120023 / 20000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2)) := Iv.mem_mul_pp h_c2 h_q8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a10 : Iv.mem ⟨(20460451214597 / 50000000000000 : ℚ), (20460451214599 / 50000000000000 : ℚ)⟩ (((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((10505978120023 / 20000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) := Iv.mem_add_b h_a7 h_m9 (by norm_num) (by norm_num)
  have h_q11 : Iv.mem ⟨(3581079339027 / 100000000000000 : ℚ), (716215867957 / 20000000000000 : ℚ)⟩ ((a3 - ((9 / 10 : ℝ) * (10505978120023 / 20000000000000 : ℝ))) ^ 2) := Iv.mem_sq_np h_s4 (by norm_num) (by norm_num) (by norm_num)
  have h_m12 : Iv.mem ⟨(3581079339027 / 50000000000000 : ℚ), (716215867957 / 10000000000000 : ℚ)⟩ ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (10505978120023 / 20000000000000 : ℝ))) ^ 2)) := Iv.mem_mul_pp h_c2 h_q11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a13 : Iv.mem ⟨(3005191319203 / 6250000000000 : ℚ), (1502595659649 / 3125000000000 : ℚ)⟩ ((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((10505978120023 / 20000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (10505978120023 / 20000000000000 : ℝ))) ^ 2))) := Iv.mem_add_b h_a10 h_m12 (by norm_num) (by norm_num)
  have h_a14 : Iv.mem ⟨(3630191319203 / 6250000000000 : ℚ), (1815095659649 / 3125000000000 : ℚ)⟩ (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((10505978120023 / 20000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (10505978120023 / 20000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) := Iv.mem_add_b h_a13 h_c1 (by norm_num) (by norm_num)
  have h_i15 : Iv.mem ⟨(1 / 10 : ℚ), (1 / 10 : ℚ)⟩ ((10 : ℝ)⁻¹) := Iv.mem_inv_pos_b h_c3 (by norm_num) (by norm_num) (by norm_num)
  have h_m16 : Iv.mem ⟨(1452076527681 / 25000000000000 : ℚ), (5808306110877 / 100000000000000 : ℚ)⟩ ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((10505978120023 / 20000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (10505978120023 / 20000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) := Iv.mem_mul_pp h_a14 h_i15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a17 : Iv.mem ⟨(26452076527681 / 25000000000000 : ℚ), (105808306110877 / 100000000000000 : ℚ)⟩ ((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((10505978120023 / 20000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (10505978120023 / 20000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) := Iv.mem_add_b h_c6 h_m16 (by norm_num) (by norm_num)
  have h_m18 : Iv.mem ⟨(6 : ℚ), (6 : ℚ)⟩ ((3 : ℝ) * (2 : ℝ)) := Iv.mem_mul_pp h_c4 h_c2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m19 : Iv.mem ⟨(-14192804968113 / 12500000000000 : ℚ), (-56771219866449 / 50000000000000 : ℚ)⟩ (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (10505978120023 / 20000000000000 : ℝ)))) := Iv.mem_mul_pn h_m18 h_s4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a20 : Iv.mem ⟨(-386706681709 / 5000000000000 : ℚ), (-7734133622021 / 100000000000000 : ℚ)⟩ (((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((10505978120023 / 20000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (10505978120023 / 20000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (10505978120023 / 20000000000000 : ℝ))))) := Iv.mem_add_b h_a17 h_m19 (by norm_num) (by norm_num)
  have h_m21 : Iv.mem ⟨(3 / 10 : ℚ), (3 / 10 : ℚ)⟩ ((3 : ℝ) * (1 / 10 : ℝ)) := Iv.mem_mul_pp h_c4 h_c1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i22 : Iv.mem ⟨(-1292969644528447 / 100000000000000 : ℚ), (-64648482124787 / 5000000000000 : ℚ)⟩ ((((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((10505978120023 / 20000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (10505978120023 / 20000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (10505978120023 / 20000000000000 : ℝ)))))⁻¹) := Iv.mem_inv_neg_b h_a20 (by norm_num) (by norm_num) (by norm_num)
  have h_m23 : Iv.mem ⟨(-75099634874931 / 100000000000000 : ℚ), (-37549817377443 / 50000000000000 : ℚ)⟩ (((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((10505978120023 / 20000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (10505978120023 / 20000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) * ((((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((10505978120023 / 20000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (10505978120023 / 20000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (10505978120023 / 20000000000000 : ℝ)))))⁻¹)) := Iv.mem_mul_pn h_m16 h_i22 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s24 : Iv.mem ⟨(87549817377443 / 50000000000000 : ℚ), (175099634874931 / 100000000000000 : ℚ)⟩ ((1 : ℝ) - (((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((10505978120023 / 20000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (10505978120023 / 20000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) * ((((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((10505978120023 / 20000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (10505978120023 / 20000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (10505978120023 / 20000000000000 : ℝ)))))⁻¹))) := Iv.mem_sub_b h_c6 h_m23 (by norm_num) (by norm_num)
  have h_m25 : Iv.mem ⟨(10505978085293 / 20000000000000 : ℚ), (656623630781 / 1250000000000 : ℚ)⟩ (((3 : ℝ) * (1 / 10 : ℝ)) * ((1 : ℝ) - (((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((10505978120023 / 20000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (10505978120023 / 20000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) * ((((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((10505978120023 / 20000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (10505978120023 / 20000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (10505978120023 / 20000000000000 : ℝ)))))⁻¹)))) := Iv.mem_mul_pp h_m21 h_s24 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s26 : Iv.mem ⟨(27527 / 20000000000000 : ℚ), (3473 / 2000000000000 : ℚ)⟩ ((10505978120023 / 20000000000000 : ℝ) - (((3 : ℝ) * (1 / 10 : ℝ)) * ((1 : ℝ) - (((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((10505978120023 / 20000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (10505978120023 / 20000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) * ((((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((10505978120023 / 20000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (10505978120023 / 20000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (10505978120023 / 20000000000000 : ℝ)))))⁻¹))))) := Iv.mem_sub_b h_c7 h_m25 (by norm_num) (by norm_num)
  exact h_s26
private lemma s2_left_r2_hi (a1 a3 : ℝ)
    (ha1 : Iv.mem ⟨(14783999 / 50000000 : ℚ), (14783999 / 50000000 : ℚ)⟩ a1)
    (ha3 : Iv.mem ⟨(1417658079131 / 5000000000000 : ℚ), (1417658079231 / 5000000000000 : ℚ)⟩ a3) :
    0 < r2Raw fn23Params a1 (10505978120023 / 20000000000000 : ℚ) a3 := by
  have h := s2_left_r2_hi_op a1 a3 ha1 ha3
  unfold r2Raw fn23Params; dsimp only; push_cast
  exact lt_of_lt_of_le (by norm_num) h.1


set_option maxHeartbeats 800000 in
private lemma s2_right_f3_lo_op (a1 : ℝ) (a2 : ℝ)
    (hi_a1 : Iv.mem ⟨(14784199 / 50000000 : ℚ), (14784199 / 50000000 : ℚ)⟩ a1)
    (hi_a2 : Iv.mem ⟨(26264945946839 / 50000000000000 : ℚ), (26264945956839 / 50000000000000 : ℚ)⟩ a2) :
    Iv.mem ⟨(-15237 / 100000000000000 : ℚ), (-1373 / 25000000000000 : ℚ)⟩ (((28353158789449 / 100000000000000 : ℝ) * ((10 : ℝ) + (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * (((28353158789449 / 100000000000000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ)))) - (((3 : ℝ) * (10 : ℝ)) * (1 / 10 : ℝ))) := by
  have h_c1 : Iv.mem ⟨(1 / 10 : ℚ), (1 / 10 : ℚ)⟩ (1 / 10 : ℝ) := Iv.mem_pt_r (1 / 10 : ℚ) (1 / 10 : ℝ) (by push_cast; norm_num)
  have h_c2 : Iv.mem ⟨(2 : ℚ), (2 : ℚ)⟩ (2 : ℝ) := Iv.mem_pt_r (2 : ℚ) (2 : ℝ) (by push_cast; norm_num)
  have h_c3 : Iv.mem ⟨(10 : ℚ), (10 : ℚ)⟩ (10 : ℝ) := Iv.mem_pt_r (10 : ℚ) (10 : ℝ) (by push_cast; norm_num)
  have h_c4 : Iv.mem ⟨(3 : ℚ), (3 : ℚ)⟩ (3 : ℝ) := Iv.mem_pt_r (3 : ℚ) (3 : ℝ) (by push_cast; norm_num)
  have h_c5 : Iv.mem ⟨(9 / 10 : ℚ), (9 / 10 : ℚ)⟩ (9 / 10 : ℝ) := Iv.mem_pt_r (9 / 10 : ℚ) (9 / 10 : ℝ) (by push_cast; norm_num)
  have h_c6 : Iv.mem ⟨(28353158789449 / 100000000000000 : ℚ), (28353158789449 / 100000000000000 : ℚ)⟩ (28353158789449 / 100000000000000 : ℝ) := Iv.mem_pt_r (28353158789449 / 100000000000000 : ℚ) (28353158789449 / 100000000000000 : ℝ) (by push_cast; norm_num)
  have h_m1 : Iv.mem ⟨(133057791 / 500000000 : ℚ), (133057791 / 500000000 : ℚ)⟩ ((9 / 10 : ℝ) * a1) := Iv.mem_mul_pp h_c5 hi_a1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s2 : Iv.mem ⟨(12959166846839 / 50000000000000 : ℚ), (12959166856839 / 50000000000000 : ℚ)⟩ (a2 - ((9 / 10 : ℝ) * a1)) := Iv.mem_sub_b hi_a2 h_m1 (by norm_num) (by norm_num)
  have h_m3 : Iv.mem ⟨(4727690270431 / 10000000000000 : ℚ), (47276902722311 / 100000000000000 : ℚ)⟩ ((9 / 10 : ℝ) * a2) := Iv.mem_mul_pp h_c5 hi_a2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s4 : Iv.mem ⟨(-9461871966431 / 50000000000000 : ℚ), (-18923743914861 / 100000000000000 : ℚ)⟩ ((28353158789449 / 100000000000000 : ℝ) - ((9 / 10 : ℝ) * a2)) := Iv.mem_sub_b h_c6 h_m3 (by norm_num) (by norm_num)
  have h_q5 : Iv.mem ⟨(546431350179 / 6250000000000 : ℚ), (1748580320573 / 20000000000000 : ℚ)⟩ (a1 ^ 2) := Iv.mem_sq_nn hi_a1 (by norm_num) (by norm_num) (by norm_num)
  have h_m6 : Iv.mem ⟨(546431350179 / 3125000000000 : ℚ), (1748580320573 / 10000000000000 : ℚ)⟩ ((2 : ℝ) * (a1 ^ 2)) := Iv.mem_mul_pp h_c2 h_q5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a7 : Iv.mem ⟨(858931350179 / 3125000000000 : ℚ), (2748580320573 / 10000000000000 : ℚ)⟩ ((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) := Iv.mem_add_b h_c1 h_m6 (by norm_num) (by norm_num)
  have h_q8 : Iv.mem ⟨(839700026821 / 12500000000000 : ℚ), (839700028117 / 12500000000000 : ℚ)⟩ ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2) := Iv.mem_sq_nn h_s2 (by norm_num) (by norm_num) (by norm_num)
  have h_m9 : Iv.mem ⟨(839700026821 / 6250000000000 : ℚ), (839700028117 / 6250000000000 : ℚ)⟩ ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2)) := Iv.mem_mul_pp h_c2 h_q8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a10 : Iv.mem ⟨(2557562727179 / 6250000000000 : ℚ), (20460501827801 / 50000000000000 : ℚ)⟩ (((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) := Iv.mem_add_b h_a7 h_m9 (by norm_num) (by norm_num)
  have h_q11 : Iv.mem ⟨(223817552347 / 6250000000000 : ℚ), (1790540422183 / 50000000000000 : ℚ)⟩ (((28353158789449 / 100000000000000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2) := Iv.mem_sq_np h_s4 (by norm_num) (by norm_num) (by norm_num)
  have h_m12 : Iv.mem ⟨(223817552347 / 3125000000000 : ℚ), (1790540422183 / 25000000000000 : ℚ)⟩ ((2 : ℝ) * (((28353158789449 / 100000000000000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2)) := Iv.mem_mul_pp h_c2 h_q11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a13 : Iv.mem ⟨(3005197831873 / 6250000000000 : ℚ), (24041582672167 / 50000000000000 : ℚ)⟩ ((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * (((28353158789449 / 100000000000000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2))) := Iv.mem_add_b h_a10 h_m12 (by norm_num) (by norm_num)
  have h_a14 : Iv.mem ⟨(3630197831873 / 6250000000000 : ℚ), (29041582672167 / 50000000000000 : ℚ)⟩ (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * (((28353158789449 / 100000000000000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ)) := Iv.mem_add_b h_a13 h_c1 (by norm_num) (by norm_num)
  have h_a15 : Iv.mem ⟨(66130197831873 / 6250000000000 : ℚ), (529041582672167 / 50000000000000 : ℚ)⟩ ((10 : ℝ) + (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * (((28353158789449 / 100000000000000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ))) := Iv.mem_add_b h_c3 h_a14 (by norm_num) (by norm_num)
  have h_m16 : Iv.mem ⟨(299999999984763 / 100000000000000 : ℚ), (74999999998627 / 25000000000000 : ℚ)⟩ ((28353158789449 / 100000000000000 : ℝ) * ((10 : ℝ) + (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * (((28353158789449 / 100000000000000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ)))) := Iv.mem_mul_pp h_c6 h_a15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m17 : Iv.mem ⟨(30 : ℚ), (30 : ℚ)⟩ ((3 : ℝ) * (10 : ℝ)) := Iv.mem_mul_pp h_c4 h_c3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m18 : Iv.mem ⟨(3 : ℚ), (3 : ℚ)⟩ (((3 : ℝ) * (10 : ℝ)) * (1 / 10 : ℝ)) := Iv.mem_mul_pp h_m17 h_c1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s19 : Iv.mem ⟨(-15237 / 100000000000000 : ℚ), (-1373 / 25000000000000 : ℚ)⟩ (((28353158789449 / 100000000000000 : ℝ) * ((10 : ℝ) + (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * (((28353158789449 / 100000000000000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ)))) - (((3 : ℝ) * (10 : ℝ)) * (1 / 10 : ℝ))) := Iv.mem_sub_b h_m16 h_m18 (by norm_num) (by norm_num)
  exact h_s19
private lemma s2_right_f3_lo (a1 a2 : ℝ)
    (ha1 : Iv.mem ⟨(14784199 / 50000000 : ℚ), (14784199 / 50000000 : ℚ)⟩ a1)
    (ha2 : Iv.mem ⟨(26264945946839 / 50000000000000 : ℚ), (26264945956839 / 50000000000000 : ℚ)⟩ a2) :
    f3T23Z fn23Params a1 a2 (28353158789449 / 100000000000000 : ℚ) < 0 := by
  have h := s2_right_f3_lo_op a1 a2 ha1 ha2
  unfold f3T23Z fn23Params; dsimp only; push_cast
  exact lt_of_le_of_lt h.2 (by norm_num)

set_option maxHeartbeats 800000 in
private lemma s2_right_f3_hi_op (a1 : ℝ) (a2 : ℝ)
    (hi_a1 : Iv.mem ⟨(14784199 / 50000000 : ℚ), (14784199 / 50000000 : ℚ)⟩ a1)
    (hi_a2 : Iv.mem ⟨(26264945946839 / 50000000000000 : ℚ), (26264945956839 / 50000000000000 : ℚ)⟩ a2) :
    Iv.mem ⟨(1099 / 20000000000000 : ℚ), (381 / 2500000000000 : ℚ)⟩ (((28353158791449 / 100000000000000 : ℝ) * ((10 : ℝ) + (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * (((28353158791449 / 100000000000000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ)))) - (((3 : ℝ) * (10 : ℝ)) * (1 / 10 : ℝ))) := by
  have h_c1 : Iv.mem ⟨(1 / 10 : ℚ), (1 / 10 : ℚ)⟩ (1 / 10 : ℝ) := Iv.mem_pt_r (1 / 10 : ℚ) (1 / 10 : ℝ) (by push_cast; norm_num)
  have h_c2 : Iv.mem ⟨(2 : ℚ), (2 : ℚ)⟩ (2 : ℝ) := Iv.mem_pt_r (2 : ℚ) (2 : ℝ) (by push_cast; norm_num)
  have h_c3 : Iv.mem ⟨(10 : ℚ), (10 : ℚ)⟩ (10 : ℝ) := Iv.mem_pt_r (10 : ℚ) (10 : ℝ) (by push_cast; norm_num)
  have h_c4 : Iv.mem ⟨(3 : ℚ), (3 : ℚ)⟩ (3 : ℝ) := Iv.mem_pt_r (3 : ℚ) (3 : ℝ) (by push_cast; norm_num)
  have h_c5 : Iv.mem ⟨(9 / 10 : ℚ), (9 / 10 : ℚ)⟩ (9 / 10 : ℝ) := Iv.mem_pt_r (9 / 10 : ℚ) (9 / 10 : ℝ) (by push_cast; norm_num)
  have h_c6 : Iv.mem ⟨(28353158791449 / 100000000000000 : ℚ), (28353158791449 / 100000000000000 : ℚ)⟩ (28353158791449 / 100000000000000 : ℝ) := Iv.mem_pt_r (28353158791449 / 100000000000000 : ℚ) (28353158791449 / 100000000000000 : ℝ) (by push_cast; norm_num)
  have h_m1 : Iv.mem ⟨(133057791 / 500000000 : ℚ), (133057791 / 500000000 : ℚ)⟩ ((9 / 10 : ℝ) * a1) := Iv.mem_mul_pp h_c5 hi_a1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s2 : Iv.mem ⟨(12959166846839 / 50000000000000 : ℚ), (12959166856839 / 50000000000000 : ℚ)⟩ (a2 - ((9 / 10 : ℝ) * a1)) := Iv.mem_sub_b hi_a2 h_m1 (by norm_num) (by norm_num)
  have h_m3 : Iv.mem ⟨(4727690270431 / 10000000000000 : ℚ), (47276902722311 / 100000000000000 : ℚ)⟩ ((9 / 10 : ℝ) * a2) := Iv.mem_mul_pp h_c5 hi_a2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s4 : Iv.mem ⟨(-9461871965431 / 50000000000000 : ℚ), (-18923743912861 / 100000000000000 : ℚ)⟩ ((28353158791449 / 100000000000000 : ℝ) - ((9 / 10 : ℝ) * a2)) := Iv.mem_sub_b h_c6 h_m3 (by norm_num) (by norm_num)
  have h_q5 : Iv.mem ⟨(546431350179 / 6250000000000 : ℚ), (1748580320573 / 20000000000000 : ℚ)⟩ (a1 ^ 2) := Iv.mem_sq_nn hi_a1 (by norm_num) (by norm_num) (by norm_num)
  have h_m6 : Iv.mem ⟨(546431350179 / 3125000000000 : ℚ), (1748580320573 / 10000000000000 : ℚ)⟩ ((2 : ℝ) * (a1 ^ 2)) := Iv.mem_mul_pp h_c2 h_q5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a7 : Iv.mem ⟨(858931350179 / 3125000000000 : ℚ), (2748580320573 / 10000000000000 : ℚ)⟩ ((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) := Iv.mem_add_b h_c1 h_m6 (by norm_num) (by norm_num)
  have h_q8 : Iv.mem ⟨(839700026821 / 12500000000000 : ℚ), (839700028117 / 12500000000000 : ℚ)⟩ ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2) := Iv.mem_sq_nn h_s2 (by norm_num) (by norm_num) (by norm_num)
  have h_m9 : Iv.mem ⟨(839700026821 / 6250000000000 : ℚ), (839700028117 / 6250000000000 : ℚ)⟩ ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2)) := Iv.mem_mul_pp h_c2 h_q8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a10 : Iv.mem ⟨(2557562727179 / 6250000000000 : ℚ), (20460501827801 / 50000000000000 : ℚ)⟩ (((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) := Iv.mem_add_b h_a7 h_m9 (by norm_num) (by norm_num)
  have h_q11 : Iv.mem ⟨(716216167359 / 20000000000000 : ℚ), (3581080843609 / 100000000000000 : ℚ)⟩ (((28353158791449 / 100000000000000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2) := Iv.mem_sq_np h_s4 (by norm_num) (by norm_num) (by norm_num)
  have h_m12 : Iv.mem ⟨(716216167359 / 10000000000000 : ℚ), (3581080843609 / 50000000000000 : ℚ)⟩ ((2 : ℝ) * (((28353158791449 / 100000000000000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2)) := Iv.mem_mul_pp h_c2 h_q11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a13 : Iv.mem ⟨(24041582654227 / 50000000000000 : ℚ), (2404158267141 / 5000000000000 : ℚ)⟩ ((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * (((28353158791449 / 100000000000000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2))) := Iv.mem_add_b h_a10 h_m12 (by norm_num) (by norm_num)
  have h_a14 : Iv.mem ⟨(29041582654227 / 50000000000000 : ℚ), (2904158267141 / 5000000000000 : ℚ)⟩ (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * (((28353158791449 / 100000000000000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ)) := Iv.mem_add_b h_a13 h_c1 (by norm_num) (by norm_num)
  have h_a15 : Iv.mem ⟨(529041582654227 / 50000000000000 : ℚ), (52904158267141 / 5000000000000 : ℚ)⟩ ((10 : ℝ) + (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * (((28353158791449 / 100000000000000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ))) := Iv.mem_add_b h_c3 h_a14 (by norm_num) (by norm_num)
  have h_m16 : Iv.mem ⟨(60000000001099 / 20000000000000 : ℚ), (7500000000381 / 2500000000000 : ℚ)⟩ ((28353158791449 / 100000000000000 : ℝ) * ((10 : ℝ) + (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * (((28353158791449 / 100000000000000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ)))) := Iv.mem_mul_pp h_c6 h_a15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m17 : Iv.mem ⟨(30 : ℚ), (30 : ℚ)⟩ ((3 : ℝ) * (10 : ℝ)) := Iv.mem_mul_pp h_c4 h_c3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m18 : Iv.mem ⟨(3 : ℚ), (3 : ℚ)⟩ (((3 : ℝ) * (10 : ℝ)) * (1 / 10 : ℝ)) := Iv.mem_mul_pp h_m17 h_c1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s19 : Iv.mem ⟨(1099 / 20000000000000 : ℚ), (381 / 2500000000000 : ℚ)⟩ (((28353158791449 / 100000000000000 : ℝ) * ((10 : ℝ) + (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * (((28353158791449 / 100000000000000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ)))) - (((3 : ℝ) * (10 : ℝ)) * (1 / 10 : ℝ))) := Iv.mem_sub_b h_m16 h_m18 (by norm_num) (by norm_num)
  exact h_s19
private lemma s2_right_f3_hi (a1 a2 : ℝ)
    (ha1 : Iv.mem ⟨(14784199 / 50000000 : ℚ), (14784199 / 50000000 : ℚ)⟩ a1)
    (ha2 : Iv.mem ⟨(26264945946839 / 50000000000000 : ℚ), (26264945956839 / 50000000000000 : ℚ)⟩ a2) :
    0 < f3T23Z fn23Params a1 a2 (28353158791449 / 100000000000000 : ℚ) := by
  have h := s2_right_f3_hi_op a1 a2 ha1 ha2
  unfold f3T23Z fn23Params; dsimp only; push_cast
  exact lt_of_lt_of_le (by norm_num) h.1

set_option maxHeartbeats 800000 in
private lemma s2_right_r2_lo_op (a1 : ℝ) (a3 : ℝ)
    (hi_a1 : Iv.mem ⟨(14784199 / 50000000 : ℚ), (14784199 / 50000000 : ℚ)⟩ a1)
    (hi_a3 : Iv.mem ⟨(28353158789449 / 100000000000000 : ℚ), (28353158791449 / 100000000000000 : ℚ)⟩ a3) :
    Iv.mem ⟨(-4341 / 2500000000000 : ℚ), (-68813 / 50000000000000 : ℚ)⟩ ((26264945946839 / 50000000000000 : ℝ) - (((3 : ℝ) * (1 / 10 : ℝ)) * ((1 : ℝ) - (((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((26264945946839 / 50000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (26264945946839 / 50000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) * ((((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((26264945946839 / 50000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (26264945946839 / 50000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (26264945946839 / 50000000000000 : ℝ)))))⁻¹))))) := by
  have h_c1 : Iv.mem ⟨(1 / 10 : ℚ), (1 / 10 : ℚ)⟩ (1 / 10 : ℝ) := Iv.mem_pt_r (1 / 10 : ℚ) (1 / 10 : ℝ) (by push_cast; norm_num)
  have h_c2 : Iv.mem ⟨(2 : ℚ), (2 : ℚ)⟩ (2 : ℝ) := Iv.mem_pt_r (2 : ℚ) (2 : ℝ) (by push_cast; norm_num)
  have h_c3 : Iv.mem ⟨(10 : ℚ), (10 : ℚ)⟩ (10 : ℝ) := Iv.mem_pt_r (10 : ℚ) (10 : ℝ) (by push_cast; norm_num)
  have h_c4 : Iv.mem ⟨(3 : ℚ), (3 : ℚ)⟩ (3 : ℝ) := Iv.mem_pt_r (3 : ℚ) (3 : ℝ) (by push_cast; norm_num)
  have h_c5 : Iv.mem ⟨(9 / 10 : ℚ), (9 / 10 : ℚ)⟩ (9 / 10 : ℝ) := Iv.mem_pt_r (9 / 10 : ℚ) (9 / 10 : ℝ) (by push_cast; norm_num)
  have h_c6 : Iv.mem ⟨(1 : ℚ), (1 : ℚ)⟩ (1 : ℝ) := Iv.mem_pt_r (1 : ℚ) (1 : ℝ) (by push_cast; norm_num)
  have h_c7 : Iv.mem ⟨(26264945946839 / 50000000000000 : ℚ), (26264945946839 / 50000000000000 : ℚ)⟩ (26264945946839 / 50000000000000 : ℝ) := Iv.mem_pt_r (26264945946839 / 50000000000000 : ℚ) (26264945946839 / 50000000000000 : ℝ) (by push_cast; norm_num)
  have h_m1 : Iv.mem ⟨(133057791 / 500000000 : ℚ), (133057791 / 500000000 : ℚ)⟩ ((9 / 10 : ℝ) * a1) := Iv.mem_mul_pp h_c5 hi_a1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s2 : Iv.mem ⟨(12959166846839 / 50000000000000 : ℚ), (12959166846839 / 50000000000000 : ℚ)⟩ ((26264945946839 / 50000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) := Iv.mem_sub_b h_c7 h_m1 (by norm_num) (by norm_num)
  have h_m3 : Iv.mem ⟨(4727690270431 / 10000000000000 : ℚ), (47276902704311 / 100000000000000 : ℚ)⟩ ((9 / 10 : ℝ) * (26264945946839 / 50000000000000 : ℝ)) := Iv.mem_mul_pp h_c5 h_c7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s4 : Iv.mem ⟨(-9461871957431 / 50000000000000 : ℚ), (-18923743912861 / 100000000000000 : ℚ)⟩ (a3 - ((9 / 10 : ℝ) * (26264945946839 / 50000000000000 : ℝ))) := Iv.mem_sub_b hi_a3 h_m3 (by norm_num) (by norm_num)
  have h_q5 : Iv.mem ⟨(546431350179 / 6250000000000 : ℚ), (1748580320573 / 20000000000000 : ℚ)⟩ (a1 ^ 2) := Iv.mem_sq_nn hi_a1 (by norm_num) (by norm_num) (by norm_num)
  have h_m6 : Iv.mem ⟨(546431350179 / 3125000000000 : ℚ), (1748580320573 / 10000000000000 : ℚ)⟩ ((2 : ℝ) * (a1 ^ 2)) := Iv.mem_mul_pp h_c2 h_q5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a7 : Iv.mem ⟨(858931350179 / 3125000000000 : ℚ), (2748580320573 / 10000000000000 : ℚ)⟩ ((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) := Iv.mem_add_b h_c1 h_m6 (by norm_num) (by norm_num)
  have h_q8 : Iv.mem ⟨(839700026821 / 12500000000000 : ℚ), (6717600214569 / 100000000000000 : ℚ)⟩ (((26264945946839 / 50000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2) := Iv.mem_sq_nn h_s2 (by norm_num) (by norm_num) (by norm_num)
  have h_m9 : Iv.mem ⟨(839700026821 / 6250000000000 : ℚ), (6717600214569 / 50000000000000 : ℚ)⟩ ((2 : ℝ) * (((26264945946839 / 50000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2)) := Iv.mem_mul_pp h_c2 h_q8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a10 : Iv.mem ⟨(2557562727179 / 6250000000000 : ℚ), (10230250908717 / 25000000000000 : ℚ)⟩ (((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((26264945946839 / 50000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) := Iv.mem_add_b h_a7 h_m9 (by norm_num) (by norm_num)
  have h_q11 : Iv.mem ⟨(716216167359 / 20000000000000 : ℚ), (3581080837553 / 100000000000000 : ℚ)⟩ ((a3 - ((9 / 10 : ℝ) * (26264945946839 / 50000000000000 : ℝ))) ^ 2) := Iv.mem_sq_np h_s4 (by norm_num) (by norm_num) (by norm_num)
  have h_m12 : Iv.mem ⟨(716216167359 / 10000000000000 : ℚ), (3581080837553 / 50000000000000 : ℚ)⟩ ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (26264945946839 / 50000000000000 : ℝ))) ^ 2)) := Iv.mem_mul_pp h_c2 h_q11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a13 : Iv.mem ⟨(24041582654227 / 50000000000000 : ℚ), (24041582654987 / 50000000000000 : ℚ)⟩ ((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((26264945946839 / 50000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (26264945946839 / 50000000000000 : ℝ))) ^ 2))) := Iv.mem_add_b h_a10 h_m12 (by norm_num) (by norm_num)
  have h_a14 : Iv.mem ⟨(29041582654227 / 50000000000000 : ℚ), (29041582654987 / 50000000000000 : ℚ)⟩ (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((26264945946839 / 50000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (26264945946839 / 50000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) := Iv.mem_add_b h_a13 h_c1 (by norm_num) (by norm_num)
  have h_i15 : Iv.mem ⟨(1 / 10 : ℚ), (1 / 10 : ℚ)⟩ ((10 : ℝ)⁻¹) := Iv.mem_inv_pos_b h_c3 (by norm_num) (by norm_num) (by norm_num)
  have h_m16 : Iv.mem ⟨(1161663306169 / 20000000000000 : ℚ), (2904158265499 / 50000000000000 : ℚ)⟩ ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((26264945946839 / 50000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (26264945946839 / 50000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) := Iv.mem_mul_pp h_a14 h_i15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a17 : Iv.mem ⟨(21161663306169 / 20000000000000 : ℚ), (52904158265499 / 50000000000000 : ℚ)⟩ ((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((26264945946839 / 50000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (26264945946839 / 50000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) := Iv.mem_add_b h_c6 h_m16 (by norm_num) (by norm_num)
  have h_m18 : Iv.mem ⟨(6 : ℚ), (6 : ℚ)⟩ ((3 : ℝ) * (2 : ℝ)) := Iv.mem_mul_pp h_c4 h_c2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m19 : Iv.mem ⟨(-28385615872293 / 25000000000000 : ℚ), (-56771231738583 / 50000000000000 : ℚ)⟩ (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (26264945946839 / 50000000000000 : ℝ)))) := Iv.mem_mul_pn h_m18 h_s4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a20 : Iv.mem ⟨(-7734146958327 / 100000000000000 : ℚ), (-966768368271 / 12500000000000 : ℚ)⟩ (((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((26264945946839 / 50000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (26264945946839 / 50000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (26264945946839 / 50000000000000 : ℝ))))) := Iv.mem_add_b h_a17 h_m19 (by norm_num) (by norm_num)
  have h_m21 : Iv.mem ⟨(3 / 10 : ℚ), (3 / 10 : ℚ)⟩ ((3 : ℝ) * (1 / 10 : ℝ)) := Iv.mem_mul_pp h_c4 h_c1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i22 : Iv.mem ⟨(-1292967417040693 / 100000000000000 : ℚ), (-1292967415007993 / 100000000000000 : ℚ)⟩ ((((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((26264945946839 / 50000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (26264945946839 / 50000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (26264945946839 / 50000000000000 : ℝ)))))⁻¹) := Iv.mem_inv_neg_b h_a20 (by norm_num) (by norm_num) (by norm_num)
  have h_m23 : Iv.mem ⟨(-75099640224393 / 100000000000000 : ℚ), (-18774910026087 / 25000000000000 : ℚ)⟩ (((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((26264945946839 / 50000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (26264945946839 / 50000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) * ((((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((26264945946839 / 50000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (26264945946839 / 50000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (26264945946839 / 50000000000000 : ℝ)))))⁻¹)) := Iv.mem_mul_pn h_m16 h_i22 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s24 : Iv.mem ⟨(43774910026087 / 25000000000000 : ℚ), (175099640224393 / 100000000000000 : ℚ)⟩ ((1 : ℝ) - (((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((26264945946839 / 50000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (26264945946839 / 50000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) * ((((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((26264945946839 / 50000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (26264945946839 / 50000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (26264945946839 / 50000000000000 : ℝ)))))⁻¹))) := Iv.mem_sub_b h_c6 h_m23 (by norm_num) (by norm_num)
  have h_m25 : Iv.mem ⟨(6566236503913 / 12500000000000 : ℚ), (26264946033659 / 50000000000000 : ℚ)⟩ (((3 : ℝ) * (1 / 10 : ℝ)) * ((1 : ℝ) - (((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((26264945946839 / 50000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (26264945946839 / 50000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) * ((((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((26264945946839 / 50000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (26264945946839 / 50000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (26264945946839 / 50000000000000 : ℝ)))))⁻¹)))) := Iv.mem_mul_pp h_m21 h_s24 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s26 : Iv.mem ⟨(-4341 / 2500000000000 : ℚ), (-68813 / 50000000000000 : ℚ)⟩ ((26264945946839 / 50000000000000 : ℝ) - (((3 : ℝ) * (1 / 10 : ℝ)) * ((1 : ℝ) - (((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((26264945946839 / 50000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (26264945946839 / 50000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) * ((((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((26264945946839 / 50000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (26264945946839 / 50000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (26264945946839 / 50000000000000 : ℝ)))))⁻¹))))) := Iv.mem_sub_b h_c7 h_m25 (by norm_num) (by norm_num)
  exact h_s26
private lemma s2_right_r2_lo (a1 a3 : ℝ)
    (ha1 : Iv.mem ⟨(14784199 / 50000000 : ℚ), (14784199 / 50000000 : ℚ)⟩ a1)
    (ha3 : Iv.mem ⟨(28353158789449 / 100000000000000 : ℚ), (28353158791449 / 100000000000000 : ℚ)⟩ a3) :
    r2Raw fn23Params a1 (26264945946839 / 50000000000000 : ℚ) a3 < 0 := by
  have h := s2_right_r2_lo_op a1 a3 ha1 ha3
  unfold r2Raw fn23Params; dsimp only; push_cast
  exact lt_of_le_of_lt h.2 (by norm_num)

set_option maxHeartbeats 800000 in
private lemma s2_right_r2_hi_op (a1 : ℝ) (a3 : ℝ)
    (hi_a1 : Iv.mem ⟨(14784199 / 50000000 : ℚ), (14784199 / 50000000 : ℚ)⟩ a1)
    (hi_a3 : Iv.mem ⟨(28353158789449 / 100000000000000 : ℚ), (28353158791449 / 100000000000000 : ℚ)⟩ a3) :
    Iv.mem ⟨(137631 / 100000000000000 : ℚ), (86823 / 50000000000000 : ℚ)⟩ ((26264945956839 / 50000000000000 : ℝ) - (((3 : ℝ) * (1 / 10 : ℝ)) * ((1 : ℝ) - (((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((26264945956839 / 50000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (26264945956839 / 50000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) * ((((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((26264945956839 / 50000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (26264945956839 / 50000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (26264945956839 / 50000000000000 : ℝ)))))⁻¹))))) := by
  have h_c1 : Iv.mem ⟨(1 / 10 : ℚ), (1 / 10 : ℚ)⟩ (1 / 10 : ℝ) := Iv.mem_pt_r (1 / 10 : ℚ) (1 / 10 : ℝ) (by push_cast; norm_num)
  have h_c2 : Iv.mem ⟨(2 : ℚ), (2 : ℚ)⟩ (2 : ℝ) := Iv.mem_pt_r (2 : ℚ) (2 : ℝ) (by push_cast; norm_num)
  have h_c3 : Iv.mem ⟨(10 : ℚ), (10 : ℚ)⟩ (10 : ℝ) := Iv.mem_pt_r (10 : ℚ) (10 : ℝ) (by push_cast; norm_num)
  have h_c4 : Iv.mem ⟨(3 : ℚ), (3 : ℚ)⟩ (3 : ℝ) := Iv.mem_pt_r (3 : ℚ) (3 : ℝ) (by push_cast; norm_num)
  have h_c5 : Iv.mem ⟨(9 / 10 : ℚ), (9 / 10 : ℚ)⟩ (9 / 10 : ℝ) := Iv.mem_pt_r (9 / 10 : ℚ) (9 / 10 : ℝ) (by push_cast; norm_num)
  have h_c6 : Iv.mem ⟨(1 : ℚ), (1 : ℚ)⟩ (1 : ℝ) := Iv.mem_pt_r (1 : ℚ) (1 : ℝ) (by push_cast; norm_num)
  have h_c7 : Iv.mem ⟨(26264945956839 / 50000000000000 : ℚ), (26264945956839 / 50000000000000 : ℚ)⟩ (26264945956839 / 50000000000000 : ℝ) := Iv.mem_pt_r (26264945956839 / 50000000000000 : ℚ) (26264945956839 / 50000000000000 : ℝ) (by push_cast; norm_num)
  have h_m1 : Iv.mem ⟨(133057791 / 500000000 : ℚ), (133057791 / 500000000 : ℚ)⟩ ((9 / 10 : ℝ) * a1) := Iv.mem_mul_pp h_c5 hi_a1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s2 : Iv.mem ⟨(12959166856839 / 50000000000000 : ℚ), (12959166856839 / 50000000000000 : ℚ)⟩ ((26264945956839 / 50000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) := Iv.mem_sub_b h_c7 h_m1 (by norm_num) (by norm_num)
  have h_m3 : Iv.mem ⟨(4727690272231 / 10000000000000 : ℚ), (47276902722311 / 100000000000000 : ℚ)⟩ ((9 / 10 : ℝ) * (26264945956839 / 50000000000000 : ℝ)) := Iv.mem_mul_pp h_c5 h_c7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s4 : Iv.mem ⟨(-9461871966431 / 50000000000000 : ℚ), (-18923743930861 / 100000000000000 : ℚ)⟩ (a3 - ((9 / 10 : ℝ) * (26264945956839 / 50000000000000 : ℝ))) := Iv.mem_sub_b hi_a3 h_m3 (by norm_num) (by norm_num)
  have h_q5 : Iv.mem ⟨(546431350179 / 6250000000000 : ℚ), (1748580320573 / 20000000000000 : ℚ)⟩ (a1 ^ 2) := Iv.mem_sq_nn hi_a1 (by norm_num) (by norm_num) (by norm_num)
  have h_m6 : Iv.mem ⟨(546431350179 / 3125000000000 : ℚ), (1748580320573 / 10000000000000 : ℚ)⟩ ((2 : ℝ) * (a1 ^ 2)) := Iv.mem_mul_pp h_c2 h_q5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a7 : Iv.mem ⟨(858931350179 / 3125000000000 : ℚ), (2748580320573 / 10000000000000 : ℚ)⟩ ((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) := Iv.mem_add_b h_c1 h_m6 (by norm_num) (by norm_num)
  have h_q8 : Iv.mem ⟨(1343520044987 / 20000000000000 : ℚ), (839700028117 / 12500000000000 : ℚ)⟩ (((26264945956839 / 50000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2) := Iv.mem_sq_nn h_s2 (by norm_num) (by norm_num) (by norm_num)
  have h_m9 : Iv.mem ⟨(1343520044987 / 10000000000000 : ℚ), (839700028117 / 6250000000000 : ℚ)⟩ ((2 : ℝ) * (((26264945956839 / 50000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2)) := Iv.mem_mul_pp h_c2 h_q8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a10 : Iv.mem ⟨(20460501827799 / 50000000000000 : ℚ), (20460501827801 / 50000000000000 : ℚ)⟩ (((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((26264945956839 / 50000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) := Iv.mem_add_b h_a7 h_m9 (by norm_num) (by norm_num)
  have h_q11 : Iv.mem ⟨(3581080843607 / 100000000000000 : ℚ), (1790540422183 / 50000000000000 : ℚ)⟩ ((a3 - ((9 / 10 : ℝ) * (26264945956839 / 50000000000000 : ℝ))) ^ 2) := Iv.mem_sq_np h_s4 (by norm_num) (by norm_num) (by norm_num)
  have h_m12 : Iv.mem ⟨(3581080843607 / 50000000000000 : ℚ), (1790540422183 / 25000000000000 : ℚ)⟩ ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (26264945956839 / 50000000000000 : ℝ))) ^ 2)) := Iv.mem_mul_pp h_c2 h_q11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a13 : Iv.mem ⟨(12020791335703 / 25000000000000 : ℚ), (24041582672167 / 50000000000000 : ℚ)⟩ ((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((26264945956839 / 50000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (26264945956839 / 50000000000000 : ℝ))) ^ 2))) := Iv.mem_add_b h_a10 h_m12 (by norm_num) (by norm_num)
  have h_a14 : Iv.mem ⟨(14520791335703 / 25000000000000 : ℚ), (29041582672167 / 50000000000000 : ℚ)⟩ (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((26264945956839 / 50000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (26264945956839 / 50000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) := Iv.mem_add_b h_a13 h_c1 (by norm_num) (by norm_num)
  have h_i15 : Iv.mem ⟨(1 / 10 : ℚ), (1 / 10 : ℚ)⟩ ((10 : ℝ)⁻¹) := Iv.mem_inv_pos_b h_c3 (by norm_num) (by norm_num) (by norm_num)
  have h_m16 : Iv.mem ⟨(5808316534281 / 100000000000000 : ℚ), (2904158267217 / 50000000000000 : ℚ)⟩ ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((26264945956839 / 50000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (26264945956839 / 50000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) := Iv.mem_mul_pp h_a14 h_i15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a17 : Iv.mem ⟨(105808316534281 / 100000000000000 : ℚ), (52904158267217 / 50000000000000 : ℚ)⟩ ((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((26264945956839 / 50000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (26264945956839 / 50000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) := Iv.mem_add_b h_c6 h_m16 (by norm_num) (by norm_num)
  have h_m18 : Iv.mem ⟨(6 : ℚ), (6 : ℚ)⟩ ((3 : ℝ) * (2 : ℝ)) := Iv.mem_mul_pp h_c4 h_c2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m19 : Iv.mem ⟨(-28385615899293 / 25000000000000 : ℚ), (-56771231792583 / 50000000000000 : ℚ)⟩ (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (26264945956839 / 50000000000000 : ℝ)))) := Iv.mem_mul_pn h_m18 h_s4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a20 : Iv.mem ⟨(-7734147062891 / 100000000000000 : ℚ), (-1933536762683 / 25000000000000 : ℚ)⟩ (((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((26264945956839 / 50000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (26264945956839 / 50000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (26264945956839 / 50000000000000 : ℝ))))) := Iv.mem_add_b h_a17 h_m19 (by norm_num) (by norm_num)
  have h_m21 : Iv.mem ⟨(3 / 10 : ℚ), (3 / 10 : ℚ)⟩ ((3 : ℝ) * (1 / 10 : ℝ)) := Iv.mem_mul_pp h_c4 h_c1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i22 : Iv.mem ⟨(-1292967399560053 / 100000000000000 : ℚ), (-1292967397527353 / 100000000000000 : ℚ)⟩ ((((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((26264945956839 / 50000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (26264945956839 / 50000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (26264945956839 / 50000000000000 : ℝ)))))⁻¹) := Iv.mem_inv_neg_b h_a20 (by norm_num) (by norm_num) (by norm_num)
  have h_m23 : Iv.mem ⟨(-4693727453343 / 6250000000000 : ℚ), (-75099639133443 / 100000000000000 : ℚ)⟩ (((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((26264945956839 / 50000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (26264945956839 / 50000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) * ((((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((26264945956839 / 50000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (26264945956839 / 50000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (26264945956839 / 50000000000000 : ℝ)))))⁻¹)) := Iv.mem_mul_pn h_m16 h_i22 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s24 : Iv.mem ⟨(175099639133443 / 100000000000000 : ℚ), (10943727453343 / 6250000000000 : ℚ)⟩ ((1 : ℝ) - (((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((26264945956839 / 50000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (26264945956839 / 50000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) * ((((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((26264945956839 / 50000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (26264945956839 / 50000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (26264945956839 / 50000000000000 : ℝ)))))⁻¹))) := Iv.mem_sub_b h_c6 h_m23 (by norm_num) (by norm_num)
  have h_m25 : Iv.mem ⟨(410389779219 / 781250000000 : ℚ), (52529891776047 / 100000000000000 : ℚ)⟩ (((3 : ℝ) * (1 / 10 : ℝ)) * ((1 : ℝ) - (((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((26264945956839 / 50000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (26264945956839 / 50000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) * ((((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((26264945956839 / 50000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (26264945956839 / 50000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (26264945956839 / 50000000000000 : ℝ)))))⁻¹)))) := Iv.mem_mul_pp h_m21 h_s24 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s26 : Iv.mem ⟨(137631 / 100000000000000 : ℚ), (86823 / 50000000000000 : ℚ)⟩ ((26264945956839 / 50000000000000 : ℝ) - (((3 : ℝ) * (1 / 10 : ℝ)) * ((1 : ℝ) - (((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((26264945956839 / 50000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (26264945956839 / 50000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) * ((((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((26264945956839 / 50000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (26264945956839 / 50000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (26264945956839 / 50000000000000 : ℝ)))))⁻¹))))) := Iv.mem_sub_b h_c7 h_m25 (by norm_num) (by norm_num)
  exact h_s26
private lemma s2_right_r2_hi (a1 a3 : ℝ)
    (ha1 : Iv.mem ⟨(14784199 / 50000000 : ℚ), (14784199 / 50000000 : ℚ)⟩ a1)
    (ha3 : Iv.mem ⟨(28353158789449 / 100000000000000 : ℚ), (28353158791449 / 100000000000000 : ℚ)⟩ a3) :
    0 < r2Raw fn23Params a1 (26264945956839 / 50000000000000 : ℚ) a3 := by
  have h := s2_right_r2_hi_op a1 a3 ha1 ha3
  unfold r2Raw fn23Params; dsimp only; push_cast
  exact lt_of_lt_of_le (by norm_num) h.1


set_option maxHeartbeats 800000 in
private lemma s2l_s1 (a1 : ℝ) (a2 : ℝ) (a3 : ℝ)
    (hi_a1 : Iv.mem ⟨(14783999 / 50000000 : ℚ), (14783999 / 50000000 : ℚ)⟩ a1)
    (hi_a2 : Iv.mem ⟨(10505978116023 / 20000000000000 : ℚ), (10505978120023 / 20000000000000 : ℚ)⟩ a2)
    (hi_a3 : Iv.mem ⟨(1417658079131 / 5000000000000 : ℚ), (1417658079231 / 5000000000000 : ℚ)⟩ a3) :
    Iv.mem ⟨(5183738476023 / 20000000000000 : ℚ), (5183738480023 / 20000000000000 : ℚ)⟩ (a2 - ((9 / 10 : ℝ) * a1)) ∧
    Iv.mem ⟨(-4730934989371 / 25000000000000 : ℚ), (-18923739937483 / 100000000000000 : ℚ)⟩ (a3 - ((9 / 10 : ℝ) * a2)) ∧
    Iv.mem ⟨(2684114269 / 9765625000 : ℚ), (13742665057281 / 50000000000000 : ℚ)⟩ ((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) ∧
    Iv.mem ⟨(2046045120423 / 5000000000000 : ℚ), (20460451214599 / 50000000000000 : ℚ)⟩ (((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) ∧
    Iv.mem ⟨(6010382634111 / 12500000000000 : ℚ), (1502595659649 / 3125000000000 : ℚ)⟩ ((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * a2)) ^ 2))) ∧
    Iv.mem ⟨(3660676769 / 9765625000 : ℚ), (18742665057281 / 50000000000000 : ℚ)⟩ (((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + (1 / 10 : ℝ)) ∧
    Iv.mem ⟨(2546045120423 / 5000000000000 : ℚ), (25460451214599 / 50000000000000 : ℚ)⟩ ((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + (1 / 10 : ℝ)) ∧
    Iv.mem ⟨(7260382634111 / 12500000000000 : ℚ), (1815095659649 / 3125000000000 : ℚ)⟩ (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ)) ∧
    Iv.mem ⟨(726038263411 / 12500000000000 : ℚ), (5808306110877 / 100000000000000 : ℚ)⟩ ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) := by
  have h_c1 : Iv.mem ⟨(1 / 10 : ℚ), (1 / 10 : ℚ)⟩ (1 / 10 : ℝ) := Iv.mem_pt_r (1 / 10 : ℚ) (1 / 10 : ℝ) (by push_cast; norm_num)
  have h_c2 : Iv.mem ⟨(2 : ℚ), (2 : ℚ)⟩ (2 : ℝ) := Iv.mem_pt_r (2 : ℚ) (2 : ℝ) (by push_cast; norm_num)
  have h_c3 : Iv.mem ⟨(10 : ℚ), (10 : ℚ)⟩ (10 : ℝ) := Iv.mem_pt_r (10 : ℚ) (10 : ℝ) (by push_cast; norm_num)
  have h_c4 : Iv.mem ⟨(9 / 10 : ℚ), (9 / 10 : ℚ)⟩ (9 / 10 : ℝ) := Iv.mem_pt_r (9 / 10 : ℚ) (9 / 10 : ℝ) (by push_cast; norm_num)
  have h_m1 : Iv.mem ⟨(133055991 / 500000000 : ℚ), (133055991 / 500000000 : ℚ)⟩ ((9 / 10 : ℝ) * a1) := Iv.mem_mul_pp h_c4 hi_a1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s2 : Iv.mem ⟨(5183738476023 / 20000000000000 : ℚ), (5183738480023 / 20000000000000 : ℚ)⟩ (a2 - ((9 / 10 : ℝ) * a1)) := Iv.mem_sub_b hi_a2 h_m1 (by norm_num) (by norm_num)
  have h_m3 : Iv.mem ⟨(47276901522103 / 100000000000000 : ℚ), (5909612692513 / 12500000000000 : ℚ)⟩ ((9 / 10 : ℝ) * a2) := Iv.mem_mul_pp h_c4 hi_a2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s4 : Iv.mem ⟨(-4730934989371 / 25000000000000 : ℚ), (-18923739937483 / 100000000000000 : ℚ)⟩ (a3 - ((9 / 10 : ℝ) * a2)) := Iv.mem_sub_b hi_a3 h_m3 (by norm_num) (by norm_num)
  have h_q5 : Iv.mem ⟨(1707551769 / 19531250000 : ℚ), (8742665057281 / 100000000000000 : ℚ)⟩ (a1 ^ 2) := Iv.mem_sq_nn hi_a1 (by norm_num) (by norm_num) (by norm_num)
  have h_m6 : Iv.mem ⟨(1707551769 / 9765625000 : ℚ), (8742665057281 / 50000000000000 : ℚ)⟩ ((2 : ℝ) * (a1 ^ 2)) := Iv.mem_mul_pp h_c2 h_q5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a7 : Iv.mem ⟨(2684114269 / 9765625000 : ℚ), (13742665057281 / 50000000000000 : ℚ)⟩ ((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) := Iv.mem_add_b h_c1 h_m6 (by norm_num) (by norm_num)
  have h_q8 : Iv.mem ⟨(134355722939 / 2000000000000 : ℚ), (3358893078659 / 50000000000000 : ℚ)⟩ ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2) := Iv.mem_sq_nn h_s2 (by norm_num) (by norm_num) (by norm_num)
  have h_m9 : Iv.mem ⟨(134355722939 / 1000000000000 : ℚ), (3358893078659 / 25000000000000 : ℚ)⟩ ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2)) := Iv.mem_mul_pp h_c2 h_q8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a10 : Iv.mem ⟨(2046045120423 / 5000000000000 : ℚ), (20460451214599 / 50000000000000 : ℚ)⟩ (((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) := Iv.mem_add_b h_a7 h_m9 (by norm_num) (by norm_num)
  have h_q11 : Iv.mem ⟨(1790539666107 / 50000000000000 : ℚ), (716215867957 / 20000000000000 : ℚ)⟩ ((a3 - ((9 / 10 : ℝ) * a2)) ^ 2) := Iv.mem_sq_np h_s4 (by norm_num) (by norm_num) (by norm_num)
  have h_m12 : Iv.mem ⟨(1790539666107 / 25000000000000 : ℚ), (716215867957 / 10000000000000 : ℚ)⟩ ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * a2)) ^ 2)) := Iv.mem_mul_pp h_c2 h_q11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a13 : Iv.mem ⟨(6010382634111 / 12500000000000 : ℚ), (1502595659649 / 3125000000000 : ℚ)⟩ ((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * a2)) ^ 2))) := Iv.mem_add_b h_a10 h_m12 (by norm_num) (by norm_num)
  have h_a14 : Iv.mem ⟨(3660676769 / 9765625000 : ℚ), (18742665057281 / 50000000000000 : ℚ)⟩ (((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + (1 / 10 : ℝ)) := Iv.mem_add_b h_a7 h_c1 (by norm_num) (by norm_num)
  have h_a15 : Iv.mem ⟨(2546045120423 / 5000000000000 : ℚ), (25460451214599 / 50000000000000 : ℚ)⟩ ((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + (1 / 10 : ℝ)) := Iv.mem_add_b h_a10 h_c1 (by norm_num) (by norm_num)
  have h_a16 : Iv.mem ⟨(7260382634111 / 12500000000000 : ℚ), (1815095659649 / 3125000000000 : ℚ)⟩ (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ)) := Iv.mem_add_b h_a13 h_c1 (by norm_num) (by norm_num)
  have h_i17 : Iv.mem ⟨(1 / 10 : ℚ), (1 / 10 : ℚ)⟩ ((10 : ℝ)⁻¹) := Iv.mem_inv_pos_b h_c3 (by norm_num) (by norm_num) (by norm_num)
  have h_m18 : Iv.mem ⟨(726038263411 / 12500000000000 : ℚ), (5808306110877 / 100000000000000 : ℚ)⟩ ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) := Iv.mem_mul_pp h_a16 h_i17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h_s2, h_s4, h_a7, h_a10, h_a13, h_a14, h_a15, h_a16, h_m18⟩

set_option maxHeartbeats 800000 in
private lemma s2l_s2 (a3 : ℝ) (da3 : ℝ) (tau3 : ℝ) (ti1 : ℝ) (ti3 : ℝ) (kap : ℝ)
    (hi_a3 : Iv.mem ⟨(1417658079131 / 5000000000000 : ℚ), (1417658079231 / 5000000000000 : ℚ)⟩ a3)
    (hi_da3 : Iv.mem ⟨(-4730934989371 / 25000000000000 : ℚ), (-18923739937483 / 100000000000000 : ℚ)⟩ da3)
    (hi_tau3 : Iv.mem ⟨(6010382634111 / 12500000000000 : ℚ), (1502595659649 / 3125000000000 : ℚ)⟩ tau3)
    (hi_ti1 : Iv.mem ⟨(3660676769 / 9765625000 : ℚ), (18742665057281 / 50000000000000 : ℚ)⟩ ti1)
    (hi_ti3 : Iv.mem ⟨(7260382634111 / 12500000000000 : ℚ), (1815095659649 / 3125000000000 : ℚ)⟩ ti3)
    (hi_kap : Iv.mem ⟨(726038263411 / 12500000000000 : ℚ), (5808306110877 / 100000000000000 : ℚ)⟩ kap) :
    Iv.mem ⟨(6669275666933 / 25000000000000 : ℚ), (13338551333867 / 50000000000000 : ℚ)⟩ ((1 / 10 : ℝ) * (ti1⁻¹)) ∧
    Iv.mem ⟨(17216723445883 / 100000000000000 : ℚ), (17216723456519 / 100000000000000 : ℚ)⟩ ((1 / 10 : ℝ) * (ti3⁻¹)) ∧
    Iv.mem ⟨(30361205741553 / 50000000000000 : ℚ), (60722411524903 / 100000000000000 : ℚ)⟩ (((1 / 10 : ℝ) * (ti3⁻¹)) * (a3⁻¹)) ∧
    Iv.mem ⟨(-2219274023741 / 50000000000000 : ℚ), (-2219273939907 / 50000000000000 : ℚ)⟩ ((((1 / 10 : ℝ) * (ti3⁻¹)) * (a3⁻¹)) + (((((1 : ℝ) - ((1 / 10 : ℝ) * (ti3⁻¹))) * da3) * (2 : ℝ)) * (tau3⁻¹))) ∧
    Iv.mem ⟨(91083617226327 / 50000000000000 : ℚ), (91083617285683 / 50000000000000 : ℚ)⟩ (((1 : ℝ) + kap) * (ti3⁻¹)) ∧
    Iv.mem ⟨(-30361205821201 / 50000000000000 : ℚ), (-6072241136561 / 10000000000000 : ℚ)⟩ ((((2 : ℝ) * da3) * (ti3⁻¹)) - ((((1 / 10 : ℝ) * (ti3⁻¹)) * (a3⁻¹)) + (((((1 : ℝ) - ((1 / 10 : ℝ) * (ti3⁻¹))) * da3) * (2 : ℝ)) * (tau3⁻¹)))) ∧
    Iv.mem ⟨(2872737802649 / 25000000000000 : ℚ), (5745475637561 / 50000000000000 : ℚ)⟩ (((((2 : ℝ) * da3) * (ti3⁻¹)) - ((((1 / 10 : ℝ) * (ti3⁻¹)) * (a3⁻¹)) + (((((1 : ℝ) - ((1 / 10 : ℝ) * (ti3⁻¹))) * da3) * (2 : ℝ)) * (tau3⁻¹)))) * da3) := by
  have h_c1 : Iv.mem ⟨(1 / 10 : ℚ), (1 / 10 : ℚ)⟩ (1 / 10 : ℝ) := Iv.mem_pt_r (1 / 10 : ℚ) (1 / 10 : ℝ) (by push_cast; norm_num)
  have h_c2 : Iv.mem ⟨(2 : ℚ), (2 : ℚ)⟩ (2 : ℝ) := Iv.mem_pt_r (2 : ℚ) (2 : ℝ) (by push_cast; norm_num)
  have h_c3 : Iv.mem ⟨(1 : ℚ), (1 : ℚ)⟩ (1 : ℝ) := Iv.mem_pt_r (1 : ℚ) (1 : ℝ) (by push_cast; norm_num)
  have h_i1 : Iv.mem ⟨(6669275666933 / 2500000000000 : ℚ), (33346378334667 / 12500000000000 : ℚ)⟩ (ti1⁻¹) := Iv.mem_inv_pos_b hi_ti1 (by norm_num) (by norm_num) (by norm_num)
  have h_m2 : Iv.mem ⟨(6669275666933 / 25000000000000 : ℚ), (13338551333867 / 50000000000000 : ℚ)⟩ ((1 / 10 : ℝ) * (ti1⁻¹)) := Iv.mem_mul_pp h_c1 h_i1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i3 : Iv.mem ⟨(172167234458833 / 100000000000000 : ℚ), (43041808641297 / 25000000000000 : ℚ)⟩ (ti3⁻¹) := Iv.mem_inv_pos_b hi_ti3 (by norm_num) (by norm_num) (by norm_num)
  have h_m4 : Iv.mem ⟨(17216723445883 / 100000000000000 : ℚ), (17216723456519 / 100000000000000 : ℚ)⟩ ((1 / 10 : ℝ) * (ti3⁻¹)) := Iv.mem_mul_pp h_c1 h_i3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i5 : Iv.mem ⟨(352694353684509 / 100000000000000 : ℚ), (88173588427347 / 25000000000000 : ℚ)⟩ (a3⁻¹) := Iv.mem_inv_pos_b hi_a3 (by norm_num) (by norm_num) (by norm_num)
  have h_m6 : Iv.mem ⟨(30361205741553 / 50000000000000 : ℚ), (60722411524903 / 100000000000000 : ℚ)⟩ (((1 / 10 : ℝ) * (ti3⁻¹)) * (a3⁻¹)) := Iv.mem_mul_pp h_m4 h_i5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s7 : Iv.mem ⟨(82783276543481 / 100000000000000 : ℚ), (82783276554117 / 100000000000000 : ℚ)⟩ ((1 : ℝ) - ((1 / 10 : ℝ) * (ti3⁻¹))) := Iv.mem_sub_b h_c3 h_m4 (by norm_num) (by norm_num)
  have h_m8 : Iv.mem ⟨(-7832845991693 / 50000000000000 : ℚ), (-3133138392963 / 20000000000000 : ℚ)⟩ (((1 : ℝ) - ((1 / 10 : ℝ) * (ti3⁻¹))) * da3) := Iv.mem_mul_pn h_s7 hi_da3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m9 : Iv.mem ⟨(-7832845991693 / 25000000000000 : ℚ), (-3133138392963 / 10000000000000 : ℚ)⟩ ((((1 : ℝ) - ((1 / 10 : ℝ) * (ti3⁻¹))) * da3) * (2 : ℝ)) := Iv.mem_mul_np h_m8 h_c2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i10 : Iv.mem ⟨(51993361952243 / 25000000000000 : ℚ), (41594689592833 / 20000000000000 : ℚ)⟩ (tau3⁻¹) := Iv.mem_inv_pos_b hi_tau3 (by norm_num) (by norm_num) (by norm_num)
  have h_m11 : Iv.mem ⟨(-16290239882647 / 25000000000000 : ℚ), (-65160959404717 / 100000000000000 : ℚ)⟩ (((((1 : ℝ) - ((1 / 10 : ℝ) * (ti3⁻¹))) * da3) * (2 : ℝ)) * (tau3⁻¹)) := Iv.mem_mul_np h_m9 h_i10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a12 : Iv.mem ⟨(-2219274023741 / 50000000000000 : ℚ), (-2219273939907 / 50000000000000 : ℚ)⟩ ((((1 / 10 : ℝ) * (ti3⁻¹)) * (a3⁻¹)) + (((((1 : ℝ) - ((1 / 10 : ℝ) * (ti3⁻¹))) * da3) * (2 : ℝ)) * (tau3⁻¹))) := Iv.mem_add_b h_m6 h_m11 (by norm_num) (by norm_num)
  have h_a13 : Iv.mem ⟨(13226038263411 / 12500000000000 : ℚ), (105808306110877 / 100000000000000 : ℚ)⟩ ((1 : ℝ) + kap) := Iv.mem_add_b h_c3 hi_kap (by norm_num) (by norm_num)
  have h_i14 : Iv.mem ⟨(172167234458833 / 100000000000000 : ℚ), (43041808641297 / 25000000000000 : ℚ)⟩ (ti3⁻¹) := Iv.mem_inv_pos_b hi_ti3 (by norm_num) (by norm_num) (by norm_num)
  have h_m15 : Iv.mem ⟨(91083617226327 / 50000000000000 : ℚ), (91083617285683 / 50000000000000 : ℚ)⟩ (((1 : ℝ) + kap) * (ti3⁻¹)) := Iv.mem_mul_pp h_a13 h_i14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m16 : Iv.mem ⟨(-4730934989371 / 12500000000000 : ℚ), (-18923739937483 / 50000000000000 : ℚ)⟩ ((2 : ℝ) * da3) := Iv.mem_mul_pn h_c2 hi_da3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i17 : Iv.mem ⟨(172167234458833 / 100000000000000 : ℚ), (43041808641297 / 25000000000000 : ℚ)⟩ (ti3⁻¹) := Iv.mem_inv_pos_b hi_ti3 (by norm_num) (by norm_num) (by norm_num)
  have h_m18 : Iv.mem ⟨(-8145119940277 / 12500000000000 : ℚ), (-16290239853273 / 25000000000000 : ℚ)⟩ (((2 : ℝ) * da3) * (ti3⁻¹)) := Iv.mem_mul_np h_m16 h_i17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s19 : Iv.mem ⟨(-30361205821201 / 50000000000000 : ℚ), (-6072241136561 / 10000000000000 : ℚ)⟩ ((((2 : ℝ) * da3) * (ti3⁻¹)) - ((((1 / 10 : ℝ) * (ti3⁻¹)) * (a3⁻¹)) + (((((1 : ℝ) - ((1 / 10 : ℝ) * (ti3⁻¹))) * da3) * (2 : ℝ)) * (tau3⁻¹)))) := Iv.mem_sub_b h_m18 h_a12 (by norm_num) (by norm_num)
  have h_m20 : Iv.mem ⟨(2872737802649 / 25000000000000 : ℚ), (5745475637561 / 50000000000000 : ℚ)⟩ (((((2 : ℝ) * da3) * (ti3⁻¹)) - ((((1 / 10 : ℝ) * (ti3⁻¹)) * (a3⁻¹)) + (((((1 : ℝ) - ((1 / 10 : ℝ) * (ti3⁻¹))) * da3) * (2 : ℝ)) * (tau3⁻¹)))) * da3) := Iv.mem_mul_nn h_s19 hi_da3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h_m2, h_m4, h_m6, h_a12, h_m15, h_s19, h_m20⟩

set_option maxHeartbeats 800000 in
private lemma s2l_s3 (da3 : ℝ) (ti2 : ℝ) (lam3 : ℝ) (V3 : ℝ) (cu : ℝ) (cv : ℝ)
    (hi_da3 : Iv.mem ⟨(-4730934989371 / 25000000000000 : ℚ), (-18923739937483 / 100000000000000 : ℚ)⟩ da3)
    (hi_ti2 : Iv.mem ⟨(2546045120423 / 5000000000000 : ℚ), (25460451214599 / 50000000000000 : ℚ)⟩ ti2)
    (hi_lam3 : Iv.mem ⟨(-2219274023741 / 50000000000000 : ℚ), (-2219273939907 / 50000000000000 : ℚ)⟩ lam3)
    (hi_V3 : Iv.mem ⟨(91083617226327 / 50000000000000 : ℚ), (91083617285683 / 50000000000000 : ℚ)⟩ V3)
    (hi_cu : Iv.mem ⟨(-30361205821201 / 50000000000000 : ℚ), (-6072241136561 / 10000000000000 : ℚ)⟩ cu)
    (hi_cv : Iv.mem ⟨(2872737802649 / 25000000000000 : ℚ), (5745475637561 / 50000000000000 : ℚ)⟩ cv) :
    Iv.mem ⟨(204680037669 / 100000000000000 : ℚ), (40936011473 / 20000000000000 : ℚ)⟩ (((V3 + (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹)))) * ((lam3 ^ 2) * (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹)))) - ((lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹)))) ^ 2)) ∧
    Iv.mem ⟨(13723652288903 / 25000000000000 : ℚ), (27447309301531 / 50000000000000 : ℚ)⟩ (((lam3 ^ 2) * (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹))) * ((((V3 + (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹)))) * ((lam3 ^ 2) * (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹)))) - ((lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹)))) ^ 2))⁻¹)) ∧
    Iv.mem ⟨(-93874550643881 / 12500000000000 : ℚ), (-375498150428711 / 50000000000000 : ℚ)⟩ ((-(lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹))))) * ((((V3 + (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹)))) * ((lam3 ^ 2) * (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹)))) - ((lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹)))) ^ 2))⁻¹)) ∧
    Iv.mem ⟨(99275118936808199 / 100000000000000 : ℚ), (49637564322369991 / 50000000000000 : ℚ)⟩ ((V3 + (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹)))) * ((((V3 + (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹)))) * ((lam3 ^ 2) * (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹)))) - ((lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹)))) ^ 2))⁻¹)) := by
  have h_c1 : Iv.mem ⟨(2 : ℚ), (2 : ℚ)⟩ (2 : ℝ) := Iv.mem_pt_r (2 : ℚ) (2 : ℝ) (by push_cast; norm_num)
  have h_q1 : Iv.mem ⟨(660209798621 / 50000000000000 : ℚ), (1320419612073 / 100000000000000 : ℚ)⟩ (cv ^ 2) := Iv.mem_sq_nn hi_cv (by norm_num) (by norm_num) (by norm_num)
  have h_i2 : Iv.mem ⟨(24547876026707 / 12500000000000 : ℚ), (49095752073409 / 25000000000000 : ℚ)⟩ (ti2⁻¹) := Iv.mem_inv_pos_b hi_ti2 (by norm_num) (by norm_num) (by norm_num)
  have h_m3 : Iv.mem ⟨(1296539863053 / 50000000000000 : ℚ), (2593079756289 / 100000000000000 : ℚ)⟩ ((cv ^ 2) * (ti2⁻¹)) := Iv.mem_mul_pp h_q1 h_i2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_q4 : Iv.mem ⟨(36872112420543 / 100000000000000 : ℚ), (18436056378347 / 50000000000000 : ℚ)⟩ (cu ^ 2) := Iv.mem_sq_np hi_cu (by norm_num) (by norm_num) (by norm_num)
  have h_i5 : Iv.mem ⟨(1 / 2 : ℚ), (1 / 2 : ℚ)⟩ ((2 : ℝ)⁻¹) := Iv.mem_inv_pos_b h_c1 (by norm_num) (by norm_num) (by norm_num)
  have h_m6 : Iv.mem ⟨(18436056210271 / 100000000000000 : ℚ), (18436056378347 / 100000000000000 : ℚ)⟩ ((cu ^ 2) * ((2 : ℝ)⁻¹)) := Iv.mem_mul_pp h_q4 h_i5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a7 : Iv.mem ⟨(21029135936377 / 100000000000000 : ℚ), (5257284033659 / 25000000000000 : ℚ)⟩ (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹))) := Iv.mem_add_b h_m3 h_m6 (by norm_num) (by norm_num)
  have h_q8 : Iv.mem ⟨(98503536407 / 50000000000000 : ℚ), (197007087699 / 100000000000000 : ℚ)⟩ (lam3 ^ 2) := Iv.mem_sq_np hi_lam3 (by norm_num) (by norm_num) (by norm_num)
  have h_q9 : Iv.mem ⟨(1790539666107 / 50000000000000 : ℚ), (716215867957 / 20000000000000 : ℚ)⟩ (da3 ^ 2) := Iv.mem_sq_np hi_da3 (by norm_num) (by norm_num) (by norm_num)
  have h_i10 : Iv.mem ⟨(24547876026707 / 12500000000000 : ℚ), (49095752073409 / 25000000000000 : ℚ)⟩ (ti2⁻¹) := Iv.mem_inv_pos_b hi_ti2 (by norm_num) (by norm_num) (by norm_num)
  have h_m11 : Iv.mem ⟨(7032631319119 / 100000000000000 : ℚ), (1758157834213 / 25000000000000 : ℚ)⟩ ((da3 ^ 2) * (ti2⁻¹)) := Iv.mem_mul_pp h_q9 h_i10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i12 : Iv.mem ⟨(1 / 2 : ℚ), (1 / 2 : ℚ)⟩ ((2 : ℝ)⁻¹) := Iv.mem_inv_pos_b h_c1 (by norm_num) (by norm_num) (by norm_num)
  have h_a13 : Iv.mem ⟨(57032631319119 / 100000000000000 : ℚ), (14258157834213 / 25000000000000 : ℚ)⟩ (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹)) := Iv.mem_add_b h_m11 h_i12 (by norm_num) (by norm_num)
  have h_m14 : Iv.mem ⟨(11235831751 / 10000000000000 : ℚ), (22471665207 / 20000000000000 : ℚ)⟩ ((lam3 ^ 2) * (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹))) := Iv.mem_mul_pp h_q8 h_a13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m15 : Iv.mem ⟨(-1087258868973 / 50000000000000 : ℚ), (-543629430859 / 25000000000000 : ℚ)⟩ (da3 * cv) := Iv.mem_mul_np hi_da3 hi_cv (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i16 : Iv.mem ⟨(24547876026707 / 12500000000000 : ℚ), (49095752073409 / 25000000000000 : ℚ)⟩ (ti2⁻¹) := Iv.mem_inv_pos_b hi_ti2 (by norm_num) (by norm_num) (by norm_num)
  have h_m17 : Iv.mem ⟨(-2135191674829 / 50000000000000 : ℚ), (-2135191659711 / 50000000000000 : ℚ)⟩ ((da3 * cv) * (ti2⁻¹)) := Iv.mem_mul_np h_m15 h_i16 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i18 : Iv.mem ⟨(1 / 2 : ℚ), (1 / 2 : ℚ)⟩ ((2 : ℝ)⁻¹) := Iv.mem_inv_pos_b h_c1 (by norm_num) (by norm_num) (by norm_num)
  have h_m19 : Iv.mem ⟨(-30361205821201 / 100000000000000 : ℚ), (-6072241136561 / 20000000000000 : ℚ)⟩ (cu * ((2 : ℝ)⁻¹)) := Iv.mem_mul_np hi_cu h_i18 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a20 : Iv.mem ⟨(-34631589170859 / 100000000000000 : ℚ), (-34631589002227 / 100000000000000 : ℚ)⟩ (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹))) := Iv.mem_add_b h_m17 h_m19 (by norm_num) (by norm_num)
  have h_m21 : Iv.mem ⟨(384284914851 / 25000000000000 : ℚ), (384284931239 / 25000000000000 : ℚ)⟩ (lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹)))) := Iv.mem_mul_nn hi_lam3 h_a20 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a22 : Iv.mem ⟨(203196370389031 / 100000000000000 : ℚ), (101598185353001 / 50000000000000 : ℚ)⟩ (V3 + (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹)))) := Iv.mem_add_b hi_V3 h_a7 (by norm_num) (by norm_num)
  have h_m23 : Iv.mem ⟨(22830802301 / 10000000000000 : ℚ), (22830804069 / 10000000000000 : ℚ)⟩ ((V3 + (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹)))) * ((lam3 ^ 2) * (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹)))) := Iv.mem_mul_pp h_a22 h_m14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_q24 : Iv.mem ⟨(945119333 / 4000000000000 : ℚ), (23627985341 / 100000000000000 : ℚ)⟩ ((lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹)))) ^ 2) := Iv.mem_sq_nn h_m21 (by norm_num) (by norm_num) (by norm_num)
  have h_s25 : Iv.mem ⟨(204680037669 / 100000000000000 : ℚ), (40936011473 / 20000000000000 : ℚ)⟩ (((V3 + (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹)))) * ((lam3 ^ 2) * (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹)))) - ((lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹)))) ^ 2)) := Iv.mem_sub_b h_m23 h_q24 (by norm_num) (by norm_num)
  have h_i26 : Iv.mem ⟨(24428369155103593 / 50000000000000 : ℚ), (48856743011605177 / 100000000000000 : ℚ)⟩ ((((V3 + (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹)))) * ((lam3 ^ 2) * (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹)))) - ((lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹)))) ^ 2))⁻¹) := Iv.mem_inv_pos_b h_s25 (by norm_num) (by norm_num) (by norm_num)
  have h_m27 : Iv.mem ⟨(13723652288903 / 25000000000000 : ℚ), (27447309301531 / 50000000000000 : ℚ)⟩ (((lam3 ^ 2) * (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹))) * ((((V3 + (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹)))) * ((lam3 ^ 2) * (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹)))) - ((lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹)))) ^ 2))⁻¹)) := Iv.mem_mul_pp h_m14 h_i26 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_n28 : Iv.mem ⟨(-384284931239 / 25000000000000 : ℚ), (-384284914851 / 25000000000000 : ℚ)⟩ (-(lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹))))) := Iv.mem_neg_b h_m21 (by norm_num) (by norm_num)
  have h_m29 : Iv.mem ⟨(-93874550643881 / 12500000000000 : ℚ), (-375498150428711 / 50000000000000 : ℚ)⟩ ((-(lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹))))) * ((((V3 + (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹)))) * ((lam3 ^ 2) * (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹)))) - ((lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹)))) ^ 2))⁻¹)) := Iv.mem_mul_np h_n28 h_i26 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m30 : Iv.mem ⟨(99275118936808199 / 100000000000000 : ℚ), (49637564322369991 / 50000000000000 : ℚ)⟩ ((V3 + (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹)))) * ((((V3 + (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹)))) * ((lam3 ^ 2) * (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹)))) - ((lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹)))) ^ 2))⁻¹)) := Iv.mem_mul_pp h_a22 h_i26 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h_s25, h_m27, h_m29, h_m30⟩

set_option maxHeartbeats 800000 in
private lemma s2l_s4 (a2 : ℝ) (da2 : ℝ) (tau2 : ℝ) (p3r : ℝ) (h201 : ℝ) (h211 : ℝ)
    (hi_a2 : Iv.mem ⟨(10505978116023 / 20000000000000 : ℚ), (10505978120023 / 20000000000000 : ℚ)⟩ a2)
    (hi_da2 : Iv.mem ⟨(5183738476023 / 20000000000000 : ℚ), (5183738480023 / 20000000000000 : ℚ)⟩ da2)
    (hi_tau2 : Iv.mem ⟨(2046045120423 / 5000000000000 : ℚ), (20460451214599 / 50000000000000 : ℚ)⟩ tau2)
    (hi_p3r : Iv.mem ⟨(30361205741553 / 50000000000000 : ℚ), (60722411524903 / 100000000000000 : ℚ)⟩ p3r)
    (hi_h201 : Iv.mem ⟨(-93874550643881 / 12500000000000 : ℚ), (-375498150428711 / 50000000000000 : ℚ)⟩ h201)
    (hi_h211 : Iv.mem ⟨(99275118936808199 / 100000000000000 : ℚ), (49637564322369991 / 50000000000000 : ℚ)⟩ h211) :
    Iv.mem ⟨(904452420251 / 3125000000000 : ℚ), (28942483146849 / 100000000000000 : ℚ)⟩ ((a2 * (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹))) * (h211⁻¹)) ∧
    Iv.mem ⟨(27548579596669 / 50000000000000 : ℚ), (5509717006303 / 10000000000000 : ℚ)⟩ (((a2 * (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹))) * (h211⁻¹)) * (a2⁻¹)) ∧
    Iv.mem ⟨(145110712721301 / 100000000000000 : ℚ), (72555365462583 / 50000000000000 : ℚ)⟩ ((((a2 * (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹))) * (h211⁻¹)) * (a2⁻¹)) + (((((1 : ℝ) - ((a2 * (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹))) * (h211⁻¹))) * da2) * (2 : ℝ)) * (tau2⁻¹))) := by
  have h_c1 : Iv.mem ⟨(9 / 10 : ℚ), (9 / 10 : ℚ)⟩ (9 / 10 : ℝ) := Iv.mem_pt_r (9 / 10 : ℚ) (9 / 10 : ℝ) (by push_cast; norm_num)
  have h_c2 : Iv.mem ⟨(3 : ℚ), (3 : ℚ)⟩ (3 : ℝ) := Iv.mem_pt_r (3 : ℚ) (3 : ℝ) (by push_cast; norm_num)
  have h_c3 : Iv.mem ⟨(2 : ℚ), (2 : ℚ)⟩ (2 : ℝ) := Iv.mem_pt_r (2 : ℚ) (2 : ℝ) (by push_cast; norm_num)
  have h_c4 : Iv.mem ⟨(1 : ℚ), (1 : ℚ)⟩ (1 : ℝ) := Iv.mem_pt_r (1 : ℚ) (1 : ℝ) (by push_cast; norm_num)
  have h_s1 : Iv.mem ⟨(100026115237665621 / 100000000000000 : ℚ), (10002612504989103 / 10000000000000 : ℚ)⟩ (h211 - h201) := Iv.mem_sub_b hi_h211 hi_h201 (by norm_num) (by norm_num)
  have h_m2 : Iv.mem ⟨(10930034066959 / 20000000000000 : ℚ), (54650170372413 / 100000000000000 : ℚ)⟩ ((9 / 10 : ℝ) * p3r) := Iv.mem_mul_pp h_c1 hi_p3r (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m3 : Iv.mem ⟨(27332221178331299 / 50000000000000 : ℚ), (27332223878344163 / 50000000000000 : ℚ)⟩ ((h211 - h201) * ((9 / 10 : ℝ) * p3r)) := Iv.mem_mul_pp h_s1 h_m2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i4 : Iv.mem ⟨(33333333333333 / 100000000000000 : ℚ), (16666666666667 / 50000000000000 : ℚ)⟩ ((3 : ℝ)⁻¹) := Iv.mem_inv_pos_b h_c2 (by norm_num) (by norm_num) (by norm_num)
  have h_a5 : Iv.mem ⟨(54697775689995931 / 100000000000000 : ℚ), (2734889054501083 / 5000000000000 : ℚ)⟩ (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹)) := Iv.mem_add_b h_m3 h_i4 (by norm_num) (by norm_num)
  have h_m6 : Iv.mem ⟨(5746536343942321 / 20000000000000 : ℚ), (1795792785454923 / 6250000000000 : ℚ)⟩ (a2 * (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹))) := Iv.mem_mul_pp hi_a2 h_a5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i7 : Iv.mem ⟨(20146032821 / 20000000000000 : ℚ), (25182543489 / 25000000000000 : ℚ)⟩ (h211⁻¹) := Iv.mem_inv_pos_b hi_h211 (by norm_num) (by norm_num) (by norm_num)
  have h_m8 : Iv.mem ⟨(904452420251 / 3125000000000 : ℚ), (28942483146849 / 100000000000000 : ℚ)⟩ ((a2 * (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹))) * (h211⁻¹)) := Iv.mem_mul_pp h_m6 h_i7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i9 : Iv.mem ⟨(4759195139071 / 2500000000000 : ℚ), (190367805635321 / 100000000000000 : ℚ)⟩ (a2⁻¹) := Iv.mem_inv_pos_b hi_a2 (by norm_num) (by norm_num) (by norm_num)
  have h_m10 : Iv.mem ⟨(27548579596669 / 50000000000000 : ℚ), (5509717006303 / 10000000000000 : ℚ)⟩ (((a2 * (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹))) * (h211⁻¹)) * (a2⁻¹)) := Iv.mem_mul_pp h_m8 h_i9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s11 : Iv.mem ⟨(71057516853151 / 100000000000000 : ℚ), (2220547579749 / 3125000000000 : ℚ)⟩ ((1 : ℝ) - ((a2 * (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹))) * (h211⁻¹))) := Iv.mem_sub_b h_c4 h_m8 (by norm_num) (by norm_num)
  have h_m12 : Iv.mem ⟨(4604294801529 / 25000000000000 : ℚ), (18417180697387 / 100000000000000 : ℚ)⟩ (((1 : ℝ) - ((a2 * (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹))) * (h211⁻¹))) * da2) := Iv.mem_mul_pp h_s11 hi_da2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m13 : Iv.mem ⟨(4604294801529 / 12500000000000 : ℚ), (18417180697387 / 50000000000000 : ℚ)⟩ ((((1 : ℝ) - ((a2 * (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹))) * (h211⁻¹))) * da2) * (2 : ℝ)) := Iv.mem_mul_pp h_m12 h_c3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i14 : Iv.mem ⟨(61093471834487 / 25000000000000 : ℚ), (244373887461793 / 100000000000000 : ℚ)⟩ (tau2⁻¹) := Iv.mem_inv_pos_b hi_tau2 (by norm_num) (by norm_num) (by norm_num)
  have h_m15 : Iv.mem ⟨(90013553527963 / 100000000000000 : ℚ), (11251695107767 / 12500000000000 : ℚ)⟩ (((((1 : ℝ) - ((a2 * (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹))) * (h211⁻¹))) * da2) * (2 : ℝ)) * (tau2⁻¹)) := Iv.mem_mul_pp h_m13 h_i14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a16 : Iv.mem ⟨(145110712721301 / 100000000000000 : ℚ), (72555365462583 / 50000000000000 : ℚ)⟩ ((((a2 * (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹))) * (h211⁻¹)) * (a2⁻¹)) + (((((1 : ℝ) - ((a2 * (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹))) * (h211⁻¹))) * da2) * (2 : ℝ)) * (tau2⁻¹))) := Iv.mem_add_b h_m10 h_m15 (by norm_num) (by norm_num)
  exact ⟨h_m8, h_m10, h_a16⟩

set_option maxHeartbeats 800000 in
private lemma s2l_s5 (a2 : ℝ) (da2 : ℝ) (da3 : ℝ) (tau2 : ℝ) (ti2 : ℝ) (lam3 : ℝ) (p3r : ℝ) (p2r : ℝ)
    (hi_a2 : Iv.mem ⟨(10505978116023 / 20000000000000 : ℚ), (10505978120023 / 20000000000000 : ℚ)⟩ a2)
    (hi_da2 : Iv.mem ⟨(5183738476023 / 20000000000000 : ℚ), (5183738480023 / 20000000000000 : ℚ)⟩ da2)
    (hi_da3 : Iv.mem ⟨(-4730934989371 / 25000000000000 : ℚ), (-18923739937483 / 100000000000000 : ℚ)⟩ da3)
    (hi_tau2 : Iv.mem ⟨(2046045120423 / 5000000000000 : ℚ), (20460451214599 / 50000000000000 : ℚ)⟩ tau2)
    (hi_ti2 : Iv.mem ⟨(2546045120423 / 5000000000000 : ℚ), (25460451214599 / 50000000000000 : ℚ)⟩ ti2)
    (hi_lam3 : Iv.mem ⟨(-2219274023741 / 50000000000000 : ℚ), (-2219273939907 / 50000000000000 : ℚ)⟩ lam3)
    (hi_p3r : Iv.mem ⟨(30361205741553 / 50000000000000 : ℚ), (60722411524903 / 100000000000000 : ℚ)⟩ p3r)
    (hi_p2r : Iv.mem ⟨(27548579596669 / 50000000000000 : ℚ), (5509717006303 / 10000000000000 : ℚ)⟩ p2r) :
    Iv.mem ⟨(49580030354803 / 50000000000000 : ℚ), (6197503796389 / 6250000000000 : ℚ)⟩ ((1 : ℝ) - (lam3 * da3)) ∧
    Iv.mem ⟨(-54650170372413 / 100000000000000 : ℚ), (-10930034066959 / 20000000000000 : ℚ)⟩ (-((9 / 10 : ℝ) * p3r)) ∧
    Iv.mem ⟨(52496203611 / 6250000000000 : ℚ), (419969645197 / 50000000000000 : ℚ)⟩ (lam3 * da3) ∧
    Iv.mem ⟨(-89399945647 / 20000000000000 : ℚ), (-17879552837 / 4000000000000 : ℚ)⟩ (((9 / 10 : ℝ) * p3r) - p2r) ∧
    Iv.mem ⟨(-995088672937 / 4000000000000 : ℚ), (-24877216541463 / 100000000000000 : ℚ)⟩ ((((2 : ℝ) * da2) * (ti2⁻¹)) - (((2 : ℝ) * da2) * (tau2⁻¹))) ∧
    Iv.mem ⟨(-3223924653087 / 50000000000000 : ℚ), (-1611962307029 / 25000000000000 : ℚ)⟩ (da2 * ((((2 : ℝ) * da2) * (ti2⁻¹)) - (((2 : ℝ) * da2) * (tau2⁻¹)))) ∧
    Iv.mem ⟨(33456693467511 / 100000000000000 : ℚ), (104552167431 / 312500000000 : ℚ)⟩ ((1 : ℝ) - (((a2 * (2 : ℝ)) * da2) * (tau2⁻¹))) := by
  have h_c1 : Iv.mem ⟨(9 / 10 : ℚ), (9 / 10 : ℚ)⟩ (9 / 10 : ℝ) := Iv.mem_pt_r (9 / 10 : ℚ) (9 / 10 : ℝ) (by push_cast; norm_num)
  have h_c2 : Iv.mem ⟨(2 : ℚ), (2 : ℚ)⟩ (2 : ℝ) := Iv.mem_pt_r (2 : ℚ) (2 : ℝ) (by push_cast; norm_num)
  have h_c3 : Iv.mem ⟨(1 : ℚ), (1 : ℚ)⟩ (1 : ℝ) := Iv.mem_pt_r (1 : ℚ) (1 : ℝ) (by push_cast; norm_num)
  have h_m1 : Iv.mem ⟨(52496203611 / 6250000000000 : ℚ), (419969645197 / 50000000000000 : ℚ)⟩ (lam3 * da3) := Iv.mem_mul_nn hi_lam3 hi_da3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s2 : Iv.mem ⟨(49580030354803 / 50000000000000 : ℚ), (6197503796389 / 6250000000000 : ℚ)⟩ ((1 : ℝ) - (lam3 * da3)) := Iv.mem_sub_b h_c3 h_m1 (by norm_num) (by norm_num)
  have h_m3 : Iv.mem ⟨(10930034066959 / 20000000000000 : ℚ), (54650170372413 / 100000000000000 : ℚ)⟩ ((9 / 10 : ℝ) * p3r) := Iv.mem_mul_pp h_c1 hi_p3r (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_n4 : Iv.mem ⟨(-54650170372413 / 100000000000000 : ℚ), (-10930034066959 / 20000000000000 : ℚ)⟩ (-((9 / 10 : ℝ) * p3r)) := Iv.mem_neg_b h_m3 (by norm_num) (by norm_num)
  have h_m5 : Iv.mem ⟨(52496203611 / 6250000000000 : ℚ), (419969645197 / 50000000000000 : ℚ)⟩ (lam3 * da3) := Iv.mem_mul_nn hi_lam3 hi_da3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m6 : Iv.mem ⟨(10930034066959 / 20000000000000 : ℚ), (54650170372413 / 100000000000000 : ℚ)⟩ ((9 / 10 : ℝ) * p3r) := Iv.mem_mul_pp h_c1 hi_p3r (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s7 : Iv.mem ⟨(-89399945647 / 20000000000000 : ℚ), (-17879552837 / 4000000000000 : ℚ)⟩ (((9 / 10 : ℝ) * p3r) - p2r) := Iv.mem_sub_b h_m6 hi_p2r (by norm_num) (by norm_num)
  have h_m8 : Iv.mem ⟨(5183738476023 / 10000000000000 : ℚ), (5183738480023 / 10000000000000 : ℚ)⟩ ((2 : ℝ) * da2) := Iv.mem_mul_pp h_c2 hi_da2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i9 : Iv.mem ⟨(24547876026707 / 12500000000000 : ℚ), (49095752073409 / 25000000000000 : ℚ)⟩ (ti2⁻¹) := Iv.mem_inv_pos_b hi_ti2 (by norm_num) (by norm_num) (by norm_num)
  have h_m10 : Iv.mem ⟨(50899907785713 / 50000000000000 : ℚ), (1272497696143 / 1250000000000 : ℚ)⟩ (((2 : ℝ) * da2) * (ti2⁻¹)) := Iv.mem_mul_pp h_m8 h_i9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m11 : Iv.mem ⟨(5183738476023 / 10000000000000 : ℚ), (5183738480023 / 10000000000000 : ℚ)⟩ ((2 : ℝ) * da2) := Iv.mem_mul_pp h_c2 hi_da2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i12 : Iv.mem ⟨(61093471834487 / 25000000000000 : ℚ), (244373887461793 / 100000000000000 : ℚ)⟩ (tau2⁻¹) := Iv.mem_inv_pos_b hi_tau2 (by norm_num) (by norm_num) (by norm_num)
  have h_m13 : Iv.mem ⟨(126677032232903 / 100000000000000 : ℚ), (126677032394851 / 100000000000000 : ℚ)⟩ (((2 : ℝ) * da2) * (tau2⁻¹)) := Iv.mem_mul_pp h_m11 h_i12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s14 : Iv.mem ⟨(-995088672937 / 4000000000000 : ℚ), (-24877216541463 / 100000000000000 : ℚ)⟩ ((((2 : ℝ) * da2) * (ti2⁻¹)) - (((2 : ℝ) * da2) * (tau2⁻¹))) := Iv.mem_sub_b h_m10 h_m13 (by norm_num) (by norm_num)
  have h_m15 : Iv.mem ⟨(-3223924653087 / 50000000000000 : ℚ), (-1611962307029 / 25000000000000 : ℚ)⟩ (da2 * ((((2 : ℝ) * da2) * (ti2⁻¹)) - (((2 : ℝ) * da2) * (tau2⁻¹)))) := Iv.mem_mul_pn hi_da2 h_s14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m16 : Iv.mem ⟨(10505978116023 / 10000000000000 : ℚ), (10505978120023 / 10000000000000 : ℚ)⟩ (a2 * (2 : ℝ)) := Iv.mem_mul_pp hi_a2 h_c2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m17 : Iv.mem ⟨(13615060747071 / 50000000000000 : ℚ), (13615060762761 / 50000000000000 : ℚ)⟩ ((a2 * (2 : ℝ)) * da2) := Iv.mem_mul_pp h_m16 hi_da2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i18 : Iv.mem ⟨(61093471834487 / 25000000000000 : ℚ), (244373887461793 / 100000000000000 : ℚ)⟩ (tau2⁻¹) := Iv.mem_inv_pos_b hi_tau2 (by norm_num) (by norm_num) (by norm_num)
  have h_m19 : Iv.mem ⟨(207947832569 / 312500000000 : ℚ), (66543306532489 / 100000000000000 : ℚ)⟩ (((a2 * (2 : ℝ)) * da2) * (tau2⁻¹)) := Iv.mem_mul_pp h_m17 h_i18 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s20 : Iv.mem ⟨(33456693467511 / 100000000000000 : ℚ), (104552167431 / 312500000000 : ℚ)⟩ ((1 : ℝ) - (((a2 * (2 : ℝ)) * da2) * (tau2⁻¹))) := Iv.mem_sub_b h_c3 h_m19 (by norm_num) (by norm_num)
  exact ⟨h_s2, h_n4, h_m5, h_s7, h_s14, h_m15, h_s20⟩

set_option maxHeartbeats 800000 in
private lemma s2l_s6 (da2 : ℝ) (m00 : ℝ) (m01 : ℝ) (m10 : ℝ) (m11 : ℝ) (kud : ℝ) (kvd : ℝ) (zfac : ℝ)
    (hi_da2 : Iv.mem ⟨(5183738476023 / 20000000000000 : ℚ), (5183738480023 / 20000000000000 : ℚ)⟩ da2)
    (hi_m00 : Iv.mem ⟨(49580030354803 / 50000000000000 : ℚ), (6197503796389 / 6250000000000 : ℚ)⟩ m00)
    (hi_m01 : Iv.mem ⟨(-54650170372413 / 100000000000000 : ℚ), (-10930034066959 / 20000000000000 : ℚ)⟩ m01)
    (hi_m10 : Iv.mem ⟨(52496203611 / 6250000000000 : ℚ), (419969645197 / 50000000000000 : ℚ)⟩ m10)
    (hi_m11 : Iv.mem ⟨(-89399945647 / 20000000000000 : ℚ), (-17879552837 / 4000000000000 : ℚ)⟩ m11)
    (hi_kud : Iv.mem ⟨(-995088672937 / 4000000000000 : ℚ), (-24877216541463 / 100000000000000 : ℚ)⟩ kud)
    (hi_kvd : Iv.mem ⟨(-3223924653087 / 50000000000000 : ℚ), (-1611962307029 / 25000000000000 : ℚ)⟩ kvd)
    (hi_zfac : Iv.mem ⟨(33456693467511 / 100000000000000 : ℚ), (104552167431 / 312500000000 : ℚ)⟩ zfac) :
    Iv.mem ⟨(-2783175325971 / 25000000000000 : ℚ), (-5566350600909 / 50000000000000 : ℚ)⟩ ((m00 * kvd) + ((m01 * zfac) * da2)) ∧
    Iv.mem ⟨(-42952403354393 / 100000000000000 : ℚ), (-21476201496879 / 50000000000000 : ℚ)⟩ ((m00 * kud) + (m01 * zfac)) ∧
    Iv.mem ⟨(-23229942187 / 25000000000000 : ℚ), (-92918819999 / 100000000000000 : ℚ)⟩ ((m10 * kvd) + ((m11 * zfac) * da2)) ∧
    Iv.mem ⟨(-358504847827 / 100000000000000 : ℚ), (-358501187623 / 100000000000000 : ℚ)⟩ ((m10 * kud) + (m11 * zfac)) := by
  have h_m1 : Iv.mem ⟨(-639369128857 / 10000000000000 : ℚ), (-6393691209063 / 100000000000000 : ℚ)⟩ (m00 * kvd) := Iv.mem_mul_pn hi_m00 hi_kvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m2 : Iv.mem ⟨(-1828414004131 / 10000000000000 : ℚ), (-142844843503 / 781250000000 : ℚ)⟩ (m01 * zfac) := Iv.mem_mul_np hi_m01 hi_zfac (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m3 : Iv.mem ⟨(-2369505007657 / 50000000000000 : ℚ), (-947801998551 / 20000000000000 : ℚ)⟩ ((m01 * zfac) * da2) := Iv.mem_mul_np h_m2 hi_da2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a4 : Iv.mem ⟨(-2783175325971 / 25000000000000 : ℚ), (-5566350600909 / 50000000000000 : ℚ)⟩ ((m00 * kvd) + ((m01 * zfac) * da2)) := Iv.mem_add_b h_m1 h_m3 (by norm_num) (by norm_num)
  have h_m5 : Iv.mem ⟨(-24668263313083 / 100000000000000 : ℚ), (-12334131512687 / 50000000000000 : ℚ)⟩ (m00 * kud) := Iv.mem_mul_pn hi_m00 hi_kud (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m6 : Iv.mem ⟨(-1828414004131 / 10000000000000 : ℚ), (-142844843503 / 781250000000 : ℚ)⟩ (m01 * zfac) := Iv.mem_mul_np hi_m01 hi_zfac (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a7 : Iv.mem ⟨(-42952403354393 / 100000000000000 : ℚ), (-21476201496879 / 50000000000000 : ℚ)⟩ ((m00 * kud) + (m01 * zfac)) := Iv.mem_add_b h_m5 h_m6 (by norm_num) (by norm_num)
  have h_m8 : Iv.mem ⟨(-13539504927 / 25000000000000 : ℚ), (-54158016949 / 100000000000000 : ℚ)⟩ (m10 * kvd) := Iv.mem_mul_pn hi_m10 hi_kvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m9 : Iv.mem ⟨(-14955132937 / 10000000000000 : ℚ), (-2990953593 / 2000000000000 : ℚ)⟩ (m11 * zfac) := Iv.mem_mul_np hi_m11 hi_zfac (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m10 : Iv.mem ⟨(-484521863 / 1250000000000 : ℚ), (-775216061 / 2000000000000 : ℚ)⟩ ((m11 * zfac) * da2) := Iv.mem_mul_np h_m9 hi_da2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a11 : Iv.mem ⟨(-23229942187 / 25000000000000 : ℚ), (-92918819999 / 100000000000000 : ℚ)⟩ ((m10 * kvd) + ((m11 * zfac) * da2)) := Iv.mem_add_b h_m8 h_m10 (by norm_num) (by norm_num)
  have h_m12 : Iv.mem ⟨(-208953518457 / 100000000000000 : ℚ), (-208953507973 / 100000000000000 : ℚ)⟩ (m10 * kud) := Iv.mem_mul_pn hi_m10 hi_kud (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m13 : Iv.mem ⟨(-14955132937 / 10000000000000 : ℚ), (-2990953593 / 2000000000000 : ℚ)⟩ (m11 * zfac) := Iv.mem_mul_np hi_m11 hi_zfac (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a14 : Iv.mem ⟨(-358504847827 / 100000000000000 : ℚ), (-358501187623 / 100000000000000 : ℚ)⟩ ((m10 * kud) + (m11 * zfac)) := Iv.mem_add_b h_m12 h_m13 (by norm_num) (by norm_num)
  exact ⟨h_a4, h_a7, h_a11, h_a14⟩

set_option maxHeartbeats 800000 in
private lemma s2l_s7 (ti1 : ℝ) (h200 : ℝ) (h201 : ℝ) (h211 : ℝ) (c00 : ℝ) (c01 : ℝ) (c10 : ℝ) (c11 : ℝ)
    (hi_ti1 : Iv.mem ⟨(3660676769 / 9765625000 : ℚ), (18742665057281 / 50000000000000 : ℚ)⟩ ti1)
    (hi_h200 : Iv.mem ⟨(13723652288903 / 25000000000000 : ℚ), (27447309301531 / 50000000000000 : ℚ)⟩ h200)
    (hi_h201 : Iv.mem ⟨(-93874550643881 / 12500000000000 : ℚ), (-375498150428711 / 50000000000000 : ℚ)⟩ h201)
    (hi_h211 : Iv.mem ⟨(99275118936808199 / 100000000000000 : ℚ), (49637564322369991 / 50000000000000 : ℚ)⟩ h211)
    (hi_c00 : Iv.mem ⟨(-2783175325971 / 25000000000000 : ℚ), (-5566350600909 / 50000000000000 : ℚ)⟩ c00)
    (hi_c01 : Iv.mem ⟨(-42952403354393 / 100000000000000 : ℚ), (-21476201496879 / 50000000000000 : ℚ)⟩ c01)
    (hi_c10 : Iv.mem ⟨(-23229942187 / 25000000000000 : ℚ), (-92918819999 / 100000000000000 : ℚ)⟩ c10)
    (hi_c11 : Iv.mem ⟨(-358504847827 / 100000000000000 : ℚ), (-358501187623 / 100000000000000 : ℚ)⟩ c11) :
    Iv.mem ⟨(7619203657783 / 20000000000000 : ℚ), (38096020198803 / 100000000000000 : ℚ)⟩ (ti1 + ((c00 * ((h200 * c00) + (h201 * c10))) + (c10 * ((h201 * c00) + (h211 * c10))))) ∧
    Iv.mem ⟨(2356168920561 / 100000000000000 : ℚ), (294522035821 / 12500000000000 : ℚ)⟩ ((c00 * ((h200 * c01) + (h201 * c11))) + (c10 * ((h201 * c01) + (h211 * c11)))) ∧
    Iv.mem ⟨(104545308239333 / 50000000000000 : ℚ), (52272661222829 / 25000000000000 : ℚ)⟩ ((2 : ℝ) + ((c01 * ((h200 * c01) + (h201 * c11))) + (c11 * ((h201 * c01) + (h211 * c11))))) ∧
    Iv.mem ⟨(79599683827183 / 100000000000000 : ℚ), (39799849495891 / 50000000000000 : ℚ)⟩ (((ti1 + ((c00 * ((h200 * c00) + (h201 * c10))) + (c10 * ((h201 * c00) + (h211 * c10))))) * ((2 : ℝ) + ((c01 * ((h200 * c01) + (h201 * c11))) + (c11 * ((h201 * c01) + (h211 * c11)))))) - (((c00 * ((h200 * c01) + (h201 * c11))) + (c10 * ((h201 * c01) + (h211 * c11)))) ^ 2)) := by
  have h_c1 : Iv.mem ⟨(2 : ℚ), (2 : ℚ)⟩ (2 : ℝ) := Iv.mem_pt_r (2 : ℚ) (2 : ℝ) (by push_cast; norm_num)
  have h_m1 : Iv.mem ⟨(-3055626960493 / 50000000000000 : ℚ), (-15278132033 / 250000000000 : ℚ)⟩ (h200 * c00) := Iv.mem_mul_pn hi_h200 hi_c00 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m2 : Iv.mem ⟨(5451694539 / 781250000000 : ℚ), (697824122973 / 100000000000000 : ℚ)⟩ (h201 * c10) := Iv.mem_mul_nn hi_h201 hi_c10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a3 : Iv.mem ⟨(-2706718509997 / 50000000000000 : ℚ), (-5413428690227 / 100000000000000 : ℚ)⟩ ((h200 * c00) + (h201 * c10)) := Iv.mem_add_b h_m1 h_m2 (by norm_num) (by norm_num)
  have h_m4 : Iv.mem ⟨(-23578558002243 / 100000000000000 : ℚ), (-11789276873183 / 50000000000000 : ℚ)⟩ (h200 * c01) := Iv.mem_mul_pn hi_h200 hi_c01 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m5 : Iv.mem ⟨(1346165328789 / 50000000000000 : ℚ), (1346179259737 / 50000000000000 : ℚ)⟩ (h201 * c11) := Iv.mem_mul_nn hi_h201 hi_c11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a6 : Iv.mem ⟨(-4177245468933 / 20000000000000 : ℚ), (-5221548806723 / 25000000000000 : ℚ)⟩ ((h200 * c01) + (h201 * c11)) := Iv.mem_add_b h_m4 h_m5 (by norm_num) (by norm_num)
  have h_m7 : Iv.mem ⟨(41803087105581 / 50000000000000 : ℚ), (83606186588373 / 100000000000000 : ℚ)⟩ (h201 * c00) := Iv.mem_mul_nn hi_h201 hi_c00 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m8 : Iv.mem ⟨(-23061554990243 / 25000000000000 : ℚ), (-18449053813737 / 20000000000000 : ℚ)⟩ (h211 * c10) := Iv.mem_mul_pn hi_h211 hi_c10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a9 : Iv.mem ⟨(-864004574981 / 10000000000000 : ℚ), (-1079885310039 / 12500000000000 : ℚ)⟩ ((h201 * c00) + (h211 * c10)) := Iv.mem_add_b h_m7 h_m8 (by norm_num) (by norm_num)
  have h_m10 : Iv.mem ⟨(64514191522499 / 20000000000000 : ℚ), (32257100511747 / 10000000000000 : ℚ)⟩ (h201 * c01) := Iv.mem_mul_nn hi_h201 hi_c01 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m11 : Iv.mem ⟨(-88976537219471 / 25000000000000 : ℚ), (-355902480402603 / 100000000000000 : ℚ)⟩ (h211 * c11) := Iv.mem_mul_pn hi_h211 hi_c11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a12 : Iv.mem ⟨(-33335191265389 / 100000000000000 : ℚ), (-33331475285133 / 100000000000000 : ℚ)⟩ ((h201 * c01) + (h211 * c11)) := Iv.mem_add_b h_m10 h_m11 (by norm_num) (by norm_num)
  have h_m13 : Iv.mem ⟨(75332605107 / 12500000000000 : ℚ), (60266177371 / 10000000000000 : ℚ)⟩ (c00 * ((h200 * c00) + (h201 * c10))) := Iv.mem_mul_nn hi_c00 h_a3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m14 : Iv.mem ⟨(8027333499 / 100000000000000 : ℚ), (8028310531 / 100000000000000 : ℚ)⟩ (c10 * ((h201 * c00) + (h211 * c10))) := Iv.mem_mul_nn hi_c10 h_a9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a15 : Iv.mem ⟨(122137634871 / 20000000000000 : ℚ), (610690084241 / 100000000000000 : ℚ)⟩ ((c00 * ((h200 * c00) + (h201 * c10))) + (c10 * ((h201 * c00) + (h211 * c10)))) := Iv.mem_add_b h_m13 h_m14 (by norm_num) (by norm_num)
  have h_a16 : Iv.mem ⟨(7619203657783 / 20000000000000 : ℚ), (38096020198803 / 100000000000000 : ℚ)⟩ (ti1 + ((c00 * ((h200 * c00) + (h201 * c10))) + (c10 * ((h201 * c00) + (h211 * c10))))) := Iv.mem_add_b hi_ti1 h_a15 (by norm_num) (by norm_num)
  have h_m17 : Iv.mem ⟨(1162598853519 / 50000000000000 : ℚ), (581300325983 / 25000000000000 : ℚ)⟩ (c00 * ((h200 * c01) + (h201 * c11))) := Iv.mem_mul_nn hi_c00 h_a6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m18 : Iv.mem ⟨(30971213523 / 100000000000000 : ℚ), (7743745659 / 25000000000000 : ℚ)⟩ (c10 * ((h201 * c01) + (h211 * c11))) := Iv.mem_mul_nn hi_c10 h_a12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a19 : Iv.mem ⟨(2356168920561 / 100000000000000 : ℚ), (294522035821 / 12500000000000 : ℚ)⟩ ((c00 * ((h200 * c01) + (h201 * c11))) + (c10 * ((h201 * c01) + (h211 * c11)))) := Iv.mem_add_b h_m17 h_m18 (by norm_num) (by norm_num)
  have h_m20 : Iv.mem ⟨(8971122743917 / 100000000000000 : ℚ), (8971136614597 / 100000000000000 : ℚ)⟩ (c01 * ((h200 * c01) + (h201 * c11))) := Iv.mem_mul_nn hi_c01 h_a6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m21 : Iv.mem ⟨(119493734749 / 100000000000000 : ℚ), (119508276719 / 100000000000000 : ℚ)⟩ (c11 * ((h201 * c01) + (h211 * c11))) := Iv.mem_mul_nn hi_c11 h_a12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a22 : Iv.mem ⟨(4545308239333 / 50000000000000 : ℚ), (2272661222829 / 25000000000000 : ℚ)⟩ ((c01 * ((h200 * c01) + (h201 * c11))) + (c11 * ((h201 * c01) + (h211 * c11)))) := Iv.mem_add_b h_m20 h_m21 (by norm_num) (by norm_num)
  have h_a23 : Iv.mem ⟨(104545308239333 / 50000000000000 : ℚ), (52272661222829 / 25000000000000 : ℚ)⟩ ((2 : ℝ) + ((c01 * ((h200 * c01) + (h201 * c11))) + (c11 * ((h201 * c01) + (h211 * c11))))) := Iv.mem_add_b h_c1 h_a22 (by norm_num) (by norm_num)
  have h_m24 : Iv.mem ⟨(79655199494117 / 100000000000000 : ℚ), (19913803577901 / 25000000000000 : ℚ)⟩ ((ti1 + ((c00 * ((h200 * c00) + (h201 * c10))) + (c10 * ((h201 * c00) + (h211 * c10))))) * ((2 : ℝ) + ((c01 * ((h200 * c01) + (h201 * c11))) + (c11 * ((h201 * c01) + (h211 * c11)))))) := Iv.mem_mul_pp h_a16 h_a23 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_q25 : Iv.mem ⟨(27757659911 / 50000000000000 : ℚ), (27757833467 / 50000000000000 : ℚ)⟩ (((c00 * ((h200 * c01) + (h201 * c11))) + (c10 * ((h201 * c01) + (h211 * c11)))) ^ 2) := Iv.mem_sq_nn h_a19 (by norm_num) (by norm_num) (by norm_num)
  have h_s26 : Iv.mem ⟨(79599683827183 / 100000000000000 : ℚ), (39799849495891 / 50000000000000 : ℚ)⟩ (((ti1 + ((c00 * ((h200 * c00) + (h201 * c10))) + (c10 * ((h201 * c00) + (h211 * c10))))) * ((2 : ℝ) + ((c01 * ((h200 * c01) + (h201 * c11))) + (c11 * ((h201 * c01) + (h211 * c11)))))) - (((c00 * ((h200 * c01) + (h201 * c11))) + (c10 * ((h201 * c01) + (h211 * c11)))) ^ 2)) := Iv.mem_sub_b h_m24 h_q25 (by norm_num) (by norm_num)
  exact ⟨h_a16, h_a19, h_a23, h_s26⟩

set_option maxHeartbeats 800000 in
private lemma s2l_s8 (da2 : ℝ) (lam2 : ℝ) (q00 : ℝ) (q01 : ℝ) (q11 : ℝ) (detQ1 : ℝ)
    (hi_da2 : Iv.mem ⟨(5183738476023 / 20000000000000 : ℚ), (5183738480023 / 20000000000000 : ℚ)⟩ da2)
    (hi_lam2 : Iv.mem ⟨(145110712721301 / 100000000000000 : ℚ), (72555365462583 / 50000000000000 : ℚ)⟩ lam2)
    (hi_q00 : Iv.mem ⟨(7619203657783 / 20000000000000 : ℚ), (38096020198803 / 100000000000000 : ℚ)⟩ q00)
    (hi_q01 : Iv.mem ⟨(2356168920561 / 100000000000000 : ℚ), (294522035821 / 12500000000000 : ℚ)⟩ q01)
    (hi_q11 : Iv.mem ⟨(104545308239333 / 50000000000000 : ℚ), (52272661222829 / 25000000000000 : ℚ)⟩ q11)
    (hi_detQ1 : Iv.mem ⟨(79599683827183 / 100000000000000 : ℚ), (39799849495891 / 50000000000000 : ℚ)⟩ detQ1) :
    Iv.mem ⟨(18899967793003 / 20000000000000 : ℚ), (47249948415121 / 50000000000000 : ℚ)⟩ (((q11 * (lam2 * da2)) - (q01 * lam2)) * (detQ1⁻¹)) ∧
    Iv.mem ⟨(68335970489463 / 100000000000000 : ℚ), (68335999323179 / 100000000000000 : ℚ)⟩ ((((-q01) * (lam2 * da2)) + (q00 * lam2)) * (detQ1⁻¹)) ∧
    Iv.mem ⟨(16838119817289 / 12500000000000 : ℚ), (134705039068617 / 100000000000000 : ℚ)⟩ (((lam2 * da2) * (((q11 * (lam2 * da2)) - (q01 * lam2)) * (detQ1⁻¹))) + (lam2 * ((((-q01) * (lam2 * da2)) + (q00 * lam2)) * (detQ1⁻¹)))) ∧
    Iv.mem ⟨(74236272593381 / 100000000000000 : ℚ), (14847263394771 / 20000000000000 : ℚ)⟩ ((((lam2 * da2) * (((q11 * (lam2 * da2)) - (q01 * lam2)) * (detQ1⁻¹))) + (lam2 * ((((-q01) * (lam2 * da2)) + (q00 * lam2)) * (detQ1⁻¹))))⁻¹) := by
  have h_m1 : Iv.mem ⟨(18805399620413 / 50000000000000 : ℚ), (37610803988053 / 100000000000000 : ℚ)⟩ (lam2 * da2) := Iv.mem_mul_pp hi_lam2 hi_da2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i2 : Iv.mem ⟨(125628615769419 / 100000000000000 : ℚ), (125628639703027 / 100000000000000 : ℚ)⟩ (detQ1⁻¹) := Iv.mem_inv_pos_b hi_detQ1 (by norm_num) (by norm_num) (by norm_num)
  have h_m3 : Iv.mem ⟨(19660162998799 / 25000000000000 : ℚ), (78640672607429 / 100000000000000 : ℚ)⟩ (q11 * (lam2 * da2)) := Iv.mem_mul_pp hi_q11 h_m1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m4 : Iv.mem ⟨(3419053513543 / 100000000000000 : ℚ), (136762585253 / 4000000000000 : ℚ)⟩ (q01 * lam2) := Iv.mem_mul_pp hi_q01 hi_lam2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s5 : Iv.mem ⟨(75221587363871 / 100000000000000 : ℚ), (37610809546943 / 50000000000000 : ℚ)⟩ ((q11 * (lam2 * da2)) - (q01 * lam2)) := Iv.mem_sub_b h_m3 h_m4 (by norm_num) (by norm_num)
  have h_m6 : Iv.mem ⟨(18899967793003 / 20000000000000 : ℚ), (47249948415121 / 50000000000000 : ℚ)⟩ (((q11 * (lam2 * da2)) - (q01 * lam2)) * (detQ1⁻¹)) := Iv.mem_mul_pp h_s5 h_i2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_n7 : Iv.mem ⟨(-294522035821 / 12500000000000 : ℚ), (-2356168920561 / 100000000000000 : ℚ)⟩ (-q01) := Iv.mem_neg_b hi_q01 (by norm_num) (by norm_num)
  have h_m8 : Iv.mem ⟨(-177235368951 / 20000000000000 : ℚ), (-443086981243 / 50000000000000 : ℚ)⟩ ((-q01) * (lam2 * da2)) := Iv.mem_mul_np h_n7 h_m1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m9 : Iv.mem ⟨(55281403657481 / 100000000000000 : ℚ), (27640706681941 / 50000000000000 : ℚ)⟩ (q00 * lam2) := Iv.mem_mul_pp hi_q00 hi_lam2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a10 : Iv.mem ⟨(27197613406363 / 50000000000000 : ℚ), (13598809850349 / 25000000000000 : ℚ)⟩ (((-q01) * (lam2 * da2)) + (q00 * lam2)) := Iv.mem_add_b h_m8 h_m9 (by norm_num) (by norm_num)
  have h_m11 : Iv.mem ⟨(68335970489463 / 100000000000000 : ℚ), (68335999323179 / 100000000000000 : ℚ)⟩ ((((-q01) * (lam2 * da2)) + (q00 * lam2)) * (detQ1⁻¹)) := Iv.mem_mul_pp h_a10 h_i2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m12 : Iv.mem ⟨(7108428943207 / 20000000000000 : ℚ), (7108434193147 / 20000000000000 : ℚ)⟩ ((lam2 * da2) * (((q11 * (lam2 * da2)) - (q01 * lam2)) * (detQ1⁻¹))) := Iv.mem_mul_pp h_m1 h_m6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m13 : Iv.mem ⟨(99162813822277 / 100000000000000 : ℚ), (49581434051441 / 50000000000000 : ℚ)⟩ (lam2 * ((((-q01) * (lam2 * da2)) + (q00 * lam2)) * (detQ1⁻¹))) := Iv.mem_mul_pp hi_lam2 h_m11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a14 : Iv.mem ⟨(16838119817289 / 12500000000000 : ℚ), (134705039068617 / 100000000000000 : ℚ)⟩ (((lam2 * da2) * (((q11 * (lam2 * da2)) - (q01 * lam2)) * (detQ1⁻¹))) + (lam2 * ((((-q01) * (lam2 * da2)) + (q00 * lam2)) * (detQ1⁻¹)))) := Iv.mem_add_b h_m12 h_m13 (by norm_num) (by norm_num)
  have h_i15 : Iv.mem ⟨(74236272593381 / 100000000000000 : ℚ), (14847263394771 / 20000000000000 : ℚ)⟩ ((((lam2 * da2) * (((q11 * (lam2 * da2)) - (q01 * lam2)) * (detQ1⁻¹))) + (lam2 * ((((-q01) * (lam2 * da2)) + (q00 * lam2)) * (detQ1⁻¹))))⁻¹) := Iv.mem_inv_pos_b h_a14 (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h_m6, h_m11, h_a14, h_i15⟩

set_option maxHeartbeats 800000 in
private lemma s2l_s9 (h200 : ℝ) (h201 : ℝ) (h211 : ℝ) (c00 : ℝ) (c01 : ℝ) (c10 : ℝ) (c11 : ℝ) (bq0 : ℝ) (bq1 : ℝ)
    (hi_h200 : Iv.mem ⟨(13723652288903 / 25000000000000 : ℚ), (27447309301531 / 50000000000000 : ℚ)⟩ h200)
    (hi_h201 : Iv.mem ⟨(-93874550643881 / 12500000000000 : ℚ), (-375498150428711 / 50000000000000 : ℚ)⟩ h201)
    (hi_h211 : Iv.mem ⟨(99275118936808199 / 100000000000000 : ℚ), (49637564322369991 / 50000000000000 : ℚ)⟩ h211)
    (hi_c00 : Iv.mem ⟨(-2783175325971 / 25000000000000 : ℚ), (-5566350600909 / 50000000000000 : ℚ)⟩ c00)
    (hi_c01 : Iv.mem ⟨(-42952403354393 / 100000000000000 : ℚ), (-21476201496879 / 50000000000000 : ℚ)⟩ c01)
    (hi_c10 : Iv.mem ⟨(-23229942187 / 25000000000000 : ℚ), (-92918819999 / 100000000000000 : ℚ)⟩ c10)
    (hi_c11 : Iv.mem ⟨(-358504847827 / 100000000000000 : ℚ), (-358501187623 / 100000000000000 : ℚ)⟩ c11)
    (hi_bq0 : Iv.mem ⟨(18899967793003 / 20000000000000 : ℚ), (47249948415121 / 50000000000000 : ℚ)⟩ bq0)
    (hi_bq1 : Iv.mem ⟨(68335970489463 / 100000000000000 : ℚ), (68335999323179 / 100000000000000 : ℚ)⟩ bq1) :
    Iv.mem ⟨(-387770115117 / 2000000000000 : ℚ), (-9694232210631 / 50000000000000 : ℚ)⟩ ((h200 * ((c00 * bq0) + (c01 * bq1))) + (h201 * ((c10 * bq0) + (c11 * bq1)))) ∧
    Iv.mem ⟨(-30944911785869 / 100000000000000 : ℚ), (-30941164757703 / 100000000000000 : ℚ)⟩ ((h201 * ((c00 * bq0) + (c01 * bq1))) + (h211 * ((c10 * bq0) + (c11 * bq1)))) := by
  have h_m1 : Iv.mem ⟨(-1052039124659 / 10000000000000 : ℚ), (-5260192354087 / 50000000000000 : ℚ)⟩ (c00 * bq0) := Iv.mem_mul_np hi_c00 hi_bq0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m2 : Iv.mem ⟨(-7337988516387 / 25000000000000 : ℚ), (-29351941434329 / 100000000000000 : ℚ)⟩ (c01 * bq1) := Iv.mem_mul_np hi_c01 hi_bq1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a3 : Iv.mem ⟨(-19936172656069 / 50000000000000 : ℚ), (-39872326142503 / 100000000000000 : ℚ)⟩ ((c00 * bq0) + (c01 * bq1)) := Iv.mem_add_b h_m1 h_m2 (by norm_num) (by norm_num)
  have h_m4 : Iv.mem ⟨(-43904542801 / 50000000000000 : ℚ), (-87808135267 / 100000000000000 : ℚ)⟩ (c10 * bq0) := Iv.mem_mul_np hi_c10 hi_bq0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m5 : Iv.mem ⟨(-48997574077 / 20000000000000 : ℚ), (-122492632889 / 50000000000000 : ℚ)⟩ (c11 * bq1) := Iv.mem_mul_np hi_c11 hi_bq1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a6 : Iv.mem ⟨(-332796955987 / 100000000000000 : ℚ), (-66558680209 / 20000000000000 : ℚ)⟩ ((c10 * bq0) + (c11 * bq1)) := Iv.mem_add_b h_m4 h_m5 (by norm_num) (by norm_num)
  have h_m7 : Iv.mem ⟨(-4377554377439 / 20000000000000 : ℚ), (-21887757597177 / 100000000000000 : ℚ)⟩ (h200 * ((c00 * bq0) + (c01 * bq1))) := Iv.mem_mul_pn hi_h200 h_a3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m8 : Iv.mem ⟨(499853226269 / 20000000000000 : ℚ), (499858635183 / 20000000000000 : ℚ)⟩ (h201 * ((c10 * bq0) + (c11 * bq1))) := Iv.mem_mul_nn hi_h201 h_a6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a9 : Iv.mem ⟨(-387770115117 / 2000000000000 : ℚ), (-9694232210631 / 50000000000000 : ℚ)⟩ ((h200 * ((c00 * bq0) + (c01 * bq1))) + (h201 * ((c10 * bq0) + (c11 * bq1)))) := Iv.mem_add_b h_m7 h_m8 (by norm_num) (by norm_num)
  have h_m10 : Iv.mem ⟨(74859923599001 / 25000000000000 : ℚ), (299439879943569 / 100000000000000 : ℚ)⟩ (h201 * ((c00 * bq0) + (c01 * bq1))) := Iv.mem_mul_nn hi_h201 h_a3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m11 : Iv.mem ⟨(-330384606181873 / 100000000000000 : ℚ), (-41297630587659 / 12500000000000 : ℚ)⟩ (h211 * ((c10 * bq0) + (c11 * bq1))) := Iv.mem_mul_pn hi_h211 h_a6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a12 : Iv.mem ⟨(-30944911785869 / 100000000000000 : ℚ), (-30941164757703 / 100000000000000 : ℚ)⟩ ((h201 * ((c00 * bq0) + (c01 * bq1))) + (h211 * ((c10 * bq0) + (c11 * bq1)))) := Iv.mem_add_b h_m10 h_m11 (by norm_num) (by norm_num)
  exact ⟨h_a9, h_a12⟩

private lemma s2l_chain (a1 a2 a3 : ℝ)
    (ha1 : Iv.mem ⟨(14783999 / 50000000 : ℚ), (14783999 / 50000000 : ℚ)⟩ a1)
    (ha2 : Iv.mem ⟨(10505978116023 / 20000000000000 : ℚ), (10505978120023 / 20000000000000 : ℚ)⟩ a2)
    (ha3 : Iv.mem ⟨(1417658079131 / 5000000000000 : ℚ), (1417658079231 / 5000000000000 : ℚ)⟩ a3) :
    Iv.mem ⟨(5183738476023 / 20000000000000 : ℚ), (5183738480023 / 20000000000000 : ℚ)⟩ (da2D fn23Params a1 a2) ∧
    Iv.mem ⟨(2684114269 / 9765625000 : ℚ), (13742665057281 / 50000000000000 : ℚ)⟩ (tau1D fn23Params a1) ∧
    Iv.mem ⟨(2046045120423 / 5000000000000 : ℚ), (20460451214599 / 50000000000000 : ℚ)⟩ (tau2D fn23Params a1 a2) ∧
    Iv.mem ⟨(6669275666933 / 25000000000000 : ℚ), (13338551333867 / 50000000000000 : ℚ)⟩ (aE1Raw fn23Params a1) ∧
    Iv.mem ⟨(17216723445883 / 100000000000000 : ℚ), (17216723456519 / 100000000000000 : ℚ)⟩ (aP3Raw fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(-2219274023741 / 50000000000000 : ℚ), (-2219273939907 / 50000000000000 : ℚ)⟩ (lam3Raw fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(204680037669 / 100000000000000 : ℚ), (40936011473 / 20000000000000 : ℚ)⟩ (detS2Raw fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(99275118936808199 / 100000000000000 : ℚ), (49637564322369991 / 50000000000000 : ℚ)⟩ (h211Raw fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(904452420251 / 3125000000000 : ℚ), (28942483146849 / 100000000000000 : ℚ)⟩ (aP2Raw fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(27548579596669 / 50000000000000 : ℚ), (5509717006303 / 10000000000000 : ℚ)⟩ (p2rD fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(145110712721301 / 100000000000000 : ℚ), (72555365462583 / 50000000000000 : ℚ)⟩ (lam2Raw fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(49580030354803 / 50000000000000 : ℚ), (6197503796389 / 6250000000000 : ℚ)⟩ (m00D fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(-54650170372413 / 100000000000000 : ℚ), (-10930034066959 / 20000000000000 : ℚ)⟩ (m01D fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(52496203611 / 6250000000000 : ℚ), (419969645197 / 50000000000000 : ℚ)⟩ (m10D fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(-89399945647 / 20000000000000 : ℚ), (-17879552837 / 4000000000000 : ℚ)⟩ (m11D fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(33456693467511 / 100000000000000 : ℚ), (104552167431 / 312500000000 : ℚ)⟩ (zfacD fn23Params a1 a2) ∧
    Iv.mem ⟨(79599683827183 / 100000000000000 : ℚ), (39799849495891 / 50000000000000 : ℚ)⟩ (detQ1Raw fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(16838119817289 / 12500000000000 : ℚ), (134705039068617 / 100000000000000 : ℚ)⟩ (denom1Raw fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(74236272593381 / 100000000000000 : ℚ), (14847263394771 / 20000000000000 : ℚ)⟩ (h1D fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(-387770115117 / 2000000000000 : ℚ), (-9694232210631 / 50000000000000 : ℚ)⟩ (ht0D fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(-30944911785869 / 100000000000000 : ℚ), (-30941164757703 / 100000000000000 : ℚ)⟩ (ht1D fn23Params a1 a2 a3) := by
  have ⟨hda2_, hda3_, htau1_, htau2_, htau3_, hti1_, hti2_, hti3_, hkap_⟩ := s2l_s1 a1 a2 a3 ha1 ha2 ha3
  have hda2 : Iv.mem ⟨(5183738476023 / 20000000000000 : ℚ), (5183738480023 / 20000000000000 : ℚ)⟩ (da2D fn23Params a1 a2) := hda2_
  have hda3 : Iv.mem ⟨(-4730934989371 / 25000000000000 : ℚ), (-18923739937483 / 100000000000000 : ℚ)⟩ (da3D fn23Params a2 a3) := hda3_
  have htau1 : Iv.mem ⟨(2684114269 / 9765625000 : ℚ), (13742665057281 / 50000000000000 : ℚ)⟩ (tau1D fn23Params a1) := htau1_
  have htau2 : Iv.mem ⟨(2046045120423 / 5000000000000 : ℚ), (20460451214599 / 50000000000000 : ℚ)⟩ (tau2D fn23Params a1 a2) := htau2_
  have htau3 : Iv.mem ⟨(6010382634111 / 12500000000000 : ℚ), (1502595659649 / 3125000000000 : ℚ)⟩ (tau3D fn23Params a1 a2 a3) := htau3_
  have hti1 : Iv.mem ⟨(3660676769 / 9765625000 : ℚ), (18742665057281 / 50000000000000 : ℚ)⟩ (ti1D fn23Params a1) := hti1_
  have hti2 : Iv.mem ⟨(2546045120423 / 5000000000000 : ℚ), (25460451214599 / 50000000000000 : ℚ)⟩ (ti2D fn23Params a1 a2) := hti2_
  have hti3 : Iv.mem ⟨(7260382634111 / 12500000000000 : ℚ), (1815095659649 / 3125000000000 : ℚ)⟩ (ti3D fn23Params a1 a2 a3) := hti3_
  have hkap : Iv.mem ⟨(726038263411 / 12500000000000 : ℚ), (5808306110877 / 100000000000000 : ℚ)⟩ (kapD fn23Params a1 a2 a3) := hkap_
  have ⟨haE1_, haP3_, hp3r_, hlam3_, hV3_, hcu_, hcv_⟩ := s2l_s2 a3 (da3D fn23Params a2 a3) (tau3D fn23Params a1 a2 a3) (ti1D fn23Params a1) (ti3D fn23Params a1 a2 a3) (kapD fn23Params a1 a2 a3) ha3 hda3 htau3 hti1 hti3 hkap
  have haE1 : Iv.mem ⟨(6669275666933 / 25000000000000 : ℚ), (13338551333867 / 50000000000000 : ℚ)⟩ (aE1Raw fn23Params a1) := haE1_
  have haP3 : Iv.mem ⟨(17216723445883 / 100000000000000 : ℚ), (17216723456519 / 100000000000000 : ℚ)⟩ (aP3Raw fn23Params a1 a2 a3) := haP3_
  have hp3r : Iv.mem ⟨(30361205741553 / 50000000000000 : ℚ), (60722411524903 / 100000000000000 : ℚ)⟩ (p3rD fn23Params a1 a2 a3) := hp3r_
  have hlam3 : Iv.mem ⟨(-2219274023741 / 50000000000000 : ℚ), (-2219273939907 / 50000000000000 : ℚ)⟩ (lam3Raw fn23Params a1 a2 a3) := hlam3_
  have hV3 : Iv.mem ⟨(91083617226327 / 50000000000000 : ℚ), (91083617285683 / 50000000000000 : ℚ)⟩ (V3D fn23Params a1 a2 a3) := hV3_
  have hcu : Iv.mem ⟨(-30361205821201 / 50000000000000 : ℚ), (-6072241136561 / 10000000000000 : ℚ)⟩ (cuD fn23Params a1 a2 a3) := hcu_
  have hcv : Iv.mem ⟨(2872737802649 / 25000000000000 : ℚ), (5745475637561 / 50000000000000 : ℚ)⟩ (cvD fn23Params a1 a2 a3) := hcv_
  have ⟨hdetS2_, hh200_, hh201_, hh211_⟩ := s2l_s3 (da3D fn23Params a2 a3) (ti2D fn23Params a1 a2) (lam3Raw fn23Params a1 a2 a3) (V3D fn23Params a1 a2 a3) (cuD fn23Params a1 a2 a3) (cvD fn23Params a1 a2 a3) hda3 hti2 hlam3 hV3 hcu hcv
  have hdetS2 : Iv.mem ⟨(204680037669 / 100000000000000 : ℚ), (40936011473 / 20000000000000 : ℚ)⟩ (detS2Raw fn23Params a1 a2 a3) := hdetS2_
  have hh200 : Iv.mem ⟨(13723652288903 / 25000000000000 : ℚ), (27447309301531 / 50000000000000 : ℚ)⟩ (h200D fn23Params a1 a2 a3) := hh200_
  have hh201 : Iv.mem ⟨(-93874550643881 / 12500000000000 : ℚ), (-375498150428711 / 50000000000000 : ℚ)⟩ (h201D fn23Params a1 a2 a3) := hh201_
  have hh211 : Iv.mem ⟨(99275118936808199 / 100000000000000 : ℚ), (49637564322369991 / 50000000000000 : ℚ)⟩ (h211Raw fn23Params a1 a2 a3) := hh211_
  have ⟨haP2_, hp2r_, hlam2_⟩ := s2l_s4 a2 (da2D fn23Params a1 a2) (tau2D fn23Params a1 a2) (p3rD fn23Params a1 a2 a3) (h201D fn23Params a1 a2 a3) (h211Raw fn23Params a1 a2 a3) ha2 hda2 htau2 hp3r hh201 hh211
  have haP2 : Iv.mem ⟨(904452420251 / 3125000000000 : ℚ), (28942483146849 / 100000000000000 : ℚ)⟩ (aP2Raw fn23Params a1 a2 a3) := haP2_
  have hp2r : Iv.mem ⟨(27548579596669 / 50000000000000 : ℚ), (5509717006303 / 10000000000000 : ℚ)⟩ (p2rD fn23Params a1 a2 a3) := hp2r_
  have hlam2 : Iv.mem ⟨(145110712721301 / 100000000000000 : ℚ), (72555365462583 / 50000000000000 : ℚ)⟩ (lam2Raw fn23Params a1 a2 a3) := hlam2_
  have ⟨hm00_, hm01_, hm10_, hm11_, hkud_, hkvd_, hzfac_⟩ := s2l_s5 a2 (da2D fn23Params a1 a2) (da3D fn23Params a2 a3) (tau2D fn23Params a1 a2) (ti2D fn23Params a1 a2) (lam3Raw fn23Params a1 a2 a3) (p3rD fn23Params a1 a2 a3) (p2rD fn23Params a1 a2 a3) ha2 hda2 hda3 htau2 hti2 hlam3 hp3r hp2r
  have hm00 : Iv.mem ⟨(49580030354803 / 50000000000000 : ℚ), (6197503796389 / 6250000000000 : ℚ)⟩ (m00D fn23Params a1 a2 a3) := hm00_
  have hm01 : Iv.mem ⟨(-54650170372413 / 100000000000000 : ℚ), (-10930034066959 / 20000000000000 : ℚ)⟩ (m01D fn23Params a1 a2 a3) := hm01_
  have hm10 : Iv.mem ⟨(52496203611 / 6250000000000 : ℚ), (419969645197 / 50000000000000 : ℚ)⟩ (m10D fn23Params a1 a2 a3) := hm10_
  have hm11 : Iv.mem ⟨(-89399945647 / 20000000000000 : ℚ), (-17879552837 / 4000000000000 : ℚ)⟩ (m11D fn23Params a1 a2 a3) := hm11_
  have hkud : Iv.mem ⟨(-995088672937 / 4000000000000 : ℚ), (-24877216541463 / 100000000000000 : ℚ)⟩ (kudD fn23Params a1 a2) := hkud_
  have hkvd : Iv.mem ⟨(-3223924653087 / 50000000000000 : ℚ), (-1611962307029 / 25000000000000 : ℚ)⟩ (kvdD fn23Params a1 a2) := hkvd_
  have hzfac : Iv.mem ⟨(33456693467511 / 100000000000000 : ℚ), (104552167431 / 312500000000 : ℚ)⟩ (zfacD fn23Params a1 a2) := hzfac_
  have ⟨hc00_, hc01_, hc10_, hc11_⟩ := s2l_s6 (da2D fn23Params a1 a2) (m00D fn23Params a1 a2 a3) (m01D fn23Params a1 a2 a3) (m10D fn23Params a1 a2 a3) (m11D fn23Params a1 a2 a3) (kudD fn23Params a1 a2) (kvdD fn23Params a1 a2) (zfacD fn23Params a1 a2) hda2 hm00 hm01 hm10 hm11 hkud hkvd hzfac
  have hc00 : Iv.mem ⟨(-2783175325971 / 25000000000000 : ℚ), (-5566350600909 / 50000000000000 : ℚ)⟩ (c00D fn23Params a1 a2 a3) := hc00_
  have hc01 : Iv.mem ⟨(-42952403354393 / 100000000000000 : ℚ), (-21476201496879 / 50000000000000 : ℚ)⟩ (c01D fn23Params a1 a2 a3) := hc01_
  have hc10 : Iv.mem ⟨(-23229942187 / 25000000000000 : ℚ), (-92918819999 / 100000000000000 : ℚ)⟩ (c10D fn23Params a1 a2 a3) := hc10_
  have hc11 : Iv.mem ⟨(-358504847827 / 100000000000000 : ℚ), (-358501187623 / 100000000000000 : ℚ)⟩ (c11D fn23Params a1 a2 a3) := hc11_
  have ⟨hq00_, hq01_, hq11_, hdetQ1_⟩ := s2l_s7 (ti1D fn23Params a1) (h200D fn23Params a1 a2 a3) (h201D fn23Params a1 a2 a3) (h211Raw fn23Params a1 a2 a3) (c00D fn23Params a1 a2 a3) (c01D fn23Params a1 a2 a3) (c10D fn23Params a1 a2 a3) (c11D fn23Params a1 a2 a3) hti1 hh200 hh201 hh211 hc00 hc01 hc10 hc11
  have hq00 : Iv.mem ⟨(7619203657783 / 20000000000000 : ℚ), (38096020198803 / 100000000000000 : ℚ)⟩ (q00D fn23Params a1 a2 a3) := hq00_
  have hq01 : Iv.mem ⟨(2356168920561 / 100000000000000 : ℚ), (294522035821 / 12500000000000 : ℚ)⟩ (q01D fn23Params a1 a2 a3) := hq01_
  have hq11 : Iv.mem ⟨(104545308239333 / 50000000000000 : ℚ), (52272661222829 / 25000000000000 : ℚ)⟩ (q11D fn23Params a1 a2 a3) := hq11_
  have hdetQ1 : Iv.mem ⟨(79599683827183 / 100000000000000 : ℚ), (39799849495891 / 50000000000000 : ℚ)⟩ (detQ1Raw fn23Params a1 a2 a3) := hdetQ1_
  have ⟨hbq0_, hbq1_, hdenom1_, hh1_⟩ := s2l_s8 (da2D fn23Params a1 a2) (lam2Raw fn23Params a1 a2 a3) (q00D fn23Params a1 a2 a3) (q01D fn23Params a1 a2 a3) (q11D fn23Params a1 a2 a3) (detQ1Raw fn23Params a1 a2 a3) hda2 hlam2 hq00 hq01 hq11 hdetQ1
  have hbq0 : Iv.mem ⟨(18899967793003 / 20000000000000 : ℚ), (47249948415121 / 50000000000000 : ℚ)⟩ (bq0D fn23Params a1 a2 a3) := hbq0_
  have hbq1 : Iv.mem ⟨(68335970489463 / 100000000000000 : ℚ), (68335999323179 / 100000000000000 : ℚ)⟩ (bq1D fn23Params a1 a2 a3) := hbq1_
  have hdenom1 : Iv.mem ⟨(16838119817289 / 12500000000000 : ℚ), (134705039068617 / 100000000000000 : ℚ)⟩ (denom1Raw fn23Params a1 a2 a3) := hdenom1_
  have hh1 : Iv.mem ⟨(74236272593381 / 100000000000000 : ℚ), (14847263394771 / 20000000000000 : ℚ)⟩ (h1D fn23Params a1 a2 a3) := hh1_
  have ⟨hht0_, hht1_⟩ := s2l_s9 (h200D fn23Params a1 a2 a3) (h201D fn23Params a1 a2 a3) (h211Raw fn23Params a1 a2 a3) (c00D fn23Params a1 a2 a3) (c01D fn23Params a1 a2 a3) (c10D fn23Params a1 a2 a3) (c11D fn23Params a1 a2 a3) (bq0D fn23Params a1 a2 a3) (bq1D fn23Params a1 a2 a3) hh200 hh201 hh211 hc00 hc01 hc10 hc11 hbq0 hbq1
  have hht0 : Iv.mem ⟨(-387770115117 / 2000000000000 : ℚ), (-9694232210631 / 50000000000000 : ℚ)⟩ (ht0D fn23Params a1 a2 a3) := hht0_
  have hht1 : Iv.mem ⟨(-30944911785869 / 100000000000000 : ℚ), (-30941164757703 / 100000000000000 : ℚ)⟩ (ht1D fn23Params a1 a2 a3) := hht1_
  exact ⟨hda2, htau1, htau2, haE1, haP3, hlam3, hdetS2, hh211, haP2, hp2r, hlam2, hm00, hm01, hm10, hm11, hzfac, hdetQ1, hdenom1, hh1, hht0, hht1⟩

set_option maxHeartbeats 800000 in
private lemma s2l_s10 (a1 : ℝ) (da2 : ℝ) (tau1 : ℝ) (tau2 : ℝ) (zfac : ℝ) (lam2 : ℝ) (aE1 : ℝ) (h1 : ℝ) (m00 : ℝ) (m01 : ℝ) (m10 : ℝ) (m11 : ℝ) (ht0 : ℝ) (ht1 : ℝ)
    (hi_a1 : Iv.mem ⟨(14783999 / 50000000 : ℚ), (14783999 / 50000000 : ℚ)⟩ a1)
    (hi_da2 : Iv.mem ⟨(5183738476023 / 20000000000000 : ℚ), (5183738480023 / 20000000000000 : ℚ)⟩ da2)
    (hi_tau1 : Iv.mem ⟨(2684114269 / 9765625000 : ℚ), (13742665057281 / 50000000000000 : ℚ)⟩ tau1)
    (hi_tau2 : Iv.mem ⟨(2046045120423 / 5000000000000 : ℚ), (20460451214599 / 50000000000000 : ℚ)⟩ tau2)
    (hi_zfac : Iv.mem ⟨(33456693467511 / 100000000000000 : ℚ), (104552167431 / 312500000000 : ℚ)⟩ zfac)
    (hi_lam2 : Iv.mem ⟨(145110712721301 / 100000000000000 : ℚ), (72555365462583 / 50000000000000 : ℚ)⟩ lam2)
    (hi_aE1 : Iv.mem ⟨(6669275666933 / 25000000000000 : ℚ), (13338551333867 / 50000000000000 : ℚ)⟩ aE1)
    (hi_h1 : Iv.mem ⟨(74236272593381 / 100000000000000 : ℚ), (14847263394771 / 20000000000000 : ℚ)⟩ h1)
    (hi_m00 : Iv.mem ⟨(49580030354803 / 50000000000000 : ℚ), (6197503796389 / 6250000000000 : ℚ)⟩ m00)
    (hi_m01 : Iv.mem ⟨(-54650170372413 / 100000000000000 : ℚ), (-10930034066959 / 20000000000000 : ℚ)⟩ m01)
    (hi_m10 : Iv.mem ⟨(52496203611 / 6250000000000 : ℚ), (419969645197 / 50000000000000 : ℚ)⟩ m10)
    (hi_m11 : Iv.mem ⟨(-89399945647 / 20000000000000 : ℚ), (-17879552837 / 4000000000000 : ℚ)⟩ m11)
    (hi_ht0 : Iv.mem ⟨(-387770115117 / 2000000000000 : ℚ), (-9694232210631 / 50000000000000 : ℚ)⟩ ht0)
    (hi_ht1 : Iv.mem ⟨(-30944911785869 / 100000000000000 : ℚ), (-30941164757703 / 100000000000000 : ℚ)⟩ ht1) :
    Iv.mem ⟨(-45399633 / 20000000000000 : ℚ), (-17942521 / 10000000000000 : ℚ)⟩ (a1 - (((3 : ℝ) * aE1) * (h1 * ((lam2 * da2) - ((((m00 * (tau1 * (tau2⁻¹))) + (m01 * (zfac * da2))) * ht0) + (((m10 * (tau1 * (tau2⁻¹))) + (m11 * (zfac * da2))) * ht1)))))) := by
  have h_c1 : Iv.mem ⟨(3 : ℚ), (3 : ℚ)⟩ (3 : ℝ) := Iv.mem_pt_r (3 : ℚ) (3 : ℝ) (by push_cast; norm_num)
  have h_i1 : Iv.mem ⟨(61093471834487 / 25000000000000 : ℚ), (244373887461793 / 100000000000000 : ℚ)⟩ (tau2⁻¹) := Iv.mem_inv_pos_b hi_tau2 (by norm_num) (by norm_num) (by norm_num)
  have h_m2 : Iv.mem ⟨(67166969648617 / 100000000000000 : ℚ), (67166969682663 / 100000000000000 : ℚ)⟩ (tau1 * (tau2⁻¹)) := Iv.mem_mul_pp hi_tau1 h_i1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m3 : Iv.mem ⟨(4335768730201 / 50000000000000 : ℚ), (8671537495711 / 100000000000000 : ℚ)⟩ (zfac * da2) := Iv.mem_mul_pp hi_zfac hi_da2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m4 : Iv.mem ⟨(66602807880371 / 100000000000000 : ℚ), (1665070198401 / 2500000000000 : ℚ)⟩ (m00 * (tau1 * (tau2⁻¹))) := Iv.mem_mul_pp hi_m00 h_m2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m5 : Iv.mem ⟨(-2369505007657 / 50000000000000 : ℚ), (-947801998551 / 20000000000000 : ℚ)⟩ (m01 * (zfac * da2)) := Iv.mem_mul_np hi_m01 h_m3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a6 : Iv.mem ⟨(61863797865057 / 100000000000000 : ℚ), (12372759588657 / 20000000000000 : ℚ)⟩ ((m00 * (tau1 * (tau2⁻¹))) + (m01 * (zfac * da2))) := Iv.mem_add_b h_m4 h_m5 (by norm_num) (by norm_num)
  have h_m7 : Iv.mem ⟨(564161746337 / 100000000000000 : ℚ), (141040442133 / 25000000000000 : ℚ)⟩ (m10 * (tau1 * (tau2⁻¹))) := Iv.mem_mul_pp hi_m10 h_m2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m8 : Iv.mem ⟨(-484521863 / 1250000000000 : ℚ), (-775216061 / 2000000000000 : ℚ)⟩ (m11 * (zfac * da2)) := Iv.mem_mul_np hi_m11 h_m3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a9 : Iv.mem ⟨(525399997297 / 100000000000000 : ℚ), (262700482741 / 50000000000000 : ℚ)⟩ ((m10 * (tau1 * (tau2⁻¹))) + (m11 * (zfac * da2))) := Iv.mem_add_b h_m7 h_m8 (by norm_num) (by norm_num)
  have h_m10 : Iv.mem ⟨(18805399620413 / 50000000000000 : ℚ), (37610803988053 / 100000000000000 : ℚ)⟩ (lam2 * da2) := Iv.mem_mul_pp hi_lam2 hi_da2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m11 : Iv.mem ⟨(-5997233012511 / 50000000000000 : ℚ), (-2998610109677 / 25000000000000 : ℚ)⟩ (((m00 * (tau1 * (tau2⁻¹))) + (m01 * (zfac * da2))) * ht0) := Iv.mem_mul_pn h_a6 hi_ht0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m12 : Iv.mem ⟨(-162584865291 / 100000000000000 : ℚ), (-406412197 / 250000000000 : ℚ)⟩ (((m10 * (tau1 * (tau2⁻¹))) + (m11 * (zfac * da2))) * ht1) := Iv.mem_mul_pn h_a9 hi_ht1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a13 : Iv.mem ⟨(-12157050890313 / 100000000000000 : ℚ), (-3039251329377 / 25000000000000 : ℚ)⟩ ((((m00 * (tau1 * (tau2⁻¹))) + (m01 * (zfac * da2))) * ht0) + (((m10 * (tau1 * (tau2⁻¹))) + (m11 * (zfac * da2))) * ht1)) := Iv.mem_add_b h_m11 h_m12 (by norm_num) (by norm_num)
  have h_s14 : Iv.mem ⟨(24883902279167 / 50000000000000 : ℚ), (24883927439183 / 50000000000000 : ℚ)⟩ ((lam2 * da2) - ((((m00 * (tau1 * (tau2⁻¹))) + (m01 * (zfac * da2))) * ht0) + (((m10 * (tau1 * (tau2⁻¹))) + (m11 * (zfac * da2))) * ht1))) := Iv.mem_sub_b h_m10 h_a13 (by norm_num) (by norm_num)
  have h_m15 : Iv.mem ⟨(7389152611133 / 20000000000000 : ℚ), (1154556953081 / 3125000000000 : ℚ)⟩ (h1 * ((lam2 * da2) - ((((m00 * (tau1 * (tau2⁻¹))) + (m01 * (zfac * da2))) * ht0) + (((m10 * (tau1 * (tau2⁻¹))) + (m11 * (zfac * da2))) * ht1)))) := Iv.mem_mul_pp hi_h1 h_s14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m16 : Iv.mem ⟨(20007827000799 / 25000000000000 : ℚ), (40015654001601 / 50000000000000 : ℚ)⟩ ((3 : ℝ) * aE1) := Iv.mem_mul_pp h_c1 hi_aE1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m17 : Iv.mem ⟨(2956817742521 / 10000000000000 : ℚ), (5913644999633 / 20000000000000 : ℚ)⟩ (((3 : ℝ) * aE1) * (h1 * ((lam2 * da2) - ((((m00 * (tau1 * (tau2⁻¹))) + (m01 * (zfac * da2))) * ht0) + (((m10 * (tau1 * (tau2⁻¹))) + (m11 * (zfac * da2))) * ht1))))) := Iv.mem_mul_pp h_m16 h_m15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s18 : Iv.mem ⟨(-45399633 / 20000000000000 : ℚ), (-17942521 / 10000000000000 : ℚ)⟩ (a1 - (((3 : ℝ) * aE1) * (h1 * ((lam2 * da2) - ((((m00 * (tau1 * (tau2⁻¹))) + (m01 * (zfac * da2))) * ht0) + (((m10 * (tau1 * (tau2⁻¹))) + (m11 * (zfac * da2))) * ht1)))))) := Iv.mem_sub_b hi_a1 h_m17 (by norm_num) (by norm_num)
  exact h_s18

set_option maxHeartbeats 800000 in
private lemma s2_left_r1_neg (a2 a3 : ℝ)
    (ha2 : Iv.mem ⟨(10505978116023 / 20000000000000 : ℚ), (10505978120023 / 20000000000000 : ℚ)⟩ a2)
    (ha3 : Iv.mem ⟨(1417658079131 / 5000000000000 : ℚ), (1417658079231 / 5000000000000 : ℚ)⟩ a3) :
    r1Raw fn23Params (14783999 / 50000000 : ℚ) a2 a3 < 0 := by
  have ha1 : Iv.mem ⟨(14783999 / 50000000 : ℚ), (14783999 / 50000000 : ℚ)⟩ ((14783999 / 50000000 : ℚ) : ℝ) := Iv.mem_pt _
  have ⟨hda2, htau1, htau2, haE1, _, _, _, _, _, _, hlam2, hm00, hm01, hm10, hm11, hzfac, _, _, hh1, hht0, hht1⟩ :=
    s2l_chain _ a2 a3 ha1 ha2 ha3
  have hr1 := s2l_s10 ((14783999 / 50000000 : ℚ) : ℝ) (da2D fn23Params ((14783999 / 50000000 : ℚ) : ℝ) a2) (tau1D fn23Params ((14783999 / 50000000 : ℚ) : ℝ)) (tau2D fn23Params ((14783999 / 50000000 : ℚ) : ℝ) a2) (zfacD fn23Params ((14783999 / 50000000 : ℚ) : ℝ) a2) (lam2Raw fn23Params ((14783999 / 50000000 : ℚ) : ℝ) a2 a3) (aE1Raw fn23Params ((14783999 / 50000000 : ℚ) : ℝ)) (h1D fn23Params ((14783999 / 50000000 : ℚ) : ℝ) a2 a3) (m00D fn23Params ((14783999 / 50000000 : ℚ) : ℝ) a2 a3) (m01D fn23Params ((14783999 / 50000000 : ℚ) : ℝ) a2 a3) (m10D fn23Params ((14783999 / 50000000 : ℚ) : ℝ) a2 a3) (m11D fn23Params ((14783999 / 50000000 : ℚ) : ℝ) a2 a3) (ht0D fn23Params ((14783999 / 50000000 : ℚ) : ℝ) a2 a3) (ht1D fn23Params ((14783999 / 50000000 : ℚ) : ℝ) a2 a3) ha1 hda2 htau1 htau2 hzfac hlam2 haE1 hh1 hm00 hm01 hm10 hm11 hht0 hht1
  unfold r1Raw w0D qb00D qb10D g00D g10D
  rw [show fn23Params.γ = (3 : ℝ) by rfl]
  exact lt_of_le_of_lt hr1.2 (by norm_num)

set_option maxHeartbeats 800000 in
private lemma s2r_s1 (a1 : ℝ) (a2 : ℝ) (a3 : ℝ)
    (hi_a1 : Iv.mem ⟨(14784199 / 50000000 : ℚ), (14784199 / 50000000 : ℚ)⟩ a1)
    (hi_a2 : Iv.mem ⟨(26264945946839 / 50000000000000 : ℚ), (26264945956839 / 50000000000000 : ℚ)⟩ a2)
    (hi_a3 : Iv.mem ⟨(28353158789449 / 100000000000000 : ℚ), (28353158791449 / 100000000000000 : ℚ)⟩ a3) :
    Iv.mem ⟨(12959166846839 / 50000000000000 : ℚ), (12959166856839 / 50000000000000 : ℚ)⟩ (a2 - ((9 / 10 : ℝ) * a1)) ∧
    Iv.mem ⟨(-9461871966431 / 50000000000000 : ℚ), (-18923743912861 / 100000000000000 : ℚ)⟩ (a3 - ((9 / 10 : ℝ) * a2)) ∧
    Iv.mem ⟨(858931350179 / 3125000000000 : ℚ), (2748580320573 / 10000000000000 : ℚ)⟩ ((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) ∧
    Iv.mem ⟨(2557562727179 / 6250000000000 : ℚ), (20460501827801 / 50000000000000 : ℚ)⟩ (((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) ∧
    Iv.mem ⟨(24041582654227 / 50000000000000 : ℚ), (24041582672167 / 50000000000000 : ℚ)⟩ ((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * a2)) ^ 2))) ∧
    Iv.mem ⟨(1171431350179 / 3125000000000 : ℚ), (3748580320573 / 10000000000000 : ℚ)⟩ (((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + (1 / 10 : ℝ)) ∧
    Iv.mem ⟨(3182562727179 / 6250000000000 : ℚ), (25460501827801 / 50000000000000 : ℚ)⟩ ((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + (1 / 10 : ℝ)) ∧
    Iv.mem ⟨(29041582654227 / 50000000000000 : ℚ), (29041582672167 / 50000000000000 : ℚ)⟩ (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ)) ∧
    Iv.mem ⟨(1161663306169 / 20000000000000 : ℚ), (2904158267217 / 50000000000000 : ℚ)⟩ ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) := by
  have h_c1 : Iv.mem ⟨(1 / 10 : ℚ), (1 / 10 : ℚ)⟩ (1 / 10 : ℝ) := Iv.mem_pt_r (1 / 10 : ℚ) (1 / 10 : ℝ) (by push_cast; norm_num)
  have h_c2 : Iv.mem ⟨(2 : ℚ), (2 : ℚ)⟩ (2 : ℝ) := Iv.mem_pt_r (2 : ℚ) (2 : ℝ) (by push_cast; norm_num)
  have h_c3 : Iv.mem ⟨(10 : ℚ), (10 : ℚ)⟩ (10 : ℝ) := Iv.mem_pt_r (10 : ℚ) (10 : ℝ) (by push_cast; norm_num)
  have h_c4 : Iv.mem ⟨(9 / 10 : ℚ), (9 / 10 : ℚ)⟩ (9 / 10 : ℝ) := Iv.mem_pt_r (9 / 10 : ℚ) (9 / 10 : ℝ) (by push_cast; norm_num)
  have h_m1 : Iv.mem ⟨(133057791 / 500000000 : ℚ), (133057791 / 500000000 : ℚ)⟩ ((9 / 10 : ℝ) * a1) := Iv.mem_mul_pp h_c4 hi_a1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s2 : Iv.mem ⟨(12959166846839 / 50000000000000 : ℚ), (12959166856839 / 50000000000000 : ℚ)⟩ (a2 - ((9 / 10 : ℝ) * a1)) := Iv.mem_sub_b hi_a2 h_m1 (by norm_num) (by norm_num)
  have h_m3 : Iv.mem ⟨(4727690270431 / 10000000000000 : ℚ), (47276902722311 / 100000000000000 : ℚ)⟩ ((9 / 10 : ℝ) * a2) := Iv.mem_mul_pp h_c4 hi_a2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s4 : Iv.mem ⟨(-9461871966431 / 50000000000000 : ℚ), (-18923743912861 / 100000000000000 : ℚ)⟩ (a3 - ((9 / 10 : ℝ) * a2)) := Iv.mem_sub_b hi_a3 h_m3 (by norm_num) (by norm_num)
  have h_q5 : Iv.mem ⟨(546431350179 / 6250000000000 : ℚ), (1748580320573 / 20000000000000 : ℚ)⟩ (a1 ^ 2) := Iv.mem_sq_nn hi_a1 (by norm_num) (by norm_num) (by norm_num)
  have h_m6 : Iv.mem ⟨(546431350179 / 3125000000000 : ℚ), (1748580320573 / 10000000000000 : ℚ)⟩ ((2 : ℝ) * (a1 ^ 2)) := Iv.mem_mul_pp h_c2 h_q5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a7 : Iv.mem ⟨(858931350179 / 3125000000000 : ℚ), (2748580320573 / 10000000000000 : ℚ)⟩ ((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) := Iv.mem_add_b h_c1 h_m6 (by norm_num) (by norm_num)
  have h_q8 : Iv.mem ⟨(839700026821 / 12500000000000 : ℚ), (839700028117 / 12500000000000 : ℚ)⟩ ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2) := Iv.mem_sq_nn h_s2 (by norm_num) (by norm_num) (by norm_num)
  have h_m9 : Iv.mem ⟨(839700026821 / 6250000000000 : ℚ), (839700028117 / 6250000000000 : ℚ)⟩ ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2)) := Iv.mem_mul_pp h_c2 h_q8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a10 : Iv.mem ⟨(2557562727179 / 6250000000000 : ℚ), (20460501827801 / 50000000000000 : ℚ)⟩ (((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) := Iv.mem_add_b h_a7 h_m9 (by norm_num) (by norm_num)
  have h_q11 : Iv.mem ⟨(716216167359 / 20000000000000 : ℚ), (1790540422183 / 50000000000000 : ℚ)⟩ ((a3 - ((9 / 10 : ℝ) * a2)) ^ 2) := Iv.mem_sq_np h_s4 (by norm_num) (by norm_num) (by norm_num)
  have h_m12 : Iv.mem ⟨(716216167359 / 10000000000000 : ℚ), (1790540422183 / 25000000000000 : ℚ)⟩ ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * a2)) ^ 2)) := Iv.mem_mul_pp h_c2 h_q11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a13 : Iv.mem ⟨(24041582654227 / 50000000000000 : ℚ), (24041582672167 / 50000000000000 : ℚ)⟩ ((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * a2)) ^ 2))) := Iv.mem_add_b h_a10 h_m12 (by norm_num) (by norm_num)
  have h_a14 : Iv.mem ⟨(1171431350179 / 3125000000000 : ℚ), (3748580320573 / 10000000000000 : ℚ)⟩ (((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + (1 / 10 : ℝ)) := Iv.mem_add_b h_a7 h_c1 (by norm_num) (by norm_num)
  have h_a15 : Iv.mem ⟨(3182562727179 / 6250000000000 : ℚ), (25460501827801 / 50000000000000 : ℚ)⟩ ((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + (1 / 10 : ℝ)) := Iv.mem_add_b h_a10 h_c1 (by norm_num) (by norm_num)
  have h_a16 : Iv.mem ⟨(29041582654227 / 50000000000000 : ℚ), (29041582672167 / 50000000000000 : ℚ)⟩ (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ)) := Iv.mem_add_b h_a13 h_c1 (by norm_num) (by norm_num)
  have h_i17 : Iv.mem ⟨(1 / 10 : ℚ), (1 / 10 : ℚ)⟩ ((10 : ℝ)⁻¹) := Iv.mem_inv_pos_b h_c3 (by norm_num) (by norm_num) (by norm_num)
  have h_m18 : Iv.mem ⟨(1161663306169 / 20000000000000 : ℚ), (2904158267217 / 50000000000000 : ℚ)⟩ ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) := Iv.mem_mul_pp h_a16 h_i17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h_s2, h_s4, h_a7, h_a10, h_a13, h_a14, h_a15, h_a16, h_m18⟩

set_option maxHeartbeats 800000 in
private lemma s2r_s2 (a3 : ℝ) (da3 : ℝ) (tau3 : ℝ) (ti1 : ℝ) (ti3 : ℝ) (kap : ℝ)
    (hi_a3 : Iv.mem ⟨(28353158789449 / 100000000000000 : ℚ), (28353158791449 / 100000000000000 : ℚ)⟩ a3)
    (hi_da3 : Iv.mem ⟨(-9461871966431 / 50000000000000 : ℚ), (-18923743912861 / 100000000000000 : ℚ)⟩ da3)
    (hi_tau3 : Iv.mem ⟨(24041582654227 / 50000000000000 : ℚ), (24041582672167 / 50000000000000 : ℚ)⟩ tau3)
    (hi_ti1 : Iv.mem ⟨(1171431350179 / 3125000000000 : ℚ), (3748580320573 / 10000000000000 : ℚ)⟩ ti1)
    (hi_ti3 : Iv.mem ⟨(29041582654227 / 50000000000000 : ℚ), (29041582672167 / 50000000000000 : ℚ)⟩ ti3)
    (hi_kap : Iv.mem ⟨(1161663306169 / 20000000000000 : ℚ), (2904158267217 / 50000000000000 : ℚ)⟩ kap) :
    Iv.mem ⟨(26676765988227 / 100000000000000 : ℚ), (26676765988229 / 100000000000000 : ℚ)⟩ ((1 / 10 : ℝ) * (ti1⁻¹)) ∧
    Iv.mem ⟨(8608346274447 / 50000000000000 : ℚ), (1721669255953 / 10000000000000 : ℚ)⟩ ((1 / 10 : ℝ) * (ti3⁻¹)) ∧
    Iv.mem ⟨(60722308493141 / 100000000000000 : ℚ), (30361154267469 / 50000000000000 : ℚ)⟩ (((1 / 10 : ℝ) * (ti3⁻¹)) * (a3⁻¹)) ∧
    Iv.mem ⟨(-887709557741 / 20000000000000 : ℚ), (-2219273810517 / 50000000000000 : ℚ)⟩ ((((1 / 10 : ℝ) * (ti3⁻¹)) * (a3⁻¹)) + (((((1 : ℝ) - ((1 / 10 : ℝ) * (ti3⁻¹))) * da3) * (2 : ℝ)) * (tau3⁻¹))) ∧
    Iv.mem ⟨(36433385096553 / 20000000000000 : ℚ), (91083462800739 / 50000000000000 : ℚ)⟩ (((1 : ℝ) + kap) * (ti3⁻¹)) ∧
    Iv.mem ⟨(-60722308652437 / 100000000000000 : ℚ), (-30361154187821 / 50000000000000 : ℚ)⟩ ((((2 : ℝ) * da3) * (ti3⁻¹)) - ((((1 / 10 : ℝ) * (ti3⁻¹)) * (a3⁻¹)) + (((((1 : ℝ) - ((1 / 10 : ℝ) * (ti3⁻¹))) * da3) * (2 : ℝ)) * (tau3⁻¹)))) ∧
    Iv.mem ⟨(1436366766873 / 12500000000000 : ℚ), (1149093419951 / 10000000000000 : ℚ)⟩ (((((2 : ℝ) * da3) * (ti3⁻¹)) - ((((1 / 10 : ℝ) * (ti3⁻¹)) * (a3⁻¹)) + (((((1 : ℝ) - ((1 / 10 : ℝ) * (ti3⁻¹))) * da3) * (2 : ℝ)) * (tau3⁻¹)))) * da3) := by
  have h_c1 : Iv.mem ⟨(1 / 10 : ℚ), (1 / 10 : ℚ)⟩ (1 / 10 : ℝ) := Iv.mem_pt_r (1 / 10 : ℚ) (1 / 10 : ℝ) (by push_cast; norm_num)
  have h_c2 : Iv.mem ⟨(2 : ℚ), (2 : ℚ)⟩ (2 : ℝ) := Iv.mem_pt_r (2 : ℚ) (2 : ℝ) (by push_cast; norm_num)
  have h_c3 : Iv.mem ⟨(1 : ℚ), (1 : ℚ)⟩ (1 : ℝ) := Iv.mem_pt_r (1 : ℚ) (1 : ℝ) (by push_cast; norm_num)
  have h_i1 : Iv.mem ⟨(266767659882273 / 100000000000000 : ℚ), (16672978742643 / 6250000000000 : ℚ)⟩ (ti1⁻¹) := Iv.mem_inv_pos_b hi_ti1 (by norm_num) (by norm_num) (by norm_num)
  have h_m2 : Iv.mem ⟨(26676765988227 / 100000000000000 : ℚ), (26676765988229 / 100000000000000 : ℚ)⟩ ((1 / 10 : ℝ) * (ti1⁻¹)) := Iv.mem_mul_pp h_c1 h_i1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i3 : Iv.mem ⟨(10760432843059 / 6250000000000 : ℚ), (172166925595299 / 100000000000000 : ℚ)⟩ (ti3⁻¹) := Iv.mem_inv_pos_b hi_ti3 (by norm_num) (by norm_num) (by norm_num)
  have h_m4 : Iv.mem ⟨(8608346274447 / 50000000000000 : ℚ), (1721669255953 / 10000000000000 : ℚ)⟩ ((1 / 10 : ℝ) * (ti3⁻¹)) := Iv.mem_mul_pp h_c1 h_i3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i5 : Iv.mem ⟨(35269438842969 / 10000000000000 : ℚ), (352694388454569 / 100000000000000 : ℚ)⟩ (a3⁻¹) := Iv.mem_inv_pos_b hi_a3 (by norm_num) (by norm_num) (by norm_num)
  have h_m6 : Iv.mem ⟨(60722308493141 / 100000000000000 : ℚ), (30361154267469 / 50000000000000 : ℚ)⟩ (((1 / 10 : ℝ) * (ti3⁻¹)) * (a3⁻¹)) := Iv.mem_mul_pp h_m4 h_i5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s7 : Iv.mem ⟨(8278330744047 / 10000000000000 : ℚ), (41391653725553 / 50000000000000 : ℚ)⟩ ((1 : ℝ) - ((1 / 10 : ℝ) * (ti3⁻¹))) := Iv.mem_sub_b h_c3 h_m4 (by norm_num) (by norm_num)
  have h_m8 : Iv.mem ⟨(-7832850560601 / 50000000000000 : ℚ), (-1566570110263 / 10000000000000 : ℚ)⟩ (((1 : ℝ) - ((1 / 10 : ℝ) * (ti3⁻¹))) * da3) := Iv.mem_mul_pn h_s7 hi_da3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m9 : Iv.mem ⟨(-7832850560601 / 25000000000000 : ℚ), (-1566570110263 / 5000000000000 : ℚ)⟩ ((((1 : ℝ) - ((1 / 10 : ℝ) * (ti3⁻¹))) * da3) * (2 : ℝ)) := Iv.mem_mul_np h_m8 h_c2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i10 : Iv.mem ⟨(8318919878413 / 4000000000000 : ℚ), (207972997115517 / 100000000000000 : ℚ)⟩ (tau3⁻¹) := Iv.mem_inv_pos_b hi_tau3 (by norm_num) (by norm_num) (by norm_num)
  have h_m11 : Iv.mem ⟨(-32580428140923 / 50000000000000 : ℚ), (-16290214038993 / 25000000000000 : ℚ)⟩ (((((1 : ℝ) - ((1 / 10 : ℝ) * (ti3⁻¹))) * da3) * (2 : ℝ)) * (tau3⁻¹)) := Iv.mem_mul_np h_m9 h_i10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a12 : Iv.mem ⟨(-887709557741 / 20000000000000 : ℚ), (-2219273810517 / 50000000000000 : ℚ)⟩ ((((1 / 10 : ℝ) * (ti3⁻¹)) * (a3⁻¹)) + (((((1 : ℝ) - ((1 / 10 : ℝ) * (ti3⁻¹))) * da3) * (2 : ℝ)) * (tau3⁻¹))) := Iv.mem_add_b h_m6 h_m11 (by norm_num) (by norm_num)
  have h_a13 : Iv.mem ⟨(21161663306169 / 20000000000000 : ℚ), (52904158267217 / 50000000000000 : ℚ)⟩ ((1 : ℝ) + kap) := Iv.mem_add_b h_c3 hi_kap (by norm_num) (by norm_num)
  have h_i14 : Iv.mem ⟨(10760432843059 / 6250000000000 : ℚ), (172166925595299 / 100000000000000 : ℚ)⟩ (ti3⁻¹) := Iv.mem_inv_pos_b hi_ti3 (by norm_num) (by norm_num) (by norm_num)
  have h_m15 : Iv.mem ⟨(36433385096553 / 20000000000000 : ℚ), (91083462800739 / 50000000000000 : ℚ)⟩ (((1 : ℝ) + kap) * (ti3⁻¹)) := Iv.mem_mul_pp h_a13 h_i14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m16 : Iv.mem ⟨(-9461871966431 / 25000000000000 : ℚ), (-18923743912861 / 50000000000000 : ℚ)⟩ ((2 : ℝ) * da3) := Iv.mem_mul_pn h_c2 hi_da3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i17 : Iv.mem ⟨(10760432843059 / 6250000000000 : ℚ), (172166925595299 / 100000000000000 : ℚ)⟩ (ti3⁻¹) := Iv.mem_inv_pos_b hi_ti3 (by norm_num) (by norm_num) (by norm_num)
  have h_m18 : Iv.mem ⟨(-65160856273471 / 100000000000000 : ℚ), (-65160856164347 / 100000000000000 : ℚ)⟩ (((2 : ℝ) * da3) * (ti3⁻¹)) := Iv.mem_mul_np h_m16 h_i17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s19 : Iv.mem ⟨(-60722308652437 / 100000000000000 : ℚ), (-30361154187821 / 50000000000000 : ℚ)⟩ ((((2 : ℝ) * da3) * (ti3⁻¹)) - ((((1 / 10 : ℝ) * (ti3⁻¹)) * (a3⁻¹)) + (((((1 : ℝ) - ((1 / 10 : ℝ) * (ti3⁻¹))) * da3) * (2 : ℝ)) * (tau3⁻¹)))) := Iv.mem_sub_b h_m18 h_a12 (by norm_num) (by norm_num)
  have h_m20 : Iv.mem ⟨(1436366766873 / 12500000000000 : ℚ), (1149093419951 / 10000000000000 : ℚ)⟩ (((((2 : ℝ) * da3) * (ti3⁻¹)) - ((((1 / 10 : ℝ) * (ti3⁻¹)) * (a3⁻¹)) + (((((1 : ℝ) - ((1 / 10 : ℝ) * (ti3⁻¹))) * da3) * (2 : ℝ)) * (tau3⁻¹)))) * da3) := Iv.mem_mul_nn h_s19 hi_da3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h_m2, h_m4, h_m6, h_a12, h_m15, h_s19, h_m20⟩

set_option maxHeartbeats 800000 in
private lemma s2r_s3 (da3 : ℝ) (ti2 : ℝ) (lam3 : ℝ) (V3 : ℝ) (cu : ℝ) (cv : ℝ)
    (hi_da3 : Iv.mem ⟨(-9461871966431 / 50000000000000 : ℚ), (-18923743912861 / 100000000000000 : ℚ)⟩ da3)
    (hi_ti2 : Iv.mem ⟨(3182562727179 / 6250000000000 : ℚ), (25460501827801 / 50000000000000 : ℚ)⟩ ti2)
    (hi_lam3 : Iv.mem ⟨(-887709557741 / 20000000000000 : ℚ), (-2219273810517 / 50000000000000 : ℚ)⟩ lam3)
    (hi_V3 : Iv.mem ⟨(36433385096553 / 20000000000000 : ℚ), (91083462800739 / 50000000000000 : ℚ)⟩ V3)
    (hi_cu : Iv.mem ⟨(-60722308652437 / 100000000000000 : ℚ), (-30361154187821 / 50000000000000 : ℚ)⟩ cu)
    (hi_cv : Iv.mem ⟨(1436366766873 / 12500000000000 : ℚ), (1149093419951 / 10000000000000 : ℚ)⟩ cv) :
    Iv.mem ⟨(204679627079 / 100000000000000 : ℚ), (102339823389 / 50000000000000 : ℚ)⟩ (((V3 + (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹)))) * ((lam3 ^ 2) * (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹)))) - ((lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹)))) ^ 2)) ∧
    Iv.mem ⟨(27447351130341 / 50000000000000 : ℚ), (54894711709453 / 100000000000000 : ℚ)⟩ (((lam3 ^ 2) * (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹))) * ((((V3 + (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹)))) * ((lam3 ^ 2) * (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹)))) - ((lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹)))) ^ 2))⁻¹)) ∧
    Iv.mem ⟨(-750996448941503 / 100000000000000 : ℚ), (-750996344636167 / 100000000000000 : ℚ)⟩ ((-(lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹))))) * ((((V3 + (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹)))) * ((lam3 ^ 2) * (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹)))) - ((lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹)))) ^ 2))⁻¹)) ∧
    Iv.mem ⟨(496375651459243 / 500000000000 : ℚ), (99275140001256521 / 100000000000000 : ℚ)⟩ ((V3 + (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹)))) * ((((V3 + (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹)))) * ((lam3 ^ 2) * (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹)))) - ((lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹)))) ^ 2))⁻¹)) := by
  have h_c1 : Iv.mem ⟨(2 : ℚ), (2 : ℚ)⟩ (2 : ℝ) := Iv.mem_pt_r (2 : ℚ) (2 : ℝ) (by push_cast; norm_num)
  have h_q1 : Iv.mem ⟨(264083134589 / 20000000000000 : ℚ), (52816627511 / 4000000000000 : ℚ)⟩ (cv ^ 2) := Iv.mem_sq_nn hi_cv (by norm_num) (by norm_num) (by norm_num)
  have h_i2 : Iv.mem ⟨(49095654455447 / 25000000000000 : ℚ), (24547827237721 / 12500000000000 : ℚ)⟩ (ti2⁻¹) := Iv.mem_inv_pos_b hi_ti2 (by norm_num) (by norm_num) (by norm_num)
  have h_m3 : Iv.mem ⟨(1296533432329 / 50000000000000 : ℚ), (2593066894839 / 100000000000000 : ℚ)⟩ ((cv ^ 2) * (ti2⁻¹)) := Iv.mem_mul_pp h_q1 h_i2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_q4 : Iv.mem ⟨(7374397468933 / 20000000000000 : ℚ), (36871987680819 / 100000000000000 : ℚ)⟩ (cu ^ 2) := Iv.mem_sq_np hi_cu (by norm_num) (by norm_num) (by norm_num)
  have h_i5 : Iv.mem ⟨(1 / 2 : ℚ), (1 / 2 : ℚ)⟩ ((2 : ℝ)⁻¹) := Iv.mem_inv_pos_b h_c1 (by norm_num) (by norm_num) (by norm_num)
  have h_m6 : Iv.mem ⟨(4608998418083 / 25000000000000 : ℚ), (1843599384041 / 10000000000000 : ℚ)⟩ ((cu ^ 2) * ((2 : ℝ)⁻¹)) := Iv.mem_mul_pp h_q4 h_i5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a7 : Iv.mem ⟨(2102906053699 / 10000000000000 : ℚ), (21029060735249 / 100000000000000 : ℚ)⟩ (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹))) := Iv.mem_add_b h_m3 h_m6 (by norm_num) (by norm_num)
  have h_q8 : Iv.mem ⟨(197007049841 / 100000000000000 : ℚ), (197007064727 / 100000000000000 : ℚ)⟩ (lam3 ^ 2) := Iv.mem_sq_np hi_lam3 (by norm_num) (by norm_num) (by norm_num)
  have h_q9 : Iv.mem ⟨(716216167359 / 20000000000000 : ℚ), (1790540422183 / 50000000000000 : ℚ)⟩ (da3 ^ 2) := Iv.mem_sq_np hi_da3 (by norm_num) (by norm_num) (by norm_num)
  have h_i10 : Iv.mem ⟨(49095654455447 / 25000000000000 : ℚ), (24547827237721 / 12500000000000 : ℚ)⟩ (ti2⁻¹) := Iv.mem_inv_pos_b hi_ti2 (by norm_num) (by norm_num) (by norm_num)
  have h_m11 : Iv.mem ⟨(1758155073403 / 25000000000000 : ℚ), (1406524062269 / 20000000000000 : ℚ)⟩ ((da3 ^ 2) * (ti2⁻¹)) := Iv.mem_mul_pp h_q9 h_i10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i12 : Iv.mem ⟨(1 / 2 : ℚ), (1 / 2 : ℚ)⟩ ((2 : ℝ)⁻¹) := Iv.mem_inv_pos_b h_c1 (by norm_num) (by norm_num) (by norm_num)
  have h_a13 : Iv.mem ⟨(14258155073403 / 25000000000000 : ℚ), (11406524062269 / 20000000000000 : ℚ)⟩ (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹)) := Iv.mem_add_b h_m11 h_i12 (by norm_num) (by norm_num)
  have h_m14 : Iv.mem ⟨(112358282687 / 100000000000000 : ℚ), (112358291213 / 100000000000000 : ℚ)⟩ ((lam3 ^ 2) * (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹))) := Iv.mem_mul_pp h_q8 h_a13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m15 : Iv.mem ⟨(-2174514963409 / 100000000000000 : ℚ), (-2174514948899 / 100000000000000 : ℚ)⟩ (da3 * cv) := Iv.mem_mul_np hi_da3 hi_cv (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i16 : Iv.mem ⟨(49095654455447 / 25000000000000 : ℚ), (24547827237721 / 12500000000000 : ℚ)⟩ (ti2⁻¹) := Iv.mem_inv_pos_b hi_ti2 (by norm_num) (by norm_num) (by norm_num)
  have h_m17 : Iv.mem ⟨(-4270369411809 / 100000000000000 : ℚ), (-4270369381573 / 100000000000000 : ℚ)⟩ ((da3 * cv) * (ti2⁻¹)) := Iv.mem_mul_np h_m15 h_i16 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i18 : Iv.mem ⟨(1 / 2 : ℚ), (1 / 2 : ℚ)⟩ ((2 : ℝ)⁻¹) := Iv.mem_inv_pos_b h_c1 (by norm_num) (by norm_num) (by norm_num)
  have h_m19 : Iv.mem ⟨(-30361154326219 / 100000000000000 : ℚ), (-30361154187821 / 100000000000000 : ℚ)⟩ (cu * ((2 : ℝ)⁻¹)) := Iv.mem_mul_np hi_cu h_i18 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a20 : Iv.mem ⟨(-8657880934507 / 25000000000000 : ℚ), (-17315761784697 / 50000000000000 : ℚ)⟩ (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹))) := Iv.mem_add_b h_m17 h_m19 (by norm_num) (by norm_num)
  have h_m21 : Iv.mem ⟨(1537136665517 / 100000000000000 : ℚ), (153713673107 / 10000000000000 : ℚ)⟩ (lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹)))) := Iv.mem_mul_nn hi_lam3 h_a20 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a22 : Iv.mem ⟨(40639197203951 / 20000000000000 : ℚ), (203195986336727 / 100000000000000 : ℚ)⟩ (V3 + (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹)))) := Iv.mem_add_b hi_V3 h_a7 (by norm_num) (by norm_num)
  have h_m23 : Iv.mem ⟨(11415376019 / 5000000000000 : ℚ), (114153769031 / 50000000000000 : ℚ)⟩ ((V3 + (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹)))) * ((lam3 ^ 2) * (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹)))) := Iv.mem_mul_pp h_a22 h_m14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_q24 : Iv.mem ⟨(5906972821 / 25000000000000 : ℚ), (23627893301 / 100000000000000 : ℚ)⟩ ((lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹)))) ^ 2) := Iv.mem_sq_nn h_m21 (by norm_num) (by norm_num) (by norm_num)
  have h_s25 : Iv.mem ⟨(204679627079 / 100000000000000 : ℚ), (102339823389 / 50000000000000 : ℚ)⟩ (((V3 + (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹)))) * ((lam3 ^ 2) * (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹)))) - ((lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹)))) ^ 2)) := Iv.mem_sub_b h_m23 h_q24 (by norm_num) (by norm_num)
  have h_i26 : Iv.mem ⟨(24428418158367787 / 50000000000000 : ℚ), (1954273640754741 / 4000000000000 : ℚ)⟩ ((((V3 + (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹)))) * ((lam3 ^ 2) * (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹)))) - ((lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹)))) ^ 2))⁻¹) := Iv.mem_inv_pos_b h_s25 (by norm_num) (by norm_num) (by norm_num)
  have h_m27 : Iv.mem ⟨(27447351130341 / 50000000000000 : ℚ), (54894711709453 / 100000000000000 : ℚ)⟩ (((lam3 ^ 2) * (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹))) * ((((V3 + (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹)))) * ((lam3 ^ 2) * (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹)))) - ((lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹)))) ^ 2))⁻¹)) := Iv.mem_mul_pp h_m14 h_i26 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_n28 : Iv.mem ⟨(-153713673107 / 10000000000000 : ℚ), (-1537136665517 / 100000000000000 : ℚ)⟩ (-(lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹))))) := Iv.mem_neg_b h_m21 (by norm_num) (by norm_num)
  have h_m29 : Iv.mem ⟨(-750996448941503 / 100000000000000 : ℚ), (-750996344636167 / 100000000000000 : ℚ)⟩ ((-(lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹))))) * ((((V3 + (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹)))) * ((lam3 ^ 2) * (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹)))) - ((lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹)))) ^ 2))⁻¹)) := Iv.mem_mul_np h_n28 h_i26 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m30 : Iv.mem ⟨(496375651459243 / 500000000000 : ℚ), (99275140001256521 / 100000000000000 : ℚ)⟩ ((V3 + (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹)))) * ((((V3 + (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹)))) * ((lam3 ^ 2) * (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹)))) - ((lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹)))) ^ 2))⁻¹)) := Iv.mem_mul_pp h_a22 h_i26 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h_s25, h_m27, h_m29, h_m30⟩

set_option maxHeartbeats 800000 in
private lemma s2r_s4 (a2 : ℝ) (da2 : ℝ) (tau2 : ℝ) (p3r : ℝ) (h201 : ℝ) (h211 : ℝ)
    (hi_a2 : Iv.mem ⟨(26264945946839 / 50000000000000 : ℚ), (26264945956839 / 50000000000000 : ℚ)⟩ a2)
    (hi_da2 : Iv.mem ⟨(12959166846839 / 50000000000000 : ℚ), (12959166856839 / 50000000000000 : ℚ)⟩ da2)
    (hi_tau2 : Iv.mem ⟨(2557562727179 / 6250000000000 : ℚ), (20460501827801 / 50000000000000 : ℚ)⟩ tau2)
    (hi_p3r : Iv.mem ⟨(60722308493141 / 100000000000000 : ℚ), (30361154267469 / 50000000000000 : ℚ)⟩ p3r)
    (hi_h201 : Iv.mem ⟨(-750996448941503 / 100000000000000 : ℚ), (-750996344636167 / 100000000000000 : ℚ)⟩ h201)
    (hi_h211 : Iv.mem ⟨(496375651459243 / 500000000000 : ℚ), (99275140001256521 / 100000000000000 : ℚ)⟩ h211) :
    Iv.mem ⟨(904450909323 / 3125000000000 : ℚ), (7235608699537 / 25000000000000 : ℚ)⟩ ((a2 * (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹))) * (h211⁻¹)) ∧
    Iv.mem ⟨(2203882630933 / 4000000000000 : ℚ), (5509707664491 / 10000000000000 : ℚ)⟩ (((a2 * (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹))) * (h211⁻¹)) * (a2⁻¹)) ∧
    Iv.mem ⟨(145109212193867 / 100000000000000 : ℚ), (145109230400769 / 100000000000000 : ℚ)⟩ ((((a2 * (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹))) * (h211⁻¹)) * (a2⁻¹)) + (((((1 : ℝ) - ((a2 * (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹))) * (h211⁻¹))) * da2) * (2 : ℝ)) * (tau2⁻¹))) := by
  have h_c1 : Iv.mem ⟨(9 / 10 : ℚ), (9 / 10 : ℚ)⟩ (9 / 10 : ℝ) := Iv.mem_pt_r (9 / 10 : ℚ) (9 / 10 : ℝ) (by push_cast; norm_num)
  have h_c2 : Iv.mem ⟨(3 : ℚ), (3 : ℚ)⟩ (3 : ℝ) := Iv.mem_pt_r (3 : ℚ) (3 : ℝ) (by push_cast; norm_num)
  have h_c3 : Iv.mem ⟨(2 : ℚ), (2 : ℚ)⟩ (2 : ℝ) := Iv.mem_pt_r (2 : ℚ) (2 : ℝ) (by push_cast; norm_num)
  have h_c4 : Iv.mem ⟨(1 : ℚ), (1 : ℚ)⟩ (1 : ℝ) := Iv.mem_pt_r (1 : ℚ) (1 : ℝ) (by push_cast; norm_num)
  have h_s1 : Iv.mem ⟨(100026126636484767 / 100000000000000 : ℚ), (12503267056274753 / 12500000000000 : ℚ)⟩ (h211 - h201) := Iv.mem_sub_b hi_h211 hi_h201 (by norm_num) (by norm_num)
  have h_m2 : Iv.mem ⟨(27325038821913 / 50000000000000 : ℚ), (10930015536289 / 20000000000000 : ℚ)⟩ ((9 / 10 : ℝ) * p3r) := Iv.mem_mul_pp h_c1 hi_p3r (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m3 : Iv.mem ⟨(10932871174190129 / 20000000000000 : ℚ), (54664361271781393 / 100000000000000 : ℚ)⟩ ((h211 - h201) * ((9 / 10 : ℝ) * p3r)) := Iv.mem_mul_pp h_s1 h_m2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i4 : Iv.mem ⟨(33333333333333 / 100000000000000 : ℚ), (16666666666667 / 50000000000000 : ℚ)⟩ ((3 : ℝ)⁻¹) := Iv.mem_inv_pos_b h_c2 (by norm_num) (by norm_num) (by norm_num)
  have h_a5 : Iv.mem ⟨(27348844602141989 / 50000000000000 : ℚ), (54697694605114727 / 100000000000000 : ℚ)⟩ (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹)) := Iv.mem_add_b h_m3 h_i4 (by norm_num) (by norm_num)
  have h_m6 : Iv.mem ⟨(5746527401470071 / 20000000000000 : ℚ), (28732639855340449 / 100000000000000 : ℚ)⟩ (a2 * (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹))) := Iv.mem_mul_pp hi_a2 h_a5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i7 : Iv.mem ⟨(50365076291 / 50000000000000 : ℚ), (20146032487 / 20000000000000 : ℚ)⟩ (h211⁻¹) := Iv.mem_inv_pos_b hi_h211 (by norm_num) (by norm_num) (by norm_num)
  have h_m8 : Iv.mem ⟨(904450909323 / 3125000000000 : ℚ), (7235608699537 / 25000000000000 : ℚ)⟩ ((a2 * (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹))) * (h211⁻¹)) := Iv.mem_mul_pp h_m6 h_i7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i9 : Iv.mem ⟨(190367800802501 / 100000000000000 : ℚ), (95183900437491 / 50000000000000 : ℚ)⟩ (a2⁻¹) := Iv.mem_inv_pos_b hi_a2 (by norm_num) (by norm_num) (by norm_num)
  have h_m10 : Iv.mem ⟨(2203882630933 / 4000000000000 : ℚ), (5509707664491 / 10000000000000 : ℚ)⟩ (((a2 * (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹))) * (h211⁻¹)) * (a2⁻¹)) := Iv.mem_mul_pp h_m8 h_i9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s11 : Iv.mem ⟨(17764391300463 / 25000000000000 : ℚ), (2220549090677 / 3125000000000 : ℚ)⟩ ((1 : ℝ) - ((a2 * (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹))) * (h211⁻¹))) := Iv.mem_sub_b h_c4 h_m8 (by norm_num) (by norm_num)
  have h_m12 : Iv.mem ⟨(9208468431809 / 50000000000000 : ℚ), (18416938355127 / 100000000000000 : ℚ)⟩ (((1 : ℝ) - ((a2 * (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹))) * (h211⁻¹))) * da2) := Iv.mem_mul_pp h_s11 hi_da2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m13 : Iv.mem ⟨(9208468431809 / 25000000000000 : ℚ), (18416938355127 / 50000000000000 : ℚ)⟩ ((((1 : ℝ) - ((a2 * (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹))) * (h211⁻¹))) * da2) * (2 : ℝ)) := Iv.mem_mul_pp h_m12 h_c3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i14 : Iv.mem ⟨(122186641414781 / 50000000000000 : ℚ), (244373282953407 / 100000000000000 : ℚ)⟩ (tau2⁻¹) := Iv.mem_inv_pos_b hi_tau2 (by norm_num) (by norm_num) (by norm_num)
  have h_m15 : Iv.mem ⟨(45006073210271 / 50000000000000 : ℚ), (90012153755859 / 100000000000000 : ℚ)⟩ (((((1 : ℝ) - ((a2 * (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹))) * (h211⁻¹))) * da2) * (2 : ℝ)) * (tau2⁻¹)) := Iv.mem_mul_pp h_m13 h_i14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a16 : Iv.mem ⟨(145109212193867 / 100000000000000 : ℚ), (145109230400769 / 100000000000000 : ℚ)⟩ ((((a2 * (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹))) * (h211⁻¹)) * (a2⁻¹)) + (((((1 : ℝ) - ((a2 * (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹))) * (h211⁻¹))) * da2) * (2 : ℝ)) * (tau2⁻¹))) := Iv.mem_add_b h_m10 h_m15 (by norm_num) (by norm_num)
  exact ⟨h_m8, h_m10, h_a16⟩

set_option maxHeartbeats 800000 in
private lemma s2r_s5 (a2 : ℝ) (da2 : ℝ) (da3 : ℝ) (tau2 : ℝ) (ti2 : ℝ) (lam3 : ℝ) (p3r : ℝ) (p2r : ℝ)
    (hi_a2 : Iv.mem ⟨(26264945946839 / 50000000000000 : ℚ), (26264945956839 / 50000000000000 : ℚ)⟩ a2)
    (hi_da2 : Iv.mem ⟨(12959166846839 / 50000000000000 : ℚ), (12959166856839 / 50000000000000 : ℚ)⟩ da2)
    (hi_da3 : Iv.mem ⟨(-9461871966431 / 50000000000000 : ℚ), (-18923743912861 / 100000000000000 : ℚ)⟩ da3)
    (hi_tau2 : Iv.mem ⟨(2557562727179 / 6250000000000 : ℚ), (20460501827801 / 50000000000000 : ℚ)⟩ tau2)
    (hi_ti2 : Iv.mem ⟨(3182562727179 / 6250000000000 : ℚ), (25460501827801 / 50000000000000 : ℚ)⟩ ti2)
    (hi_lam3 : Iv.mem ⟨(-887709557741 / 20000000000000 : ℚ), (-2219273810517 / 50000000000000 : ℚ)⟩ lam3)
    (hi_p3r : Iv.mem ⟨(60722308493141 / 100000000000000 : ℚ), (30361154267469 / 50000000000000 : ℚ)⟩ p3r)
    (hi_p2r : Iv.mem ⟨(2203882630933 / 4000000000000 : ℚ), (5509707664491 / 10000000000000 : ℚ)⟩ p2r) :
    Iv.mem ⟨(99160060582127 / 100000000000000 : ℚ), (49580030307373 / 50000000000000 : ℚ)⟩ ((1 : ℝ) - (lam3 * da3)) ∧
    Iv.mem ⟨(-10930015536289 / 20000000000000 : ℚ), (-27325038821913 / 50000000000000 : ℚ)⟩ (-((9 / 10 : ℝ) * p3r)) ∧
    Iv.mem ⟨(419969692627 / 50000000000000 : ℚ), (839939417873 / 100000000000000 : ℚ)⟩ (lam3 * da3) ∧
    Iv.mem ⟨(-111749750271 / 25000000000000 : ℚ), (-11174702297 / 2500000000000 : ℚ)⟩ (((9 / 10 : ℝ) * p3r) - p2r) ∧
    Iv.mem ⟨(-777398798719 / 3125000000000 : ℚ), (-24876761277047 / 100000000000000 : ℚ)⟩ ((((2 : ℝ) * da2) * (ti2⁻¹)) - (((2 : ℝ) * da2) * (tau2⁻¹))) ∧
    Iv.mem ⟨(-322382103901 / 5000000000000 : ℚ), (-1611910499991 / 25000000000000 : ℚ)⟩ (da2 * ((((2 : ℝ) * da2) * (ti2⁻¹)) - (((2 : ℝ) * da2) * (tau2⁻¹)))) ∧
    Iv.mem ⟨(836444432411 / 2500000000000 : ℚ), (261388885991 / 781250000000 : ℚ)⟩ ((1 : ℝ) - (((a2 * (2 : ℝ)) * da2) * (tau2⁻¹))) := by
  have h_c1 : Iv.mem ⟨(9 / 10 : ℚ), (9 / 10 : ℚ)⟩ (9 / 10 : ℝ) := Iv.mem_pt_r (9 / 10 : ℚ) (9 / 10 : ℝ) (by push_cast; norm_num)
  have h_c2 : Iv.mem ⟨(2 : ℚ), (2 : ℚ)⟩ (2 : ℝ) := Iv.mem_pt_r (2 : ℚ) (2 : ℝ) (by push_cast; norm_num)
  have h_c3 : Iv.mem ⟨(1 : ℚ), (1 : ℚ)⟩ (1 : ℝ) := Iv.mem_pt_r (1 : ℚ) (1 : ℝ) (by push_cast; norm_num)
  have h_m1 : Iv.mem ⟨(419969692627 / 50000000000000 : ℚ), (839939417873 / 100000000000000 : ℚ)⟩ (lam3 * da3) := Iv.mem_mul_nn hi_lam3 hi_da3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s2 : Iv.mem ⟨(99160060582127 / 100000000000000 : ℚ), (49580030307373 / 50000000000000 : ℚ)⟩ ((1 : ℝ) - (lam3 * da3)) := Iv.mem_sub_b h_c3 h_m1 (by norm_num) (by norm_num)
  have h_m3 : Iv.mem ⟨(27325038821913 / 50000000000000 : ℚ), (10930015536289 / 20000000000000 : ℚ)⟩ ((9 / 10 : ℝ) * p3r) := Iv.mem_mul_pp h_c1 hi_p3r (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_n4 : Iv.mem ⟨(-10930015536289 / 20000000000000 : ℚ), (-27325038821913 / 50000000000000 : ℚ)⟩ (-((9 / 10 : ℝ) * p3r)) := Iv.mem_neg_b h_m3 (by norm_num) (by norm_num)
  have h_m5 : Iv.mem ⟨(419969692627 / 50000000000000 : ℚ), (839939417873 / 100000000000000 : ℚ)⟩ (lam3 * da3) := Iv.mem_mul_nn hi_lam3 hi_da3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m6 : Iv.mem ⟨(27325038821913 / 50000000000000 : ℚ), (10930015536289 / 20000000000000 : ℚ)⟩ ((9 / 10 : ℝ) * p3r) := Iv.mem_mul_pp h_c1 hi_p3r (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s7 : Iv.mem ⟨(-111749750271 / 25000000000000 : ℚ), (-11174702297 / 2500000000000 : ℚ)⟩ (((9 / 10 : ℝ) * p3r) - p2r) := Iv.mem_sub_b h_m6 hi_p2r (by norm_num) (by norm_num)
  have h_m8 : Iv.mem ⟨(12959166846839 / 25000000000000 : ℚ), (12959166856839 / 25000000000000 : ℚ)⟩ ((2 : ℝ) * da2) := Iv.mem_mul_pp h_c2 hi_da2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i9 : Iv.mem ⟨(49095654455447 / 25000000000000 : ℚ), (24547827237721 / 12500000000000 : ℚ)⟩ (ti2⁻¹) := Iv.mem_inv_pos_b hi_ti2 (by norm_num) (by norm_num) (by norm_num)
  have h_m10 : Iv.mem ⟨(50899102203431 / 50000000000000 : ℚ), (162877127243 / 160000000000 : ℚ)⟩ (((2 : ℝ) * da2) * (ti2⁻¹)) := Iv.mem_mul_pp h_m8 h_i9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m11 : Iv.mem ⟨(12959166846839 / 25000000000000 : ℚ), (12959166856839 / 25000000000000 : ℚ)⟩ ((2 : ℝ) * da2) := Iv.mem_mul_pp h_c2 hi_da2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i12 : Iv.mem ⟨(122186641414781 / 50000000000000 : ℚ), (244373282953407 / 100000000000000 : ℚ)⟩ (tau2⁻¹) := Iv.mem_inv_pos_b hi_tau2 (by norm_num) (by norm_num) (by norm_num)
  have h_m13 : Iv.mem ⟨(63337482901961 / 50000000000000 : ℚ), (12667496596587 / 10000000000000 : ℚ)⟩ (((2 : ℝ) * da2) * (tau2⁻¹)) := Iv.mem_mul_pp h_m11 h_i12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s14 : Iv.mem ⟨(-777398798719 / 3125000000000 : ℚ), (-24876761277047 / 100000000000000 : ℚ)⟩ ((((2 : ℝ) * da2) * (ti2⁻¹)) - (((2 : ℝ) * da2) * (tau2⁻¹))) := Iv.mem_sub_b h_m10 h_m13 (by norm_num) (by norm_num)
  have h_m15 : Iv.mem ⟨(-322382103901 / 5000000000000 : ℚ), (-1611910499991 / 25000000000000 : ℚ)⟩ (da2 * ((((2 : ℝ) * da2) * (ti2⁻¹)) - (((2 : ℝ) * da2) * (tau2⁻¹)))) := Iv.mem_mul_pn hi_da2 h_s14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m16 : Iv.mem ⟨(26264945946839 / 25000000000000 : ℚ), (26264945956839 / 25000000000000 : ℚ)⟩ (a2 * (2 : ℝ)) := Iv.mem_mul_pp hi_a2 h_c2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m17 : Iv.mem ⟨(27229745339863 / 100000000000000 : ℚ), (27229745371243 / 100000000000000 : ℚ)⟩ ((a2 * (2 : ℝ)) * da2) := Iv.mem_mul_pp h_m16 hi_da2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i18 : Iv.mem ⟨(122186641414781 / 50000000000000 : ℚ), (244373282953407 / 100000000000000 : ℚ)⟩ (tau2⁻¹) := Iv.mem_inv_pos_b hi_tau2 (by norm_num) (by norm_num) (by norm_num)
  have h_m19 : Iv.mem ⟨(519861114009 / 781250000000 : ℚ), (1663555567589 / 2500000000000 : ℚ)⟩ (((a2 * (2 : ℝ)) * da2) * (tau2⁻¹)) := Iv.mem_mul_pp h_m17 h_i18 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s20 : Iv.mem ⟨(836444432411 / 2500000000000 : ℚ), (261388885991 / 781250000000 : ℚ)⟩ ((1 : ℝ) - (((a2 * (2 : ℝ)) * da2) * (tau2⁻¹))) := Iv.mem_sub_b h_c3 h_m19 (by norm_num) (by norm_num)
  exact ⟨h_s2, h_n4, h_m5, h_s7, h_s14, h_m15, h_s20⟩

set_option maxHeartbeats 800000 in
private lemma s2r_s6 (da2 : ℝ) (m00 : ℝ) (m01 : ℝ) (m10 : ℝ) (m11 : ℝ) (kud : ℝ) (kvd : ℝ) (zfac : ℝ)
    (hi_da2 : Iv.mem ⟨(12959166846839 / 50000000000000 : ℚ), (12959166856839 / 50000000000000 : ℚ)⟩ da2)
    (hi_m00 : Iv.mem ⟨(99160060582127 / 100000000000000 : ℚ), (49580030307373 / 50000000000000 : ℚ)⟩ m00)
    (hi_m01 : Iv.mem ⟨(-10930015536289 / 20000000000000 : ℚ), (-27325038821913 / 50000000000000 : ℚ)⟩ m01)
    (hi_m10 : Iv.mem ⟨(419969692627 / 50000000000000 : ℚ), (839939417873 / 100000000000000 : ℚ)⟩ m10)
    (hi_m11 : Iv.mem ⟨(-111749750271 / 25000000000000 : ℚ), (-11174702297 / 2500000000000 : ℚ)⟩ m11)
    (hi_kud : Iv.mem ⟨(-777398798719 / 3125000000000 : ℚ), (-24876761277047 / 100000000000000 : ℚ)⟩ kud)
    (hi_kvd : Iv.mem ⟨(-322382103901 / 5000000000000 : ℚ), (-1611910499991 / 25000000000000 : ℚ)⟩ kvd)
    (hi_zfac : Iv.mem ⟨(836444432411 / 2500000000000 : ℚ), (261388885991 / 781250000000 : ℚ)⟩ zfac) :
    Iv.mem ⟨(-11132575705501 / 100000000000000 : ℚ), (-2783143900859 / 25000000000000 : ℚ)⟩ ((m00 * kvd) + ((m01 * zfac) * da2)) ∧
    Iv.mem ⟨(-42952513184227 / 100000000000000 : ℚ), (-5369064102949 / 12500000000000 : ℚ)⟩ ((m00 * kud) + (m01 * zfac)) ∧
    Iv.mem ⟨(-92918692569 / 100000000000000 : ℚ), (-92917743637 / 100000000000000 : ℚ)⟩ ((m10 * kvd) + ((m11 * zfac) * da2)) ∧
    Iv.mem ⟨(-358505657019 / 100000000000000 : ℚ), (-358501996063 / 100000000000000 : ℚ)⟩ ((m10 * kud) + (m11 * zfac)) := by
  have h_m1 : Iv.mem ⟨(-6393485792787 / 100000000000000 : ℚ), (-3196742856641 / 50000000000000 : ℚ)⟩ (m00 * kvd) := Iv.mem_mul_pn hi_m00 hi_kvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m2 : Iv.mem ⟨(-571396916979 / 3125000000000 : ℚ), (-9142350635201 / 50000000000000 : ℚ)⟩ (m01 * zfac) := Iv.mem_mul_np hi_m01 hi_zfac (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m3 : Iv.mem ⟨(-2369544956357 / 50000000000000 : ℚ), (-2369544945077 / 50000000000000 : ℚ)⟩ ((m01 * zfac) * da2) := Iv.mem_mul_np h_m2 hi_da2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a4 : Iv.mem ⟨(-11132575705501 / 100000000000000 : ℚ), (-2783143900859 / 25000000000000 : ℚ)⟩ ((m00 * kvd) + ((m01 * zfac) * da2)) := Iv.mem_add_b h_m1 h_m3 (by norm_num) (by norm_num)
  have h_m5 : Iv.mem ⟨(-24667811840899 / 100000000000000 : ℚ), (-2466781155319 / 10000000000000 : ℚ)⟩ (m00 * kud) := Iv.mem_mul_pn hi_m00 hi_kud (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m6 : Iv.mem ⟨(-571396916979 / 3125000000000 : ℚ), (-9142350635201 / 50000000000000 : ℚ)⟩ (m01 * zfac) := Iv.mem_mul_np hi_m01 hi_zfac (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a7 : Iv.mem ⟨(-42952513184227 / 100000000000000 : ℚ), (-5369064102949 / 12500000000000 : ℚ)⟩ ((m00 * kud) + (m01 * zfac)) := Iv.mem_add_b h_m5 h_m6 (by norm_num) (by norm_num)
  have h_m8 : Iv.mem ⟨(-54156287337 / 100000000000000 : ℚ), (-54156284577 / 100000000000000 : ℚ)⟩ (m10 * kvd) := Iv.mem_mul_pn hi_m10 hi_kvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m9 : Iv.mem ⟨(-74777965397 / 50000000000000 : ℚ), (-74776140161 / 50000000000000 : ℚ)⟩ (m11 * zfac) := Iv.mem_mul_np hi_m11 hi_zfac (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m10 : Iv.mem ⟨(-2422650327 / 6250000000000 : ℚ), (-1938072953 / 5000000000000 : ℚ)⟩ ((m11 * zfac) * da2) := Iv.mem_mul_np h_m9 hi_da2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a11 : Iv.mem ⟨(-92918692569 / 100000000000000 : ℚ), (-92917743637 / 100000000000000 : ℚ)⟩ ((m10 * kvd) + ((m11 * zfac) * da2)) := Iv.mem_add_b h_m8 h_m10 (by norm_num) (by norm_num)
  have h_m12 : Iv.mem ⟨(-8357989049 / 4000000000000 : ℚ), (-208949715741 / 100000000000000 : ℚ)⟩ (m10 * kud) := Iv.mem_mul_pn hi_m10 hi_kud (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m13 : Iv.mem ⟨(-74777965397 / 50000000000000 : ℚ), (-74776140161 / 50000000000000 : ℚ)⟩ (m11 * zfac) := Iv.mem_mul_np hi_m11 hi_zfac (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a14 : Iv.mem ⟨(-358505657019 / 100000000000000 : ℚ), (-358501996063 / 100000000000000 : ℚ)⟩ ((m10 * kud) + (m11 * zfac)) := Iv.mem_add_b h_m12 h_m13 (by norm_num) (by norm_num)
  exact ⟨h_a4, h_a7, h_a11, h_a14⟩

set_option maxHeartbeats 800000 in
private lemma s2r_s7 (ti1 : ℝ) (h200 : ℝ) (h201 : ℝ) (h211 : ℝ) (c00 : ℝ) (c01 : ℝ) (c10 : ℝ) (c11 : ℝ)
    (hi_ti1 : Iv.mem ⟨(1171431350179 / 3125000000000 : ℚ), (3748580320573 / 10000000000000 : ℚ)⟩ ti1)
    (hi_h200 : Iv.mem ⟨(27447351130341 / 50000000000000 : ℚ), (54894711709453 / 100000000000000 : ℚ)⟩ h200)
    (hi_h201 : Iv.mem ⟨(-750996448941503 / 100000000000000 : ℚ), (-750996344636167 / 100000000000000 : ℚ)⟩ h201)
    (hi_h211 : Iv.mem ⟨(496375651459243 / 500000000000 : ℚ), (99275140001256521 / 100000000000000 : ℚ)⟩ h211)
    (hi_c00 : Iv.mem ⟨(-11132575705501 / 100000000000000 : ℚ), (-2783143900859 / 25000000000000 : ℚ)⟩ c00)
    (hi_c01 : Iv.mem ⟨(-42952513184227 / 100000000000000 : ℚ), (-5369064102949 / 12500000000000 : ℚ)⟩ c01)
    (hi_c10 : Iv.mem ⟨(-92918692569 / 100000000000000 : ℚ), (-92917743637 / 100000000000000 : ℚ)⟩ c10)
    (hi_c11 : Iv.mem ⟨(-358505657019 / 100000000000000 : ℚ), (-358501996063 / 100000000000000 : ℚ)⟩ c11) :
    Iv.mem ⟨(380964787503 / 1000000000000 : ℚ), (38096480660523 / 100000000000000 : ℚ)⟩ (ti1 + ((c00 * ((h200 * c00) + (h201 * c10))) + (c10 * ((h201 * c00) + (h211 * c10))))) ∧
    Iv.mem ⟨(1178076399339 / 50000000000000 : ℚ), (589040041517 / 25000000000000 : ℚ)⟩ ((c00 * ((h200 * c01) + (h201 * c11))) + (c10 * ((h201 * c01) + (h211 * c11)))) ∧
    Iv.mem ⟨(209090680082009 / 100000000000000 : ℚ), (6534084640637 / 3125000000000 : ℚ)⟩ ((2 : ℝ) + ((c01 * ((h200 * c01) + (h201 * c11))) + (c11 * ((h201 * c01) + (h211 * c11))))) ∧
    Iv.mem ⟨(39800335799509 / 50000000000000 : ℚ), (79600686766693 / 100000000000000 : ℚ)⟩ (((ti1 + ((c00 * ((h200 * c00) + (h201 * c10))) + (c10 * ((h201 * c00) + (h211 * c10))))) * ((2 : ℝ) + ((c01 * ((h200 * c01) + (h201 * c11))) + (c11 * ((h201 * c01) + (h211 * c11)))))) - (((c00 * ((h200 * c01) + (h201 * c11))) + (c10 * ((h201 * c01) + (h211 * c11)))) ^ 2)) := by
  have h_c1 : Iv.mem ⟨(2 : ℚ), (2 : ℚ)⟩ (2 : ℝ) := Iv.mem_pt_r (2 : ℚ) (2 : ℝ) (by push_cast; norm_num)
  have h_m1 : Iv.mem ⟨(-1527798834843 / 25000000000000 : ℚ), (-6111194231451 / 100000000000000 : ℚ)⟩ (h200 * c00) := Iv.mem_mul_pn hi_h200 hi_c00 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m2 : Iv.mem ⟨(87226107279 / 12500000000000 : ℚ), (697816081597 / 100000000000000 : ℚ)⟩ (h201 * c10) := Iv.mem_mul_nn hi_h201 hi_c10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a3 : Iv.mem ⟨(-270669324057 / 5000000000000 : ℚ), (-2706689074927 / 50000000000000 : ℚ)⟩ ((h200 * c00) + (h201 * c10)) := Iv.mem_add_b h_m1 h_m2 (by norm_num) (by norm_num)
  have h_m4 : Iv.mem ⟨(-23578658284447 / 100000000000000 : ℚ), (-2947331753499 / 12500000000000 : ℚ)⟩ (h200 * c01) := Iv.mem_mul_pn hi_h200 hi_c01 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m5 : Iv.mem ⟨(67308422147 / 2500000000000 : ℚ), (673091188367 / 25000000000000 : ℚ)⟩ (h201 * c11) := Iv.mem_mul_nn hi_h201 hi_c11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a6 : Iv.mem ⟨(-20886321398567 / 100000000000000 : ℚ), (-5221572318631 / 25000000000000 : ℚ)⟩ ((h200 * c01) + (h201 * c11)) := Iv.mem_add_b h_m4 h_m5 (by norm_num) (by norm_num)
  have h_m7 : Iv.mem ⟨(41802617922831 / 50000000000000 : ℚ), (83605248224037 / 100000000000000 : ℚ)⟩ (h201 * c00) := Iv.mem_mul_nn hi_h201 hi_c00 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m8 : Iv.mem ⟨(-23061290533803 / 25000000000000 : ℚ), (-92244211059877 / 100000000000000 : ℚ)⟩ (h211 * c10) := Iv.mem_mul_pn hi_h211 hi_c10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a9 : Iv.mem ⟨(-172798525791 / 2000000000000 : ℚ), (-13498379431 / 156250000000 : ℚ)⟩ ((h201 * c00) + (h211 * c10)) := Iv.mem_add_b h_m7 h_m8 (by norm_num) (by norm_num)
  have h_m10 : Iv.mem ⟨(80642950308639 / 25000000000000 : ℚ), (80642962186169 / 25000000000000 : ℚ)⟩ (h201 * c01) := Iv.mem_mul_nn hi_h201 hi_c01 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m11 : Iv.mem ⟨(-355906992918037 / 100000000000000 : ℚ), (-355903323690421 / 100000000000000 : ℚ)⟩ (h211 * c11) := Iv.mem_mul_pn hi_h211 hi_c11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a12 : Iv.mem ⟨(-33335191683481 / 100000000000000 : ℚ), (-6666294989149 / 20000000000000 : ℚ)⟩ ((h201 * c01) + (h211 * c11)) := Iv.mem_add_b h_m10 h_m11 (by norm_num) (by norm_num)
  have h_m13 : Iv.mem ⟨(588523843 / 97656250000 : ℚ), (120529869649 / 20000000000000 : ℚ)⟩ (c00 * ((h200 * c00) + (h201 * c10))) := Iv.mem_mul_nn hi_c00 h_a3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m14 : Iv.mem ⟨(401356467 / 5000000000000 : ℚ), (2007026637 / 25000000000000 : ℚ)⟩ (c10 * ((h201 * c00) + (h211 * c10))) := Iv.mem_mul_nn hi_c10 h_a9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a15 : Iv.mem ⟨(152668886143 / 25000000000000 : ℚ), (610677454793 / 100000000000000 : ℚ)⟩ ((c00 * ((h200 * c00) + (h201 * c10))) + (c10 * ((h201 * c00) + (h211 * c10)))) := Iv.mem_add_b h_m13 h_m14 (by norm_num) (by norm_num)
  have h_a16 : Iv.mem ⟨(380964787503 / 1000000000000 : ℚ), (38096480660523 / 100000000000000 : ℚ)⟩ (ti1 + ((c00 * ((h200 * c00) + (h201 * c10))) + (c10 * ((h201 * c00) + (h211 * c10))))) := Iv.mem_add_b hi_ti1 h_a15 (by norm_num) (by norm_num)
  have h_m17 : Iv.mem ⟨(1162590972119 / 50000000000000 : ℚ), (232518554179 / 10000000000000 : ℚ)⟩ (c00 * ((h200 * c01) + (h201 * c11))) := Iv.mem_mul_nn hi_c00 h_a6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m18 : Iv.mem ⟨(774271361 / 2500000000000 : ℚ), (15487312139 / 50000000000000 : ℚ)⟩ (c10 * ((h201 * c01) + (h211 * c11))) := Iv.mem_mul_nn hi_c10 h_a12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a19 : Iv.mem ⟨(1178076399339 / 50000000000000 : ℚ), (589040041517 / 25000000000000 : ℚ)⟩ ((c00 * ((h200 * c01) + (h201 * c11))) + (c10 * ((h201 * c01) + (h211 * c11)))) := Iv.mem_add_b h_m17 h_m18 (by norm_num) (by norm_num)
  have h_m20 : Iv.mem ⟨(2242796519753 / 25000000000000 : ℚ), (448559997621 / 5000000000000 : ℚ)⟩ (c01 * ((h200 * c01) + (h201 * c11))) := Iv.mem_mul_nn hi_c01 h_a6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m21 : Iv.mem ⟨(119494002997 / 100000000000000 : ℚ), (29877136991 / 25000000000000 : ℚ)⟩ (c11 * ((h201 * c01) + (h211 * c11))) := Iv.mem_mul_nn hi_c11 h_a12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a22 : Iv.mem ⟨(9090680082009 / 100000000000000 : ℚ), (284084640637 / 3125000000000 : ℚ)⟩ ((c01 * ((h200 * c01) + (h201 * c11))) + (c11 * ((h201 * c01) + (h211 * c11)))) := Iv.mem_add_b h_m20 h_m21 (by norm_num) (by norm_num)
  have h_a23 : Iv.mem ⟨(209090680082009 / 100000000000000 : ℚ), (6534084640637 / 3125000000000 : ℚ)⟩ ((2 : ℝ) + ((c01 * ((h200 * c01) + (h201 * c11))) + (c11 * ((h201 * c01) + (h211 * c11))))) := Iv.mem_add_b h_c1 h_a22 (by norm_num) (by norm_num)
  have h_m24 : Iv.mem ⟨(796561865063 / 1000000000000 : ℚ), (199140503317 / 250000000000 : ℚ)⟩ ((ti1 + ((c00 * ((h200 * c00) + (h201 * c10))) + (c10 * ((h201 * c00) + (h211 * c10))))) * ((2 : ℝ) + ((c01 * ((h200 * c01) + (h201 * c11))) + (c11 * ((h201 * c01) + (h211 * c11)))))) := Iv.mem_mul_pp h_a16 h_a23 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_q25 : Iv.mem ⟨(55514560107 / 100000000000000 : ℚ), (27757453641 / 50000000000000 : ℚ)⟩ (((c00 * ((h200 * c01) + (h201 * c11))) + (c10 * ((h201 * c01) + (h211 * c11)))) ^ 2) := Iv.mem_sq_nn h_a19 (by norm_num) (by norm_num) (by norm_num)
  have h_s26 : Iv.mem ⟨(39800335799509 / 50000000000000 : ℚ), (79600686766693 / 100000000000000 : ℚ)⟩ (((ti1 + ((c00 * ((h200 * c00) + (h201 * c10))) + (c10 * ((h201 * c00) + (h211 * c10))))) * ((2 : ℝ) + ((c01 * ((h200 * c01) + (h201 * c11))) + (c11 * ((h201 * c01) + (h211 * c11)))))) - (((c00 * ((h200 * c01) + (h201 * c11))) + (c10 * ((h201 * c01) + (h211 * c11)))) ^ 2)) := Iv.mem_sub_b h_m24 h_q25 (by norm_num) (by norm_num)
  exact ⟨h_a16, h_a19, h_a23, h_s26⟩

set_option maxHeartbeats 800000 in
private lemma s2r_s8 (da2 : ℝ) (lam2 : ℝ) (q00 : ℝ) (q01 : ℝ) (q11 : ℝ) (detQ1 : ℝ)
    (hi_da2 : Iv.mem ⟨(12959166846839 / 50000000000000 : ℚ), (12959166856839 / 50000000000000 : ℚ)⟩ da2)
    (hi_lam2 : Iv.mem ⟨(145109212193867 / 100000000000000 : ℚ), (145109230400769 / 100000000000000 : ℚ)⟩ lam2)
    (hi_q00 : Iv.mem ⟨(380964787503 / 1000000000000 : ℚ), (38096480660523 / 100000000000000 : ℚ)⟩ q00)
    (hi_q01 : Iv.mem ⟨(1178076399339 / 50000000000000 : ℚ), (589040041517 / 25000000000000 : ℚ)⟩ q01)
    (hi_q11 : Iv.mem ⟨(209090680082009 / 100000000000000 : ℚ), (6534084640637 / 3125000000000 : ℚ)⟩ q11)
    (hi_detQ1 : Iv.mem ⟨(39800335799509 / 50000000000000 : ℚ), (79600686766693 / 100000000000000 : ℚ)⟩ detQ1) :
    Iv.mem ⟨(23624095346711 / 25000000000000 : ℚ), (18899287852219 / 20000000000000 : ℚ)⟩ (((q11 * (lam2 * da2)) - (q01 * lam2)) * (detQ1⁻¹)) ∧
    Iv.mem ⟨(17083819575857 / 25000000000000 : ℚ), (34167653571009 / 50000000000000 : ℚ)⟩ ((((-q01) * (lam2 * da2)) + (q00 * lam2)) * (detQ1⁻¹)) ∧
    Iv.mem ⟨(8418798058489 / 6250000000000 : ℚ), (26940169895621 / 20000000000000 : ℚ)⟩ (((lam2 * da2) * (((q11 * (lam2 * da2)) - (q01 * lam2)) * (detQ1⁻¹))) + (lam2 * ((((-q01) * (lam2 * da2)) + (q00 * lam2)) * (detQ1⁻¹)))) ∧
    Iv.mem ⟨(74238581558651 / 100000000000000 : ℚ), (37119312974243 / 50000000000000 : ℚ)⟩ ((((lam2 * da2) * (((q11 * (lam2 * da2)) - (q01 * lam2)) * (detQ1⁻¹))) + (lam2 * ((((-q01) * (lam2 * da2)) + (q00 * lam2)) * (detQ1⁻¹))))⁻¹) := by
  have h_m1 : Iv.mem ⟨(37609889836673 / 100000000000000 : ℚ), (18804947292311 / 50000000000000 : ℚ)⟩ (lam2 * da2) := Iv.mem_mul_pp hi_lam2 hi_da2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i2 : Iv.mem ⟨(125627056828161 / 100000000000000 : ℚ), (12562708076603 / 10000000000000 : ℚ)⟩ (detQ1⁻¹) := Iv.mem_inv_pos_b hi_detQ1 (by norm_num) (by norm_num) (by norm_num)
  have h_m3 : Iv.mem ⟨(78638774437593 / 100000000000000 : ℚ), (39319397526617 / 50000000000000 : ℚ)⟩ (q11 * (lam2 * da2)) := Iv.mem_mul_pp hi_q11 h_m1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m4 : Iv.mem ⟨(683798952849 / 20000000000000 : ℚ), (3419005883991 / 100000000000000 : ℚ)⟩ (q01 * lam2) := Iv.mem_mul_pp hi_q01 hi_lam2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s5 : Iv.mem ⟨(37609884276801 / 50000000000000 : ℚ), (75219800288989 / 100000000000000 : ℚ)⟩ ((q11 * (lam2 * da2)) - (q01 * lam2)) := Iv.mem_sub_b h_m3 h_m4 (by norm_num) (by norm_num)
  have h_m6 : Iv.mem ⟨(23624095346711 / 25000000000000 : ℚ), (18899287852219 / 20000000000000 : ℚ)⟩ (((q11 * (lam2 * da2)) - (q01 * lam2)) * (detQ1⁻¹)) := Iv.mem_mul_pp h_s5 h_i2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_n7 : Iv.mem ⟨(-589040041517 / 25000000000000 : ℚ), (-1178076399339 / 50000000000000 : ℚ)⟩ (-q01) := Iv.mem_neg_b hi_q01 (by norm_num) (by norm_num)
  have h_m8 : Iv.mem ⟨(-55384334669 / 6250000000000 : ℚ), (-443073235983 / 50000000000000 : ℚ)⟩ ((-q01) * (lam2 * da2)) := Iv.mem_mul_np h_n7 h_m1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m9 : Iv.mem ⟨(13820375047041 / 25000000000000 : ℚ), (55281509896263 / 100000000000000 : ℚ)⟩ (q00 * lam2) := Iv.mem_mul_pp hi_q00 hi_lam2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a10 : Iv.mem ⟨(2719767541673 / 5000000000000 : ℚ), (54395363424297 / 100000000000000 : ℚ)⟩ (((-q01) * (lam2 * da2)) + (q00 * lam2)) := Iv.mem_add_b h_m8 h_m9 (by norm_num) (by norm_num)
  have h_m11 : Iv.mem ⟨(17083819575857 / 25000000000000 : ℚ), (34167653571009 / 50000000000000 : ℚ)⟩ ((((-q01) * (lam2 * da2)) + (q00 * lam2)) * (detQ1⁻¹)) := Iv.mem_mul_pp h_a10 h_i2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m12 : Iv.mem ⟨(17769992469617 / 50000000000000 : ℚ), (1735352109 / 4882812500 : ℚ)⟩ ((lam2 * da2) * (((q11 * (lam2 * da2)) - (q01 * lam2)) * (detQ1⁻¹))) := Iv.mem_mul_pp h_m1 h_m6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m13 : Iv.mem ⟨(9916078399659 / 10000000000000 : ℚ), (19832167657157 / 20000000000000 : ℚ)⟩ (lam2 * ((((-q01) * (lam2 * da2)) + (q00 * lam2)) * (detQ1⁻¹))) := Iv.mem_mul_pp hi_lam2 h_m11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a14 : Iv.mem ⟨(8418798058489 / 6250000000000 : ℚ), (26940169895621 / 20000000000000 : ℚ)⟩ (((lam2 * da2) * (((q11 * (lam2 * da2)) - (q01 * lam2)) * (detQ1⁻¹))) + (lam2 * ((((-q01) * (lam2 * da2)) + (q00 * lam2)) * (detQ1⁻¹)))) := Iv.mem_add_b h_m12 h_m13 (by norm_num) (by norm_num)
  have h_i15 : Iv.mem ⟨(74238581558651 / 100000000000000 : ℚ), (37119312974243 / 50000000000000 : ℚ)⟩ ((((lam2 * da2) * (((q11 * (lam2 * da2)) - (q01 * lam2)) * (detQ1⁻¹))) + (lam2 * ((((-q01) * (lam2 * da2)) + (q00 * lam2)) * (detQ1⁻¹))))⁻¹) := Iv.mem_inv_pos_b h_a14 (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h_m6, h_m11, h_a14, h_i15⟩

set_option maxHeartbeats 800000 in
private lemma s2r_s9 (h200 : ℝ) (h201 : ℝ) (h211 : ℝ) (c00 : ℝ) (c01 : ℝ) (c10 : ℝ) (c11 : ℝ) (bq0 : ℝ) (bq1 : ℝ)
    (hi_h200 : Iv.mem ⟨(27447351130341 / 50000000000000 : ℚ), (54894711709453 / 100000000000000 : ℚ)⟩ h200)
    (hi_h201 : Iv.mem ⟨(-750996448941503 / 100000000000000 : ℚ), (-750996344636167 / 100000000000000 : ℚ)⟩ h201)
    (hi_h211 : Iv.mem ⟨(496375651459243 / 500000000000 : ℚ), (99275140001256521 / 100000000000000 : ℚ)⟩ h211)
    (hi_c00 : Iv.mem ⟨(-11132575705501 / 100000000000000 : ℚ), (-2783143900859 / 25000000000000 : ℚ)⟩ c00)
    (hi_c01 : Iv.mem ⟨(-42952513184227 / 100000000000000 : ℚ), (-5369064102949 / 12500000000000 : ℚ)⟩ c01)
    (hi_c10 : Iv.mem ⟨(-92918692569 / 100000000000000 : ℚ), (-92917743637 / 100000000000000 : ℚ)⟩ c10)
    (hi_c11 : Iv.mem ⟨(-358505657019 / 100000000000000 : ℚ), (-358501996063 / 100000000000000 : ℚ)⟩ c11)
    (hi_bq0 : Iv.mem ⟨(23624095346711 / 25000000000000 : ℚ), (18899287852219 / 20000000000000 : ℚ)⟩ bq0)
    (hi_bq1 : Iv.mem ⟨(17083819575857 / 25000000000000 : ℚ), (34167653571009 / 50000000000000 : ℚ)⟩ bq1) :
    Iv.mem ⟨(-19388190526791 / 100000000000000 : ℚ), (-19388149185101 / 100000000000000 : ℚ)⟩ ((h200 * ((c00 * bq0) + (c01 * bq1))) + (h201 * ((c10 * bq0) + (c11 * bq1)))) ∧
    Iv.mem ⟨(-15472134866823 / 50000000000000 : ℚ), (-30940522023683 / 100000000000000 : ℚ)⟩ ((h201 * ((c00 * bq0) + (c01 * bq1))) + (h211 * ((c10 * bq0) + (c11 * bq1)))) := by
  have h_m1 : Iv.mem ⟨(-2103977527949 / 20000000000000 : ℚ), (-10519881100401 / 100000000000000 : ℚ)⟩ (c00 * bq0) := Iv.mem_mul_np hi_c00 hi_bq0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m2 : Iv.mem ⟨(-14675865904829 / 50000000000000 : ℚ), (-29351719176317 / 100000000000000 : ℚ)⟩ (c01 * bq1) := Iv.mem_mul_np hi_c01 hi_bq1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a3 : Iv.mem ⟨(-39871619449403 / 100000000000000 : ℚ), (-19935800138359 / 50000000000000 : ℚ)⟩ ((c00 * bq0) + (c01 * bq1)) := Iv.mem_add_b h_m1 h_m2 (by norm_num) (by norm_num)
  have h_m4 : Iv.mem ⟨(-43902427943 / 50000000000000 : ℚ), (-87803905403 / 100000000000000 : ℚ)⟩ (c10 * bq0) := Iv.mem_mul_np hi_c10 hi_bq0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m5 : Iv.mem ⟨(-122492970923 / 50000000000000 : ℚ), (-61245834183 / 25000000000000 : ℚ)⟩ (c11 * bq1) := Iv.mem_mul_np hi_c11 hi_bq1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a6 : Iv.mem ⟨(-83197699433 / 25000000000000 : ℚ), (-66557448427 / 20000000000000 : ℚ)⟩ ((c10 * bq0) + (c11 * bq1)) := Iv.mem_add_b h_m4 h_m5 (by norm_num) (by norm_num)
  have h_m7 : Iv.mem ⟨(-273592631883 / 1250000000000 : ℚ), (-21887396258473 / 100000000000000 : ℚ)⟩ (h200 * ((c00 * bq0) + (c01 * bq1))) := Iv.mem_mul_pn hi_h200 h_a3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m8 : Iv.mem ⟨(2499220023849 / 100000000000000 : ℚ), (624811768343 / 25000000000000 : ℚ)⟩ (h201 * ((c10 * bq0) + (c11 * bq1))) := Iv.mem_mul_nn hi_h201 h_a6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a9 : Iv.mem ⟨(-19388190526791 / 100000000000000 : ℚ), (-19388149185101 / 100000000000000 : ℚ)⟩ ((h200 * ((c00 * bq0) + (c01 * bq1))) + (h201 * ((c10 * bq0) + (c11 * bq1)))) := Iv.mem_add_b h_m7 h_m8 (by norm_num) (by norm_num)
  have h_m10 : Iv.mem ⟨(18714641289131 / 6250000000000 : ℚ), (299434446200487 / 100000000000000 : ℚ)⟩ (h201 * ((c00 * bq0) + (c01 * bq1))) := Iv.mem_mul_nn hi_h201 h_a3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m11 : Iv.mem ⟨(-165189265179871 / 50000000000000 : ℚ), (-33037496822417 / 10000000000000 : ℚ)⟩ (h211 * ((c10 * bq0) + (c11 * bq1))) := Iv.mem_mul_pn hi_h211 h_a6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a12 : Iv.mem ⟨(-15472134866823 / 50000000000000 : ℚ), (-30940522023683 / 100000000000000 : ℚ)⟩ ((h201 * ((c00 * bq0) + (c01 * bq1))) + (h211 * ((c10 * bq0) + (c11 * bq1)))) := Iv.mem_add_b h_m10 h_m11 (by norm_num) (by norm_num)
  exact ⟨h_a9, h_a12⟩

private lemma s2r_chain (a1 a2 a3 : ℝ)
    (ha1 : Iv.mem ⟨(14784199 / 50000000 : ℚ), (14784199 / 50000000 : ℚ)⟩ a1)
    (ha2 : Iv.mem ⟨(26264945946839 / 50000000000000 : ℚ), (26264945956839 / 50000000000000 : ℚ)⟩ a2)
    (ha3 : Iv.mem ⟨(28353158789449 / 100000000000000 : ℚ), (28353158791449 / 100000000000000 : ℚ)⟩ a3) :
    Iv.mem ⟨(12959166846839 / 50000000000000 : ℚ), (12959166856839 / 50000000000000 : ℚ)⟩ (da2D fn23Params a1 a2) ∧
    Iv.mem ⟨(858931350179 / 3125000000000 : ℚ), (2748580320573 / 10000000000000 : ℚ)⟩ (tau1D fn23Params a1) ∧
    Iv.mem ⟨(2557562727179 / 6250000000000 : ℚ), (20460501827801 / 50000000000000 : ℚ)⟩ (tau2D fn23Params a1 a2) ∧
    Iv.mem ⟨(26676765988227 / 100000000000000 : ℚ), (26676765988229 / 100000000000000 : ℚ)⟩ (aE1Raw fn23Params a1) ∧
    Iv.mem ⟨(8608346274447 / 50000000000000 : ℚ), (1721669255953 / 10000000000000 : ℚ)⟩ (aP3Raw fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(-887709557741 / 20000000000000 : ℚ), (-2219273810517 / 50000000000000 : ℚ)⟩ (lam3Raw fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(204679627079 / 100000000000000 : ℚ), (102339823389 / 50000000000000 : ℚ)⟩ (detS2Raw fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(496375651459243 / 500000000000 : ℚ), (99275140001256521 / 100000000000000 : ℚ)⟩ (h211Raw fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(904450909323 / 3125000000000 : ℚ), (7235608699537 / 25000000000000 : ℚ)⟩ (aP2Raw fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(2203882630933 / 4000000000000 : ℚ), (5509707664491 / 10000000000000 : ℚ)⟩ (p2rD fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(145109212193867 / 100000000000000 : ℚ), (145109230400769 / 100000000000000 : ℚ)⟩ (lam2Raw fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(99160060582127 / 100000000000000 : ℚ), (49580030307373 / 50000000000000 : ℚ)⟩ (m00D fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(-10930015536289 / 20000000000000 : ℚ), (-27325038821913 / 50000000000000 : ℚ)⟩ (m01D fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(419969692627 / 50000000000000 : ℚ), (839939417873 / 100000000000000 : ℚ)⟩ (m10D fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(-111749750271 / 25000000000000 : ℚ), (-11174702297 / 2500000000000 : ℚ)⟩ (m11D fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(836444432411 / 2500000000000 : ℚ), (261388885991 / 781250000000 : ℚ)⟩ (zfacD fn23Params a1 a2) ∧
    Iv.mem ⟨(39800335799509 / 50000000000000 : ℚ), (79600686766693 / 100000000000000 : ℚ)⟩ (detQ1Raw fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(8418798058489 / 6250000000000 : ℚ), (26940169895621 / 20000000000000 : ℚ)⟩ (denom1Raw fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(74238581558651 / 100000000000000 : ℚ), (37119312974243 / 50000000000000 : ℚ)⟩ (h1D fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(-19388190526791 / 100000000000000 : ℚ), (-19388149185101 / 100000000000000 : ℚ)⟩ (ht0D fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(-15472134866823 / 50000000000000 : ℚ), (-30940522023683 / 100000000000000 : ℚ)⟩ (ht1D fn23Params a1 a2 a3) := by
  have ⟨hda2_, hda3_, htau1_, htau2_, htau3_, hti1_, hti2_, hti3_, hkap_⟩ := s2r_s1 a1 a2 a3 ha1 ha2 ha3
  have hda2 : Iv.mem ⟨(12959166846839 / 50000000000000 : ℚ), (12959166856839 / 50000000000000 : ℚ)⟩ (da2D fn23Params a1 a2) := hda2_
  have hda3 : Iv.mem ⟨(-9461871966431 / 50000000000000 : ℚ), (-18923743912861 / 100000000000000 : ℚ)⟩ (da3D fn23Params a2 a3) := hda3_
  have htau1 : Iv.mem ⟨(858931350179 / 3125000000000 : ℚ), (2748580320573 / 10000000000000 : ℚ)⟩ (tau1D fn23Params a1) := htau1_
  have htau2 : Iv.mem ⟨(2557562727179 / 6250000000000 : ℚ), (20460501827801 / 50000000000000 : ℚ)⟩ (tau2D fn23Params a1 a2) := htau2_
  have htau3 : Iv.mem ⟨(24041582654227 / 50000000000000 : ℚ), (24041582672167 / 50000000000000 : ℚ)⟩ (tau3D fn23Params a1 a2 a3) := htau3_
  have hti1 : Iv.mem ⟨(1171431350179 / 3125000000000 : ℚ), (3748580320573 / 10000000000000 : ℚ)⟩ (ti1D fn23Params a1) := hti1_
  have hti2 : Iv.mem ⟨(3182562727179 / 6250000000000 : ℚ), (25460501827801 / 50000000000000 : ℚ)⟩ (ti2D fn23Params a1 a2) := hti2_
  have hti3 : Iv.mem ⟨(29041582654227 / 50000000000000 : ℚ), (29041582672167 / 50000000000000 : ℚ)⟩ (ti3D fn23Params a1 a2 a3) := hti3_
  have hkap : Iv.mem ⟨(1161663306169 / 20000000000000 : ℚ), (2904158267217 / 50000000000000 : ℚ)⟩ (kapD fn23Params a1 a2 a3) := hkap_
  have ⟨haE1_, haP3_, hp3r_, hlam3_, hV3_, hcu_, hcv_⟩ := s2r_s2 a3 (da3D fn23Params a2 a3) (tau3D fn23Params a1 a2 a3) (ti1D fn23Params a1) (ti3D fn23Params a1 a2 a3) (kapD fn23Params a1 a2 a3) ha3 hda3 htau3 hti1 hti3 hkap
  have haE1 : Iv.mem ⟨(26676765988227 / 100000000000000 : ℚ), (26676765988229 / 100000000000000 : ℚ)⟩ (aE1Raw fn23Params a1) := haE1_
  have haP3 : Iv.mem ⟨(8608346274447 / 50000000000000 : ℚ), (1721669255953 / 10000000000000 : ℚ)⟩ (aP3Raw fn23Params a1 a2 a3) := haP3_
  have hp3r : Iv.mem ⟨(60722308493141 / 100000000000000 : ℚ), (30361154267469 / 50000000000000 : ℚ)⟩ (p3rD fn23Params a1 a2 a3) := hp3r_
  have hlam3 : Iv.mem ⟨(-887709557741 / 20000000000000 : ℚ), (-2219273810517 / 50000000000000 : ℚ)⟩ (lam3Raw fn23Params a1 a2 a3) := hlam3_
  have hV3 : Iv.mem ⟨(36433385096553 / 20000000000000 : ℚ), (91083462800739 / 50000000000000 : ℚ)⟩ (V3D fn23Params a1 a2 a3) := hV3_
  have hcu : Iv.mem ⟨(-60722308652437 / 100000000000000 : ℚ), (-30361154187821 / 50000000000000 : ℚ)⟩ (cuD fn23Params a1 a2 a3) := hcu_
  have hcv : Iv.mem ⟨(1436366766873 / 12500000000000 : ℚ), (1149093419951 / 10000000000000 : ℚ)⟩ (cvD fn23Params a1 a2 a3) := hcv_
  have ⟨hdetS2_, hh200_, hh201_, hh211_⟩ := s2r_s3 (da3D fn23Params a2 a3) (ti2D fn23Params a1 a2) (lam3Raw fn23Params a1 a2 a3) (V3D fn23Params a1 a2 a3) (cuD fn23Params a1 a2 a3) (cvD fn23Params a1 a2 a3) hda3 hti2 hlam3 hV3 hcu hcv
  have hdetS2 : Iv.mem ⟨(204679627079 / 100000000000000 : ℚ), (102339823389 / 50000000000000 : ℚ)⟩ (detS2Raw fn23Params a1 a2 a3) := hdetS2_
  have hh200 : Iv.mem ⟨(27447351130341 / 50000000000000 : ℚ), (54894711709453 / 100000000000000 : ℚ)⟩ (h200D fn23Params a1 a2 a3) := hh200_
  have hh201 : Iv.mem ⟨(-750996448941503 / 100000000000000 : ℚ), (-750996344636167 / 100000000000000 : ℚ)⟩ (h201D fn23Params a1 a2 a3) := hh201_
  have hh211 : Iv.mem ⟨(496375651459243 / 500000000000 : ℚ), (99275140001256521 / 100000000000000 : ℚ)⟩ (h211Raw fn23Params a1 a2 a3) := hh211_
  have ⟨haP2_, hp2r_, hlam2_⟩ := s2r_s4 a2 (da2D fn23Params a1 a2) (tau2D fn23Params a1 a2) (p3rD fn23Params a1 a2 a3) (h201D fn23Params a1 a2 a3) (h211Raw fn23Params a1 a2 a3) ha2 hda2 htau2 hp3r hh201 hh211
  have haP2 : Iv.mem ⟨(904450909323 / 3125000000000 : ℚ), (7235608699537 / 25000000000000 : ℚ)⟩ (aP2Raw fn23Params a1 a2 a3) := haP2_
  have hp2r : Iv.mem ⟨(2203882630933 / 4000000000000 : ℚ), (5509707664491 / 10000000000000 : ℚ)⟩ (p2rD fn23Params a1 a2 a3) := hp2r_
  have hlam2 : Iv.mem ⟨(145109212193867 / 100000000000000 : ℚ), (145109230400769 / 100000000000000 : ℚ)⟩ (lam2Raw fn23Params a1 a2 a3) := hlam2_
  have ⟨hm00_, hm01_, hm10_, hm11_, hkud_, hkvd_, hzfac_⟩ := s2r_s5 a2 (da2D fn23Params a1 a2) (da3D fn23Params a2 a3) (tau2D fn23Params a1 a2) (ti2D fn23Params a1 a2) (lam3Raw fn23Params a1 a2 a3) (p3rD fn23Params a1 a2 a3) (p2rD fn23Params a1 a2 a3) ha2 hda2 hda3 htau2 hti2 hlam3 hp3r hp2r
  have hm00 : Iv.mem ⟨(99160060582127 / 100000000000000 : ℚ), (49580030307373 / 50000000000000 : ℚ)⟩ (m00D fn23Params a1 a2 a3) := hm00_
  have hm01 : Iv.mem ⟨(-10930015536289 / 20000000000000 : ℚ), (-27325038821913 / 50000000000000 : ℚ)⟩ (m01D fn23Params a1 a2 a3) := hm01_
  have hm10 : Iv.mem ⟨(419969692627 / 50000000000000 : ℚ), (839939417873 / 100000000000000 : ℚ)⟩ (m10D fn23Params a1 a2 a3) := hm10_
  have hm11 : Iv.mem ⟨(-111749750271 / 25000000000000 : ℚ), (-11174702297 / 2500000000000 : ℚ)⟩ (m11D fn23Params a1 a2 a3) := hm11_
  have hkud : Iv.mem ⟨(-777398798719 / 3125000000000 : ℚ), (-24876761277047 / 100000000000000 : ℚ)⟩ (kudD fn23Params a1 a2) := hkud_
  have hkvd : Iv.mem ⟨(-322382103901 / 5000000000000 : ℚ), (-1611910499991 / 25000000000000 : ℚ)⟩ (kvdD fn23Params a1 a2) := hkvd_
  have hzfac : Iv.mem ⟨(836444432411 / 2500000000000 : ℚ), (261388885991 / 781250000000 : ℚ)⟩ (zfacD fn23Params a1 a2) := hzfac_
  have ⟨hc00_, hc01_, hc10_, hc11_⟩ := s2r_s6 (da2D fn23Params a1 a2) (m00D fn23Params a1 a2 a3) (m01D fn23Params a1 a2 a3) (m10D fn23Params a1 a2 a3) (m11D fn23Params a1 a2 a3) (kudD fn23Params a1 a2) (kvdD fn23Params a1 a2) (zfacD fn23Params a1 a2) hda2 hm00 hm01 hm10 hm11 hkud hkvd hzfac
  have hc00 : Iv.mem ⟨(-11132575705501 / 100000000000000 : ℚ), (-2783143900859 / 25000000000000 : ℚ)⟩ (c00D fn23Params a1 a2 a3) := hc00_
  have hc01 : Iv.mem ⟨(-42952513184227 / 100000000000000 : ℚ), (-5369064102949 / 12500000000000 : ℚ)⟩ (c01D fn23Params a1 a2 a3) := hc01_
  have hc10 : Iv.mem ⟨(-92918692569 / 100000000000000 : ℚ), (-92917743637 / 100000000000000 : ℚ)⟩ (c10D fn23Params a1 a2 a3) := hc10_
  have hc11 : Iv.mem ⟨(-358505657019 / 100000000000000 : ℚ), (-358501996063 / 100000000000000 : ℚ)⟩ (c11D fn23Params a1 a2 a3) := hc11_
  have ⟨hq00_, hq01_, hq11_, hdetQ1_⟩ := s2r_s7 (ti1D fn23Params a1) (h200D fn23Params a1 a2 a3) (h201D fn23Params a1 a2 a3) (h211Raw fn23Params a1 a2 a3) (c00D fn23Params a1 a2 a3) (c01D fn23Params a1 a2 a3) (c10D fn23Params a1 a2 a3) (c11D fn23Params a1 a2 a3) hti1 hh200 hh201 hh211 hc00 hc01 hc10 hc11
  have hq00 : Iv.mem ⟨(380964787503 / 1000000000000 : ℚ), (38096480660523 / 100000000000000 : ℚ)⟩ (q00D fn23Params a1 a2 a3) := hq00_
  have hq01 : Iv.mem ⟨(1178076399339 / 50000000000000 : ℚ), (589040041517 / 25000000000000 : ℚ)⟩ (q01D fn23Params a1 a2 a3) := hq01_
  have hq11 : Iv.mem ⟨(209090680082009 / 100000000000000 : ℚ), (6534084640637 / 3125000000000 : ℚ)⟩ (q11D fn23Params a1 a2 a3) := hq11_
  have hdetQ1 : Iv.mem ⟨(39800335799509 / 50000000000000 : ℚ), (79600686766693 / 100000000000000 : ℚ)⟩ (detQ1Raw fn23Params a1 a2 a3) := hdetQ1_
  have ⟨hbq0_, hbq1_, hdenom1_, hh1_⟩ := s2r_s8 (da2D fn23Params a1 a2) (lam2Raw fn23Params a1 a2 a3) (q00D fn23Params a1 a2 a3) (q01D fn23Params a1 a2 a3) (q11D fn23Params a1 a2 a3) (detQ1Raw fn23Params a1 a2 a3) hda2 hlam2 hq00 hq01 hq11 hdetQ1
  have hbq0 : Iv.mem ⟨(23624095346711 / 25000000000000 : ℚ), (18899287852219 / 20000000000000 : ℚ)⟩ (bq0D fn23Params a1 a2 a3) := hbq0_
  have hbq1 : Iv.mem ⟨(17083819575857 / 25000000000000 : ℚ), (34167653571009 / 50000000000000 : ℚ)⟩ (bq1D fn23Params a1 a2 a3) := hbq1_
  have hdenom1 : Iv.mem ⟨(8418798058489 / 6250000000000 : ℚ), (26940169895621 / 20000000000000 : ℚ)⟩ (denom1Raw fn23Params a1 a2 a3) := hdenom1_
  have hh1 : Iv.mem ⟨(74238581558651 / 100000000000000 : ℚ), (37119312974243 / 50000000000000 : ℚ)⟩ (h1D fn23Params a1 a2 a3) := hh1_
  have ⟨hht0_, hht1_⟩ := s2r_s9 (h200D fn23Params a1 a2 a3) (h201D fn23Params a1 a2 a3) (h211Raw fn23Params a1 a2 a3) (c00D fn23Params a1 a2 a3) (c01D fn23Params a1 a2 a3) (c10D fn23Params a1 a2 a3) (c11D fn23Params a1 a2 a3) (bq0D fn23Params a1 a2 a3) (bq1D fn23Params a1 a2 a3) hh200 hh201 hh211 hc00 hc01 hc10 hc11 hbq0 hbq1
  have hht0 : Iv.mem ⟨(-19388190526791 / 100000000000000 : ℚ), (-19388149185101 / 100000000000000 : ℚ)⟩ (ht0D fn23Params a1 a2 a3) := hht0_
  have hht1 : Iv.mem ⟨(-15472134866823 / 50000000000000 : ℚ), (-30940522023683 / 100000000000000 : ℚ)⟩ (ht1D fn23Params a1 a2 a3) := hht1_
  exact ⟨hda2, htau1, htau2, haE1, haP3, hlam3, hdetS2, hh211, haP2, hp2r, hlam2, hm00, hm01, hm10, hm11, hzfac, hdetQ1, hdenom1, hh1, hht0, hht1⟩

set_option maxHeartbeats 800000 in
private lemma s2r_s10 (a1 : ℝ) (da2 : ℝ) (tau1 : ℝ) (tau2 : ℝ) (zfac : ℝ) (lam2 : ℝ) (aE1 : ℝ) (h1 : ℝ) (m00 : ℝ) (m01 : ℝ) (m10 : ℝ) (m11 : ℝ) (ht0 : ℝ) (ht1 : ℝ)
    (hi_a1 : Iv.mem ⟨(14784199 / 50000000 : ℚ), (14784199 / 50000000 : ℚ)⟩ a1)
    (hi_da2 : Iv.mem ⟨(12959166846839 / 50000000000000 : ℚ), (12959166856839 / 50000000000000 : ℚ)⟩ da2)
    (hi_tau1 : Iv.mem ⟨(858931350179 / 3125000000000 : ℚ), (2748580320573 / 10000000000000 : ℚ)⟩ tau1)
    (hi_tau2 : Iv.mem ⟨(2557562727179 / 6250000000000 : ℚ), (20460501827801 / 50000000000000 : ℚ)⟩ tau2)
    (hi_zfac : Iv.mem ⟨(836444432411 / 2500000000000 : ℚ), (261388885991 / 781250000000 : ℚ)⟩ zfac)
    (hi_lam2 : Iv.mem ⟨(145109212193867 / 100000000000000 : ℚ), (145109230400769 / 100000000000000 : ℚ)⟩ lam2)
    (hi_aE1 : Iv.mem ⟨(26676765988227 / 100000000000000 : ℚ), (26676765988229 / 100000000000000 : ℚ)⟩ aE1)
    (hi_h1 : Iv.mem ⟨(74238581558651 / 100000000000000 : ℚ), (37119312974243 / 50000000000000 : ℚ)⟩ h1)
    (hi_m00 : Iv.mem ⟨(99160060582127 / 100000000000000 : ℚ), (49580030307373 / 50000000000000 : ℚ)⟩ m00)
    (hi_m01 : Iv.mem ⟨(-10930015536289 / 20000000000000 : ℚ), (-27325038821913 / 50000000000000 : ℚ)⟩ m01)
    (hi_m10 : Iv.mem ⟨(419969692627 / 50000000000000 : ℚ), (839939417873 / 100000000000000 : ℚ)⟩ m10)
    (hi_m11 : Iv.mem ⟨(-111749750271 / 25000000000000 : ℚ), (-11174702297 / 2500000000000 : ℚ)⟩ m11)
    (hi_ht0 : Iv.mem ⟨(-19388190526791 / 100000000000000 : ℚ), (-19388149185101 / 100000000000000 : ℚ)⟩ ht0)
    (hi_ht1 : Iv.mem ⟨(-15472134866823 / 50000000000000 : ℚ), (-30940522023683 / 100000000000000 : ℚ)⟩ ht1) :
    Iv.mem ⟨(89703337 / 50000000000000 : ℚ), (56747237 / 25000000000000 : ℚ)⟩ (a1 - (((3 : ℝ) * aE1) * (h1 * ((lam2 * da2) - ((((m00 * (tau1 * (tau2⁻¹))) + (m01 * (zfac * da2))) * ht0) + (((m10 * (tau1 * (tau2⁻¹))) + (m11 * (zfac * da2))) * ht1)))))) := by
  have h_c1 : Iv.mem ⟨(3 : ℚ), (3 : ℚ)⟩ (3 : ℝ) := Iv.mem_pt_r (3 : ℚ) (3 : ℝ) (by push_cast; norm_num)
  have h_i1 : Iv.mem ⟨(122186641414781 / 50000000000000 : ℚ), (244373282953407 / 100000000000000 : ℚ)⟩ (tau2⁻¹) := Iv.mem_inv_pos_b hi_tau2 (by norm_num) (by norm_num) (by norm_num)
  have h_m2 : Iv.mem ⟨(6716795960591 / 10000000000000 : ℚ), (16791989909989 / 25000000000000 : ℚ)⟩ (tau1 * (tau2⁻¹)) := Iv.mem_mul_pp hi_tau1 h_i1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m3 : Iv.mem ⟨(4335849183089 / 50000000000000 : ℚ), (8671698401487 / 100000000000000 : ℚ)⟩ (zfac * da2) := Iv.mem_mul_pp hi_zfac hi_da2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m4 : Iv.mem ⟨(33301894718499 / 50000000000000 : ℚ), (66603789492669 / 100000000000000 : ℚ)⟩ (m00 * (tau1 * (tau2⁻¹))) := Iv.mem_mul_pp hi_m00 h_m2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m5 : Iv.mem ⟨(-2369544956357 / 50000000000000 : ℚ), (-2369544945077 / 50000000000000 : ℚ)⟩ (m01 * (zfac * da2)) := Iv.mem_mul_np hi_m01 h_m3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a6 : Iv.mem ⟨(15466174881071 / 25000000000000 : ℚ), (12372939920503 / 20000000000000 : ℚ)⟩ ((m00 * (tau1 * (tau2⁻¹))) + (m01 * (zfac * da2))) := Iv.mem_add_b h_m4 h_m5 (by norm_num) (by norm_num)
  have h_m7 : Iv.mem ⟨(564170147001 / 100000000000000 : ℚ), (282085084599 / 50000000000000 : ℚ)⟩ (m10 * (tau1 * (tau2⁻¹))) := Iv.mem_mul_pp hi_m10 h_m2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m8 : Iv.mem ⟨(-2422650327 / 6250000000000 : ℚ), (-1938072953 / 5000000000000 : ℚ)⟩ (m11 * (zfac * da2)) := Iv.mem_mul_np hi_m11 h_m3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a9 : Iv.mem ⟨(525407741769 / 100000000000000 : ℚ), (262704355069 / 50000000000000 : ℚ)⟩ ((m10 * (tau1 * (tau2⁻¹))) + (m11 * (zfac * da2))) := Iv.mem_add_b h_m7 h_m8 (by norm_num) (by norm_num)
  have h_m10 : Iv.mem ⟨(37609889836673 / 100000000000000 : ℚ), (18804947292311 / 50000000000000 : ℚ)⟩ (lam2 * da2) := Iv.mem_mul_pp hi_lam2 hi_da2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m11 : Iv.mem ⟨(-11994445827763 / 100000000000000 : ℚ), (-5997210118341 / 50000000000000 : ℚ)⟩ (((m00 * (tau1 * (tau2⁻¹))) + (m01 * (zfac * da2))) * ht0) := Iv.mem_mul_pn h_a6 hi_ht0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m12 : Iv.mem ⟨(-16258388847 / 10000000000000 : ℚ), (-20320487257 / 12500000000000 : ℚ)⟩ (((m10 * (tau1 * (tau2⁻¹))) + (m11 * (zfac * da2))) * ht1) := Iv.mem_mul_pn h_a9 hi_ht1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a13 : Iv.mem ⟨(-12157029716233 / 100000000000000 : ℚ), (-6078492067369 / 50000000000000 : ℚ)⟩ ((((m00 * (tau1 * (tau2⁻¹))) + (m01 * (zfac * da2))) * ht0) + (((m10 * (tau1 * (tau2⁻¹))) + (m11 * (zfac * da2))) * ht1)) := Iv.mem_add_b h_m11 h_m12 (by norm_num) (by norm_num)
  have h_s14 : Iv.mem ⟨(49766873971411 / 100000000000000 : ℚ), (9953384860171 / 20000000000000 : ℚ)⟩ ((lam2 * da2) - ((((m00 * (tau1 * (tau2⁻¹))) + (m01 * (zfac * da2))) * ht0) + (((m10 * (tau1 * (tau2⁻¹))) + (m11 * (zfac * da2))) * ht1))) := Iv.mem_sub_b h_m10 h_a13 (by norm_num) (by norm_num)
  have h_m15 : Iv.mem ⟨(36946221322457 / 100000000000000 : ℚ), (18473140388889 / 50000000000000 : ℚ)⟩ (h1 * ((lam2 * da2) - ((((m00 * (tau1 * (tau2⁻¹))) + (m01 * (zfac * da2))) * ht0) + (((m10 * (tau1 * (tau2⁻¹))) + (m11 * (zfac * da2))) * ht1)))) := Iv.mem_mul_pp hi_h1 h_s14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m16 : Iv.mem ⟨(80030297964681 / 100000000000000 : ℚ), (80030297964687 / 100000000000000 : ℚ)⟩ ((3 : ℝ) * aE1) := Iv.mem_mul_pp h_c1 hi_aE1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m17 : Iv.mem ⟨(7392042752763 / 25000000000000 : ℚ), (14784109296663 / 50000000000000 : ℚ)⟩ (((3 : ℝ) * aE1) * (h1 * ((lam2 * da2) - ((((m00 * (tau1 * (tau2⁻¹))) + (m01 * (zfac * da2))) * ht0) + (((m10 * (tau1 * (tau2⁻¹))) + (m11 * (zfac * da2))) * ht1))))) := Iv.mem_mul_pp h_m16 h_m15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s18 : Iv.mem ⟨(89703337 / 50000000000000 : ℚ), (56747237 / 25000000000000 : ℚ)⟩ (a1 - (((3 : ℝ) * aE1) * (h1 * ((lam2 * da2) - ((((m00 * (tau1 * (tau2⁻¹))) + (m01 * (zfac * da2))) * ht0) + (((m10 * (tau1 * (tau2⁻¹))) + (m11 * (zfac * da2))) * ht1)))))) := Iv.mem_sub_b hi_a1 h_m17 (by norm_num) (by norm_num)
  exact h_s18

set_option maxHeartbeats 800000 in
private lemma s2_right_r1_pos (a2 a3 : ℝ)
    (ha2 : Iv.mem ⟨(26264945946839 / 50000000000000 : ℚ), (26264945956839 / 50000000000000 : ℚ)⟩ a2)
    (ha3 : Iv.mem ⟨(28353158789449 / 100000000000000 : ℚ), (28353158791449 / 100000000000000 : ℚ)⟩ a3) :
    0 < r1Raw fn23Params (14784199 / 50000000 : ℚ) a2 a3 := by
  have ha1 : Iv.mem ⟨(14784199 / 50000000 : ℚ), (14784199 / 50000000 : ℚ)⟩ ((14784199 / 50000000 : ℚ) : ℝ) := Iv.mem_pt _
  have ⟨hda2, htau1, htau2, haE1, _, _, _, _, _, _, hlam2, hm00, hm01, hm10, hm11, hzfac, _, _, hh1, hht0, hht1⟩ :=
    s2r_chain _ a2 a3 ha1 ha2 ha3
  have hr1 := s2r_s10 ((14784199 / 50000000 : ℚ) : ℝ) (da2D fn23Params ((14784199 / 50000000 : ℚ) : ℝ) a2) (tau1D fn23Params ((14784199 / 50000000 : ℚ) : ℝ)) (tau2D fn23Params ((14784199 / 50000000 : ℚ) : ℝ) a2) (zfacD fn23Params ((14784199 / 50000000 : ℚ) : ℝ) a2) (lam2Raw fn23Params ((14784199 / 50000000 : ℚ) : ℝ) a2 a3) (aE1Raw fn23Params ((14784199 / 50000000 : ℚ) : ℝ)) (h1D fn23Params ((14784199 / 50000000 : ℚ) : ℝ) a2 a3) (m00D fn23Params ((14784199 / 50000000 : ℚ) : ℝ) a2 a3) (m01D fn23Params ((14784199 / 50000000 : ℚ) : ℝ) a2 a3) (m10D fn23Params ((14784199 / 50000000 : ℚ) : ℝ) a2 a3) (m11D fn23Params ((14784199 / 50000000 : ℚ) : ℝ) a2 a3) (ht0D fn23Params ((14784199 / 50000000 : ℚ) : ℝ) a2 a3) (ht1D fn23Params ((14784199 / 50000000 : ℚ) : ℝ) a2 a3) ha1 hda2 htau1 htau2 hzfac hlam2 haE1 hh1 hm00 hm01 hm10 hm11 hht0 hht1
  unfold r1Raw w0D qb00D qb10D g00D g10D
  rw [show fn23Params.γ = (3 : ℝ) by rfl]
  exact lt_of_lt_of_le (by norm_num) hr1.1

set_option maxHeartbeats 800000 in
private lemma s2p_s1 (a1 : ℝ) (a2 : ℝ) (a3 : ℝ)
    (hi_a1 : Iv.mem ⟨(14783999 / 50000000 : ℚ), (14784199 / 50000000 : ℚ)⟩ a1)
    (hi_a2 : Iv.mem ⟨(656623 / 1250000 : ℚ), (26264971 / 50000000 : ℚ)⟩ a2)
    (hi_a3 : Iv.mem ⟨(14176569 / 50000000 : ℚ), (14176591 / 50000000 : ℚ)⟩ a3) :
    Iv.mem ⟨(129591409 / 500000000 : ℚ), (129593719 / 500000000 : ℚ)⟩ (a2 - ((9 / 10 : ℝ) * a1)) ∧
    Iv.mem ⟨(-94619049 / 500000000 : ℚ), (-9461837 / 50000000 : ℚ)⟩ (a3 - ((9 / 10 : ℝ) * a2)) ∧
    Iv.mem ⟨(2684114269 / 9765625000 : ℚ), (2748580320573 / 10000000000000 : ℚ)⟩ ((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) ∧
    Iv.mem ⟨(10230119185961 / 25000000000000 : ℚ), (10230357202283 / 25000000000000 : ℚ)⟩ (((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) ∧
    Iv.mem ⟨(3005161593563 / 6250000000000 : ℚ), (1502613761127 / 3125000000000 : ℚ)⟩ ((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * a2)) ^ 2))) ∧
    Iv.mem ⟨(3660676769 / 9765625000 : ℚ), (3748580320573 / 10000000000000 : ℚ)⟩ (((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + (1 / 10 : ℝ)) ∧
    Iv.mem ⟨(12730119185961 / 25000000000000 : ℚ), (12730357202283 / 25000000000000 : ℚ)⟩ ((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + (1 / 10 : ℝ)) ∧
    Iv.mem ⟨(3630161593563 / 6250000000000 : ℚ), (1815113761127 / 3125000000000 : ℚ)⟩ (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ)) ∧
    Iv.mem ⟨(58082585497 / 1000000000000 : ℚ), (5808364035607 / 100000000000000 : ℚ)⟩ ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) := by
  have h_c1 : Iv.mem ⟨(1 / 10 : ℚ), (1 / 10 : ℚ)⟩ (1 / 10 : ℝ) := Iv.mem_pt_r (1 / 10 : ℚ) (1 / 10 : ℝ) (by push_cast; norm_num)
  have h_c2 : Iv.mem ⟨(2 : ℚ), (2 : ℚ)⟩ (2 : ℝ) := Iv.mem_pt_r (2 : ℚ) (2 : ℝ) (by push_cast; norm_num)
  have h_c3 : Iv.mem ⟨(10 : ℚ), (10 : ℚ)⟩ (10 : ℝ) := Iv.mem_pt_r (10 : ℚ) (10 : ℝ) (by push_cast; norm_num)
  have h_c4 : Iv.mem ⟨(9 / 10 : ℚ), (9 / 10 : ℚ)⟩ (9 / 10 : ℝ) := Iv.mem_pt_r (9 / 10 : ℚ) (9 / 10 : ℝ) (by push_cast; norm_num)
  have h_m1 : Iv.mem ⟨(133055991 / 500000000 : ℚ), (133057791 / 500000000 : ℚ)⟩ ((9 / 10 : ℝ) * a1) := Iv.mem_mul_pp h_c4 hi_a1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s2 : Iv.mem ⟨(129591409 / 500000000 : ℚ), (129593719 / 500000000 : ℚ)⟩ (a2 - ((9 / 10 : ℝ) * a1)) := Iv.mem_sub_b hi_a2 h_m1 (by norm_num) (by norm_num)
  have h_m3 : Iv.mem ⟨(5909607 / 12500000 : ℚ), (236384739 / 500000000 : ℚ)⟩ ((9 / 10 : ℝ) * a2) := Iv.mem_mul_pp h_c4 hi_a2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s4 : Iv.mem ⟨(-94619049 / 500000000 : ℚ), (-9461837 / 50000000 : ℚ)⟩ (a3 - ((9 / 10 : ℝ) * a2)) := Iv.mem_sub_b hi_a3 h_m3 (by norm_num) (by norm_num)
  have h_q5 : Iv.mem ⟨(1707551769 / 19531250000 : ℚ), (1748580320573 / 20000000000000 : ℚ)⟩ (a1 ^ 2) := Iv.mem_sq_nn hi_a1 (by norm_num) (by norm_num) (by norm_num)
  have h_m6 : Iv.mem ⟨(1707551769 / 9765625000 : ℚ), (1748580320573 / 10000000000000 : ℚ)⟩ ((2 : ℝ) * (a1 ^ 2)) := Iv.mem_mul_pp h_c2 h_q5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a7 : Iv.mem ⟨(2684114269 / 9765625000 : ℚ), (2748580320573 / 10000000000000 : ℚ)⟩ ((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) := Iv.mem_add_b h_c1 h_m6 (by norm_num) (by norm_num)
  have h_q8 : Iv.mem ⟨(3358786657321 / 50000000000000 : ℚ), (6717812801701 / 100000000000000 : ℚ)⟩ ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2) := Iv.mem_sq_nn h_s2 (by norm_num) (by norm_num) (by norm_num)
  have h_m9 : Iv.mem ⟨(3358786657321 / 25000000000000 : ℚ), (6717812801701 / 50000000000000 : ℚ)⟩ ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2)) := Iv.mem_mul_pp h_c2 h_q8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a10 : Iv.mem ⟨(10230119185961 / 25000000000000 : ℚ), (10230357202283 / 25000000000000 : ℚ)⟩ (((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) := Iv.mem_add_b h_a7 h_m9 (by norm_num) (by norm_num)
  have h_q11 : Iv.mem ⟨(1790527188291 / 50000000000000 : ℚ), (1790552886733 / 50000000000000 : ℚ)⟩ ((a3 - ((9 / 10 : ℝ) * a2)) ^ 2) := Iv.mem_sq_np h_s4 (by norm_num) (by norm_num) (by norm_num)
  have h_m12 : Iv.mem ⟨(1790527188291 / 25000000000000 : ℚ), (1790552886733 / 25000000000000 : ℚ)⟩ ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * a2)) ^ 2)) := Iv.mem_mul_pp h_c2 h_q11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a13 : Iv.mem ⟨(3005161593563 / 6250000000000 : ℚ), (1502613761127 / 3125000000000 : ℚ)⟩ ((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * a2)) ^ 2))) := Iv.mem_add_b h_a10 h_m12 (by norm_num) (by norm_num)
  have h_a14 : Iv.mem ⟨(3660676769 / 9765625000 : ℚ), (3748580320573 / 10000000000000 : ℚ)⟩ (((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + (1 / 10 : ℝ)) := Iv.mem_add_b h_a7 h_c1 (by norm_num) (by norm_num)
  have h_a15 : Iv.mem ⟨(12730119185961 / 25000000000000 : ℚ), (12730357202283 / 25000000000000 : ℚ)⟩ ((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + (1 / 10 : ℝ)) := Iv.mem_add_b h_a10 h_c1 (by norm_num) (by norm_num)
  have h_a16 : Iv.mem ⟨(3630161593563 / 6250000000000 : ℚ), (1815113761127 / 3125000000000 : ℚ)⟩ (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ)) := Iv.mem_add_b h_a13 h_c1 (by norm_num) (by norm_num)
  have h_i17 : Iv.mem ⟨(1 / 10 : ℚ), (1 / 10 : ℚ)⟩ ((10 : ℝ)⁻¹) := Iv.mem_inv_pos_b h_c3 (by norm_num) (by norm_num) (by norm_num)
  have h_m18 : Iv.mem ⟨(58082585497 / 1000000000000 : ℚ), (5808364035607 / 100000000000000 : ℚ)⟩ ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) := Iv.mem_mul_pp h_a16 h_i17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h_s2, h_s4, h_a7, h_a10, h_a13, h_a14, h_a15, h_a16, h_m18⟩

set_option maxHeartbeats 800000 in
private lemma s2p_s2 (a3 : ℝ) (da3 : ℝ) (tau3 : ℝ) (ti1 : ℝ) (ti3 : ℝ) (kap : ℝ)
    (hi_a3 : Iv.mem ⟨(14176569 / 50000000 : ℚ), (14176591 / 50000000 : ℚ)⟩ a3)
    (hi_da3 : Iv.mem ⟨(-94619049 / 500000000 : ℚ), (-9461837 / 50000000 : ℚ)⟩ da3)
    (hi_tau3 : Iv.mem ⟨(3005161593563 / 6250000000000 : ℚ), (1502613761127 / 3125000000000 : ℚ)⟩ tau3)
    (hi_ti1 : Iv.mem ⟨(3660676769 / 9765625000 : ℚ), (3748580320573 / 10000000000000 : ℚ)⟩ ti1)
    (hi_ti3 : Iv.mem ⟨(3630161593563 / 6250000000000 : ℚ), (1815113761127 / 3125000000000 : ℚ)⟩ ti3)
    (hi_kap : Iv.mem ⟨(58082585497 / 1000000000000 : ℚ), (5808364035607 / 100000000000000 : ℚ)⟩ kap) :
    Iv.mem ⟨(26676765988227 / 100000000000000 : ℚ), (13338551333867 / 50000000000000 : ℚ)⟩ ((1 / 10 : ℝ) * (ti1⁻¹)) ∧
    Iv.mem ⟨(215206896871 / 1250000000000 : ℚ), (17216864425767 / 100000000000000 : ℚ)⟩ ((1 / 10 : ℝ) * (ti3⁻¹)) ∧
    Iv.mem ⟨(3036088109913 / 5000000000000 : ℚ), (60722959221541 / 100000000000000 : ℚ)⟩ (((1 / 10 : ℝ) * (ti3⁻¹)) * (a3⁻¹)) ∧
    Iv.mem ⟨(-4440217470021 / 100000000000000 : ℚ), (-1109219302369 / 25000000000000 : ℚ)⟩ ((((1 / 10 : ℝ) * (ti3⁻¹)) * (a3⁻¹)) + (((((1 : ℝ) - ((1 / 10 : ℝ) * (ti3⁻¹))) * da3) * (2 : ℝ)) * (tau3⁻¹))) ∧
    Iv.mem ⟨(91082667943223 / 50000000000000 : ℚ), (45542206467831 / 25000000000000 : ℚ)⟩ (((1 : ℝ) + kap) * (ti3⁻¹)) ∧
    Iv.mem ⟨(-15181214084911 / 25000000000000 : ℚ), (-30359932536497 / 50000000000000 : ℚ)⟩ ((((2 : ℝ) * da3) * (ti3⁻¹)) - ((((1 / 10 : ℝ) * (ti3⁻¹)) * (a3⁻¹)) + (((((1 : ℝ) - ((1 / 10 : ℝ) * (ti3⁻¹))) * da3) * (2 : ℝ)) * (tau3⁻¹)))) ∧
    Iv.mem ⟨(11490429319653 / 100000000000000 : ℚ), (5745728157519 / 50000000000000 : ℚ)⟩ (((((2 : ℝ) * da3) * (ti3⁻¹)) - ((((1 / 10 : ℝ) * (ti3⁻¹)) * (a3⁻¹)) + (((((1 : ℝ) - ((1 / 10 : ℝ) * (ti3⁻¹))) * da3) * (2 : ℝ)) * (tau3⁻¹)))) * da3) := by
  have h_c1 : Iv.mem ⟨(1 / 10 : ℚ), (1 / 10 : ℚ)⟩ (1 / 10 : ℝ) := Iv.mem_pt_r (1 / 10 : ℚ) (1 / 10 : ℝ) (by push_cast; norm_num)
  have h_c2 : Iv.mem ⟨(2 : ℚ), (2 : ℚ)⟩ (2 : ℝ) := Iv.mem_pt_r (2 : ℚ) (2 : ℝ) (by push_cast; norm_num)
  have h_c3 : Iv.mem ⟨(1 : ℚ), (1 : ℚ)⟩ (1 : ℝ) := Iv.mem_pt_r (1 : ℚ) (1 : ℝ) (by push_cast; norm_num)
  have h_i1 : Iv.mem ⟨(266767659882273 / 100000000000000 : ℚ), (33346378334667 / 12500000000000 : ℚ)⟩ (ti1⁻¹) := Iv.mem_inv_pos_b hi_ti1 (by norm_num) (by norm_num) (by norm_num)
  have h_m2 : Iv.mem ⟨(26676765988227 / 100000000000000 : ℚ), (13338551333867 / 50000000000000 : ℚ)⟩ ((1 / 10 : ℝ) * (ti1⁻¹)) := Iv.mem_mul_pp h_c1 h_i1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i3 : Iv.mem ⟨(172165517496803 / 100000000000000 : ℚ), (172168644257669 / 100000000000000 : ℚ)⟩ (ti3⁻¹) := Iv.mem_inv_pos_b hi_ti3 (by norm_num) (by norm_num) (by norm_num)
  have h_m4 : Iv.mem ⟨(215206896871 / 1250000000000 : ℚ), (17216864425767 / 100000000000000 : ℚ)⟩ ((1 / 10 : ℝ) * (ti3⁻¹)) := Iv.mem_mul_pp h_c1 h_i3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i5 : Iv.mem ⟨(88173524932757 / 25000000000000 : ℚ), (352694647061641 / 100000000000000 : ℚ)⟩ (a3⁻¹) := Iv.mem_inv_pos_b hi_a3 (by norm_num) (by norm_num) (by norm_num)
  have h_m6 : Iv.mem ⟨(3036088109913 / 5000000000000 : ℚ), (60722959221541 / 100000000000000 : ℚ)⟩ (((1 / 10 : ℝ) * (ti3⁻¹)) * (a3⁻¹)) := Iv.mem_mul_pp h_m4 h_i5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s7 : Iv.mem ⟨(82783135574233 / 100000000000000 : ℚ), (1034793103129 / 1250000000000 : ℚ)⟩ ((1 : ℝ) - ((1 / 10 : ℝ) * (ti3⁻¹))) := Iv.mem_sub_b h_c3 h_m4 (by norm_num) (by norm_num)
  have h_m8 : Iv.mem ⟨(-3916445573193 / 25000000000000 : ℚ), (-3133122140609 / 20000000000000 : ℚ)⟩ (((1 : ℝ) - ((1 / 10 : ℝ) * (ti3⁻¹))) * da3) := Iv.mem_mul_pn h_s7 hi_da3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m9 : Iv.mem ⟨(-3916445573193 / 12500000000000 : ℚ), (-3133122140609 / 10000000000000 : ℚ)⟩ ((((1 : ℝ) - ((1 / 10 : ℝ) * (ti3⁻¹))) * da3) * (2 : ℝ)) := Iv.mem_mul_np h_m8 h_c2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i10 : Iv.mem ⟨(25996367802929 / 12500000000000 : ℚ), (207975504990727 / 100000000000000 : ℚ)⟩ (tau3⁻¹) := Iv.mem_inv_pos_b hi_tau3 (by norm_num) (by norm_num) (by norm_num)
  have h_m11 : Iv.mem ⟨(-65161979668281 / 100000000000000 : ℚ), (-65159836431017 / 100000000000000 : ℚ)⟩ (((((1 : ℝ) - ((1 / 10 : ℝ) * (ti3⁻¹))) * da3) * (2 : ℝ)) * (tau3⁻¹)) := Iv.mem_mul_np h_m9 h_i10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a12 : Iv.mem ⟨(-4440217470021 / 100000000000000 : ℚ), (-1109219302369 / 25000000000000 : ℚ)⟩ ((((1 / 10 : ℝ) * (ti3⁻¹)) * (a3⁻¹)) + (((((1 : ℝ) - ((1 / 10 : ℝ) * (ti3⁻¹))) * da3) * (2 : ℝ)) * (tau3⁻¹))) := Iv.mem_add_b h_m6 h_m11 (by norm_num) (by norm_num)
  have h_a13 : Iv.mem ⟨(1058082585497 / 1000000000000 : ℚ), (105808364035607 / 100000000000000 : ℚ)⟩ ((1 : ℝ) + kap) := Iv.mem_add_b h_c3 hi_kap (by norm_num) (by norm_num)
  have h_i14 : Iv.mem ⟨(172165517496803 / 100000000000000 : ℚ), (172168644257669 / 100000000000000 : ℚ)⟩ (ti3⁻¹) := Iv.mem_inv_pos_b hi_ti3 (by norm_num) (by norm_num) (by norm_num)
  have h_m15 : Iv.mem ⟨(91082667943223 / 50000000000000 : ℚ), (45542206467831 / 25000000000000 : ℚ)⟩ (((1 : ℝ) + kap) * (ti3⁻¹)) := Iv.mem_mul_pp h_a13 h_i14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m16 : Iv.mem ⟨(-94619049 / 250000000 : ℚ), (-9461837 / 25000000 : ℚ)⟩ ((2 : ℝ) * da3) := Iv.mem_mul_pn h_c2 hi_da3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i17 : Iv.mem ⟨(172165517496803 / 100000000000000 : ℚ), (172168644257669 / 100000000000000 : ℚ)⟩ (ti3⁻¹) := Iv.mem_inv_pos_b hi_ti3 (by norm_num) (by norm_num) (by norm_num)
  have h_m18 : Iv.mem ⟨(-203630417341 / 312500000000 : ℚ), (-13032016508603 / 20000000000000 : ℚ)⟩ (((2 : ℝ) * da3) * (ti3⁻¹)) := Iv.mem_mul_np h_m16 h_i17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s19 : Iv.mem ⟨(-15181214084911 / 25000000000000 : ℚ), (-30359932536497 / 50000000000000 : ℚ)⟩ ((((2 : ℝ) * da3) * (ti3⁻¹)) - ((((1 / 10 : ℝ) * (ti3⁻¹)) * (a3⁻¹)) + (((((1 : ℝ) - ((1 / 10 : ℝ) * (ti3⁻¹))) * da3) * (2 : ℝ)) * (tau3⁻¹)))) := Iv.mem_sub_b h_m18 h_a12 (by norm_num) (by norm_num)
  have h_m20 : Iv.mem ⟨(11490429319653 / 100000000000000 : ℚ), (5745728157519 / 50000000000000 : ℚ)⟩ (((((2 : ℝ) * da3) * (ti3⁻¹)) - ((((1 / 10 : ℝ) * (ti3⁻¹)) * (a3⁻¹)) + (((((1 : ℝ) - ((1 / 10 : ℝ) * (ti3⁻¹))) * da3) * (2 : ℝ)) * (tau3⁻¹)))) * da3) := Iv.mem_mul_nn h_s19 hi_da3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h_m2, h_m4, h_m6, h_a12, h_m15, h_s19, h_m20⟩

set_option maxHeartbeats 800000 in
private lemma s2p_s3 (da3 : ℝ) (ti2 : ℝ) (lam3 : ℝ) (V3 : ℝ) (cu : ℝ) (cv : ℝ)
    (hi_da3 : Iv.mem ⟨(-94619049 / 500000000 : ℚ), (-9461837 / 50000000 : ℚ)⟩ da3)
    (hi_ti2 : Iv.mem ⟨(12730119185961 / 25000000000000 : ℚ), (12730357202283 / 25000000000000 : ℚ)⟩ ti2)
    (hi_lam3 : Iv.mem ⟨(-4440217470021 / 100000000000000 : ℚ), (-1109219302369 / 25000000000000 : ℚ)⟩ lam3)
    (hi_V3 : Iv.mem ⟨(91082667943223 / 50000000000000 : ℚ), (45542206467831 / 25000000000000 : ℚ)⟩ V3)
    (hi_cu : Iv.mem ⟨(-15181214084911 / 25000000000000 : ℚ), (-30359932536497 / 50000000000000 : ℚ)⟩ cu)
    (hi_cv : Iv.mem ⟨(11490429319653 / 100000000000000 : ℚ), (5745728157519 / 50000000000000 : ℚ)⟩ cv) :
    Iv.mem ⟨(1278023611 / 625000000000 : ℚ), (204875879003 / 100000000000000 : ℚ)⟩ (((V3 + (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹)))) * ((lam3 ^ 2) * (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹)))) - ((lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹)))) ^ 2)) ∧
    Iv.mem ⟨(1712523318377 / 3125000000000 : ℚ), (54988753450151 / 100000000000000 : ℚ)⟩ (((lam3 ^ 2) * (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹))) * ((((V3 + (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹)))) * ((lam3 ^ 2) * (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹)))) - ((lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹)))) ^ 2))⁻¹)) ∧
    Iv.mem ⟨(-752031668738963 / 100000000000000 : ℚ), (-149992607745151 / 20000000000000 : ℚ)⟩ ((-(lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹))))) * ((((V3 + (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹)))) * ((lam3 ^ 2) * (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹)))) - ((lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹)))) ^ 2))⁻¹)) ∧
    Iv.mem ⟨(19835684350342643 / 20000000000000 : ℚ), (49686018705690163 / 50000000000000 : ℚ)⟩ ((V3 + (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹)))) * ((((V3 + (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹)))) * ((lam3 ^ 2) * (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹)))) - ((lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹)))) ^ 2))⁻¹)) := by
  have h_c1 : Iv.mem ⟨(2 : ℚ), (2 : ℚ)⟩ (2 : ℝ) := Iv.mem_pt_r (2 : ℚ) (2 : ℝ) (by push_cast; norm_num)
  have h_q1 : Iv.mem ⟨(1320299659499 / 100000000000000 : ℚ), (264107136481 / 20000000000000 : ℚ)⟩ (cv ^ 2) := Iv.mem_sq_nn hi_cv (by norm_num) (by norm_num) (by norm_num)
  have h_i2 : Iv.mem ⟨(98190489091369 / 50000000000000 : ℚ), (196384649937689 / 100000000000000 : ℚ)⟩ (ti2⁻¹) := Iv.mem_inv_pos_b hi_ti2 (by norm_num) (by norm_num) (by norm_num)
  have h_m3 : Iv.mem ⟨(2592817386267 / 100000000000000 : ℚ), (1296664688597 / 50000000000000 : ℚ)⟩ ((cv ^ 2) * (ti2⁻¹)) := Iv.mem_mul_pp h_q1 h_i2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_q4 : Iv.mem ⟨(1474760805793 / 4000000000000 : ℚ), (7375016354941 / 20000000000000 : ℚ)⟩ (cu ^ 2) := Iv.mem_sq_np hi_cu (by norm_num) (by norm_num) (by norm_num)
  have h_i5 : Iv.mem ⟨(1 / 2 : ℚ), (1 / 2 : ℚ)⟩ ((2 : ℝ)⁻¹) := Iv.mem_inv_pos_b h_c1 (by norm_num) (by norm_num) (by norm_num)
  have h_m6 : Iv.mem ⟨(4608627518103 / 25000000000000 : ℚ), (18437540887353 / 100000000000000 : ℚ)⟩ ((cu ^ 2) * ((2 : ℝ)⁻¹)) := Iv.mem_mul_pp h_q4 h_i5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a7 : Iv.mem ⟨(21027327458679 / 100000000000000 : ℚ), (21030870264547 / 100000000000000 : ℚ)⟩ (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹))) := Iv.mem_add_b h_m3 h_m6 (by norm_num) (by norm_num)
  have h_q8 : Iv.mem ⟨(196858793719 / 100000000000000 : ℚ), (197155311811 / 100000000000000 : ℚ)⟩ (lam3 ^ 2) := Iv.mem_sq_np hi_lam3 (by norm_num) (by norm_num) (by norm_num)
  have h_q9 : Iv.mem ⟨(1790527188291 / 50000000000000 : ℚ), (1790552886733 / 50000000000000 : ℚ)⟩ (da3 ^ 2) := Iv.mem_sq_np hi_da3 (by norm_num) (by norm_num) (by norm_num)
  have h_i10 : Iv.mem ⟨(98190489091369 / 50000000000000 : ℚ), (196384649937689 / 100000000000000 : ℚ)⟩ (ti2⁻¹) := Iv.mem_inv_pos_b hi_ti2 (by norm_num) (by norm_num) (by norm_num)
  have h_m11 : Iv.mem ⟨(7032509613987 / 100000000000000 : ℚ), (10988659433 / 156250000000 : ℚ)⟩ ((da3 ^ 2) * (ti2⁻¹)) := Iv.mem_mul_pp h_q9 h_i10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i12 : Iv.mem ⟨(1 / 2 : ℚ), (1 / 2 : ℚ)⟩ ((2 : ℝ)⁻¹) := Iv.mem_inv_pos_b h_c1 (by norm_num) (by norm_num) (by norm_num)
  have h_a13 : Iv.mem ⟨(57032509613987 / 100000000000000 : ℚ), (89113659433 / 156250000000 : ℚ)⟩ (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹)) := Iv.mem_add_b h_m11 h_i12 (by norm_num) (by norm_num)
  have h_m14 : Iv.mem ⟨(112273510453 / 100000000000000 : ℚ), (56221540199 / 50000000000000 : ℚ)⟩ ((lam3 ^ 2) * (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹))) := Iv.mem_mul_pp h_q8 h_a13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m15 : Iv.mem ⟨(-543655334077 / 25000000000000 : ℚ), (-2174411385651 / 100000000000000 : ℚ)⟩ (da3 * cv) := Iv.mem_mul_np hi_da3 hi_cv (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i16 : Iv.mem ⟨(98190489091369 / 50000000000000 : ℚ), (196384649937689 / 100000000000000 : ℚ)⟩ (ti2⁻¹) := Iv.mem_inv_pos_b hi_ti2 (by norm_num) (by norm_num) (by norm_num)
  have h_m17 : Iv.mem ⟨(-4270622498779 / 100000000000000 : ℚ), (-2135065174429 / 50000000000000 : ℚ)⟩ ((da3 * cv) * (ti2⁻¹)) := Iv.mem_mul_np h_m15 h_i16 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i18 : Iv.mem ⟨(1 / 2 : ℚ), (1 / 2 : ℚ)⟩ ((2 : ℝ)⁻¹) := Iv.mem_inv_pos_b h_c1 (by norm_num) (by norm_num) (by norm_num)
  have h_m19 : Iv.mem ⟨(-15181214084911 / 50000000000000 : ℚ), (-30359932536497 / 100000000000000 : ℚ)⟩ (cu * ((2 : ℝ)⁻¹)) := Iv.mem_mul_np hi_cu h_i18 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a20 : Iv.mem ⟨(-34633050668601 / 100000000000000 : ℚ), (-6926012577071 / 20000000000000 : ℚ)⟩ (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹))) := Iv.mem_add_b h_m17 h_m19 (by norm_num) (by norm_num)
  have h_m21 : Iv.mem ⟨(1536493367787 / 100000000000000 : ℚ), (1537782766189 / 100000000000000 : ℚ)⟩ (lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹)))) := Iv.mem_mul_nn hi_lam3 h_a20 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a22 : Iv.mem ⟨(1625541306761 / 800000000000 : ℚ), (203199696135871 / 100000000000000 : ℚ)⟩ (V3 + (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹)))) := Iv.mem_add_b hi_V3 h_a7 (by norm_num) (by norm_num)
  have h_m23 : Iv.mem ⟨(5703288403 / 2500000000000 : ℚ), (45696799539 / 20000000000000 : ℚ)⟩ ((V3 + (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹)))) * ((lam3 ^ 2) * (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹)))) := Iv.mem_mul_pp h_a22 h_m14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_q24 : Iv.mem ⟨(5902029673 / 25000000000000 : ℚ), (591193959 / 2500000000000 : ℚ)⟩ ((lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹)))) ^ 2) := Iv.mem_sq_nn h_m21 (by norm_num) (by norm_num) (by norm_num)
  have h_s25 : Iv.mem ⟨(1278023611 / 625000000000 : ℚ), (204875879003 / 100000000000000 : ℚ)⟩ (((V3 + (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹)))) * ((lam3 ^ 2) * (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹)))) - ((lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹)))) ^ 2)) := Iv.mem_sub_b h_m23 h_q24 (by norm_num) (by norm_num)
  have h_i26 : Iv.mem ⟨(48810040736194083 / 100000000000000 : ℚ), (48903634848417523 / 100000000000000 : ℚ)⟩ ((((V3 + (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹)))) * ((lam3 ^ 2) * (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹)))) - ((lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹)))) ^ 2))⁻¹) := Iv.mem_inv_pos_b h_s25 (by norm_num) (by norm_num) (by norm_num)
  have h_m27 : Iv.mem ⟨(1712523318377 / 3125000000000 : ℚ), (54988753450151 / 100000000000000 : ℚ)⟩ (((lam3 ^ 2) * (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹))) * ((((V3 + (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹)))) * ((lam3 ^ 2) * (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹)))) - ((lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹)))) ^ 2))⁻¹)) := Iv.mem_mul_pp h_m14 h_i26 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_n28 : Iv.mem ⟨(-1537782766189 / 100000000000000 : ℚ), (-1536493367787 / 100000000000000 : ℚ)⟩ (-(lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹))))) := Iv.mem_neg_b h_m21 (by norm_num) (by norm_num)
  have h_m29 : Iv.mem ⟨(-752031668738963 / 100000000000000 : ℚ), (-149992607745151 / 20000000000000 : ℚ)⟩ ((-(lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹))))) * ((((V3 + (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹)))) * ((lam3 ^ 2) * (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹)))) - ((lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹)))) ^ 2))⁻¹)) := Iv.mem_mul_np h_n28 h_i26 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m30 : Iv.mem ⟨(19835684350342643 / 20000000000000 : ℚ), (49686018705690163 / 50000000000000 : ℚ)⟩ ((V3 + (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹)))) * ((((V3 + (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹)))) * ((lam3 ^ 2) * (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹)))) - ((lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹)))) ^ 2))⁻¹)) := Iv.mem_mul_pp h_a22 h_i26 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h_s25, h_m27, h_m29, h_m30⟩

set_option maxHeartbeats 800000 in
private lemma s2p_s4 (a2 : ℝ) (da2 : ℝ) (tau2 : ℝ) (p3r : ℝ) (h201 : ℝ) (h211 : ℝ)
    (hi_a2 : Iv.mem ⟨(656623 / 1250000 : ℚ), (26264971 / 50000000 : ℚ)⟩ a2)
    (hi_da2 : Iv.mem ⟨(129591409 / 500000000 : ℚ), (129593719 / 500000000 : ℚ)⟩ da2)
    (hi_tau2 : Iv.mem ⟨(10230119185961 / 25000000000000 : ℚ), (10230357202283 / 25000000000000 : ℚ)⟩ tau2)
    (hi_p3r : Iv.mem ⟨(3036088109913 / 5000000000000 : ℚ), (60722959221541 / 100000000000000 : ℚ)⟩ p3r)
    (hi_h201 : Iv.mem ⟨(-752031668738963 / 100000000000000 : ℚ), (-149992607745151 / 20000000000000 : ℚ)⟩ h201)
    (hi_h211 : Iv.mem ⟨(19835684350342643 / 20000000000000 : ℚ), (49686018705690163 / 50000000000000 : ℚ)⟩ h211) :
    Iv.mem ⟨(577713649589 / 2000000000000 : ℚ), (28999341702171 / 100000000000000 : ℚ)⟩ ((a2 * (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹))) * (h211⁻¹)) ∧
    Iv.mem ⟨(54988986051897 / 100000000000000 : ℚ), (5520546360349 / 10000000000000 : ℚ)⟩ (((a2 * (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹))) * (h211⁻¹)) * (a2⁻¹)) ∧
    Iv.mem ⟨(72463965581069 / 50000000000000 : ℚ), (145292086389687 / 100000000000000 : ℚ)⟩ ((((a2 * (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹))) * (h211⁻¹)) * (a2⁻¹)) + (((((1 : ℝ) - ((a2 * (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹))) * (h211⁻¹))) * da2) * (2 : ℝ)) * (tau2⁻¹))) := by
  have h_c1 : Iv.mem ⟨(9 / 10 : ℚ), (9 / 10 : ℚ)⟩ (9 / 10 : ℝ) := Iv.mem_pt_r (9 / 10 : ℚ) (9 / 10 : ℝ) (by push_cast; norm_num)
  have h_c2 : Iv.mem ⟨(3 : ℚ), (3 : ℚ)⟩ (3 : ℝ) := Iv.mem_pt_r (3 : ℚ) (3 : ℝ) (by push_cast; norm_num)
  have h_c3 : Iv.mem ⟨(2 : ℚ), (2 : ℚ)⟩ (2 : ℝ) := Iv.mem_pt_r (2 : ℚ) (2 : ℝ) (by push_cast; norm_num)
  have h_c4 : Iv.mem ⟨(1 : ℚ), (1 : ℚ)⟩ (1 : ℝ) := Iv.mem_pt_r (1 : ℚ) (1 : ℝ) (by push_cast; norm_num)
  have h_s1 : Iv.mem ⟨(9992838479043897 / 10000000000000 : ℚ), (100124069080119289 / 100000000000000 : ℚ)⟩ (h211 - h201) := Iv.mem_sub_b hi_h211 hi_h201 (by norm_num) (by norm_num)
  have h_m2 : Iv.mem ⟨(27324792989217 / 50000000000000 : ℚ), (54650663299387 / 100000000000000 : ℚ)⟩ ((9 / 10 : ℝ) * p3r) := Iv.mem_mul_pp h_c1 hi_p3r (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m3 : Iv.mem ⟨(54610448562911309 / 100000000000000 : ℚ), (1367961696865541 / 2500000000000 : ℚ)⟩ ((h211 - h201) * ((9 / 10 : ℝ) * p3r)) := Iv.mem_mul_pp h_s1 h_m2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i4 : Iv.mem ⟨(33333333333333 / 100000000000000 : ℚ), (16666666666667 / 50000000000000 : ℚ)⟩ ((3 : ℝ)⁻¹) := Iv.mem_inv_pos_b h_c2 (by norm_num) (by norm_num) (by norm_num)
  have h_a5 : Iv.mem ⟨(27321890948122321 / 50000000000000 : ℚ), (27375900603977487 / 50000000000000 : ℚ)⟩ (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹)) := Iv.mem_add_b h_m3 h_i4 (by norm_num) (by norm_num)
  have h_m6 : Iv.mem ⟨(7176072800011569 / 25000000000000 : ℚ), (898784044327939 / 3125000000000 : ℚ)⟩ (a2 * (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹))) := Iv.mem_mul_pp hi_a2 h_a5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i7 : Iv.mem ⟨(50315965439 / 50000000000000 : ℚ), (12603548009 / 12500000000000 : ℚ)⟩ (h211⁻¹) := Iv.mem_inv_pos_b hi_h211 (by norm_num) (by norm_num) (by norm_num)
  have h_m8 : Iv.mem ⟨(577713649589 / 2000000000000 : ℚ), (28999341702171 / 100000000000000 : ℚ)⟩ ((a2 * (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹))) * (h211⁻¹)) := Iv.mem_mul_pp h_m6 h_i7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i9 : Iv.mem ⟨(95183809645173 / 50000000000000 : ℚ), (23795998617167 / 12500000000000 : ℚ)⟩ (a2⁻¹) := Iv.mem_inv_pos_b hi_a2 (by norm_num) (by norm_num) (by norm_num)
  have h_m10 : Iv.mem ⟨(54988986051897 / 100000000000000 : ℚ), (5520546360349 / 10000000000000 : ℚ)⟩ (((a2 * (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹))) * (h211⁻¹)) * (a2⁻¹)) := Iv.mem_mul_pp h_m8 h_i9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s11 : Iv.mem ⟨(71000658297829 / 100000000000000 : ℚ), (1422286350411 / 2000000000000 : ℚ)⟩ ((1 : ℝ) - ((a2 * (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹))) * (h211⁻¹))) := Iv.mem_sub_b h_c4 h_m8 (by norm_num) (by norm_num)
  have h_m12 : Iv.mem ⟨(9201075348743 / 50000000000000 : ℚ), (1843193776327 / 10000000000000 : ℚ)⟩ (((1 : ℝ) - ((a2 * (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹))) * (h211⁻¹))) * da2) := Iv.mem_mul_pp h_s11 hi_da2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m13 : Iv.mem ⟨(9201075348743 / 25000000000000 : ℚ), (1843193776327 / 5000000000000 : ℚ)⟩ ((((1 : ℝ) - ((a2 * (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹))) * (h211⁻¹))) * da2) * (2 : ℝ)) := Iv.mem_mul_pp h_m12 h_c3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i14 : Iv.mem ⟨(122185371955639 / 50000000000000 : ℚ), (61094107374399 / 25000000000000 : ℚ)⟩ (tau2⁻¹) := Iv.mem_inv_pos_b hi_tau2 (by norm_num) (by norm_num) (by norm_num)
  have h_m15 : Iv.mem ⟨(89938945110241 / 100000000000000 : ℚ), (90086622786197 / 100000000000000 : ℚ)⟩ (((((1 : ℝ) - ((a2 * (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹))) * (h211⁻¹))) * da2) * (2 : ℝ)) * (tau2⁻¹)) := Iv.mem_mul_pp h_m13 h_i14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a16 : Iv.mem ⟨(72463965581069 / 50000000000000 : ℚ), (145292086389687 / 100000000000000 : ℚ)⟩ ((((a2 * (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹))) * (h211⁻¹)) * (a2⁻¹)) + (((((1 : ℝ) - ((a2 * (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹))) * (h211⁻¹))) * da2) * (2 : ℝ)) * (tau2⁻¹))) := Iv.mem_add_b h_m10 h_m15 (by norm_num) (by norm_num)
  exact ⟨h_m8, h_m10, h_a16⟩

set_option maxHeartbeats 800000 in
private lemma s2p_s5 (a2 : ℝ) (da2 : ℝ) (da3 : ℝ) (tau2 : ℝ) (ti2 : ℝ) (lam3 : ℝ) (p3r : ℝ) (p2r : ℝ)
    (hi_a2 : Iv.mem ⟨(656623 / 1250000 : ℚ), (26264971 / 50000000 : ℚ)⟩ a2)
    (hi_da2 : Iv.mem ⟨(129591409 / 500000000 : ℚ), (129593719 / 500000000 : ℚ)⟩ da2)
    (hi_da3 : Iv.mem ⟨(-94619049 / 500000000 : ℚ), (-9461837 / 50000000 : ℚ)⟩ da3)
    (hi_tau2 : Iv.mem ⟨(10230119185961 / 25000000000000 : ℚ), (10230357202283 / 25000000000000 : ℚ)⟩ tau2)
    (hi_ti2 : Iv.mem ⟨(12730119185961 / 25000000000000 : ℚ), (12730357202283 / 25000000000000 : ℚ)⟩ ti2)
    (hi_lam3 : Iv.mem ⟨(-4440217470021 / 100000000000000 : ℚ), (-1109219302369 / 25000000000000 : ℚ)⟩ lam3)
    (hi_p3r : Iv.mem ⟨(3036088109913 / 5000000000000 : ℚ), (60722959221541 / 100000000000000 : ℚ)⟩ p3r)
    (hi_p2r : Iv.mem ⟨(54988986051897 / 100000000000000 : ℚ), (5520546360349 / 10000000000000 : ℚ)⟩ p2r) :
    Iv.mem ⟨(49579870845633 / 50000000000000 : ℚ), (99160379821099 / 100000000000000 : ℚ)⟩ ((1 : ℝ) - (lam3 * da3)) ∧
    Iv.mem ⟨(-54650663299387 / 100000000000000 : ℚ), (-27324792989217 / 50000000000000 : ℚ)⟩ (-((9 / 10 : ℝ) * p3r)) ∧
    Iv.mem ⟨(839620178901 / 100000000000000 : ℚ), (420129154367 / 50000000000000 : ℚ)⟩ (lam3 * da3) ∧
    Iv.mem ⟨(-17371175783 / 3125000000000 : ℚ), (-33832275251 / 10000000000000 : ℚ)⟩ (((9 / 10 : ℝ) * p3r) - p2r) ∧
    Iv.mem ⟨(-24881450684143 / 100000000000000 : ℚ), (-24872527527609 / 100000000000000 : ℚ)⟩ ((((2 : ℝ) * da2) * (ti2⁻¹)) - (((2 : ℝ) * da2) * (tau2⁻¹))) ∧
    Iv.mem ⟨(-6448959456547 / 100000000000000 : ℚ), (-1611632943847 / 25000000000000 : ℚ)⟩ (da2 * ((((2 : ℝ) * da2) * (ti2⁻¹)) - (((2 : ℝ) * da2) * (tau2⁻¹)))) ∧
    Iv.mem ⟨(16727902095331 / 50000000000000 : ℚ), (33458667712743 / 100000000000000 : ℚ)⟩ ((1 : ℝ) - (((a2 * (2 : ℝ)) * da2) * (tau2⁻¹))) := by
  have h_c1 : Iv.mem ⟨(9 / 10 : ℚ), (9 / 10 : ℚ)⟩ (9 / 10 : ℝ) := Iv.mem_pt_r (9 / 10 : ℚ) (9 / 10 : ℝ) (by push_cast; norm_num)
  have h_c2 : Iv.mem ⟨(2 : ℚ), (2 : ℚ)⟩ (2 : ℝ) := Iv.mem_pt_r (2 : ℚ) (2 : ℝ) (by push_cast; norm_num)
  have h_c3 : Iv.mem ⟨(1 : ℚ), (1 : ℚ)⟩ (1 : ℝ) := Iv.mem_pt_r (1 : ℚ) (1 : ℝ) (by push_cast; norm_num)
  have h_m1 : Iv.mem ⟨(839620178901 / 100000000000000 : ℚ), (420129154367 / 50000000000000 : ℚ)⟩ (lam3 * da3) := Iv.mem_mul_nn hi_lam3 hi_da3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s2 : Iv.mem ⟨(49579870845633 / 50000000000000 : ℚ), (99160379821099 / 100000000000000 : ℚ)⟩ ((1 : ℝ) - (lam3 * da3)) := Iv.mem_sub_b h_c3 h_m1 (by norm_num) (by norm_num)
  have h_m3 : Iv.mem ⟨(27324792989217 / 50000000000000 : ℚ), (54650663299387 / 100000000000000 : ℚ)⟩ ((9 / 10 : ℝ) * p3r) := Iv.mem_mul_pp h_c1 hi_p3r (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_n4 : Iv.mem ⟨(-54650663299387 / 100000000000000 : ℚ), (-27324792989217 / 50000000000000 : ℚ)⟩ (-((9 / 10 : ℝ) * p3r)) := Iv.mem_neg_b h_m3 (by norm_num) (by norm_num)
  have h_m5 : Iv.mem ⟨(839620178901 / 100000000000000 : ℚ), (420129154367 / 50000000000000 : ℚ)⟩ (lam3 * da3) := Iv.mem_mul_nn hi_lam3 hi_da3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m6 : Iv.mem ⟨(27324792989217 / 50000000000000 : ℚ), (54650663299387 / 100000000000000 : ℚ)⟩ ((9 / 10 : ℝ) * p3r) := Iv.mem_mul_pp h_c1 hi_p3r (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s7 : Iv.mem ⟨(-17371175783 / 3125000000000 : ℚ), (-33832275251 / 10000000000000 : ℚ)⟩ (((9 / 10 : ℝ) * p3r) - p2r) := Iv.mem_sub_b h_m6 hi_p2r (by norm_num) (by norm_num)
  have h_m8 : Iv.mem ⟨(129591409 / 250000000 : ℚ), (129593719 / 250000000 : ℚ)⟩ ((2 : ℝ) * da2) := Iv.mem_mul_pp h_c2 hi_da2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i9 : Iv.mem ⟨(98190489091369 / 50000000000000 : ℚ), (196384649937689 / 100000000000000 : ℚ)⟩ (ti2⁻¹) := Iv.mem_inv_pos_b hi_ti2 (by norm_num) (by norm_num) (by norm_num)
  have h_m10 : Iv.mem ⟨(101797150653997 / 100000000000000 : ℚ), (101800868559753 / 100000000000000 : ℚ)⟩ (((2 : ℝ) * da2) * (ti2⁻¹)) := Iv.mem_mul_pp h_m8 h_i9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m11 : Iv.mem ⟨(129591409 / 250000000 : ℚ), (129593719 / 250000000 : ℚ)⟩ ((2 : ℝ) * da2) := Iv.mem_mul_pp h_c2 hi_da2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i12 : Iv.mem ⟨(122185371955639 / 50000000000000 : ℚ), (61094107374399 / 25000000000000 : ℚ)⟩ (tau2⁻¹) := Iv.mem_inv_pos_b hi_tau2 (by norm_num) (by norm_num) (by norm_num)
  have h_m13 : Iv.mem ⟨(63336698043681 / 50000000000000 : ℚ), (6333930066907 / 5000000000000 : ℚ)⟩ (((2 : ℝ) * da2) * (tau2⁻¹)) := Iv.mem_mul_pp h_m11 h_i12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s14 : Iv.mem ⟨(-24881450684143 / 100000000000000 : ℚ), (-24872527527609 / 100000000000000 : ℚ)⟩ ((((2 : ℝ) * da2) * (ti2⁻¹)) - (((2 : ℝ) * da2) * (tau2⁻¹))) := Iv.mem_sub_b h_m10 h_m13 (by norm_num) (by norm_num)
  have h_m15 : Iv.mem ⟨(-6448959456547 / 100000000000000 : ℚ), (-1611632943847 / 25000000000000 : ℚ)⟩ (da2 * ((((2 : ℝ) * da2) * (ti2⁻¹)) - (((2 : ℝ) * da2) * (tau2⁻¹)))) := Iv.mem_mul_pn hi_da2 h_s14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m16 : Iv.mem ⟨(656623 / 625000 : ℚ), (26264971 / 25000000 : ℚ)⟩ (a2 * (2 : ℝ)) := Iv.mem_mul_pp hi_a2 h_c2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m17 : Iv.mem ⟨(13614831960289 / 50000000000000 : ℚ), (13615101085269 / 50000000000000 : ℚ)⟩ ((a2 * (2 : ℝ)) * da2) := Iv.mem_mul_pp h_m16 hi_da2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i18 : Iv.mem ⟨(122185371955639 / 50000000000000 : ℚ), (61094107374399 / 25000000000000 : ℚ)⟩ (tau2⁻¹) := Iv.mem_inv_pos_b hi_tau2 (by norm_num) (by norm_num) (by norm_num)
  have h_m19 : Iv.mem ⟨(66541332287257 / 100000000000000 : ℚ), (33272097904669 / 50000000000000 : ℚ)⟩ (((a2 * (2 : ℝ)) * da2) * (tau2⁻¹)) := Iv.mem_mul_pp h_m17 h_i18 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s20 : Iv.mem ⟨(16727902095331 / 50000000000000 : ℚ), (33458667712743 / 100000000000000 : ℚ)⟩ ((1 : ℝ) - (((a2 * (2 : ℝ)) * da2) * (tau2⁻¹))) := Iv.mem_sub_b h_c3 h_m19 (by norm_num) (by norm_num)
  exact ⟨h_s2, h_n4, h_m5, h_s7, h_s14, h_m15, h_s20⟩

set_option maxHeartbeats 800000 in
private lemma s2p_s6 (da2 : ℝ) (m00 : ℝ) (m01 : ℝ) (m10 : ℝ) (m11 : ℝ) (kud : ℝ) (kvd : ℝ) (zfac : ℝ)
    (hi_da2 : Iv.mem ⟨(129591409 / 500000000 : ℚ), (129593719 / 500000000 : ℚ)⟩ da2)
    (hi_m00 : Iv.mem ⟨(49579870845633 / 50000000000000 : ℚ), (99160379821099 / 100000000000000 : ℚ)⟩ m00)
    (hi_m01 : Iv.mem ⟨(-54650663299387 / 100000000000000 : ℚ), (-27324792989217 / 50000000000000 : ℚ)⟩ m01)
    (hi_m10 : Iv.mem ⟨(839620178901 / 100000000000000 : ℚ), (420129154367 / 50000000000000 : ℚ)⟩ m10)
    (hi_m11 : Iv.mem ⟨(-17371175783 / 3125000000000 : ℚ), (-33832275251 / 10000000000000 : ℚ)⟩ m11)
    (hi_kud : Iv.mem ⟨(-24881450684143 / 100000000000000 : ℚ), (-24872527527609 / 100000000000000 : ℚ)⟩ kud)
    (hi_kvd : Iv.mem ⟨(-6448959456547 / 100000000000000 : ℚ), (-1611632943847 / 25000000000000 : ℚ)⟩ kvd)
    (hi_zfac : Iv.mem ⟨(16727902095331 / 50000000000000 : ℚ), (33458667712743 / 100000000000000 : ℚ)⟩ zfac) :
    Iv.mem ⟨(-34794232753 / 312500000000 : ℚ), (-11131122547103 / 100000000000000 : ℚ)⟩ ((m00 * kvd) + ((m01 * zfac) * da2)) ∧
    Iv.mem ⟨(-10739481209887 / 25000000000000 : ℚ), (-21473496262209 / 50000000000000 : ℚ)⟩ ((m00 * kud) + (m01 * zfac)) ∧
    Iv.mem ⟨(-20478798841 / 20000000000000 : ℚ), (-83462921319 / 100000000000000 : ℚ)⟩ ((m10 * kvd) + ((m11 * zfac) * da2)) ∧
    Iv.mem ⟨(-79011540833 / 20000000000000 : ℚ), (-40252919717 / 12500000000000 : ℚ)⟩ ((m10 * kud) + (m11 * zfac)) := by
  have h_m1 : Iv.mem ⟨(-6394812691621 / 100000000000000 : ℚ), (-159809106413 / 2500000000000 : ℚ)⟩ (m00 * kvd) := Iv.mem_mul_pn hi_m00 hi_kvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m2 : Iv.mem ⟨(-2285672979519 / 12500000000000 : ℚ), (-1142716154747 / 6250000000000 : ℚ)⟩ (m01 * zfac) := Iv.mem_mul_np hi_m01 hi_zfac (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m3 : Iv.mem ⟨(-4739341789339 / 100000000000000 : ℚ), (-4738758290583 / 100000000000000 : ℚ)⟩ ((m01 * zfac) * da2) := Iv.mem_mul_np h_m2 hi_da2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a4 : Iv.mem ⟨(-34794232753 / 312500000000 : ℚ), (-11131122547103 / 100000000000000 : ℚ)⟩ ((m00 * kvd) + ((m01 * zfac) * da2)) := Iv.mem_add_b h_m1 h_m3 (by norm_num) (by norm_num)
  have h_m5 : Iv.mem ⟨(-6168135250849 / 25000000000000 : ℚ), (-12331767024233 / 50000000000000 : ℚ)⟩ (m00 * kud) := Iv.mem_mul_pn hi_m00 hi_kud (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m6 : Iv.mem ⟨(-2285672979519 / 12500000000000 : ℚ), (-1142716154747 / 6250000000000 : ℚ)⟩ (m01 * zfac) := Iv.mem_mul_np hi_m01 hi_zfac (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a7 : Iv.mem ⟨(-10739481209887 / 25000000000000 : ℚ), (-21473496262209 / 50000000000000 : ℚ)⟩ ((m00 * kud) + (m01 * zfac)) := Iv.mem_add_b h_m5 h_m6 (by norm_num) (by norm_num)
  have h_m8 : Iv.mem ⟨(-54187917661 / 100000000000000 : ℚ), (-433011053 / 800000000000 : ℚ)⟩ (m10 * kvd) := Iv.mem_mul_pn hi_m10 hi_kvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m9 : Iv.mem ⟨(-185989247457 / 100000000000000 : ℚ), (-28297149403 / 25000000000000 : ℚ)⟩ (m11 * zfac) := Iv.mem_mul_np hi_m11 hi_zfac (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m10 : Iv.mem ⟨(-376609973 / 781250000000 : ℚ), (-14668269847 / 50000000000000 : ℚ)⟩ ((m11 * zfac) * da2) := Iv.mem_mul_np h_m9 hi_da2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a11 : Iv.mem ⟨(-20478798841 / 20000000000000 : ℚ), (-83462921319 / 100000000000000 : ℚ)⟩ ((m10 * kvd) + ((m11 * zfac) * da2)) := Iv.mem_add_b h_m8 h_m10 (by norm_num) (by norm_num)
  have h_m12 : Iv.mem ⟨(-52267114177 / 25000000000000 : ℚ), (-52208690031 / 25000000000000 : ℚ)⟩ (m10 * kud) := Iv.mem_mul_pn hi_m10 hi_kud (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m13 : Iv.mem ⟨(-185989247457 / 100000000000000 : ℚ), (-28297149403 / 25000000000000 : ℚ)⟩ (m11 * zfac) := Iv.mem_mul_np hi_m11 hi_zfac (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a14 : Iv.mem ⟨(-79011540833 / 20000000000000 : ℚ), (-40252919717 / 12500000000000 : ℚ)⟩ ((m10 * kud) + (m11 * zfac)) := Iv.mem_add_b h_m12 h_m13 (by norm_num) (by norm_num)
  exact ⟨h_a4, h_a7, h_a11, h_a14⟩

set_option maxHeartbeats 800000 in
private lemma s2p_s7 (ti1 : ℝ) (h200 : ℝ) (h201 : ℝ) (h211 : ℝ) (c00 : ℝ) (c01 : ℝ) (c10 : ℝ) (c11 : ℝ)
    (hi_ti1 : Iv.mem ⟨(3660676769 / 9765625000 : ℚ), (3748580320573 / 10000000000000 : ℚ)⟩ ti1)
    (hi_h200 : Iv.mem ⟨(1712523318377 / 3125000000000 : ℚ), (54988753450151 / 100000000000000 : ℚ)⟩ h200)
    (hi_h201 : Iv.mem ⟨(-752031668738963 / 100000000000000 : ℚ), (-149992607745151 / 20000000000000 : ℚ)⟩ h201)
    (hi_h211 : Iv.mem ⟨(19835684350342643 / 20000000000000 : ℚ), (49686018705690163 / 50000000000000 : ℚ)⟩ h211)
    (hi_c00 : Iv.mem ⟨(-34794232753 / 312500000000 : ℚ), (-11131122547103 / 100000000000000 : ℚ)⟩ c00)
    (hi_c01 : Iv.mem ⟨(-10739481209887 / 25000000000000 : ℚ), (-21473496262209 / 50000000000000 : ℚ)⟩ c01)
    (hi_c10 : Iv.mem ⟨(-20478798841 / 20000000000000 : ℚ), (-83462921319 / 100000000000000 : ℚ)⟩ c10)
    (hi_c11 : Iv.mem ⟨(-79011540833 / 20000000000000 : ℚ), (-40252919717 / 12500000000000 : ℚ)⟩ c11) :
    Iv.mem ⟨(38077630117647 / 100000000000000 : ℚ), (3811651133289 / 10000000000000 : ℚ)⟩ (ti1 + ((c00 * ((h200 * c00) + (h201 * c10))) + (c10 * ((h201 * c00) + (h211 * c10))))) ∧
    Iv.mem ⟨(285658914311 / 12500000000000 : ℚ), (304174348717 / 12500000000000 : ℚ)⟩ ((c00 * ((h200 * c01) + (h201 * c11))) + (c10 * ((h201 * c01) + (h211 * c11)))) ∧
    Iv.mem ⟨(104408608948849 / 50000000000000 : ℚ), (52347138048541 / 25000000000000 : ℚ)⟩ ((2 : ℝ) + ((c01 * ((h200 * c01) + (h201 * c11))) + (c11 * ((h201 * c01) + (h211 * c11))))) ∧
    Iv.mem ⟨(39726716875509 / 50000000000000 : ℚ), (15951877315411 / 20000000000000 : ℚ)⟩ (((ti1 + ((c00 * ((h200 * c00) + (h201 * c10))) + (c10 * ((h201 * c00) + (h211 * c10))))) * ((2 : ℝ) + ((c01 * ((h200 * c01) + (h201 * c11))) + (c11 * ((h201 * c01) + (h211 * c11)))))) - (((c00 * ((h200 * c01) + (h201 * c11))) + (c10 * ((h201 * c01) + (h211 * c11)))) ^ 2)) := by
  have h_c1 : Iv.mem ⟨(2 : ℚ), (2 : ℚ)⟩ (2 : ℝ) := Iv.mem_pt_r (2 : ℚ) (2 : ℝ) (by push_cast; norm_num)
  have h_m1 : Iv.mem ⟨(-1224506551259 / 20000000000000 : ℚ), (-152498455373 / 2500000000000 : ℚ)⟩ (h200 * c00) := Iv.mem_mul_pn hi_h200 hi_c00 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m2 : Iv.mem ⟨(625941060933 / 100000000000000 : ℚ), (770035263309 / 100000000000000 : ℚ)⟩ (h201 * c10) := Iv.mem_mul_nn hi_h201 hi_c10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a3 : Iv.mem ⟨(-2748295847681 / 50000000000000 : ℚ), (-5329902951611 / 100000000000000 : ℚ)⟩ ((h200 * c00) + (h201 * c10)) := Iv.mem_add_b h_m1 h_m2 (by norm_num) (by norm_num)
  have h_m4 : Iv.mem ⟨(-23622027377321 / 100000000000000 : ℚ), (-23535272368713 / 100000000000000 : ℚ)⟩ (h200 * c01) := Iv.mem_mul_pn hi_h200 hi_c01 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m5 : Iv.mem ⟨(2415056159083 / 100000000000000 : ℚ), (1485479522557 / 50000000000000 : ℚ)⟩ (h201 * c11) := Iv.mem_mul_nn hi_h201 hi_c11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a6 : Iv.mem ⟨(-10603485609119 / 50000000000000 : ℚ), (-20564313323599 / 100000000000000 : ℚ)⟩ ((h200 * c01) + (h201 * c11)) := Iv.mem_add_b h_m4 h_m5 (by norm_num) (by norm_num)
  have h_m7 : Iv.mem ⟨(83479304898541 / 100000000000000 : ℚ), (41866183871569 / 50000000000000 : ℚ)⟩ (h201 * c00) := Iv.mem_mul_nn hi_h201 hi_c00 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m8 : Iv.mem ⟨(-254377495571 / 250000000000 : ℚ), (-41388604056029 / 50000000000000 : ℚ)⟩ (h211 * c10) := Iv.mem_mul_pn hi_h211 hi_c10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a9 : Iv.mem ⟨(-18271693329859 / 100000000000000 : ℚ), (23878990777 / 2500000000000 : ℚ)⟩ ((h201 * c00) + (h211 * c10)) := Iv.mem_add_b h_m7 h_m8 (by norm_num) (by norm_num)
  have h_m10 : Iv.mem ⟨(40260821272181 / 12500000000000 : ℚ), (323057199026483 / 100000000000000 : ℚ)⟩ (h201 * c01) := Iv.mem_mul_nn hi_h201 hi_c01 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m11 : Iv.mem ⟨(-78515377915877 / 20000000000000 : ℚ), (-159688841937219 / 50000000000000 : ℚ)⟩ (h211 * c11) := Iv.mem_mul_pn hi_h211 hi_c11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a12 : Iv.mem ⟨(-70490319401937 / 100000000000000 : ℚ), (735903030409 / 20000000000000 : ℚ)⟩ ((h201 * c01) + (h211 * c11)) := Iv.mem_add_b h_m10 h_m11 (by norm_num) (by norm_num)
  have h_m13 : Iv.mem ⟨(118655605837 / 20000000000000 : ℚ), (12239980211 / 2000000000000 : ℚ)⟩ (c00 * ((h200 * c00) + (h201 * c10))) := Iv.mem_mul_nn hi_c00 h_a3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m14 : Iv.mem ⟨(-489013049 / 50000000000000 : ℚ), (1870911661 / 10000000000000 : ℚ)⟩ (c10 * ((h201 * c00) + (h211 * c10))) := Iv.mem_mul_b hi_c10 h_a9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a15 : Iv.mem ⟨(592300003087 / 100000000000000 : ℚ), (15767703179 / 2500000000000 : ℚ)⟩ ((c00 * ((h200 * c00) + (h201 * c10))) + (c10 * ((h201 * c00) + (h211 * c10)))) := Iv.mem_add_b h_m13 h_m14 (by norm_num) (by norm_num)
  have h_a16 : Iv.mem ⟨(38077630117647 / 100000000000000 : ℚ), (3811651133289 / 10000000000000 : ℚ)⟩ (ti1 + ((c00 * ((h200 * c00) + (h201 * c10))) + (c10 * ((h201 * c00) + (h211 * c10))))) := Iv.mem_add_b hi_ti1 h_a15 (by norm_num) (by norm_num)
  have h_m17 : Iv.mem ⟨(114451945851 / 5000000000000 : ℚ), (590304234043 / 25000000000000 : ℚ)⟩ (c00 * ((h200 * c01) + (h201 * c11))) := Iv.mem_mul_nn hi_c00 h_a6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m18 : Iv.mem ⟨(-941900633 / 25000000000000 : ℚ), (18044463391 / 25000000000000 : ℚ)⟩ (c10 * ((h201 * c01) + (h211 * c11))) := Iv.mem_mul_b hi_c10 h_a12 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a19 : Iv.mem ⟨(285658914311 / 12500000000000 : ℚ), (304174348717 / 12500000000000 : ℚ)⟩ ((c00 * ((h200 * c01) + (h201 * c11))) + (c10 * ((h201 * c01) + (h211 * c11)))) := Iv.mem_add_b h_m17 h_m18 (by norm_num) (by norm_num)
  have h_m20 : Iv.mem ⟨(8831754105783 / 100000000000000 : ℚ), (2277518689169 / 25000000000000 : ℚ)⟩ (c01 * ((h200 * c01) + (h201 * c11))) := Iv.mem_mul_nn hi_c01 h_a6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m21 : Iv.mem ⟨(-2907241617 / 20000000000000 : ℚ), (17404839843 / 6250000000000 : ℚ)⟩ (c11 * ((h201 * c01) + (h211 * c11))) := Iv.mem_mul_b hi_c11 h_a12 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a22 : Iv.mem ⟨(4408608948849 / 50000000000000 : ℚ), (2347138048541 / 25000000000000 : ℚ)⟩ ((c01 * ((h200 * c01) + (h201 * c11))) + (c11 * ((h201 * c01) + (h211 * c11)))) := Iv.mem_add_b h_m20 h_m21 (by norm_num) (by norm_num)
  have h_a23 : Iv.mem ⟨(104408608948849 / 50000000000000 : ℚ), (52347138048541 / 25000000000000 : ℚ)⟩ ((2 : ℝ) + ((c01 * ((h200 * c01) + (h201 * c11))) + (c11 * ((h201 * c01) + (h211 * c11))))) := Iv.mem_add_b h_c1 h_a22 (by norm_num) (by norm_num)
  have h_m24 : Iv.mem ⟨(39756323926523 / 50000000000000 : ℚ), (79811611226863 / 100000000000000 : ℚ)⟩ ((ti1 + ((c00 * ((h200 * c00) + (h201 * c10))) + (c10 * ((h201 * c00) + (h211 * c10))))) * ((2 : ℝ) + ((c01 * ((h200 * c01) + (h201 * c11))) + (c11 * ((h201 * c01) + (h211 * c11)))))) := Iv.mem_mul_pp h_a16 h_a23 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_q25 : Iv.mem ⟨(3264040613 / 6250000000000 : ℚ), (14803525507 / 25000000000000 : ℚ)⟩ (((c00 * ((h200 * c01) + (h201 * c11))) + (c10 * ((h201 * c01) + (h211 * c11)))) ^ 2) := Iv.mem_sq_nn h_a19 (by norm_num) (by norm_num) (by norm_num)
  have h_s26 : Iv.mem ⟨(39726716875509 / 50000000000000 : ℚ), (15951877315411 / 20000000000000 : ℚ)⟩ (((ti1 + ((c00 * ((h200 * c00) + (h201 * c10))) + (c10 * ((h201 * c00) + (h211 * c10))))) * ((2 : ℝ) + ((c01 * ((h200 * c01) + (h201 * c11))) + (c11 * ((h201 * c01) + (h211 * c11)))))) - (((c00 * ((h200 * c01) + (h201 * c11))) + (c10 * ((h201 * c01) + (h211 * c11)))) ^ 2)) := Iv.mem_sub_b h_m24 h_q25 (by norm_num) (by norm_num)
  exact ⟨h_a16, h_a19, h_a23, h_s26⟩

set_option maxHeartbeats 800000 in
private lemma s2p_s8 (da2 : ℝ) (lam2 : ℝ) (q00 : ℝ) (q01 : ℝ) (q11 : ℝ) (detQ1 : ℝ)
    (hi_da2 : Iv.mem ⟨(129591409 / 500000000 : ℚ), (129593719 / 500000000 : ℚ)⟩ da2)
    (hi_lam2 : Iv.mem ⟨(72463965581069 / 50000000000000 : ℚ), (145292086389687 / 100000000000000 : ℚ)⟩ lam2)
    (hi_q00 : Iv.mem ⟨(38077630117647 / 100000000000000 : ℚ), (3811651133289 / 10000000000000 : ℚ)⟩ q00)
    (hi_q01 : Iv.mem ⟨(285658914311 / 12500000000000 : ℚ), (304174348717 / 12500000000000 : ℚ)⟩ q01)
    (hi_q11 : Iv.mem ⟨(104408608948849 / 50000000000000 : ℚ), (52347138048541 / 25000000000000 : ℚ)⟩ q11)
    (hi_detQ1 : Iv.mem ⟨(39726716875509 / 50000000000000 : ℚ), (15951877315411 / 20000000000000 : ℚ)⟩ detQ1) :
    Iv.mem ⟨(93910107512441 / 100000000000000 : ℚ), (11884209612219 / 12500000000000 : ℚ)⟩ (((q11 * (lam2 * da2)) - (q01 * lam2)) * (detQ1⁻¹)) ∧
    Iv.mem ⟨(68040589221929 / 100000000000000 : ℚ), (68621152580377 / 100000000000000 : ℚ)⟩ ((((-q01) * (lam2 * da2)) + (q00 * lam2)) * (detQ1⁻¹)) ∧
    Iv.mem ⟨(133885111977121 / 100000000000000 : ℚ), (33875959725117 / 25000000000000 : ℚ)⟩ (((lam2 * da2) * (((q11 * (lam2 * da2)) - (q01 * lam2)) * (detQ1⁻¹))) + (lam2 * ((((-q01) * (lam2 * da2)) + (q00 * lam2)) * (detQ1⁻¹)))) ∧
    Iv.mem ⟨(73798647190691 / 100000000000000 : ℚ), (7469090365857 / 10000000000000 : ℚ)⟩ ((((lam2 * da2) * (((q11 * (lam2 * da2)) - (q01 * lam2)) * (detQ1⁻¹))) + (lam2 * ((((-q01) * (lam2 * da2)) + (q00 * lam2)) * (detQ1⁻¹))))⁻¹) := by
  have h_m1 : Iv.mem ⟨(4695353700689 / 12500000000000 : ℚ), (18828941816509 / 50000000000000 : ℚ)⟩ (lam2 * da2) := Iv.mem_mul_pp hi_lam2 hi_da2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i2 : Iv.mem ⟨(25075418528549 / 20000000000000 : ℚ), (62929942281267 / 50000000000000 : ℚ)⟩ (detQ1⁻¹) := Iv.mem_inv_pos_b hi_detQ1 (by norm_num) (by norm_num) (by norm_num)
  have h_m3 : Iv.mem ⟨(78437655745883 / 100000000000000 : ℚ), (3942564866307 / 5000000000000 : ℚ)⟩ (q11 * (lam2 * da2)) := Iv.mem_mul_pp hi_q11 h_m1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m4 : Iv.mem ⟨(3311996437529 / 100000000000000 : ℚ), (1767765030053 / 50000000000000 : ℚ)⟩ (q01 * lam2) := Iv.mem_mul_pp hi_q01 hi_lam2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s5 : Iv.mem ⟨(74902125685777 / 100000000000000 : ℚ), (75539300888611 / 100000000000000 : ℚ)⟩ ((q11 * (lam2 * da2)) - (q01 * lam2)) := Iv.mem_sub_b h_m3 h_m4 (by norm_num) (by norm_num)
  have h_m6 : Iv.mem ⟨(93910107512441 / 100000000000000 : ℚ), (11884209612219 / 12500000000000 : ℚ)⟩ (((q11 * (lam2 * da2)) - (q01 * lam2)) * (detQ1⁻¹)) := Iv.mem_mul_pp h_s5 h_i2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_n7 : Iv.mem ⟨(-304174348717 / 12500000000000 : ℚ), (-285658914311 / 12500000000000 : ℚ)⟩ (-q01) := Iv.mem_neg_b hi_q01 (by norm_num) (by norm_num)
  have h_m8 : Iv.mem ⟨(-916364978251 / 100000000000000 : ℚ), (-214603142471 / 25000000000000 : ℚ)⟩ ((-q01) * (lam2 * da2)) := Iv.mem_mul_np h_n7 h_m1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m9 : Iv.mem ⟨(13796280391269 / 25000000000000 : ℚ), (27690137287259 / 50000000000000 : ℚ)⟩ (q00 * lam2) := Iv.mem_mul_pp hi_q00 hi_lam2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a10 : Iv.mem ⟨(2170750263473 / 4000000000000 : ℚ), (27260931002317 / 50000000000000 : ℚ)⟩ (((-q01) * (lam2 * da2)) + (q00 * lam2)) := Iv.mem_add_b h_m8 h_m9 (by norm_num) (by norm_num)
  have h_m11 : Iv.mem ⟨(68040589221929 / 100000000000000 : ℚ), (68621152580377 / 100000000000000 : ℚ)⟩ ((((-q01) * (lam2 * da2)) + (q00 * lam2)) * (detQ1⁻¹)) := Iv.mem_mul_pp h_a10 h_i2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m12 : Iv.mem ⟨(35275293667251 / 100000000000000 : ℚ), (35802734611787 / 100000000000000 : ℚ)⟩ ((lam2 * da2) * (((q11 * (lam2 * da2)) - (q01 * lam2)) * (detQ1⁻¹))) := Iv.mem_mul_pp h_m1 h_m6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m13 : Iv.mem ⟨(9860981830987 / 10000000000000 : ℚ), (99701104288681 / 100000000000000 : ℚ)⟩ (lam2 * ((((-q01) * (lam2 * da2)) + (q00 * lam2)) * (detQ1⁻¹))) := Iv.mem_mul_pp hi_lam2 h_m11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a14 : Iv.mem ⟨(133885111977121 / 100000000000000 : ℚ), (33875959725117 / 25000000000000 : ℚ)⟩ (((lam2 * da2) * (((q11 * (lam2 * da2)) - (q01 * lam2)) * (detQ1⁻¹))) + (lam2 * ((((-q01) * (lam2 * da2)) + (q00 * lam2)) * (detQ1⁻¹)))) := Iv.mem_add_b h_m12 h_m13 (by norm_num) (by norm_num)
  have h_i15 : Iv.mem ⟨(73798647190691 / 100000000000000 : ℚ), (7469090365857 / 10000000000000 : ℚ)⟩ ((((lam2 * da2) * (((q11 * (lam2 * da2)) - (q01 * lam2)) * (detQ1⁻¹))) + (lam2 * ((((-q01) * (lam2 * da2)) + (q00 * lam2)) * (detQ1⁻¹))))⁻¹) := Iv.mem_inv_pos_b h_a14 (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h_m6, h_m11, h_a14, h_i15⟩

set_option maxHeartbeats 800000 in
private lemma s2p_s9 (h200 : ℝ) (h201 : ℝ) (h211 : ℝ) (c00 : ℝ) (c01 : ℝ) (c10 : ℝ) (c11 : ℝ) (bq0 : ℝ) (bq1 : ℝ)
    (hi_h200 : Iv.mem ⟨(1712523318377 / 3125000000000 : ℚ), (54988753450151 / 100000000000000 : ℚ)⟩ h200)
    (hi_h201 : Iv.mem ⟨(-752031668738963 / 100000000000000 : ℚ), (-149992607745151 / 20000000000000 : ℚ)⟩ h201)
    (hi_h211 : Iv.mem ⟨(19835684350342643 / 20000000000000 : ℚ), (49686018705690163 / 50000000000000 : ℚ)⟩ h211)
    (hi_c00 : Iv.mem ⟨(-34794232753 / 312500000000 : ℚ), (-11131122547103 / 100000000000000 : ℚ)⟩ c00)
    (hi_c01 : Iv.mem ⟨(-10739481209887 / 25000000000000 : ℚ), (-21473496262209 / 50000000000000 : ℚ)⟩ c01)
    (hi_c10 : Iv.mem ⟨(-20478798841 / 20000000000000 : ℚ), (-83462921319 / 100000000000000 : ℚ)⟩ c10)
    (hi_c11 : Iv.mem ⟨(-79011540833 / 20000000000000 : ℚ), (-40252919717 / 12500000000000 : ℚ)⟩ c11)
    (hi_bq0 : Iv.mem ⟨(93910107512441 / 100000000000000 : ℚ), (11884209612219 / 12500000000000 : ℚ)⟩ bq0)
    (hi_bq1 : Iv.mem ⟨(68040589221929 / 100000000000000 : ℚ), (68621152580377 / 100000000000000 : ℚ)⟩ bq1) :
    Iv.mem ⟨(-4949896023973 / 25000000000000 : ℚ), (-18971189352787 / 100000000000000 : ℚ)⟩ ((h200 * ((c00 * bq0) + (c01 * bq1))) + (h201 * ((c10 * bq0) + (c11 * bq1)))) ∧
    Iv.mem ⟨(-3429204827821 / 5000000000000 : ℚ), (6250391148959 / 100000000000000 : ℚ)⟩ ((h201 * ((c00 * bq0) + (c01 * bq1))) + (h211 * ((c10 * bq0) + (c11 * bq1)))) := by
  have h_m1 : Iv.mem ⟨(-423426002261 / 4000000000000 : ℚ), (-418129966053 / 4000000000000 : ℚ)⟩ (c00 * bq0) := Iv.mem_mul_np hi_c00 hi_bq0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m2 : Iv.mem ⟨(-2947822314951 / 10000000000000 : ℚ), (-29221386766711 / 100000000000000 : ℚ)⟩ (c01 * bq1) := Iv.mem_mul_np hi_c01 hi_bq1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a3 : Iv.mem ⟨(-8012774641207 / 20000000000000 : ℚ), (-9918658979509 / 25000000000000 : ℚ)⟩ ((c00 * bq0) + (c01 * bq1)) := Iv.mem_add_b h_m1 h_m2 (by norm_num) (by norm_num)
  have h_m4 : Iv.mem ⟨(-48674867607 / 50000000000000 : ℚ), (-78380119143 / 100000000000000 : ℚ)⟩ (c10 * bq0) := Iv.mem_mul_np hi_c10 hi_bq0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m5 : Iv.mem ⟨(-67773287489 / 25000000000000 : ℚ), (-43821318007 / 20000000000000 : ℚ)⟩ (c11 * bq1) := Iv.mem_mul_np hi_c11 hi_bq1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a6 : Iv.mem ⟨(-36844288517 / 10000000000000 : ℚ), (-148743354589 / 50000000000000 : ℚ)⟩ ((c10 * bq0) + (c11 * bq1)) := Iv.mem_add_b h_m4 h_m5 (by norm_num) (by norm_num)
  have h_m7 : Iv.mem ⟨(-2753828057481 / 12500000000000 : ℚ), (-21741996530481 / 100000000000000 : ℚ)⟩ (h200 * ((c00 * bq0) + (c01 * bq1))) := Iv.mem_mul_pn hi_h200 h_a3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m8 : Iv.mem ⟨(557760090989 / 25000000000000 : ℚ), (1385403588847 / 50000000000000 : ℚ)⟩ (h201 * ((c10 * bq0) + (c11 * bq1))) := Iv.mem_mul_nn hi_h201 h_a6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a9 : Iv.mem ⟨(-4949896023973 / 25000000000000 : ℚ), (-18971189352787 / 100000000000000 : ℚ)⟩ ((h200 * ((c00 * bq0) + (c01 * bq1))) + (h201 * ((c10 * bq0) + (c11 * bq1)))) := Iv.mem_add_b h_m7 h_m8 (by norm_num) (by norm_num)
  have h_m10 : Iv.mem ⟨(148772552567141 / 50000000000000 : ℚ), (37661626779101 / 12500000000000 : ℚ)⟩ (h201 * ((c00 * bq0) + (c01 * bq1))) := Iv.mem_mul_nn hi_h201 h_a3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m11 : Iv.mem ⟨(-183064600845351 / 50000000000000 : ℚ), (-295042623083849 / 100000000000000 : ℚ)⟩ (h211 * ((c10 * bq0) + (c11 * bq1))) := Iv.mem_mul_pn hi_h211 h_a6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a12 : Iv.mem ⟨(-3429204827821 / 5000000000000 : ℚ), (6250391148959 / 100000000000000 : ℚ)⟩ ((h201 * ((c00 * bq0) + (c01 * bq1))) + (h211 * ((c10 * bq0) + (c11 * bq1)))) := Iv.mem_add_b h_m10 h_m11 (by norm_num) (by norm_num)
  exact ⟨h_a9, h_a12⟩

private lemma s2p_chain (a1 a2 a3 : ℝ)
    (ha1 : Iv.mem ⟨(14783999 / 50000000 : ℚ), (14784199 / 50000000 : ℚ)⟩ a1)
    (ha2 : Iv.mem ⟨(656623 / 1250000 : ℚ), (26264971 / 50000000 : ℚ)⟩ a2)
    (ha3 : Iv.mem ⟨(14176569 / 50000000 : ℚ), (14176591 / 50000000 : ℚ)⟩ a3) :
    Iv.mem ⟨(129591409 / 500000000 : ℚ), (129593719 / 500000000 : ℚ)⟩ (da2D fn23Params a1 a2) ∧
    Iv.mem ⟨(2684114269 / 9765625000 : ℚ), (2748580320573 / 10000000000000 : ℚ)⟩ (tau1D fn23Params a1) ∧
    Iv.mem ⟨(10230119185961 / 25000000000000 : ℚ), (10230357202283 / 25000000000000 : ℚ)⟩ (tau2D fn23Params a1 a2) ∧
    Iv.mem ⟨(26676765988227 / 100000000000000 : ℚ), (13338551333867 / 50000000000000 : ℚ)⟩ (aE1Raw fn23Params a1) ∧
    Iv.mem ⟨(215206896871 / 1250000000000 : ℚ), (17216864425767 / 100000000000000 : ℚ)⟩ (aP3Raw fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(-4440217470021 / 100000000000000 : ℚ), (-1109219302369 / 25000000000000 : ℚ)⟩ (lam3Raw fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(1278023611 / 625000000000 : ℚ), (204875879003 / 100000000000000 : ℚ)⟩ (detS2Raw fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(19835684350342643 / 20000000000000 : ℚ), (49686018705690163 / 50000000000000 : ℚ)⟩ (h211Raw fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(577713649589 / 2000000000000 : ℚ), (28999341702171 / 100000000000000 : ℚ)⟩ (aP2Raw fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(54988986051897 / 100000000000000 : ℚ), (5520546360349 / 10000000000000 : ℚ)⟩ (p2rD fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(72463965581069 / 50000000000000 : ℚ), (145292086389687 / 100000000000000 : ℚ)⟩ (lam2Raw fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(49579870845633 / 50000000000000 : ℚ), (99160379821099 / 100000000000000 : ℚ)⟩ (m00D fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(-54650663299387 / 100000000000000 : ℚ), (-27324792989217 / 50000000000000 : ℚ)⟩ (m01D fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(839620178901 / 100000000000000 : ℚ), (420129154367 / 50000000000000 : ℚ)⟩ (m10D fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(-17371175783 / 3125000000000 : ℚ), (-33832275251 / 10000000000000 : ℚ)⟩ (m11D fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(16727902095331 / 50000000000000 : ℚ), (33458667712743 / 100000000000000 : ℚ)⟩ (zfacD fn23Params a1 a2) ∧
    Iv.mem ⟨(39726716875509 / 50000000000000 : ℚ), (15951877315411 / 20000000000000 : ℚ)⟩ (detQ1Raw fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(133885111977121 / 100000000000000 : ℚ), (33875959725117 / 25000000000000 : ℚ)⟩ (denom1Raw fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(73798647190691 / 100000000000000 : ℚ), (7469090365857 / 10000000000000 : ℚ)⟩ (h1D fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(-4949896023973 / 25000000000000 : ℚ), (-18971189352787 / 100000000000000 : ℚ)⟩ (ht0D fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(-3429204827821 / 5000000000000 : ℚ), (6250391148959 / 100000000000000 : ℚ)⟩ (ht1D fn23Params a1 a2 a3) := by
  have ⟨hda2_, hda3_, htau1_, htau2_, htau3_, hti1_, hti2_, hti3_, hkap_⟩ := s2p_s1 a1 a2 a3 ha1 ha2 ha3
  have hda2 : Iv.mem ⟨(129591409 / 500000000 : ℚ), (129593719 / 500000000 : ℚ)⟩ (da2D fn23Params a1 a2) := hda2_
  have hda3 : Iv.mem ⟨(-94619049 / 500000000 : ℚ), (-9461837 / 50000000 : ℚ)⟩ (da3D fn23Params a2 a3) := hda3_
  have htau1 : Iv.mem ⟨(2684114269 / 9765625000 : ℚ), (2748580320573 / 10000000000000 : ℚ)⟩ (tau1D fn23Params a1) := htau1_
  have htau2 : Iv.mem ⟨(10230119185961 / 25000000000000 : ℚ), (10230357202283 / 25000000000000 : ℚ)⟩ (tau2D fn23Params a1 a2) := htau2_
  have htau3 : Iv.mem ⟨(3005161593563 / 6250000000000 : ℚ), (1502613761127 / 3125000000000 : ℚ)⟩ (tau3D fn23Params a1 a2 a3) := htau3_
  have hti1 : Iv.mem ⟨(3660676769 / 9765625000 : ℚ), (3748580320573 / 10000000000000 : ℚ)⟩ (ti1D fn23Params a1) := hti1_
  have hti2 : Iv.mem ⟨(12730119185961 / 25000000000000 : ℚ), (12730357202283 / 25000000000000 : ℚ)⟩ (ti2D fn23Params a1 a2) := hti2_
  have hti3 : Iv.mem ⟨(3630161593563 / 6250000000000 : ℚ), (1815113761127 / 3125000000000 : ℚ)⟩ (ti3D fn23Params a1 a2 a3) := hti3_
  have hkap : Iv.mem ⟨(58082585497 / 1000000000000 : ℚ), (5808364035607 / 100000000000000 : ℚ)⟩ (kapD fn23Params a1 a2 a3) := hkap_
  have ⟨haE1_, haP3_, hp3r_, hlam3_, hV3_, hcu_, hcv_⟩ := s2p_s2 a3 (da3D fn23Params a2 a3) (tau3D fn23Params a1 a2 a3) (ti1D fn23Params a1) (ti3D fn23Params a1 a2 a3) (kapD fn23Params a1 a2 a3) ha3 hda3 htau3 hti1 hti3 hkap
  have haE1 : Iv.mem ⟨(26676765988227 / 100000000000000 : ℚ), (13338551333867 / 50000000000000 : ℚ)⟩ (aE1Raw fn23Params a1) := haE1_
  have haP3 : Iv.mem ⟨(215206896871 / 1250000000000 : ℚ), (17216864425767 / 100000000000000 : ℚ)⟩ (aP3Raw fn23Params a1 a2 a3) := haP3_
  have hp3r : Iv.mem ⟨(3036088109913 / 5000000000000 : ℚ), (60722959221541 / 100000000000000 : ℚ)⟩ (p3rD fn23Params a1 a2 a3) := hp3r_
  have hlam3 : Iv.mem ⟨(-4440217470021 / 100000000000000 : ℚ), (-1109219302369 / 25000000000000 : ℚ)⟩ (lam3Raw fn23Params a1 a2 a3) := hlam3_
  have hV3 : Iv.mem ⟨(91082667943223 / 50000000000000 : ℚ), (45542206467831 / 25000000000000 : ℚ)⟩ (V3D fn23Params a1 a2 a3) := hV3_
  have hcu : Iv.mem ⟨(-15181214084911 / 25000000000000 : ℚ), (-30359932536497 / 50000000000000 : ℚ)⟩ (cuD fn23Params a1 a2 a3) := hcu_
  have hcv : Iv.mem ⟨(11490429319653 / 100000000000000 : ℚ), (5745728157519 / 50000000000000 : ℚ)⟩ (cvD fn23Params a1 a2 a3) := hcv_
  have ⟨hdetS2_, hh200_, hh201_, hh211_⟩ := s2p_s3 (da3D fn23Params a2 a3) (ti2D fn23Params a1 a2) (lam3Raw fn23Params a1 a2 a3) (V3D fn23Params a1 a2 a3) (cuD fn23Params a1 a2 a3) (cvD fn23Params a1 a2 a3) hda3 hti2 hlam3 hV3 hcu hcv
  have hdetS2 : Iv.mem ⟨(1278023611 / 625000000000 : ℚ), (204875879003 / 100000000000000 : ℚ)⟩ (detS2Raw fn23Params a1 a2 a3) := hdetS2_
  have hh200 : Iv.mem ⟨(1712523318377 / 3125000000000 : ℚ), (54988753450151 / 100000000000000 : ℚ)⟩ (h200D fn23Params a1 a2 a3) := hh200_
  have hh201 : Iv.mem ⟨(-752031668738963 / 100000000000000 : ℚ), (-149992607745151 / 20000000000000 : ℚ)⟩ (h201D fn23Params a1 a2 a3) := hh201_
  have hh211 : Iv.mem ⟨(19835684350342643 / 20000000000000 : ℚ), (49686018705690163 / 50000000000000 : ℚ)⟩ (h211Raw fn23Params a1 a2 a3) := hh211_
  have ⟨haP2_, hp2r_, hlam2_⟩ := s2p_s4 a2 (da2D fn23Params a1 a2) (tau2D fn23Params a1 a2) (p3rD fn23Params a1 a2 a3) (h201D fn23Params a1 a2 a3) (h211Raw fn23Params a1 a2 a3) ha2 hda2 htau2 hp3r hh201 hh211
  have haP2 : Iv.mem ⟨(577713649589 / 2000000000000 : ℚ), (28999341702171 / 100000000000000 : ℚ)⟩ (aP2Raw fn23Params a1 a2 a3) := haP2_
  have hp2r : Iv.mem ⟨(54988986051897 / 100000000000000 : ℚ), (5520546360349 / 10000000000000 : ℚ)⟩ (p2rD fn23Params a1 a2 a3) := hp2r_
  have hlam2 : Iv.mem ⟨(72463965581069 / 50000000000000 : ℚ), (145292086389687 / 100000000000000 : ℚ)⟩ (lam2Raw fn23Params a1 a2 a3) := hlam2_
  have ⟨hm00_, hm01_, hm10_, hm11_, hkud_, hkvd_, hzfac_⟩ := s2p_s5 a2 (da2D fn23Params a1 a2) (da3D fn23Params a2 a3) (tau2D fn23Params a1 a2) (ti2D fn23Params a1 a2) (lam3Raw fn23Params a1 a2 a3) (p3rD fn23Params a1 a2 a3) (p2rD fn23Params a1 a2 a3) ha2 hda2 hda3 htau2 hti2 hlam3 hp3r hp2r
  have hm00 : Iv.mem ⟨(49579870845633 / 50000000000000 : ℚ), (99160379821099 / 100000000000000 : ℚ)⟩ (m00D fn23Params a1 a2 a3) := hm00_
  have hm01 : Iv.mem ⟨(-54650663299387 / 100000000000000 : ℚ), (-27324792989217 / 50000000000000 : ℚ)⟩ (m01D fn23Params a1 a2 a3) := hm01_
  have hm10 : Iv.mem ⟨(839620178901 / 100000000000000 : ℚ), (420129154367 / 50000000000000 : ℚ)⟩ (m10D fn23Params a1 a2 a3) := hm10_
  have hm11 : Iv.mem ⟨(-17371175783 / 3125000000000 : ℚ), (-33832275251 / 10000000000000 : ℚ)⟩ (m11D fn23Params a1 a2 a3) := hm11_
  have hkud : Iv.mem ⟨(-24881450684143 / 100000000000000 : ℚ), (-24872527527609 / 100000000000000 : ℚ)⟩ (kudD fn23Params a1 a2) := hkud_
  have hkvd : Iv.mem ⟨(-6448959456547 / 100000000000000 : ℚ), (-1611632943847 / 25000000000000 : ℚ)⟩ (kvdD fn23Params a1 a2) := hkvd_
  have hzfac : Iv.mem ⟨(16727902095331 / 50000000000000 : ℚ), (33458667712743 / 100000000000000 : ℚ)⟩ (zfacD fn23Params a1 a2) := hzfac_
  have ⟨hc00_, hc01_, hc10_, hc11_⟩ := s2p_s6 (da2D fn23Params a1 a2) (m00D fn23Params a1 a2 a3) (m01D fn23Params a1 a2 a3) (m10D fn23Params a1 a2 a3) (m11D fn23Params a1 a2 a3) (kudD fn23Params a1 a2) (kvdD fn23Params a1 a2) (zfacD fn23Params a1 a2) hda2 hm00 hm01 hm10 hm11 hkud hkvd hzfac
  have hc00 : Iv.mem ⟨(-34794232753 / 312500000000 : ℚ), (-11131122547103 / 100000000000000 : ℚ)⟩ (c00D fn23Params a1 a2 a3) := hc00_
  have hc01 : Iv.mem ⟨(-10739481209887 / 25000000000000 : ℚ), (-21473496262209 / 50000000000000 : ℚ)⟩ (c01D fn23Params a1 a2 a3) := hc01_
  have hc10 : Iv.mem ⟨(-20478798841 / 20000000000000 : ℚ), (-83462921319 / 100000000000000 : ℚ)⟩ (c10D fn23Params a1 a2 a3) := hc10_
  have hc11 : Iv.mem ⟨(-79011540833 / 20000000000000 : ℚ), (-40252919717 / 12500000000000 : ℚ)⟩ (c11D fn23Params a1 a2 a3) := hc11_
  have ⟨hq00_, hq01_, hq11_, hdetQ1_⟩ := s2p_s7 (ti1D fn23Params a1) (h200D fn23Params a1 a2 a3) (h201D fn23Params a1 a2 a3) (h211Raw fn23Params a1 a2 a3) (c00D fn23Params a1 a2 a3) (c01D fn23Params a1 a2 a3) (c10D fn23Params a1 a2 a3) (c11D fn23Params a1 a2 a3) hti1 hh200 hh201 hh211 hc00 hc01 hc10 hc11
  have hq00 : Iv.mem ⟨(38077630117647 / 100000000000000 : ℚ), (3811651133289 / 10000000000000 : ℚ)⟩ (q00D fn23Params a1 a2 a3) := hq00_
  have hq01 : Iv.mem ⟨(285658914311 / 12500000000000 : ℚ), (304174348717 / 12500000000000 : ℚ)⟩ (q01D fn23Params a1 a2 a3) := hq01_
  have hq11 : Iv.mem ⟨(104408608948849 / 50000000000000 : ℚ), (52347138048541 / 25000000000000 : ℚ)⟩ (q11D fn23Params a1 a2 a3) := hq11_
  have hdetQ1 : Iv.mem ⟨(39726716875509 / 50000000000000 : ℚ), (15951877315411 / 20000000000000 : ℚ)⟩ (detQ1Raw fn23Params a1 a2 a3) := hdetQ1_
  have ⟨hbq0_, hbq1_, hdenom1_, hh1_⟩ := s2p_s8 (da2D fn23Params a1 a2) (lam2Raw fn23Params a1 a2 a3) (q00D fn23Params a1 a2 a3) (q01D fn23Params a1 a2 a3) (q11D fn23Params a1 a2 a3) (detQ1Raw fn23Params a1 a2 a3) hda2 hlam2 hq00 hq01 hq11 hdetQ1
  have hbq0 : Iv.mem ⟨(93910107512441 / 100000000000000 : ℚ), (11884209612219 / 12500000000000 : ℚ)⟩ (bq0D fn23Params a1 a2 a3) := hbq0_
  have hbq1 : Iv.mem ⟨(68040589221929 / 100000000000000 : ℚ), (68621152580377 / 100000000000000 : ℚ)⟩ (bq1D fn23Params a1 a2 a3) := hbq1_
  have hdenom1 : Iv.mem ⟨(133885111977121 / 100000000000000 : ℚ), (33875959725117 / 25000000000000 : ℚ)⟩ (denom1Raw fn23Params a1 a2 a3) := hdenom1_
  have hh1 : Iv.mem ⟨(73798647190691 / 100000000000000 : ℚ), (7469090365857 / 10000000000000 : ℚ)⟩ (h1D fn23Params a1 a2 a3) := hh1_
  have ⟨hht0_, hht1_⟩ := s2p_s9 (h200D fn23Params a1 a2 a3) (h201D fn23Params a1 a2 a3) (h211Raw fn23Params a1 a2 a3) (c00D fn23Params a1 a2 a3) (c01D fn23Params a1 a2 a3) (c10D fn23Params a1 a2 a3) (c11D fn23Params a1 a2 a3) (bq0D fn23Params a1 a2 a3) (bq1D fn23Params a1 a2 a3) hh200 hh201 hh211 hc00 hc01 hc10 hc11 hbq0 hbq1
  have hht0 : Iv.mem ⟨(-4949896023973 / 25000000000000 : ℚ), (-18971189352787 / 100000000000000 : ℚ)⟩ (ht0D fn23Params a1 a2 a3) := hht0_
  have hht1 : Iv.mem ⟨(-3429204827821 / 5000000000000 : ℚ), (6250391148959 / 100000000000000 : ℚ)⟩ (ht1D fn23Params a1 a2 a3) := hht1_
  exact ⟨hda2, htau1, htau2, haE1, haP3, hlam3, hdetS2, hh211, haP2, hp2r, hlam2, hm00, hm01, hm10, hm11, hzfac, hdetQ1, hdenom1, hh1, hht0, hht1⟩

set_option maxHeartbeats 800000 in
private lemma s2p_s11 (a1 : ℝ) (p2r : ℝ) (h1 : ℝ) (m01 : ℝ) (m11 : ℝ) (ht0 : ℝ) (ht1 : ℝ)
    (hi_a1 : Iv.mem ⟨(14783999 / 50000000 : ℚ), (14784199 / 50000000 : ℚ)⟩ a1)
    (hi_p2r : Iv.mem ⟨(54988986051897 / 100000000000000 : ℚ), (5520546360349 / 10000000000000 : ℚ)⟩ p2r)
    (hi_h1 : Iv.mem ⟨(73798647190691 / 100000000000000 : ℚ), (7469090365857 / 10000000000000 : ℚ)⟩ h1)
    (hi_m01 : Iv.mem ⟨(-54650663299387 / 100000000000000 : ℚ), (-27324792989217 / 50000000000000 : ℚ)⟩ m01)
    (hi_m11 : Iv.mem ⟨(-17371175783 / 3125000000000 : ℚ), (-33832275251 / 10000000000000 : ℚ)⟩ m11)
    (hi_ht0 : Iv.mem ⟨(-4949896023973 / 25000000000000 : ℚ), (-18971189352787 / 100000000000000 : ℚ)⟩ ht0)
    (hi_ht1 : Iv.mem ⟨(-3429204827821 / 5000000000000 : ℚ), (6250391148959 / 100000000000000 : ℚ)⟩ ht1) :
    Iv.mem ⟨(12354399962079 / 50000000000000 : ℚ), (25441093079053 / 100000000000000 : ℚ)⟩ ((a1 * ((h1 * (((9 / 10 : ℝ) * p2r) - (((m01 * (9 / 10 : ℝ)) * ht0) + ((m11 * (9 / 10 : ℝ)) * ht1)))) + ((3 : ℝ)⁻¹))) * (h1⁻¹)) := by
  have h_c1 : Iv.mem ⟨(9 / 10 : ℚ), (9 / 10 : ℚ)⟩ (9 / 10 : ℝ) := Iv.mem_pt_r (9 / 10 : ℚ) (9 / 10 : ℝ) (by push_cast; norm_num)
  have h_c2 : Iv.mem ⟨(3 : ℚ), (3 : ℚ)⟩ (3 : ℝ) := Iv.mem_pt_r (3 : ℚ) (3 : ℝ) (by push_cast; norm_num)
  have h_m1 : Iv.mem ⟨(-49185596969449 / 100000000000000 : ℚ), (-4918462738059 / 10000000000000 : ℚ)⟩ (m01 * (9 / 10 : ℝ)) := Iv.mem_mul_np hi_m01 h_c1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m2 : Iv.mem ⟨(-500289862551 / 100000000000000 : ℚ), (-304490477259 / 100000000000000 : ℚ)⟩ (m11 * (9 / 10 : ℝ)) := Iv.mem_mul_np hi_m11 h_c1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m3 : Iv.mem ⟨(49490087446707 / 100000000000000 : ℚ), (49684917243141 / 100000000000000 : ℚ)⟩ ((9 / 10 : ℝ) * p2r) := Iv.mem_mul_pp h_c1 hi_p2r (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m4 : Iv.mem ⟨(4665454396417 / 50000000000000 : ℚ), (9738543635033 / 100000000000000 : ℚ)⟩ ((m01 * (9 / 10 : ℝ)) * ht0) := Iv.mem_mul_nn h_m1 hi_ht0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m5 : Iv.mem ⟨(-31270073289 / 100000000000000 : ℚ), (171559641197 / 50000000000000 : ℚ)⟩ ((m11 * (9 / 10 : ℝ)) * ht1) := Iv.mem_mul_b h_m2 hi_ht1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a6 : Iv.mem ⟨(1859927743909 / 20000000000000 : ℚ), (10081662917427 / 100000000000000 : ℚ)⟩ (((m01 * (9 / 10 : ℝ)) * ht0) + ((m11 * (9 / 10 : ℝ)) * ht1)) := Iv.mem_add_b h_m4 h_m5 (by norm_num) (by norm_num)
  have h_s7 : Iv.mem ⟨(61575663327 / 156250000000 : ℚ), (10096319630899 / 25000000000000 : ℚ)⟩ (((9 / 10 : ℝ) * p2r) - (((m01 * (9 / 10 : ℝ)) * ht0) + ((m11 * (9 / 10 : ℝ)) * ht1))) := Iv.mem_sub_b h_m3 h_a6 (by norm_num) (by norm_num)
  have h_m8 : Iv.mem ⟨(29082884181773 / 100000000000000 : ℚ), (6032825894861 / 20000000000000 : ℚ)⟩ (h1 * (((9 / 10 : ℝ) * p2r) - (((m01 * (9 / 10 : ℝ)) * ht0) + ((m11 * (9 / 10 : ℝ)) * ht1)))) := Iv.mem_mul_pp hi_h1 h_s7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i9 : Iv.mem ⟨(33333333333333 / 100000000000000 : ℚ), (16666666666667 / 50000000000000 : ℚ)⟩ ((3 : ℝ)⁻¹) := Iv.mem_inv_pos_b h_c2 (by norm_num) (by norm_num) (by norm_num)
  have h_a10 : Iv.mem ⟨(31208108757553 / 50000000000000 : ℚ), (63497462807639 / 100000000000000 : ℚ)⟩ ((h1 * (((9 / 10 : ℝ) * p2r) - (((m01 * (9 / 10 : ℝ)) * ht0) + ((m11 * (9 / 10 : ℝ)) * ht1)))) + ((3 : ℝ)⁻¹)) := Iv.mem_add_b h_m8 h_i9 (by norm_num) (by norm_num)
  have h_m11 : Iv.mem ⟨(9227612973271 / 50000000000000 : ℚ), (3755036504573 / 20000000000000 : ℚ)⟩ (a1 * ((h1 * (((9 / 10 : ℝ) * p2r) - (((m01 * (9 / 10 : ℝ)) * ht0) + ((m11 * (9 / 10 : ℝ)) * ht1)))) + ((3 : ℝ)⁻¹))) := Iv.mem_mul_pp hi_a1 h_a10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i12 : Iv.mem ⟨(836781949857 / 625000000000 : ℚ), (13550383890047 / 10000000000000 : ℚ)⟩ (h1⁻¹) := Iv.mem_inv_pos_b hi_h1 (by norm_num) (by norm_num) (by norm_num)
  have h_m13 : Iv.mem ⟨(12354399962079 / 50000000000000 : ℚ), (25441093079053 / 100000000000000 : ℚ)⟩ ((a1 * ((h1 * (((9 / 10 : ℝ) * p2r) - (((m01 * (9 / 10 : ℝ)) * ht0) + ((m11 * (9 / 10 : ℝ)) * ht1)))) + ((3 : ℝ)⁻¹))) * (h1⁻¹)) := Iv.mem_mul_pp h_m11 h_i12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact h_m13

attribute [local irreducible] aP1Raw lam1Raw w1D

private lemma lam1_pos_of_aP1 (p : Params) (a1 a2 a3 : ℝ)
    (ha1 : 0 < a1) (hP0 : 0 < aP1Raw p a1 a2 a3) (hP1 : aP1Raw p a1 a2 a3 ≤ 1) :
    0 < lam1Raw p a1 a2 a3 := by
  unfold lam1Raw tau1D
  dsimp only
  have ht1 : 0 < p.τv + p.τu * a1 ^ 2 := add_pos_of_pos_of_nonneg p.hτv (mul_nonneg (le_of_lt p.hτu) (sq_nonneg a1))
  have h1 : 0 < aP1Raw p a1 a2 a3 * a1⁻¹ := mul_pos hP0 (inv_pos.mpr ha1)
  have h2 : 0 ≤ (1 - aP1Raw p a1 a2 a3) * a1 * p.τu * (p.τv + p.τu * a1 ^ 2)⁻¹ :=
    mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hP1) (le_of_lt ha1)) (le_of_lt p.hτu)) (le_of_lt (inv_pos.mpr ht1))
  exact add_pos_of_pos_of_nonneg h1 h2

set_option maxHeartbeats 800000 in
private lemma s2_props (a1 a2 a3 : ℝ)
    (ha1 : Iv.mem ⟨(14783999 / 50000000 : ℚ), (14784199 / 50000000 : ℚ)⟩ a1)
    (ha2 : Iv.mem ⟨(656623 / 1250000 : ℚ), (26264971 / 50000000 : ℚ)⟩ a2)
    (ha3 : Iv.mem ⟨(14176569 / 50000000 : ℚ), (14176591 / 50000000 : ℚ)⟩ a3) :
    0 < detS2Raw fn23Params a1 a2 a3 ∧
    0 < h211Raw fn23Params a1 a2 a3 ∧
    0 < detQ1Raw fn23Params a1 a2 a3 ∧
    0 < denom1Raw fn23Params a1 a2 a3 ∧
    0 < aP1Raw fn23Params a1 a2 a3 ∧
    0 < aP2Raw fn23Params a1 a2 a3 ∧
    0 < aP3Raw fn23Params a1 a2 a3 ∧
    0 < lam1Raw fn23Params a1 a2 a3 ∧
    0 < lam2Raw fn23Params a1 a2 a3 ∧
    lam3Raw fn23Params a1 a2 a3 < 0 ∧
    aP1Raw fn23Params a1 a2 a3 < aE1Raw fn23Params a1 := by
  have ⟨_, _, _, haE1, haP3, hlam3, hdetS2, hh211, haP2, hp2r, hlam2, _, hm01, _, hm11, _, hdetQ1, hdenom1, hh1, hht0, hht1⟩ :=
    s2p_chain a1 a2 a3 ha1 ha2 ha3
  have haP1_ := s2p_s11 a1 (p2rD fn23Params a1 a2 a3) (h1D fn23Params a1 a2 a3) (m01D fn23Params a1 a2 a3) (m11D fn23Params a1 a2 a3) (ht0D fn23Params a1 a2 a3) (ht1D fn23Params a1 a2 a3) ha1 hp2r hh1 hm01 hm11 hht0 hht1
  have haP1 : Iv.mem ⟨(12354399962079 / 50000000000000 : ℚ), (25441093079053 / 100000000000000 : ℚ)⟩ (aP1Raw fn23Params a1 a2 a3) := by
    unfold aP1Raw w1D qb01D qb11D
    rw [show fn23Params.β = (9 / 10 : ℝ) by rfl, show fn23Params.γ = (3 : ℝ) by rfl]
    exact haP1_
  have hP1_pos : 0 < aP1Raw fn23Params a1 a2 a3 := lt_of_lt_of_le (by norm_num) haP1.1
  have hP1_le : aP1Raw fn23Params a1 a2 a3 ≤ 1 := le_trans haP1.2 (by norm_num)
  have hlam1_pos : 0 < lam1Raw fn23Params a1 a2 a3 := lam1_pos_of_aP1 fn23Params a1 a2 a3 (lt_of_lt_of_le (by norm_num) ha1.1) hP1_pos hP1_le
  exact ⟨lt_of_lt_of_le (by norm_num) hdetS2.1,
         lt_of_lt_of_le (by norm_num) hh211.1,
         lt_of_lt_of_le (by norm_num) hdetQ1.1,
         lt_of_lt_of_le (by norm_num) hdenom1.1,
         hP1_pos,
         lt_of_lt_of_le (by norm_num) haP2.1,
         lt_of_lt_of_le (by norm_num) haP3.1,
         hlam1_pos,
         lt_of_lt_of_le (by norm_num) hlam2.1,
         lt_of_le_of_lt hlam3.2 (by norm_num),
         lt_of_le_of_lt haP1.2 (lt_of_lt_of_le (by norm_num) haE1.1)⟩


-- Witness 2: Footnote-23 Sol 1 (ρ₁ > ρ₂ > 1, all λ_n > 0, refuting uniqueness and Table 1)

set_option maxHeartbeats 800000 in
private lemma s1_f3_lo_op (a1 : ℝ) (a2 : ℝ)
    (hi_a1 : Iv.mem ⟨(14544839 / 50000000 : ℚ), (14545839 / 50000000 : ℚ)⟩ a1)
    (hi_a2 : Iv.mem ⟨(5814007 / 20000000 : ℚ), (5814407 / 20000000 : ℚ)⟩ a2) :
    Iv.mem ⟨(-5415913593 / 50000000000000 : ℚ), (-9974292763 / 100000000000000 : ℚ)⟩ (((3615223 / 12500000 : ℝ) * ((10 : ℝ) + (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * (((3615223 / 12500000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ)))) - (((3 : ℝ) * (10 : ℝ)) * (1 / 10 : ℝ))) := by
  have h_c1 : Iv.mem ⟨(1 / 10 : ℚ), (1 / 10 : ℚ)⟩ (1 / 10 : ℝ) := Iv.mem_pt_r (1 / 10 : ℚ) (1 / 10 : ℝ) (by push_cast; norm_num)
  have h_c2 : Iv.mem ⟨(2 : ℚ), (2 : ℚ)⟩ (2 : ℝ) := Iv.mem_pt_r (2 : ℚ) (2 : ℝ) (by push_cast; norm_num)
  have h_c3 : Iv.mem ⟨(10 : ℚ), (10 : ℚ)⟩ (10 : ℝ) := Iv.mem_pt_r (10 : ℚ) (10 : ℝ) (by push_cast; norm_num)
  have h_c4 : Iv.mem ⟨(3 : ℚ), (3 : ℚ)⟩ (3 : ℝ) := Iv.mem_pt_r (3 : ℚ) (3 : ℝ) (by push_cast; norm_num)
  have h_c5 : Iv.mem ⟨(9 / 10 : ℚ), (9 / 10 : ℚ)⟩ (9 / 10 : ℝ) := Iv.mem_pt_r (9 / 10 : ℚ) (9 / 10 : ℝ) (by push_cast; norm_num)
  have h_c6 : Iv.mem ⟨(3615223 / 12500000 : ℚ), (3615223 / 12500000 : ℚ)⟩ (3615223 / 12500000 : ℝ) := Iv.mem_pt_r (3615223 / 12500000 : ℚ) (3615223 / 12500000 : ℝ) (by push_cast; norm_num)
  have h_m1 : Iv.mem ⟨(130903551 / 500000000 : ℚ), (130912551 / 500000000 : ℚ)⟩ ((9 / 10 : ℝ) * a1) := Iv.mem_mul_pp h_c5 hi_a1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s2 : Iv.mem ⟨(1804703 / 62500000 : ℚ), (903539 / 31250000 : ℚ)⟩ (a2 - ((9 / 10 : ℝ) * a1)) := Iv.mem_sub_b hi_a2 h_m1 (by norm_num) (by norm_num)
  have h_m3 : Iv.mem ⟨(52326063 / 200000000 : ℚ), (52329663 / 200000000 : ℚ)⟩ ((9 / 10 : ℝ) * a2) := Iv.mem_mul_pp h_c5 hi_a2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s4 : Iv.mem ⟨(1102781 / 40000000 : ℚ), (1103501 / 40000000 : ℚ)⟩ ((3615223 / 12500000 : ℝ) - ((9 / 10 : ℝ) * a2)) := Iv.mem_sub_b h_c6 h_m3 (by norm_num) (by norm_num)
  have h_q5 : Iv.mem ⟨(2115523415359 / 25000000000000 : ℚ), (8463257288557 / 100000000000000 : ℚ)⟩ (a1 ^ 2) := Iv.mem_sq_nn hi_a1 (by norm_num) (by norm_num) (by norm_num)
  have h_m6 : Iv.mem ⟨(2115523415359 / 12500000000000 : ℚ), (8463257288557 / 50000000000000 : ℚ)⟩ ((2 : ℝ) * (a1 ^ 2)) := Iv.mem_mul_pp h_c2 h_q5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a7 : Iv.mem ⟨(3365523415359 / 12500000000000 : ℚ), (13463257288557 / 50000000000000 : ℚ)⟩ ((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) := Iv.mem_add_b h_c1 h_m6 (by norm_num) (by norm_num)
  have h_q8 : Iv.mem ⟨(41688997353 / 50000000000000 : ℚ), (83597590991 / 100000000000000 : ℚ)⟩ ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2) := Iv.mem_sq_nn h_s2 (by norm_num) (by norm_num) (by norm_num)
  have h_m9 : Iv.mem ⟨(41688997353 / 25000000000000 : ℚ), (83597590991 / 50000000000000 : ℚ)⟩ ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2)) := Iv.mem_mul_pp h_c2 h_q8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a10 : Iv.mem ⟨(6772735828071 / 25000000000000 : ℚ), (3386713719887 / 12500000000000 : ℚ)⟩ (((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) := Iv.mem_add_b h_a7 h_m9 (by norm_num) (by norm_num)
  have h_q11 : Iv.mem ⟨(9500983859 / 12500000000000 : ℚ), (76107153563 / 100000000000000 : ℚ)⟩ (((3615223 / 12500000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2) := Iv.mem_sq_nn h_s4 (by norm_num) (by norm_num) (by norm_num)
  have h_m12 : Iv.mem ⟨(9500983859 / 6250000000000 : ℚ), (76107153563 / 50000000000000 : ℚ)⟩ ((2 : ℝ) * (((3615223 / 12500000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2)) := Iv.mem_mul_pp h_c2 h_q11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a13 : Iv.mem ⟨(6810739763507 / 25000000000000 : ℚ), (13622962033111 / 50000000000000 : ℚ)⟩ ((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * (((3615223 / 12500000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2))) := Iv.mem_add_b h_a10 h_m12 (by norm_num) (by norm_num)
  have h_a14 : Iv.mem ⟨(9310739763507 / 25000000000000 : ℚ), (18622962033111 / 50000000000000 : ℚ)⟩ (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * (((3615223 / 12500000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ)) := Iv.mem_add_b h_a13 h_c1 (by norm_num) (by norm_num)
  have h_a15 : Iv.mem ⟨(259310739763507 / 25000000000000 : ℚ), (518622962033111 / 50000000000000 : ℚ)⟩ ((10 : ℝ) + (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * (((3615223 / 12500000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ))) := Iv.mem_add_b h_c3 h_a14 (by norm_num) (by norm_num)
  have h_m16 : Iv.mem ⟨(149994584086407 / 50000000000000 : ℚ), (299990025707237 / 100000000000000 : ℚ)⟩ ((3615223 / 12500000 : ℝ) * ((10 : ℝ) + (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * (((3615223 / 12500000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ)))) := Iv.mem_mul_pp h_c6 h_a15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m17 : Iv.mem ⟨(30 : ℚ), (30 : ℚ)⟩ ((3 : ℝ) * (10 : ℝ)) := Iv.mem_mul_pp h_c4 h_c3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m18 : Iv.mem ⟨(3 : ℚ), (3 : ℚ)⟩ (((3 : ℝ) * (10 : ℝ)) * (1 / 10 : ℝ)) := Iv.mem_mul_pp h_m17 h_c1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s19 : Iv.mem ⟨(-5415913593 / 50000000000000 : ℚ), (-9974292763 / 100000000000000 : ℚ)⟩ (((3615223 / 12500000 : ℝ) * ((10 : ℝ) + (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * (((3615223 / 12500000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ)))) - (((3 : ℝ) * (10 : ℝ)) * (1 / 10 : ℝ))) := Iv.mem_sub_b h_m16 h_m18 (by norm_num) (by norm_num)
  exact h_s19
private lemma s1_f3_lo (a1 a2 : ℝ)
    (ha1 : Iv.mem ⟨(14544839 / 50000000 : ℚ), (14545839 / 50000000 : ℚ)⟩ a1)
    (ha2 : Iv.mem ⟨(5814007 / 20000000 : ℚ), (5814407 / 20000000 : ℚ)⟩ a2) :
    f3T23Z fn23Params a1 a2 (3615223 / 12500000 : ℚ) < 0 := by
  have h := s1_f3_lo_op a1 a2 ha1 ha2
  unfold f3T23Z fn23Params; dsimp only; push_cast
  exact lt_of_le_of_lt h.2 (by norm_num)

set_option maxHeartbeats 800000 in
private lemma s1_f3_hi_op (a1 : ℝ) (a2 : ℝ)
    (hi_a1 : Iv.mem ⟨(14544839 / 50000000 : ℚ), (14545839 / 50000000 : ℚ)⟩ a1)
    (hi_a2 : Iv.mem ⟨(5814007 / 20000000 : ℚ), (5814407 / 20000000 : ℚ)⟩ a2) :
    Iv.mem ⟨(9976848333 / 100000000000000 : ℚ), (10834483707 / 100000000000000 : ℚ)⟩ (((3615473 / 12500000 : ℝ) * ((10 : ℝ) + (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * (((3615473 / 12500000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ)))) - (((3 : ℝ) * (10 : ℝ)) * (1 / 10 : ℝ))) := by
  have h_c1 : Iv.mem ⟨(1 / 10 : ℚ), (1 / 10 : ℚ)⟩ (1 / 10 : ℝ) := Iv.mem_pt_r (1 / 10 : ℚ) (1 / 10 : ℝ) (by push_cast; norm_num)
  have h_c2 : Iv.mem ⟨(2 : ℚ), (2 : ℚ)⟩ (2 : ℝ) := Iv.mem_pt_r (2 : ℚ) (2 : ℝ) (by push_cast; norm_num)
  have h_c3 : Iv.mem ⟨(10 : ℚ), (10 : ℚ)⟩ (10 : ℝ) := Iv.mem_pt_r (10 : ℚ) (10 : ℝ) (by push_cast; norm_num)
  have h_c4 : Iv.mem ⟨(3 : ℚ), (3 : ℚ)⟩ (3 : ℝ) := Iv.mem_pt_r (3 : ℚ) (3 : ℝ) (by push_cast; norm_num)
  have h_c5 : Iv.mem ⟨(9 / 10 : ℚ), (9 / 10 : ℚ)⟩ (9 / 10 : ℝ) := Iv.mem_pt_r (9 / 10 : ℚ) (9 / 10 : ℝ) (by push_cast; norm_num)
  have h_c6 : Iv.mem ⟨(3615473 / 12500000 : ℚ), (3615473 / 12500000 : ℚ)⟩ (3615473 / 12500000 : ℝ) := Iv.mem_pt_r (3615473 / 12500000 : ℚ) (3615473 / 12500000 : ℝ) (by push_cast; norm_num)
  have h_m1 : Iv.mem ⟨(130903551 / 500000000 : ℚ), (130912551 / 500000000 : ℚ)⟩ ((9 / 10 : ℝ) * a1) := Iv.mem_mul_pp h_c5 hi_a1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s2 : Iv.mem ⟨(1804703 / 62500000 : ℚ), (903539 / 31250000 : ℚ)⟩ (a2 - ((9 / 10 : ℝ) * a1)) := Iv.mem_sub_b hi_a2 h_m1 (by norm_num) (by norm_num)
  have h_m3 : Iv.mem ⟨(52326063 / 200000000 : ℚ), (52329663 / 200000000 : ℚ)⟩ ((9 / 10 : ℝ) * a2) := Iv.mem_mul_pp h_c5 hi_a2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s4 : Iv.mem ⟨(1103581 / 40000000 : ℚ), (1104301 / 40000000 : ℚ)⟩ ((3615473 / 12500000 : ℝ) - ((9 / 10 : ℝ) * a2)) := Iv.mem_sub_b h_c6 h_m3 (by norm_num) (by norm_num)
  have h_q5 : Iv.mem ⟨(2115523415359 / 25000000000000 : ℚ), (8463257288557 / 100000000000000 : ℚ)⟩ (a1 ^ 2) := Iv.mem_sq_nn hi_a1 (by norm_num) (by norm_num) (by norm_num)
  have h_m6 : Iv.mem ⟨(2115523415359 / 12500000000000 : ℚ), (8463257288557 / 50000000000000 : ℚ)⟩ ((2 : ℝ) * (a1 ^ 2)) := Iv.mem_mul_pp h_c2 h_q5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a7 : Iv.mem ⟨(3365523415359 / 12500000000000 : ℚ), (13463257288557 / 50000000000000 : ℚ)⟩ ((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) := Iv.mem_add_b h_c1 h_m6 (by norm_num) (by norm_num)
  have h_q8 : Iv.mem ⟨(41688997353 / 50000000000000 : ℚ), (83597590991 / 100000000000000 : ℚ)⟩ ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2) := Iv.mem_sq_nn h_s2 (by norm_num) (by norm_num) (by norm_num)
  have h_m9 : Iv.mem ⟨(41688997353 / 25000000000000 : ℚ), (83597590991 / 50000000000000 : ℚ)⟩ ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2)) := Iv.mem_mul_pp h_c2 h_q8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a10 : Iv.mem ⟨(6772735828071 / 25000000000000 : ℚ), (3386713719887 / 12500000000000 : ℚ)⟩ (((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) := Iv.mem_add_b h_a7 h_m9 (by norm_num) (by norm_num)
  have h_q11 : Iv.mem ⟨(19029547243 / 25000000000000 : ℚ), (76217543663 / 100000000000000 : ℚ)⟩ (((3615473 / 12500000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2) := Iv.mem_sq_nn h_s4 (by norm_num) (by norm_num) (by norm_num)
  have h_m12 : Iv.mem ⟨(19029547243 / 12500000000000 : ℚ), (76217543663 / 50000000000000 : ℚ)⟩ ((2 : ℝ) * (((3615473 / 12500000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2)) := Iv.mem_mul_pp h_c2 h_q11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a13 : Iv.mem ⟨(6810794922557 / 25000000000000 : ℚ), (13623072423211 / 50000000000000 : ℚ)⟩ ((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * (((3615473 / 12500000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2))) := Iv.mem_add_b h_a10 h_m12 (by norm_num) (by norm_num)
  have h_a14 : Iv.mem ⟨(9310794922557 / 25000000000000 : ℚ), (18623072423211 / 50000000000000 : ℚ)⟩ (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * (((3615473 / 12500000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ)) := Iv.mem_add_b h_a13 h_c1 (by norm_num) (by norm_num)
  have h_a15 : Iv.mem ⟨(259310794922557 / 25000000000000 : ℚ), (518623072423211 / 50000000000000 : ℚ)⟩ ((10 : ℝ) + (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * (((3615473 / 12500000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ))) := Iv.mem_add_b h_c3 h_a14 (by norm_num) (by norm_num)
  have h_m16 : Iv.mem ⟨(300009976848333 / 100000000000000 : ℚ), (300010834483707 / 100000000000000 : ℚ)⟩ ((3615473 / 12500000 : ℝ) * ((10 : ℝ) + (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * (((3615473 / 12500000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ)))) := Iv.mem_mul_pp h_c6 h_a15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m17 : Iv.mem ⟨(30 : ℚ), (30 : ℚ)⟩ ((3 : ℝ) * (10 : ℝ)) := Iv.mem_mul_pp h_c4 h_c3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m18 : Iv.mem ⟨(3 : ℚ), (3 : ℚ)⟩ (((3 : ℝ) * (10 : ℝ)) * (1 / 10 : ℝ)) := Iv.mem_mul_pp h_m17 h_c1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s19 : Iv.mem ⟨(9976848333 / 100000000000000 : ℚ), (10834483707 / 100000000000000 : ℚ)⟩ (((3615473 / 12500000 : ℝ) * ((10 : ℝ) + (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * (((3615473 / 12500000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ)))) - (((3 : ℝ) * (10 : ℝ)) * (1 / 10 : ℝ))) := Iv.mem_sub_b h_m16 h_m18 (by norm_num) (by norm_num)
  exact h_s19
private lemma s1_f3_hi (a1 a2 : ℝ)
    (ha1 : Iv.mem ⟨(14544839 / 50000000 : ℚ), (14545839 / 50000000 : ℚ)⟩ a1)
    (ha2 : Iv.mem ⟨(5814007 / 20000000 : ℚ), (5814407 / 20000000 : ℚ)⟩ a2) :
    0 < f3T23Z fn23Params a1 a2 (3615473 / 12500000 : ℚ) := by
  have h := s1_f3_hi_op a1 a2 ha1 ha2
  unfold f3T23Z fn23Params; dsimp only; push_cast
  exact lt_of_lt_of_le (by norm_num) h.1

set_option maxHeartbeats 800000 in
private lemma s1_r2_lo_op (a1 : ℝ) (a3 : ℝ)
    (hi_a1 : Iv.mem ⟨(14544839 / 50000000 : ℚ), (14545839 / 50000000 : ℚ)⟩ a1)
    (hi_a3 : Iv.mem ⟨(3615223 / 12500000 : ℚ), (3615473 / 12500000 : ℚ)⟩ a3) :
    Iv.mem ⟨(-1123841917 / 100000000000000 : ℚ), (-960301809 / 100000000000000 : ℚ)⟩ ((5814007 / 20000000 : ℝ) - (((3 : ℝ) * (1 / 10 : ℝ)) * ((1 : ℝ) - (((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((5814007 / 20000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (5814007 / 20000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) * ((((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((5814007 / 20000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (5814007 / 20000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (5814007 / 20000000 : ℝ)))))⁻¹))))) := by
  have h_c1 : Iv.mem ⟨(1 / 10 : ℚ), (1 / 10 : ℚ)⟩ (1 / 10 : ℝ) := Iv.mem_pt_r (1 / 10 : ℚ) (1 / 10 : ℝ) (by push_cast; norm_num)
  have h_c2 : Iv.mem ⟨(2 : ℚ), (2 : ℚ)⟩ (2 : ℝ) := Iv.mem_pt_r (2 : ℚ) (2 : ℝ) (by push_cast; norm_num)
  have h_c3 : Iv.mem ⟨(10 : ℚ), (10 : ℚ)⟩ (10 : ℝ) := Iv.mem_pt_r (10 : ℚ) (10 : ℝ) (by push_cast; norm_num)
  have h_c4 : Iv.mem ⟨(3 : ℚ), (3 : ℚ)⟩ (3 : ℝ) := Iv.mem_pt_r (3 : ℚ) (3 : ℝ) (by push_cast; norm_num)
  have h_c5 : Iv.mem ⟨(9 / 10 : ℚ), (9 / 10 : ℚ)⟩ (9 / 10 : ℝ) := Iv.mem_pt_r (9 / 10 : ℚ) (9 / 10 : ℝ) (by push_cast; norm_num)
  have h_c6 : Iv.mem ⟨(1 : ℚ), (1 : ℚ)⟩ (1 : ℝ) := Iv.mem_pt_r (1 : ℚ) (1 : ℝ) (by push_cast; norm_num)
  have h_c7 : Iv.mem ⟨(5814007 / 20000000 : ℚ), (5814007 / 20000000 : ℚ)⟩ (5814007 / 20000000 : ℝ) := Iv.mem_pt_r (5814007 / 20000000 : ℚ) (5814007 / 20000000 : ℝ) (by push_cast; norm_num)
  have h_m1 : Iv.mem ⟨(130903551 / 500000000 : ℚ), (130912551 / 500000000 : ℚ)⟩ ((9 / 10 : ℝ) * a1) := Iv.mem_mul_pp h_c5 hi_a1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s2 : Iv.mem ⟨(1804703 / 62500000 : ℚ), (451457 / 15625000 : ℚ)⟩ ((5814007 / 20000000 : ℝ) - ((9 / 10 : ℝ) * a1)) := Iv.mem_sub_b h_c7 h_m1 (by norm_num) (by norm_num)
  have h_m3 : Iv.mem ⟨(52326063 / 200000000 : ℚ), (52326063 / 200000000 : ℚ)⟩ ((9 / 10 : ℝ) * (5814007 / 20000000 : ℝ)) := Iv.mem_mul_pp h_c5 h_c7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s4 : Iv.mem ⟨(1103501 / 40000000 : ℚ), (1104301 / 40000000 : ℚ)⟩ (a3 - ((9 / 10 : ℝ) * (5814007 / 20000000 : ℝ))) := Iv.mem_sub_b hi_a3 h_m3 (by norm_num) (by norm_num)
  have h_q5 : Iv.mem ⟨(2115523415359 / 25000000000000 : ℚ), (8463257288557 / 100000000000000 : ℚ)⟩ (a1 ^ 2) := Iv.mem_sq_nn hi_a1 (by norm_num) (by norm_num) (by norm_num)
  have h_m6 : Iv.mem ⟨(2115523415359 / 12500000000000 : ℚ), (8463257288557 / 50000000000000 : ℚ)⟩ ((2 : ℝ) * (a1 ^ 2)) := Iv.mem_mul_pp h_c2 h_q5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a7 : Iv.mem ⟨(3365523415359 / 12500000000000 : ℚ), (13463257288557 / 50000000000000 : ℚ)⟩ ((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) := Iv.mem_add_b h_c1 h_m6 (by norm_num) (by norm_num)
  have h_q8 : Iv.mem ⟨(41688997353 / 50000000000000 : ℚ), (83481977999 / 100000000000000 : ℚ)⟩ (((5814007 / 20000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2) := Iv.mem_sq_nn h_s2 (by norm_num) (by norm_num) (by norm_num)
  have h_m9 : Iv.mem ⟨(41688997353 / 25000000000000 : ℚ), (83481977999 / 50000000000000 : ℚ)⟩ ((2 : ℝ) * (((5814007 / 20000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2)) := Iv.mem_mul_pp h_c2 h_q8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a10 : Iv.mem ⟨(6772735828071 / 25000000000000 : ℚ), (3386684816639 / 12500000000000 : ℚ)⟩ (((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((5814007 / 20000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) := Iv.mem_add_b h_a7 h_m9 (by norm_num) (by norm_num)
  have h_q11 : Iv.mem ⟨(38053576781 / 50000000000000 : ℚ), (76217543663 / 100000000000000 : ℚ)⟩ ((a3 - ((9 / 10 : ℝ) * (5814007 / 20000000 : ℝ))) ^ 2) := Iv.mem_sq_nn h_s4 (by norm_num) (by norm_num) (by norm_num)
  have h_m12 : Iv.mem ⟨(38053576781 / 25000000000000 : ℚ), (76217543663 / 50000000000000 : ℚ)⟩ ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (5814007 / 20000000 : ℝ))) ^ 2)) := Iv.mem_mul_pp h_c2 h_q11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a13 : Iv.mem ⟨(1702697351213 / 6250000000000 : ℚ), (13622956810219 / 50000000000000 : ℚ)⟩ ((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((5814007 / 20000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (5814007 / 20000000 : ℝ))) ^ 2))) := Iv.mem_add_b h_a10 h_m12 (by norm_num) (by norm_num)
  have h_a14 : Iv.mem ⟨(2327697351213 / 6250000000000 : ℚ), (18622956810219 / 50000000000000 : ℚ)⟩ (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((5814007 / 20000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (5814007 / 20000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) := Iv.mem_add_b h_a13 h_c1 (by norm_num) (by norm_num)
  have h_i15 : Iv.mem ⟨(1 / 10 : ℚ), (1 / 10 : ℚ)⟩ ((10 : ℝ)⁻¹) := Iv.mem_inv_pos_b h_c3 (by norm_num) (by norm_num) (by norm_num)
  have h_m16 : Iv.mem ⟨(186215788097 / 5000000000000 : ℚ), (931147840511 / 25000000000000 : ℚ)⟩ ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((5814007 / 20000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (5814007 / 20000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) := Iv.mem_mul_pp h_a14 h_i15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a17 : Iv.mem ⟨(5186215788097 / 5000000000000 : ℚ), (25931147840511 / 25000000000000 : ℚ)⟩ ((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((5814007 / 20000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (5814007 / 20000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) := Iv.mem_add_b h_c6 h_m16 (by norm_num) (by norm_num)
  have h_m18 : Iv.mem ⟨(6 : ℚ), (6 : ℚ)⟩ ((3 : ℝ) * (2 : ℝ)) := Iv.mem_mul_pp h_c4 h_c2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m19 : Iv.mem ⟨(3310503 / 20000000 : ℚ), (3312903 / 20000000 : ℚ)⟩ (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (5814007 / 20000000 : ℝ)))) := Iv.mem_mul_pp h_m18 h_s4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a20 : Iv.mem ⟨(6013841538097 / 5000000000000 : ℚ), (30072276590511 / 25000000000000 : ℚ)⟩ (((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((5814007 / 20000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (5814007 / 20000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (5814007 / 20000000 : ℝ))))) := Iv.mem_add_b h_a17 h_m19 (by norm_num) (by norm_num)
  have h_m21 : Iv.mem ⟨(3 / 10 : ℚ), (3 / 10 : ℚ)⟩ ((3 : ℝ) * (1 / 10 : ℝ)) := Iv.mem_mul_pp h_c4 h_c1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i22 : Iv.mem ⟨(20783261889697 / 25000000000000 : ℚ), (41570766109529 / 50000000000000 : ℚ)⟩ ((((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((5814007 / 20000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (5814007 / 20000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (5814007 / 20000000 : ℝ)))))⁻¹) := Iv.mem_inv_pos_b h_a20 (by norm_num) (by norm_num) (by norm_num)
  have h_m23 : Iv.mem ⟨(3096137193613 / 100000000000000 : ℚ), (3096682327303 / 100000000000000 : ℚ)⟩ (((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((5814007 / 20000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (5814007 / 20000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) * ((((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((5814007 / 20000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (5814007 / 20000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (5814007 / 20000000 : ℝ)))))⁻¹)) := Iv.mem_mul_pp h_m16 h_i22 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s24 : Iv.mem ⟨(96903317672697 / 100000000000000 : ℚ), (96903862806387 / 100000000000000 : ℚ)⟩ ((1 : ℝ) - (((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((5814007 / 20000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (5814007 / 20000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) * ((((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((5814007 / 20000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (5814007 / 20000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (5814007 / 20000000 : ℝ)))))⁻¹))) := Iv.mem_sub_b h_c6 h_m23 (by norm_num) (by norm_num)
  have h_m25 : Iv.mem ⟨(29070995301809 / 100000000000000 : ℚ), (29071158841917 / 100000000000000 : ℚ)⟩ (((3 : ℝ) * (1 / 10 : ℝ)) * ((1 : ℝ) - (((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((5814007 / 20000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (5814007 / 20000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) * ((((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((5814007 / 20000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (5814007 / 20000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (5814007 / 20000000 : ℝ)))))⁻¹)))) := Iv.mem_mul_pp h_m21 h_s24 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s26 : Iv.mem ⟨(-1123841917 / 100000000000000 : ℚ), (-960301809 / 100000000000000 : ℚ)⟩ ((5814007 / 20000000 : ℝ) - (((3 : ℝ) * (1 / 10 : ℝ)) * ((1 : ℝ) - (((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((5814007 / 20000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (5814007 / 20000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) * ((((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((5814007 / 20000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (5814007 / 20000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (5814007 / 20000000 : ℝ)))))⁻¹))))) := Iv.mem_sub_b h_c7 h_m25 (by norm_num) (by norm_num)
  exact h_s26
private lemma s1_r2_lo (a1 a3 : ℝ)
    (ha1 : Iv.mem ⟨(14544839 / 50000000 : ℚ), (14545839 / 50000000 : ℚ)⟩ a1)
    (ha3 : Iv.mem ⟨(3615223 / 12500000 : ℚ), (3615473 / 12500000 : ℚ)⟩ a3) :
    r2Raw fn23Params a1 (5814007 / 20000000 : ℚ) a3 < 0 := by
  have h := s1_r2_lo_op a1 a3 ha1 ha3
  unfold r2Raw fn23Params; dsimp only; push_cast
  exact lt_of_le_of_lt h.2 (by norm_num)

set_option maxHeartbeats 800000 in
private lemma s1_r2_hi_op (a1 : ℝ) (a3 : ℝ)
    (hi_a1 : Iv.mem ⟨(14544839 / 50000000 : ℚ), (14545839 / 50000000 : ℚ)⟩ a1)
    (hi_a3 : Iv.mem ⟨(3615223 / 12500000 : ℚ), (3615473 / 12500000 : ℚ)⟩ a3) :
    Iv.mem ⟨(960346281 / 100000000000000 : ℚ), (1123909663 / 100000000000000 : ℚ)⟩ ((5814407 / 20000000 : ℝ) - (((3 : ℝ) * (1 / 10 : ℝ)) * ((1 : ℝ) - (((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((5814407 / 20000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (5814407 / 20000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) * ((((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((5814407 / 20000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (5814407 / 20000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (5814407 / 20000000 : ℝ)))))⁻¹))))) := by
  have h_c1 : Iv.mem ⟨(1 / 10 : ℚ), (1 / 10 : ℚ)⟩ (1 / 10 : ℝ) := Iv.mem_pt_r (1 / 10 : ℚ) (1 / 10 : ℝ) (by push_cast; norm_num)
  have h_c2 : Iv.mem ⟨(2 : ℚ), (2 : ℚ)⟩ (2 : ℝ) := Iv.mem_pt_r (2 : ℚ) (2 : ℝ) (by push_cast; norm_num)
  have h_c3 : Iv.mem ⟨(10 : ℚ), (10 : ℚ)⟩ (10 : ℝ) := Iv.mem_pt_r (10 : ℚ) (10 : ℝ) (by push_cast; norm_num)
  have h_c4 : Iv.mem ⟨(3 : ℚ), (3 : ℚ)⟩ (3 : ℝ) := Iv.mem_pt_r (3 : ℚ) (3 : ℝ) (by push_cast; norm_num)
  have h_c5 : Iv.mem ⟨(9 / 10 : ℚ), (9 / 10 : ℚ)⟩ (9 / 10 : ℝ) := Iv.mem_pt_r (9 / 10 : ℚ) (9 / 10 : ℝ) (by push_cast; norm_num)
  have h_c6 : Iv.mem ⟨(1 : ℚ), (1 : ℚ)⟩ (1 : ℝ) := Iv.mem_pt_r (1 : ℚ) (1 : ℝ) (by push_cast; norm_num)
  have h_c7 : Iv.mem ⟨(5814407 / 20000000 : ℚ), (5814407 / 20000000 : ℚ)⟩ (5814407 / 20000000 : ℝ) := Iv.mem_pt_r (5814407 / 20000000 : ℚ) (5814407 / 20000000 : ℝ) (by push_cast; norm_num)
  have h_m1 : Iv.mem ⟨(130903551 / 500000000 : ℚ), (130912551 / 500000000 : ℚ)⟩ ((9 / 10 : ℝ) * a1) := Iv.mem_mul_pp h_c5 hi_a1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s2 : Iv.mem ⟨(1805953 / 62500000 : ℚ), (903539 / 31250000 : ℚ)⟩ ((5814407 / 20000000 : ℝ) - ((9 / 10 : ℝ) * a1)) := Iv.mem_sub_b h_c7 h_m1 (by norm_num) (by norm_num)
  have h_m3 : Iv.mem ⟨(52329663 / 200000000 : ℚ), (52329663 / 200000000 : ℚ)⟩ ((9 / 10 : ℝ) * (5814407 / 20000000 : ℝ)) := Iv.mem_mul_pp h_c5 h_c7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s4 : Iv.mem ⟨(1102781 / 40000000 : ℚ), (1103581 / 40000000 : ℚ)⟩ (a3 - ((9 / 10 : ℝ) * (5814407 / 20000000 : ℝ))) := Iv.mem_sub_b hi_a3 h_m3 (by norm_num) (by norm_num)
  have h_q5 : Iv.mem ⟨(2115523415359 / 25000000000000 : ℚ), (8463257288557 / 100000000000000 : ℚ)⟩ (a1 ^ 2) := Iv.mem_sq_nn hi_a1 (by norm_num) (by norm_num) (by norm_num)
  have h_m6 : Iv.mem ⟨(2115523415359 / 12500000000000 : ℚ), (8463257288557 / 50000000000000 : ℚ)⟩ ((2 : ℝ) * (a1 ^ 2)) := Iv.mem_mul_pp h_c2 h_q5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a7 : Iv.mem ⟨(3365523415359 / 12500000000000 : ℚ), (13463257288557 / 50000000000000 : ℚ)⟩ ((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) := Iv.mem_add_b h_c1 h_m6 (by norm_num) (by norm_num)
  have h_q8 : Iv.mem ⟨(41746767849 / 50000000000000 : ℚ), (83597590991 / 100000000000000 : ℚ)⟩ (((5814407 / 20000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2) := Iv.mem_sq_nn h_s2 (by norm_num) (by norm_num) (by norm_num)
  have h_m9 : Iv.mem ⟨(41746767849 / 25000000000000 : ℚ), (83597590991 / 50000000000000 : ℚ)⟩ ((2 : ℝ) * (((5814407 / 20000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2)) := Iv.mem_mul_pp h_c2 h_q8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a10 : Iv.mem ⟨(6772793598567 / 25000000000000 : ℚ), (3386713719887 / 12500000000000 : ℚ)⟩ (((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((5814407 / 20000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) := Iv.mem_add_b h_a7 h_m9 (by norm_num) (by norm_num)
  have h_q11 : Iv.mem ⟨(9500983859 / 12500000000000 : ℚ), (76118188973 / 100000000000000 : ℚ)⟩ ((a3 - ((9 / 10 : ℝ) * (5814407 / 20000000 : ℝ))) ^ 2) := Iv.mem_sq_nn h_s4 (by norm_num) (by norm_num) (by norm_num)
  have h_m12 : Iv.mem ⟨(9500983859 / 6250000000000 : ℚ), (76118188973 / 50000000000000 : ℚ)⟩ ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (5814407 / 20000000 : ℝ))) ^ 2)) := Iv.mem_mul_pp h_c2 h_q11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a13 : Iv.mem ⟨(6810797534003 / 25000000000000 : ℚ), (13622973068521 / 50000000000000 : ℚ)⟩ ((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((5814407 / 20000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (5814407 / 20000000 : ℝ))) ^ 2))) := Iv.mem_add_b h_a10 h_m12 (by norm_num) (by norm_num)
  have h_a14 : Iv.mem ⟨(9310797534003 / 25000000000000 : ℚ), (18622973068521 / 50000000000000 : ℚ)⟩ (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((5814407 / 20000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (5814407 / 20000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) := Iv.mem_add_b h_a13 h_c1 (by norm_num) (by norm_num)
  have h_i15 : Iv.mem ⟨(1 / 10 : ℚ), (1 / 10 : ℚ)⟩ ((10 : ℝ)⁻¹) := Iv.mem_inv_pos_b h_c3 (by norm_num) (by norm_num) (by norm_num)
  have h_m16 : Iv.mem ⟨(3724319013601 / 100000000000000 : ℚ), (744918922741 / 20000000000000 : ℚ)⟩ ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((5814407 / 20000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (5814407 / 20000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) := Iv.mem_mul_pp h_a14 h_i15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a17 : Iv.mem ⟨(103724319013601 / 100000000000000 : ℚ), (20744918922741 / 20000000000000 : ℚ)⟩ ((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((5814407 / 20000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (5814407 / 20000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) := Iv.mem_add_b h_c6 h_m16 (by norm_num) (by norm_num)
  have h_m18 : Iv.mem ⟨(6 : ℚ), (6 : ℚ)⟩ ((3 : ℝ) * (2 : ℝ)) := Iv.mem_mul_pp h_c4 h_c2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m19 : Iv.mem ⟨(3308343 / 20000000 : ℚ), (3310743 / 20000000 : ℚ)⟩ (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (5814407 / 20000000 : ℝ)))) := Iv.mem_mul_pp h_m18 h_s4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a20 : Iv.mem ⟨(120266034013601 / 100000000000000 : ℚ), (24055661922741 / 20000000000000 : ℚ)⟩ (((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((5814407 / 20000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (5814407 / 20000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (5814407 / 20000000 : ℝ))))) := Iv.mem_add_b h_a17 h_m19 (by norm_num) (by norm_num)
  have h_m21 : Iv.mem ⟨(3 / 10 : ℚ), (3 / 10 : ℚ)⟩ ((3 : ℝ) * (1 / 10 : ℝ)) := Iv.mem_mul_pp h_c4 h_c1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i22 : Iv.mem ⟨(83140509973217 / 100000000000000 : ℚ), (1039362451961 / 1250000000000 : ℚ)⟩ ((((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((5814407 / 20000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (5814407 / 20000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (5814407 / 20000000 : ℝ)))))⁻¹) := Iv.mem_inv_pos_b h_a20 (by norm_num) (by norm_num) (by norm_num)
  have h_m23 : Iv.mem ⟨(3096417820937 / 100000000000000 : ℚ), (3096963032209 / 100000000000000 : ℚ)⟩ (((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((5814407 / 20000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (5814407 / 20000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) * ((((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((5814407 / 20000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (5814407 / 20000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (5814407 / 20000000 : ℝ)))))⁻¹)) := Iv.mem_mul_pp h_m16 h_i22 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s24 : Iv.mem ⟨(96903036967791 / 100000000000000 : ℚ), (96903582179063 / 100000000000000 : ℚ)⟩ ((1 : ℝ) - (((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((5814407 / 20000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (5814407 / 20000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) * ((((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((5814407 / 20000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (5814407 / 20000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (5814407 / 20000000 : ℝ)))))⁻¹))) := Iv.mem_sub_b h_c6 h_m23 (by norm_num) (by norm_num)
  have h_m25 : Iv.mem ⟨(29070911090337 / 100000000000000 : ℚ), (29071074653719 / 100000000000000 : ℚ)⟩ (((3 : ℝ) * (1 / 10 : ℝ)) * ((1 : ℝ) - (((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((5814407 / 20000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (5814407 / 20000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) * ((((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((5814407 / 20000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (5814407 / 20000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (5814407 / 20000000 : ℝ)))))⁻¹)))) := Iv.mem_mul_pp h_m21 h_s24 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s26 : Iv.mem ⟨(960346281 / 100000000000000 : ℚ), (1123909663 / 100000000000000 : ℚ)⟩ ((5814407 / 20000000 : ℝ) - (((3 : ℝ) * (1 / 10 : ℝ)) * ((1 : ℝ) - (((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((5814407 / 20000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (5814407 / 20000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) * ((((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((5814407 / 20000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (5814407 / 20000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (5814407 / 20000000 : ℝ)))))⁻¹))))) := Iv.mem_sub_b h_c7 h_m25 (by norm_num) (by norm_num)
  exact h_s26
private lemma s1_r2_hi (a1 a3 : ℝ)
    (ha1 : Iv.mem ⟨(14544839 / 50000000 : ℚ), (14545839 / 50000000 : ℚ)⟩ a1)
    (ha3 : Iv.mem ⟨(3615223 / 12500000 : ℚ), (3615473 / 12500000 : ℚ)⟩ a3) :
    0 < r2Raw fn23Params a1 (5814407 / 20000000 : ℚ) a3 := by
  have h := s1_r2_hi_op a1 a3 ha1 ha3
  unfold r2Raw fn23Params; dsimp only; push_cast
  exact lt_of_lt_of_le (by norm_num) h.1

set_option maxHeartbeats 800000 in
private lemma s1dr_d1 (a1 : ℝ) (a2 : ℝ) (a3 : ℝ)
    (hi_a1 : Iv.mem ⟨(14544839 / 50000000 : ℚ), (14545839 / 50000000 : ℚ)⟩ a1)
    (hi_a2 : Iv.mem ⟨(5814007 / 20000000 : ℚ), (5814407 / 20000000 : ℚ)⟩ a2)
    (hi_a3 : Iv.mem ⟨(3615223 / 12500000 : ℚ), (3615473 / 12500000 : ℚ)⟩ a3) :
    Iv.mem ⟨(1804703 / 62500000 : ℚ), (903539 / 31250000 : ℚ)⟩ (a2 - ((9 / 10 : ℝ) * a1)) ∧
    Iv.mem ⟨(1102781 / 40000000 : ℚ), (1104301 / 40000000 : ℚ)⟩ (a3 - ((9 / 10 : ℝ) * a2)) ∧
    Iv.mem ⟨(9310739763507 / 25000000000000 : ℚ), (18623072423211 / 50000000000000 : ℚ)⟩ (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ)) ∧
    Iv.mem ⟨(1862147952701 / 50000000000000 : ℚ), (3724614484643 / 100000000000000 : ℚ)⟩ ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) := by
  have h_c1 : Iv.mem ⟨(1 / 10 : ℚ), (1 / 10 : ℚ)⟩ (1 / 10 : ℝ) := Iv.mem_pt_r (1 / 10 : ℚ) (1 / 10 : ℝ) (by push_cast; norm_num)
  have h_c2 : Iv.mem ⟨(2 : ℚ), (2 : ℚ)⟩ (2 : ℝ) := Iv.mem_pt_r (2 : ℚ) (2 : ℝ) (by push_cast; norm_num)
  have h_c3 : Iv.mem ⟨(10 : ℚ), (10 : ℚ)⟩ (10 : ℝ) := Iv.mem_pt_r (10 : ℚ) (10 : ℝ) (by push_cast; norm_num)
  have h_c4 : Iv.mem ⟨(9 / 10 : ℚ), (9 / 10 : ℚ)⟩ (9 / 10 : ℝ) := Iv.mem_pt_r (9 / 10 : ℚ) (9 / 10 : ℝ) (by push_cast; norm_num)
  have h_m1 : Iv.mem ⟨(130903551 / 500000000 : ℚ), (130912551 / 500000000 : ℚ)⟩ ((9 / 10 : ℝ) * a1) := Iv.mem_mul_pp h_c4 hi_a1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s2 : Iv.mem ⟨(1804703 / 62500000 : ℚ), (903539 / 31250000 : ℚ)⟩ (a2 - ((9 / 10 : ℝ) * a1)) := Iv.mem_sub_b hi_a2 h_m1 (by norm_num) (by norm_num)
  have h_m3 : Iv.mem ⟨(52326063 / 200000000 : ℚ), (52329663 / 200000000 : ℚ)⟩ ((9 / 10 : ℝ) * a2) := Iv.mem_mul_pp h_c4 hi_a2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s4 : Iv.mem ⟨(1102781 / 40000000 : ℚ), (1104301 / 40000000 : ℚ)⟩ (a3 - ((9 / 10 : ℝ) * a2)) := Iv.mem_sub_b hi_a3 h_m3 (by norm_num) (by norm_num)
  have h_q5 : Iv.mem ⟨(2115523415359 / 25000000000000 : ℚ), (8463257288557 / 100000000000000 : ℚ)⟩ (a1 ^ 2) := Iv.mem_sq_nn hi_a1 (by norm_num) (by norm_num) (by norm_num)
  have h_m6 : Iv.mem ⟨(2115523415359 / 12500000000000 : ℚ), (8463257288557 / 50000000000000 : ℚ)⟩ ((2 : ℝ) * (a1 ^ 2)) := Iv.mem_mul_pp h_c2 h_q5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a7 : Iv.mem ⟨(3365523415359 / 12500000000000 : ℚ), (13463257288557 / 50000000000000 : ℚ)⟩ ((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) := Iv.mem_add_b h_c1 h_m6 (by norm_num) (by norm_num)
  have h_q8 : Iv.mem ⟨(41688997353 / 50000000000000 : ℚ), (83597590991 / 100000000000000 : ℚ)⟩ ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2) := Iv.mem_sq_nn h_s2 (by norm_num) (by norm_num) (by norm_num)
  have h_m9 : Iv.mem ⟨(41688997353 / 25000000000000 : ℚ), (83597590991 / 50000000000000 : ℚ)⟩ ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2)) := Iv.mem_mul_pp h_c2 h_q8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a10 : Iv.mem ⟨(6772735828071 / 25000000000000 : ℚ), (3386713719887 / 12500000000000 : ℚ)⟩ (((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) := Iv.mem_add_b h_a7 h_m9 (by norm_num) (by norm_num)
  have h_q11 : Iv.mem ⟨(9500983859 / 12500000000000 : ℚ), (76217543663 / 100000000000000 : ℚ)⟩ ((a3 - ((9 / 10 : ℝ) * a2)) ^ 2) := Iv.mem_sq_nn h_s4 (by norm_num) (by norm_num) (by norm_num)
  have h_m12 : Iv.mem ⟨(9500983859 / 6250000000000 : ℚ), (76217543663 / 50000000000000 : ℚ)⟩ ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * a2)) ^ 2)) := Iv.mem_mul_pp h_c2 h_q11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a13 : Iv.mem ⟨(6810739763507 / 25000000000000 : ℚ), (13623072423211 / 50000000000000 : ℚ)⟩ ((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * a2)) ^ 2))) := Iv.mem_add_b h_a10 h_m12 (by norm_num) (by norm_num)
  have h_a14 : Iv.mem ⟨(9310739763507 / 25000000000000 : ℚ), (18623072423211 / 50000000000000 : ℚ)⟩ (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ)) := Iv.mem_add_b h_a13 h_c1 (by norm_num) (by norm_num)
  have h_i15 : Iv.mem ⟨(1 / 10 : ℚ), (1 / 10 : ℚ)⟩ ((10 : ℝ)⁻¹) := Iv.mem_inv_pos_b h_c3 (by norm_num) (by norm_num) (by norm_num)
  have h_m16 : Iv.mem ⟨(1862147952701 / 50000000000000 : ℚ), (3724614484643 / 100000000000000 : ℚ)⟩ ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) := Iv.mem_mul_pp h_a14 h_i15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h_s2, h_s4, h_a14, h_m16⟩

set_option maxHeartbeats 800000 in
private lemma s1dr_d2 (a3 : ℝ) (da2 : ℝ) (da3 : ℝ) (ti3 : ℝ) (kap : ℝ)
    (hi_a3 : Iv.mem ⟨(3615223 / 12500000 : ℚ), (3615473 / 12500000 : ℚ)⟩ a3)
    (hi_da2 : Iv.mem ⟨(1804703 / 62500000 : ℚ), (903539 / 31250000 : ℚ)⟩ da2)
    (hi_da3 : Iv.mem ⟨(1102781 / 40000000 : ℚ), (1104301 / 40000000 : ℚ)⟩ da3)
    (hi_ti3 : Iv.mem ⟨(9310739763507 / 25000000000000 : ℚ), (18623072423211 / 50000000000000 : ℚ)⟩ ti3)
    (hi_kap : Iv.mem ⟨(1862147952701 / 50000000000000 : ℚ), (3724614484643 / 100000000000000 : ℚ)⟩ kap) :
    Iv.mem ⟨(520216199221079 / 50000000000000 : ℚ), (1040440201205921 / 100000000000000 : ℚ)⟩ (((10 : ℝ) + ti3) + ((((2 : ℝ) * a3) * (2 : ℝ)) * da3)) ∧
    Iv.mem ⟨(23308343 / 20000000 : ℚ), (23312903 / 20000000 : ℚ)⟩ ((1 : ℝ) + (((3 : ℝ) * (2 : ℝ)) * da3)) ∧
    Iv.mem ⟨(60133005452701 / 50000000000000 : ℚ), (120289129484643 / 100000000000000 : ℚ)⟩ (kap + ((1 : ℝ) + (((3 : ℝ) * (2 : ℝ)) * da3))) ∧
    Iv.mem ⟨(-90045599138433 / 100000000000000 : ℚ), (-90044792847537 / 100000000000000 : ℚ)⟩ ((-(((((2 : ℝ) * a3) * (2 : ℝ)) * (da2 - ((9 / 10 : ℝ) * da3))) * ((((10 : ℝ) + ti3) + ((((2 : ℝ) * a3) * (2 : ℝ)) * da3))⁻¹))) - (9 / 10 : ℝ)) := by
  have h_c1 : Iv.mem ⟨(2 : ℚ), (2 : ℚ)⟩ (2 : ℝ) := Iv.mem_pt_r (2 : ℚ) (2 : ℝ) (by push_cast; norm_num)
  have h_c2 : Iv.mem ⟨(10 : ℚ), (10 : ℚ)⟩ (10 : ℝ) := Iv.mem_pt_r (10 : ℚ) (10 : ℝ) (by push_cast; norm_num)
  have h_c3 : Iv.mem ⟨(3 : ℚ), (3 : ℚ)⟩ (3 : ℝ) := Iv.mem_pt_r (3 : ℚ) (3 : ℝ) (by push_cast; norm_num)
  have h_c4 : Iv.mem ⟨(9 / 10 : ℚ), (9 / 10 : ℚ)⟩ (9 / 10 : ℝ) := Iv.mem_pt_r (9 / 10 : ℚ) (9 / 10 : ℝ) (by push_cast; norm_num)
  have h_c5 : Iv.mem ⟨(1 : ℚ), (1 : ℚ)⟩ (1 : ℝ) := Iv.mem_pt_r (1 : ℚ) (1 : ℝ) (by push_cast; norm_num)
  have h_m1 : Iv.mem ⟨(3615223 / 6250000 : ℚ), (3615473 / 6250000 : ℚ)⟩ ((2 : ℝ) * a3) := Iv.mem_mul_pp h_c1 hi_a3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m2 : Iv.mem ⟨(3615223 / 3125000 : ℚ), (3615473 / 3125000 : ℚ)⟩ (((2 : ℝ) * a3) * (2 : ℝ)) := Iv.mem_mul_pp h_m1 h_c1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m3 : Iv.mem ⟨(9925029 / 400000000 : ℚ), (9938709 / 400000000 : ℚ)⟩ ((9 / 10 : ℝ) * da3) := Iv.mem_mul_pp h_c4 hi_da3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s4 : Iv.mem ⟨(8056951 / 2000000000 : ℚ), (8201351 / 2000000000 : ℚ)⟩ (da2 - ((9 / 10 : ℝ) * da3)) := Iv.mem_sub_b hi_da2 h_m3 (by norm_num) (by norm_num)
  have h_m5 : Iv.mem ⟨(466042793041 / 100000000000000 : ℚ), (94885641933 / 20000000000000 : ℚ)⟩ ((((2 : ℝ) * a3) * (2 : ℝ)) * (da2 - ((9 / 10 : ℝ) * da3))) := Iv.mem_mul_pp h_m2 h_s4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a6 : Iv.mem ⟨(259310739763507 / 25000000000000 : ℚ), (518623072423211 / 50000000000000 : ℚ)⟩ ((10 : ℝ) + ti3) := Iv.mem_add_b h_c2 hi_ti3 (by norm_num) (by norm_num)
  have h_m7 : Iv.mem ⟨(3615223 / 6250000 : ℚ), (3615473 / 6250000 : ℚ)⟩ ((2 : ℝ) * a3) := Iv.mem_mul_pp h_c1 hi_a3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m8 : Iv.mem ⟨(3615223 / 3125000 : ℚ), (3615473 / 3125000 : ℚ)⟩ (((2 : ℝ) * a3) * (2 : ℝ)) := Iv.mem_mul_pp h_m7 h_c1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m9 : Iv.mem ⟨(318943938813 / 10000000000000 : ℚ), (3194056359499 / 100000000000000 : ℚ)⟩ ((((2 : ℝ) * a3) * (2 : ℝ)) * da3) := Iv.mem_mul_pp h_m8 hi_da3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a10 : Iv.mem ⟨(520216199221079 / 50000000000000 : ℚ), (1040440201205921 / 100000000000000 : ℚ)⟩ (((10 : ℝ) + ti3) + ((((2 : ℝ) * a3) * (2 : ℝ)) * da3)) := Iv.mem_add_b h_a6 h_m9 (by norm_num) (by norm_num)
  have h_i11 : Iv.mem ⟨(300353638429 / 3125000000000 : ℚ), (384455540407 / 4000000000000 : ℚ)⟩ ((((10 : ℝ) + ti3) + ((((2 : ℝ) * a3) * (2 : ℝ)) * da3))⁻¹) := Iv.mem_inv_pos_b h_a10 (by norm_num) (by norm_num) (by norm_num)
  have h_m12 : Iv.mem ⟨(44792847537 / 100000000000000 : ℚ), (45599138433 / 100000000000000 : ℚ)⟩ (((((2 : ℝ) * a3) * (2 : ℝ)) * (da2 - ((9 / 10 : ℝ) * da3))) * ((((10 : ℝ) + ti3) + ((((2 : ℝ) * a3) * (2 : ℝ)) * da3))⁻¹)) := Iv.mem_mul_pp h_m5 h_i11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_n13 : Iv.mem ⟨(-45599138433 / 100000000000000 : ℚ), (-44792847537 / 100000000000000 : ℚ)⟩ (-(((((2 : ℝ) * a3) * (2 : ℝ)) * (da2 - ((9 / 10 : ℝ) * da3))) * ((((10 : ℝ) + ti3) + ((((2 : ℝ) * a3) * (2 : ℝ)) * da3))⁻¹))) := Iv.mem_neg_b h_m12 (by norm_num) (by norm_num)
  have h_m14 : Iv.mem ⟨(6 : ℚ), (6 : ℚ)⟩ ((3 : ℝ) * (2 : ℝ)) := Iv.mem_mul_pp h_c3 h_c1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m15 : Iv.mem ⟨(3308343 / 20000000 : ℚ), (3312903 / 20000000 : ℚ)⟩ (((3 : ℝ) * (2 : ℝ)) * da3) := Iv.mem_mul_pp h_m14 hi_da3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a16 : Iv.mem ⟨(23308343 / 20000000 : ℚ), (23312903 / 20000000 : ℚ)⟩ ((1 : ℝ) + (((3 : ℝ) * (2 : ℝ)) * da3)) := Iv.mem_add_b h_c5 h_m15 (by norm_num) (by norm_num)
  have h_a17 : Iv.mem ⟨(60133005452701 / 50000000000000 : ℚ), (120289129484643 / 100000000000000 : ℚ)⟩ (kap + ((1 : ℝ) + (((3 : ℝ) * (2 : ℝ)) * da3))) := Iv.mem_add_b hi_kap h_a16 (by norm_num) (by norm_num)
  have h_s18 : Iv.mem ⟨(-90045599138433 / 100000000000000 : ℚ), (-90044792847537 / 100000000000000 : ℚ)⟩ ((-(((((2 : ℝ) * a3) * (2 : ℝ)) * (da2 - ((9 / 10 : ℝ) * da3))) * ((((10 : ℝ) + ti3) + ((((2 : ℝ) * a3) * (2 : ℝ)) * da3))⁻¹))) - (9 / 10 : ℝ)) := Iv.mem_sub_b h_n13 h_c4 (by norm_num) (by norm_num)
  exact ⟨h_a10, h_a16, h_a17, h_s18⟩

set_option maxHeartbeats 800000 in
private lemma s1dr_d3 (da2 : ℝ) (da3 : ℝ) (kap : ℝ) (num : ℝ) (den : ℝ) (d_da3 : ℝ)
    (hi_da2 : Iv.mem ⟨(1804703 / 62500000 : ℚ), (903539 / 31250000 : ℚ)⟩ da2)
    (hi_da3 : Iv.mem ⟨(1102781 / 40000000 : ℚ), (1104301 / 40000000 : ℚ)⟩ da3)
    (hi_kap : Iv.mem ⟨(1862147952701 / 50000000000000 : ℚ), (3724614484643 / 100000000000000 : ℚ)⟩ kap)
    (hi_num : Iv.mem ⟨(23308343 / 20000000 : ℚ), (23312903 / 20000000 : ℚ)⟩ num)
    (hi_den : Iv.mem ⟨(60133005452701 / 50000000000000 : ℚ), (120289129484643 / 100000000000000 : ℚ)⟩ den)
    (hi_d_da3 : Iv.mem ⟨(-90045599138433 / 100000000000000 : ℚ), (-90044792847537 / 100000000000000 : ℚ)⟩ d_da3) :
    Iv.mem ⟨(52105302540833 / 50000000000000 : ℚ), (104213326548789 / 100000000000000 : ℚ)⟩ ((1 : ℝ) - ((-((3 : ℝ) * (1 / 10 : ℝ))) * (((((((2 : ℝ) * (2 : ℝ)) * ((10 : ℝ)⁻¹)) * (da2 + (da3 * d_da3))) * num) - (kap * (((3 : ℝ) * (2 : ℝ)) * d_da3))) * ((den ^ 2)⁻¹)))) := by
  have h_c1 : Iv.mem ⟨(2 : ℚ), (2 : ℚ)⟩ (2 : ℝ) := Iv.mem_pt_r (2 : ℚ) (2 : ℝ) (by push_cast; norm_num)
  have h_c2 : Iv.mem ⟨(10 : ℚ), (10 : ℚ)⟩ (10 : ℝ) := Iv.mem_pt_r (10 : ℚ) (10 : ℝ) (by push_cast; norm_num)
  have h_c3 : Iv.mem ⟨(3 : ℚ), (3 : ℚ)⟩ (3 : ℝ) := Iv.mem_pt_r (3 : ℚ) (3 : ℝ) (by push_cast; norm_num)
  have h_c4 : Iv.mem ⟨(1 / 10 : ℚ), (1 / 10 : ℚ)⟩ (1 / 10 : ℝ) := Iv.mem_pt_r (1 / 10 : ℚ) (1 / 10 : ℝ) (by push_cast; norm_num)
  have h_m1 : Iv.mem ⟨(4 : ℚ), (4 : ℚ)⟩ ((2 : ℝ) * (2 : ℝ)) := Iv.mem_mul_pp h_c1 h_c1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i2 : Iv.mem ⟨(1 / 10 : ℚ), (1 / 10 : ℚ)⟩ ((10 : ℝ)⁻¹) := Iv.mem_inv_pos_b h_c2 (by norm_num) (by norm_num) (by norm_num)
  have h_m3 : Iv.mem ⟨(2 / 5 : ℚ), (2 / 5 : ℚ)⟩ (((2 : ℝ) * (2 : ℝ)) * ((10 : ℝ)⁻¹)) := Iv.mem_mul_pp h_m1 h_i2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m4 : Iv.mem ⟨(-497187225871 / 20000000000000 : ℚ), (-2482492167529 / 100000000000000 : ℚ)⟩ (da3 * d_da3) := Iv.mem_mul_pn hi_da3 hi_d_da3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a5 : Iv.mem ⟨(80317734129 / 20000000000000 : ℚ), (408832632471 / 100000000000000 : ℚ)⟩ (da2 + (da3 * d_da3)) := Iv.mem_add_b hi_da2 h_m4 (by norm_num) (by norm_num)
  have h_m6 : Iv.mem ⟨(80317734129 / 50000000000000 : ℚ), (163533052989 / 100000000000000 : ℚ)⟩ ((((2 : ℝ) * (2 : ℝ)) * ((10 : ℝ)⁻¹)) * (da2 + (da3 * d_da3))) := Iv.mem_mul_pp h_m3 h_a5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m7 : Iv.mem ⟨(6 : ℚ), (6 : ℚ)⟩ ((3 : ℝ) * (2 : ℝ)) := Iv.mem_mul_pp h_c3 h_c1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m8 : Iv.mem ⟨(-270136797415299 / 50000000000000 : ℚ), (-270134378542611 / 50000000000000 : ℚ)⟩ (((3 : ℝ) * (2 : ℝ)) * d_da3) := Iv.mem_mul_pn h_m7 hi_d_da3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_c5 : Iv.mem ⟨(1 : ℚ), (1 : ℚ)⟩ (1 : ℝ) := Iv.mem_pt_r (1 : ℚ) (1 : ℝ) (by push_cast; norm_num)
  have h_m9 : Iv.mem ⟨(3 / 10 : ℚ), (3 / 10 : ℚ)⟩ ((3 : ℝ) * (1 / 10 : ℝ)) := Iv.mem_mul_pp h_c3 h_c4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_n10 : Iv.mem ⟨(-3 / 10 : ℚ), (-3 / 10 : ℚ)⟩ (-((3 : ℝ) * (1 / 10 : ℝ))) := Iv.mem_neg_b h_m9 (by norm_num) (by norm_num)
  have h_m11 : Iv.mem ⟨(93603664803 / 50000000000000 : ℚ), (95310755041 / 50000000000000 : ℚ)⟩ (((((2 : ℝ) * (2 : ℝ)) * ((10 : ℝ)⁻¹)) * (da2 + (da3 * d_da3))) * num) := Iv.mem_mul_pp h_m6 hi_num (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m12 : Iv.mem ⟨(-10061554284881 / 50000000000000 : ℚ), (-20121207198291 / 100000000000000 : ℚ)⟩ (kap * (((3 : ℝ) * (2 : ℝ)) * d_da3)) := Iv.mem_mul_pn hi_kap h_m8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s13 : Iv.mem ⟨(20308414527897 / 100000000000000 : ℚ), (5078432519961 / 25000000000000 : ℚ)⟩ ((((((2 : ℝ) * (2 : ℝ)) * ((10 : ℝ)⁻¹)) * (da2 + (da3 * d_da3))) * num) - (kap * (((3 : ℝ) * (2 : ℝ)) * d_da3))) := Iv.mem_sub_b h_m11 h_m12 (by norm_num) (by norm_num)
  have h_q14 : Iv.mem ⟨(72319566895491 / 50000000000000 : ℚ), (144694746721733 / 100000000000000 : ℚ)⟩ (den ^ 2) := Iv.mem_sq_nn hi_den (by norm_num) (by norm_num) (by norm_num)
  have h_i15 : Iv.mem ⟨(34555504697179 / 50000000000000 : ℚ), (69137582187481 / 100000000000000 : ℚ)⟩ ((den ^ 2)⁻¹) := Iv.mem_inv_pos_b h_q14 (by norm_num) (by norm_num) (by norm_num)
  have h_m16 : Iv.mem ⟨(701767513611 / 5000000000000 : ℚ), (877776364331 / 6250000000000 : ℚ)⟩ (((((((2 : ℝ) * (2 : ℝ)) * ((10 : ℝ)⁻¹)) * (da2 + (da3 * d_da3))) * num) - (kap * (((3 : ℝ) * (2 : ℝ)) * d_da3))) * ((den ^ 2)⁻¹)) := Iv.mem_mul_pp h_s13 h_i15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m17 : Iv.mem ⟨(-4213326548789 / 100000000000000 : ℚ), (-2105302540833 / 50000000000000 : ℚ)⟩ ((-((3 : ℝ) * (1 / 10 : ℝ))) * (((((((2 : ℝ) * (2 : ℝ)) * ((10 : ℝ)⁻¹)) * (da2 + (da3 * d_da3))) * num) - (kap * (((3 : ℝ) * (2 : ℝ)) * d_da3))) * ((den ^ 2)⁻¹))) := Iv.mem_mul_np h_n10 h_m16 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s18 : Iv.mem ⟨(52105302540833 / 50000000000000 : ℚ), (104213326548789 / 100000000000000 : ℚ)⟩ ((1 : ℝ) - ((-((3 : ℝ) * (1 / 10 : ℝ))) * (((((((2 : ℝ) * (2 : ℝ)) * ((10 : ℝ)⁻¹)) * (da2 + (da3 * d_da3))) * num) - (kap * (((3 : ℝ) * (2 : ℝ)) * d_da3))) * ((den ^ 2)⁻¹)))) := Iv.mem_sub_b h_c5 h_m17 (by norm_num) (by norm_num)
  exact h_s18

private lemma s1_dr2_pos (a1 a2 a3 : ℝ)
    (ha1 : Iv.mem ⟨(14544839 / 50000000 : ℚ), (14545839 / 50000000 : ℚ)⟩ a1)
    (ha2 : Iv.mem ⟨(5814007 / 20000000 : ℚ), (5814407 / 20000000 : ℚ)⟩ a2)
    (ha3 : Iv.mem ⟨(3615223 / 12500000 : ℚ), (3615473 / 12500000 : ℚ)⟩ a3) :
    0 < dr2Raw fn23Params a1 a2 a3 ∧ 0 < df3da3 fn23Params a1 a2 a3 ∧
    den2Raw fn23Params a1 a2 a3 ≠ 0 := by
  have ⟨hda2, hda3, hti3, hkap⟩ := s1dr_d1 a1 a2 a3 ha1 ha2 ha3
  have ⟨hdf3, hnum, hden, hdda3⟩ := s1dr_d2 a3 _ _ _ _ ha3 hda2 hda3 hti3 hkap
  have hdr2 := s1dr_d3 _ _ _ _ _ _ hda2 hda3 hkap hnum hden hdda3
  exact ⟨lt_of_lt_of_le (by norm_num) hdr2.1,
         lt_of_lt_of_le (by norm_num) hdf3.1,
         ne_of_gt (lt_of_lt_of_le (by norm_num) hden.1)⟩

set_option maxHeartbeats 800000 in
private lemma s1_left_f3_lo_op (a1 : ℝ) (a2 : ℝ)
    (hi_a1 : Iv.mem ⟨(14544839 / 50000000 : ℚ), (14544839 / 50000000 : ℚ)⟩ a1)
    (hi_a2 : Iv.mem ⟨(5814210157013 / 20000000000000 : ℚ), (5814214157013 / 20000000000000 : ℚ)⟩ a2) :
    Iv.mem ⟨(-2756501 / 25000000000000 : ℚ), (-9782709 / 100000000000000 : ℚ)⟩ (((7230703080377 / 25000000000000 : ℝ) * ((10 : ℝ) + (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * (((7230703080377 / 25000000000000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ)))) - (((3 : ℝ) * (10 : ℝ)) * (1 / 10 : ℝ))) := by
  have h_c1 : Iv.mem ⟨(1 / 10 : ℚ), (1 / 10 : ℚ)⟩ (1 / 10 : ℝ) := Iv.mem_pt_r (1 / 10 : ℚ) (1 / 10 : ℝ) (by push_cast; norm_num)
  have h_c2 : Iv.mem ⟨(2 : ℚ), (2 : ℚ)⟩ (2 : ℝ) := Iv.mem_pt_r (2 : ℚ) (2 : ℝ) (by push_cast; norm_num)
  have h_c3 : Iv.mem ⟨(10 : ℚ), (10 : ℚ)⟩ (10 : ℝ) := Iv.mem_pt_r (10 : ℚ) (10 : ℝ) (by push_cast; norm_num)
  have h_c4 : Iv.mem ⟨(3 : ℚ), (3 : ℚ)⟩ (3 : ℝ) := Iv.mem_pt_r (3 : ℚ) (3 : ℝ) (by push_cast; norm_num)
  have h_c5 : Iv.mem ⟨(9 / 10 : ℚ), (9 / 10 : ℚ)⟩ (9 / 10 : ℝ) := Iv.mem_pt_r (9 / 10 : ℚ) (9 / 10 : ℝ) (by push_cast; norm_num)
  have h_c6 : Iv.mem ⟨(7230703080377 / 25000000000000 : ℚ), (7230703080377 / 25000000000000 : ℚ)⟩ (7230703080377 / 25000000000000 : ℝ) := Iv.mem_pt_r (7230703080377 / 25000000000000 : ℚ) (7230703080377 / 25000000000000 : ℝ) (by push_cast; norm_num)
  have h_m1 : Iv.mem ⟨(130903551 / 500000000 : ℚ), (130903551 / 500000000 : ℚ)⟩ ((9 / 10 : ℝ) * a1) := Iv.mem_mul_pp h_c5 hi_a1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s2 : Iv.mem ⟨(578068117013 / 20000000000000 : ℚ), (578072117013 / 20000000000000 : ℚ)⟩ (a2 - ((9 / 10 : ℝ) * a1)) := Iv.mem_sub_b hi_a2 h_m1 (by norm_num) (by norm_num)
  have h_m3 : Iv.mem ⟨(13081972853279 / 50000000000000 : ℚ), (26163963706559 / 100000000000000 : ℚ)⟩ ((9 / 10 : ℝ) * a2) := Iv.mem_mul_pp h_c5 hi_a2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s4 : Iv.mem ⟨(2758848614949 / 100000000000000 : ℚ), (55177332299 / 2000000000000 : ℚ)⟩ ((7230703080377 / 25000000000000 : ℝ) - ((9 / 10 : ℝ) * a2)) := Iv.mem_sub_b h_c6 h_m3 (by norm_num) (by norm_num)
  have h_q5 : Iv.mem ⟨(2115523415359 / 25000000000000 : ℚ), (8462093661437 / 100000000000000 : ℚ)⟩ (a1 ^ 2) := Iv.mem_sq_nn hi_a1 (by norm_num) (by norm_num) (by norm_num)
  have h_m6 : Iv.mem ⟨(2115523415359 / 12500000000000 : ℚ), (8462093661437 / 50000000000000 : ℚ)⟩ ((2 : ℝ) * (a1 ^ 2)) := Iv.mem_mul_pp h_c2 h_q5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a7 : Iv.mem ⟨(3365523415359 / 12500000000000 : ℚ), (13462093661437 / 50000000000000 : ℚ)⟩ ((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) := Iv.mem_add_b h_c1 h_m6 (by norm_num) (by norm_num)
  have h_q8 : Iv.mem ⟨(652661617 / 781250000000 : ℚ), (83541843117 / 100000000000000 : ℚ)⟩ ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2) := Iv.mem_sq_nn h_s2 (by norm_num) (by norm_num) (by norm_num)
  have h_m9 : Iv.mem ⟨(652661617 / 390625000000 : ℚ), (83541843117 / 50000000000000 : ℚ)⟩ ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2)) := Iv.mem_mul_pp h_c2 h_q8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a10 : Iv.mem ⟨(3386408587103 / 12500000000000 : ℚ), (6772817752277 / 25000000000000 : ℚ)⟩ (((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) := Iv.mem_add_b h_a7 h_m9 (by norm_num) (by norm_num)
  have h_q11 : Iv.mem ⟨(38056228401 / 50000000000000 : ℚ), (76113449991 / 100000000000000 : ℚ)⟩ (((7230703080377 / 25000000000000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2) := Iv.mem_sq_nn h_s4 (by norm_num) (by norm_num) (by norm_num)
  have h_m12 : Iv.mem ⟨(38056228401 / 25000000000000 : ℚ), (76113449991 / 50000000000000 : ℚ)⟩ ((2 : ℝ) * (((7230703080377 / 25000000000000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2)) := Iv.mem_mul_pp h_c2 h_q11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a13 : Iv.mem ⟨(6810873402607 / 25000000000000 : ℚ), (2724349790909 / 10000000000000 : ℚ)⟩ ((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * (((7230703080377 / 25000000000000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2))) := Iv.mem_add_b h_a10 h_m12 (by norm_num) (by norm_num)
  have h_a14 : Iv.mem ⟨(9310873402607 / 25000000000000 : ℚ), (3724349790909 / 10000000000000 : ℚ)⟩ (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * (((7230703080377 / 25000000000000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ)) := Iv.mem_add_b h_a13 h_c1 (by norm_num) (by norm_num)
  have h_a15 : Iv.mem ⟨(259310873402607 / 25000000000000 : ℚ), (103724349790909 / 10000000000000 : ℚ)⟩ ((10 : ℝ) + (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * (((7230703080377 / 25000000000000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ))) := Iv.mem_add_b h_c3 h_a14 (by norm_num) (by norm_num)
  have h_m16 : Iv.mem ⟨(74999997243499 / 25000000000000 : ℚ), (299999990217291 / 100000000000000 : ℚ)⟩ ((7230703080377 / 25000000000000 : ℝ) * ((10 : ℝ) + (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * (((7230703080377 / 25000000000000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ)))) := Iv.mem_mul_pp h_c6 h_a15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m17 : Iv.mem ⟨(30 : ℚ), (30 : ℚ)⟩ ((3 : ℝ) * (10 : ℝ)) := Iv.mem_mul_pp h_c4 h_c3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m18 : Iv.mem ⟨(3 : ℚ), (3 : ℚ)⟩ (((3 : ℝ) * (10 : ℝ)) * (1 / 10 : ℝ)) := Iv.mem_mul_pp h_m17 h_c1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s19 : Iv.mem ⟨(-2756501 / 25000000000000 : ℚ), (-9782709 / 100000000000000 : ℚ)⟩ (((7230703080377 / 25000000000000 : ℝ) * ((10 : ℝ) + (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * (((7230703080377 / 25000000000000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ)))) - (((3 : ℝ) * (10 : ℝ)) * (1 / 10 : ℝ))) := Iv.mem_sub_b h_m16 h_m18 (by norm_num) (by norm_num)
  exact h_s19
private lemma s1_left_f3_lo (a1 a2 : ℝ)
    (ha1 : Iv.mem ⟨(14544839 / 50000000 : ℚ), (14544839 / 50000000 : ℚ)⟩ a1)
    (ha2 : Iv.mem ⟨(5814210157013 / 20000000000000 : ℚ), (5814214157013 / 20000000000000 : ℚ)⟩ a2) :
    f3T23Z fn23Params a1 a2 (7230703080377 / 25000000000000 : ℚ) < 0 := by
  have h := s1_left_f3_lo_op a1 a2 ha1 ha2
  unfold f3T23Z fn23Params; dsimp only; push_cast
  exact lt_of_le_of_lt h.2 (by norm_num)

set_option maxHeartbeats 800000 in
private lemma s1_left_f3_hi_op (a1 : ℝ) (a2 : ℝ)
    (hi_a1 : Iv.mem ⟨(14544839 / 50000000 : ℚ), (14544839 / 50000000 : ℚ)⟩ a1)
    (hi_a2 : Iv.mem ⟨(5814210157013 / 20000000000000 : ℚ), (5814214157013 / 20000000000000 : ℚ)⟩ a2) :
    Iv.mem ⟨(9782701 / 100000000000000 : ℚ), (11025997 / 100000000000000 : ℚ)⟩ (((7230703580377 / 25000000000000 : ℝ) * ((10 : ℝ) + (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * (((7230703580377 / 25000000000000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ)))) - (((3 : ℝ) * (10 : ℝ)) * (1 / 10 : ℝ))) := by
  have h_c1 : Iv.mem ⟨(1 / 10 : ℚ), (1 / 10 : ℚ)⟩ (1 / 10 : ℝ) := Iv.mem_pt_r (1 / 10 : ℚ) (1 / 10 : ℝ) (by push_cast; norm_num)
  have h_c2 : Iv.mem ⟨(2 : ℚ), (2 : ℚ)⟩ (2 : ℝ) := Iv.mem_pt_r (2 : ℚ) (2 : ℝ) (by push_cast; norm_num)
  have h_c3 : Iv.mem ⟨(10 : ℚ), (10 : ℚ)⟩ (10 : ℝ) := Iv.mem_pt_r (10 : ℚ) (10 : ℝ) (by push_cast; norm_num)
  have h_c4 : Iv.mem ⟨(3 : ℚ), (3 : ℚ)⟩ (3 : ℝ) := Iv.mem_pt_r (3 : ℚ) (3 : ℝ) (by push_cast; norm_num)
  have h_c5 : Iv.mem ⟨(9 / 10 : ℚ), (9 / 10 : ℚ)⟩ (9 / 10 : ℝ) := Iv.mem_pt_r (9 / 10 : ℚ) (9 / 10 : ℝ) (by push_cast; norm_num)
  have h_c6 : Iv.mem ⟨(7230703580377 / 25000000000000 : ℚ), (7230703580377 / 25000000000000 : ℚ)⟩ (7230703580377 / 25000000000000 : ℝ) := Iv.mem_pt_r (7230703580377 / 25000000000000 : ℚ) (7230703580377 / 25000000000000 : ℝ) (by push_cast; norm_num)
  have h_m1 : Iv.mem ⟨(130903551 / 500000000 : ℚ), (130903551 / 500000000 : ℚ)⟩ ((9 / 10 : ℝ) * a1) := Iv.mem_mul_pp h_c5 hi_a1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s2 : Iv.mem ⟨(578068117013 / 20000000000000 : ℚ), (578072117013 / 20000000000000 : ℚ)⟩ (a2 - ((9 / 10 : ℝ) * a1)) := Iv.mem_sub_b hi_a2 h_m1 (by norm_num) (by norm_num)
  have h_m3 : Iv.mem ⟨(13081972853279 / 50000000000000 : ℚ), (26163963706559 / 100000000000000 : ℚ)⟩ ((9 / 10 : ℝ) * a2) := Iv.mem_mul_pp h_c5 hi_a2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s4 : Iv.mem ⟨(2758850614949 / 100000000000000 : ℚ), (55177372299 / 2000000000000 : ℚ)⟩ ((7230703580377 / 25000000000000 : ℝ) - ((9 / 10 : ℝ) * a2)) := Iv.mem_sub_b h_c6 h_m3 (by norm_num) (by norm_num)
  have h_q5 : Iv.mem ⟨(2115523415359 / 25000000000000 : ℚ), (8462093661437 / 100000000000000 : ℚ)⟩ (a1 ^ 2) := Iv.mem_sq_nn hi_a1 (by norm_num) (by norm_num) (by norm_num)
  have h_m6 : Iv.mem ⟨(2115523415359 / 12500000000000 : ℚ), (8462093661437 / 50000000000000 : ℚ)⟩ ((2 : ℝ) * (a1 ^ 2)) := Iv.mem_mul_pp h_c2 h_q5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a7 : Iv.mem ⟨(3365523415359 / 12500000000000 : ℚ), (13462093661437 / 50000000000000 : ℚ)⟩ ((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) := Iv.mem_add_b h_c1 h_m6 (by norm_num) (by norm_num)
  have h_q8 : Iv.mem ⟨(652661617 / 781250000000 : ℚ), (83541843117 / 100000000000000 : ℚ)⟩ ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2) := Iv.mem_sq_nn h_s2 (by norm_num) (by norm_num) (by norm_num)
  have h_m9 : Iv.mem ⟨(652661617 / 390625000000 : ℚ), (83541843117 / 50000000000000 : ℚ)⟩ ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2)) := Iv.mem_mul_pp h_c2 h_q8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a10 : Iv.mem ⟨(3386408587103 / 12500000000000 : ℚ), (6772817752277 / 25000000000000 : ℚ)⟩ (((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) := Iv.mem_add_b h_a7 h_m9 (by norm_num) (by norm_num)
  have h_q11 : Iv.mem ⟨(19028141789 / 25000000000000 : ℚ), (38056780173 / 50000000000000 : ℚ)⟩ (((7230703580377 / 25000000000000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2) := Iv.mem_sq_nn h_s4 (by norm_num) (by norm_num) (by norm_num)
  have h_m12 : Iv.mem ⟨(19028141789 / 12500000000000 : ℚ), (38056780173 / 25000000000000 : ℚ)⟩ ((2 : ℝ) * (((7230703580377 / 25000000000000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2)) := Iv.mem_mul_pp h_c2 h_q11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a13 : Iv.mem ⟨(851359182223 / 3125000000000 : ℚ), (136217490649 / 500000000000 : ℚ)⟩ ((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * (((7230703580377 / 25000000000000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2))) := Iv.mem_add_b h_a10 h_m12 (by norm_num) (by norm_num)
  have h_a14 : Iv.mem ⟨(1163859182223 / 3125000000000 : ℚ), (186217490649 / 500000000000 : ℚ)⟩ (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * (((7230703580377 / 25000000000000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ)) := Iv.mem_add_b h_a13 h_c1 (by norm_num) (by norm_num)
  have h_a15 : Iv.mem ⟨(32413859182223 / 3125000000000 : ℚ), (5186217490649 / 500000000000 : ℚ)⟩ ((10 : ℝ) + (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * (((7230703580377 / 25000000000000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ))) := Iv.mem_add_b h_c3 h_a14 (by norm_num) (by norm_num)
  have h_m16 : Iv.mem ⟨(300000009782701 / 100000000000000 : ℚ), (300000011025997 / 100000000000000 : ℚ)⟩ ((7230703580377 / 25000000000000 : ℝ) * ((10 : ℝ) + (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * (((7230703580377 / 25000000000000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ)))) := Iv.mem_mul_pp h_c6 h_a15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m17 : Iv.mem ⟨(30 : ℚ), (30 : ℚ)⟩ ((3 : ℝ) * (10 : ℝ)) := Iv.mem_mul_pp h_c4 h_c3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m18 : Iv.mem ⟨(3 : ℚ), (3 : ℚ)⟩ (((3 : ℝ) * (10 : ℝ)) * (1 / 10 : ℝ)) := Iv.mem_mul_pp h_m17 h_c1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s19 : Iv.mem ⟨(9782701 / 100000000000000 : ℚ), (11025997 / 100000000000000 : ℚ)⟩ (((7230703580377 / 25000000000000 : ℝ) * ((10 : ℝ) + (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * (((7230703580377 / 25000000000000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ)))) - (((3 : ℝ) * (10 : ℝ)) * (1 / 10 : ℝ))) := Iv.mem_sub_b h_m16 h_m18 (by norm_num) (by norm_num)
  exact h_s19
private lemma s1_left_f3_hi (a1 a2 : ℝ)
    (ha1 : Iv.mem ⟨(14544839 / 50000000 : ℚ), (14544839 / 50000000 : ℚ)⟩ a1)
    (ha2 : Iv.mem ⟨(5814210157013 / 20000000000000 : ℚ), (5814214157013 / 20000000000000 : ℚ)⟩ a2) :
    0 < f3T23Z fn23Params a1 a2 (7230703580377 / 25000000000000 : ℚ) := by
  have h := s1_left_f3_hi_op a1 a2 ha1 ha2
  unfold f3T23Z fn23Params; dsimp only; push_cast
  exact lt_of_lt_of_le (by norm_num) h.1

set_option maxHeartbeats 800000 in
private lemma s1_left_r2_lo_op (a1 : ℝ) (a3 : ℝ)
    (hi_a1 : Iv.mem ⟨(14544839 / 50000000 : ℚ), (14544839 / 50000000 : ℚ)⟩ a1)
    (hi_a3 : Iv.mem ⟨(7230703080377 / 25000000000000 : ℚ), (7230703580377 / 25000000000000 : ℚ)⟩ a3) :
    Iv.mem ⟨(-418807 / 4000000000000 : ℚ), (-5185909 / 50000000000000 : ℚ)⟩ ((5814210157013 / 20000000000000 : ℝ) - (((3 : ℝ) * (1 / 10 : ℝ)) * ((1 : ℝ) - (((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((5814210157013 / 20000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (5814210157013 / 20000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) * ((((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((5814210157013 / 20000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (5814210157013 / 20000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (5814210157013 / 20000000000000 : ℝ)))))⁻¹))))) := by
  have h_c1 : Iv.mem ⟨(1 / 10 : ℚ), (1 / 10 : ℚ)⟩ (1 / 10 : ℝ) := Iv.mem_pt_r (1 / 10 : ℚ) (1 / 10 : ℝ) (by push_cast; norm_num)
  have h_c2 : Iv.mem ⟨(2 : ℚ), (2 : ℚ)⟩ (2 : ℝ) := Iv.mem_pt_r (2 : ℚ) (2 : ℝ) (by push_cast; norm_num)
  have h_c3 : Iv.mem ⟨(10 : ℚ), (10 : ℚ)⟩ (10 : ℝ) := Iv.mem_pt_r (10 : ℚ) (10 : ℝ) (by push_cast; norm_num)
  have h_c4 : Iv.mem ⟨(3 : ℚ), (3 : ℚ)⟩ (3 : ℝ) := Iv.mem_pt_r (3 : ℚ) (3 : ℝ) (by push_cast; norm_num)
  have h_c5 : Iv.mem ⟨(9 / 10 : ℚ), (9 / 10 : ℚ)⟩ (9 / 10 : ℝ) := Iv.mem_pt_r (9 / 10 : ℚ) (9 / 10 : ℝ) (by push_cast; norm_num)
  have h_c6 : Iv.mem ⟨(1 : ℚ), (1 : ℚ)⟩ (1 : ℝ) := Iv.mem_pt_r (1 : ℚ) (1 : ℝ) (by push_cast; norm_num)
  have h_c7 : Iv.mem ⟨(5814210157013 / 20000000000000 : ℚ), (5814210157013 / 20000000000000 : ℚ)⟩ (5814210157013 / 20000000000000 : ℝ) := Iv.mem_pt_r (5814210157013 / 20000000000000 : ℚ) (5814210157013 / 20000000000000 : ℝ) (by push_cast; norm_num)
  have h_m1 : Iv.mem ⟨(130903551 / 500000000 : ℚ), (130903551 / 500000000 : ℚ)⟩ ((9 / 10 : ℝ) * a1) := Iv.mem_mul_pp h_c5 hi_a1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s2 : Iv.mem ⟨(578068117013 / 20000000000000 : ℚ), (578068117013 / 20000000000000 : ℚ)⟩ ((5814210157013 / 20000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) := Iv.mem_sub_b h_c7 h_m1 (by norm_num) (by norm_num)
  have h_m3 : Iv.mem ⟨(13081972853279 / 50000000000000 : ℚ), (26163945706559 / 100000000000000 : ℚ)⟩ ((9 / 10 : ℝ) * (5814210157013 / 20000000000000 : ℝ)) := Iv.mem_mul_pp h_c5 h_c7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s4 : Iv.mem ⟨(2758866614949 / 100000000000000 : ℚ), (55177372299 / 2000000000000 : ℚ)⟩ (a3 - ((9 / 10 : ℝ) * (5814210157013 / 20000000000000 : ℝ))) := Iv.mem_sub_b hi_a3 h_m3 (by norm_num) (by norm_num)
  have h_q5 : Iv.mem ⟨(2115523415359 / 25000000000000 : ℚ), (8462093661437 / 100000000000000 : ℚ)⟩ (a1 ^ 2) := Iv.mem_sq_nn hi_a1 (by norm_num) (by norm_num) (by norm_num)
  have h_m6 : Iv.mem ⟨(2115523415359 / 12500000000000 : ℚ), (8462093661437 / 50000000000000 : ℚ)⟩ ((2 : ℝ) * (a1 ^ 2)) := Iv.mem_mul_pp h_c2 h_q5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a7 : Iv.mem ⟨(3365523415359 / 12500000000000 : ℚ), (13462093661437 / 50000000000000 : ℚ)⟩ ((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) := Iv.mem_add_b h_c1 h_m6 (by norm_num) (by norm_num)
  have h_q8 : Iv.mem ⟨(652661617 / 781250000000 : ℚ), (83540686977 / 100000000000000 : ℚ)⟩ (((5814210157013 / 20000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2) := Iv.mem_sq_nn h_s2 (by norm_num) (by norm_num) (by norm_num)
  have h_m9 : Iv.mem ⟨(652661617 / 390625000000 : ℚ), (83540686977 / 50000000000000 : ℚ)⟩ ((2 : ℝ) * (((5814210157013 / 20000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2)) := Iv.mem_mul_pp h_c2 h_q8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a10 : Iv.mem ⟨(3386408587103 / 12500000000000 : ℚ), (6772817174207 / 25000000000000 : ℚ)⟩ (((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((5814210157013 / 20000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) := Iv.mem_add_b h_a7 h_m9 (by norm_num) (by norm_num)
  have h_q11 : Iv.mem ⟨(7611344999 / 10000000000000 : ℚ), (38056780173 / 50000000000000 : ℚ)⟩ ((a3 - ((9 / 10 : ℝ) * (5814210157013 / 20000000000000 : ℝ))) ^ 2) := Iv.mem_sq_nn h_s4 (by norm_num) (by norm_num) (by norm_num)
  have h_m12 : Iv.mem ⟨(7611344999 / 5000000000000 : ℚ), (38056780173 / 25000000000000 : ℚ)⟩ ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (5814210157013 / 20000000000000 : ℝ))) ^ 2)) := Iv.mem_mul_pp h_c2 h_q11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a13 : Iv.mem ⟨(6810873899201 / 25000000000000 : ℚ), (340543697719 / 1250000000000 : ℚ)⟩ ((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((5814210157013 / 20000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (5814210157013 / 20000000000000 : ℝ))) ^ 2))) := Iv.mem_add_b h_a10 h_m12 (by norm_num) (by norm_num)
  have h_a14 : Iv.mem ⟨(9310873899201 / 25000000000000 : ℚ), (465543697719 / 1250000000000 : ℚ)⟩ (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((5814210157013 / 20000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (5814210157013 / 20000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) := Iv.mem_add_b h_a13 h_c1 (by norm_num) (by norm_num)
  have h_i15 : Iv.mem ⟨(1 / 10 : ℚ), (1 / 10 : ℚ)⟩ ((10 : ℝ)⁻¹) := Iv.mem_inv_pos_b h_c3 (by norm_num) (by norm_num) (by norm_num)
  have h_m16 : Iv.mem ⟨(5819296187 / 156250000000 : ℚ), (465543697719 / 12500000000000 : ℚ)⟩ ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((5814210157013 / 20000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (5814210157013 / 20000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) := Iv.mem_mul_pp h_a14 h_i15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a17 : Iv.mem ⟨(162069296187 / 156250000000 : ℚ), (12965543697719 / 12500000000000 : ℚ)⟩ ((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((5814210157013 / 20000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (5814210157013 / 20000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) := Iv.mem_add_b h_c6 h_m16 (by norm_num) (by norm_num)
  have h_m18 : Iv.mem ⟨(6 : ℚ), (6 : ℚ)⟩ ((3 : ℝ) * (2 : ℝ)) := Iv.mem_mul_pp h_c4 h_c2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m19 : Iv.mem ⟨(8276599844847 / 50000000000000 : ℚ), (165532116897 / 1000000000000 : ℚ)⟩ (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (5814210157013 / 20000000000000 : ℝ)))) := Iv.mem_mul_pp h_m18 h_s4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a20 : Iv.mem ⟨(60138774624687 / 50000000000000 : ℚ), (30069390317863 / 25000000000000 : ℚ)⟩ (((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((5814210157013 / 20000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (5814210157013 / 20000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (5814210157013 / 20000000000000 : ℝ))))) := Iv.mem_add_b h_a17 h_m19 (by norm_num) (by norm_num)
  have h_m21 : Iv.mem ⟨(3 / 10 : ℚ), (3 / 10 : ℚ)⟩ ((3 : ℝ) * (1 / 10 : ℝ)) := Iv.mem_mul_pp h_c4 h_c1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i22 : Iv.mem ⟨(41570513628187 / 50000000000000 : ℚ), (83141035566553 / 100000000000000 : ℚ)⟩ ((((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((5814210157013 / 20000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (5814210157013 / 20000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (5814210157013 / 20000000000000 : ℝ)))))⁻¹) := Iv.mem_inv_pos_b h_a20 (by norm_num) (by norm_num) (by norm_num)
  have h_m23 : Iv.mem ⟨(387057810317 / 12500000000000 : ℚ), (774115702597 / 25000000000000 : ℚ)⟩ (((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((5814210157013 / 20000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (5814210157013 / 20000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) * ((((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((5814210157013 / 20000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (5814210157013 / 20000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (5814210157013 / 20000000000000 : ℝ)))))⁻¹)) := Iv.mem_mul_pp h_m16 h_i22 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s24 : Iv.mem ⟨(24225884297403 / 25000000000000 : ℚ), (12112942189683 / 12500000000000 : ℚ)⟩ ((1 : ℝ) - (((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((5814210157013 / 20000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (5814210157013 / 20000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) * ((((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((5814210157013 / 20000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (5814210157013 / 20000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (5814210157013 / 20000000000000 : ℝ)))))⁻¹))) := Iv.mem_sub_b h_c6 h_m23 (by norm_num) (by norm_num)
  have h_m25 : Iv.mem ⟨(29071061156883 / 100000000000000 : ℚ), (726776531381 / 2500000000000 : ℚ)⟩ (((3 : ℝ) * (1 / 10 : ℝ)) * ((1 : ℝ) - (((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((5814210157013 / 20000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (5814210157013 / 20000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) * ((((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((5814210157013 / 20000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (5814210157013 / 20000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (5814210157013 / 20000000000000 : ℝ)))))⁻¹)))) := Iv.mem_mul_pp h_m21 h_s24 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s26 : Iv.mem ⟨(-418807 / 4000000000000 : ℚ), (-5185909 / 50000000000000 : ℚ)⟩ ((5814210157013 / 20000000000000 : ℝ) - (((3 : ℝ) * (1 / 10 : ℝ)) * ((1 : ℝ) - (((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((5814210157013 / 20000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (5814210157013 / 20000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) * ((((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((5814210157013 / 20000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (5814210157013 / 20000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (5814210157013 / 20000000000000 : ℝ)))))⁻¹))))) := Iv.mem_sub_b h_c7 h_m25 (by norm_num) (by norm_num)
  exact h_s26
private lemma s1_left_r2_lo (a1 a3 : ℝ)
    (ha1 : Iv.mem ⟨(14544839 / 50000000 : ℚ), (14544839 / 50000000 : ℚ)⟩ a1)
    (ha3 : Iv.mem ⟨(7230703080377 / 25000000000000 : ℚ), (7230703580377 / 25000000000000 : ℚ)⟩ a3) :
    r2Raw fn23Params a1 (5814210157013 / 20000000000000 : ℚ) a3 < 0 := by
  have h := s1_left_r2_lo_op a1 a3 ha1 ha3
  unfold r2Raw fn23Params; dsimp only; push_cast
  exact lt_of_le_of_lt h.2 (by norm_num)

set_option maxHeartbeats 800000 in
private lemma s1_left_r2_hi_op (a1 : ℝ) (a3 : ℝ)
    (hi_a1 : Iv.mem ⟨(14544839 / 50000000 : ℚ), (14544839 / 50000000 : ℚ)⟩ a1)
    (hi_a3 : Iv.mem ⟨(7230703080377 / 25000000000000 : ℚ), (7230703580377 / 25000000000000 : ℚ)⟩ a3) :
    Iv.mem ⟨(10371819 / 100000000000000 : ℚ), (418807 / 4000000000000 : ℚ)⟩ ((5814214157013 / 20000000000000 : ℝ) - (((3 : ℝ) * (1 / 10 : ℝ)) * ((1 : ℝ) - (((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((5814214157013 / 20000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (5814214157013 / 20000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) * ((((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((5814214157013 / 20000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (5814214157013 / 20000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (5814214157013 / 20000000000000 : ℝ)))))⁻¹))))) := by
  have h_c1 : Iv.mem ⟨(1 / 10 : ℚ), (1 / 10 : ℚ)⟩ (1 / 10 : ℝ) := Iv.mem_pt_r (1 / 10 : ℚ) (1 / 10 : ℝ) (by push_cast; norm_num)
  have h_c2 : Iv.mem ⟨(2 : ℚ), (2 : ℚ)⟩ (2 : ℝ) := Iv.mem_pt_r (2 : ℚ) (2 : ℝ) (by push_cast; norm_num)
  have h_c3 : Iv.mem ⟨(10 : ℚ), (10 : ℚ)⟩ (10 : ℝ) := Iv.mem_pt_r (10 : ℚ) (10 : ℝ) (by push_cast; norm_num)
  have h_c4 : Iv.mem ⟨(3 : ℚ), (3 : ℚ)⟩ (3 : ℝ) := Iv.mem_pt_r (3 : ℚ) (3 : ℝ) (by push_cast; norm_num)
  have h_c5 : Iv.mem ⟨(9 / 10 : ℚ), (9 / 10 : ℚ)⟩ (9 / 10 : ℝ) := Iv.mem_pt_r (9 / 10 : ℚ) (9 / 10 : ℝ) (by push_cast; norm_num)
  have h_c6 : Iv.mem ⟨(1 : ℚ), (1 : ℚ)⟩ (1 : ℝ) := Iv.mem_pt_r (1 : ℚ) (1 : ℝ) (by push_cast; norm_num)
  have h_c7 : Iv.mem ⟨(5814214157013 / 20000000000000 : ℚ), (5814214157013 / 20000000000000 : ℚ)⟩ (5814214157013 / 20000000000000 : ℝ) := Iv.mem_pt_r (5814214157013 / 20000000000000 : ℚ) (5814214157013 / 20000000000000 : ℝ) (by push_cast; norm_num)
  have h_m1 : Iv.mem ⟨(130903551 / 500000000 : ℚ), (130903551 / 500000000 : ℚ)⟩ ((9 / 10 : ℝ) * a1) := Iv.mem_mul_pp h_c5 hi_a1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s2 : Iv.mem ⟨(578072117013 / 20000000000000 : ℚ), (578072117013 / 20000000000000 : ℚ)⟩ ((5814214157013 / 20000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) := Iv.mem_sub_b h_c7 h_m1 (by norm_num) (by norm_num)
  have h_m3 : Iv.mem ⟨(13081981853279 / 50000000000000 : ℚ), (26163963706559 / 100000000000000 : ℚ)⟩ ((9 / 10 : ℝ) * (5814214157013 / 20000000000000 : ℝ)) := Iv.mem_mul_pp h_c5 h_c7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s4 : Iv.mem ⟨(2758848614949 / 100000000000000 : ℚ), (55177012299 / 2000000000000 : ℚ)⟩ (a3 - ((9 / 10 : ℝ) * (5814214157013 / 20000000000000 : ℝ))) := Iv.mem_sub_b hi_a3 h_m3 (by norm_num) (by norm_num)
  have h_q5 : Iv.mem ⟨(2115523415359 / 25000000000000 : ℚ), (8462093661437 / 100000000000000 : ℚ)⟩ (a1 ^ 2) := Iv.mem_sq_nn hi_a1 (by norm_num) (by norm_num) (by norm_num)
  have h_m6 : Iv.mem ⟨(2115523415359 / 12500000000000 : ℚ), (8462093661437 / 50000000000000 : ℚ)⟩ ((2 : ℝ) * (a1 ^ 2)) := Iv.mem_mul_pp h_c2 h_q5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a7 : Iv.mem ⟨(3365523415359 / 12500000000000 : ℚ), (13462093661437 / 50000000000000 : ℚ)⟩ ((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) := Iv.mem_add_b h_c1 h_m6 (by norm_num) (by norm_num)
  have h_q8 : Iv.mem ⟨(20885460779 / 25000000000000 : ℚ), (83541843117 / 100000000000000 : ℚ)⟩ (((5814214157013 / 20000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2) := Iv.mem_sq_nn h_s2 (by norm_num) (by norm_num) (by norm_num)
  have h_m9 : Iv.mem ⟨(20885460779 / 12500000000000 : ℚ), (83541843117 / 50000000000000 : ℚ)⟩ ((2 : ℝ) * (((5814214157013 / 20000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2)) := Iv.mem_mul_pp h_c2 h_q8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a10 : Iv.mem ⟨(1693204438069 / 6250000000000 : ℚ), (6772817752277 / 25000000000000 : ℚ)⟩ (((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((5814214157013 / 20000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) := Iv.mem_add_b h_a7 h_m9 (by norm_num) (by norm_num)
  have h_q11 : Iv.mem ⟨(38056228401 / 50000000000000 : ℚ), (76112567157 / 100000000000000 : ℚ)⟩ ((a3 - ((9 / 10 : ℝ) * (5814214157013 / 20000000000000 : ℝ))) ^ 2) := Iv.mem_sq_nn h_s4 (by norm_num) (by norm_num) (by norm_num)
  have h_m12 : Iv.mem ⟨(38056228401 / 25000000000000 : ℚ), (76112567157 / 50000000000000 : ℚ)⟩ ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (5814214157013 / 20000000000000 : ℝ))) ^ 2)) := Iv.mem_mul_pp h_c2 h_q11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a13 : Iv.mem ⟨(6810873980677 / 25000000000000 : ℚ), (13621748071711 / 50000000000000 : ℚ)⟩ ((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((5814214157013 / 20000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (5814214157013 / 20000000000000 : ℝ))) ^ 2))) := Iv.mem_add_b h_a10 h_m12 (by norm_num) (by norm_num)
  have h_a14 : Iv.mem ⟨(9310873980677 / 25000000000000 : ℚ), (18621748071711 / 50000000000000 : ℚ)⟩ (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((5814214157013 / 20000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (5814214157013 / 20000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) := Iv.mem_add_b h_a13 h_c1 (by norm_num) (by norm_num)
  have h_i15 : Iv.mem ⟨(1 / 10 : ℚ), (1 / 10 : ℚ)⟩ ((10 : ℝ)⁻¹) := Iv.mem_inv_pos_b h_c3 (by norm_num) (by norm_num) (by norm_num)
  have h_m16 : Iv.mem ⟨(372434959227 / 10000000000000 : ℚ), (3724349614343 / 100000000000000 : ℚ)⟩ ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((5814214157013 / 20000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (5814214157013 / 20000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) := Iv.mem_mul_pp h_a14 h_i15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a17 : Iv.mem ⟨(10372434959227 / 10000000000000 : ℚ), (103724349614343 / 100000000000000 : ℚ)⟩ ((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((5814214157013 / 20000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (5814214157013 / 20000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) := Iv.mem_add_b h_c6 h_m16 (by norm_num) (by norm_num)
  have h_m18 : Iv.mem ⟨(6 : ℚ), (6 : ℚ)⟩ ((3 : ℝ) * (2 : ℝ)) := Iv.mem_mul_pp h_c4 h_c2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m19 : Iv.mem ⟨(8276545844847 / 50000000000000 : ℚ), (165531036897 / 1000000000000 : ℚ)⟩ (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (5814214157013 / 20000000000000 : ℝ)))) := Iv.mem_mul_pp h_m18 h_s4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a20 : Iv.mem ⟨(30069360320491 / 25000000000000 : ℚ), (120277453304043 / 100000000000000 : ℚ)⟩ (((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((5814214157013 / 20000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (5814214157013 / 20000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (5814214157013 / 20000000000000 : ℝ))))) := Iv.mem_add_b h_a17 h_m19 (by norm_num) (by norm_num)
  have h_m21 : Iv.mem ⟨(3 / 10 : ℚ), (3 / 10 : ℚ)⟩ ((3 : ℝ) * (1 / 10 : ℝ)) := Iv.mem_mul_pp h_c4 h_c1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i22 : Iv.mem ⟨(83141101888161 / 100000000000000 : ℚ), (20785277549589 / 25000000000000 : ℚ)⟩ ((((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((5814214157013 / 20000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (5814214157013 / 20000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (5814214157013 / 20000000000000 : ℝ)))))⁻¹) := Iv.mem_inv_pos_b h_a20 (by norm_num) (by norm_num) (by norm_num)
  have h_m23 : Iv.mem ⟨(154823264459 / 5000000000000 : ℚ), (3096465617033 / 100000000000000 : ℚ)⟩ (((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((5814214157013 / 20000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (5814214157013 / 20000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) * ((((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((5814214157013 / 20000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (5814214157013 / 20000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (5814214157013 / 20000000000000 : ℝ)))))⁻¹)) := Iv.mem_mul_pp h_m16 h_i22 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s24 : Iv.mem ⟨(96903534382967 / 100000000000000 : ℚ), (4845176735541 / 5000000000000 : ℚ)⟩ ((1 : ℝ) - (((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((5814214157013 / 20000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (5814214157013 / 20000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) * ((((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((5814214157013 / 20000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (5814214157013 / 20000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (5814214157013 / 20000000000000 : ℝ)))))⁻¹))) := Iv.mem_sub_b h_c6 h_m23 (by norm_num) (by norm_num)
  have h_m25 : Iv.mem ⟨(2907106031489 / 10000000000000 : ℚ), (14535530206623 / 50000000000000 : ℚ)⟩ (((3 : ℝ) * (1 / 10 : ℝ)) * ((1 : ℝ) - (((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((5814214157013 / 20000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (5814214157013 / 20000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) * ((((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((5814214157013 / 20000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (5814214157013 / 20000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (5814214157013 / 20000000000000 : ℝ)))))⁻¹)))) := Iv.mem_mul_pp h_m21 h_s24 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s26 : Iv.mem ⟨(10371819 / 100000000000000 : ℚ), (418807 / 4000000000000 : ℚ)⟩ ((5814214157013 / 20000000000000 : ℝ) - (((3 : ℝ) * (1 / 10 : ℝ)) * ((1 : ℝ) - (((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((5814214157013 / 20000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (5814214157013 / 20000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) * ((((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((5814214157013 / 20000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (5814214157013 / 20000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (5814214157013 / 20000000000000 : ℝ)))))⁻¹))))) := Iv.mem_sub_b h_c7 h_m25 (by norm_num) (by norm_num)
  exact h_s26
private lemma s1_left_r2_hi (a1 a3 : ℝ)
    (ha1 : Iv.mem ⟨(14544839 / 50000000 : ℚ), (14544839 / 50000000 : ℚ)⟩ a1)
    (ha3 : Iv.mem ⟨(7230703080377 / 25000000000000 : ℚ), (7230703580377 / 25000000000000 : ℚ)⟩ a3) :
    0 < r2Raw fn23Params a1 (5814214157013 / 20000000000000 : ℚ) a3 := by
  have h := s1_left_r2_hi_op a1 a3 ha1 ha3
  unfold r2Raw fn23Params; dsimp only; push_cast
  exact lt_of_lt_of_le (by norm_num) h.1


set_option maxHeartbeats 800000 in
private lemma s1_right_f3_lo_op (a1 : ℝ) (a2 : ℝ)
    (hi_a1 : Iv.mem ⟨(14545839 / 50000000 : ℚ), (14545839 / 50000000 : ℚ)⟩ a1)
    (hi_a2 : Iv.mem ⟨(29070999165047 / 100000000000000 : ℚ), (29071019165047 / 100000000000000 : ℚ)⟩ a2) :
    Iv.mem ⟨(-689113 / 6250000000000 : ℚ), (-4891473 / 50000000000000 : ℚ)⟩ (((28922753433383 / 100000000000000 : ℝ) * ((10 : ℝ) + (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * (((28922753433383 / 100000000000000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ)))) - (((3 : ℝ) * (10 : ℝ)) * (1 / 10 : ℝ))) := by
  have h_c1 : Iv.mem ⟨(1 / 10 : ℚ), (1 / 10 : ℚ)⟩ (1 / 10 : ℝ) := Iv.mem_pt_r (1 / 10 : ℚ) (1 / 10 : ℝ) (by push_cast; norm_num)
  have h_c2 : Iv.mem ⟨(2 : ℚ), (2 : ℚ)⟩ (2 : ℝ) := Iv.mem_pt_r (2 : ℚ) (2 : ℝ) (by push_cast; norm_num)
  have h_c3 : Iv.mem ⟨(10 : ℚ), (10 : ℚ)⟩ (10 : ℝ) := Iv.mem_pt_r (10 : ℚ) (10 : ℝ) (by push_cast; norm_num)
  have h_c4 : Iv.mem ⟨(3 : ℚ), (3 : ℚ)⟩ (3 : ℝ) := Iv.mem_pt_r (3 : ℚ) (3 : ℝ) (by push_cast; norm_num)
  have h_c5 : Iv.mem ⟨(9 / 10 : ℚ), (9 / 10 : ℚ)⟩ (9 / 10 : ℝ) := Iv.mem_pt_r (9 / 10 : ℚ) (9 / 10 : ℝ) (by push_cast; norm_num)
  have h_c6 : Iv.mem ⟨(28922753433383 / 100000000000000 : ℚ), (28922753433383 / 100000000000000 : ℚ)⟩ (28922753433383 / 100000000000000 : ℝ) := Iv.mem_pt_r (28922753433383 / 100000000000000 : ℚ) (28922753433383 / 100000000000000 : ℝ) (by push_cast; norm_num)
  have h_m1 : Iv.mem ⟨(130912551 / 500000000 : ℚ), (130912551 / 500000000 : ℚ)⟩ ((9 / 10 : ℝ) * a1) := Iv.mem_mul_pp h_c5 hi_a1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s2 : Iv.mem ⟨(2888488965047 / 100000000000000 : ℚ), (2888508965047 / 100000000000000 : ℚ)⟩ (a2 - ((9 / 10 : ℝ) * a1)) := Iv.mem_sub_b hi_a2 h_m1 (by norm_num) (by norm_num)
  have h_m3 : Iv.mem ⟨(13081949624271 / 50000000000000 : ℚ), (26163917248543 / 100000000000000 : ℚ)⟩ ((9 / 10 : ℝ) * a2) := Iv.mem_mul_pp h_c5 hi_a2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s4 : Iv.mem ⟨(68970904621 / 2500000000000 : ℚ), (2758854184841 / 100000000000000 : ℚ)⟩ ((28922753433383 / 100000000000000 : ℝ) - ((9 / 10 : ℝ) * a2)) := Iv.mem_sub_b h_c6 h_m3 (by norm_num) (by norm_num)
  have h_q5 : Iv.mem ⟨(2115814322139 / 25000000000000 : ℚ), (8463257288557 / 100000000000000 : ℚ)⟩ (a1 ^ 2) := Iv.mem_sq_nn hi_a1 (by norm_num) (by norm_num) (by norm_num)
  have h_m6 : Iv.mem ⟨(2115814322139 / 12500000000000 : ℚ), (8463257288557 / 50000000000000 : ℚ)⟩ ((2 : ℝ) * (a1 ^ 2)) := Iv.mem_mul_pp h_c2 h_q5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a7 : Iv.mem ⟨(3365814322139 / 12500000000000 : ℚ), (13463257288557 / 50000000000000 : ℚ)⟩ ((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) := Iv.mem_add_b h_c1 h_m6 (by norm_num) (by norm_num)
  have h_q8 : Iv.mem ⟨(83433685011 / 100000000000000 : ℚ), (20858710103 / 25000000000000 : ℚ)⟩ ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2) := Iv.mem_sq_nn h_s2 (by norm_num) (by norm_num) (by norm_num)
  have h_m9 : Iv.mem ⟨(83433685011 / 50000000000000 : ℚ), (20858710103 / 12500000000000 : ℚ)⟩ ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2)) := Iv.mem_mul_pp h_c2 h_q8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a10 : Iv.mem ⟨(13546690973567 / 50000000000000 : ℚ), (13546692128969 / 50000000000000 : ℚ)⟩ (((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) := Iv.mem_add_b h_a7 h_m9 (by norm_num) (by norm_num)
  have h_q11 : Iv.mem ⟨(76111770947 / 100000000000000 : ℚ), (76112764133 / 100000000000000 : ℚ)⟩ (((28922753433383 / 100000000000000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2) := Iv.mem_sq_nn h_s4 (by norm_num) (by norm_num) (by norm_num)
  have h_m12 : Iv.mem ⟨(76111770947 / 50000000000000 : ℚ), (76112764133 / 50000000000000 : ℚ)⟩ ((2 : ℝ) * (((28922753433383 / 100000000000000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2)) := Iv.mem_mul_pp h_c2 h_q11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a13 : Iv.mem ⟨(6811401372257 / 25000000000000 : ℚ), (6811402446551 / 25000000000000 : ℚ)⟩ ((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * (((28922753433383 / 100000000000000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2))) := Iv.mem_add_b h_a10 h_m12 (by norm_num) (by norm_num)
  have h_a14 : Iv.mem ⟨(9311401372257 / 25000000000000 : ℚ), (9311402446551 / 25000000000000 : ℚ)⟩ (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * (((28922753433383 / 100000000000000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ)) := Iv.mem_add_b h_a13 h_c1 (by norm_num) (by norm_num)
  have h_a15 : Iv.mem ⟨(259311401372257 / 25000000000000 : ℚ), (259311402446551 / 25000000000000 : ℚ)⟩ ((10 : ℝ) + (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * (((28922753433383 / 100000000000000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ))) := Iv.mem_add_b h_c3 h_a14 (by norm_num) (by norm_num)
  have h_m16 : Iv.mem ⟨(18749999310887 / 6250000000000 : ℚ), (149999995108527 / 50000000000000 : ℚ)⟩ ((28922753433383 / 100000000000000 : ℝ) * ((10 : ℝ) + (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * (((28922753433383 / 100000000000000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ)))) := Iv.mem_mul_pp h_c6 h_a15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m17 : Iv.mem ⟨(30 : ℚ), (30 : ℚ)⟩ ((3 : ℝ) * (10 : ℝ)) := Iv.mem_mul_pp h_c4 h_c3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m18 : Iv.mem ⟨(3 : ℚ), (3 : ℚ)⟩ (((3 : ℝ) * (10 : ℝ)) * (1 / 10 : ℝ)) := Iv.mem_mul_pp h_m17 h_c1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s19 : Iv.mem ⟨(-689113 / 6250000000000 : ℚ), (-4891473 / 50000000000000 : ℚ)⟩ (((28922753433383 / 100000000000000 : ℝ) * ((10 : ℝ) + (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * (((28922753433383 / 100000000000000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ)))) - (((3 : ℝ) * (10 : ℝ)) * (1 / 10 : ℝ))) := Iv.mem_sub_b h_m16 h_m18 (by norm_num) (by norm_num)
  exact h_s19
private lemma s1_right_f3_lo (a1 a2 : ℝ)
    (ha1 : Iv.mem ⟨(14545839 / 50000000 : ℚ), (14545839 / 50000000 : ℚ)⟩ a1)
    (ha2 : Iv.mem ⟨(29070999165047 / 100000000000000 : ℚ), (29071019165047 / 100000000000000 : ℚ)⟩ a2) :
    f3T23Z fn23Params a1 a2 (28922753433383 / 100000000000000 : ℚ) < 0 := by
  have h := s1_right_f3_lo_op a1 a2 ha1 ha2
  unfold f3T23Z fn23Params; dsimp only; push_cast
  exact lt_of_le_of_lt h.2 (by norm_num)

set_option maxHeartbeats 800000 in
private lemma s1_right_f3_hi_op (a1 : ℝ) (a2 : ℝ)
    (hi_a1 : Iv.mem ⟨(14545839 / 50000000 : ℚ), (14545839 / 50000000 : ℚ)⟩ a1)
    (hi_a2 : Iv.mem ⟨(29070999165047 / 100000000000000 : ℚ), (29071019165047 / 100000000000000 : ℚ)⟩ a2) :
    Iv.mem ⟨(9782939 / 100000000000000 : ℚ), (11025801 / 100000000000000 : ℚ)⟩ (((28922755433383 / 100000000000000 : ℝ) * ((10 : ℝ) + (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * (((28922755433383 / 100000000000000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ)))) - (((3 : ℝ) * (10 : ℝ)) * (1 / 10 : ℝ))) := by
  have h_c1 : Iv.mem ⟨(1 / 10 : ℚ), (1 / 10 : ℚ)⟩ (1 / 10 : ℝ) := Iv.mem_pt_r (1 / 10 : ℚ) (1 / 10 : ℝ) (by push_cast; norm_num)
  have h_c2 : Iv.mem ⟨(2 : ℚ), (2 : ℚ)⟩ (2 : ℝ) := Iv.mem_pt_r (2 : ℚ) (2 : ℝ) (by push_cast; norm_num)
  have h_c3 : Iv.mem ⟨(10 : ℚ), (10 : ℚ)⟩ (10 : ℝ) := Iv.mem_pt_r (10 : ℚ) (10 : ℝ) (by push_cast; norm_num)
  have h_c4 : Iv.mem ⟨(3 : ℚ), (3 : ℚ)⟩ (3 : ℝ) := Iv.mem_pt_r (3 : ℚ) (3 : ℝ) (by push_cast; norm_num)
  have h_c5 : Iv.mem ⟨(9 / 10 : ℚ), (9 / 10 : ℚ)⟩ (9 / 10 : ℝ) := Iv.mem_pt_r (9 / 10 : ℚ) (9 / 10 : ℝ) (by push_cast; norm_num)
  have h_c6 : Iv.mem ⟨(28922755433383 / 100000000000000 : ℚ), (28922755433383 / 100000000000000 : ℚ)⟩ (28922755433383 / 100000000000000 : ℝ) := Iv.mem_pt_r (28922755433383 / 100000000000000 : ℚ) (28922755433383 / 100000000000000 : ℝ) (by push_cast; norm_num)
  have h_m1 : Iv.mem ⟨(130912551 / 500000000 : ℚ), (130912551 / 500000000 : ℚ)⟩ ((9 / 10 : ℝ) * a1) := Iv.mem_mul_pp h_c5 hi_a1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s2 : Iv.mem ⟨(2888488965047 / 100000000000000 : ℚ), (2888508965047 / 100000000000000 : ℚ)⟩ (a2 - ((9 / 10 : ℝ) * a1)) := Iv.mem_sub_b hi_a2 h_m1 (by norm_num) (by norm_num)
  have h_m3 : Iv.mem ⟨(13081949624271 / 50000000000000 : ℚ), (26163917248543 / 100000000000000 : ℚ)⟩ ((9 / 10 : ℝ) * a2) := Iv.mem_mul_pp h_c5 hi_a2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s4 : Iv.mem ⟨(68970954621 / 2500000000000 : ℚ), (2758856184841 / 100000000000000 : ℚ)⟩ ((28922755433383 / 100000000000000 : ℝ) - ((9 / 10 : ℝ) * a2)) := Iv.mem_sub_b h_c6 h_m3 (by norm_num) (by norm_num)
  have h_q5 : Iv.mem ⟨(2115814322139 / 25000000000000 : ℚ), (8463257288557 / 100000000000000 : ℚ)⟩ (a1 ^ 2) := Iv.mem_sq_nn hi_a1 (by norm_num) (by norm_num) (by norm_num)
  have h_m6 : Iv.mem ⟨(2115814322139 / 12500000000000 : ℚ), (8463257288557 / 50000000000000 : ℚ)⟩ ((2 : ℝ) * (a1 ^ 2)) := Iv.mem_mul_pp h_c2 h_q5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a7 : Iv.mem ⟨(3365814322139 / 12500000000000 : ℚ), (13463257288557 / 50000000000000 : ℚ)⟩ ((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) := Iv.mem_add_b h_c1 h_m6 (by norm_num) (by norm_num)
  have h_q8 : Iv.mem ⟨(83433685011 / 100000000000000 : ℚ), (20858710103 / 25000000000000 : ℚ)⟩ ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2) := Iv.mem_sq_nn h_s2 (by norm_num) (by norm_num) (by norm_num)
  have h_m9 : Iv.mem ⟨(83433685011 / 50000000000000 : ℚ), (20858710103 / 12500000000000 : ℚ)⟩ ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2)) := Iv.mem_mul_pp h_c2 h_q8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a10 : Iv.mem ⟨(13546690973567 / 50000000000000 : ℚ), (13546692128969 / 50000000000000 : ℚ)⟩ (((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) := Iv.mem_add_b h_a7 h_m9 (by norm_num) (by norm_num)
  have h_q11 : Iv.mem ⟨(76111881301 / 100000000000000 : ℚ), (76112874487 / 100000000000000 : ℚ)⟩ (((28922755433383 / 100000000000000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2) := Iv.mem_sq_nn h_s4 (by norm_num) (by norm_num) (by norm_num)
  have h_m12 : Iv.mem ⟨(76111881301 / 50000000000000 : ℚ), (76112874487 / 50000000000000 : ℚ)⟩ ((2 : ℝ) * (((28922755433383 / 100000000000000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2)) := Iv.mem_mul_pp h_c2 h_q11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a13 : Iv.mem ⟨(3405700713717 / 12500000000000 : ℚ), (212856328179 / 781250000000 : ℚ)⟩ ((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * (((28922755433383 / 100000000000000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2))) := Iv.mem_add_b h_a10 h_m12 (by norm_num) (by norm_num)
  have h_a14 : Iv.mem ⟨(4655700713717 / 12500000000000 : ℚ), (290981328179 / 781250000000 : ℚ)⟩ (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * (((28922755433383 / 100000000000000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ)) := Iv.mem_add_b h_a13 h_c1 (by norm_num) (by norm_num)
  have h_a15 : Iv.mem ⟨(129655700713717 / 12500000000000 : ℚ), (8103481328179 / 781250000000 : ℚ)⟩ ((10 : ℝ) + (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * (((28922755433383 / 100000000000000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ))) := Iv.mem_add_b h_c3 h_a14 (by norm_num) (by norm_num)
  have h_m16 : Iv.mem ⟨(300000009782939 / 100000000000000 : ℚ), (300000011025801 / 100000000000000 : ℚ)⟩ ((28922755433383 / 100000000000000 : ℝ) * ((10 : ℝ) + (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * (((28922755433383 / 100000000000000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ)))) := Iv.mem_mul_pp h_c6 h_a15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m17 : Iv.mem ⟨(30 : ℚ), (30 : ℚ)⟩ ((3 : ℝ) * (10 : ℝ)) := Iv.mem_mul_pp h_c4 h_c3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m18 : Iv.mem ⟨(3 : ℚ), (3 : ℚ)⟩ (((3 : ℝ) * (10 : ℝ)) * (1 / 10 : ℝ)) := Iv.mem_mul_pp h_m17 h_c1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s19 : Iv.mem ⟨(9782939 / 100000000000000 : ℚ), (11025801 / 100000000000000 : ℚ)⟩ (((28922755433383 / 100000000000000 : ℝ) * ((10 : ℝ) + (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * (((28922755433383 / 100000000000000 : ℝ) - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ)))) - (((3 : ℝ) * (10 : ℝ)) * (1 / 10 : ℝ))) := Iv.mem_sub_b h_m16 h_m18 (by norm_num) (by norm_num)
  exact h_s19
private lemma s1_right_f3_hi (a1 a2 : ℝ)
    (ha1 : Iv.mem ⟨(14545839 / 50000000 : ℚ), (14545839 / 50000000 : ℚ)⟩ a1)
    (ha2 : Iv.mem ⟨(29070999165047 / 100000000000000 : ℚ), (29071019165047 / 100000000000000 : ℚ)⟩ a2) :
    0 < f3T23Z fn23Params a1 a2 (28922755433383 / 100000000000000 : ℚ) := by
  have h := s1_right_f3_hi_op a1 a2 ha1 ha2
  unfold f3T23Z fn23Params; dsimp only; push_cast
  exact lt_of_lt_of_le (by norm_num) h.1

set_option maxHeartbeats 800000 in
private lemma s1_right_r2_lo_op (a1 : ℝ) (a3 : ℝ)
    (hi_a1 : Iv.mem ⟨(14545839 / 50000000 : ℚ), (14545839 / 50000000 : ℚ)⟩ a1)
    (hi_a3 : Iv.mem ⟨(28922753433383 / 100000000000000 : ℚ), (28922755433383 / 100000000000000 : ℚ)⟩ a3) :
    Iv.mem ⟨(-5235091 / 50000000000000 : ℚ), (-518591 / 5000000000000 : ℚ)⟩ ((29070999165047 / 100000000000000 : ℝ) - (((3 : ℝ) * (1 / 10 : ℝ)) * ((1 : ℝ) - (((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((29070999165047 / 100000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (29070999165047 / 100000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) * ((((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((29070999165047 / 100000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (29070999165047 / 100000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (29070999165047 / 100000000000000 : ℝ)))))⁻¹))))) := by
  have h_c1 : Iv.mem ⟨(1 / 10 : ℚ), (1 / 10 : ℚ)⟩ (1 / 10 : ℝ) := Iv.mem_pt_r (1 / 10 : ℚ) (1 / 10 : ℝ) (by push_cast; norm_num)
  have h_c2 : Iv.mem ⟨(2 : ℚ), (2 : ℚ)⟩ (2 : ℝ) := Iv.mem_pt_r (2 : ℚ) (2 : ℝ) (by push_cast; norm_num)
  have h_c3 : Iv.mem ⟨(10 : ℚ), (10 : ℚ)⟩ (10 : ℝ) := Iv.mem_pt_r (10 : ℚ) (10 : ℝ) (by push_cast; norm_num)
  have h_c4 : Iv.mem ⟨(3 : ℚ), (3 : ℚ)⟩ (3 : ℝ) := Iv.mem_pt_r (3 : ℚ) (3 : ℝ) (by push_cast; norm_num)
  have h_c5 : Iv.mem ⟨(9 / 10 : ℚ), (9 / 10 : ℚ)⟩ (9 / 10 : ℝ) := Iv.mem_pt_r (9 / 10 : ℚ) (9 / 10 : ℝ) (by push_cast; norm_num)
  have h_c6 : Iv.mem ⟨(1 : ℚ), (1 : ℚ)⟩ (1 : ℝ) := Iv.mem_pt_r (1 : ℚ) (1 : ℝ) (by push_cast; norm_num)
  have h_c7 : Iv.mem ⟨(29070999165047 / 100000000000000 : ℚ), (29070999165047 / 100000000000000 : ℚ)⟩ (29070999165047 / 100000000000000 : ℝ) := Iv.mem_pt_r (29070999165047 / 100000000000000 : ℚ) (29070999165047 / 100000000000000 : ℝ) (by push_cast; norm_num)
  have h_m1 : Iv.mem ⟨(130912551 / 500000000 : ℚ), (130912551 / 500000000 : ℚ)⟩ ((9 / 10 : ℝ) * a1) := Iv.mem_mul_pp h_c5 hi_a1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s2 : Iv.mem ⟨(2888488965047 / 100000000000000 : ℚ), (2888488965047 / 100000000000000 : ℚ)⟩ ((29070999165047 / 100000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) := Iv.mem_sub_b h_c7 h_m1 (by norm_num) (by norm_num)
  have h_m3 : Iv.mem ⟨(13081949624271 / 50000000000000 : ℚ), (26163899248543 / 100000000000000 : ℚ)⟩ ((9 / 10 : ℝ) * (29070999165047 / 100000000000000 : ℝ)) := Iv.mem_mul_pp h_c5 h_c7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s4 : Iv.mem ⟨(68971354621 / 2500000000000 : ℚ), (2758856184841 / 100000000000000 : ℚ)⟩ (a3 - ((9 / 10 : ℝ) * (29070999165047 / 100000000000000 : ℝ))) := Iv.mem_sub_b hi_a3 h_m3 (by norm_num) (by norm_num)
  have h_q5 : Iv.mem ⟨(2115814322139 / 25000000000000 : ℚ), (8463257288557 / 100000000000000 : ℚ)⟩ (a1 ^ 2) := Iv.mem_sq_nn hi_a1 (by norm_num) (by norm_num) (by norm_num)
  have h_m6 : Iv.mem ⟨(2115814322139 / 12500000000000 : ℚ), (8463257288557 / 50000000000000 : ℚ)⟩ ((2 : ℝ) * (a1 ^ 2)) := Iv.mem_mul_pp h_c2 h_q5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a7 : Iv.mem ⟨(3365814322139 / 12500000000000 : ℚ), (13463257288557 / 50000000000000 : ℚ)⟩ ((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) := Iv.mem_add_b h_c1 h_m6 (by norm_num) (by norm_num)
  have h_q8 : Iv.mem ⟨(83433685011 / 100000000000000 : ℚ), (20858421253 / 25000000000000 : ℚ)⟩ (((29070999165047 / 100000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2) := Iv.mem_sq_nn h_s2 (by norm_num) (by norm_num) (by norm_num)
  have h_m9 : Iv.mem ⟨(83433685011 / 50000000000000 : ℚ), (20858421253 / 12500000000000 : ℚ)⟩ ((2 : ℝ) * (((29070999165047 / 100000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2)) := Iv.mem_mul_pp h_c2 h_q8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a10 : Iv.mem ⟨(13546690973567 / 50000000000000 : ℚ), (13546690973569 / 50000000000000 : ℚ)⟩ (((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((29070999165047 / 100000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) := Iv.mem_add_b h_a7 h_m9 (by norm_num) (by norm_num)
  have h_q11 : Iv.mem ⟨(19028191033 / 25000000000000 : ℚ), (76112874487 / 100000000000000 : ℚ)⟩ ((a3 - ((9 / 10 : ℝ) * (29070999165047 / 100000000000000 : ℝ))) ^ 2) := Iv.mem_sq_nn h_s4 (by norm_num) (by norm_num) (by norm_num)
  have h_m12 : Iv.mem ⟨(19028191033 / 12500000000000 : ℚ), (76112874487 / 50000000000000 : ℚ)⟩ ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (29070999165047 / 100000000000000 : ℝ))) ^ 2)) := Iv.mem_mul_pp h_c2 h_q11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a13 : Iv.mem ⟨(13622803737699 / 50000000000000 : ℚ), (1702850481007 / 6250000000000 : ℚ)⟩ ((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((29070999165047 / 100000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (29070999165047 / 100000000000000 : ℝ))) ^ 2))) := Iv.mem_add_b h_a10 h_m12 (by norm_num) (by norm_num)
  have h_a14 : Iv.mem ⟨(18622803737699 / 50000000000000 : ℚ), (2327850481007 / 6250000000000 : ℚ)⟩ (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((29070999165047 / 100000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (29070999165047 / 100000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) := Iv.mem_add_b h_a13 h_c1 (by norm_num) (by norm_num)
  have h_i15 : Iv.mem ⟨(1 / 10 : ℚ), (1 / 10 : ℚ)⟩ ((10 : ℝ)⁻¹) := Iv.mem_inv_pos_b h_c3 (by norm_num) (by norm_num) (by norm_num)
  have h_m16 : Iv.mem ⟨(3724560747539 / 100000000000000 : ℚ), (931140192403 / 25000000000000 : ℚ)⟩ ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((29070999165047 / 100000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (29070999165047 / 100000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) := Iv.mem_mul_pp h_a14 h_i15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a17 : Iv.mem ⟨(103724560747539 / 100000000000000 : ℚ), (25931140192403 / 25000000000000 : ℚ)⟩ ((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((29070999165047 / 100000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (29070999165047 / 100000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) := Iv.mem_add_b h_c6 h_m16 (by norm_num) (by norm_num)
  have h_m18 : Iv.mem ⟨(6 : ℚ), (6 : ℚ)⟩ ((3 : ℝ) * (2 : ℝ)) := Iv.mem_mul_pp h_c4 h_c2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m19 : Iv.mem ⟨(206914063863 / 1250000000000 : ℚ), (8276568554523 / 50000000000000 : ℚ)⟩ (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (29070999165047 / 100000000000000 : ℝ)))) := Iv.mem_mul_pp h_m18 h_s4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a20 : Iv.mem ⟨(120277685856579 / 100000000000000 : ℚ), (60138848939329 / 50000000000000 : ℚ)⟩ (((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((29070999165047 / 100000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (29070999165047 / 100000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (29070999165047 / 100000000000000 : ℝ))))) := Iv.mem_add_b h_a17 h_m19 (by norm_num) (by norm_num)
  have h_m21 : Iv.mem ⟨(3 / 10 : ℚ), (3 / 10 : ℚ)⟩ ((3 : ℝ) * (1 / 10 : ℝ)) := Iv.mem_mul_pp h_c4 h_c1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i22 : Iv.mem ⟨(831409328277 / 1000000000000 : ℚ), (41570470568931 / 50000000000000 : ℚ)⟩ ((((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((29070999165047 / 100000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (29070999165047 / 100000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (29070999165047 / 100000000000000 : ℝ)))))⁻¹) := Iv.mem_inv_pos_b h_a20 (by norm_num) (by norm_num) (by norm_num)
  have h_m23 : Iv.mem ⟨(1548317274619 / 50000000000000 : ℚ), (774158719277 / 25000000000000 : ℚ)⟩ (((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((29070999165047 / 100000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (29070999165047 / 100000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) * ((((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((29070999165047 / 100000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (29070999165047 / 100000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (29070999165047 / 100000000000000 : ℝ)))))⁻¹)) := Iv.mem_mul_pp h_m16 h_i22 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s24 : Iv.mem ⟨(24225841280723 / 25000000000000 : ℚ), (48451682725381 / 50000000000000 : ℚ)⟩ ((1 : ℝ) - (((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((29070999165047 / 100000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (29070999165047 / 100000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) * ((((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((29070999165047 / 100000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (29070999165047 / 100000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (29070999165047 / 100000000000000 : ℝ)))))⁻¹))) := Iv.mem_sub_b h_c6 h_m23 (by norm_num) (by norm_num)
  have h_m25 : Iv.mem ⟨(29071009536867 / 100000000000000 : ℚ), (29071009635229 / 100000000000000 : ℚ)⟩ (((3 : ℝ) * (1 / 10 : ℝ)) * ((1 : ℝ) - (((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((29070999165047 / 100000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (29070999165047 / 100000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) * ((((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((29070999165047 / 100000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (29070999165047 / 100000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (29070999165047 / 100000000000000 : ℝ)))))⁻¹)))) := Iv.mem_mul_pp h_m21 h_s24 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s26 : Iv.mem ⟨(-5235091 / 50000000000000 : ℚ), (-518591 / 5000000000000 : ℚ)⟩ ((29070999165047 / 100000000000000 : ℝ) - (((3 : ℝ) * (1 / 10 : ℝ)) * ((1 : ℝ) - (((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((29070999165047 / 100000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (29070999165047 / 100000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) * ((((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((29070999165047 / 100000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (29070999165047 / 100000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (29070999165047 / 100000000000000 : ℝ)))))⁻¹))))) := Iv.mem_sub_b h_c7 h_m25 (by norm_num) (by norm_num)
  exact h_s26
private lemma s1_right_r2_lo (a1 a3 : ℝ)
    (ha1 : Iv.mem ⟨(14545839 / 50000000 : ℚ), (14545839 / 50000000 : ℚ)⟩ a1)
    (ha3 : Iv.mem ⟨(28922753433383 / 100000000000000 : ℚ), (28922755433383 / 100000000000000 : ℚ)⟩ a3) :
    r2Raw fn23Params a1 (29070999165047 / 100000000000000 : ℚ) a3 < 0 := by
  have h := s1_right_r2_lo_op a1 a3 ha1 ha3
  unfold r2Raw fn23Params; dsimp only; push_cast
  exact lt_of_le_of_lt h.2 (by norm_num)

set_option maxHeartbeats 800000 in
private lemma s1_right_r2_hi_op (a1 : ℝ) (a3 : ℝ)
    (hi_a1 : Iv.mem ⟨(14545839 / 50000000 : ℚ), (14545839 / 50000000 : ℚ)⟩ a1)
    (hi_a3 : Iv.mem ⟨(28922753433383 / 100000000000000 : ℚ), (28922755433383 / 100000000000000 : ℚ)⟩ a3) :
    Iv.mem ⟨(10371821 / 100000000000000 : ℚ), (10470183 / 100000000000000 : ℚ)⟩ ((29071019165047 / 100000000000000 : ℝ) - (((3 : ℝ) * (1 / 10 : ℝ)) * ((1 : ℝ) - (((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((29071019165047 / 100000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (29071019165047 / 100000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) * ((((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((29071019165047 / 100000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (29071019165047 / 100000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (29071019165047 / 100000000000000 : ℝ)))))⁻¹))))) := by
  have h_c1 : Iv.mem ⟨(1 / 10 : ℚ), (1 / 10 : ℚ)⟩ (1 / 10 : ℝ) := Iv.mem_pt_r (1 / 10 : ℚ) (1 / 10 : ℝ) (by push_cast; norm_num)
  have h_c2 : Iv.mem ⟨(2 : ℚ), (2 : ℚ)⟩ (2 : ℝ) := Iv.mem_pt_r (2 : ℚ) (2 : ℝ) (by push_cast; norm_num)
  have h_c3 : Iv.mem ⟨(10 : ℚ), (10 : ℚ)⟩ (10 : ℝ) := Iv.mem_pt_r (10 : ℚ) (10 : ℝ) (by push_cast; norm_num)
  have h_c4 : Iv.mem ⟨(3 : ℚ), (3 : ℚ)⟩ (3 : ℝ) := Iv.mem_pt_r (3 : ℚ) (3 : ℝ) (by push_cast; norm_num)
  have h_c5 : Iv.mem ⟨(9 / 10 : ℚ), (9 / 10 : ℚ)⟩ (9 / 10 : ℝ) := Iv.mem_pt_r (9 / 10 : ℚ) (9 / 10 : ℝ) (by push_cast; norm_num)
  have h_c6 : Iv.mem ⟨(1 : ℚ), (1 : ℚ)⟩ (1 : ℝ) := Iv.mem_pt_r (1 : ℚ) (1 : ℝ) (by push_cast; norm_num)
  have h_c7 : Iv.mem ⟨(29071019165047 / 100000000000000 : ℚ), (29071019165047 / 100000000000000 : ℚ)⟩ (29071019165047 / 100000000000000 : ℝ) := Iv.mem_pt_r (29071019165047 / 100000000000000 : ℚ) (29071019165047 / 100000000000000 : ℝ) (by push_cast; norm_num)
  have h_m1 : Iv.mem ⟨(130912551 / 500000000 : ℚ), (130912551 / 500000000 : ℚ)⟩ ((9 / 10 : ℝ) * a1) := Iv.mem_mul_pp h_c5 hi_a1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s2 : Iv.mem ⟨(2888508965047 / 100000000000000 : ℚ), (2888508965047 / 100000000000000 : ℚ)⟩ ((29071019165047 / 100000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) := Iv.mem_sub_b h_c7 h_m1 (by norm_num) (by norm_num)
  have h_m3 : Iv.mem ⟨(13081958624271 / 50000000000000 : ℚ), (26163917248543 / 100000000000000 : ℚ)⟩ ((9 / 10 : ℝ) * (29071019165047 / 100000000000000 : ℝ)) := Iv.mem_mul_pp h_c5 h_c7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s4 : Iv.mem ⟨(68970904621 / 2500000000000 : ℚ), (2758838184841 / 100000000000000 : ℚ)⟩ (a3 - ((9 / 10 : ℝ) * (29071019165047 / 100000000000000 : ℝ))) := Iv.mem_sub_b hi_a3 h_m3 (by norm_num) (by norm_num)
  have h_q5 : Iv.mem ⟨(2115814322139 / 25000000000000 : ℚ), (8463257288557 / 100000000000000 : ℚ)⟩ (a1 ^ 2) := Iv.mem_sq_nn hi_a1 (by norm_num) (by norm_num) (by norm_num)
  have h_m6 : Iv.mem ⟨(2115814322139 / 12500000000000 : ℚ), (8463257288557 / 50000000000000 : ℚ)⟩ ((2 : ℝ) * (a1 ^ 2)) := Iv.mem_mul_pp h_c2 h_q5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a7 : Iv.mem ⟨(3365814322139 / 12500000000000 : ℚ), (13463257288557 / 50000000000000 : ℚ)⟩ ((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) := Iv.mem_add_b h_c1 h_m6 (by norm_num) (by norm_num)
  have h_q8 : Iv.mem ⟨(83434840411 / 100000000000000 : ℚ), (20858710103 / 25000000000000 : ℚ)⟩ (((29071019165047 / 100000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2) := Iv.mem_sq_nn h_s2 (by norm_num) (by norm_num) (by norm_num)
  have h_m9 : Iv.mem ⟨(83434840411 / 50000000000000 : ℚ), (20858710103 / 12500000000000 : ℚ)⟩ ((2 : ℝ) * (((29071019165047 / 100000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2)) := Iv.mem_mul_pp h_c2 h_q8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a10 : Iv.mem ⟨(13546692128967 / 50000000000000 : ℚ), (13546692128969 / 50000000000000 : ℚ)⟩ (((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((29071019165047 / 100000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) := Iv.mem_add_b h_a7 h_m9 (by norm_num) (by norm_num)
  have h_q11 : Iv.mem ⟨(76111770947 / 100000000000000 : ℚ), (38055940651 / 50000000000000 : ℚ)⟩ ((a3 - ((9 / 10 : ℝ) * (29071019165047 / 100000000000000 : ℝ))) ^ 2) := Iv.mem_sq_nn h_s4 (by norm_num) (by norm_num) (by norm_num)
  have h_m12 : Iv.mem ⟨(76111770947 / 50000000000000 : ℚ), (38055940651 / 25000000000000 : ℚ)⟩ ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (29071019165047 / 100000000000000 : ℝ))) ^ 2)) := Iv.mem_mul_pp h_c2 h_q11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a13 : Iv.mem ⟨(6811401949957 / 25000000000000 : ℚ), (13622804010271 / 50000000000000 : ℚ)⟩ ((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((29071019165047 / 100000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (29071019165047 / 100000000000000 : ℝ))) ^ 2))) := Iv.mem_add_b h_a10 h_m12 (by norm_num) (by norm_num)
  have h_a14 : Iv.mem ⟨(9311401949957 / 25000000000000 : ℚ), (18622804010271 / 50000000000000 : ℚ)⟩ (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((29071019165047 / 100000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (29071019165047 / 100000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) := Iv.mem_add_b h_a13 h_c1 (by norm_num) (by norm_num)
  have h_i15 : Iv.mem ⟨(1 / 10 : ℚ), (1 / 10 : ℚ)⟩ ((10 : ℝ)⁻¹) := Iv.mem_inv_pos_b h_c3 (by norm_num) (by norm_num) (by norm_num)
  have h_m16 : Iv.mem ⟨(1862280389991 / 50000000000000 : ℚ), (744912160411 / 20000000000000 : ℚ)⟩ ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((29071019165047 / 100000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (29071019165047 / 100000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) := Iv.mem_mul_pp h_a14 h_i15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a17 : Iv.mem ⟨(51862280389991 / 50000000000000 : ℚ), (20744912160411 / 20000000000000 : ℚ)⟩ ((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((29071019165047 / 100000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (29071019165047 / 100000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) := Iv.mem_add_b h_c6 h_m16 (by norm_num) (by norm_num)
  have h_m18 : Iv.mem ⟨(6 : ℚ), (6 : ℚ)⟩ ((3 : ℝ) * (2 : ℝ)) := Iv.mem_mul_pp h_c4 h_c2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m19 : Iv.mem ⟨(206912713863 / 1250000000000 : ℚ), (8276514554523 / 50000000000000 : ℚ)⟩ (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (29071019165047 / 100000000000000 : ℝ)))) := Iv.mem_mul_pp h_m18 h_s4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a20 : Iv.mem ⟨(60138788944511 / 50000000000000 : ℚ), (120277589911101 / 100000000000000 : ℚ)⟩ (((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((29071019165047 / 100000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (29071019165047 / 100000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (29071019165047 / 100000000000000 : ℝ))))) := Iv.mem_add_b h_a17 h_m19 (by norm_num) (by norm_num)
  have h_m21 : Iv.mem ⟨(3 / 10 : ℚ), (3 / 10 : ℚ)⟩ ((3 : ℝ) * (1 / 10 : ℝ)) := Iv.mem_mul_pp h_c4 h_c1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i22 : Iv.mem ⟨(4157050372971 / 5000000000000 : ℚ), (83141015769597 / 100000000000000 : ℚ)⟩ ((((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((29071019165047 / 100000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (29071019165047 / 100000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (29071019165047 / 100000000000000 : ℝ)))))⁻¹) := Iv.mem_inv_pos_b h_a20 (by norm_num) (by norm_num) (by norm_num)
  have h_m23 : Iv.mem ⟨(619327471183 / 20000000000000 : ℚ), (619327536757 / 20000000000000 : ℚ)⟩ (((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((29071019165047 / 100000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (29071019165047 / 100000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) * ((((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((29071019165047 / 100000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (29071019165047 / 100000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (29071019165047 / 100000000000000 : ℝ)))))⁻¹)) := Iv.mem_mul_pp h_m16 h_i22 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s24 : Iv.mem ⟨(19380672463243 / 20000000000000 : ℚ), (19380672528817 / 20000000000000 : ℚ)⟩ ((1 : ℝ) - (((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((29071019165047 / 100000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (29071019165047 / 100000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) * ((((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((29071019165047 / 100000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (29071019165047 / 100000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (29071019165047 / 100000000000000 : ℝ)))))⁻¹))) := Iv.mem_sub_b h_c6 h_m23 (by norm_num) (by norm_num)
  have h_m25 : Iv.mem ⟨(1816938043429 / 6250000000000 : ℚ), (14535504396613 / 50000000000000 : ℚ)⟩ (((3 : ℝ) * (1 / 10 : ℝ)) * ((1 : ℝ) - (((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((29071019165047 / 100000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (29071019165047 / 100000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) * ((((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((29071019165047 / 100000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (29071019165047 / 100000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (29071019165047 / 100000000000000 : ℝ)))))⁻¹)))) := Iv.mem_mul_pp h_m21 h_s24 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s26 : Iv.mem ⟨(10371821 / 100000000000000 : ℚ), (10470183 / 100000000000000 : ℚ)⟩ ((29071019165047 / 100000000000000 : ℝ) - (((3 : ℝ) * (1 / 10 : ℝ)) * ((1 : ℝ) - (((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((29071019165047 / 100000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (29071019165047 / 100000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) * ((((1 : ℝ) + ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * (((29071019165047 / 100000000000000 : ℝ) - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * (29071019165047 / 100000000000000 : ℝ))) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹))) + (((3 : ℝ) * (2 : ℝ)) * (a3 - ((9 / 10 : ℝ) * (29071019165047 / 100000000000000 : ℝ)))))⁻¹))))) := Iv.mem_sub_b h_c7 h_m25 (by norm_num) (by norm_num)
  exact h_s26
private lemma s1_right_r2_hi (a1 a3 : ℝ)
    (ha1 : Iv.mem ⟨(14545839 / 50000000 : ℚ), (14545839 / 50000000 : ℚ)⟩ a1)
    (ha3 : Iv.mem ⟨(28922753433383 / 100000000000000 : ℚ), (28922755433383 / 100000000000000 : ℚ)⟩ a3) :
    0 < r2Raw fn23Params a1 (29071019165047 / 100000000000000 : ℚ) a3 := by
  have h := s1_right_r2_hi_op a1 a3 ha1 ha3
  unfold r2Raw fn23Params; dsimp only; push_cast
  exact lt_of_lt_of_le (by norm_num) h.1


set_option maxHeartbeats 800000 in
private lemma s1l_s1 (a1 : ℝ) (a2 : ℝ) (a3 : ℝ)
    (hi_a1 : Iv.mem ⟨(14544839 / 50000000 : ℚ), (14544839 / 50000000 : ℚ)⟩ a1)
    (hi_a2 : Iv.mem ⟨(5814210157013 / 20000000000000 : ℚ), (5814214157013 / 20000000000000 : ℚ)⟩ a2)
    (hi_a3 : Iv.mem ⟨(7230703080377 / 25000000000000 : ℚ), (7230703580377 / 25000000000000 : ℚ)⟩ a3) :
    Iv.mem ⟨(578068117013 / 20000000000000 : ℚ), (578072117013 / 20000000000000 : ℚ)⟩ (a2 - ((9 / 10 : ℝ) * a1)) ∧
    Iv.mem ⟨(2758848614949 / 100000000000000 : ℚ), (55177372299 / 2000000000000 : ℚ)⟩ (a3 - ((9 / 10 : ℝ) * a2)) ∧
    Iv.mem ⟨(3365523415359 / 12500000000000 : ℚ), (13462093661437 / 50000000000000 : ℚ)⟩ ((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) ∧
    Iv.mem ⟨(3386408587103 / 12500000000000 : ℚ), (6772817752277 / 25000000000000 : ℚ)⟩ (((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) ∧
    Iv.mem ⟨(6810873402607 / 25000000000000 : ℚ), (136217490649 / 500000000000 : ℚ)⟩ ((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * a2)) ^ 2))) ∧
    Iv.mem ⟨(4615523415359 / 12500000000000 : ℚ), (18462093661437 / 50000000000000 : ℚ)⟩ (((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + (1 / 10 : ℝ)) ∧
    Iv.mem ⟨(4636408587103 / 12500000000000 : ℚ), (9272817752277 / 25000000000000 : ℚ)⟩ ((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + (1 / 10 : ℝ)) ∧
    Iv.mem ⟨(9310873402607 / 25000000000000 : ℚ), (186217490649 / 500000000000 : ℚ)⟩ (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ)) ∧
    Iv.mem ⟨(1862174680521 / 50000000000000 : ℚ), (186217490649 / 5000000000000 : ℚ)⟩ ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) := by
  have h_c1 : Iv.mem ⟨(1 / 10 : ℚ), (1 / 10 : ℚ)⟩ (1 / 10 : ℝ) := Iv.mem_pt_r (1 / 10 : ℚ) (1 / 10 : ℝ) (by push_cast; norm_num)
  have h_c2 : Iv.mem ⟨(2 : ℚ), (2 : ℚ)⟩ (2 : ℝ) := Iv.mem_pt_r (2 : ℚ) (2 : ℝ) (by push_cast; norm_num)
  have h_c3 : Iv.mem ⟨(10 : ℚ), (10 : ℚ)⟩ (10 : ℝ) := Iv.mem_pt_r (10 : ℚ) (10 : ℝ) (by push_cast; norm_num)
  have h_c4 : Iv.mem ⟨(9 / 10 : ℚ), (9 / 10 : ℚ)⟩ (9 / 10 : ℝ) := Iv.mem_pt_r (9 / 10 : ℚ) (9 / 10 : ℝ) (by push_cast; norm_num)
  have h_m1 : Iv.mem ⟨(130903551 / 500000000 : ℚ), (130903551 / 500000000 : ℚ)⟩ ((9 / 10 : ℝ) * a1) := Iv.mem_mul_pp h_c4 hi_a1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s2 : Iv.mem ⟨(578068117013 / 20000000000000 : ℚ), (578072117013 / 20000000000000 : ℚ)⟩ (a2 - ((9 / 10 : ℝ) * a1)) := Iv.mem_sub_b hi_a2 h_m1 (by norm_num) (by norm_num)
  have h_m3 : Iv.mem ⟨(13081972853279 / 50000000000000 : ℚ), (26163963706559 / 100000000000000 : ℚ)⟩ ((9 / 10 : ℝ) * a2) := Iv.mem_mul_pp h_c4 hi_a2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s4 : Iv.mem ⟨(2758848614949 / 100000000000000 : ℚ), (55177372299 / 2000000000000 : ℚ)⟩ (a3 - ((9 / 10 : ℝ) * a2)) := Iv.mem_sub_b hi_a3 h_m3 (by norm_num) (by norm_num)
  have h_q5 : Iv.mem ⟨(2115523415359 / 25000000000000 : ℚ), (8462093661437 / 100000000000000 : ℚ)⟩ (a1 ^ 2) := Iv.mem_sq_nn hi_a1 (by norm_num) (by norm_num) (by norm_num)
  have h_m6 : Iv.mem ⟨(2115523415359 / 12500000000000 : ℚ), (8462093661437 / 50000000000000 : ℚ)⟩ ((2 : ℝ) * (a1 ^ 2)) := Iv.mem_mul_pp h_c2 h_q5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a7 : Iv.mem ⟨(3365523415359 / 12500000000000 : ℚ), (13462093661437 / 50000000000000 : ℚ)⟩ ((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) := Iv.mem_add_b h_c1 h_m6 (by norm_num) (by norm_num)
  have h_q8 : Iv.mem ⟨(652661617 / 781250000000 : ℚ), (83541843117 / 100000000000000 : ℚ)⟩ ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2) := Iv.mem_sq_nn h_s2 (by norm_num) (by norm_num) (by norm_num)
  have h_m9 : Iv.mem ⟨(652661617 / 390625000000 : ℚ), (83541843117 / 50000000000000 : ℚ)⟩ ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2)) := Iv.mem_mul_pp h_c2 h_q8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a10 : Iv.mem ⟨(3386408587103 / 12500000000000 : ℚ), (6772817752277 / 25000000000000 : ℚ)⟩ (((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) := Iv.mem_add_b h_a7 h_m9 (by norm_num) (by norm_num)
  have h_q11 : Iv.mem ⟨(38056228401 / 50000000000000 : ℚ), (38056780173 / 50000000000000 : ℚ)⟩ ((a3 - ((9 / 10 : ℝ) * a2)) ^ 2) := Iv.mem_sq_nn h_s4 (by norm_num) (by norm_num) (by norm_num)
  have h_m12 : Iv.mem ⟨(38056228401 / 25000000000000 : ℚ), (38056780173 / 25000000000000 : ℚ)⟩ ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * a2)) ^ 2)) := Iv.mem_mul_pp h_c2 h_q11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a13 : Iv.mem ⟨(6810873402607 / 25000000000000 : ℚ), (136217490649 / 500000000000 : ℚ)⟩ ((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * a2)) ^ 2))) := Iv.mem_add_b h_a10 h_m12 (by norm_num) (by norm_num)
  have h_a14 : Iv.mem ⟨(4615523415359 / 12500000000000 : ℚ), (18462093661437 / 50000000000000 : ℚ)⟩ (((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + (1 / 10 : ℝ)) := Iv.mem_add_b h_a7 h_c1 (by norm_num) (by norm_num)
  have h_a15 : Iv.mem ⟨(4636408587103 / 12500000000000 : ℚ), (9272817752277 / 25000000000000 : ℚ)⟩ ((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + (1 / 10 : ℝ)) := Iv.mem_add_b h_a10 h_c1 (by norm_num) (by norm_num)
  have h_a16 : Iv.mem ⟨(9310873402607 / 25000000000000 : ℚ), (186217490649 / 500000000000 : ℚ)⟩ (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ)) := Iv.mem_add_b h_a13 h_c1 (by norm_num) (by norm_num)
  have h_i17 : Iv.mem ⟨(1 / 10 : ℚ), (1 / 10 : ℚ)⟩ ((10 : ℝ)⁻¹) := Iv.mem_inv_pos_b h_c3 (by norm_num) (by norm_num) (by norm_num)
  have h_m18 : Iv.mem ⟨(1862174680521 / 50000000000000 : ℚ), (186217490649 / 5000000000000 : ℚ)⟩ ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) := Iv.mem_mul_pp h_a16 h_i17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h_s2, h_s4, h_a7, h_a10, h_a13, h_a14, h_a15, h_a16, h_m18⟩

set_option maxHeartbeats 800000 in
private lemma s1l_s2 (a3 : ℝ) (da3 : ℝ) (tau3 : ℝ) (ti1 : ℝ) (ti3 : ℝ) (kap : ℝ)
    (hi_a3 : Iv.mem ⟨(7230703080377 / 25000000000000 : ℚ), (7230703580377 / 25000000000000 : ℚ)⟩ a3)
    (hi_da3 : Iv.mem ⟨(2758848614949 / 100000000000000 : ℚ), (55177372299 / 2000000000000 : ℚ)⟩ da3)
    (hi_tau3 : Iv.mem ⟨(6810873402607 / 25000000000000 : ℚ), (136217490649 / 500000000000 : ℚ)⟩ tau3)
    (hi_ti1 : Iv.mem ⟨(4615523415359 / 12500000000000 : ℚ), (18462093661437 / 50000000000000 : ℚ)⟩ ti1)
    (hi_ti3 : Iv.mem ⟨(9310873402607 / 25000000000000 : ℚ), (186217490649 / 500000000000 : ℚ)⟩ ti3)
    (hi_kap : Iv.mem ⟨(1862174680521 / 50000000000000 : ℚ), (186217490649 / 5000000000000 : ℚ)⟩ kap) :
    Iv.mem ⟨(3385314858983 / 12500000000000 : ℚ), (27082518871867 / 100000000000000 : ℚ)⟩ ((1 / 10 : ℝ) * (ti1⁻¹)) ∧
    Iv.mem ⟨(13425162111717 / 50000000000000 : ℚ), (26850327481631 / 100000000000000 : ℚ)⟩ ((1 / 10 : ℝ) * (ti3⁻¹)) ∧
    Iv.mem ⟨(4641720533307 / 5000000000000 : ℚ), (46417214175373 / 50000000000000 : ℚ)⟩ (((1 / 10 : ℝ) * (ti3⁻¹)) * (a3⁻¹)) ∧
    Iv.mem ⟨(107649605965193 / 100000000000000 : ℚ), (107649734168687 / 100000000000000 : ℚ)⟩ ((((1 / 10 : ℝ) * (ti3⁻¹)) * (a3⁻¹)) + (((((1 : ℝ) - ((1 / 10 : ℝ) * (ti3⁻¹))) * da3) * (2 : ℝ)) * (tau3⁻¹))) ∧
    Iv.mem ⟨(139251620510437 / 50000000000000 : ℚ), (278503276029771 / 100000000000000 : ℚ)⟩ (((1 : ℝ) + kap) * (ti3⁻¹)) ∧
    Iv.mem ⟨(-92834538209737 / 100000000000000 : ℚ), (-92834300807153 / 100000000000000 : ℚ)⟩ ((((2 : ℝ) * da3) * (ti3⁻¹)) - ((((1 / 10 : ℝ) * (ti3⁻¹)) * (a3⁻¹)) + (((((1 : ℝ) - ((1 / 10 : ℝ) * (ti3⁻¹))) * da3) * (2 : ℝ)) * (tau3⁻¹)))) ∧
    Iv.mem ⟨(-2561182938503 / 100000000000000 : ℚ), (-512231564403 / 20000000000000 : ℚ)⟩ (((((2 : ℝ) * da3) * (ti3⁻¹)) - ((((1 / 10 : ℝ) * (ti3⁻¹)) * (a3⁻¹)) + (((((1 : ℝ) - ((1 / 10 : ℝ) * (ti3⁻¹))) * da3) * (2 : ℝ)) * (tau3⁻¹)))) * da3) := by
  have h_c1 : Iv.mem ⟨(1 / 10 : ℚ), (1 / 10 : ℚ)⟩ (1 / 10 : ℝ) := Iv.mem_pt_r (1 / 10 : ℚ) (1 / 10 : ℝ) (by push_cast; norm_num)
  have h_c2 : Iv.mem ⟨(2 : ℚ), (2 : ℚ)⟩ (2 : ℝ) := Iv.mem_pt_r (2 : ℚ) (2 : ℝ) (by push_cast; norm_num)
  have h_c3 : Iv.mem ⟨(1 : ℚ), (1 : ℚ)⟩ (1 : ℝ) := Iv.mem_pt_r (1 : ℚ) (1 : ℝ) (by push_cast; norm_num)
  have h_i1 : Iv.mem ⟨(135412594359323 / 50000000000000 : ℚ), (135412594359331 / 50000000000000 : ℚ)⟩ (ti1⁻¹) := Iv.mem_inv_pos_b hi_ti1 (by norm_num) (by norm_num) (by norm_num)
  have h_m2 : Iv.mem ⟨(3385314858983 / 12500000000000 : ℚ), (27082518871867 / 100000000000000 : ℚ)⟩ ((1 / 10 : ℝ) * (ti1⁻¹)) := Iv.mem_mul_pp h_c1 h_i1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i3 : Iv.mem ⟨(268503242234343 / 100000000000000 : ℚ), (16781454676019 / 6250000000000 : ℚ)⟩ (ti3⁻¹) := Iv.mem_inv_pos_b hi_ti3 (by norm_num) (by norm_num) (by norm_num)
  have h_m4 : Iv.mem ⟨(13425162111717 / 50000000000000 : ℚ), (26850327481631 / 100000000000000 : ℚ)⟩ ((1 / 10 : ℝ) * (ti3⁻¹)) := Iv.mem_mul_pp h_c1 h_i3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i5 : Iv.mem ⟨(43218477500319 / 12500000000000 : ℚ), (172873921955433 / 50000000000000 : ℚ)⟩ (a3⁻¹) := Iv.mem_inv_pos_b hi_a3 (by norm_num) (by norm_num) (by norm_num)
  have h_m6 : Iv.mem ⟨(4641720533307 / 5000000000000 : ℚ), (46417214175373 / 50000000000000 : ℚ)⟩ (((1 / 10 : ℝ) * (ti3⁻¹)) * (a3⁻¹)) := Iv.mem_mul_pp h_m4 h_i5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s7 : Iv.mem ⟨(73149672518369 / 100000000000000 : ℚ), (36574837888283 / 50000000000000 : ℚ)⟩ ((1 : ℝ) - ((1 / 10 : ℝ) * (ti3⁻¹))) := Iv.mem_sub_b h_c3 h_m4 (by norm_num) (by norm_num)
  have h_m8 : Iv.mem ⟨(252261090889 / 12500000000000 : ℚ), (1009051723469 / 50000000000000 : ℚ)⟩ (((1 : ℝ) - ((1 / 10 : ℝ) * (ti3⁻¹))) * da3) := Iv.mem_mul_pp h_s7 hi_da3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m9 : Iv.mem ⟨(252261090889 / 6250000000000 : ℚ), (1009051723469 / 25000000000000 : ℚ)⟩ ((((1 : ℝ) - ((1 / 10 : ℝ) * (ti3⁻¹))) * da3) * (2 : ℝ)) := Iv.mem_mul_pp h_m8 h_c2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i10 : Iv.mem ⟨(183530028933061 / 50000000000000 : ℚ), (367060118757027 / 100000000000000 : ℚ)⟩ (tau3⁻¹) := Iv.mem_inv_pos_b hi_tau3 (by norm_num) (by norm_num) (by norm_num)
  have h_m11 : Iv.mem ⟨(14815195299053 / 100000000000000 : ℚ), (14815305817941 / 100000000000000 : ℚ)⟩ (((((1 : ℝ) - ((1 / 10 : ℝ) * (ti3⁻¹))) * da3) * (2 : ℝ)) * (tau3⁻¹)) := Iv.mem_mul_pp h_m9 h_i10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a12 : Iv.mem ⟨(107649605965193 / 100000000000000 : ℚ), (107649734168687 / 100000000000000 : ℚ)⟩ ((((1 / 10 : ℝ) * (ti3⁻¹)) * (a3⁻¹)) + (((((1 : ℝ) - ((1 / 10 : ℝ) * (ti3⁻¹))) * da3) * (2 : ℝ)) * (tau3⁻¹))) := Iv.mem_add_b h_m6 h_m11 (by norm_num) (by norm_num)
  have h_a13 : Iv.mem ⟨(51862174680521 / 50000000000000 : ℚ), (5186217490649 / 5000000000000 : ℚ)⟩ ((1 : ℝ) + kap) := Iv.mem_add_b h_c3 hi_kap (by norm_num) (by norm_num)
  have h_i14 : Iv.mem ⟨(268503242234343 / 100000000000000 : ℚ), (16781454676019 / 6250000000000 : ℚ)⟩ (ti3⁻¹) := Iv.mem_inv_pos_b hi_ti3 (by norm_num) (by norm_num) (by norm_num)
  have h_m15 : Iv.mem ⟨(139251620510437 / 50000000000000 : ℚ), (278503276029771 / 100000000000000 : ℚ)⟩ (((1 : ℝ) + kap) * (ti3⁻¹)) := Iv.mem_mul_pp h_a13 h_i14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m16 : Iv.mem ⟨(2758848614949 / 50000000000000 : ℚ), (55177372299 / 1000000000000 : ℚ)⟩ ((2 : ℝ) * da3) := Iv.mem_mul_pp h_c2 hi_da3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i17 : Iv.mem ⟨(268503242234343 / 100000000000000 : ℚ), (16781454676019 / 6250000000000 : ℚ)⟩ (ti3⁻¹) := Iv.mem_inv_pos_b hi_ti3 (by norm_num) (by norm_num) (by norm_num)
  have h_m18 : Iv.mem ⟨(296303919179 / 2000000000000 : ℚ), (370382628951 / 2500000000000 : ℚ)⟩ (((2 : ℝ) * da3) * (ti3⁻¹)) := Iv.mem_mul_pp h_m16 h_i17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s19 : Iv.mem ⟨(-92834538209737 / 100000000000000 : ℚ), (-92834300807153 / 100000000000000 : ℚ)⟩ ((((2 : ℝ) * da3) * (ti3⁻¹)) - ((((1 / 10 : ℝ) * (ti3⁻¹)) * (a3⁻¹)) + (((((1 : ℝ) - ((1 / 10 : ℝ) * (ti3⁻¹))) * da3) * (2 : ℝ)) * (tau3⁻¹)))) := Iv.mem_sub_b h_m18 h_a12 (by norm_num) (by norm_num)
  have h_m20 : Iv.mem ⟨(-2561182938503 / 100000000000000 : ℚ), (-512231564403 / 20000000000000 : ℚ)⟩ (((((2 : ℝ) * da3) * (ti3⁻¹)) - ((((1 / 10 : ℝ) * (ti3⁻¹)) * (a3⁻¹)) + (((((1 : ℝ) - ((1 / 10 : ℝ) * (ti3⁻¹))) * da3) * (2 : ℝ)) * (tau3⁻¹)))) * da3) := Iv.mem_mul_np h_s19 hi_da3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h_m2, h_m4, h_m6, h_a12, h_m15, h_s19, h_m20⟩

set_option maxHeartbeats 800000 in
private lemma s1l_s3 (da3 : ℝ) (ti2 : ℝ) (lam3 : ℝ) (V3 : ℝ) (cu : ℝ) (cv : ℝ)
    (hi_da3 : Iv.mem ⟨(2758848614949 / 100000000000000 : ℚ), (55177372299 / 2000000000000 : ℚ)⟩ da3)
    (hi_ti2 : Iv.mem ⟨(4636408587103 / 12500000000000 : ℚ), (9272817752277 / 25000000000000 : ℚ)⟩ ti2)
    (hi_lam3 : Iv.mem ⟨(107649605965193 / 100000000000000 : ℚ), (107649734168687 / 100000000000000 : ℚ)⟩ lam3)
    (hi_V3 : Iv.mem ⟨(139251620510437 / 50000000000000 : ℚ), (278503276029771 / 100000000000000 : ℚ)⟩ V3)
    (hi_cu : Iv.mem ⟨(-92834538209737 / 100000000000000 : ℚ), (-92834300807153 / 100000000000000 : ℚ)⟩ cu)
    (hi_cv : Iv.mem ⟨(-2561182938503 / 100000000000000 : ℚ), (-512231564403 / 20000000000000 : ℚ)⟩ cv) :
    Iv.mem ⟨(162032956919491 / 100000000000000 : ℚ), (162033756284791 / 100000000000000 : ℚ)⟩ (((V3 + (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹)))) * ((lam3 ^ 2) * (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹)))) - ((lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹)))) ^ 2)) ∧
    Iv.mem ⟨(8976522554391 / 25000000000000 : ℚ), (17953177507931 / 50000000000000 : ℚ)⟩ (((lam3 ^ 2) * (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹))) * ((((V3 + (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹)))) * ((lam3 ^ 2) * (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹)))) - ((lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹)))) ^ 2))⁻¹)) ∧
    Iv.mem ⟨(30964505166361 / 100000000000000 : ℚ), (3096477583 / 10000000000 : ℚ)⟩ ((-(lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹))))) * ((((V3 + (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹)))) * ((lam3 ^ 2) * (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹)))) - ((lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹)))) ^ 2))⁻¹)) ∧
    Iv.mem ⟨(99291386486941 / 50000000000000 : ℚ), (99291956211049 / 50000000000000 : ℚ)⟩ ((V3 + (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹)))) * ((((V3 + (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹)))) * ((lam3 ^ 2) * (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹)))) - ((lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹)))) ^ 2))⁻¹)) := by
  have h_c1 : Iv.mem ⟨(2 : ℚ), (2 : ℚ)⟩ (2 : ℝ) := Iv.mem_pt_r (2 : ℚ) (2 : ℝ) (by push_cast; norm_num)
  have h_q1 : Iv.mem ⟨(16398823473 / 25000000000000 : ℚ), (13119316089 / 20000000000000 : ℚ)⟩ (cv ^ 2) := Iv.mem_sq_np hi_cv (by norm_num) (by norm_num) (by norm_num)
  have h_i2 : Iv.mem ⟨(134802606218919 / 50000000000000 : ℚ), (67401307311283 / 25000000000000 : ℚ)⟩ (ti2⁻¹) := Iv.mem_inv_pos_b hi_ti2 (by norm_num) (by norm_num) (by norm_num)
  have h_m3 : Iv.mem ⟨(88424165723 / 50000000000000 : ℚ), (88425905543 / 50000000000000 : ℚ)⟩ ((cv ^ 2) * (ti2⁻¹)) := Iv.mem_mul_pp h_q1 h_i2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_q4 : Iv.mem ⟨(86182074063529 / 100000000000000 : ℚ), (10772814355769 / 12500000000000 : ℚ)⟩ (cu ^ 2) := Iv.mem_sq_np hi_cu (by norm_num) (by norm_num) (by norm_num)
  have h_i5 : Iv.mem ⟨(1 / 2 : ℚ), (1 / 2 : ℚ)⟩ ((2 : ℝ)⁻¹) := Iv.mem_inv_pos_b h_c1 (by norm_num) (by norm_num) (by norm_num)
  have h_m6 : Iv.mem ⟨(10772759257941 / 25000000000000 : ℚ), (10772814355769 / 25000000000000 : ℚ)⟩ ((cu ^ 2) * ((2 : ℝ)⁻¹)) := Iv.mem_mul_pp h_q4 h_i5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a7 : Iv.mem ⟨(4326788536321 / 10000000000000 : ℚ), (21634054617081 / 50000000000000 : ℚ)⟩ (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹))) := Iv.mem_add_b h_m3 h_m6 (by norm_num) (by norm_num)
  have h_q8 : Iv.mem ⟨(115884376644613 / 100000000000000 : ℚ), (11588465266589 / 10000000000000 : ℚ)⟩ (lam3 ^ 2) := Iv.mem_sq_nn hi_lam3 (by norm_num) (by norm_num) (by norm_num)
  have h_q9 : Iv.mem ⟨(38056228401 / 50000000000000 : ℚ), (38056780173 / 50000000000000 : ℚ)⟩ (da3 ^ 2) := Iv.mem_sq_nn hi_da3 (by norm_num) (by norm_num) (by norm_num)
  have h_i10 : Iv.mem ⟨(134802606218919 / 50000000000000 : ℚ), (67401307311283 / 25000000000000 : ℚ)⟩ (ti2⁻¹) := Iv.mem_inv_pos_b hi_ti2 (by norm_num) (by norm_num) (by norm_num)
  have h_m11 : Iv.mem ⟨(51300787713 / 25000000000000 : ℚ), (102603069429 / 50000000000000 : ℚ)⟩ ((da3 ^ 2) * (ti2⁻¹)) := Iv.mem_mul_pp h_q9 h_i10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i12 : Iv.mem ⟨(1 / 2 : ℚ), (1 / 2 : ℚ)⟩ ((2 : ℝ)⁻¹) := Iv.mem_inv_pos_b h_c1 (by norm_num) (by norm_num) (by norm_num)
  have h_a13 : Iv.mem ⟨(12551300787713 / 25000000000000 : ℚ), (25102603069429 / 50000000000000 : ℚ)⟩ (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹)) := Iv.mem_add_b h_m11 h_i12 (by norm_num) (by norm_num)
  have h_m14 : Iv.mem ⟨(29089993357263 / 50000000000000 : ℚ), (5818012875421 / 10000000000000 : ℚ)⟩ ((lam3 ^ 2) * (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹))) := Iv.mem_mul_pp h_q8 h_a13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m15 : Iv.mem ⟨(-35329836131 / 50000000000000 : ℚ), (-70658467099 / 100000000000000 : ℚ)⟩ (da3 * cv) := Iv.mem_mul_pn hi_da3 hi_cv (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i16 : Iv.mem ⟨(134802606218919 / 50000000000000 : ℚ), (67401307311283 / 25000000000000 : ℚ)⟩ (ti2⁻¹) := Iv.mem_inv_pos_b hi_ti2 (by norm_num) (by norm_num) (by norm_num)
  have h_m17 : Iv.mem ⟨(-95251085693 / 50000000000000 : ℚ), (-190498910327 / 100000000000000 : ℚ)⟩ ((da3 * cv) * (ti2⁻¹)) := Iv.mem_mul_np h_m15 h_i16 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i18 : Iv.mem ⟨(1 / 2 : ℚ), (1 / 2 : ℚ)⟩ ((2 : ℝ)⁻¹) := Iv.mem_inv_pos_b h_c1 (by norm_num) (by norm_num) (by norm_num)
  have h_m19 : Iv.mem ⟨(-46417269104869 / 100000000000000 : ℚ), (-5802143800447 / 12500000000000 : ℚ)⟩ (cu * ((2 : ℝ)⁻¹)) := Iv.mem_mul_np hi_cu h_i18 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a20 : Iv.mem ⟨(-9321554255251 / 20000000000000 : ℚ), (-46607649313903 / 100000000000000 : ℚ)⟩ (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹))) := Iv.mem_add_b h_m17 h_m19 (by norm_num) (by norm_num)
  have h_m21 : Iv.mem ⟨(-50173141880839 / 100000000000000 : ℚ), (-10034590167211 / 20000000000000 : ℚ)⟩ (lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹)))) := Iv.mem_mul_pn hi_lam3 h_a20 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a22 : Iv.mem ⟨(80442781596021 / 25000000000000 : ℚ), (321771385263933 / 100000000000000 : ℚ)⟩ (V3 + (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹)))) := Iv.mem_add_b hi_V3 h_a7 (by norm_num) (by norm_num)
  have h_m23 : Iv.mem ⟨(585019995567 / 312500000000 : ℚ), (93603503120381 / 50000000000000 : ℚ)⟩ ((V3 + (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹)))) * ((lam3 ^ 2) * (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹)))) := Iv.mem_mul_pp h_a22 h_m14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_q24 : Iv.mem ⟨(25173249955971 / 100000000000000 : ℚ), (25173441661949 / 100000000000000 : ℚ)⟩ ((lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹)))) ^ 2) := Iv.mem_sq_np h_m21 (by norm_num) (by norm_num) (by norm_num)
  have h_s25 : Iv.mem ⟨(162032956919491 / 100000000000000 : ℚ), (162033756284791 / 100000000000000 : ℚ)⟩ (((V3 + (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹)))) * ((lam3 ^ 2) * (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹)))) - ((lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹)))) ^ 2)) := Iv.mem_sub_b h_m23 h_q24 (by norm_num) (by norm_num)
  have h_i26 : Iv.mem ⟨(61715535264293 / 100000000000000 : ℚ), (12343167945727 / 20000000000000 : ℚ)⟩ ((((V3 + (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹)))) * ((lam3 ^ 2) * (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹)))) - ((lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹)))) ^ 2))⁻¹) := Iv.mem_inv_pos_b h_s25 (by norm_num) (by norm_num) (by norm_num)
  have h_m27 : Iv.mem ⟨(8976522554391 / 25000000000000 : ℚ), (17953177507931 / 50000000000000 : ℚ)⟩ (((lam3 ^ 2) * (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹))) * ((((V3 + (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹)))) * ((lam3 ^ 2) * (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹)))) - ((lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹)))) ^ 2))⁻¹)) := Iv.mem_mul_pp h_m14 h_i26 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_n28 : Iv.mem ⟨(10034590167211 / 20000000000000 : ℚ), (50173141880839 / 100000000000000 : ℚ)⟩ (-(lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹))))) := Iv.mem_neg_b h_m21 (by norm_num) (by norm_num)
  have h_m29 : Iv.mem ⟨(30964505166361 / 100000000000000 : ℚ), (3096477583 / 10000000000 : ℚ)⟩ ((-(lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹))))) * ((((V3 + (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹)))) * ((lam3 ^ 2) * (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹)))) - ((lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹)))) ^ 2))⁻¹)) := Iv.mem_mul_pp h_n28 h_i26 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m30 : Iv.mem ⟨(99291386486941 / 50000000000000 : ℚ), (99291956211049 / 50000000000000 : ℚ)⟩ ((V3 + (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹)))) * ((((V3 + (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹)))) * ((lam3 ^ 2) * (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹)))) - ((lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹)))) ^ 2))⁻¹)) := Iv.mem_mul_pp h_a22 h_i26 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h_s25, h_m27, h_m29, h_m30⟩

set_option maxHeartbeats 800000 in
private lemma s1l_s4 (a2 : ℝ) (da2 : ℝ) (tau2 : ℝ) (p3r : ℝ) (h201 : ℝ) (h211 : ℝ)
    (hi_a2 : Iv.mem ⟨(5814210157013 / 20000000000000 : ℚ), (5814214157013 / 20000000000000 : ℚ)⟩ a2)
    (hi_da2 : Iv.mem ⟨(578068117013 / 20000000000000 : ℚ), (578072117013 / 20000000000000 : ℚ)⟩ da2)
    (hi_tau2 : Iv.mem ⟨(3386408587103 / 12500000000000 : ℚ), (6772817752277 / 25000000000000 : ℚ)⟩ tau2)
    (hi_p3r : Iv.mem ⟨(4641720533307 / 5000000000000 : ℚ), (46417214175373 / 50000000000000 : ℚ)⟩ p3r)
    (hi_h201 : Iv.mem ⟨(30964505166361 / 100000000000000 : ℚ), (3096477583 / 10000000000 : ℚ)⟩ h201)
    (hi_h211 : Iv.mem ⟨(99291386486941 / 50000000000000 : ℚ), (99291956211049 / 50000000000000 : ℚ)⟩ h211) :
    Iv.mem ⟨(25381375404609 / 100000000000000 : ℚ), (25381714882031 / 100000000000000 : ℚ)⟩ ((a2 * (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹))) * (h211⁻¹)) ∧
    Iv.mem ⟨(8730801693637 / 10000000000000 : ℚ), (17461848950483 / 20000000000000 : ℚ)⟩ (((a2 * (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹))) * (h211⁻¹)) * (a2⁻¹)) ∧
    Iv.mem ⟨(103229917226089 / 100000000000000 : ℚ), (20646265802361 / 20000000000000 : ℚ)⟩ ((((a2 * (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹))) * (h211⁻¹)) * (a2⁻¹)) + (((((1 : ℝ) - ((a2 * (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹))) * (h211⁻¹))) * da2) * (2 : ℝ)) * (tau2⁻¹))) := by
  have h_c1 : Iv.mem ⟨(9 / 10 : ℚ), (9 / 10 : ℚ)⟩ (9 / 10 : ℝ) := Iv.mem_pt_r (9 / 10 : ℚ) (9 / 10 : ℝ) (by push_cast; norm_num)
  have h_c2 : Iv.mem ⟨(3 : ℚ), (3 : ℚ)⟩ (3 : ℝ) := Iv.mem_pt_r (3 : ℚ) (3 : ℝ) (by push_cast; norm_num)
  have h_c3 : Iv.mem ⟨(2 : ℚ), (2 : ℚ)⟩ (2 : ℝ) := Iv.mem_pt_r (2 : ℚ) (2 : ℝ) (by push_cast; norm_num)
  have h_c4 : Iv.mem ⟨(1 : ℚ), (1 : ℚ)⟩ (1 : ℝ) := Iv.mem_pt_r (1 : ℚ) (1 : ℝ) (by push_cast; norm_num)
  have h_s1 : Iv.mem ⟨(83808998571941 / 50000000000000 : ℚ), (167619407255737 / 100000000000000 : ℚ)⟩ (h211 - h201) := Iv.mem_sub_b hi_h211 hi_h201 (by norm_num) (by norm_num)
  have h_m2 : Iv.mem ⟨(41775484799763 / 50000000000000 : ℚ), (10443873189459 / 12500000000000 : ℚ)⟩ ((9 / 10 : ℝ) * p3r) := Iv.mem_mul_pp h_c1 hi_p3r (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m3 : Iv.mem ⟨(140046461837019 / 100000000000000 : ℚ), (140047666677697 / 100000000000000 : ℚ)⟩ ((h211 - h201) * ((9 / 10 : ℝ) * p3r)) := Iv.mem_mul_pp h_s1 h_m2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i4 : Iv.mem ⟨(33333333333333 / 100000000000000 : ℚ), (16666666666667 / 50000000000000 : ℚ)⟩ ((3 : ℝ)⁻¹) := Iv.mem_inv_pos_b h_c2 (by norm_num) (by norm_num) (by norm_num)
  have h_a5 : Iv.mem ⟨(10836237198147 / 6250000000000 : ℚ), (173381000011031 / 100000000000000 : ℚ)⟩ (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹)) := Iv.mem_add_b h_m3 h_i4 (by norm_num) (by norm_num)
  have h_m6 : Iv.mem ⟨(25201664152507 / 50000000000000 : ℚ), (50403713241061 / 100000000000000 : ℚ)⟩ (a2 * (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹))) := Iv.mem_mul_pp hi_a2 h_a5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i7 : Iv.mem ⟨(50356546399109 / 100000000000000 : ℚ), (786825552187 / 1562500000000 : ℚ)⟩ (h211⁻¹) := Iv.mem_inv_pos_b hi_h211 (by norm_num) (by norm_num) (by norm_num)
  have h_m8 : Iv.mem ⟨(25381375404609 / 100000000000000 : ℚ), (25381714882031 / 100000000000000 : ℚ)⟩ ((a2 * (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹))) * (h211⁻¹)) := Iv.mem_mul_pp h_m6 h_i7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i9 : Iv.mem ⟨(85996144362331 / 25000000000000 : ℚ), (343984814100267 / 100000000000000 : ℚ)⟩ (a2⁻¹) := Iv.mem_inv_pos_b hi_a2 (by norm_num) (by norm_num) (by norm_num)
  have h_m10 : Iv.mem ⟨(8730801693637 / 10000000000000 : ℚ), (17461848950483 / 20000000000000 : ℚ)⟩ (((a2 * (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹))) * (h211⁻¹)) * (a2⁻¹)) := Iv.mem_mul_pp h_m8 h_i9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s11 : Iv.mem ⟨(74618285117969 / 100000000000000 : ℚ), (74618624595391 / 100000000000000 : ℚ)⟩ ((1 : ℝ) - ((a2 * (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹))) * (h211⁻¹))) := Iv.mem_sub_b h_c4 h_m8 (by norm_num) (by norm_num)
  have h_m12 : Iv.mem ⟨(539180644661 / 25000000000000 : ℚ), (2156747314423 / 100000000000000 : ℚ)⟩ (((1 : ℝ) - ((a2 * (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹))) * (h211⁻¹))) * da2) := Iv.mem_mul_pp h_s11 hi_da2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m13 : Iv.mem ⟨(539180644661 / 12500000000000 : ℚ), (2156747314423 / 50000000000000 : ℚ)⟩ ((((1 : ℝ) - ((a2 * (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹))) * (h211⁻¹))) * da2) * (2 : ℝ)) := Iv.mem_mul_pp h_m12 h_c3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i14 : Iv.mem ⟨(369122585523507 / 100000000000000 : ℚ), (92280654257181 / 25000000000000 : ℚ)⟩ (tau2⁻¹) := Iv.mem_inv_pos_b hi_tau2 (by norm_num) (by norm_num) (by norm_num)
  have h_m15 : Iv.mem ⟨(15921900289719 / 100000000000000 : ℚ), (1592208425939 / 10000000000000 : ℚ)⟩ (((((1 : ℝ) - ((a2 * (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹))) * (h211⁻¹))) * da2) * (2 : ℝ)) * (tau2⁻¹)) := Iv.mem_mul_pp h_m13 h_i14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a16 : Iv.mem ⟨(103229917226089 / 100000000000000 : ℚ), (20646265802361 / 20000000000000 : ℚ)⟩ ((((a2 * (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹))) * (h211⁻¹)) * (a2⁻¹)) + (((((1 : ℝ) - ((a2 * (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹))) * (h211⁻¹))) * da2) * (2 : ℝ)) * (tau2⁻¹))) := Iv.mem_add_b h_m10 h_m15 (by norm_num) (by norm_num)
  exact ⟨h_m8, h_m10, h_a16⟩

set_option maxHeartbeats 800000 in
private lemma s1l_s5 (a2 : ℝ) (da2 : ℝ) (da3 : ℝ) (tau2 : ℝ) (ti2 : ℝ) (lam3 : ℝ) (p3r : ℝ) (p2r : ℝ)
    (hi_a2 : Iv.mem ⟨(5814210157013 / 20000000000000 : ℚ), (5814214157013 / 20000000000000 : ℚ)⟩ a2)
    (hi_da2 : Iv.mem ⟨(578068117013 / 20000000000000 : ℚ), (578072117013 / 20000000000000 : ℚ)⟩ da2)
    (hi_da3 : Iv.mem ⟨(2758848614949 / 100000000000000 : ℚ), (55177372299 / 2000000000000 : ℚ)⟩ da3)
    (hi_tau2 : Iv.mem ⟨(3386408587103 / 12500000000000 : ℚ), (6772817752277 / 25000000000000 : ℚ)⟩ tau2)
    (hi_ti2 : Iv.mem ⟨(4636408587103 / 12500000000000 : ℚ), (9272817752277 / 25000000000000 : ℚ)⟩ ti2)
    (hi_lam3 : Iv.mem ⟨(107649605965193 / 100000000000000 : ℚ), (107649734168687 / 100000000000000 : ℚ)⟩ lam3)
    (hi_p3r : Iv.mem ⟨(4641720533307 / 5000000000000 : ℚ), (46417214175373 / 50000000000000 : ℚ)⟩ p3r)
    (hi_p2r : Iv.mem ⟨(8730801693637 / 10000000000000 : ℚ), (17461848950483 / 20000000000000 : ℚ)⟩ p2r) :
    Iv.mem ⟨(48515042634971 / 50000000000000 : ℚ), (1516095474013 / 1562500000000 : ℚ)⟩ ((1 : ℝ) - (lam3 * da3)) ∧
    Iv.mem ⟨(-10443873189459 / 12500000000000 : ℚ), (-41775484799763 / 50000000000000 : ℚ)⟩ (-((9 / 10 : ℝ) * p3r)) ∧
    Iv.mem ⟨(46404525987 / 1562500000000 : ℚ), (1484957365029 / 50000000000000 : ℚ)⟩ (lam3 * da3) ∧
    Iv.mem ⟨(-3758275152889 / 100000000000000 : ℚ), (-1878515710349 / 50000000000000 : ℚ)⟩ (((9 / 10 : ℝ) * p3r) - p2r) ∧
    Iv.mem ⟨(-1150586303447 / 20000000000000 : ℚ), (-5752673233303 / 100000000000000 : ℚ)⟩ ((((2 : ℝ) * da2) * (ti2⁻¹)) - (((2 : ℝ) * da2) * (tau2⁻¹))) ∧
    Iv.mem ⟨(-8314023253 / 5000000000000 : ℚ), (-41567962297 / 25000000000000 : ℚ)⟩ (da2 * ((((2 : ℝ) * da2) * (ti2⁻¹)) - (((2 : ℝ) * da2) * (tau2⁻¹)))) ∧
    Iv.mem ⟨(46898414832353 / 50000000000000 : ℚ), (750375019079 / 800000000000 : ℚ)⟩ ((1 : ℝ) - (((a2 * (2 : ℝ)) * da2) * (tau2⁻¹))) := by
  have h_c1 : Iv.mem ⟨(9 / 10 : ℚ), (9 / 10 : ℚ)⟩ (9 / 10 : ℝ) := Iv.mem_pt_r (9 / 10 : ℚ) (9 / 10 : ℝ) (by push_cast; norm_num)
  have h_c2 : Iv.mem ⟨(2 : ℚ), (2 : ℚ)⟩ (2 : ℝ) := Iv.mem_pt_r (2 : ℚ) (2 : ℝ) (by push_cast; norm_num)
  have h_c3 : Iv.mem ⟨(1 : ℚ), (1 : ℚ)⟩ (1 : ℝ) := Iv.mem_pt_r (1 : ℚ) (1 : ℝ) (by push_cast; norm_num)
  have h_m1 : Iv.mem ⟨(46404525987 / 1562500000000 : ℚ), (1484957365029 / 50000000000000 : ℚ)⟩ (lam3 * da3) := Iv.mem_mul_pp hi_lam3 hi_da3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s2 : Iv.mem ⟨(48515042634971 / 50000000000000 : ℚ), (1516095474013 / 1562500000000 : ℚ)⟩ ((1 : ℝ) - (lam3 * da3)) := Iv.mem_sub_b h_c3 h_m1 (by norm_num) (by norm_num)
  have h_m3 : Iv.mem ⟨(41775484799763 / 50000000000000 : ℚ), (10443873189459 / 12500000000000 : ℚ)⟩ ((9 / 10 : ℝ) * p3r) := Iv.mem_mul_pp h_c1 hi_p3r (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_n4 : Iv.mem ⟨(-10443873189459 / 12500000000000 : ℚ), (-41775484799763 / 50000000000000 : ℚ)⟩ (-((9 / 10 : ℝ) * p3r)) := Iv.mem_neg_b h_m3 (by norm_num) (by norm_num)
  have h_m5 : Iv.mem ⟨(46404525987 / 1562500000000 : ℚ), (1484957365029 / 50000000000000 : ℚ)⟩ (lam3 * da3) := Iv.mem_mul_pp hi_lam3 hi_da3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m6 : Iv.mem ⟨(41775484799763 / 50000000000000 : ℚ), (10443873189459 / 12500000000000 : ℚ)⟩ ((9 / 10 : ℝ) * p3r) := Iv.mem_mul_pp h_c1 hi_p3r (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s7 : Iv.mem ⟨(-3758275152889 / 100000000000000 : ℚ), (-1878515710349 / 50000000000000 : ℚ)⟩ (((9 / 10 : ℝ) * p3r) - p2r) := Iv.mem_sub_b h_m6 hi_p2r (by norm_num) (by norm_num)
  have h_m8 : Iv.mem ⟨(578068117013 / 10000000000000 : ℚ), (578072117013 / 10000000000000 : ℚ)⟩ ((2 : ℝ) * da2) := Iv.mem_mul_pp h_c2 hi_da2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i9 : Iv.mem ⟨(134802606218919 / 50000000000000 : ℚ), (67401307311283 / 25000000000000 : ℚ)⟩ (ti2⁻¹) := Iv.mem_inv_pos_b hi_ti2 (by norm_num) (by norm_num) (by norm_num)
  have h_m10 : Iv.mem ⟨(15585017749083 / 100000000000000 : ℚ), (15585126562751 / 100000000000000 : ℚ)⟩ (((2 : ℝ) * da2) * (ti2⁻¹)) := Iv.mem_mul_pp h_m8 h_i9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m11 : Iv.mem ⟨(578068117013 / 10000000000000 : ℚ), (578072117013 / 10000000000000 : ℚ)⟩ ((2 : ℝ) * da2) := Iv.mem_mul_pp h_c2 hi_da2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i12 : Iv.mem ⟨(369122585523507 / 100000000000000 : ℚ), (92280654257181 / 25000000000000 : ℚ)⟩ (tau2⁻¹) := Iv.mem_inv_pos_b hi_tau2 (by norm_num) (by norm_num) (by norm_num)
  have h_m13 : Iv.mem ⟨(10668899898027 / 50000000000000 : ℚ), (10668974633159 / 50000000000000 : ℚ)⟩ (((2 : ℝ) * da2) * (tau2⁻¹)) := Iv.mem_mul_pp h_m11 h_i12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s14 : Iv.mem ⟨(-1150586303447 / 20000000000000 : ℚ), (-5752673233303 / 100000000000000 : ℚ)⟩ ((((2 : ℝ) * da2) * (ti2⁻¹)) - (((2 : ℝ) * da2) * (tau2⁻¹))) := Iv.mem_sub_b h_m10 h_m13 (by norm_num) (by norm_num)
  have h_m15 : Iv.mem ⟨(-8314023253 / 5000000000000 : ℚ), (-41567962297 / 25000000000000 : ℚ)⟩ (da2 * ((((2 : ℝ) * da2) * (ti2⁻¹)) - (((2 : ℝ) * da2) * (tau2⁻¹)))) := Iv.mem_mul_pn hi_da2 h_s14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m16 : Iv.mem ⟨(5814210157013 / 10000000000000 : ℚ), (5814214157013 / 10000000000000 : ℚ)⟩ (a2 * (2 : ℝ)) := Iv.mem_mul_pp hi_a2 h_c2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m17 : Iv.mem ⟨(1680504758691 / 100000000000000 : ℚ), (210064692907 / 12500000000000 : ℚ)⟩ ((a2 * (2 : ℝ)) * da2) := Iv.mem_mul_pp h_m16 hi_da2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i18 : Iv.mem ⟨(369122585523507 / 100000000000000 : ℚ), (92280654257181 / 25000000000000 : ℚ)⟩ (tau2⁻¹) := Iv.mem_inv_pos_b hi_tau2 (by norm_num) (by norm_num) (by norm_num)
  have h_m19 : Iv.mem ⟨(49624980921 / 800000000000 : ℚ), (3101585167647 / 50000000000000 : ℚ)⟩ (((a2 * (2 : ℝ)) * da2) * (tau2⁻¹)) := Iv.mem_mul_pp h_m17 h_i18 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s20 : Iv.mem ⟨(46898414832353 / 50000000000000 : ℚ), (750375019079 / 800000000000 : ℚ)⟩ ((1 : ℝ) - (((a2 * (2 : ℝ)) * da2) * (tau2⁻¹))) := Iv.mem_sub_b h_c3 h_m19 (by norm_num) (by norm_num)
  exact ⟨h_s2, h_n4, h_m5, h_s7, h_s14, h_m15, h_s20⟩

set_option maxHeartbeats 800000 in
private lemma s1l_s6 (da2 : ℝ) (m00 : ℝ) (m01 : ℝ) (m10 : ℝ) (m11 : ℝ) (kud : ℝ) (kvd : ℝ) (zfac : ℝ)
    (hi_da2 : Iv.mem ⟨(578068117013 / 20000000000000 : ℚ), (578072117013 / 20000000000000 : ℚ)⟩ da2)
    (hi_m00 : Iv.mem ⟨(48515042634971 / 50000000000000 : ℚ), (1516095474013 / 1562500000000 : ℚ)⟩ m00)
    (hi_m01 : Iv.mem ⟨(-10443873189459 / 12500000000000 : ℚ), (-41775484799763 / 50000000000000 : ℚ)⟩ m01)
    (hi_m10 : Iv.mem ⟨(46404525987 / 1562500000000 : ℚ), (1484957365029 / 50000000000000 : ℚ)⟩ m10)
    (hi_m11 : Iv.mem ⟨(-3758275152889 / 100000000000000 : ℚ), (-1878515710349 / 50000000000000 : ℚ)⟩ m11)
    (hi_kud : Iv.mem ⟨(-1150586303447 / 20000000000000 : ℚ), (-5752673233303 / 100000000000000 : ℚ)⟩ kud)
    (hi_kvd : Iv.mem ⟨(-8314023253 / 5000000000000 : ℚ), (-41567962297 / 25000000000000 : ℚ)⟩ kvd)
    (hi_zfac : Iv.mem ⟨(46898414832353 / 50000000000000 : ℚ), (750375019079 / 800000000000 : ℚ)⟩ zfac) :
    Iv.mem ⟨(-606616532239 / 25000000000000 : ℚ), (-2426440469749 / 100000000000000 : ℚ)⟩ ((m00 * kvd) + ((m01 * zfac) * da2)) ∧
    Iv.mem ⟨(-41975145618383 / 50000000000000 : ℚ), (-20987496095513 / 25000000000000 : ℚ)⟩ ((m00 * kud) + (m01 * zfac)) ∧
    Iv.mem ⟨(-10682778207 / 10000000000000 : ℚ), (-106793009463 / 100000000000000 : ℚ)⟩ ((m10 * kvd) + ((m11 * zfac) * da2)) ∧
    Iv.mem ⟨(-3696001897483 / 100000000000000 : ℚ), (-461853051229 / 12500000000000 : ℚ)⟩ ((m10 * kud) + (m11 * zfac)) := by
  have h_m1 : Iv.mem ⟨(-161342118717 / 100000000000000 : ℚ), (-161333717047 / 100000000000000 : ℚ)⟩ (m00 * kvd) := Iv.mem_mul_pn hi_m00 hi_kvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m2 : Iv.mem ⟨(-7836821543799 / 10000000000000 : ℚ), (-78368160638477 / 100000000000000 : ℚ)⟩ (m01 * zfac) := Iv.mem_mul_np hi_m01 hi_zfac (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m3 : Iv.mem ⟨(-2265124010239 / 100000000000000 : ℚ), (-1132553376351 / 50000000000000 : ℚ)⟩ ((m01 * zfac) * da2) := Iv.mem_mul_np h_m2 hi_da2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a4 : Iv.mem ⟨(-606616532239 / 25000000000000 : ℚ), (-2426440469749 / 100000000000000 : ℚ)⟩ ((m00 * kvd) + ((m01 * zfac) * da2)) := Iv.mem_add_b h_m1 h_m3 (by norm_num) (by norm_num)
  have h_m5 : Iv.mem ⟨(-697759474847 / 12500000000000 : ℚ), (-223272949743 / 4000000000000 : ℚ)⟩ (m00 * kud) := Iv.mem_mul_pn hi_m00 hi_kud (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m6 : Iv.mem ⟨(-7836821543799 / 10000000000000 : ℚ), (-78368160638477 / 100000000000000 : ℚ)⟩ (m01 * zfac) := Iv.mem_mul_np hi_m01 hi_zfac (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a7 : Iv.mem ⟨(-41975145618383 / 50000000000000 : ℚ), (-20987496095513 / 25000000000000 : ℚ)⟩ ((m00 * kud) + (m01 * zfac)) := Iv.mem_add_b h_m5 h_m6 (by norm_num) (by norm_num)
  have h_m8 : Iv.mem ⟨(-2469194013 / 50000000000000 : ℚ), (-4938090461 / 100000000000000 : ℚ)⟩ (m10 * kvd) := Iv.mem_mul_pn hi_m10 hi_kvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m9 : Iv.mem ⟨(-1762572368471 / 50000000000000 : ℚ), (-3523976362121 / 100000000000000 : ℚ)⟩ (m11 * zfac) := Iv.mem_mul_np hi_m11 hi_zfac (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m10 : Iv.mem ⟨(-25472348511 / 25000000000000 : ℚ), (-50927459501 / 50000000000000 : ℚ)⟩ ((m11 * zfac) * da2) := Iv.mem_mul_np h_m9 hi_da2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a11 : Iv.mem ⟨(-10682778207 / 10000000000000 : ℚ), (-106793009463 / 100000000000000 : ℚ)⟩ ((m10 * kvd) + ((m11 * zfac) * da2)) := Iv.mem_add_b h_m8 h_m10 (by norm_num) (by norm_num)
  have h_m12 : Iv.mem ⟨(-170857160541 / 100000000000000 : ℚ), (-170848047711 / 100000000000000 : ℚ)⟩ (m10 * kud) := Iv.mem_mul_pn hi_m10 hi_kud (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m13 : Iv.mem ⟨(-1762572368471 / 50000000000000 : ℚ), (-3523976362121 / 100000000000000 : ℚ)⟩ (m11 * zfac) := Iv.mem_mul_np hi_m11 hi_zfac (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a14 : Iv.mem ⟨(-3696001897483 / 100000000000000 : ℚ), (-461853051229 / 12500000000000 : ℚ)⟩ ((m10 * kud) + (m11 * zfac)) := Iv.mem_add_b h_m12 h_m13 (by norm_num) (by norm_num)
  exact ⟨h_a4, h_a7, h_a11, h_a14⟩

set_option maxHeartbeats 800000 in
private lemma s1l_s7 (ti1 : ℝ) (h200 : ℝ) (h201 : ℝ) (h211 : ℝ) (c00 : ℝ) (c01 : ℝ) (c10 : ℝ) (c11 : ℝ)
    (hi_ti1 : Iv.mem ⟨(4615523415359 / 12500000000000 : ℚ), (18462093661437 / 50000000000000 : ℚ)⟩ ti1)
    (hi_h200 : Iv.mem ⟨(8976522554391 / 25000000000000 : ℚ), (17953177507931 / 50000000000000 : ℚ)⟩ h200)
    (hi_h201 : Iv.mem ⟨(30964505166361 / 100000000000000 : ℚ), (3096477583 / 10000000000 : ℚ)⟩ h201)
    (hi_h211 : Iv.mem ⟨(99291386486941 / 50000000000000 : ℚ), (99291956211049 / 50000000000000 : ℚ)⟩ h211)
    (hi_c00 : Iv.mem ⟨(-606616532239 / 25000000000000 : ℚ), (-2426440469749 / 100000000000000 : ℚ)⟩ c00)
    (hi_c01 : Iv.mem ⟨(-41975145618383 / 50000000000000 : ℚ), (-20987496095513 / 25000000000000 : ℚ)⟩ c01)
    (hi_c10 : Iv.mem ⟨(-10682778207 / 10000000000000 : ℚ), (-106793009463 / 100000000000000 : ℚ)⟩ c10)
    (hi_c11 : Iv.mem ⟨(-3696001897483 / 100000000000000 : ℚ), (-461853051229 / 12500000000000 : ℚ)⟩ c11) :
    Iv.mem ⟨(36947158666243 / 100000000000000 : ℚ), (18473579985799 / 50000000000000 : ℚ)⟩ (ti1 + ((c00 * ((h200 * c00) + (h201 * c10))) + (c10 * ((h201 * c00) + (h211 * c10))))) ∧
    Iv.mem ⟨(794762509667 / 100000000000000 : ℚ), (158960434497 / 20000000000000 : ℚ)⟩ ((c00 * ((h200 * c01) + (h201 * c11))) + (c10 * ((h201 * c01) + (h211 * c11)))) ∧
    Iv.mem ⟨(56874298082511 / 25000000000000 : ℚ), (113749187153161 / 50000000000000 : ℚ)⟩ ((2 : ℝ) + ((c01 * ((h200 * c01) + (h201 * c11))) + (c11 * ((h201 * c01) + (h211 * c11))))) ∧
    Iv.mem ⟨(16809486301299 / 20000000000000 : ℚ), (3361914872531 / 4000000000000 : ℚ)⟩ (((ti1 + ((c00 * ((h200 * c00) + (h201 * c10))) + (c10 * ((h201 * c00) + (h211 * c10))))) * ((2 : ℝ) + ((c01 * ((h200 * c01) + (h201 * c11))) + (c11 * ((h201 * c01) + (h211 * c11)))))) - (((c00 * ((h200 * c01) + (h201 * c11))) + (c10 * ((h201 * c01) + (h211 * c11)))) ^ 2)) := by
  have h_c1 : Iv.mem ⟨(2 : ℚ), (2 : ℚ)⟩ (2 : ℝ) := Iv.mem_pt_r (2 : ℚ) (2 : ℝ) (by push_cast; norm_num)
  have h_m1 : Iv.mem ⟨(-871255542603 / 100000000000000 : ℚ), (-871239904143 / 100000000000000 : ℚ)⟩ (h200 * c00) := Iv.mem_mul_pn hi_h200 hi_c00 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m2 : Iv.mem ⟨(-33078983243 / 100000000000000 : ℚ), (-8266981733 / 25000000000000 : ℚ)⟩ (h201 * c10) := Iv.mem_mul_pn hi_h201 hi_c10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a3 : Iv.mem ⟨(-452167262923 / 50000000000000 : ℚ), (-36172313243 / 4000000000000 : ℚ)⟩ ((h200 * c00) + (h201 * c10)) := Iv.mem_add_b h_m1 h_m2 (by norm_num) (by norm_num)
  have h_m4 : Iv.mem ⟨(-7535872402081 / 25000000000000 : ℚ), (-602863142597 / 2000000000000 : ℚ)⟩ (h200 * c01) := Iv.mem_mul_pn hi_h200 hi_c01 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m5 : Iv.mem ⟨(-1144458702229 / 100000000000000 : ℚ), (-114408409527 / 10000000000000 : ℚ)⟩ (h201 * c11) := Iv.mem_mul_pn hi_h201 hi_c11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a6 : Iv.mem ⟨(-31287948310553 / 100000000000000 : ℚ), (-195545257657 / 625000000000 : ℚ)⟩ ((h200 * c01) + (h201 * c11)) := Iv.mem_add_b h_m4 h_m5 (by norm_num) (by norm_num)
  have h_m7 : Iv.mem ⟨(-751349797423 / 100000000000000 : ℚ), (-375667642307 / 50000000000000 : ℚ)⟩ (h201 * c00) := Iv.mem_mul_pn hi_h201 hi_c00 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m8 : Iv.mem ⟨(-212142789189 / 100000000000000 : ℚ), (-212072519533 / 100000000000000 : ℚ)⟩ (h211 * c10) := Iv.mem_mul_pn hi_h211 hi_c10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a9 : Iv.mem ⟨(-240873146653 / 25000000000000 : ℚ), (-963407804147 / 100000000000000 : ℚ)⟩ ((h201 * c00) + (h211 * c10)) := Iv.mem_add_b h_m7 h_m8 (by norm_num) (by norm_num)
  have h_m10 : Iv.mem ⟨(-25995019490097 / 100000000000000 : ℚ), (-25994697251139 / 100000000000000 : ℚ)⟩ (h201 * c01) := Iv.mem_mul_pn hi_h201 hi_c01 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m11 : Iv.mem ⟨(-7339665171217 / 100000000000000 : ℚ), (-183432119239 / 2500000000000 : ℚ)⟩ (h211 * c11) := Iv.mem_mul_pn hi_h211 hi_c11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a12 : Iv.mem ⟨(-16667342330657 / 50000000000000 : ℚ), (-33331982020699 / 100000000000000 : ℚ)⟩ ((h201 * c01) + (h211 * c11)) := Iv.mem_add_b h_m10 h_m11 (by norm_num) (by norm_num)
  have h_m13 : Iv.mem ⟨(1371405699 / 6250000000000 : ℚ), (21943370963 / 100000000000000 : ℚ)⟩ (c00 * ((h200 * c00) + (h201 * c10))) := Iv.mem_mul_nn hi_c00 h_a3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m14 : Iv.mem ⟨(1028852187 / 100000000000000 : ℚ), (1029277761 / 100000000000000 : ℚ)⟩ (c10 * ((h201 * c00) + (h211 * c10))) := Iv.mem_mul_nn hi_c10 h_a9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a15 : Iv.mem ⟨(22971343371 / 100000000000000 : ℚ), (5743162181 / 25000000000000 : ℚ)⟩ ((c00 * ((h200 * c00) + (h201 * c10))) + (c10 * ((h201 * c00) + (h211 * c10)))) := Iv.mem_add_b h_m13 h_m14 (by norm_num) (by norm_num)
  have h_a16 : Iv.mem ⟨(36947158666243 / 100000000000000 : ℚ), (18473579985799 / 50000000000000 : ℚ)⟩ (ti1 + ((c00 * ((h200 * c00) + (h201 * c10))) + (c10 * ((h201 * c00) + (h211 * c10))))) := Iv.mem_add_b hi_ti1 h_a15 (by norm_num) (by norm_num)
  have h_m17 : Iv.mem ⟨(379583141477 / 50000000000000 : ℚ), (759191468201 / 100000000000000 : ℚ)⟩ (c00 * ((h200 * c01) + (h201 * c11))) := Iv.mem_mul_nn hi_c00 h_a6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m18 : Iv.mem ⟨(35596226713 / 100000000000000 : ℚ), (8902676071 / 25000000000000 : ℚ)⟩ (c10 * ((h201 * c01) + (h211 * c11))) := Iv.mem_mul_nn hi_c10 h_a12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a19 : Iv.mem ⟨(794762509667 / 100000000000000 : ℚ), (158960434497 / 20000000000000 : ℚ)⟩ ((c00 * ((h200 * c01) + (h201 * c11))) + (c10 * ((h201 * c01) + (h211 * c11)))) := Iv.mem_add_b h_m17 h_m18 (by norm_num) (by norm_num)
  have h_m20 : Iv.mem ⟨(26265634122063 / 100000000000000 : ℚ), (26266323728719 / 100000000000000 : ℚ)⟩ (c01 * ((h200 * c01) + (h201 * c11))) := Iv.mem_mul_nn hi_c01 h_a6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m21 : Iv.mem ⟨(1231558207981 / 100000000000000 : ℚ), (1232050577603 / 100000000000000 : ℚ)⟩ (c11 * ((h201 * c01) + (h211 * c11))) := Iv.mem_mul_nn hi_c11 h_a12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a22 : Iv.mem ⟨(6874298082511 / 25000000000000 : ℚ), (13749187153161 / 50000000000000 : ℚ)⟩ ((c01 * ((h200 * c01) + (h201 * c11))) + (c11 * ((h201 * c01) + (h211 * c11)))) := Iv.mem_add_b h_m20 h_m21 (by norm_num) (by norm_num)
  have h_a23 : Iv.mem ⟨(56874298082511 / 25000000000000 : ℚ), (113749187153161 / 50000000000000 : ℚ)⟩ ((2 : ℝ) + ((c01 * ((h200 * c01) + (h201 * c11))) + (c11 * ((h201 * c01) + (h211 * c11))))) := Iv.mem_add_b h_c1 h_a22 (by norm_num) (by norm_num)
  have h_m24 : Iv.mem ⟨(84053748611429 / 100000000000000 : ℚ), (42027094143871 / 50000000000000 : ℚ)⟩ ((ti1 + ((c00 * ((h200 * c00) + (h201 * c10))) + (c10 * ((h201 * c00) + (h211 * c10))))) * ((2 : ℝ) + ((c01 * ((h200 * c01) + (h201 * c11))) + (c11 * ((h201 * c01) + (h211 * c11)))))) := Iv.mem_mul_pp h_a16 h_a23 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_q25 : Iv.mem ⟨(6316474467 / 100000000000000 : ℚ), (3158552467 / 50000000000000 : ℚ)⟩ (((c00 * ((h200 * c01) + (h201 * c11))) + (c10 * ((h201 * c01) + (h211 * c11)))) ^ 2) := Iv.mem_sq_nn h_a19 (by norm_num) (by norm_num) (by norm_num)
  have h_s26 : Iv.mem ⟨(16809486301299 / 20000000000000 : ℚ), (3361914872531 / 4000000000000 : ℚ)⟩ (((ti1 + ((c00 * ((h200 * c00) + (h201 * c10))) + (c10 * ((h201 * c00) + (h211 * c10))))) * ((2 : ℝ) + ((c01 * ((h200 * c01) + (h201 * c11))) + (c11 * ((h201 * c01) + (h211 * c11)))))) - (((c00 * ((h200 * c01) + (h201 * c11))) + (c10 * ((h201 * c01) + (h211 * c11)))) ^ 2)) := Iv.mem_sub_b h_m24 h_q25 (by norm_num) (by norm_num)
  exact ⟨h_a16, h_a19, h_a23, h_s26⟩

set_option maxHeartbeats 800000 in
private lemma s1l_s8 (da2 : ℝ) (lam2 : ℝ) (q00 : ℝ) (q01 : ℝ) (q11 : ℝ) (detQ1 : ℝ)
    (hi_da2 : Iv.mem ⟨(578068117013 / 20000000000000 : ℚ), (578072117013 / 20000000000000 : ℚ)⟩ da2)
    (hi_lam2 : Iv.mem ⟨(103229917226089 / 100000000000000 : ℚ), (20646265802361 / 20000000000000 : ℚ)⟩ lam2)
    (hi_q00 : Iv.mem ⟨(36947158666243 / 100000000000000 : ℚ), (18473579985799 / 50000000000000 : ℚ)⟩ q00)
    (hi_q01 : Iv.mem ⟨(794762509667 / 100000000000000 : ℚ), (158960434497 / 20000000000000 : ℚ)⟩ q01)
    (hi_q11 : Iv.mem ⟨(56874298082511 / 25000000000000 : ℚ), (113749187153161 / 50000000000000 : ℚ)⟩ q11)
    (hi_detQ1 : Iv.mem ⟨(16809486301299 / 20000000000000 : ℚ), (3361914872531 / 4000000000000 : ℚ)⟩ detQ1) :
    Iv.mem ⟨(1774982546699 / 25000000000000 : ℚ), (3550118872299 / 50000000000000 : ℚ)⟩ (((q11 * (lam2 * da2)) - (q01 * lam2)) * (detQ1⁻¹)) ∧
    Iv.mem ⟨(11337826144679 / 25000000000000 : ℚ), (45352166376561 / 100000000000000 : ℚ)⟩ ((((-q01) * (lam2 * da2)) + (q00 * lam2)) * (detQ1⁻¹)) ∧
    Iv.mem ⟨(9405590904857 / 20000000000000 : ℚ), (47029497972701 / 100000000000000 : ℚ)⟩ (((lam2 * da2) * (((q11 * (lam2 * da2)) - (q01 * lam2)) * (detQ1⁻¹))) + (lam2 * ((((-q01) * (lam2 * da2)) + (q00 * lam2)) * (detQ1⁻¹)))) ∧
    Iv.mem ⟨(212632505790401 / 100000000000000 : ℚ), (53159871087079 / 25000000000000 : ℚ)⟩ ((((lam2 * da2) * (((q11 * (lam2 * da2)) - (q01 * lam2)) * (detQ1⁻¹))) + (lam2 * ((((-q01) * (lam2 * da2)) + (q00 * lam2)) * (detQ1⁻¹))))⁻¹) := by
  have h_m1 : Iv.mem ⟨(1491848096757 / 50000000000000 : ℚ), (745939411299 / 25000000000000 : ℚ)⟩ (lam2 * da2) := Iv.mem_mul_pp hi_lam2 hi_da2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i2 : Iv.mem ⟨(59489906075293 / 50000000000000 : ℚ), (118980435460747 / 100000000000000 : ℚ)⟩ (detQ1⁻¹) := Iv.mem_inv_pos_b hi_detQ1 (by norm_num) (by norm_num) (by norm_num)
  have h_m3 : Iv.mem ⟨(3393912533951 / 50000000000000 : ℚ), (3394000068031 / 50000000000000 : ℚ)⟩ (q11 * (lam2 * da2)) := Iv.mem_mul_pp hi_q11 h_m1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m4 : Iv.mem ⟨(820432680873 / 100000000000000 : ℚ), (820484845671 / 100000000000000 : ℚ)⟩ (q01 * lam2) := Iv.mem_mul_pp hi_q01 hi_lam2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s5 : Iv.mem ⟨(5967340222231 / 100000000000000 : ℚ), (5967567455189 / 100000000000000 : ℚ)⟩ ((q11 * (lam2 * da2)) - (q01 * lam2)) := Iv.mem_sub_b h_m3 h_m4 (by norm_num) (by norm_num)
  have h_m6 : Iv.mem ⟨(1774982546699 / 25000000000000 : ℚ), (3550118872299 / 50000000000000 : ℚ)⟩ (((q11 * (lam2 * da2)) - (q01 * lam2)) * (detQ1⁻¹)) := Iv.mem_mul_pp h_s5 h_i2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_n7 : Iv.mem ⟨(-158960434497 / 20000000000000 : ℚ), (-794762509667 / 100000000000000 : ℚ)⟩ (-q01) := Iv.mem_neg_b hi_q01 (by norm_num) (by norm_num)
  have h_m8 : Iv.mem ⟨(-11857485293 / 50000000000000 : ℚ), (-5928324687 / 25000000000000 : ℚ)⟩ ((-q01) * (lam2 * da2)) := Iv.mem_mul_np h_n7 h_m1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m9 : Iv.mem ⟨(19070260654277 / 50000000000000 : ℚ), (38141044270799 / 100000000000000 : ℚ)⟩ (q00 * lam2) := Iv.mem_mul_pp hi_q00 hi_lam2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a10 : Iv.mem ⟨(2382300396123 / 6250000000000 : ℚ), (38117330972051 / 100000000000000 : ℚ)⟩ (((-q01) * (lam2 * da2)) + (q00 * lam2)) := Iv.mem_add_b h_m8 h_m9 (by norm_num) (by norm_num)
  have h_m11 : Iv.mem ⟨(11337826144679 / 25000000000000 : ℚ), (45352166376561 / 100000000000000 : ℚ)⟩ ((((-q01) * (lam2 * da2)) + (q00 * lam2)) * (detQ1⁻¹)) := Iv.mem_mul_pp h_a10 h_i2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m12 : Iv.mem ⟨(8473613869 / 4000000000000 : ℚ), (52963471633 / 25000000000000 : ℚ)⟩ ((lam2 * da2) * (((q11 * (lam2 * da2)) - (q01 * lam2)) * (detQ1⁻¹))) := Iv.mem_mul_pp h_m1 h_m6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m13 : Iv.mem ⟨(1170402854439 / 2500000000000 : ℚ), (46817644086169 / 100000000000000 : ℚ)⟩ (lam2 * ((((-q01) * (lam2 * da2)) + (q00 * lam2)) * (detQ1⁻¹))) := Iv.mem_mul_pp hi_lam2 h_m11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a14 : Iv.mem ⟨(9405590904857 / 20000000000000 : ℚ), (47029497972701 / 100000000000000 : ℚ)⟩ (((lam2 * da2) * (((q11 * (lam2 * da2)) - (q01 * lam2)) * (detQ1⁻¹))) + (lam2 * ((((-q01) * (lam2 * da2)) + (q00 * lam2)) * (detQ1⁻¹)))) := Iv.mem_add_b h_m12 h_m13 (by norm_num) (by norm_num)
  have h_i15 : Iv.mem ⟨(212632505790401 / 100000000000000 : ℚ), (53159871087079 / 25000000000000 : ℚ)⟩ ((((lam2 * da2) * (((q11 * (lam2 * da2)) - (q01 * lam2)) * (detQ1⁻¹))) + (lam2 * ((((-q01) * (lam2 * da2)) + (q00 * lam2)) * (detQ1⁻¹))))⁻¹) := Iv.mem_inv_pos_b h_a14 (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h_m6, h_m11, h_a14, h_i15⟩

set_option maxHeartbeats 800000 in
private lemma s1l_s9 (h200 : ℝ) (h201 : ℝ) (h211 : ℝ) (c00 : ℝ) (c01 : ℝ) (c10 : ℝ) (c11 : ℝ) (bq0 : ℝ) (bq1 : ℝ)
    (hi_h200 : Iv.mem ⟨(8976522554391 / 25000000000000 : ℚ), (17953177507931 / 50000000000000 : ℚ)⟩ h200)
    (hi_h201 : Iv.mem ⟨(30964505166361 / 100000000000000 : ℚ), (3096477583 / 10000000000 : ℚ)⟩ h201)
    (hi_h211 : Iv.mem ⟨(99291386486941 / 50000000000000 : ℚ), (99291956211049 / 50000000000000 : ℚ)⟩ h211)
    (hi_c00 : Iv.mem ⟨(-606616532239 / 25000000000000 : ℚ), (-2426440469749 / 100000000000000 : ℚ)⟩ c00)
    (hi_c01 : Iv.mem ⟨(-41975145618383 / 50000000000000 : ℚ), (-20987496095513 / 25000000000000 : ℚ)⟩ c01)
    (hi_c10 : Iv.mem ⟨(-10682778207 / 10000000000000 : ℚ), (-106793009463 / 100000000000000 : ℚ)⟩ c10)
    (hi_c11 : Iv.mem ⟨(-3696001897483 / 100000000000000 : ℚ), (-461853051229 / 12500000000000 : ℚ)⟩ c11)
    (hi_bq0 : Iv.mem ⟨(1774982546699 / 25000000000000 : ℚ), (3550118872299 / 50000000000000 : ℚ)⟩ bq0)
    (hi_bq1 : Iv.mem ⟨(11337826144679 / 25000000000000 : ℚ), (45352166376561 / 100000000000000 : ℚ)⟩ bq1) :
    Iv.mem ⟨(-14253972274957 / 100000000000000 : ℚ), (-178167216087 / 1250000000000 : ℚ)⟩ ((h200 * ((c00 * bq0) + (c01 * bq1))) + (h201 * ((c10 * bq0) + (c11 * bq1)))) ∧
    Iv.mem ⟨(-7593205956503 / 50000000000000 : ℚ), (-3796222492459 / 25000000000000 : ℚ)⟩ ((h201 * ((c00 * bq0) + (c01 * bq1))) + (h211 * ((c10 * bq0) + (c11 * bq1)))) := by
  have h_m1 : Iv.mem ⟨(-172284863949 / 100000000000000 : ℚ), (-10767223711 / 6250000000000 : ℚ)⟩ (c00 * bq0) := Iv.mem_mul_np hi_c00 hi_bq0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m2 : Iv.mem ⟨(-19036637877653 / 50000000000000 : ℚ), (-4759051638861 / 12500000000000 : ℚ)⟩ (c01 * bq1) := Iv.mem_mul_np hi_c01 hi_bq1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a3 : Iv.mem ⟨(-7649112123851 / 20000000000000 : ℚ), (-4780586086283 / 12500000000000 : ℚ)⟩ ((c00 * bq0) + (c01 * bq1)) := Iv.mem_add_b h_m1 h_m2 (by norm_num) (by norm_num)
  have h_m4 : Iv.mem ⟨(-1517005301 / 20000000000000 : ℚ), (-1895557279 / 25000000000000 : ℚ)⟩ (c10 * bq0) := Iv.mem_mul_np hi_c10 hi_bq0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m5 : Iv.mem ⟨(-419054232457 / 25000000000000 : ℚ), (-1675651071751 / 100000000000000 : ℚ)⟩ (c11 * bq1) := Iv.mem_mul_np hi_c11 hi_bq1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a6 : Iv.mem ⟨(-1683801956333 / 100000000000000 : ℚ), (-1683233300867 / 100000000000000 : ℚ)⟩ ((c10 * bq0) + (c11 * bq1)) := Iv.mem_add_b h_m4 h_m5 (by norm_num) (by norm_num)
  have h_m7 : Iv.mem ⟨(-13732586773757 / 100000000000000 : ℚ), (-1716521553069 / 12500000000000 : ℚ)⟩ (h200 * ((c00 * bq0) + (c01 * bq1))) := Iv.mem_mul_pn hi_h200 h_a3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m8 : Iv.mem ⟨(-1303463753 / 250000000000 : ℚ), (-65150607801 / 12500000000000 : ℚ)⟩ (h201 * ((c10 * bq0) + (c11 * bq1))) := Iv.mem_mul_pn hi_h201 h_a6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a9 : Iv.mem ⟨(-14253972274957 / 100000000000000 : ℚ), (-178167216087 / 1250000000000 : ℚ)⟩ ((h200 * ((c00 * bq0) + (c01 * bq1))) + (h201 * ((c10 * bq0) + (c11 * bq1)))) := Iv.mem_add_b h_m7 h_m8 (by norm_num) (by norm_num)
  have h_m10 : Iv.mem ⟨(-296066302767 / 2500000000000 : ℚ), (-2368455721071 / 20000000000000 : ℚ)⟩ (h201 * ((c00 * bq0) + (c01 * bq1))) := Iv.mem_mul_pn hi_h201 h_a3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m11 : Iv.mem ⟨(-1671879901163 / 50000000000000 : ℚ), (-3342611364481 / 100000000000000 : ℚ)⟩ (h211 * ((c10 * bq0) + (c11 * bq1))) := Iv.mem_mul_pn hi_h211 h_a6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a12 : Iv.mem ⟨(-7593205956503 / 50000000000000 : ℚ), (-3796222492459 / 25000000000000 : ℚ)⟩ ((h201 * ((c00 * bq0) + (c01 * bq1))) + (h211 * ((c10 * bq0) + (c11 * bq1)))) := Iv.mem_add_b h_m10 h_m11 (by norm_num) (by norm_num)
  exact ⟨h_a9, h_a12⟩

private lemma s1l_chain (a1 a2 a3 : ℝ)
    (ha1 : Iv.mem ⟨(14544839 / 50000000 : ℚ), (14544839 / 50000000 : ℚ)⟩ a1)
    (ha2 : Iv.mem ⟨(5814210157013 / 20000000000000 : ℚ), (5814214157013 / 20000000000000 : ℚ)⟩ a2)
    (ha3 : Iv.mem ⟨(7230703080377 / 25000000000000 : ℚ), (7230703580377 / 25000000000000 : ℚ)⟩ a3) :
    Iv.mem ⟨(578068117013 / 20000000000000 : ℚ), (578072117013 / 20000000000000 : ℚ)⟩ (da2D fn23Params a1 a2) ∧
    Iv.mem ⟨(3365523415359 / 12500000000000 : ℚ), (13462093661437 / 50000000000000 : ℚ)⟩ (tau1D fn23Params a1) ∧
    Iv.mem ⟨(3386408587103 / 12500000000000 : ℚ), (6772817752277 / 25000000000000 : ℚ)⟩ (tau2D fn23Params a1 a2) ∧
    Iv.mem ⟨(3385314858983 / 12500000000000 : ℚ), (27082518871867 / 100000000000000 : ℚ)⟩ (aE1Raw fn23Params a1) ∧
    Iv.mem ⟨(13425162111717 / 50000000000000 : ℚ), (26850327481631 / 100000000000000 : ℚ)⟩ (aP3Raw fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(107649605965193 / 100000000000000 : ℚ), (107649734168687 / 100000000000000 : ℚ)⟩ (lam3Raw fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(162032956919491 / 100000000000000 : ℚ), (162033756284791 / 100000000000000 : ℚ)⟩ (detS2Raw fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(99291386486941 / 50000000000000 : ℚ), (99291956211049 / 50000000000000 : ℚ)⟩ (h211Raw fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(25381375404609 / 100000000000000 : ℚ), (25381714882031 / 100000000000000 : ℚ)⟩ (aP2Raw fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(8730801693637 / 10000000000000 : ℚ), (17461848950483 / 20000000000000 : ℚ)⟩ (p2rD fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(103229917226089 / 100000000000000 : ℚ), (20646265802361 / 20000000000000 : ℚ)⟩ (lam2Raw fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(48515042634971 / 50000000000000 : ℚ), (1516095474013 / 1562500000000 : ℚ)⟩ (m00D fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(-10443873189459 / 12500000000000 : ℚ), (-41775484799763 / 50000000000000 : ℚ)⟩ (m01D fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(46404525987 / 1562500000000 : ℚ), (1484957365029 / 50000000000000 : ℚ)⟩ (m10D fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(-3758275152889 / 100000000000000 : ℚ), (-1878515710349 / 50000000000000 : ℚ)⟩ (m11D fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(46898414832353 / 50000000000000 : ℚ), (750375019079 / 800000000000 : ℚ)⟩ (zfacD fn23Params a1 a2) ∧
    Iv.mem ⟨(16809486301299 / 20000000000000 : ℚ), (3361914872531 / 4000000000000 : ℚ)⟩ (detQ1Raw fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(9405590904857 / 20000000000000 : ℚ), (47029497972701 / 100000000000000 : ℚ)⟩ (denom1Raw fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(212632505790401 / 100000000000000 : ℚ), (53159871087079 / 25000000000000 : ℚ)⟩ (h1D fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(-14253972274957 / 100000000000000 : ℚ), (-178167216087 / 1250000000000 : ℚ)⟩ (ht0D fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(-7593205956503 / 50000000000000 : ℚ), (-3796222492459 / 25000000000000 : ℚ)⟩ (ht1D fn23Params a1 a2 a3) := by
  have ⟨hda2_, hda3_, htau1_, htau2_, htau3_, hti1_, hti2_, hti3_, hkap_⟩ := s1l_s1 a1 a2 a3 ha1 ha2 ha3
  have hda2 : Iv.mem ⟨(578068117013 / 20000000000000 : ℚ), (578072117013 / 20000000000000 : ℚ)⟩ (da2D fn23Params a1 a2) := hda2_
  have hda3 : Iv.mem ⟨(2758848614949 / 100000000000000 : ℚ), (55177372299 / 2000000000000 : ℚ)⟩ (da3D fn23Params a2 a3) := hda3_
  have htau1 : Iv.mem ⟨(3365523415359 / 12500000000000 : ℚ), (13462093661437 / 50000000000000 : ℚ)⟩ (tau1D fn23Params a1) := htau1_
  have htau2 : Iv.mem ⟨(3386408587103 / 12500000000000 : ℚ), (6772817752277 / 25000000000000 : ℚ)⟩ (tau2D fn23Params a1 a2) := htau2_
  have htau3 : Iv.mem ⟨(6810873402607 / 25000000000000 : ℚ), (136217490649 / 500000000000 : ℚ)⟩ (tau3D fn23Params a1 a2 a3) := htau3_
  have hti1 : Iv.mem ⟨(4615523415359 / 12500000000000 : ℚ), (18462093661437 / 50000000000000 : ℚ)⟩ (ti1D fn23Params a1) := hti1_
  have hti2 : Iv.mem ⟨(4636408587103 / 12500000000000 : ℚ), (9272817752277 / 25000000000000 : ℚ)⟩ (ti2D fn23Params a1 a2) := hti2_
  have hti3 : Iv.mem ⟨(9310873402607 / 25000000000000 : ℚ), (186217490649 / 500000000000 : ℚ)⟩ (ti3D fn23Params a1 a2 a3) := hti3_
  have hkap : Iv.mem ⟨(1862174680521 / 50000000000000 : ℚ), (186217490649 / 5000000000000 : ℚ)⟩ (kapD fn23Params a1 a2 a3) := hkap_
  have ⟨haE1_, haP3_, hp3r_, hlam3_, hV3_, hcu_, hcv_⟩ := s1l_s2 a3 (da3D fn23Params a2 a3) (tau3D fn23Params a1 a2 a3) (ti1D fn23Params a1) (ti3D fn23Params a1 a2 a3) (kapD fn23Params a1 a2 a3) ha3 hda3 htau3 hti1 hti3 hkap
  have haE1 : Iv.mem ⟨(3385314858983 / 12500000000000 : ℚ), (27082518871867 / 100000000000000 : ℚ)⟩ (aE1Raw fn23Params a1) := haE1_
  have haP3 : Iv.mem ⟨(13425162111717 / 50000000000000 : ℚ), (26850327481631 / 100000000000000 : ℚ)⟩ (aP3Raw fn23Params a1 a2 a3) := haP3_
  have hp3r : Iv.mem ⟨(4641720533307 / 5000000000000 : ℚ), (46417214175373 / 50000000000000 : ℚ)⟩ (p3rD fn23Params a1 a2 a3) := hp3r_
  have hlam3 : Iv.mem ⟨(107649605965193 / 100000000000000 : ℚ), (107649734168687 / 100000000000000 : ℚ)⟩ (lam3Raw fn23Params a1 a2 a3) := hlam3_
  have hV3 : Iv.mem ⟨(139251620510437 / 50000000000000 : ℚ), (278503276029771 / 100000000000000 : ℚ)⟩ (V3D fn23Params a1 a2 a3) := hV3_
  have hcu : Iv.mem ⟨(-92834538209737 / 100000000000000 : ℚ), (-92834300807153 / 100000000000000 : ℚ)⟩ (cuD fn23Params a1 a2 a3) := hcu_
  have hcv : Iv.mem ⟨(-2561182938503 / 100000000000000 : ℚ), (-512231564403 / 20000000000000 : ℚ)⟩ (cvD fn23Params a1 a2 a3) := hcv_
  have ⟨hdetS2_, hh200_, hh201_, hh211_⟩ := s1l_s3 (da3D fn23Params a2 a3) (ti2D fn23Params a1 a2) (lam3Raw fn23Params a1 a2 a3) (V3D fn23Params a1 a2 a3) (cuD fn23Params a1 a2 a3) (cvD fn23Params a1 a2 a3) hda3 hti2 hlam3 hV3 hcu hcv
  have hdetS2 : Iv.mem ⟨(162032956919491 / 100000000000000 : ℚ), (162033756284791 / 100000000000000 : ℚ)⟩ (detS2Raw fn23Params a1 a2 a3) := hdetS2_
  have hh200 : Iv.mem ⟨(8976522554391 / 25000000000000 : ℚ), (17953177507931 / 50000000000000 : ℚ)⟩ (h200D fn23Params a1 a2 a3) := hh200_
  have hh201 : Iv.mem ⟨(30964505166361 / 100000000000000 : ℚ), (3096477583 / 10000000000 : ℚ)⟩ (h201D fn23Params a1 a2 a3) := hh201_
  have hh211 : Iv.mem ⟨(99291386486941 / 50000000000000 : ℚ), (99291956211049 / 50000000000000 : ℚ)⟩ (h211Raw fn23Params a1 a2 a3) := hh211_
  have ⟨haP2_, hp2r_, hlam2_⟩ := s1l_s4 a2 (da2D fn23Params a1 a2) (tau2D fn23Params a1 a2) (p3rD fn23Params a1 a2 a3) (h201D fn23Params a1 a2 a3) (h211Raw fn23Params a1 a2 a3) ha2 hda2 htau2 hp3r hh201 hh211
  have haP2 : Iv.mem ⟨(25381375404609 / 100000000000000 : ℚ), (25381714882031 / 100000000000000 : ℚ)⟩ (aP2Raw fn23Params a1 a2 a3) := haP2_
  have hp2r : Iv.mem ⟨(8730801693637 / 10000000000000 : ℚ), (17461848950483 / 20000000000000 : ℚ)⟩ (p2rD fn23Params a1 a2 a3) := hp2r_
  have hlam2 : Iv.mem ⟨(103229917226089 / 100000000000000 : ℚ), (20646265802361 / 20000000000000 : ℚ)⟩ (lam2Raw fn23Params a1 a2 a3) := hlam2_
  have ⟨hm00_, hm01_, hm10_, hm11_, hkud_, hkvd_, hzfac_⟩ := s1l_s5 a2 (da2D fn23Params a1 a2) (da3D fn23Params a2 a3) (tau2D fn23Params a1 a2) (ti2D fn23Params a1 a2) (lam3Raw fn23Params a1 a2 a3) (p3rD fn23Params a1 a2 a3) (p2rD fn23Params a1 a2 a3) ha2 hda2 hda3 htau2 hti2 hlam3 hp3r hp2r
  have hm00 : Iv.mem ⟨(48515042634971 / 50000000000000 : ℚ), (1516095474013 / 1562500000000 : ℚ)⟩ (m00D fn23Params a1 a2 a3) := hm00_
  have hm01 : Iv.mem ⟨(-10443873189459 / 12500000000000 : ℚ), (-41775484799763 / 50000000000000 : ℚ)⟩ (m01D fn23Params a1 a2 a3) := hm01_
  have hm10 : Iv.mem ⟨(46404525987 / 1562500000000 : ℚ), (1484957365029 / 50000000000000 : ℚ)⟩ (m10D fn23Params a1 a2 a3) := hm10_
  have hm11 : Iv.mem ⟨(-3758275152889 / 100000000000000 : ℚ), (-1878515710349 / 50000000000000 : ℚ)⟩ (m11D fn23Params a1 a2 a3) := hm11_
  have hkud : Iv.mem ⟨(-1150586303447 / 20000000000000 : ℚ), (-5752673233303 / 100000000000000 : ℚ)⟩ (kudD fn23Params a1 a2) := hkud_
  have hkvd : Iv.mem ⟨(-8314023253 / 5000000000000 : ℚ), (-41567962297 / 25000000000000 : ℚ)⟩ (kvdD fn23Params a1 a2) := hkvd_
  have hzfac : Iv.mem ⟨(46898414832353 / 50000000000000 : ℚ), (750375019079 / 800000000000 : ℚ)⟩ (zfacD fn23Params a1 a2) := hzfac_
  have ⟨hc00_, hc01_, hc10_, hc11_⟩ := s1l_s6 (da2D fn23Params a1 a2) (m00D fn23Params a1 a2 a3) (m01D fn23Params a1 a2 a3) (m10D fn23Params a1 a2 a3) (m11D fn23Params a1 a2 a3) (kudD fn23Params a1 a2) (kvdD fn23Params a1 a2) (zfacD fn23Params a1 a2) hda2 hm00 hm01 hm10 hm11 hkud hkvd hzfac
  have hc00 : Iv.mem ⟨(-606616532239 / 25000000000000 : ℚ), (-2426440469749 / 100000000000000 : ℚ)⟩ (c00D fn23Params a1 a2 a3) := hc00_
  have hc01 : Iv.mem ⟨(-41975145618383 / 50000000000000 : ℚ), (-20987496095513 / 25000000000000 : ℚ)⟩ (c01D fn23Params a1 a2 a3) := hc01_
  have hc10 : Iv.mem ⟨(-10682778207 / 10000000000000 : ℚ), (-106793009463 / 100000000000000 : ℚ)⟩ (c10D fn23Params a1 a2 a3) := hc10_
  have hc11 : Iv.mem ⟨(-3696001897483 / 100000000000000 : ℚ), (-461853051229 / 12500000000000 : ℚ)⟩ (c11D fn23Params a1 a2 a3) := hc11_
  have ⟨hq00_, hq01_, hq11_, hdetQ1_⟩ := s1l_s7 (ti1D fn23Params a1) (h200D fn23Params a1 a2 a3) (h201D fn23Params a1 a2 a3) (h211Raw fn23Params a1 a2 a3) (c00D fn23Params a1 a2 a3) (c01D fn23Params a1 a2 a3) (c10D fn23Params a1 a2 a3) (c11D fn23Params a1 a2 a3) hti1 hh200 hh201 hh211 hc00 hc01 hc10 hc11
  have hq00 : Iv.mem ⟨(36947158666243 / 100000000000000 : ℚ), (18473579985799 / 50000000000000 : ℚ)⟩ (q00D fn23Params a1 a2 a3) := hq00_
  have hq01 : Iv.mem ⟨(794762509667 / 100000000000000 : ℚ), (158960434497 / 20000000000000 : ℚ)⟩ (q01D fn23Params a1 a2 a3) := hq01_
  have hq11 : Iv.mem ⟨(56874298082511 / 25000000000000 : ℚ), (113749187153161 / 50000000000000 : ℚ)⟩ (q11D fn23Params a1 a2 a3) := hq11_
  have hdetQ1 : Iv.mem ⟨(16809486301299 / 20000000000000 : ℚ), (3361914872531 / 4000000000000 : ℚ)⟩ (detQ1Raw fn23Params a1 a2 a3) := hdetQ1_
  have ⟨hbq0_, hbq1_, hdenom1_, hh1_⟩ := s1l_s8 (da2D fn23Params a1 a2) (lam2Raw fn23Params a1 a2 a3) (q00D fn23Params a1 a2 a3) (q01D fn23Params a1 a2 a3) (q11D fn23Params a1 a2 a3) (detQ1Raw fn23Params a1 a2 a3) hda2 hlam2 hq00 hq01 hq11 hdetQ1
  have hbq0 : Iv.mem ⟨(1774982546699 / 25000000000000 : ℚ), (3550118872299 / 50000000000000 : ℚ)⟩ (bq0D fn23Params a1 a2 a3) := hbq0_
  have hbq1 : Iv.mem ⟨(11337826144679 / 25000000000000 : ℚ), (45352166376561 / 100000000000000 : ℚ)⟩ (bq1D fn23Params a1 a2 a3) := hbq1_
  have hdenom1 : Iv.mem ⟨(9405590904857 / 20000000000000 : ℚ), (47029497972701 / 100000000000000 : ℚ)⟩ (denom1Raw fn23Params a1 a2 a3) := hdenom1_
  have hh1 : Iv.mem ⟨(212632505790401 / 100000000000000 : ℚ), (53159871087079 / 25000000000000 : ℚ)⟩ (h1D fn23Params a1 a2 a3) := hh1_
  have ⟨hht0_, hht1_⟩ := s1l_s9 (h200D fn23Params a1 a2 a3) (h201D fn23Params a1 a2 a3) (h211Raw fn23Params a1 a2 a3) (c00D fn23Params a1 a2 a3) (c01D fn23Params a1 a2 a3) (c10D fn23Params a1 a2 a3) (c11D fn23Params a1 a2 a3) (bq0D fn23Params a1 a2 a3) (bq1D fn23Params a1 a2 a3) hh200 hh201 hh211 hc00 hc01 hc10 hc11 hbq0 hbq1
  have hht0 : Iv.mem ⟨(-14253972274957 / 100000000000000 : ℚ), (-178167216087 / 1250000000000 : ℚ)⟩ (ht0D fn23Params a1 a2 a3) := hht0_
  have hht1 : Iv.mem ⟨(-7593205956503 / 50000000000000 : ℚ), (-3796222492459 / 25000000000000 : ℚ)⟩ (ht1D fn23Params a1 a2 a3) := hht1_
  exact ⟨hda2, htau1, htau2, haE1, haP3, hlam3, hdetS2, hh211, haP2, hp2r, hlam2, hm00, hm01, hm10, hm11, hzfac, hdetQ1, hdenom1, hh1, hht0, hht1⟩

set_option maxHeartbeats 800000 in
private lemma s1l_s10 (a1 : ℝ) (da2 : ℝ) (tau1 : ℝ) (tau2 : ℝ) (zfac : ℝ) (lam2 : ℝ) (aE1 : ℝ) (h1 : ℝ) (m00 : ℝ) (m01 : ℝ) (m10 : ℝ) (m11 : ℝ) (ht0 : ℝ) (ht1 : ℝ)
    (hi_a1 : Iv.mem ⟨(14544839 / 50000000 : ℚ), (14544839 / 50000000 : ℚ)⟩ a1)
    (hi_da2 : Iv.mem ⟨(578068117013 / 20000000000000 : ℚ), (578072117013 / 20000000000000 : ℚ)⟩ da2)
    (hi_tau1 : Iv.mem ⟨(3365523415359 / 12500000000000 : ℚ), (13462093661437 / 50000000000000 : ℚ)⟩ tau1)
    (hi_tau2 : Iv.mem ⟨(3386408587103 / 12500000000000 : ℚ), (6772817752277 / 25000000000000 : ℚ)⟩ tau2)
    (hi_zfac : Iv.mem ⟨(46898414832353 / 50000000000000 : ℚ), (750375019079 / 800000000000 : ℚ)⟩ zfac)
    (hi_lam2 : Iv.mem ⟨(103229917226089 / 100000000000000 : ℚ), (20646265802361 / 20000000000000 : ℚ)⟩ lam2)
    (hi_aE1 : Iv.mem ⟨(3385314858983 / 12500000000000 : ℚ), (27082518871867 / 100000000000000 : ℚ)⟩ aE1)
    (hi_h1 : Iv.mem ⟨(212632505790401 / 100000000000000 : ℚ), (53159871087079 / 25000000000000 : ℚ)⟩ h1)
    (hi_m00 : Iv.mem ⟨(48515042634971 / 50000000000000 : ℚ), (1516095474013 / 1562500000000 : ℚ)⟩ m00)
    (hi_m01 : Iv.mem ⟨(-10443873189459 / 12500000000000 : ℚ), (-41775484799763 / 50000000000000 : ℚ)⟩ m01)
    (hi_m10 : Iv.mem ⟨(46404525987 / 1562500000000 : ℚ), (1484957365029 / 50000000000000 : ℚ)⟩ m10)
    (hi_m11 : Iv.mem ⟨(-3758275152889 / 100000000000000 : ℚ), (-1878515710349 / 50000000000000 : ℚ)⟩ m11)
    (hi_ht0 : Iv.mem ⟨(-14253972274957 / 100000000000000 : ℚ), (-178167216087 / 1250000000000 : ℚ)⟩ ht0)
    (hi_ht1 : Iv.mem ⟨(-7593205956503 / 50000000000000 : ℚ), (-3796222492459 / 25000000000000 : ℚ)⟩ ht1) :
    Iv.mem ⟨(-2134642191 / 100000000000000 : ℚ), (-701623 / 25000000000000 : ℚ)⟩ (a1 - (((3 : ℝ) * aE1) * (h1 * ((lam2 * da2) - ((((m00 * (tau1 * (tau2⁻¹))) + (m01 * (zfac * da2))) * ht0) + (((m10 * (tau1 * (tau2⁻¹))) + (m11 * (zfac * da2))) * ht1)))))) := by
  have h_c1 : Iv.mem ⟨(3 : ℚ), (3 : ℚ)⟩ (3 : ℝ) := Iv.mem_pt_r (3 : ℚ) (3 : ℝ) (by push_cast; norm_num)
  have h_i1 : Iv.mem ⟨(369122585523507 / 100000000000000 : ℚ), (92280654257181 / 25000000000000 : ℚ)⟩ (tau2⁻¹) := Iv.mem_inv_pos_b hi_tau2 (by norm_num) (by norm_num) (by norm_num)
  have h_m2 : Iv.mem ⟨(99383256377377 / 100000000000000 : ℚ), (99383264859909 / 100000000000000 : ℚ)⟩ (tau1 * (tau2⁻¹)) := Iv.mem_mul_pp hi_tau1 h_i1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m3 : Iv.mem ⟨(2711047835303 / 100000000000000 : ℚ), (542213594791 / 20000000000000 : ℚ)⟩ (zfac * da2) := Iv.mem_mul_pp hi_zfac hi_da2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m4 : Iv.mem ⟨(96431658407013 / 100000000000000 : ℚ), (24107922887479 / 25000000000000 : ℚ)⟩ (m00 * (tau1 * (tau2⁻¹))) := Iv.mem_mul_pp hi_m00 h_m2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m5 : Iv.mem ⟨(-1769628133 / 78125000000 : ℚ), (-1132553376351 / 50000000000000 : ℚ)⟩ (m01 * (zfac * da2)) := Iv.mem_mul_np hi_m01 h_m3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a6 : Iv.mem ⟨(94166534396773 / 100000000000000 : ℚ), (47083292398607 / 50000000000000 : ℚ)⟩ ((m00 * (tau1 * (tau2⁻¹))) + (m01 * (zfac * da2))) := Iv.mem_add_b h_m4 h_m5 (by norm_num) (by norm_num)
  have h_m7 : Iv.mem ⟨(2951573058071 / 100000000000000 : ℚ), (2951598222287 / 100000000000000 : ℚ)⟩ (m10 * (tau1 * (tau2⁻¹))) := Iv.mem_mul_pp hi_m10 h_m2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m8 : Iv.mem ⟨(-25472348511 / 25000000000000 : ℚ), (-50927459501 / 50000000000000 : ℚ)⟩ (m11 * (zfac * da2)) := Iv.mem_mul_np hi_m11 h_m3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a9 : Iv.mem ⟨(2849683664027 / 100000000000000 : ℚ), (569948660657 / 20000000000000 : ℚ)⟩ ((m10 * (tau1 * (tau2⁻¹))) + (m11 * (zfac * da2))) := Iv.mem_add_b h_m7 h_m8 (by norm_num) (by norm_num)
  have h_m10 : Iv.mem ⟨(1491848096757 / 50000000000000 : ℚ), (745939411299 / 25000000000000 : ℚ)⟩ (lam2 * da2) := Iv.mem_mul_pp hi_lam2 hi_da2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m11 : Iv.mem ⟨(-13422478889269 / 100000000000000 : ℚ), (-13421911425627 / 100000000000000 : ℚ)⟩ (((m00 * (tau1 * (tau2⁻¹))) + (m01 * (zfac * da2))) * ht0) := Iv.mem_mul_pn h_a6 hi_ht0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m12 : Iv.mem ⟨(-432773756501 / 100000000000000 : ℚ), (-43272132887 / 10000000000000 : ℚ)⟩ (((m10 * (tau1 * (tau2⁻¹))) + (m11 * (zfac * da2))) * ht1) := Iv.mem_mul_pn h_a9 hi_ht1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a13 : Iv.mem ⟨(-1385525264577 / 10000000000000 : ℚ), (-13854632754497 / 100000000000000 : ℚ)⟩ ((((m00 * (tau1 * (tau2⁻¹))) + (m01 * (zfac * da2))) * ht0) + (((m10 * (tau1 * (tau2⁻¹))) + (m11 * (zfac * da2))) * ht1)) := Iv.mem_add_b h_m11 h_m12 (by norm_num) (by norm_num)
  have h_s14 : Iv.mem ⟨(16838328948011 / 100000000000000 : ℚ), (8419505145483 / 50000000000000 : ℚ)⟩ ((lam2 * da2) - ((((m00 * (tau1 * (tau2⁻¹))) + (m01 * (zfac * da2))) * ht0) + (((m10 * (tau1 * (tau2⁻¹))) + (m11 * (zfac * da2))) * ht1))) := Iv.mem_sub_b h_m10 h_a13 (by norm_num) (by norm_num)
  have h_m15 : Iv.mem ⟨(17901880387693 / 50000000000000 : ℚ), (3580638465207 / 10000000000000 : ℚ)⟩ (h1 * ((lam2 * da2) - ((((m00 * (tau1 * (tau2⁻¹))) + (m01 * (zfac * da2))) * ht0) + (((m10 * (tau1 * (tau2⁻¹))) + (m11 * (zfac * da2))) * ht1)))) := Iv.mem_mul_pp hi_h1 h_s14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m16 : Iv.mem ⟨(10155944576949 / 12500000000000 : ℚ), (81247556615601 / 100000000000000 : ℚ)⟩ ((3 : ℝ) * aE1) := Iv.mem_mul_pp h_c1 hi_aE1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m17 : Iv.mem ⟨(7272420201623 / 25000000000000 : ℚ), (29091812642191 / 100000000000000 : ℚ)⟩ (((3 : ℝ) * aE1) * (h1 * ((lam2 * da2) - ((((m00 * (tau1 * (tau2⁻¹))) + (m01 * (zfac * da2))) * ht0) + (((m10 * (tau1 * (tau2⁻¹))) + (m11 * (zfac * da2))) * ht1))))) := Iv.mem_mul_pp h_m16 h_m15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s18 : Iv.mem ⟨(-2134642191 / 100000000000000 : ℚ), (-701623 / 25000000000000 : ℚ)⟩ (a1 - (((3 : ℝ) * aE1) * (h1 * ((lam2 * da2) - ((((m00 * (tau1 * (tau2⁻¹))) + (m01 * (zfac * da2))) * ht0) + (((m10 * (tau1 * (tau2⁻¹))) + (m11 * (zfac * da2))) * ht1)))))) := Iv.mem_sub_b hi_a1 h_m17 (by norm_num) (by norm_num)
  exact h_s18

set_option maxHeartbeats 800000 in
private lemma s1_left_r1_neg (a2 a3 : ℝ)
    (ha2 : Iv.mem ⟨(5814210157013 / 20000000000000 : ℚ), (5814214157013 / 20000000000000 : ℚ)⟩ a2)
    (ha3 : Iv.mem ⟨(7230703080377 / 25000000000000 : ℚ), (7230703580377 / 25000000000000 : ℚ)⟩ a3) :
    r1Raw fn23Params (14544839 / 50000000 : ℚ) a2 a3 < 0 := by
  have ha1 : Iv.mem ⟨(14544839 / 50000000 : ℚ), (14544839 / 50000000 : ℚ)⟩ ((14544839 / 50000000 : ℚ) : ℝ) := Iv.mem_pt _
  have ⟨hda2, htau1, htau2, haE1, _, _, _, _, _, _, hlam2, hm00, hm01, hm10, hm11, hzfac, _, _, hh1, hht0, hht1⟩ :=
    s1l_chain _ a2 a3 ha1 ha2 ha3
  have hr1 := s1l_s10 ((14544839 / 50000000 : ℚ) : ℝ) (da2D fn23Params ((14544839 / 50000000 : ℚ) : ℝ) a2) (tau1D fn23Params ((14544839 / 50000000 : ℚ) : ℝ)) (tau2D fn23Params ((14544839 / 50000000 : ℚ) : ℝ) a2) (zfacD fn23Params ((14544839 / 50000000 : ℚ) : ℝ) a2) (lam2Raw fn23Params ((14544839 / 50000000 : ℚ) : ℝ) a2 a3) (aE1Raw fn23Params ((14544839 / 50000000 : ℚ) : ℝ)) (h1D fn23Params ((14544839 / 50000000 : ℚ) : ℝ) a2 a3) (m00D fn23Params ((14544839 / 50000000 : ℚ) : ℝ) a2 a3) (m01D fn23Params ((14544839 / 50000000 : ℚ) : ℝ) a2 a3) (m10D fn23Params ((14544839 / 50000000 : ℚ) : ℝ) a2 a3) (m11D fn23Params ((14544839 / 50000000 : ℚ) : ℝ) a2 a3) (ht0D fn23Params ((14544839 / 50000000 : ℚ) : ℝ) a2 a3) (ht1D fn23Params ((14544839 / 50000000 : ℚ) : ℝ) a2 a3) ha1 hda2 htau1 htau2 hzfac hlam2 haE1 hh1 hm00 hm01 hm10 hm11 hht0 hht1
  unfold r1Raw w0D qb00D qb10D g00D g10D
  rw [show fn23Params.γ = (3 : ℝ) by rfl]
  exact lt_of_le_of_lt hr1.2 (by norm_num)

set_option maxHeartbeats 800000 in
private lemma s1r_s1 (a1 : ℝ) (a2 : ℝ) (a3 : ℝ)
    (hi_a1 : Iv.mem ⟨(14545839 / 50000000 : ℚ), (14545839 / 50000000 : ℚ)⟩ a1)
    (hi_a2 : Iv.mem ⟨(29070999165047 / 100000000000000 : ℚ), (29071019165047 / 100000000000000 : ℚ)⟩ a2)
    (hi_a3 : Iv.mem ⟨(28922753433383 / 100000000000000 : ℚ), (28922755433383 / 100000000000000 : ℚ)⟩ a3) :
    Iv.mem ⟨(2888488965047 / 100000000000000 : ℚ), (2888508965047 / 100000000000000 : ℚ)⟩ (a2 - ((9 / 10 : ℝ) * a1)) ∧
    Iv.mem ⟨(68970904621 / 2500000000000 : ℚ), (2758856184841 / 100000000000000 : ℚ)⟩ (a3 - ((9 / 10 : ℝ) * a2)) ∧
    Iv.mem ⟨(3365814322139 / 12500000000000 : ℚ), (13463257288557 / 50000000000000 : ℚ)⟩ ((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) ∧
    Iv.mem ⟨(13546690973567 / 50000000000000 : ℚ), (13546692128969 / 50000000000000 : ℚ)⟩ (((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) ∧
    Iv.mem ⟨(6811401372257 / 25000000000000 : ℚ), (212856328179 / 781250000000 : ℚ)⟩ ((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * a2)) ^ 2))) ∧
    Iv.mem ⟨(4615814322139 / 12500000000000 : ℚ), (18463257288557 / 50000000000000 : ℚ)⟩ (((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + (1 / 10 : ℝ)) ∧
    Iv.mem ⟨(18546690973567 / 50000000000000 : ℚ), (18546692128969 / 50000000000000 : ℚ)⟩ ((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + (1 / 10 : ℝ)) ∧
    Iv.mem ⟨(9311401372257 / 25000000000000 : ℚ), (290981328179 / 781250000000 : ℚ)⟩ (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ)) ∧
    Iv.mem ⟨(1862280274451 / 50000000000000 : ℚ), (931140250173 / 25000000000000 : ℚ)⟩ ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) := by
  have h_c1 : Iv.mem ⟨(1 / 10 : ℚ), (1 / 10 : ℚ)⟩ (1 / 10 : ℝ) := Iv.mem_pt_r (1 / 10 : ℚ) (1 / 10 : ℝ) (by push_cast; norm_num)
  have h_c2 : Iv.mem ⟨(2 : ℚ), (2 : ℚ)⟩ (2 : ℝ) := Iv.mem_pt_r (2 : ℚ) (2 : ℝ) (by push_cast; norm_num)
  have h_c3 : Iv.mem ⟨(10 : ℚ), (10 : ℚ)⟩ (10 : ℝ) := Iv.mem_pt_r (10 : ℚ) (10 : ℝ) (by push_cast; norm_num)
  have h_c4 : Iv.mem ⟨(9 / 10 : ℚ), (9 / 10 : ℚ)⟩ (9 / 10 : ℝ) := Iv.mem_pt_r (9 / 10 : ℚ) (9 / 10 : ℝ) (by push_cast; norm_num)
  have h_m1 : Iv.mem ⟨(130912551 / 500000000 : ℚ), (130912551 / 500000000 : ℚ)⟩ ((9 / 10 : ℝ) * a1) := Iv.mem_mul_pp h_c4 hi_a1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s2 : Iv.mem ⟨(2888488965047 / 100000000000000 : ℚ), (2888508965047 / 100000000000000 : ℚ)⟩ (a2 - ((9 / 10 : ℝ) * a1)) := Iv.mem_sub_b hi_a2 h_m1 (by norm_num) (by norm_num)
  have h_m3 : Iv.mem ⟨(13081949624271 / 50000000000000 : ℚ), (26163917248543 / 100000000000000 : ℚ)⟩ ((9 / 10 : ℝ) * a2) := Iv.mem_mul_pp h_c4 hi_a2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s4 : Iv.mem ⟨(68970904621 / 2500000000000 : ℚ), (2758856184841 / 100000000000000 : ℚ)⟩ (a3 - ((9 / 10 : ℝ) * a2)) := Iv.mem_sub_b hi_a3 h_m3 (by norm_num) (by norm_num)
  have h_q5 : Iv.mem ⟨(2115814322139 / 25000000000000 : ℚ), (8463257288557 / 100000000000000 : ℚ)⟩ (a1 ^ 2) := Iv.mem_sq_nn hi_a1 (by norm_num) (by norm_num) (by norm_num)
  have h_m6 : Iv.mem ⟨(2115814322139 / 12500000000000 : ℚ), (8463257288557 / 50000000000000 : ℚ)⟩ ((2 : ℝ) * (a1 ^ 2)) := Iv.mem_mul_pp h_c2 h_q5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a7 : Iv.mem ⟨(3365814322139 / 12500000000000 : ℚ), (13463257288557 / 50000000000000 : ℚ)⟩ ((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) := Iv.mem_add_b h_c1 h_m6 (by norm_num) (by norm_num)
  have h_q8 : Iv.mem ⟨(83433685011 / 100000000000000 : ℚ), (20858710103 / 25000000000000 : ℚ)⟩ ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2) := Iv.mem_sq_nn h_s2 (by norm_num) (by norm_num) (by norm_num)
  have h_m9 : Iv.mem ⟨(83433685011 / 50000000000000 : ℚ), (20858710103 / 12500000000000 : ℚ)⟩ ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2)) := Iv.mem_mul_pp h_c2 h_q8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a10 : Iv.mem ⟨(13546690973567 / 50000000000000 : ℚ), (13546692128969 / 50000000000000 : ℚ)⟩ (((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) := Iv.mem_add_b h_a7 h_m9 (by norm_num) (by norm_num)
  have h_q11 : Iv.mem ⟨(76111770947 / 100000000000000 : ℚ), (76112874487 / 100000000000000 : ℚ)⟩ ((a3 - ((9 / 10 : ℝ) * a2)) ^ 2) := Iv.mem_sq_nn h_s4 (by norm_num) (by norm_num) (by norm_num)
  have h_m12 : Iv.mem ⟨(76111770947 / 50000000000000 : ℚ), (76112874487 / 50000000000000 : ℚ)⟩ ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * a2)) ^ 2)) := Iv.mem_mul_pp h_c2 h_q11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a13 : Iv.mem ⟨(6811401372257 / 25000000000000 : ℚ), (212856328179 / 781250000000 : ℚ)⟩ ((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * a2)) ^ 2))) := Iv.mem_add_b h_a10 h_m12 (by norm_num) (by norm_num)
  have h_a14 : Iv.mem ⟨(4615814322139 / 12500000000000 : ℚ), (18463257288557 / 50000000000000 : ℚ)⟩ (((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + (1 / 10 : ℝ)) := Iv.mem_add_b h_a7 h_c1 (by norm_num) (by norm_num)
  have h_a15 : Iv.mem ⟨(18546690973567 / 50000000000000 : ℚ), (18546692128969 / 50000000000000 : ℚ)⟩ ((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + (1 / 10 : ℝ)) := Iv.mem_add_b h_a10 h_c1 (by norm_num) (by norm_num)
  have h_a16 : Iv.mem ⟨(9311401372257 / 25000000000000 : ℚ), (290981328179 / 781250000000 : ℚ)⟩ (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ)) := Iv.mem_add_b h_a13 h_c1 (by norm_num) (by norm_num)
  have h_i17 : Iv.mem ⟨(1 / 10 : ℚ), (1 / 10 : ℚ)⟩ ((10 : ℝ)⁻¹) := Iv.mem_inv_pos_b h_c3 (by norm_num) (by norm_num) (by norm_num)
  have h_m18 : Iv.mem ⟨(1862280274451 / 50000000000000 : ℚ), (931140250173 / 25000000000000 : ℚ)⟩ ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) := Iv.mem_mul_pp h_a16 h_i17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h_s2, h_s4, h_a7, h_a10, h_a13, h_a14, h_a15, h_a16, h_m18⟩

set_option maxHeartbeats 800000 in
private lemma s1r_s2 (a3 : ℝ) (da3 : ℝ) (tau3 : ℝ) (ti1 : ℝ) (ti3 : ℝ) (kap : ℝ)
    (hi_a3 : Iv.mem ⟨(28922753433383 / 100000000000000 : ℚ), (28922755433383 / 100000000000000 : ℚ)⟩ a3)
    (hi_da3 : Iv.mem ⟨(68970904621 / 2500000000000 : ℚ), (2758856184841 / 100000000000000 : ℚ)⟩ da3)
    (hi_tau3 : Iv.mem ⟨(6811401372257 / 25000000000000 : ℚ), (212856328179 / 781250000000 : ℚ)⟩ tau3)
    (hi_ti1 : Iv.mem ⟨(4615814322139 / 12500000000000 : ℚ), (18463257288557 / 50000000000000 : ℚ)⟩ ti1)
    (hi_ti3 : Iv.mem ⟨(9311401372257 / 25000000000000 : ℚ), (290981328179 / 781250000000 : ℚ)⟩ ti3)
    (hi_kap : Iv.mem ⟨(1862280274451 / 50000000000000 : ℚ), (931140250173 / 25000000000000 : ℚ)⟩ kap) :
    Iv.mem ⟨(13540406012483 / 50000000000000 : ℚ), (3385101503121 / 12500000000000 : ℚ)⟩ ((1 / 10 : ℝ) * (ti1⁻¹)) ∧
    Iv.mem ⟨(26848801773267 / 100000000000000 : ℚ), (13424402515011 / 50000000000000 : ℚ)⟩ ((1 / 10 : ℝ) * (ti3⁻¹)) ∧
    Iv.mem ⟨(92829335832497 / 100000000000000 : ℚ), (92829353511803 / 100000000000000 : ℚ)⟩ (((1 / 10 : ℝ) * (ti3⁻¹)) * (a3⁻¹)) ∧
    Iv.mem ⟨(26910906085821 / 25000000000000 : ℚ), (10764375253389 / 10000000000000 : ℚ)⟩ ((((1 / 10 : ℝ) * (ti3⁻¹)) * (a3⁻¹)) + (((((1 : ℝ) - ((1 / 10 : ℝ) * (ti3⁻¹))) * da3) * (2 : ℝ)) * (tau3⁻¹))) ∧
    Iv.mem ⟨(34811002064959 / 12500000000000 : ℚ), (278488051513213 / 100000000000000 : ℚ)⟩ (((1 : ℝ) + kap) * (ti3⁻¹)) ∧
    Iv.mem ⟨(-92829463363553 / 100000000000000 : ℚ), (-92829225980751 / 100000000000000 : ℚ)⟩ ((((2 : ℝ) * da3) * (ti3⁻¹)) - ((((1 / 10 : ℝ) * (ti3⁻¹)) * (a3⁻¹)) + (((((1 : ℝ) - ((1 / 10 : ℝ) * (ti3⁻¹))) * da3) * (2 : ℝ)) * (tau3⁻¹)))) ∧
    Iv.mem ⟨(-2561031391361 / 100000000000000 : ℚ), (-2561006276463 / 100000000000000 : ℚ)⟩ (((((2 : ℝ) * da3) * (ti3⁻¹)) - ((((1 / 10 : ℝ) * (ti3⁻¹)) * (a3⁻¹)) + (((((1 : ℝ) - ((1 / 10 : ℝ) * (ti3⁻¹))) * da3) * (2 : ℝ)) * (tau3⁻¹)))) * da3) := by
  have h_c1 : Iv.mem ⟨(1 / 10 : ℚ), (1 / 10 : ℚ)⟩ (1 / 10 : ℝ) := Iv.mem_pt_r (1 / 10 : ℚ) (1 / 10 : ℝ) (by push_cast; norm_num)
  have h_c2 : Iv.mem ⟨(2 : ℚ), (2 : ℚ)⟩ (2 : ℝ) := Iv.mem_pt_r (2 : ℚ) (2 : ℝ) (by push_cast; norm_num)
  have h_c3 : Iv.mem ⟨(1 : ℚ), (1 : ℚ)⟩ (1 : ℝ) := Iv.mem_pt_r (1 : ℚ) (1 : ℝ) (by push_cast; norm_num)
  have h_i1 : Iv.mem ⟨(135404060124831 / 50000000000000 : ℚ), (135404060124839 / 50000000000000 : ℚ)⟩ (ti1⁻¹) := Iv.mem_inv_pos_b hi_ti1 (by norm_num) (by norm_num) (by norm_num)
  have h_m2 : Iv.mem ⟨(13540406012483 / 50000000000000 : ℚ), (3385101503121 / 12500000000000 : ℚ)⟩ ((1 / 10 : ℝ) * (ti1⁻¹)) := Iv.mem_mul_pp h_c1 h_i1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i3 : Iv.mem ⟨(4195125277073 / 1562500000000 : ℚ), (67122012575053 / 25000000000000 : ℚ)⟩ (ti3⁻¹) := Iv.mem_inv_pos_b hi_ti3 (by norm_num) (by norm_num) (by norm_num)
  have h_m4 : Iv.mem ⟨(26848801773267 / 100000000000000 : ℚ), (13424402515011 / 50000000000000 : ℚ)⟩ ((1 / 10 : ℝ) * (ti3⁻¹)) := Iv.mem_mul_pp h_c1 h_i3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i5 : Iv.mem ⟨(345748523961789 / 100000000000000 : ℚ), (1728742739351 / 500000000000 : ℚ)⟩ (a3⁻¹) := Iv.mem_inv_pos_b hi_a3 (by norm_num) (by norm_num) (by norm_num)
  have h_m6 : Iv.mem ⟨(92829335832497 / 100000000000000 : ℚ), (92829353511803 / 100000000000000 : ℚ)⟩ (((1 / 10 : ℝ) * (ti3⁻¹)) * (a3⁻¹)) := Iv.mem_mul_pp h_m4 h_i5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s7 : Iv.mem ⟨(36575597484989 / 50000000000000 : ℚ), (73151198226733 / 100000000000000 : ℚ)⟩ ((1 : ℝ) - ((1 / 10 : ℝ) * (ti3⁻¹))) := Iv.mem_sub_b h_c3 h_m4 (by norm_num) (by norm_num)
  have h_m8 : Iv.mem ⟨(1009060818237 / 50000000000000 : ℚ), (504534089141 / 25000000000000 : ℚ)⟩ (((1 : ℝ) - ((1 / 10 : ℝ) * (ti3⁻¹))) * da3) := Iv.mem_mul_pp h_s7 hi_da3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m9 : Iv.mem ⟨(1009060818237 / 25000000000000 : ℚ), (504534089141 / 12500000000000 : ℚ)⟩ ((((1 : ℝ) - ((1 / 10 : ℝ) * (ti3⁻¹))) * da3) * (2 : ℝ)) := Iv.mem_mul_pp h_m8 h_c2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i10 : Iv.mem ⟨(36703160609959 / 10000000000000 : ℚ), (367031666961011 / 100000000000000 : ℚ)⟩ (tau3⁻¹) := Iv.mem_inv_pos_b hi_tau3 (by norm_num) (by norm_num) (by norm_num)
  have h_m11 : Iv.mem ⟨(14814288510787 / 100000000000000 : ℚ), (14814399022087 / 100000000000000 : ℚ)⟩ (((((1 : ℝ) - ((1 / 10 : ℝ) * (ti3⁻¹))) * da3) * (2 : ℝ)) * (tau3⁻¹)) := Iv.mem_mul_pp h_m9 h_i10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a12 : Iv.mem ⟨(26910906085821 / 25000000000000 : ℚ), (10764375253389 / 10000000000000 : ℚ)⟩ ((((1 / 10 : ℝ) * (ti3⁻¹)) * (a3⁻¹)) + (((((1 : ℝ) - ((1 / 10 : ℝ) * (ti3⁻¹))) * da3) * (2 : ℝ)) * (tau3⁻¹))) := Iv.mem_add_b h_m6 h_m11 (by norm_num) (by norm_num)
  have h_a13 : Iv.mem ⟨(51862280274451 / 50000000000000 : ℚ), (25931140250173 / 25000000000000 : ℚ)⟩ ((1 : ℝ) + kap) := Iv.mem_add_b h_c3 hi_kap (by norm_num) (by norm_num)
  have h_i14 : Iv.mem ⟨(4195125277073 / 1562500000000 : ℚ), (67122012575053 / 25000000000000 : ℚ)⟩ (ti3⁻¹) := Iv.mem_inv_pos_b hi_ti3 (by norm_num) (by norm_num) (by norm_num)
  have h_m15 : Iv.mem ⟨(34811002064959 / 12500000000000 : ℚ), (278488051513213 / 100000000000000 : ℚ)⟩ (((1 : ℝ) + kap) * (ti3⁻¹)) := Iv.mem_mul_pp h_a13 h_i14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m16 : Iv.mem ⟨(68970904621 / 1250000000000 : ℚ), (2758856184841 / 50000000000000 : ℚ)⟩ ((2 : ℝ) * da3) := Iv.mem_mul_pp h_c2 hi_da3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i17 : Iv.mem ⟨(4195125277073 / 1562500000000 : ℚ), (67122012575053 / 25000000000000 : ℚ)⟩ (ti3⁻¹) := Iv.mem_inv_pos_b hi_ti3 (by norm_num) (by norm_num) (by norm_num)
  have h_m18 : Iv.mem ⟨(14814289170337 / 100000000000000 : ℚ), (14814398362533 / 100000000000000 : ℚ)⟩ (((2 : ℝ) * da3) * (ti3⁻¹)) := Iv.mem_mul_pp h_m16 h_i17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s19 : Iv.mem ⟨(-92829463363553 / 100000000000000 : ℚ), (-92829225980751 / 100000000000000 : ℚ)⟩ ((((2 : ℝ) * da3) * (ti3⁻¹)) - ((((1 / 10 : ℝ) * (ti3⁻¹)) * (a3⁻¹)) + (((((1 : ℝ) - ((1 / 10 : ℝ) * (ti3⁻¹))) * da3) * (2 : ℝ)) * (tau3⁻¹)))) := Iv.mem_sub_b h_m18 h_a12 (by norm_num) (by norm_num)
  have h_m20 : Iv.mem ⟨(-2561031391361 / 100000000000000 : ℚ), (-2561006276463 / 100000000000000 : ℚ)⟩ (((((2 : ℝ) * da3) * (ti3⁻¹)) - ((((1 / 10 : ℝ) * (ti3⁻¹)) * (a3⁻¹)) + (((((1 : ℝ) - ((1 / 10 : ℝ) * (ti3⁻¹))) * da3) * (2 : ℝ)) * (tau3⁻¹)))) * da3) := Iv.mem_mul_np h_s19 hi_da3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h_m2, h_m4, h_m6, h_a12, h_m15, h_s19, h_m20⟩

set_option maxHeartbeats 800000 in
private lemma s1r_s3 (da3 : ℝ) (ti2 : ℝ) (lam3 : ℝ) (V3 : ℝ) (cu : ℝ) (cv : ℝ)
    (hi_da3 : Iv.mem ⟨(68970904621 / 2500000000000 : ℚ), (2758856184841 / 100000000000000 : ℚ)⟩ da3)
    (hi_ti2 : Iv.mem ⟨(18546690973567 / 50000000000000 : ℚ), (18546692128969 / 50000000000000 : ℚ)⟩ ti2)
    (hi_lam3 : Iv.mem ⟨(26910906085821 / 25000000000000 : ℚ), (10764375253389 / 10000000000000 : ℚ)⟩ lam3)
    (hi_V3 : Iv.mem ⟨(34811002064959 / 12500000000000 : ℚ), (278488051513213 / 100000000000000 : ℚ)⟩ V3)
    (hi_cu : Iv.mem ⟨(-92829463363553 / 100000000000000 : ℚ), (-92829225980751 / 100000000000000 : ℚ)⟩ cu)
    (hi_cv : Iv.mem ⟨(-2561031391361 / 100000000000000 : ℚ), (-2561006276463 / 100000000000000 : ℚ)⟩ cv) :
    Iv.mem ⟨(10125378136891 / 6250000000000 : ℚ), (6480273974513 / 4000000000000 : ℚ)⟩ (((V3 + (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹)))) * ((lam3 ^ 2) * (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹)))) - ((lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹)))) ^ 2)) ∧
    Iv.mem ⟨(2244253322279 / 6250000000000 : ℚ), (35908317951961 / 100000000000000 : ℚ)⟩ (((lam3 ^ 2) * (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹))) * ((((V3 + (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹)))) * ((lam3 ^ 2) * (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹)))) - ((lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹)))) ^ 2))⁻¹)) ∧
    Iv.mem ⟨(30966225833869 / 100000000000000 : ℚ), (6193299299407 / 20000000000000 : ℚ)⟩ ((-(lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹))))) * ((((V3 + (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹)))) * ((lam3 ^ 2) * (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹)))) - ((lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹)))) ^ 2))⁻¹)) ∧
    Iv.mem ⟨(49650857524787 / 25000000000000 : ℚ), (198604569573627 / 100000000000000 : ℚ)⟩ ((V3 + (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹)))) * ((((V3 + (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹)))) * ((lam3 ^ 2) * (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹)))) - ((lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹)))) ^ 2))⁻¹)) := by
  have h_c1 : Iv.mem ⟨(2 : ℚ), (2 : ℚ)⟩ (2 : ℝ) := Iv.mem_pt_r (2 : ℚ) (2 : ℝ) (by push_cast; norm_num)
  have h_q1 : Iv.mem ⟨(1639688287 / 2500000000000 : ℚ), (16397204469 / 25000000000000 : ℚ)⟩ (cv ^ 2) := Iv.mem_sq_np hi_cv (by norm_num) (by norm_num) (by norm_num)
  have h_i2 : Iv.mem ⟨(269589852747393 / 100000000000000 : ℚ), (2106170855797 / 781250000000 : ℚ)⟩ (ti2⁻¹) := Iv.mem_inv_pos_b hi_ti2 (by norm_num) (by norm_num) (by norm_num)
  have h_m3 : Iv.mem ⟨(176817329537 / 100000000000000 : ℚ), (176820808547 / 100000000000000 : ℚ)⟩ ((cv ^ 2) * (ti2⁻¹)) := Iv.mem_mul_pp h_q1 h_i2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_q4 : Iv.mem ⟨(86172651961853 / 100000000000000 : ℚ), (86173092683653 / 100000000000000 : ℚ)⟩ (cu ^ 2) := Iv.mem_sq_np hi_cu (by norm_num) (by norm_num) (by norm_num)
  have h_i5 : Iv.mem ⟨(1 / 2 : ℚ), (1 / 2 : ℚ)⟩ ((2 : ℝ)⁻¹) := Iv.mem_inv_pos_b h_c1 (by norm_num) (by norm_num) (by norm_num)
  have h_m6 : Iv.mem ⟨(21543162990463 / 50000000000000 : ℚ), (43086546341827 / 100000000000000 : ℚ)⟩ ((cu ^ 2) * ((2 : ℝ)⁻¹)) := Iv.mem_mul_pp h_q4 h_i5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a7 : Iv.mem ⟨(43263143310463 / 100000000000000 : ℚ), (21631683575187 / 50000000000000 : ℚ)⟩ (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹))) := Iv.mem_add_b h_m3 h_m6 (by norm_num) (by norm_num)
  have h_q8 : Iv.mem ⟨(5793574930879 / 5000000000000 : ℚ), (57935887297887 / 50000000000000 : ℚ)⟩ (lam3 ^ 2) := Iv.mem_sq_nn hi_lam3 (by norm_num) (by norm_num) (by norm_num)
  have h_q9 : Iv.mem ⟨(76111770947 / 100000000000000 : ℚ), (76112874487 / 100000000000000 : ℚ)⟩ (da3 ^ 2) := Iv.mem_sq_nn hi_da3 (by norm_num) (by norm_num) (by norm_num)
  have h_i10 : Iv.mem ⟨(269589852747393 / 100000000000000 : ℚ), (2106170855797 / 781250000000 : ℚ)⟩ (ti2⁻¹) := Iv.mem_inv_pos_b hi_ti2 (by norm_num) (by norm_num) (by norm_num)
  have h_m11 : Iv.mem ⟨(205189611219 / 100000000000000 : ℚ), (41038519807 / 20000000000000 : ℚ)⟩ ((da3 ^ 2) * (ti2⁻¹)) := Iv.mem_mul_pp h_q9 h_i10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i12 : Iv.mem ⟨(1 / 2 : ℚ), (1 / 2 : ℚ)⟩ ((2 : ℝ)⁻¹) := Iv.mem_inv_pos_b h_c1 (by norm_num) (by norm_num) (by norm_num)
  have h_a13 : Iv.mem ⟨(50205189611219 / 100000000000000 : ℚ), (10041038519807 / 20000000000000 : ℚ)⟩ (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹)) := Iv.mem_add_b h_m11 h_i12 (by norm_num) (by norm_num)
  have h_m14 : Iv.mem ⟨(58173505586317 / 100000000000000 : ℚ), (58173647603729 / 100000000000000 : ℚ)⟩ ((lam3 ^ 2) * (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹))) := Iv.mem_mul_pp h_q8 h_a13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m15 : Iv.mem ⟨(-70655172937 / 100000000000000 : ℚ), (-70653967851 / 100000000000000 : ℚ)⟩ (da3 * cv) := Iv.mem_mul_pn hi_da3 hi_cv (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i16 : Iv.mem ⟨(269589852747393 / 100000000000000 : ℚ), (2106170855797 / 781250000000 : ℚ)⟩ (ti2⁻¹) := Iv.mem_inv_pos_b hi_ti2 (by norm_num) (by norm_num) (by norm_num)
  have h_m17 : Iv.mem ⟨(-95239594273 / 50000000000000 : ℚ), (-190475927889 / 100000000000000 : ℚ)⟩ ((da3 * cv) * (ti2⁻¹)) := Iv.mem_mul_np h_m15 h_i16 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i18 : Iv.mem ⟨(1 / 2 : ℚ), (1 / 2 : ℚ)⟩ ((2 : ℝ)⁻¹) := Iv.mem_inv_pos_b h_c1 (by norm_num) (by norm_num) (by norm_num)
  have h_m19 : Iv.mem ⟨(-46414731681777 / 100000000000000 : ℚ), (-371316903923 / 800000000000 : ℚ)⟩ (cu * ((2 : ℝ)⁻¹)) := Iv.mem_mul_np hi_cu h_i18 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a20 : Iv.mem ⟨(-46605210870323 / 100000000000000 : ℚ), (-5825636114783 / 12500000000000 : ℚ)⟩ (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹))) := Iv.mem_add_b h_m17 h_m19 (by norm_num) (by norm_num)
  have h_m21 : Iv.mem ⟨(-50167597857149 / 100000000000000 : ℚ), (-50167406840029 / 100000000000000 : ℚ)⟩ (lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹)))) := Iv.mem_mul_pn hi_lam3 h_a20 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a22 : Iv.mem ⟨(64350231966027 / 20000000000000 : ℚ), (321751418663587 / 100000000000000 : ℚ)⟩ (V3 + (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹)))) := Iv.mem_add_b hi_V3 h_a7 (by norm_num) (by norm_num)
  have h_m23 : Iv.mem ⟨(187173928937823 / 100000000000000 : ℚ), (93587268226677 / 50000000000000 : ℚ)⟩ ((V3 + (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹)))) * ((lam3 ^ 2) * (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹)))) := Iv.mem_mul_pp h_a22 h_m14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_q24 : Iv.mem ⟨(25167687090529 / 100000000000000 : ℚ), (25167878747567 / 100000000000000 : ℚ)⟩ ((lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹)))) ^ 2) := Iv.mem_sq_np h_m21 (by norm_num) (by norm_num) (by norm_num)
  have h_s25 : Iv.mem ⟨(10125378136891 / 6250000000000 : ℚ), (6480273974513 / 4000000000000 : ℚ)⟩ (((V3 + (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹)))) * ((lam3 ^ 2) * (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹)))) - ((lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹)))) ^ 2)) := Iv.mem_sub_b h_m23 h_q24 (by norm_num) (by norm_num)
  have h_i26 : Iv.mem ⟨(61725785294449 / 100000000000000 : ℚ), (61726089786501 / 100000000000000 : ℚ)⟩ ((((V3 + (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹)))) * ((lam3 ^ 2) * (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹)))) - ((lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹)))) ^ 2))⁻¹) := Iv.mem_inv_pos_b h_s25 (by norm_num) (by norm_num) (by norm_num)
  have h_m27 : Iv.mem ⟨(2244253322279 / 6250000000000 : ℚ), (35908317951961 / 100000000000000 : ℚ)⟩ (((lam3 ^ 2) * (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹))) * ((((V3 + (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹)))) * ((lam3 ^ 2) * (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹)))) - ((lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹)))) ^ 2))⁻¹)) := Iv.mem_mul_pp h_m14 h_i26 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_n28 : Iv.mem ⟨(50167406840029 / 100000000000000 : ℚ), (50167597857149 / 100000000000000 : ℚ)⟩ (-(lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹))))) := Iv.mem_neg_b h_m21 (by norm_num) (by norm_num)
  have h_m29 : Iv.mem ⟨(30966225833869 / 100000000000000 : ℚ), (6193299299407 / 20000000000000 : ℚ)⟩ ((-(lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹))))) * ((((V3 + (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹)))) * ((lam3 ^ 2) * (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹)))) - ((lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹)))) ^ 2))⁻¹)) := Iv.mem_mul_pp h_n28 h_i26 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m30 : Iv.mem ⟨(49650857524787 / 25000000000000 : ℚ), (198604569573627 / 100000000000000 : ℚ)⟩ ((V3 + (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹)))) * ((((V3 + (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹)))) * ((lam3 ^ 2) * (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹)))) - ((lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹)))) ^ 2))⁻¹)) := Iv.mem_mul_pp h_a22 h_i26 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h_s25, h_m27, h_m29, h_m30⟩

set_option maxHeartbeats 800000 in
private lemma s1r_s4 (a2 : ℝ) (da2 : ℝ) (tau2 : ℝ) (p3r : ℝ) (h201 : ℝ) (h211 : ℝ)
    (hi_a2 : Iv.mem ⟨(29070999165047 / 100000000000000 : ℚ), (29071019165047 / 100000000000000 : ℚ)⟩ a2)
    (hi_da2 : Iv.mem ⟨(2888488965047 / 100000000000000 : ℚ), (2888508965047 / 100000000000000 : ℚ)⟩ da2)
    (hi_tau2 : Iv.mem ⟨(13546690973567 / 50000000000000 : ℚ), (13546692128969 / 50000000000000 : ℚ)⟩ tau2)
    (hi_p3r : Iv.mem ⟨(92829335832497 / 100000000000000 : ℚ), (92829353511803 / 100000000000000 : ℚ)⟩ p3r)
    (hi_h201 : Iv.mem ⟨(30966225833869 / 100000000000000 : ℚ), (6193299299407 / 20000000000000 : ℚ)⟩ h201)
    (hi_h211 : Iv.mem ⟨(49650857524787 / 25000000000000 : ℚ), (198604569573627 / 100000000000000 : ℚ)⟩ h211) :
    Iv.mem ⟨(12689942776723 / 50000000000000 : ℚ), (25380224983873 / 100000000000000 : ℚ)⟩ ((a2 * (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹))) * (h211⁻¹)) ∧
    Iv.mem ⟨(5456440443607 / 6250000000000 : ℚ), (87304274750861 / 100000000000000 : ℚ)⟩ (((a2 * (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹))) * (h211⁻¹)) * (a2⁻¹)) ∧
    Iv.mem ⟨(51606912017727 / 50000000000000 : ℚ), (51607617793947 / 50000000000000 : ℚ)⟩ ((((a2 * (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹))) * (h211⁻¹)) * (a2⁻¹)) + (((((1 : ℝ) - ((a2 * (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹))) * (h211⁻¹))) * da2) * (2 : ℝ)) * (tau2⁻¹))) := by
  have h_c1 : Iv.mem ⟨(9 / 10 : ℚ), (9 / 10 : ℚ)⟩ (9 / 10 : ℝ) := Iv.mem_pt_r (9 / 10 : ℚ) (9 / 10 : ℝ) (by push_cast; norm_num)
  have h_c2 : Iv.mem ⟨(3 : ℚ), (3 : ℚ)⟩ (3 : ℝ) := Iv.mem_pt_r (3 : ℚ) (3 : ℝ) (by push_cast; norm_num)
  have h_c3 : Iv.mem ⟨(2 : ℚ), (2 : ℚ)⟩ (2 : ℝ) := Iv.mem_pt_r (2 : ℚ) (2 : ℝ) (by push_cast; norm_num)
  have h_c4 : Iv.mem ⟨(1 : ℚ), (1 : ℚ)⟩ (1 : ℝ) := Iv.mem_pt_r (1 : ℚ) (1 : ℝ) (by push_cast; norm_num)
  have h_s1 : Iv.mem ⟨(167636933602113 / 100000000000000 : ℚ), (83819171869879 / 50000000000000 : ℚ)⟩ (h211 - h201) := Iv.mem_sub_b hi_h211 hi_h201 (by norm_num) (by norm_num)
  have h_m2 : Iv.mem ⟨(83546402249247 / 100000000000000 : ℚ), (83546418160623 / 100000000000000 : ℚ)⟩ ((9 / 10 : ℝ) * p3r) := Iv.mem_mul_pp h_c1 hi_p3r (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m3 : Iv.mem ⟨(35013656716381 / 25000000000000 : ℚ), (140055831658361 / 100000000000000 : ℚ)⟩ ((h211 - h201) * ((9 / 10 : ℝ) * p3r)) := Iv.mem_mul_pp h_s1 h_m2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i4 : Iv.mem ⟨(33333333333333 / 100000000000000 : ℚ), (16666666666667 / 50000000000000 : ℚ)⟩ ((3 : ℝ)⁻¹) := Iv.mem_inv_pos_b h_c2 (by norm_num) (by norm_num) (by norm_num)
  have h_a5 : Iv.mem ⟨(173387960198857 / 100000000000000 : ℚ), (34677832998339 / 20000000000000 : ℚ)⟩ (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹)) := Iv.mem_add_b h_m3 h_i4 (by norm_num) (by norm_num)
  have h_m6 : Iv.mem ⟨(50405612461701 / 100000000000000 : ℚ), (50405997384851 / 100000000000000 : ℚ)⟩ (a2 * (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹))) := Iv.mem_mul_pp hi_a2 h_a5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i7 : Iv.mem ⟨(402810469929 / 800000000000 : ℚ), (2517579881427 / 5000000000000 : ℚ)⟩ (h211⁻¹) := Iv.mem_inv_pos_b hi_h211 (by norm_num) (by norm_num) (by norm_num)
  have h_m8 : Iv.mem ⟨(12689942776723 / 50000000000000 : ℚ), (25380224983873 / 100000000000000 : ℚ)⟩ ((a2 * (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹))) * (h211⁻¹)) := Iv.mem_mul_pp h_m6 h_i7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i9 : Iv.mem ⟨(343985188246283 / 100000000000000 : ℚ), (171992712449033 / 50000000000000 : ℚ)⟩ (a2⁻¹) := Iv.mem_inv_pos_b hi_a2 (by norm_num) (by norm_num) (by norm_num)
  have h_m10 : Iv.mem ⟨(5456440443607 / 6250000000000 : ℚ), (87304274750861 / 100000000000000 : ℚ)⟩ (((a2 * (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹))) * (h211⁻¹)) * (a2⁻¹)) := Iv.mem_mul_pp h_m8 h_i9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s11 : Iv.mem ⟨(74619775016127 / 100000000000000 : ℚ), (37310057223277 / 50000000000000 : ℚ)⟩ ((1 : ℝ) - ((a2 * (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹))) * (h211⁻¹))) := Iv.mem_sub_b h_c4 h_m8 (by norm_num) (by norm_num)
  have h_m12 : Iv.mem ⟨(2155383967083 / 100000000000000 : ℚ), (1077704347759 / 50000000000000 : ℚ)⟩ (((1 : ℝ) - ((a2 * (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹))) * (h211⁻¹))) * da2) := Iv.mem_mul_pp h_s11 hi_da2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m13 : Iv.mem ⟨(2155383967083 / 50000000000000 : ℚ), (1077704347759 / 25000000000000 : ℚ)⟩ ((((1 : ℝ) - ((a2 * (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹))) * (h211⁻¹))) * da2) * (2 : ℝ)) := Iv.mem_mul_pp h_m12 h_c3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i14 : Iv.mem ⟨(46136724305077 / 12500000000000 : ℚ), (73818765184151 / 20000000000000 : ℚ)⟩ (tau2⁻¹) := Iv.mem_inv_pos_b hi_tau2 (by norm_num) (by norm_num) (by norm_num)
  have h_m15 : Iv.mem ⟨(7955388468871 / 50000000000000 : ℚ), (15910960837033 / 100000000000000 : ℚ)⟩ (((((1 : ℝ) - ((a2 * (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹))) * (h211⁻¹))) * da2) * (2 : ℝ)) * (tau2⁻¹)) := Iv.mem_mul_pp h_m13 h_i14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a16 : Iv.mem ⟨(51606912017727 / 50000000000000 : ℚ), (51607617793947 / 50000000000000 : ℚ)⟩ ((((a2 * (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹))) * (h211⁻¹)) * (a2⁻¹)) + (((((1 : ℝ) - ((a2 * (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹))) * (h211⁻¹))) * da2) * (2 : ℝ)) * (tau2⁻¹))) := Iv.mem_add_b h_m10 h_m15 (by norm_num) (by norm_num)
  exact ⟨h_m8, h_m10, h_a16⟩

set_option maxHeartbeats 800000 in
private lemma s1r_s5 (a2 : ℝ) (da2 : ℝ) (da3 : ℝ) (tau2 : ℝ) (ti2 : ℝ) (lam3 : ℝ) (p3r : ℝ) (p2r : ℝ)
    (hi_a2 : Iv.mem ⟨(29070999165047 / 100000000000000 : ℚ), (29071019165047 / 100000000000000 : ℚ)⟩ a2)
    (hi_da2 : Iv.mem ⟨(2888488965047 / 100000000000000 : ℚ), (2888508965047 / 100000000000000 : ℚ)⟩ da2)
    (hi_da3 : Iv.mem ⟨(68970904621 / 2500000000000 : ℚ), (2758856184841 / 100000000000000 : ℚ)⟩ da3)
    (hi_tau2 : Iv.mem ⟨(13546690973567 / 50000000000000 : ℚ), (13546692128969 / 50000000000000 : ℚ)⟩ tau2)
    (hi_ti2 : Iv.mem ⟨(18546690973567 / 50000000000000 : ℚ), (18546692128969 / 50000000000000 : ℚ)⟩ ti2)
    (hi_lam3 : Iv.mem ⟨(26910906085821 / 25000000000000 : ℚ), (10764375253389 / 10000000000000 : ℚ)⟩ lam3)
    (hi_p3r : Iv.mem ⟨(92829335832497 / 100000000000000 : ℚ), (92829353511803 / 100000000000000 : ℚ)⟩ p3r)
    (hi_p2r : Iv.mem ⟨(5456440443607 / 6250000000000 : ℚ), (87304274750861 / 100000000000000 : ℚ)⟩ p2r) :
    Iv.mem ⟨(97030263675623 / 100000000000000 : ℚ), (19406057748189 / 20000000000000 : ℚ)⟩ ((1 : ℝ) - (lam3 * da3)) ∧
    Iv.mem ⟨(-83546418160623 / 100000000000000 : ℚ), (-83546402249247 / 100000000000000 : ℚ)⟩ (-((9 / 10 : ℝ) * p3r)) ∧
    Iv.mem ⟨(593942251811 / 20000000000000 : ℚ), (2969736324377 / 100000000000000 : ℚ)⟩ (lam3 * da3) ∧
    Iv.mem ⟨(-1878936250807 / 50000000000000 : ℚ), (-3756628937089 / 100000000000000 : ℚ)⟩ (((9 / 10 : ℝ) * p3r) - p2r) ∧
    Iv.mem ⟨(-5748470207323 / 100000000000000 : ℚ), (-287410597251 / 5000000000000 : ℚ)⟩ ((((2 : ℝ) * da2) * (ti2⁻¹)) - (((2 : ℝ) * da2) * (tau2⁻¹))) ∧
    Iv.mem ⟨(-41511269323 / 25000000000000 : ℚ), (-166036467719 / 100000000000000 : ℚ)⟩ (da2 * ((((2 : ℝ) * da2) * (ti2⁻¹)) - (((2 : ℝ) * da2) * (tau2⁻¹)))) ∧
    Iv.mem ⟨(46900649035061 / 50000000000000 : ℚ), (73282301393 / 78125000000 : ℚ)⟩ ((1 : ℝ) - (((a2 * (2 : ℝ)) * da2) * (tau2⁻¹))) := by
  have h_c1 : Iv.mem ⟨(9 / 10 : ℚ), (9 / 10 : ℚ)⟩ (9 / 10 : ℝ) := Iv.mem_pt_r (9 / 10 : ℚ) (9 / 10 : ℝ) (by push_cast; norm_num)
  have h_c2 : Iv.mem ⟨(2 : ℚ), (2 : ℚ)⟩ (2 : ℝ) := Iv.mem_pt_r (2 : ℚ) (2 : ℝ) (by push_cast; norm_num)
  have h_c3 : Iv.mem ⟨(1 : ℚ), (1 : ℚ)⟩ (1 : ℝ) := Iv.mem_pt_r (1 : ℚ) (1 : ℝ) (by push_cast; norm_num)
  have h_m1 : Iv.mem ⟨(593942251811 / 20000000000000 : ℚ), (2969736324377 / 100000000000000 : ℚ)⟩ (lam3 * da3) := Iv.mem_mul_pp hi_lam3 hi_da3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s2 : Iv.mem ⟨(97030263675623 / 100000000000000 : ℚ), (19406057748189 / 20000000000000 : ℚ)⟩ ((1 : ℝ) - (lam3 * da3)) := Iv.mem_sub_b h_c3 h_m1 (by norm_num) (by norm_num)
  have h_m3 : Iv.mem ⟨(83546402249247 / 100000000000000 : ℚ), (83546418160623 / 100000000000000 : ℚ)⟩ ((9 / 10 : ℝ) * p3r) := Iv.mem_mul_pp h_c1 hi_p3r (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_n4 : Iv.mem ⟨(-83546418160623 / 100000000000000 : ℚ), (-83546402249247 / 100000000000000 : ℚ)⟩ (-((9 / 10 : ℝ) * p3r)) := Iv.mem_neg_b h_m3 (by norm_num) (by norm_num)
  have h_m5 : Iv.mem ⟨(593942251811 / 20000000000000 : ℚ), (2969736324377 / 100000000000000 : ℚ)⟩ (lam3 * da3) := Iv.mem_mul_pp hi_lam3 hi_da3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m6 : Iv.mem ⟨(83546402249247 / 100000000000000 : ℚ), (83546418160623 / 100000000000000 : ℚ)⟩ ((9 / 10 : ℝ) * p3r) := Iv.mem_mul_pp h_c1 hi_p3r (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s7 : Iv.mem ⟨(-1878936250807 / 50000000000000 : ℚ), (-3756628937089 / 100000000000000 : ℚ)⟩ (((9 / 10 : ℝ) * p3r) - p2r) := Iv.mem_sub_b h_m6 hi_p2r (by norm_num) (by norm_num)
  have h_m8 : Iv.mem ⟨(2888488965047 / 50000000000000 : ℚ), (2888508965047 / 50000000000000 : ℚ)⟩ ((2 : ℝ) * da2) := Iv.mem_mul_pp h_c2 hi_da2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i9 : Iv.mem ⟨(269589852747393 / 100000000000000 : ℚ), (2106170855797 / 781250000000 : ℚ)⟩ (ti2⁻¹) := Iv.mem_inv_pos_b hi_ti2 (by norm_num) (by norm_num) (by norm_num)
  have h_m10 : Iv.mem ⟨(15574146294989 / 100000000000000 : ℚ), (389356377529 / 2500000000000 : ℚ)⟩ (((2 : ℝ) * da2) * (ti2⁻¹)) := Iv.mem_mul_pp h_m8 h_i9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m11 : Iv.mem ⟨(2888488965047 / 50000000000000 : ℚ), (2888508965047 / 50000000000000 : ℚ)⟩ ((2 : ℝ) * da2) := Iv.mem_mul_pp h_c2 hi_da2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i12 : Iv.mem ⟨(46136724305077 / 12500000000000 : ℚ), (73818765184151 / 20000000000000 : ℚ)⟩ (tau2⁻¹) := Iv.mem_inv_pos_b hi_tau2 (by norm_num) (by norm_num) (by norm_num)
  have h_m13 : Iv.mem ⟨(1066123352309 / 5000000000000 : ℚ), (2665327062789 / 12500000000000 : ℚ)⟩ (((2 : ℝ) * da2) * (tau2⁻¹)) := Iv.mem_mul_pp h_m11 h_i12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s14 : Iv.mem ⟨(-5748470207323 / 100000000000000 : ℚ), (-287410597251 / 5000000000000 : ℚ)⟩ ((((2 : ℝ) * da2) * (ti2⁻¹)) - (((2 : ℝ) * da2) * (tau2⁻¹))) := Iv.mem_sub_b h_m10 h_m13 (by norm_num) (by norm_num)
  have h_m15 : Iv.mem ⟨(-41511269323 / 25000000000000 : ℚ), (-166036467719 / 100000000000000 : ℚ)⟩ (da2 * ((((2 : ℝ) * da2) * (ti2⁻¹)) - (((2 : ℝ) * da2) * (tau2⁻¹)))) := Iv.mem_mul_pn hi_da2 h_s14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m16 : Iv.mem ⟨(29070999165047 / 50000000000000 : ℚ), (29071019165047 / 50000000000000 : ℚ)⟩ (a2 * (2 : ℝ)) := Iv.mem_mul_pp hi_a2 h_c2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m17 : Iv.mem ⟨(839712602911 / 50000000000000 : ℚ), (839718994813 / 50000000000000 : ℚ)⟩ ((a2 * (2 : ℝ)) * da2) := Iv.mem_mul_pp h_m16 hi_da2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i18 : Iv.mem ⟨(46136724305077 / 12500000000000 : ℚ), (73818765184151 / 20000000000000 : ℚ)⟩ (tau2⁻¹) := Iv.mem_inv_pos_b hi_tau2 (by norm_num) (by norm_num) (by norm_num)
  have h_m19 : Iv.mem ⟨(4842698607 / 78125000000 : ℚ), (3099350964939 / 50000000000000 : ℚ)⟩ (((a2 * (2 : ℝ)) * da2) * (tau2⁻¹)) := Iv.mem_mul_pp h_m17 h_i18 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s20 : Iv.mem ⟨(46900649035061 / 50000000000000 : ℚ), (73282301393 / 78125000000 : ℚ)⟩ ((1 : ℝ) - (((a2 * (2 : ℝ)) * da2) * (tau2⁻¹))) := Iv.mem_sub_b h_c3 h_m19 (by norm_num) (by norm_num)
  exact ⟨h_s2, h_n4, h_m5, h_s7, h_s14, h_m15, h_s20⟩

set_option maxHeartbeats 800000 in
private lemma s1r_s6 (da2 : ℝ) (m00 : ℝ) (m01 : ℝ) (m10 : ℝ) (m11 : ℝ) (kud : ℝ) (kvd : ℝ) (zfac : ℝ)
    (hi_da2 : Iv.mem ⟨(2888488965047 / 100000000000000 : ℚ), (2888508965047 / 100000000000000 : ℚ)⟩ da2)
    (hi_m00 : Iv.mem ⟨(97030263675623 / 100000000000000 : ℚ), (19406057748189 / 20000000000000 : ℚ)⟩ m00)
    (hi_m01 : Iv.mem ⟨(-83546418160623 / 100000000000000 : ℚ), (-83546402249247 / 100000000000000 : ℚ)⟩ m01)
    (hi_m10 : Iv.mem ⟨(593942251811 / 20000000000000 : ℚ), (2969736324377 / 100000000000000 : ℚ)⟩ m10)
    (hi_m11 : Iv.mem ⟨(-1878936250807 / 50000000000000 : ℚ), (-3756628937089 / 100000000000000 : ℚ)⟩ m11)
    (hi_kud : Iv.mem ⟨(-5748470207323 / 100000000000000 : ℚ), (-287410597251 / 5000000000000 : ℚ)⟩ kud)
    (hi_kvd : Iv.mem ⟨(-41511269323 / 25000000000000 : ℚ), (-166036467719 / 100000000000000 : ℚ)⟩ kvd)
    (hi_zfac : Iv.mem ⟨(46900649035061 / 50000000000000 : ℚ), (73282301393 / 78125000000 : ℚ)⟩ zfac) :
    Iv.mem ⟨(-484954207053 / 20000000000000 : ℚ), (-303093172961 / 12500000000000 : ℚ)⟩ ((m00 * kvd) + ((m01 * zfac) * da2)) ∧
    Iv.mem ⟨(-1311647216071 / 1562500000000 : ℚ), (-16789023001513 / 20000000000000 : ℚ)⟩ ((m00 * kud) + (m01 * zfac)) ∧
    Iv.mem ⟨(-53374581933 / 50000000000000 : ℚ), (-106714416151 / 100000000000000 : ℚ)⟩ ((m10 * kvd) + ((m11 * zfac) * da2)) ∧
    Iv.mem ⟨(-115489043349 / 3125000000000 : ℚ), (-461809000499 / 12500000000000 : ℚ)⟩ ((m10 * kud) + (m11 * zfac)) := by
  have h_m1 : Iv.mem ⟨(-161114017937 / 100000000000000 : ℚ), (-6444224897 / 4000000000000 : ℚ)⟩ (m00 * kvd) := Iv.mem_mul_pn hi_m00 hi_kvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m2 : Iv.mem ⟨(-78367664588191 / 100000000000000 : ℚ), (-78367609800679 / 100000000000000 : ℚ)⟩ (m01 * zfac) := Iv.mem_mul_np hi_m01 hi_zfac (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m3 : Iv.mem ⟨(-141478563583 / 6250000000000 : ℚ), (-2263639761263 / 100000000000000 : ℚ)⟩ ((m01 * zfac) * da2) := Iv.mem_mul_np h_m2 hi_da2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a4 : Iv.mem ⟨(-484954207053 / 20000000000000 : ℚ), (-303093172961 / 12500000000000 : ℚ)⟩ ((m00 * kvd) + ((m01 * zfac) * da2)) := Iv.mem_add_b h_m1 h_m3 (by norm_num) (by norm_num)
  have h_m5 : Iv.mem ⟨(-5577757240353 / 100000000000000 : ℚ), (-2788752603443 / 50000000000000 : ℚ)⟩ (m00 * kud) := Iv.mem_mul_pn hi_m00 hi_kud (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m6 : Iv.mem ⟨(-78367664588191 / 100000000000000 : ℚ), (-78367609800679 / 100000000000000 : ℚ)⟩ (m01 * zfac) := Iv.mem_mul_np hi_m01 hi_zfac (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a7 : Iv.mem ⟨(-1311647216071 / 1562500000000 : ℚ), (-16789023001513 / 20000000000000 : ℚ)⟩ ((m00 * kud) + (m01 * zfac)) := Iv.mem_add_b h_m5 h_m6 (by norm_num) (by norm_num)
  have h_m8 : Iv.mem ⟨(-308193811 / 6250000000000 : ℚ), (-197232147 / 4000000000000 : ℚ)⟩ (m10 * kvd) := Iv.mem_mul_pn hi_m10 hi_kvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m9 : Iv.mem ⟨(-140997399173 / 4000000000000 : ℚ), (-3523766706667 / 100000000000000 : ℚ)⟩ (m11 * zfac) := Iv.mem_mul_np hi_m11 hi_zfac (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m10 : Iv.mem ⟨(-10181806289 / 10000000000000 : ℚ), (-25445903119 / 25000000000000 : ℚ)⟩ ((m11 * zfac) * da2) := Iv.mem_mul_np h_m9 hi_da2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a11 : Iv.mem ⟨(-53374581933 / 50000000000000 : ℚ), (-106714416151 / 100000000000000 : ℚ)⟩ ((m10 * kvd) + ((m11 * zfac) * da2)) := Iv.mem_add_b h_m8 h_m10 (by norm_num) (by norm_num)
  have h_m12 : Iv.mem ⟨(-170714407843 / 100000000000000 : ℚ), (-6828211893 / 4000000000000 : ℚ)⟩ (m10 * kud) := Iv.mem_mul_pn hi_m10 hi_kud (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m13 : Iv.mem ⟨(-140997399173 / 4000000000000 : ℚ), (-3523766706667 / 100000000000000 : ℚ)⟩ (m11 * zfac) := Iv.mem_mul_np hi_m11 hi_zfac (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a14 : Iv.mem ⟨(-115489043349 / 3125000000000 : ℚ), (-461809000499 / 12500000000000 : ℚ)⟩ ((m10 * kud) + (m11 * zfac)) := Iv.mem_add_b h_m12 h_m13 (by norm_num) (by norm_num)
  exact ⟨h_a4, h_a7, h_a11, h_a14⟩

set_option maxHeartbeats 800000 in
private lemma s1r_s7 (ti1 : ℝ) (h200 : ℝ) (h201 : ℝ) (h211 : ℝ) (c00 : ℝ) (c01 : ℝ) (c10 : ℝ) (c11 : ℝ)
    (hi_ti1 : Iv.mem ⟨(4615814322139 / 12500000000000 : ℚ), (18463257288557 / 50000000000000 : ℚ)⟩ ti1)
    (hi_h200 : Iv.mem ⟨(2244253322279 / 6250000000000 : ℚ), (35908317951961 / 100000000000000 : ℚ)⟩ h200)
    (hi_h201 : Iv.mem ⟨(30966225833869 / 100000000000000 : ℚ), (6193299299407 / 20000000000000 : ℚ)⟩ h201)
    (hi_h211 : Iv.mem ⟨(49650857524787 / 25000000000000 : ℚ), (198604569573627 / 100000000000000 : ℚ)⟩ h211)
    (hi_c00 : Iv.mem ⟨(-484954207053 / 20000000000000 : ℚ), (-303093172961 / 12500000000000 : ℚ)⟩ c00)
    (hi_c01 : Iv.mem ⟨(-1311647216071 / 1562500000000 : ℚ), (-16789023001513 / 20000000000000 : ℚ)⟩ c01)
    (hi_c10 : Iv.mem ⟨(-53374581933 / 50000000000000 : ℚ), (-106714416151 / 100000000000000 : ℚ)⟩ c10)
    (hi_c11 : Iv.mem ⟨(-115489043349 / 3125000000000 : ℚ), (-461809000499 / 12500000000000 : ℚ)⟩ c11) :
    Iv.mem ⟨(18474727513233 / 50000000000000 : ℚ), (18474728165117 / 50000000000000 : ℚ)⟩ (ti1 + ((c00 * ((h200 * c00) + (h201 * c10))) + (c10 * ((h201 * c00) + (h211 * c10))))) ∧
    Iv.mem ⟨(397101211617 / 50000000000000 : ℚ), (794242060401 / 100000000000000 : ℚ)⟩ ((c00 * ((h200 * c01) + (h201 * c11))) + (c10 * ((h201 * c01) + (h211 * c11)))) ∧
    Iv.mem ⟨(113747714338641 / 50000000000000 : ℚ), (113748305267707 / 50000000000000 : ℚ)⟩ ((2 : ℝ) + ((c01 * ((h200 * c01) + (h201 * c11))) + (c11 * ((h201 * c01) + (h211 * c11))))) ∧
    Iv.mem ⟨(5253250806367 / 6250000000000 : ℚ), (10506556648457 / 12500000000000 : ℚ)⟩ (((ti1 + ((c00 * ((h200 * c00) + (h201 * c10))) + (c10 * ((h201 * c00) + (h211 * c10))))) * ((2 : ℝ) + ((c01 * ((h200 * c01) + (h201 * c11))) + (c11 * ((h201 * c01) + (h211 * c11)))))) - (((c00 * ((h200 * c01) + (h201 * c11))) + (c10 * ((h201 * c01) + (h211 * c11)))) ^ 2)) := by
  have h_c1 : Iv.mem ⟨(2 : ℚ), (2 : ℚ)⟩ (2 : ℝ) := Iv.mem_pt_r (2 : ℚ) (2 : ℝ) (by push_cast; norm_num)
  have h_m1 : Iv.mem ⟨(-870694492951 / 100000000000000 : ℚ), (-870678861283 / 100000000000000 : ℚ)⟩ (h200 * c00) := Iv.mem_mul_pn hi_h200 hi_c00 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m2 : Iv.mem ⟨(-3305647609 / 10000000000000 : ℚ), (-16522713551 / 50000000000000 : ℚ)⟩ (h201 * c10) := Iv.mem_mul_pn hi_h201 hi_c10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a3 : Iv.mem ⟨(-903750969041 / 100000000000000 : ℚ), (-180744857677 / 20000000000000 : ℚ)⟩ ((h200 * c00) + (h201 * c10)) := Iv.mem_add_b h_m1 h_m2 (by norm_num) (by norm_num)
  have h_m4 : Iv.mem ⟨(-30143388976309 / 100000000000000 : ℚ), (-30143056519171 / 100000000000000 : ℚ)⟩ (h200 * c01) := Iv.mem_mul_pn hi_h200 hi_c01 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m5 : Iv.mem ⟨(-1144413138021 / 100000000000000 : ℚ), (-9152308353 / 800000000000 : ℚ)⟩ (h201 * c11) := Iv.mem_mul_pn hi_h201 hi_c11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a6 : Iv.mem ⟨(-3128780211433 / 10000000000000 : ℚ), (-122215215091 / 390625000000 : ℚ)⟩ ((h200 * c01) + (h201 * c11)) := Iv.mem_add_b h_m4 h_m5 (by norm_num) (by norm_num)
  have h_m7 : Iv.mem ⟨(-750866637697 / 100000000000000 : ℚ), (-750852131409 / 100000000000000 : ℚ)⟩ (h201 * c00) := Iv.mem_mul_pn hi_h201 hi_c00 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m8 : Iv.mem ⟨(-10600435871 / 5000000000000 : ℚ), (-105969245443 / 50000000000000 : ℚ)⟩ (h211 * c10) := Iv.mem_mul_pn hi_h211 hi_c10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a9 : Iv.mem ⟨(-962875355117 / 100000000000000 : ℚ), (-192558124459 / 20000000000000 : ℚ)⟩ ((h201 * c00) + (h211 * c10)) := Iv.mem_add_b h_m7 h_m8 (by norm_num) (by norm_num)
  have h_m10 : Iv.mem ⟨(-12997478054979 / 50000000000000 : ℚ), (-25994633889743 / 100000000000000 : ℚ)⟩ (h201 * c01) := Iv.mem_mul_pn hi_h201 hi_c01 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m11 : Iv.mem ⟨(-28670814681 / 390625000000 : ℚ), (-366867406199 / 5000000000000 : ℚ)⟩ (h211 * c11) := Iv.mem_mul_pn hi_h211 hi_c11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a12 : Iv.mem ⟨(-16667342334147 / 50000000000000 : ℚ), (-33331982013723 / 100000000000000 : ℚ)⟩ ((h201 * c01) + (h211 * c11)) := Iv.mem_add_b h_m10 h_m11 (by norm_num) (by norm_num)
  have h_m13 : Iv.mem ⟨(21913012963 / 100000000000000 : ℚ), (21913891729 / 100000000000000 : ℚ)⟩ (c00 * ((h200 * c00) + (h201 * c10))) := Iv.mem_mul_nn hi_c00 h_a3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m14 : Iv.mem ⟨(1027436391 / 100000000000000 : ℚ), (1027861391 / 100000000000000 : ℚ)⟩ (c10 * ((h201 * c00) + (h211 * c10))) := Iv.mem_mul_nn hi_c10 h_a9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a15 : Iv.mem ⟨(11470224677 / 50000000000000 : ℚ), (143385957 / 625000000000 : ℚ)⟩ ((c00 * ((h200 * c00) + (h201 * c10))) + (c10 * ((h201 * c00) + (h211 * c10)))) := Iv.mem_add_b h_m13 h_m14 (by norm_num) (by norm_num)
  have h_a16 : Iv.mem ⟨(18474727513233 / 50000000000000 : ℚ), (18474728165117 / 50000000000000 : ℚ)⟩ (ti1 + ((c00 * ((h200 * c00) + (h201 * c10))) + (c10 * ((h201 * c00) + (h211 * c10))))) := Iv.mem_add_b hi_ti1 h_a15 (by norm_num) (by norm_num)
  have h_m17 : Iv.mem ⟨(758632393237 / 100000000000000 : ℚ), (18966439081 / 2500000000000 : ℚ)⟩ (c00 * ((h200 * c01) + (h201 * c11))) := Iv.mem_mul_nn hi_c00 h_a6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m18 : Iv.mem ⟨(35570029997 / 100000000000000 : ℚ), (35584497161 / 100000000000000 : ℚ)⟩ (c10 * ((h201 * c01) + (h211 * c11))) := Iv.mem_mul_nn hi_c10 h_a12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a19 : Iv.mem ⟨(397101211617 / 50000000000000 : ℚ), (794242060401 / 100000000000000 : ℚ)⟩ ((c00 * ((h200 * c01) + (h201 * c11))) + (c10 * ((h201 * c01) + (h211 * c11)))) := Iv.mem_add_b h_m17 h_m18 (by norm_num) (by norm_num)
  have h_m20 : Iv.mem ⟨(2626398793341 / 10000000000000 : ℚ), (5252935493151 / 20000000000000 : ℚ)⟩ (c01 * ((h200 * c01) + (h201 * c11))) := Iv.mem_mul_nn hi_c01 h_a6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m21 : Iv.mem ⟨(19241261623 / 1562500000000 : ℚ), (1231933069659 / 100000000000000 : ℚ)⟩ (c11 * ((h201 * c01) + (h211 * c11))) := Iv.mem_mul_nn hi_c11 h_a12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a22 : Iv.mem ⟨(13747714338641 / 50000000000000 : ℚ), (13748305267707 / 50000000000000 : ℚ)⟩ ((c01 * ((h200 * c01) + (h201 * c11))) + (c11 * ((h201 * c01) + (h211 * c11)))) := Iv.mem_add_b h_m20 h_m21 (by norm_num) (by norm_num)
  have h_a23 : Iv.mem ⟨(113747714338641 / 50000000000000 : ℚ), (113748305267707 / 50000000000000 : ℚ)⟩ ((2 : ℝ) + ((c01 * ((h200 * c01) + (h201 * c11))) + (c11 * ((h201 * c01) + (h211 * c11))))) := Iv.mem_add_b h_c1 h_a22 (by norm_num) (by norm_num)
  have h_m24 : Iv.mem ⟨(42029160553189 / 50000000000000 : ℚ), (42029380381273 / 50000000000000 : ℚ)⟩ ((ti1 + ((c00 * ((h200 * c00) + (h201 * c10))) + (c10 * ((h201 * c00) + (h211 * c10))))) * ((2 : ℝ) + ((c01 * ((h200 * c01) + (h201 * c11))) + (c11 * ((h201 * c01) + (h211 * c11)))))) := Iv.mem_mul_pp h_a16 h_a23 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_q25 : Iv.mem ⟨(630757489 / 10000000000000 : ℚ), (3154102253 / 50000000000000 : ℚ)⟩ (((c00 * ((h200 * c01) + (h201 * c11))) + (c10 * ((h201 * c01) + (h211 * c11)))) ^ 2) := Iv.mem_sq_nn h_a19 (by norm_num) (by norm_num) (by norm_num)
  have h_s26 : Iv.mem ⟨(5253250806367 / 6250000000000 : ℚ), (10506556648457 / 12500000000000 : ℚ)⟩ (((ti1 + ((c00 * ((h200 * c00) + (h201 * c10))) + (c10 * ((h201 * c00) + (h211 * c10))))) * ((2 : ℝ) + ((c01 * ((h200 * c01) + (h201 * c11))) + (c11 * ((h201 * c01) + (h211 * c11)))))) - (((c00 * ((h200 * c01) + (h201 * c11))) + (c10 * ((h201 * c01) + (h211 * c11)))) ^ 2)) := Iv.mem_sub_b h_m24 h_q25 (by norm_num) (by norm_num)
  exact ⟨h_a16, h_a19, h_a23, h_s26⟩

set_option maxHeartbeats 800000 in
private lemma s1r_s8 (da2 : ℝ) (lam2 : ℝ) (q00 : ℝ) (q01 : ℝ) (q11 : ℝ) (detQ1 : ℝ)
    (hi_da2 : Iv.mem ⟨(2888488965047 / 100000000000000 : ℚ), (2888508965047 / 100000000000000 : ℚ)⟩ da2)
    (hi_lam2 : Iv.mem ⟨(51606912017727 / 50000000000000 : ℚ), (51607617793947 / 50000000000000 : ℚ)⟩ lam2)
    (hi_q00 : Iv.mem ⟨(18474727513233 / 50000000000000 : ℚ), (18474728165117 / 50000000000000 : ℚ)⟩ q00)
    (hi_q01 : Iv.mem ⟨(397101211617 / 50000000000000 : ℚ), (794242060401 / 100000000000000 : ℚ)⟩ q01)
    (hi_q11 : Iv.mem ⟨(113747714338641 / 50000000000000 : ℚ), (113748305267707 / 50000000000000 : ℚ)⟩ q11)
    (hi_detQ1 : Iv.mem ⟨(5253250806367 / 6250000000000 : ℚ), (10506556648457 / 12500000000000 : ℚ)⟩ detQ1) :
    Iv.mem ⟨(7093888978877 / 100000000000000 : ℚ), (7094196299191 / 100000000000000 : ℚ)⟩ (((q11 * (lam2 * da2)) - (q01 * lam2)) * (detQ1⁻¹)) ∧
    Iv.mem ⟨(45344620725647 / 100000000000000 : ℚ), (2267274118061 / 5000000000000 : ℚ)⟩ ((((-q01) * (lam2 * da2)) + (q00 * lam2)) * (detQ1⁻¹)) ∧
    Iv.mem ⟨(47013408570377 / 100000000000000 : ℚ), (4701495149181 / 10000000000000 : ℚ)⟩ (((lam2 * da2) * (((q11 * (lam2 * da2)) - (q01 * lam2)) * (detQ1⁻¹))) + (lam2 * ((((-q01) * (lam2 * da2)) + (q00 * lam2)) * (detQ1⁻¹)))) ∧
    Iv.mem ⟨(212698294535983 / 100000000000000 : ℚ), (212705275028729 / 100000000000000 : ℚ)⟩ ((((lam2 * da2) * (((q11 * (lam2 * da2)) - (q01 * lam2)) * (detQ1⁻¹))) + (lam2 * ((((-q01) * (lam2 * da2)) + (q00 * lam2)) * (detQ1⁻¹))))⁻¹) := by
  have h_m1 : Iv.mem ⟨(2981319917667 / 100000000000000 : ℚ), (2981381333251 / 100000000000000 : ℚ)⟩ (lam2 * da2) := Iv.mem_mul_pp hi_lam2 hi_da2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i2 : Iv.mem ⟨(118973327020853 / 100000000000000 : ℚ), (29743487558337 / 25000000000000 : ℚ)⟩ (detQ1⁻¹) := Iv.mem_inv_pos_b hi_detQ1 (by norm_num) (by norm_num) (by norm_num)
  have h_m3 : Iv.mem ⟨(6782366526937 / 100000000000000 : ℚ), (3391270740141 / 50000000000000 : ℚ)⟩ (q11 * (lam2 * da2)) := Iv.mem_mul_pp hi_q11 h_m1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m4 : Iv.mem ⟨(409863345801 / 50000000000000 : ℚ), (409889406891 / 50000000000000 : ℚ)⟩ (q01 * lam2) := Iv.mem_mul_pp hi_q01 hi_lam2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s5 : Iv.mem ⟨(1192517542631 / 20000000000000 : ℚ), (149070369717 / 2500000000000 : ℚ)⟩ ((q11 * (lam2 * da2)) - (q01 * lam2)) := Iv.mem_sub_b h_m3 h_m4 (by norm_num) (by norm_num)
  have h_m6 : Iv.mem ⟨(7093888978877 / 100000000000000 : ℚ), (7094196299191 / 100000000000000 : ℚ)⟩ (((q11 * (lam2 * da2)) - (q01 * lam2)) * (detQ1⁻¹)) := Iv.mem_mul_pp h_s5 h_i2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_n7 : Iv.mem ⟨(-794242060401 / 100000000000000 : ℚ), (-397101211617 / 50000000000000 : ℚ)⟩ (-q01) := Iv.mem_neg_b hi_q01 (by norm_num) (by norm_num)
  have h_m8 : Iv.mem ⟨(-2367938453 / 10000000000000 : ℚ), (-2367771503 / 10000000000000 : ℚ)⟩ ((-q01) * (lam2 * da2)) := Iv.mem_mul_np h_n7 h_m1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m9 : Iv.mem ⟨(1525477819723 / 4000000000000 : ℚ), (19068734199849 / 50000000000000 : ℚ)⟩ (q00 * lam2) := Iv.mem_mul_pp hi_q00 hi_lam2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a10 : Iv.mem ⟨(7622653221709 / 20000000000000 : ℚ), (9528447671167 / 25000000000000 : ℚ)⟩ (((-q01) * (lam2 * da2)) + (q00 * lam2)) := Iv.mem_add_b h_m8 h_m9 (by norm_num) (by norm_num)
  have h_m11 : Iv.mem ⟨(45344620725647 / 100000000000000 : ℚ), (2267274118061 / 5000000000000 : ℚ)⟩ ((((-q01) * (lam2 * da2)) + (q00 * lam2)) * (detQ1⁻¹)) := Iv.mem_mul_pp h_a10 h_i2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m12 : Iv.mem ⟨(26436440633 / 12500000000000 : ℚ), (211505044209 / 100000000000000 : ℚ)⟩ ((lam2 * da2) * (((q11 * (lam2 * da2)) - (q01 * lam2)) * (detQ1⁻¹))) := Iv.mem_mul_pp h_m1 h_m6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m13 : Iv.mem ⟨(46801917045313 / 100000000000000 : ℚ), (46803446447601 / 100000000000000 : ℚ)⟩ (lam2 * ((((-q01) * (lam2 * da2)) + (q00 * lam2)) * (detQ1⁻¹))) := Iv.mem_mul_pp hi_lam2 h_m11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a14 : Iv.mem ⟨(47013408570377 / 100000000000000 : ℚ), (4701495149181 / 10000000000000 : ℚ)⟩ (((lam2 * da2) * (((q11 * (lam2 * da2)) - (q01 * lam2)) * (detQ1⁻¹))) + (lam2 * ((((-q01) * (lam2 * da2)) + (q00 * lam2)) * (detQ1⁻¹)))) := Iv.mem_add_b h_m12 h_m13 (by norm_num) (by norm_num)
  have h_i15 : Iv.mem ⟨(212698294535983 / 100000000000000 : ℚ), (212705275028729 / 100000000000000 : ℚ)⟩ ((((lam2 * da2) * (((q11 * (lam2 * da2)) - (q01 * lam2)) * (detQ1⁻¹))) + (lam2 * ((((-q01) * (lam2 * da2)) + (q00 * lam2)) * (detQ1⁻¹))))⁻¹) := Iv.mem_inv_pos_b h_a14 (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h_m6, h_m11, h_a14, h_i15⟩

set_option maxHeartbeats 800000 in
private lemma s1r_s9 (h200 : ℝ) (h201 : ℝ) (h211 : ℝ) (c00 : ℝ) (c01 : ℝ) (c10 : ℝ) (c11 : ℝ) (bq0 : ℝ) (bq1 : ℝ)
    (hi_h200 : Iv.mem ⟨(2244253322279 / 6250000000000 : ℚ), (35908317951961 / 100000000000000 : ℚ)⟩ h200)
    (hi_h201 : Iv.mem ⟨(30966225833869 / 100000000000000 : ℚ), (6193299299407 / 20000000000000 : ℚ)⟩ h201)
    (hi_h211 : Iv.mem ⟨(49650857524787 / 25000000000000 : ℚ), (198604569573627 / 100000000000000 : ℚ)⟩ h211)
    (hi_c00 : Iv.mem ⟨(-484954207053 / 20000000000000 : ℚ), (-303093172961 / 12500000000000 : ℚ)⟩ c00)
    (hi_c01 : Iv.mem ⟨(-1311647216071 / 1562500000000 : ℚ), (-16789023001513 / 20000000000000 : ℚ)⟩ c01)
    (hi_c10 : Iv.mem ⟨(-53374581933 / 50000000000000 : ℚ), (-106714416151 / 100000000000000 : ℚ)⟩ c10)
    (hi_c11 : Iv.mem ⟨(-115489043349 / 3125000000000 : ℚ), (-461809000499 / 12500000000000 : ℚ)⟩ c11)
    (hi_bq0 : Iv.mem ⟨(7093888978877 / 100000000000000 : ℚ), (7094196299191 / 100000000000000 : ℚ)⟩ bq0)
    (hi_bq1 : Iv.mem ⟨(45344620725647 / 100000000000000 : ℚ), (2267274118061 / 5000000000000 : ℚ)⟩ bq1) :
    Iv.mem ⟨(-14251718656767 / 100000000000000 : ℚ), (-1781390473777 / 12500000000000 : ℚ)⟩ ((h200 * ((c00 * bq0) + (c01 * bq1))) + (h201 * ((c10 * bq0) + (c11 * bq1)))) ∧
    Iv.mem ⟨(-15184081824241 / 100000000000000 : ℚ), (-15182560122307 / 100000000000000 : ℚ)⟩ ((h201 * ((c00 * bq0) + (c01 * bq1))) + (h211 * ((c10 * bq0) + (c11 * bq1)))) := by
  have h_m1 : Iv.mem ⟨(-21502252131 / 12500000000000 : ℚ), (-172008745539 / 100000000000000 : ℚ)⟩ (c00 * bq0) := Iv.mem_mul_np hi_c00 hi_bq0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m2 : Iv.mem ⟨(-7613091289663 / 20000000000000 : ℚ), (-1189518563059 / 3125000000000 : ℚ)⟩ (c01 * bq1) := Iv.mem_mul_np hi_c01 hi_bq1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a3 : Iv.mem ⟨(-38237474465363 / 100000000000000 : ℚ), (-38236602763427 / 100000000000000 : ℚ)⟩ ((c00 * bq0) + (c01 * bq1)) := Iv.mem_add_b h_m1 h_m2 (by norm_num) (by norm_num)
  have h_m4 : Iv.mem ⟨(-7572995233 / 100000000000000 : ℚ), (-3785101103 / 50000000000000 : ℚ)⟩ (c10 * bq0) := Iv.mem_mul_np hi_c10 hi_bq0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m5 : Iv.mem ⟨(-1675810040991 / 100000000000000 : ℚ), (-67009772721 / 4000000000000 : ℚ)⟩ (c11 * bq1) := Iv.mem_mul_np hi_c11 hi_bq1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a6 : Iv.mem ⟨(-26302859941 / 1562500000000 : ℚ), (-1682814520231 / 100000000000000 : ℚ)⟩ ((c10 * bq0) + (c11 * bq1)) := Iv.mem_add_b h_m4 h_m5 (by norm_num) (by norm_num)
  have h_m7 : Iv.mem ⟨(-13730433907823 / 100000000000000 : ℚ), (-13730019645517 / 100000000000000 : ℚ)⟩ (h200 * ((c00 * bq0) + (c01 * bq1))) := Iv.mem_mul_pn hi_h200 h_a3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m8 : Iv.mem ⟨(-32580296809 / 6250000000000 : ℚ), (-521104144699 / 100000000000000 : ℚ)⟩ (h201 * ((c10 * bq0) + (c11 * bq1))) := Iv.mem_mul_pn hi_h201 h_a6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a9 : Iv.mem ⟨(-14251718656767 / 100000000000000 : ℚ), (-1781390473777 / 12500000000000 : ℚ)⟩ ((h200 * ((c00 * bq0) + (c01 * bq1))) + (h201 * ((c10 * bq0) + (c11 * bq1)))) := Iv.mem_add_b h_m7 h_m8 (by norm_num) (by norm_num)
  have h_m10 : Iv.mem ⟨(-1480100773859 / 12500000000000 : ℚ), (-5920216381461 / 50000000000000 : ℚ)⟩ (h201 * ((c00 * bq0) + (c01 * bq1))) := Iv.mem_mul_pn hi_h201 h_a3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m11 : Iv.mem ⟨(-3343275633369 / 100000000000000 : ℚ), (-668425471877 / 20000000000000 : ℚ)⟩ (h211 * ((c10 * bq0) + (c11 * bq1))) := Iv.mem_mul_pn hi_h211 h_a6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a12 : Iv.mem ⟨(-15184081824241 / 100000000000000 : ℚ), (-15182560122307 / 100000000000000 : ℚ)⟩ ((h201 * ((c00 * bq0) + (c01 * bq1))) + (h211 * ((c10 * bq0) + (c11 * bq1)))) := Iv.mem_add_b h_m10 h_m11 (by norm_num) (by norm_num)
  exact ⟨h_a9, h_a12⟩

private lemma s1r_chain (a1 a2 a3 : ℝ)
    (ha1 : Iv.mem ⟨(14545839 / 50000000 : ℚ), (14545839 / 50000000 : ℚ)⟩ a1)
    (ha2 : Iv.mem ⟨(29070999165047 / 100000000000000 : ℚ), (29071019165047 / 100000000000000 : ℚ)⟩ a2)
    (ha3 : Iv.mem ⟨(28922753433383 / 100000000000000 : ℚ), (28922755433383 / 100000000000000 : ℚ)⟩ a3) :
    Iv.mem ⟨(2888488965047 / 100000000000000 : ℚ), (2888508965047 / 100000000000000 : ℚ)⟩ (da2D fn23Params a1 a2) ∧
    Iv.mem ⟨(3365814322139 / 12500000000000 : ℚ), (13463257288557 / 50000000000000 : ℚ)⟩ (tau1D fn23Params a1) ∧
    Iv.mem ⟨(13546690973567 / 50000000000000 : ℚ), (13546692128969 / 50000000000000 : ℚ)⟩ (tau2D fn23Params a1 a2) ∧
    Iv.mem ⟨(13540406012483 / 50000000000000 : ℚ), (3385101503121 / 12500000000000 : ℚ)⟩ (aE1Raw fn23Params a1) ∧
    Iv.mem ⟨(26848801773267 / 100000000000000 : ℚ), (13424402515011 / 50000000000000 : ℚ)⟩ (aP3Raw fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(26910906085821 / 25000000000000 : ℚ), (10764375253389 / 10000000000000 : ℚ)⟩ (lam3Raw fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(10125378136891 / 6250000000000 : ℚ), (6480273974513 / 4000000000000 : ℚ)⟩ (detS2Raw fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(49650857524787 / 25000000000000 : ℚ), (198604569573627 / 100000000000000 : ℚ)⟩ (h211Raw fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(12689942776723 / 50000000000000 : ℚ), (25380224983873 / 100000000000000 : ℚ)⟩ (aP2Raw fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(5456440443607 / 6250000000000 : ℚ), (87304274750861 / 100000000000000 : ℚ)⟩ (p2rD fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(51606912017727 / 50000000000000 : ℚ), (51607617793947 / 50000000000000 : ℚ)⟩ (lam2Raw fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(97030263675623 / 100000000000000 : ℚ), (19406057748189 / 20000000000000 : ℚ)⟩ (m00D fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(-83546418160623 / 100000000000000 : ℚ), (-83546402249247 / 100000000000000 : ℚ)⟩ (m01D fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(593942251811 / 20000000000000 : ℚ), (2969736324377 / 100000000000000 : ℚ)⟩ (m10D fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(-1878936250807 / 50000000000000 : ℚ), (-3756628937089 / 100000000000000 : ℚ)⟩ (m11D fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(46900649035061 / 50000000000000 : ℚ), (73282301393 / 78125000000 : ℚ)⟩ (zfacD fn23Params a1 a2) ∧
    Iv.mem ⟨(5253250806367 / 6250000000000 : ℚ), (10506556648457 / 12500000000000 : ℚ)⟩ (detQ1Raw fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(47013408570377 / 100000000000000 : ℚ), (4701495149181 / 10000000000000 : ℚ)⟩ (denom1Raw fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(212698294535983 / 100000000000000 : ℚ), (212705275028729 / 100000000000000 : ℚ)⟩ (h1D fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(-14251718656767 / 100000000000000 : ℚ), (-1781390473777 / 12500000000000 : ℚ)⟩ (ht0D fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(-15184081824241 / 100000000000000 : ℚ), (-15182560122307 / 100000000000000 : ℚ)⟩ (ht1D fn23Params a1 a2 a3) := by
  have ⟨hda2_, hda3_, htau1_, htau2_, htau3_, hti1_, hti2_, hti3_, hkap_⟩ := s1r_s1 a1 a2 a3 ha1 ha2 ha3
  have hda2 : Iv.mem ⟨(2888488965047 / 100000000000000 : ℚ), (2888508965047 / 100000000000000 : ℚ)⟩ (da2D fn23Params a1 a2) := hda2_
  have hda3 : Iv.mem ⟨(68970904621 / 2500000000000 : ℚ), (2758856184841 / 100000000000000 : ℚ)⟩ (da3D fn23Params a2 a3) := hda3_
  have htau1 : Iv.mem ⟨(3365814322139 / 12500000000000 : ℚ), (13463257288557 / 50000000000000 : ℚ)⟩ (tau1D fn23Params a1) := htau1_
  have htau2 : Iv.mem ⟨(13546690973567 / 50000000000000 : ℚ), (13546692128969 / 50000000000000 : ℚ)⟩ (tau2D fn23Params a1 a2) := htau2_
  have htau3 : Iv.mem ⟨(6811401372257 / 25000000000000 : ℚ), (212856328179 / 781250000000 : ℚ)⟩ (tau3D fn23Params a1 a2 a3) := htau3_
  have hti1 : Iv.mem ⟨(4615814322139 / 12500000000000 : ℚ), (18463257288557 / 50000000000000 : ℚ)⟩ (ti1D fn23Params a1) := hti1_
  have hti2 : Iv.mem ⟨(18546690973567 / 50000000000000 : ℚ), (18546692128969 / 50000000000000 : ℚ)⟩ (ti2D fn23Params a1 a2) := hti2_
  have hti3 : Iv.mem ⟨(9311401372257 / 25000000000000 : ℚ), (290981328179 / 781250000000 : ℚ)⟩ (ti3D fn23Params a1 a2 a3) := hti3_
  have hkap : Iv.mem ⟨(1862280274451 / 50000000000000 : ℚ), (931140250173 / 25000000000000 : ℚ)⟩ (kapD fn23Params a1 a2 a3) := hkap_
  have ⟨haE1_, haP3_, hp3r_, hlam3_, hV3_, hcu_, hcv_⟩ := s1r_s2 a3 (da3D fn23Params a2 a3) (tau3D fn23Params a1 a2 a3) (ti1D fn23Params a1) (ti3D fn23Params a1 a2 a3) (kapD fn23Params a1 a2 a3) ha3 hda3 htau3 hti1 hti3 hkap
  have haE1 : Iv.mem ⟨(13540406012483 / 50000000000000 : ℚ), (3385101503121 / 12500000000000 : ℚ)⟩ (aE1Raw fn23Params a1) := haE1_
  have haP3 : Iv.mem ⟨(26848801773267 / 100000000000000 : ℚ), (13424402515011 / 50000000000000 : ℚ)⟩ (aP3Raw fn23Params a1 a2 a3) := haP3_
  have hp3r : Iv.mem ⟨(92829335832497 / 100000000000000 : ℚ), (92829353511803 / 100000000000000 : ℚ)⟩ (p3rD fn23Params a1 a2 a3) := hp3r_
  have hlam3 : Iv.mem ⟨(26910906085821 / 25000000000000 : ℚ), (10764375253389 / 10000000000000 : ℚ)⟩ (lam3Raw fn23Params a1 a2 a3) := hlam3_
  have hV3 : Iv.mem ⟨(34811002064959 / 12500000000000 : ℚ), (278488051513213 / 100000000000000 : ℚ)⟩ (V3D fn23Params a1 a2 a3) := hV3_
  have hcu : Iv.mem ⟨(-92829463363553 / 100000000000000 : ℚ), (-92829225980751 / 100000000000000 : ℚ)⟩ (cuD fn23Params a1 a2 a3) := hcu_
  have hcv : Iv.mem ⟨(-2561031391361 / 100000000000000 : ℚ), (-2561006276463 / 100000000000000 : ℚ)⟩ (cvD fn23Params a1 a2 a3) := hcv_
  have ⟨hdetS2_, hh200_, hh201_, hh211_⟩ := s1r_s3 (da3D fn23Params a2 a3) (ti2D fn23Params a1 a2) (lam3Raw fn23Params a1 a2 a3) (V3D fn23Params a1 a2 a3) (cuD fn23Params a1 a2 a3) (cvD fn23Params a1 a2 a3) hda3 hti2 hlam3 hV3 hcu hcv
  have hdetS2 : Iv.mem ⟨(10125378136891 / 6250000000000 : ℚ), (6480273974513 / 4000000000000 : ℚ)⟩ (detS2Raw fn23Params a1 a2 a3) := hdetS2_
  have hh200 : Iv.mem ⟨(2244253322279 / 6250000000000 : ℚ), (35908317951961 / 100000000000000 : ℚ)⟩ (h200D fn23Params a1 a2 a3) := hh200_
  have hh201 : Iv.mem ⟨(30966225833869 / 100000000000000 : ℚ), (6193299299407 / 20000000000000 : ℚ)⟩ (h201D fn23Params a1 a2 a3) := hh201_
  have hh211 : Iv.mem ⟨(49650857524787 / 25000000000000 : ℚ), (198604569573627 / 100000000000000 : ℚ)⟩ (h211Raw fn23Params a1 a2 a3) := hh211_
  have ⟨haP2_, hp2r_, hlam2_⟩ := s1r_s4 a2 (da2D fn23Params a1 a2) (tau2D fn23Params a1 a2) (p3rD fn23Params a1 a2 a3) (h201D fn23Params a1 a2 a3) (h211Raw fn23Params a1 a2 a3) ha2 hda2 htau2 hp3r hh201 hh211
  have haP2 : Iv.mem ⟨(12689942776723 / 50000000000000 : ℚ), (25380224983873 / 100000000000000 : ℚ)⟩ (aP2Raw fn23Params a1 a2 a3) := haP2_
  have hp2r : Iv.mem ⟨(5456440443607 / 6250000000000 : ℚ), (87304274750861 / 100000000000000 : ℚ)⟩ (p2rD fn23Params a1 a2 a3) := hp2r_
  have hlam2 : Iv.mem ⟨(51606912017727 / 50000000000000 : ℚ), (51607617793947 / 50000000000000 : ℚ)⟩ (lam2Raw fn23Params a1 a2 a3) := hlam2_
  have ⟨hm00_, hm01_, hm10_, hm11_, hkud_, hkvd_, hzfac_⟩ := s1r_s5 a2 (da2D fn23Params a1 a2) (da3D fn23Params a2 a3) (tau2D fn23Params a1 a2) (ti2D fn23Params a1 a2) (lam3Raw fn23Params a1 a2 a3) (p3rD fn23Params a1 a2 a3) (p2rD fn23Params a1 a2 a3) ha2 hda2 hda3 htau2 hti2 hlam3 hp3r hp2r
  have hm00 : Iv.mem ⟨(97030263675623 / 100000000000000 : ℚ), (19406057748189 / 20000000000000 : ℚ)⟩ (m00D fn23Params a1 a2 a3) := hm00_
  have hm01 : Iv.mem ⟨(-83546418160623 / 100000000000000 : ℚ), (-83546402249247 / 100000000000000 : ℚ)⟩ (m01D fn23Params a1 a2 a3) := hm01_
  have hm10 : Iv.mem ⟨(593942251811 / 20000000000000 : ℚ), (2969736324377 / 100000000000000 : ℚ)⟩ (m10D fn23Params a1 a2 a3) := hm10_
  have hm11 : Iv.mem ⟨(-1878936250807 / 50000000000000 : ℚ), (-3756628937089 / 100000000000000 : ℚ)⟩ (m11D fn23Params a1 a2 a3) := hm11_
  have hkud : Iv.mem ⟨(-5748470207323 / 100000000000000 : ℚ), (-287410597251 / 5000000000000 : ℚ)⟩ (kudD fn23Params a1 a2) := hkud_
  have hkvd : Iv.mem ⟨(-41511269323 / 25000000000000 : ℚ), (-166036467719 / 100000000000000 : ℚ)⟩ (kvdD fn23Params a1 a2) := hkvd_
  have hzfac : Iv.mem ⟨(46900649035061 / 50000000000000 : ℚ), (73282301393 / 78125000000 : ℚ)⟩ (zfacD fn23Params a1 a2) := hzfac_
  have ⟨hc00_, hc01_, hc10_, hc11_⟩ := s1r_s6 (da2D fn23Params a1 a2) (m00D fn23Params a1 a2 a3) (m01D fn23Params a1 a2 a3) (m10D fn23Params a1 a2 a3) (m11D fn23Params a1 a2 a3) (kudD fn23Params a1 a2) (kvdD fn23Params a1 a2) (zfacD fn23Params a1 a2) hda2 hm00 hm01 hm10 hm11 hkud hkvd hzfac
  have hc00 : Iv.mem ⟨(-484954207053 / 20000000000000 : ℚ), (-303093172961 / 12500000000000 : ℚ)⟩ (c00D fn23Params a1 a2 a3) := hc00_
  have hc01 : Iv.mem ⟨(-1311647216071 / 1562500000000 : ℚ), (-16789023001513 / 20000000000000 : ℚ)⟩ (c01D fn23Params a1 a2 a3) := hc01_
  have hc10 : Iv.mem ⟨(-53374581933 / 50000000000000 : ℚ), (-106714416151 / 100000000000000 : ℚ)⟩ (c10D fn23Params a1 a2 a3) := hc10_
  have hc11 : Iv.mem ⟨(-115489043349 / 3125000000000 : ℚ), (-461809000499 / 12500000000000 : ℚ)⟩ (c11D fn23Params a1 a2 a3) := hc11_
  have ⟨hq00_, hq01_, hq11_, hdetQ1_⟩ := s1r_s7 (ti1D fn23Params a1) (h200D fn23Params a1 a2 a3) (h201D fn23Params a1 a2 a3) (h211Raw fn23Params a1 a2 a3) (c00D fn23Params a1 a2 a3) (c01D fn23Params a1 a2 a3) (c10D fn23Params a1 a2 a3) (c11D fn23Params a1 a2 a3) hti1 hh200 hh201 hh211 hc00 hc01 hc10 hc11
  have hq00 : Iv.mem ⟨(18474727513233 / 50000000000000 : ℚ), (18474728165117 / 50000000000000 : ℚ)⟩ (q00D fn23Params a1 a2 a3) := hq00_
  have hq01 : Iv.mem ⟨(397101211617 / 50000000000000 : ℚ), (794242060401 / 100000000000000 : ℚ)⟩ (q01D fn23Params a1 a2 a3) := hq01_
  have hq11 : Iv.mem ⟨(113747714338641 / 50000000000000 : ℚ), (113748305267707 / 50000000000000 : ℚ)⟩ (q11D fn23Params a1 a2 a3) := hq11_
  have hdetQ1 : Iv.mem ⟨(5253250806367 / 6250000000000 : ℚ), (10506556648457 / 12500000000000 : ℚ)⟩ (detQ1Raw fn23Params a1 a2 a3) := hdetQ1_
  have ⟨hbq0_, hbq1_, hdenom1_, hh1_⟩ := s1r_s8 (da2D fn23Params a1 a2) (lam2Raw fn23Params a1 a2 a3) (q00D fn23Params a1 a2 a3) (q01D fn23Params a1 a2 a3) (q11D fn23Params a1 a2 a3) (detQ1Raw fn23Params a1 a2 a3) hda2 hlam2 hq00 hq01 hq11 hdetQ1
  have hbq0 : Iv.mem ⟨(7093888978877 / 100000000000000 : ℚ), (7094196299191 / 100000000000000 : ℚ)⟩ (bq0D fn23Params a1 a2 a3) := hbq0_
  have hbq1 : Iv.mem ⟨(45344620725647 / 100000000000000 : ℚ), (2267274118061 / 5000000000000 : ℚ)⟩ (bq1D fn23Params a1 a2 a3) := hbq1_
  have hdenom1 : Iv.mem ⟨(47013408570377 / 100000000000000 : ℚ), (4701495149181 / 10000000000000 : ℚ)⟩ (denom1Raw fn23Params a1 a2 a3) := hdenom1_
  have hh1 : Iv.mem ⟨(212698294535983 / 100000000000000 : ℚ), (212705275028729 / 100000000000000 : ℚ)⟩ (h1D fn23Params a1 a2 a3) := hh1_
  have ⟨hht0_, hht1_⟩ := s1r_s9 (h200D fn23Params a1 a2 a3) (h201D fn23Params a1 a2 a3) (h211Raw fn23Params a1 a2 a3) (c00D fn23Params a1 a2 a3) (c01D fn23Params a1 a2 a3) (c10D fn23Params a1 a2 a3) (c11D fn23Params a1 a2 a3) (bq0D fn23Params a1 a2 a3) (bq1D fn23Params a1 a2 a3) hh200 hh201 hh211 hc00 hc01 hc10 hc11 hbq0 hbq1
  have hht0 : Iv.mem ⟨(-14251718656767 / 100000000000000 : ℚ), (-1781390473777 / 12500000000000 : ℚ)⟩ (ht0D fn23Params a1 a2 a3) := hht0_
  have hht1 : Iv.mem ⟨(-15184081824241 / 100000000000000 : ℚ), (-15182560122307 / 100000000000000 : ℚ)⟩ (ht1D fn23Params a1 a2 a3) := hht1_
  exact ⟨hda2, htau1, htau2, haE1, haP3, hlam3, hdetS2, hh211, haP2, hp2r, hlam2, hm00, hm01, hm10, hm11, hzfac, hdetQ1, hdenom1, hh1, hht0, hht1⟩

set_option maxHeartbeats 800000 in
private lemma s1r_s10 (a1 : ℝ) (da2 : ℝ) (tau1 : ℝ) (tau2 : ℝ) (zfac : ℝ) (lam2 : ℝ) (aE1 : ℝ) (h1 : ℝ) (m00 : ℝ) (m01 : ℝ) (m10 : ℝ) (m11 : ℝ) (ht0 : ℝ) (ht1 : ℝ)
    (hi_a1 : Iv.mem ⟨(14545839 / 50000000 : ℚ), (14545839 / 50000000 : ℚ)⟩ a1)
    (hi_da2 : Iv.mem ⟨(2888488965047 / 100000000000000 : ℚ), (2888508965047 / 100000000000000 : ℚ)⟩ da2)
    (hi_tau1 : Iv.mem ⟨(3365814322139 / 12500000000000 : ℚ), (13463257288557 / 50000000000000 : ℚ)⟩ tau1)
    (hi_tau2 : Iv.mem ⟨(13546690973567 / 50000000000000 : ℚ), (13546692128969 / 50000000000000 : ℚ)⟩ tau2)
    (hi_zfac : Iv.mem ⟨(46900649035061 / 50000000000000 : ℚ), (73282301393 / 78125000000 : ℚ)⟩ zfac)
    (hi_lam2 : Iv.mem ⟨(51606912017727 / 50000000000000 : ℚ), (51607617793947 / 50000000000000 : ℚ)⟩ lam2)
    (hi_aE1 : Iv.mem ⟨(13540406012483 / 50000000000000 : ℚ), (3385101503121 / 12500000000000 : ℚ)⟩ aE1)
    (hi_h1 : Iv.mem ⟨(212698294535983 / 100000000000000 : ℚ), (212705275028729 / 100000000000000 : ℚ)⟩ h1)
    (hi_m00 : Iv.mem ⟨(97030263675623 / 100000000000000 : ℚ), (19406057748189 / 20000000000000 : ℚ)⟩ m00)
    (hi_m01 : Iv.mem ⟨(-83546418160623 / 100000000000000 : ℚ), (-83546402249247 / 100000000000000 : ℚ)⟩ m01)
    (hi_m10 : Iv.mem ⟨(593942251811 / 20000000000000 : ℚ), (2969736324377 / 100000000000000 : ℚ)⟩ m10)
    (hi_m11 : Iv.mem ⟨(-1878936250807 / 50000000000000 : ℚ), (-3756628937089 / 100000000000000 : ℚ)⟩ m11)
    (hi_ht0 : Iv.mem ⟨(-14251718656767 / 100000000000000 : ℚ), (-1781390473777 / 12500000000000 : ℚ)⟩ ht0)
    (hi_ht1 : Iv.mem ⟨(-15184081824241 / 100000000000000 : ℚ), (-15182560122307 / 100000000000000 : ℚ)⟩ ht1) :
    Iv.mem ⟨(2884313 / 100000000000000 : ℚ), (2134712693 / 100000000000000 : ℚ)⟩ (a1 - (((3 : ℝ) * aE1) * (h1 * ((lam2 * da2) - ((((m00 * (tau1 * (tau2⁻¹))) + (m01 * (zfac * da2))) * ht0) + (((m10 * (tau1 * (tau2⁻¹))) + (m11 * (zfac * da2))) * ht1)))))) := by
  have h_c1 : Iv.mem ⟨(3 : ℚ), (3 : ℚ)⟩ (3 : ℝ) := Iv.mem_pt_r (3 : ℚ) (3 : ℝ) (by push_cast; norm_num)
  have h_i1 : Iv.mem ⟨(46136724305077 / 12500000000000 : ℚ), (73818765184151 / 20000000000000 : ℚ)⟩ (tau2⁻¹) := Iv.mem_inv_pos_b hi_tau2 (by norm_num) (by norm_num) (by norm_num)
  have h_m2 : Iv.mem ⟨(24846023590817 / 25000000000000 : ℚ), (4969205141989 / 5000000000000 : ℚ)⟩ (tau1 * (tau2⁻¹)) := Iv.mem_mul_pp hi_tau1 h_i1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m3 : Iv.mem ⟨(1354720071913 / 50000000000000 : ℚ), (1354730141139 / 50000000000000 : ℚ)⟩ (zfac * da2) := Iv.mem_mul_pp hi_zfac hi_da2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m4 : Iv.mem ⟨(24108162203077 / 25000000000000 : ℚ), (96432681948037 / 100000000000000 : ℚ)⟩ (m00 * (tau1 * (tau2⁻¹))) := Iv.mem_mul_pp hi_m00 h_m2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m5 : Iv.mem ⟨(-141478563583 / 6250000000000 : ℚ), (-2263639761263 / 100000000000000 : ℚ)⟩ (m01 * (zfac * da2)) := Iv.mem_mul_np hi_m01 h_m3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a6 : Iv.mem ⟨(4708449589749 / 5000000000000 : ℚ), (47084521093387 / 50000000000000 : ℚ)⟩ ((m00 * (tau1 * (tau2⁻¹))) + (m01 * (zfac * da2))) := Iv.mem_add_b h_m4 h_m5 (by norm_num) (by norm_num)
  have h_m7 : Iv.mem ⟨(590284128003 / 20000000000000 : ℚ), (295144580269 / 10000000000000 : ℚ)⟩ (m10 * (tau1 * (tau2⁻¹))) := Iv.mem_mul_pp hi_m10 h_m2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m8 : Iv.mem ⟨(-10181806289 / 10000000000000 : ℚ), (-25445903119 / 25000000000000 : ℚ)⟩ (m11 * (zfac * da2)) := Iv.mem_mul_np hi_m11 h_m3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a9 : Iv.mem ⟨(22796820617 / 800000000000 : ℚ), (1424831095107 / 50000000000000 : ℚ)⟩ ((m10 * (tau1 * (tau2⁻¹))) + (m11 * (zfac * da2))) := Iv.mem_add_b h_m7 h_m8 (by norm_num) (by norm_num)
  have h_m10 : Iv.mem ⟨(2981319917667 / 100000000000000 : ℚ), (2981381333251 / 100000000000000 : ℚ)⟩ (lam2 * da2) := Iv.mem_mul_pp hi_lam2 hi_da2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m11 : Iv.mem ⟨(-1677588369279 / 12500000000000 : ℚ), (-134201395927 / 1000000000000 : ℚ)⟩ (((m00 * (tau1 * (tau2⁻¹))) + (m01 * (zfac * da2))) * ht0) := Iv.mem_mul_pn h_a6 hi_ht0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m12 : Iv.mem ⟨(-432695038677 / 100000000000000 : ℚ), (-216321312259 / 50000000000000 : ℚ)⟩ (((m10 * (tau1 * (tau2⁻¹))) + (m11 * (zfac * da2))) * ht1) := Iv.mem_mul_pn h_a9 hi_ht1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a13 : Iv.mem ⟨(-13853401992909 / 100000000000000 : ℚ), (-6926391108609 / 50000000000000 : ℚ)⟩ ((((m00 * (tau1 * (tau2⁻¹))) + (m01 * (zfac * da2))) * ht0) + (((m10 * (tau1 * (tau2⁻¹))) + (m11 * (zfac * da2))) * ht1)) := Iv.mem_add_b h_m11 h_m12 (by norm_num) (by norm_num)
  have h_s14 : Iv.mem ⟨(3366820426977 / 20000000000000 : ℚ), (210434791577 / 1250000000000 : ℚ)⟩ ((lam2 * da2) - ((((m00 * (tau1 * (tau2⁻¹))) + (m01 * (zfac * da2))) * ht0) + (((m10 * (tau1 * (tau2⁻¹))) + (m11 * (zfac * da2))) * ht1))) := Iv.mem_sub_b h_m10 h_a13 (by norm_num) (by norm_num)
  have h_m15 : Iv.mem ⟨(7161169628269 / 20000000000000 : ℚ), (22380295109 / 62500000000 : ℚ)⟩ (h1 * ((lam2 * da2) - ((((m00 * (tau1 * (tau2⁻¹))) + (m01 * (zfac * da2))) * ht0) + (((m10 * (tau1 * (tau2⁻¹))) + (m11 * (zfac * da2))) * ht1)))) := Iv.mem_mul_pp hi_h1 h_s14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m16 : Iv.mem ⟨(40621218037449 / 50000000000000 : ℚ), (10155304509363 / 12500000000000 : ℚ)⟩ ((3 : ℝ) * aE1) := Iv.mem_mul_pp h_c1 hi_aE1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m17 : Iv.mem ⟨(29089543287307 / 100000000000000 : ℚ), (29091675115687 / 100000000000000 : ℚ)⟩ (((3 : ℝ) * aE1) * (h1 * ((lam2 * da2) - ((((m00 * (tau1 * (tau2⁻¹))) + (m01 * (zfac * da2))) * ht0) + (((m10 * (tau1 * (tau2⁻¹))) + (m11 * (zfac * da2))) * ht1))))) := Iv.mem_mul_pp h_m16 h_m15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s18 : Iv.mem ⟨(2884313 / 100000000000000 : ℚ), (2134712693 / 100000000000000 : ℚ)⟩ (a1 - (((3 : ℝ) * aE1) * (h1 * ((lam2 * da2) - ((((m00 * (tau1 * (tau2⁻¹))) + (m01 * (zfac * da2))) * ht0) + (((m10 * (tau1 * (tau2⁻¹))) + (m11 * (zfac * da2))) * ht1)))))) := Iv.mem_sub_b hi_a1 h_m17 (by norm_num) (by norm_num)
  exact h_s18

set_option maxHeartbeats 800000 in
private lemma s1_right_r1_pos (a2 a3 : ℝ)
    (ha2 : Iv.mem ⟨(29070999165047 / 100000000000000 : ℚ), (29071019165047 / 100000000000000 : ℚ)⟩ a2)
    (ha3 : Iv.mem ⟨(28922753433383 / 100000000000000 : ℚ), (28922755433383 / 100000000000000 : ℚ)⟩ a3) :
    0 < r1Raw fn23Params (14545839 / 50000000 : ℚ) a2 a3 := by
  have ha1 : Iv.mem ⟨(14545839 / 50000000 : ℚ), (14545839 / 50000000 : ℚ)⟩ ((14545839 / 50000000 : ℚ) : ℝ) := Iv.mem_pt _
  have ⟨hda2, htau1, htau2, haE1, _, _, _, _, _, _, hlam2, hm00, hm01, hm10, hm11, hzfac, _, _, hh1, hht0, hht1⟩ :=
    s1r_chain _ a2 a3 ha1 ha2 ha3
  have hr1 := s1r_s10 ((14545839 / 50000000 : ℚ) : ℝ) (da2D fn23Params ((14545839 / 50000000 : ℚ) : ℝ) a2) (tau1D fn23Params ((14545839 / 50000000 : ℚ) : ℝ)) (tau2D fn23Params ((14545839 / 50000000 : ℚ) : ℝ) a2) (zfacD fn23Params ((14545839 / 50000000 : ℚ) : ℝ) a2) (lam2Raw fn23Params ((14545839 / 50000000 : ℚ) : ℝ) a2 a3) (aE1Raw fn23Params ((14545839 / 50000000 : ℚ) : ℝ)) (h1D fn23Params ((14545839 / 50000000 : ℚ) : ℝ) a2 a3) (m00D fn23Params ((14545839 / 50000000 : ℚ) : ℝ) a2 a3) (m01D fn23Params ((14545839 / 50000000 : ℚ) : ℝ) a2 a3) (m10D fn23Params ((14545839 / 50000000 : ℚ) : ℝ) a2 a3) (m11D fn23Params ((14545839 / 50000000 : ℚ) : ℝ) a2 a3) (ht0D fn23Params ((14545839 / 50000000 : ℚ) : ℝ) a2 a3) (ht1D fn23Params ((14545839 / 50000000 : ℚ) : ℝ) a2 a3) ha1 hda2 htau1 htau2 hzfac hlam2 haE1 hh1 hm00 hm01 hm10 hm11 hht0 hht1
  unfold r1Raw w0D qb00D qb10D g00D g10D
  rw [show fn23Params.γ = (3 : ℝ) by rfl]
  exact lt_of_lt_of_le (by norm_num) hr1.1

set_option maxHeartbeats 800000 in
private lemma s1p_s1 (a1 : ℝ) (a2 : ℝ) (a3 : ℝ)
    (hi_a1 : Iv.mem ⟨(14544839 / 50000000 : ℚ), (14545839 / 50000000 : ℚ)⟩ a1)
    (hi_a2 : Iv.mem ⟨(5814007 / 20000000 : ℚ), (5814407 / 20000000 : ℚ)⟩ a2)
    (hi_a3 : Iv.mem ⟨(3615223 / 12500000 : ℚ), (3615473 / 12500000 : ℚ)⟩ a3) :
    Iv.mem ⟨(1804703 / 62500000 : ℚ), (903539 / 31250000 : ℚ)⟩ (a2 - ((9 / 10 : ℝ) * a1)) ∧
    Iv.mem ⟨(1102781 / 40000000 : ℚ), (1104301 / 40000000 : ℚ)⟩ (a3 - ((9 / 10 : ℝ) * a2)) ∧
    Iv.mem ⟨(3365523415359 / 12500000000000 : ℚ), (13463257288557 / 50000000000000 : ℚ)⟩ ((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) ∧
    Iv.mem ⟨(6772735828071 / 25000000000000 : ℚ), (3386713719887 / 12500000000000 : ℚ)⟩ (((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) ∧
    Iv.mem ⟨(6810739763507 / 25000000000000 : ℚ), (13623072423211 / 50000000000000 : ℚ)⟩ ((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * a2)) ^ 2))) ∧
    Iv.mem ⟨(4615523415359 / 12500000000000 : ℚ), (18463257288557 / 50000000000000 : ℚ)⟩ (((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + (1 / 10 : ℝ)) ∧
    Iv.mem ⟨(9272735828071 / 25000000000000 : ℚ), (4636713719887 / 12500000000000 : ℚ)⟩ ((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + (1 / 10 : ℝ)) ∧
    Iv.mem ⟨(9310739763507 / 25000000000000 : ℚ), (18623072423211 / 50000000000000 : ℚ)⟩ (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ)) ∧
    Iv.mem ⟨(1862147952701 / 50000000000000 : ℚ), (3724614484643 / 100000000000000 : ℚ)⟩ ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) := by
  have h_c1 : Iv.mem ⟨(1 / 10 : ℚ), (1 / 10 : ℚ)⟩ (1 / 10 : ℝ) := Iv.mem_pt_r (1 / 10 : ℚ) (1 / 10 : ℝ) (by push_cast; norm_num)
  have h_c2 : Iv.mem ⟨(2 : ℚ), (2 : ℚ)⟩ (2 : ℝ) := Iv.mem_pt_r (2 : ℚ) (2 : ℝ) (by push_cast; norm_num)
  have h_c3 : Iv.mem ⟨(10 : ℚ), (10 : ℚ)⟩ (10 : ℝ) := Iv.mem_pt_r (10 : ℚ) (10 : ℝ) (by push_cast; norm_num)
  have h_c4 : Iv.mem ⟨(9 / 10 : ℚ), (9 / 10 : ℚ)⟩ (9 / 10 : ℝ) := Iv.mem_pt_r (9 / 10 : ℚ) (9 / 10 : ℝ) (by push_cast; norm_num)
  have h_m1 : Iv.mem ⟨(130903551 / 500000000 : ℚ), (130912551 / 500000000 : ℚ)⟩ ((9 / 10 : ℝ) * a1) := Iv.mem_mul_pp h_c4 hi_a1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s2 : Iv.mem ⟨(1804703 / 62500000 : ℚ), (903539 / 31250000 : ℚ)⟩ (a2 - ((9 / 10 : ℝ) * a1)) := Iv.mem_sub_b hi_a2 h_m1 (by norm_num) (by norm_num)
  have h_m3 : Iv.mem ⟨(52326063 / 200000000 : ℚ), (52329663 / 200000000 : ℚ)⟩ ((9 / 10 : ℝ) * a2) := Iv.mem_mul_pp h_c4 hi_a2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s4 : Iv.mem ⟨(1102781 / 40000000 : ℚ), (1104301 / 40000000 : ℚ)⟩ (a3 - ((9 / 10 : ℝ) * a2)) := Iv.mem_sub_b hi_a3 h_m3 (by norm_num) (by norm_num)
  have h_q5 : Iv.mem ⟨(2115523415359 / 25000000000000 : ℚ), (8463257288557 / 100000000000000 : ℚ)⟩ (a1 ^ 2) := Iv.mem_sq_nn hi_a1 (by norm_num) (by norm_num) (by norm_num)
  have h_m6 : Iv.mem ⟨(2115523415359 / 12500000000000 : ℚ), (8463257288557 / 50000000000000 : ℚ)⟩ ((2 : ℝ) * (a1 ^ 2)) := Iv.mem_mul_pp h_c2 h_q5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a7 : Iv.mem ⟨(3365523415359 / 12500000000000 : ℚ), (13463257288557 / 50000000000000 : ℚ)⟩ ((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) := Iv.mem_add_b h_c1 h_m6 (by norm_num) (by norm_num)
  have h_q8 : Iv.mem ⟨(41688997353 / 50000000000000 : ℚ), (83597590991 / 100000000000000 : ℚ)⟩ ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2) := Iv.mem_sq_nn h_s2 (by norm_num) (by norm_num) (by norm_num)
  have h_m9 : Iv.mem ⟨(41688997353 / 25000000000000 : ℚ), (83597590991 / 50000000000000 : ℚ)⟩ ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2)) := Iv.mem_mul_pp h_c2 h_q8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a10 : Iv.mem ⟨(6772735828071 / 25000000000000 : ℚ), (3386713719887 / 12500000000000 : ℚ)⟩ (((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) := Iv.mem_add_b h_a7 h_m9 (by norm_num) (by norm_num)
  have h_q11 : Iv.mem ⟨(9500983859 / 12500000000000 : ℚ), (76217543663 / 100000000000000 : ℚ)⟩ ((a3 - ((9 / 10 : ℝ) * a2)) ^ 2) := Iv.mem_sq_nn h_s4 (by norm_num) (by norm_num) (by norm_num)
  have h_m12 : Iv.mem ⟨(9500983859 / 6250000000000 : ℚ), (76217543663 / 50000000000000 : ℚ)⟩ ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * a2)) ^ 2)) := Iv.mem_mul_pp h_c2 h_q11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a13 : Iv.mem ⟨(6810739763507 / 25000000000000 : ℚ), (13623072423211 / 50000000000000 : ℚ)⟩ ((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * a2)) ^ 2))) := Iv.mem_add_b h_a10 h_m12 (by norm_num) (by norm_num)
  have h_a14 : Iv.mem ⟨(4615523415359 / 12500000000000 : ℚ), (18463257288557 / 50000000000000 : ℚ)⟩ (((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + (1 / 10 : ℝ)) := Iv.mem_add_b h_a7 h_c1 (by norm_num) (by norm_num)
  have h_a15 : Iv.mem ⟨(9272735828071 / 25000000000000 : ℚ), (4636713719887 / 12500000000000 : ℚ)⟩ ((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + (1 / 10 : ℝ)) := Iv.mem_add_b h_a10 h_c1 (by norm_num) (by norm_num)
  have h_a16 : Iv.mem ⟨(9310739763507 / 25000000000000 : ℚ), (18623072423211 / 50000000000000 : ℚ)⟩ (((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ)) := Iv.mem_add_b h_a13 h_c1 (by norm_num) (by norm_num)
  have h_i17 : Iv.mem ⟨(1 / 10 : ℚ), (1 / 10 : ℚ)⟩ ((10 : ℝ)⁻¹) := Iv.mem_inv_pos_b h_c3 (by norm_num) (by norm_num) (by norm_num)
  have h_m18 : Iv.mem ⟨(1862147952701 / 50000000000000 : ℚ), (3724614484643 / 100000000000000 : ℚ)⟩ ((((((1 / 10 : ℝ) + ((2 : ℝ) * (a1 ^ 2))) + ((2 : ℝ) * ((a2 - ((9 / 10 : ℝ) * a1)) ^ 2))) + ((2 : ℝ) * ((a3 - ((9 / 10 : ℝ) * a2)) ^ 2))) + (1 / 10 : ℝ)) * ((10 : ℝ)⁻¹)) := Iv.mem_mul_pp h_a16 h_i17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h_s2, h_s4, h_a7, h_a10, h_a13, h_a14, h_a15, h_a16, h_m18⟩

set_option maxHeartbeats 800000 in
private lemma s1p_s2 (a3 : ℝ) (da3 : ℝ) (tau3 : ℝ) (ti1 : ℝ) (ti3 : ℝ) (kap : ℝ)
    (hi_a3 : Iv.mem ⟨(3615223 / 12500000 : ℚ), (3615473 / 12500000 : ℚ)⟩ a3)
    (hi_da3 : Iv.mem ⟨(1102781 / 40000000 : ℚ), (1104301 / 40000000 : ℚ)⟩ da3)
    (hi_tau3 : Iv.mem ⟨(6810739763507 / 25000000000000 : ℚ), (13623072423211 / 50000000000000 : ℚ)⟩ tau3)
    (hi_ti1 : Iv.mem ⟨(4615523415359 / 12500000000000 : ℚ), (18463257288557 / 50000000000000 : ℚ)⟩ ti1)
    (hi_ti3 : Iv.mem ⟨(9310739763507 / 25000000000000 : ℚ), (18623072423211 / 50000000000000 : ℚ)⟩ ti3)
    (hi_kap : Iv.mem ⟨(1862147952701 / 50000000000000 : ℚ), (3724614484643 / 100000000000000 : ℚ)⟩ kap) :
    Iv.mem ⟨(13540406012483 / 50000000000000 : ℚ), (27082518871867 / 100000000000000 : ℚ)⟩ ((1 / 10 : ℝ) * (ti1⁻¹)) ∧
    Iv.mem ⟨(1342420811769 / 5000000000000 : ℚ), (26850712870299 / 100000000000000 : ℚ)⟩ ((1 / 10 : ℝ) * (ti3⁻¹)) ∧
    Iv.mem ⟨(9282470175887 / 10000000000000 : ℚ), (23209765405809 / 25000000000000 : ℚ)⟩ (((1 / 10 : ℝ) * (ti3⁻¹)) * (a3⁻¹)) ∧
    Iv.mem ⟨(53814099316219 / 50000000000000 : ℚ), (53832580816821 / 50000000000000 : ℚ)⟩ ((((1 / 10 : ℝ) * (ti3⁻¹)) * (a3⁻¹)) + (((((1 : ℝ) - ((1 / 10 : ℝ) * (ti3⁻¹))) * da3) * (2 : ℝ)) * (tau3⁻¹))) ∧
    Iv.mem ⟨(278483307018997 / 100000000000000 : ℚ), (278507984110959 / 100000000000000 : ℚ)⟩ (((1 : ℝ) + kap) * (ti3⁻¹)) ∧
    Iv.mem ⟨(-2901912499419 / 3125000000000 : ℚ), (-46401282047873 / 50000000000000 : ℚ)⟩ ((((2 : ℝ) * da3) * (ti3⁻¹)) - ((((1 / 10 : ℝ) * (ti3⁻¹)) * (a3⁻¹)) + (((((1 : ℝ) - ((1 / 10 : ℝ) * (ti3⁻¹))) * da3) * (2 : ℝ)) * (tau3⁻¹)))) ∧
    Iv.mem ⟨(-2563667900017 / 100000000000000 : ℚ), (-2558522610901 / 100000000000000 : ℚ)⟩ (((((2 : ℝ) * da3) * (ti3⁻¹)) - ((((1 / 10 : ℝ) * (ti3⁻¹)) * (a3⁻¹)) + (((((1 : ℝ) - ((1 / 10 : ℝ) * (ti3⁻¹))) * da3) * (2 : ℝ)) * (tau3⁻¹)))) * da3) := by
  have h_c1 : Iv.mem ⟨(1 / 10 : ℚ), (1 / 10 : ℚ)⟩ (1 / 10 : ℝ) := Iv.mem_pt_r (1 / 10 : ℚ) (1 / 10 : ℝ) (by push_cast; norm_num)
  have h_c2 : Iv.mem ⟨(2 : ℚ), (2 : ℚ)⟩ (2 : ℝ) := Iv.mem_pt_r (2 : ℚ) (2 : ℝ) (by push_cast; norm_num)
  have h_c3 : Iv.mem ⟨(1 : ℚ), (1 : ℚ)⟩ (1 : ℝ) := Iv.mem_pt_r (1 : ℚ) (1 : ℝ) (by push_cast; norm_num)
  have h_i1 : Iv.mem ⟨(135404060124831 / 50000000000000 : ℚ), (135412594359331 / 50000000000000 : ℚ)⟩ (ti1⁻¹) := Iv.mem_inv_pos_b hi_ti1 (by norm_num) (by norm_num) (by norm_num)
  have h_m2 : Iv.mem ⟨(13540406012483 / 50000000000000 : ℚ), (27082518871867 / 100000000000000 : ℚ)⟩ ((1 / 10 : ℝ) * (ti1⁻¹)) := Iv.mem_mul_pp h_c1 h_i1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i3 : Iv.mem ⟨(134242081176901 / 50000000000000 : ℚ), (67126782175747 / 25000000000000 : ℚ)⟩ (ti3⁻¹) := Iv.mem_inv_pos_b hi_ti3 (by norm_num) (by norm_num) (by norm_num)
  have h_m4 : Iv.mem ⟨(1342420811769 / 5000000000000 : ℚ), (26850712870299 / 100000000000000 : ℚ)⟩ ((1 / 10 : ℝ) * (ti3⁻¹)) := Iv.mem_mul_pp h_c1 h_i3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i5 : Iv.mem ⟨(69147245740737 / 20000000000000 : ℚ), (345760137064851 / 100000000000000 : ℚ)⟩ (a3⁻¹) := Iv.mem_inv_pos_b hi_a3 (by norm_num) (by norm_num) (by norm_num)
  have h_m6 : Iv.mem ⟨(9282470175887 / 10000000000000 : ℚ), (23209765405809 / 25000000000000 : ℚ)⟩ (((1 / 10 : ℝ) * (ti3⁻¹)) * (a3⁻¹)) := Iv.mem_mul_pp h_m4 h_i5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s7 : Iv.mem ⟨(73149287129701 / 100000000000000 : ℚ), (3657579188231 / 5000000000000 : ℚ)⟩ ((1 : ℝ) - ((1 / 10 : ℝ) * (ti3⁻¹))) := Iv.mem_sub_b h_c3 h_m4 (by norm_num) (by norm_num)
  have h_m8 : Iv.mem ⟨(1008345550127 / 50000000000000 : ℚ), (504883544393 / 25000000000000 : ℚ)⟩ (((1 : ℝ) - ((1 / 10 : ℝ) * (ti3⁻¹))) * da3) := Iv.mem_mul_pp h_s7 hi_da3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m9 : Iv.mem ⟨(1008345550127 / 25000000000000 : ℚ), (504883544393 / 12500000000000 : ℚ)⟩ ((((1 : ℝ) - ((1 / 10 : ℝ) * (ti3⁻¹))) * da3) * (2 : ℝ)) := Iv.mem_mul_pp h_m8 h_c2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i10 : Iv.mem ⟨(183512200650163 / 50000000000000 : ℚ), (91766830286021 / 25000000000000 : ℚ)⟩ (tau3⁻¹) := Iv.mem_inv_pos_b hi_tau3 (by norm_num) (by norm_num) (by norm_num)
  have h_m11 : Iv.mem ⟨(462609277299 / 3125000000000 : ℚ), (7413050005203 / 50000000000000 : ℚ)⟩ (((((1 : ℝ) - ((1 / 10 : ℝ) * (ti3⁻¹))) * da3) * (2 : ℝ)) * (tau3⁻¹)) := Iv.mem_mul_pp h_m9 h_i10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a12 : Iv.mem ⟨(53814099316219 / 50000000000000 : ℚ), (53832580816821 / 50000000000000 : ℚ)⟩ ((((1 / 10 : ℝ) * (ti3⁻¹)) * (a3⁻¹)) + (((((1 : ℝ) - ((1 / 10 : ℝ) * (ti3⁻¹))) * da3) * (2 : ℝ)) * (tau3⁻¹))) := Iv.mem_add_b h_m6 h_m11 (by norm_num) (by norm_num)
  have h_a13 : Iv.mem ⟨(51862147952701 / 50000000000000 : ℚ), (103724614484643 / 100000000000000 : ℚ)⟩ ((1 : ℝ) + kap) := Iv.mem_add_b h_c3 hi_kap (by norm_num) (by norm_num)
  have h_i14 : Iv.mem ⟨(134242081176901 / 50000000000000 : ℚ), (67126782175747 / 25000000000000 : ℚ)⟩ (ti3⁻¹) := Iv.mem_inv_pos_b hi_ti3 (by norm_num) (by norm_num) (by norm_num)
  have h_m15 : Iv.mem ⟨(278483307018997 / 100000000000000 : ℚ), (278507984110959 / 100000000000000 : ℚ)⟩ (((1 : ℝ) + kap) * (ti3⁻¹)) := Iv.mem_mul_pp h_a13 h_i14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m16 : Iv.mem ⟨(1102781 / 20000000 : ℚ), (1104301 / 20000000 : ℚ)⟩ ((2 : ℝ) * da3) := Iv.mem_mul_pp h_c2 hi_da3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i17 : Iv.mem ⟨(134242081176901 / 50000000000000 : ℚ), (67126782175747 / 25000000000000 : ℚ)⟩ (ti3⁻¹) := Iv.mem_inv_pos_b hi_ti3 (by norm_num) (by norm_num) (by norm_num)
  have h_m18 : Iv.mem ⟨(7401980826117 / 50000000000000 : ℚ), (3706408634173 / 25000000000000 : ℚ)⟩ (((2 : ℝ) * da3) * (ti3⁻¹)) := Iv.mem_mul_pp h_m16 h_i17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s19 : Iv.mem ⟨(-2901912499419 / 3125000000000 : ℚ), (-46401282047873 / 50000000000000 : ℚ)⟩ ((((2 : ℝ) * da3) * (ti3⁻¹)) - ((((1 / 10 : ℝ) * (ti3⁻¹)) * (a3⁻¹)) + (((((1 : ℝ) - ((1 / 10 : ℝ) * (ti3⁻¹))) * da3) * (2 : ℝ)) * (tau3⁻¹)))) := Iv.mem_sub_b h_m18 h_a12 (by norm_num) (by norm_num)
  have h_m20 : Iv.mem ⟨(-2563667900017 / 100000000000000 : ℚ), (-2558522610901 / 100000000000000 : ℚ)⟩ (((((2 : ℝ) * da3) * (ti3⁻¹)) - ((((1 / 10 : ℝ) * (ti3⁻¹)) * (a3⁻¹)) + (((((1 : ℝ) - ((1 / 10 : ℝ) * (ti3⁻¹))) * da3) * (2 : ℝ)) * (tau3⁻¹)))) * da3) := Iv.mem_mul_np h_s19 hi_da3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h_m2, h_m4, h_m6, h_a12, h_m15, h_s19, h_m20⟩

set_option maxHeartbeats 800000 in
private lemma s1p_s3 (da3 : ℝ) (ti2 : ℝ) (lam3 : ℝ) (V3 : ℝ) (cu : ℝ) (cv : ℝ)
    (hi_da3 : Iv.mem ⟨(1102781 / 40000000 : ℚ), (1104301 / 40000000 : ℚ)⟩ da3)
    (hi_ti2 : Iv.mem ⟨(9272735828071 / 25000000000000 : ℚ), (4636713719887 / 12500000000000 : ℚ)⟩ ti2)
    (hi_lam3 : Iv.mem ⟨(53814099316219 / 50000000000000 : ℚ), (53832580816821 / 50000000000000 : ℚ)⟩ lam3)
    (hi_V3 : Iv.mem ⟨(278483307018997 / 100000000000000 : ℚ), (278507984110959 / 100000000000000 : ℚ)⟩ V3)
    (hi_cu : Iv.mem ⟨(-2901912499419 / 3125000000000 : ℚ), (-46401282047873 / 50000000000000 : ℚ)⟩ cu)
    (hi_cv : Iv.mem ⟨(-2563667900017 / 100000000000000 : ℚ), (-2558522610901 / 100000000000000 : ℚ)⟩ cv) :
    Iv.mem ⟨(161906499573451 / 100000000000000 : ℚ), (81066663267851 / 50000000000000 : ℚ)⟩ (((V3 + (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹)))) * ((lam3 ^ 2) * (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹)))) - ((lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹)))) ^ 2)) ∧
    Iv.mem ⟨(35869557811513 / 100000000000000 : ℚ), (17972451058519 / 50000000000000 : ℚ)⟩ (((lam3 ^ 2) * (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹))) * ((((V3 + (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹)))) * ((lam3 ^ 2) * (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹)))) - ((lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹)))) ^ 2))⁻¹)) ∧
    Iv.mem ⟨(30928576155559 / 100000000000000 : ℚ), (15501238716199 / 50000000000000 : ℚ)⟩ ((-(lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹))))) * ((((V3 + (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹)))) * ((lam3 ^ 2) * (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹)))) - ((lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹)))) ^ 2))⁻¹)) ∧
    Iv.mem ⟨(49607530789483 / 25000000000000 : ℚ), (99378713633501 / 50000000000000 : ℚ)⟩ ((V3 + (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹)))) * ((((V3 + (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹)))) * ((lam3 ^ 2) * (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹)))) - ((lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹)))) ^ 2))⁻¹)) := by
  have h_c1 : Iv.mem ⟨(2 : ℚ), (2 : ℚ)⟩ (2 : ℝ) := Iv.mem_pt_r (2 : ℚ) (2 : ℝ) (by push_cast; norm_num)
  have h_q1 : Iv.mem ⟨(4091273719 / 6250000000000 : ℚ), (8215491377 / 12500000000000 : ℚ)⟩ (cv ^ 2) := Iv.mem_sq_np hi_cv (by norm_num) (by norm_num) (by norm_num)
  have h_i2 : Iv.mem ⟨(269587487068419 / 100000000000000 : ℚ), (269607594387823 / 100000000000000 : ℚ)⟩ (ti2⁻¹) := Iv.mem_inv_pos_b hi_ti2 (by norm_num) (by norm_num) (by norm_num)
  have h_m3 : Iv.mem ⟨(17647299213 / 10000000000000 : ℚ), (3543934187 / 2000000000000 : ℚ)⟩ ((cv ^ 2) * (ti2⁻¹)) := Iv.mem_mul_pp h_q1 h_i2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_q4 : Iv.mem ⟨(1722463180549 / 2000000000000 : ℚ), (86232024619871 / 100000000000000 : ℚ)⟩ (cu ^ 2) := Iv.mem_sq_np hi_cu (by norm_num) (by norm_num) (by norm_num)
  have h_i5 : Iv.mem ⟨(1 / 2 : ℚ), (1 / 2 : ℚ)⟩ ((2 : ℝ)⁻¹) := Iv.mem_inv_pos_b h_c1 (by norm_num) (by norm_num) (by norm_num)
  have h_m6 : Iv.mem ⟨(1722463180549 / 4000000000000 : ℚ), (2694750769371 / 6250000000000 : ℚ)⟩ ((cu ^ 2) * ((2 : ℝ)⁻¹)) := Iv.mem_mul_pp h_q4 h_i5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a7 : Iv.mem ⟨(8647610501171 / 20000000000000 : ℚ), (21646604509643 / 50000000000000 : ℚ)⟩ (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹))) := Iv.mem_add_b h_m3 h_m6 (by norm_num) (by norm_num)
  have h_q8 : Iv.mem ⟨(23167658281727 / 20000000000000 : ℚ), (115917870295983 / 100000000000000 : ℚ)⟩ (lam3 ^ 2) := Iv.mem_sq_nn hi_lam3 (by norm_num) (by norm_num) (by norm_num)
  have h_q9 : Iv.mem ⟨(9500983859 / 12500000000000 : ℚ), (76217543663 / 100000000000000 : ℚ)⟩ (da3 ^ 2) := Iv.mem_sq_nn hi_da3 (by norm_num) (by norm_num) (by norm_num)
  have h_i10 : Iv.mem ⟨(269587487068419 / 100000000000000 : ℚ), (269607594387823 / 100000000000000 : ℚ)⟩ (ti2⁻¹) := Iv.mem_inv_pos_b hi_ti2 (by norm_num) (by norm_num) (by norm_num)
  have h_m11 : Iv.mem ⟨(102453854529 / 50000000000000 : ℚ), (51372071493 / 25000000000000 : ℚ)⟩ ((da3 ^ 2) * (ti2⁻¹)) := Iv.mem_mul_pp h_q9 h_i10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i12 : Iv.mem ⟨(1 / 2 : ℚ), (1 / 2 : ℚ)⟩ ((2 : ℝ)⁻¹) := Iv.mem_inv_pos_b h_c1 (by norm_num) (by norm_num) (by norm_num)
  have h_a13 : Iv.mem ⟨(25102453854529 / 50000000000000 : ℚ), (12551372071493 / 25000000000000 : ℚ)⟩ (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹)) := Iv.mem_add_b h_m11 h_i12 (by norm_num) (by norm_num)
  have h_m14 : Iv.mem ⟨(29078253646727 / 50000000000000 : ℚ), (29098566396399 / 50000000000000 : ℚ)⟩ ((lam3 ^ 2) * (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹))) := Iv.mem_mul_pp h_q8 h_a13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m15 : Iv.mem ⟨(-35388262821 / 50000000000000 : ℚ), (-17634313271 / 25000000000000 : ℚ)⟩ (da3 * cv) := Iv.mem_mul_pn hi_da3 hi_cv (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i16 : Iv.mem ⟨(269587487068419 / 100000000000000 : ℚ), (269607594387823 / 100000000000000 : ℚ)⟩ (ti2⁻¹) := Iv.mem_inv_pos_b hi_ti2 (by norm_num) (by norm_num) (by norm_num)
  have h_m17 : Iv.mem ⟨(-7632755527 / 4000000000000 : ℚ), (-47539902009 / 25000000000000 : ℚ)⟩ ((da3 * cv) * (ti2⁻¹)) := Iv.mem_mul_np h_m15 h_i16 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i18 : Iv.mem ⟨(1 / 2 : ℚ), (1 / 2 : ℚ)⟩ ((2 : ℝ)⁻¹) := Iv.mem_inv_pos_b h_c1 (by norm_num) (by norm_num) (by norm_num)
  have h_m19 : Iv.mem ⟨(-2901912499419 / 6250000000000 : ℚ), (-46401282047873 / 100000000000000 : ℚ)⟩ (cu * ((2 : ℝ)⁻¹)) := Iv.mem_mul_np hi_cu h_i18 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a20 : Iv.mem ⟨(-46621418878879 / 100000000000000 : ℚ), (-46591441655909 / 100000000000000 : ℚ)⟩ (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹))) := Iv.mem_add_b h_m17 h_m19 (by norm_num) (by norm_num)
  have h_m21 : Iv.mem ⟨(-50195025991843 / 100000000000000 : ℚ), (-25072764685569 / 50000000000000 : ℚ)⟩ (lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹)))) := Iv.mem_mul_pn hi_lam3 h_a20 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a22 : Iv.mem ⟨(80430339881213 / 25000000000000 : ℚ), (64360238626049 / 20000000000000 : ℚ)⟩ (V3 + (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹)))) := Iv.mem_add_b hi_V3 h_a7 (by norm_num) (by norm_num)
  have h_m23 : Iv.mem ⟨(187101905916669 / 100000000000000 : ℚ), (93639533847409 / 50000000000000 : ℚ)⟩ ((V3 + (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹)))) * ((lam3 ^ 2) * (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹)))) := Iv.mem_mul_pp h_a22 h_m14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_q24 : Iv.mem ⟨(6286435289779 / 25000000000000 : ℚ), (12597703171609 / 50000000000000 : ℚ)⟩ ((lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹)))) ^ 2) := Iv.mem_sq_np h_m21 (by norm_num) (by norm_num) (by norm_num)
  have h_s25 : Iv.mem ⟨(161906499573451 / 100000000000000 : ℚ), (81066663267851 / 50000000000000 : ℚ)⟩ (((V3 + (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹)))) * ((lam3 ^ 2) * (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹)))) - ((lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹)))) ^ 2)) := Iv.mem_sub_b h_m23 h_q24 (by norm_num) (by norm_num)
  have h_i26 : Iv.mem ⟨(30838817082427 / 50000000000000 : ℚ), (15441010747477 / 25000000000000 : ℚ)⟩ ((((V3 + (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹)))) * ((lam3 ^ 2) * (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹)))) - ((lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹)))) ^ 2))⁻¹) := Iv.mem_inv_pos_b h_s25 (by norm_num) (by norm_num) (by norm_num)
  have h_m27 : Iv.mem ⟨(35869557811513 / 100000000000000 : ℚ), (17972451058519 / 50000000000000 : ℚ)⟩ (((lam3 ^ 2) * (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹))) * ((((V3 + (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹)))) * ((lam3 ^ 2) * (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹)))) - ((lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹)))) ^ 2))⁻¹)) := Iv.mem_mul_pp h_m14 h_i26 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_n28 : Iv.mem ⟨(25072764685569 / 50000000000000 : ℚ), (50195025991843 / 100000000000000 : ℚ)⟩ (-(lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹))))) := Iv.mem_neg_b h_m21 (by norm_num) (by norm_num)
  have h_m29 : Iv.mem ⟨(30928576155559 / 100000000000000 : ℚ), (15501238716199 / 50000000000000 : ℚ)⟩ ((-(lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹))))) * ((((V3 + (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹)))) * ((lam3 ^ 2) * (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹)))) - ((lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹)))) ^ 2))⁻¹)) := Iv.mem_mul_pp h_n28 h_i26 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m30 : Iv.mem ⟨(49607530789483 / 25000000000000 : ℚ), (99378713633501 / 50000000000000 : ℚ)⟩ ((V3 + (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹)))) * ((((V3 + (((cv ^ 2) * (ti2⁻¹)) + ((cu ^ 2) * ((2 : ℝ)⁻¹)))) * ((lam3 ^ 2) * (((da3 ^ 2) * (ti2⁻¹)) + ((2 : ℝ)⁻¹)))) - ((lam3 * (((da3 * cv) * (ti2⁻¹)) + (cu * ((2 : ℝ)⁻¹)))) ^ 2))⁻¹)) := Iv.mem_mul_pp h_a22 h_i26 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h_s25, h_m27, h_m29, h_m30⟩

set_option maxHeartbeats 800000 in
private lemma s1p_s4 (a2 : ℝ) (da2 : ℝ) (tau2 : ℝ) (p3r : ℝ) (h201 : ℝ) (h211 : ℝ)
    (hi_a2 : Iv.mem ⟨(5814007 / 20000000 : ℚ), (5814407 / 20000000 : ℚ)⟩ a2)
    (hi_da2 : Iv.mem ⟨(1804703 / 62500000 : ℚ), (903539 / 31250000 : ℚ)⟩ da2)
    (hi_tau2 : Iv.mem ⟨(6772735828071 / 25000000000000 : ℚ), (3386713719887 / 12500000000000 : ℚ)⟩ tau2)
    (hi_p3r : Iv.mem ⟨(9282470175887 / 10000000000000 : ℚ), (23209765405809 / 25000000000000 : ℚ)⟩ p3r)
    (hi_h201 : Iv.mem ⟨(30928576155559 / 100000000000000 : ℚ), (15501238716199 / 50000000000000 : ℚ)⟩ h201)
    (hi_h211 : Iv.mem ⟨(49607530789483 / 25000000000000 : ℚ), (99378713633501 / 50000000000000 : ℚ)⟩ h211) :
    Iv.mem ⟨(25332930603443 / 100000000000000 : ℚ), (12714373358703 / 50000000000000 : ℚ)⟩ ((a2 * (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹))) * (h211⁻¹)) ∧
    Iv.mem ⟨(10892310515691 / 12500000000000 : ℚ), (21868520899103 / 25000000000000 : ℚ)⟩ (((a2 * (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹))) * (h211⁻¹)) * (a2⁻¹)) ∧
    Iv.mem ⟨(103033416575537 / 100000000000000 : ℚ), (103412011412437 / 100000000000000 : ℚ)⟩ ((((a2 * (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹))) * (h211⁻¹)) * (a2⁻¹)) + (((((1 : ℝ) - ((a2 * (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹))) * (h211⁻¹))) * da2) * (2 : ℝ)) * (tau2⁻¹))) := by
  have h_c1 : Iv.mem ⟨(9 / 10 : ℚ), (9 / 10 : ℚ)⟩ (9 / 10 : ℝ) := Iv.mem_pt_r (9 / 10 : ℚ) (9 / 10 : ℝ) (by push_cast; norm_num)
  have h_c2 : Iv.mem ⟨(3 : ℚ), (3 : ℚ)⟩ (3 : ℝ) := Iv.mem_pt_r (3 : ℚ) (3 : ℝ) (by push_cast; norm_num)
  have h_c3 : Iv.mem ⟨(2 : ℚ), (2 : ℚ)⟩ (2 : ℝ) := Iv.mem_pt_r (2 : ℚ) (2 : ℝ) (by push_cast; norm_num)
  have h_c4 : Iv.mem ⟨(1 : ℚ), (1 : ℚ)⟩ (1 : ℝ) := Iv.mem_pt_r (1 : ℚ) (1 : ℝ) (by push_cast; norm_num)
  have h_s1 : Iv.mem ⟨(83713822862767 / 50000000000000 : ℚ), (167828851111443 / 100000000000000 : ℚ)⟩ (h211 - h201) := Iv.mem_sub_b hi_h211 hi_h201 (by norm_num) (by norm_num)
  have h_m2 : Iv.mem ⟨(83542231582983 / 100000000000000 : ℚ), (83555155460913 / 100000000000000 : ℚ)⟩ ((9 / 10 : ℝ) * p3r) := Iv.mem_mul_pp h_c1 hi_p3r (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m3 : Iv.mem ⟨(139872791525961 / 100000000000000 : ℚ), (140229657454431 / 100000000000000 : ℚ)⟩ ((h211 - h201) * ((9 / 10 : ℝ) * p3r)) := Iv.mem_mul_pp h_s1 h_m2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i4 : Iv.mem ⟨(33333333333333 / 100000000000000 : ℚ), (16666666666667 / 50000000000000 : ℚ)⟩ ((3 : ℝ)⁻¹) := Iv.mem_inv_pos_b h_c2 (by norm_num) (by norm_num) (by norm_num)
  have h_a5 : Iv.mem ⟨(86603062429647 / 50000000000000 : ℚ), (34712598157553 / 20000000000000 : ℚ)⟩ (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹)) := Iv.mem_add_b h_m3 h_i4 (by norm_num) (by norm_num)
  have h_m6 : Iv.mem ⟨(2517554055937 / 5000000000000 : ℚ), (25229146714433 / 50000000000000 : ℚ)⟩ (a2 * (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹))) := Iv.mem_mul_pp hi_a2 h_a5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i7 : Iv.mem ⟨(50312585232683 / 100000000000000 : ℚ), (5039557422459 / 10000000000000 : ℚ)⟩ (h211⁻¹) := Iv.mem_inv_pos_b hi_h211 (by norm_num) (by norm_num) (by norm_num)
  have h_m8 : Iv.mem ⟨(25332930603443 / 100000000000000 : ℚ), (12714373358703 / 50000000000000 : ℚ)⟩ ((a2 * (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹))) * (h211⁻¹)) := Iv.mem_mul_pp h_m6 h_i7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i9 : Iv.mem ⟨(343973168716947 / 100000000000000 : ℚ), (171998416926571 / 50000000000000 : ℚ)⟩ (a2⁻¹) := Iv.mem_inv_pos_b hi_a2 (by norm_num) (by norm_num) (by norm_num)
  have h_m10 : Iv.mem ⟨(10892310515691 / 12500000000000 : ℚ), (21868520899103 / 25000000000000 : ℚ)⟩ (((a2 * (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹))) * (h211⁻¹)) * (a2⁻¹)) := Iv.mem_mul_pp h_m8 h_i9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s11 : Iv.mem ⟨(37285626641297 / 50000000000000 : ℚ), (74667069396557 / 100000000000000 : ℚ)⟩ ((1 : ℝ) - ((a2 * (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹))) * (h211⁻¹))) := Iv.mem_sub_b h_c4 h_m8 (by norm_num) (by norm_num)
  have h_m12 : Iv.mem ⟨(430652686441 / 20000000000000 : ℚ), (134929218431 / 6250000000000 : ℚ)⟩ (((1 : ℝ) - ((a2 * (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹))) * (h211⁻¹))) * da2) := Iv.mem_mul_pp h_s11 hi_da2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m13 : Iv.mem ⟨(430652686441 / 10000000000000 : ℚ), (134929218431 / 3125000000000 : ℚ)⟩ ((((1 : ℝ) - ((a2 * (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹))) * (h211⁻¹))) * da2) * (2 : ℝ)) := Iv.mem_mul_pp h_m12 h_c3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i14 : Iv.mem ⟨(369089360184157 / 100000000000000 : ℚ), (184563525247673 / 50000000000000 : ℚ)⟩ (tau2⁻¹) := Iv.mem_inv_pos_b hi_tau2 (by norm_num) (by norm_num) (by norm_num)
  have h_m15 : Iv.mem ⟨(15894932450009 / 100000000000000 : ℚ), (637517112641 / 4000000000000 : ℚ)⟩ (((((1 : ℝ) - ((a2 * (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹))) * (h211⁻¹))) * da2) * (2 : ℝ)) * (tau2⁻¹)) := Iv.mem_mul_pp h_m13 h_i14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a16 : Iv.mem ⟨(103033416575537 / 100000000000000 : ℚ), (103412011412437 / 100000000000000 : ℚ)⟩ ((((a2 * (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹))) * (h211⁻¹)) * (a2⁻¹)) + (((((1 : ℝ) - ((a2 * (((h211 - h201) * ((9 / 10 : ℝ) * p3r)) + ((3 : ℝ)⁻¹))) * (h211⁻¹))) * da2) * (2 : ℝ)) * (tau2⁻¹))) := Iv.mem_add_b h_m10 h_m15 (by norm_num) (by norm_num)
  exact ⟨h_m8, h_m10, h_a16⟩

set_option maxHeartbeats 800000 in
private lemma s1p_s5 (a2 : ℝ) (da2 : ℝ) (da3 : ℝ) (tau2 : ℝ) (ti2 : ℝ) (lam3 : ℝ) (p3r : ℝ) (p2r : ℝ)
    (hi_a2 : Iv.mem ⟨(5814007 / 20000000 : ℚ), (5814407 / 20000000 : ℚ)⟩ a2)
    (hi_da2 : Iv.mem ⟨(1804703 / 62500000 : ℚ), (903539 / 31250000 : ℚ)⟩ da2)
    (hi_da3 : Iv.mem ⟨(1102781 / 40000000 : ℚ), (1104301 / 40000000 : ℚ)⟩ da3)
    (hi_tau2 : Iv.mem ⟨(6772735828071 / 25000000000000 : ℚ), (3386713719887 / 12500000000000 : ℚ)⟩ tau2)
    (hi_ti2 : Iv.mem ⟨(9272735828071 / 25000000000000 : ℚ), (4636713719887 / 12500000000000 : ℚ)⟩ ti2)
    (hi_lam3 : Iv.mem ⟨(53814099316219 / 50000000000000 : ℚ), (53832580816821 / 50000000000000 : ℚ)⟩ lam3)
    (hi_p3r : Iv.mem ⟨(9282470175887 / 10000000000000 : ℚ), (23209765405809 / 25000000000000 : ℚ)⟩ p3r)
    (hi_p2r : Iv.mem ⟨(10892310515691 / 12500000000000 : ℚ), (21868520899103 / 25000000000000 : ℚ)⟩ p2r) :
    Iv.mem ⟨(9702763135857 / 10000000000000 : ℚ), (97032741687099 / 100000000000000 : ℚ)⟩ ((1 : ℝ) - (lam3 * da3)) ∧
    Iv.mem ⟨(-83555155460913 / 100000000000000 : ℚ), (-83542231582983 / 100000000000000 : ℚ)⟩ (-((9 / 10 : ℝ) * p3r)) ∧
    Iv.mem ⟨(2967258312901 / 100000000000000 : ℚ), (297236864143 / 10000000000000 : ℚ)⟩ (lam3 * da3) ∧
    Iv.mem ⟨(-3931852013429 / 100000000000000 : ℚ), (-716665732923 / 20000000000000 : ℚ)⟩ (((9 / 10 : ℝ) * p3r) - p2r) ∧
    Iv.mem ⟨(-5776512815367 / 100000000000000 : ℚ), (-5724631140519 / 100000000000000 : ℚ)⟩ ((((2 : ℝ) * da2) * (ti2⁻¹)) - (((2 : ℝ) * da2) * (tau2⁻¹))) ∧
    Iv.mem ⟨(-83508873803 / 50000000000000 : ℚ), (-165300143891 / 100000000000000 : ℚ)⟩ (da2 * ((((2 : ℝ) * da2) * (ti2⁻¹)) - (((2 : ℝ) * da2) * (tau2⁻¹)))) ∧
    Iv.mem ⟨(93794479962321 / 100000000000000 : ℚ), (5862730926543 / 6250000000000 : ℚ)⟩ ((1 : ℝ) - (((a2 * (2 : ℝ)) * da2) * (tau2⁻¹))) := by
  have h_c1 : Iv.mem ⟨(9 / 10 : ℚ), (9 / 10 : ℚ)⟩ (9 / 10 : ℝ) := Iv.mem_pt_r (9 / 10 : ℚ) (9 / 10 : ℝ) (by push_cast; norm_num)
  have h_c2 : Iv.mem ⟨(2 : ℚ), (2 : ℚ)⟩ (2 : ℝ) := Iv.mem_pt_r (2 : ℚ) (2 : ℝ) (by push_cast; norm_num)
  have h_c3 : Iv.mem ⟨(1 : ℚ), (1 : ℚ)⟩ (1 : ℝ) := Iv.mem_pt_r (1 : ℚ) (1 : ℝ) (by push_cast; norm_num)
  have h_m1 : Iv.mem ⟨(2967258312901 / 100000000000000 : ℚ), (297236864143 / 10000000000000 : ℚ)⟩ (lam3 * da3) := Iv.mem_mul_pp hi_lam3 hi_da3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s2 : Iv.mem ⟨(9702763135857 / 10000000000000 : ℚ), (97032741687099 / 100000000000000 : ℚ)⟩ ((1 : ℝ) - (lam3 * da3)) := Iv.mem_sub_b h_c3 h_m1 (by norm_num) (by norm_num)
  have h_m3 : Iv.mem ⟨(83542231582983 / 100000000000000 : ℚ), (83555155460913 / 100000000000000 : ℚ)⟩ ((9 / 10 : ℝ) * p3r) := Iv.mem_mul_pp h_c1 hi_p3r (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_n4 : Iv.mem ⟨(-83555155460913 / 100000000000000 : ℚ), (-83542231582983 / 100000000000000 : ℚ)⟩ (-((9 / 10 : ℝ) * p3r)) := Iv.mem_neg_b h_m3 (by norm_num) (by norm_num)
  have h_m5 : Iv.mem ⟨(2967258312901 / 100000000000000 : ℚ), (297236864143 / 10000000000000 : ℚ)⟩ (lam3 * da3) := Iv.mem_mul_pp hi_lam3 hi_da3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m6 : Iv.mem ⟨(83542231582983 / 100000000000000 : ℚ), (83555155460913 / 100000000000000 : ℚ)⟩ ((9 / 10 : ℝ) * p3r) := Iv.mem_mul_pp h_c1 hi_p3r (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s7 : Iv.mem ⟨(-3931852013429 / 100000000000000 : ℚ), (-716665732923 / 20000000000000 : ℚ)⟩ (((9 / 10 : ℝ) * p3r) - p2r) := Iv.mem_sub_b h_m6 hi_p2r (by norm_num) (by norm_num)
  have h_m8 : Iv.mem ⟨(1804703 / 31250000 : ℚ), (903539 / 15625000 : ℚ)⟩ ((2 : ℝ) * da2) := Iv.mem_mul_pp h_c2 hi_da2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i9 : Iv.mem ⟨(269587487068419 / 100000000000000 : ℚ), (269607594387823 / 100000000000000 : ℚ)⟩ (ti2⁻¹) := Iv.mem_inv_pos_b hi_ti2 (by norm_num) (by norm_num) (by norm_num)
  have h_m10 : Iv.mem ⟨(7784405546797 / 50000000000000 : ℚ), (7795231239219 / 50000000000000 : ℚ)⟩ (((2 : ℝ) * da2) * (ti2⁻¹)) := Iv.mem_mul_pp h_m8 h_i9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m11 : Iv.mem ⟨(1804703 / 31250000 : ℚ), (903539 / 15625000 : ℚ)⟩ ((2 : ℝ) * da2) := Iv.mem_mul_pp h_c2 hi_da2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i12 : Iv.mem ⟨(369089360184157 / 100000000000000 : ℚ), (184563525247673 / 50000000000000 : ℚ)⟩ (tau2⁻¹) := Iv.mem_inv_pos_b hi_tau2 (by norm_num) (by norm_num) (by norm_num)
  have h_m13 : Iv.mem ⟨(21315093618957 / 100000000000000 : ℚ), (21345323908961 / 100000000000000 : ℚ)⟩ (((2 : ℝ) * da2) * (tau2⁻¹)) := Iv.mem_mul_pp h_m11 h_i12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s14 : Iv.mem ⟨(-5776512815367 / 100000000000000 : ℚ), (-5724631140519 / 100000000000000 : ℚ)⟩ ((((2 : ℝ) * da2) * (ti2⁻¹)) - (((2 : ℝ) * da2) * (tau2⁻¹))) := Iv.mem_sub_b h_m10 h_m13 (by norm_num) (by norm_num)
  have h_m15 : Iv.mem ⟨(-83508873803 / 50000000000000 : ℚ), (-165300143891 / 100000000000000 : ℚ)⟩ (da2 * ((((2 : ℝ) * da2) * (ti2⁻¹)) - (((2 : ℝ) * da2) * (tau2⁻¹)))) := Iv.mem_mul_pn hi_da2 h_s14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m16 : Iv.mem ⟨(5814007 / 10000000 : ℚ), (5814407 / 10000000 : ℚ)⟩ (a2 * (2 : ℝ)) := Iv.mem_mul_pp hi_a2 h_c2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m17 : Iv.mem ⟨(1678808939987 / 100000000000000 : ℚ), (42028347891 / 2500000000000 : ℚ)⟩ ((a2 * (2 : ℝ)) * da2) := Iv.mem_mul_pp h_m16 hi_da2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i18 : Iv.mem ⟨(369089360184157 / 100000000000000 : ℚ), (184563525247673 / 50000000000000 : ℚ)⟩ (tau2⁻¹) := Iv.mem_inv_pos_b hi_tau2 (by norm_num) (by norm_num) (by norm_num)
  have h_m19 : Iv.mem ⟨(387269073457 / 6250000000000 : ℚ), (6205520037679 / 100000000000000 : ℚ)⟩ (((a2 * (2 : ℝ)) * da2) * (tau2⁻¹)) := Iv.mem_mul_pp h_m17 h_i18 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s20 : Iv.mem ⟨(93794479962321 / 100000000000000 : ℚ), (5862730926543 / 6250000000000 : ℚ)⟩ ((1 : ℝ) - (((a2 * (2 : ℝ)) * da2) * (tau2⁻¹))) := Iv.mem_sub_b h_c3 h_m19 (by norm_num) (by norm_num)
  exact ⟨h_s2, h_n4, h_m5, h_s7, h_s14, h_m15, h_s20⟩

set_option maxHeartbeats 800000 in
private lemma s1p_s6 (da2 : ℝ) (m00 : ℝ) (m01 : ℝ) (m10 : ℝ) (m11 : ℝ) (kud : ℝ) (kvd : ℝ) (zfac : ℝ)
    (hi_da2 : Iv.mem ⟨(1804703 / 62500000 : ℚ), (903539 / 31250000 : ℚ)⟩ da2)
    (hi_m00 : Iv.mem ⟨(9702763135857 / 10000000000000 : ℚ), (97032741687099 / 100000000000000 : ℚ)⟩ m00)
    (hi_m01 : Iv.mem ⟨(-83555155460913 / 100000000000000 : ℚ), (-83542231582983 / 100000000000000 : ℚ)⟩ m01)
    (hi_m10 : Iv.mem ⟨(2967258312901 / 100000000000000 : ℚ), (297236864143 / 10000000000000 : ℚ)⟩ m10)
    (hi_m11 : Iv.mem ⟨(-3931852013429 / 100000000000000 : ℚ), (-716665732923 / 20000000000000 : ℚ)⟩ m11)
    (hi_kud : Iv.mem ⟨(-5776512815367 / 100000000000000 : ℚ), (-5724631140519 / 100000000000000 : ℚ)⟩ kud)
    (hi_kvd : Iv.mem ⟨(-83508873803 / 50000000000000 : ℚ), (-165300143891 / 100000000000000 : ℚ)⟩ kvd)
    (hi_zfac : Iv.mem ⟨(93794479962321 / 100000000000000 : ℚ), (5862730926543 / 6250000000000 : ℚ)⟩ zfac) :
    Iv.mem ⟨(-242821933483 / 10000000000000 : ℚ), (-605748386257 / 25000000000000 : ℚ)⟩ ((m00 * kvd) + ((m01 * zfac) * da2)) ∧
    Iv.mem ⟨(-83982931797507 / 100000000000000 : ℚ), (-20978118915459 / 25000000000000 : ℚ)⟩ ((m00 * kud) + (m01 * zfac)) ∧
    Iv.mem ⟨(-111602873927 / 100000000000000 : ℚ), (-101953565321 / 100000000000000 : ℚ)⟩ ((m10 * kvd) + ((m11 * zfac) * da2)) ∧
    Iv.mem ⟨(-3859921719129 / 100000000000000 : ℚ), (-706165815943 / 20000000000000 : ℚ)⟩ ((m10 * kud) + (m11 * zfac)) := by
  have h_m1 : Iv.mem ⟨(-162061899607 / 100000000000000 : ℚ), (-160386814249 / 100000000000000 : ℚ)⟩ (m00 * kvd) := Iv.mem_mul_pn hi_m00 hi_kvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m2 : Iv.mem ⟨(-78377823038849 / 100000000000000 : ℚ), (-2448687551943 / 3125000000000 : ℚ)⟩ (m01 * zfac) := Iv.mem_mul_np hi_m01 hi_zfac (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m3 : Iv.mem ⟨(-2266157435223 / 100000000000000 : ℚ), (-2262606730779 / 100000000000000 : ℚ)⟩ ((m01 * zfac) * da2) := Iv.mem_mul_np h_m2 hi_da2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a4 : Iv.mem ⟨(-242821933483 / 10000000000000 : ℚ), (-605748386257 / 25000000000000 : ℚ)⟩ ((m00 * kvd) + ((m01 * zfac) * da2)) := Iv.mem_add_b h_m1 h_m3 (by norm_num) (by norm_num)
  have h_m5 : Iv.mem ⟨(-2802554379329 / 50000000000000 : ℚ), (-277723699983 / 5000000000000 : ℚ)⟩ (m00 * kud) := Iv.mem_mul_pn hi_m00 hi_kud (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m6 : Iv.mem ⟨(-78377823038849 / 100000000000000 : ℚ), (-2448687551943 / 3125000000000 : ℚ)⟩ (m01 * zfac) := Iv.mem_mul_np hi_m01 hi_zfac (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a7 : Iv.mem ⟨(-83982931797507 / 100000000000000 : ℚ), (-20978118915459 / 25000000000000 : ℚ)⟩ ((m00 * kud) + (m01 * zfac)) := Iv.mem_add_b h_m5 h_m6 (by norm_num) (by norm_num)
  have h_m8 : Iv.mem ⟨(-1241095789 / 25000000000000 : ℚ), (-245244113 / 5000000000000 : ℚ)⟩ (m10 * kvd) := Iv.mem_mul_pn hi_m10 hi_kvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m9 : Iv.mem ⟨(-922055615909 / 25000000000000 : ℚ), (-840241121579 / 25000000000000 : ℚ)⟩ (m11 * zfac) := Iv.mem_mul_np hi_m11 hi_zfac (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m10 : Iv.mem ⟨(-106638490771 / 100000000000000 : ℚ), (-97048683061 / 100000000000000 : ℚ)⟩ ((m11 * zfac) * da2) := Iv.mem_mul_np h_m9 hi_da2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a11 : Iv.mem ⟨(-111602873927 / 100000000000000 : ℚ), (-101953565321 / 100000000000000 : ℚ)⟩ ((m10 * kvd) + ((m11 * zfac) * da2)) := Iv.mem_add_b h_m8 h_m10 (by norm_num) (by norm_num)
  have h_m12 : Iv.mem ⟨(-171699255493 / 100000000000000 : ℚ), (-169864593399 / 100000000000000 : ℚ)⟩ (m10 * kud) := Iv.mem_mul_pn hi_m10 hi_kud (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m13 : Iv.mem ⟨(-922055615909 / 25000000000000 : ℚ), (-840241121579 / 25000000000000 : ℚ)⟩ (m11 * zfac) := Iv.mem_mul_np hi_m11 hi_zfac (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a14 : Iv.mem ⟨(-3859921719129 / 100000000000000 : ℚ), (-706165815943 / 20000000000000 : ℚ)⟩ ((m10 * kud) + (m11 * zfac)) := Iv.mem_add_b h_m12 h_m13 (by norm_num) (by norm_num)
  exact ⟨h_a4, h_a7, h_a11, h_a14⟩

set_option maxHeartbeats 800000 in
private lemma s1p_s7 (ti1 : ℝ) (h200 : ℝ) (h201 : ℝ) (h211 : ℝ) (c00 : ℝ) (c01 : ℝ) (c10 : ℝ) (c11 : ℝ)
    (hi_ti1 : Iv.mem ⟨(4615523415359 / 12500000000000 : ℚ), (18463257288557 / 50000000000000 : ℚ)⟩ ti1)
    (hi_h200 : Iv.mem ⟨(35869557811513 / 100000000000000 : ℚ), (17972451058519 / 50000000000000 : ℚ)⟩ h200)
    (hi_h201 : Iv.mem ⟨(30928576155559 / 100000000000000 : ℚ), (15501238716199 / 50000000000000 : ℚ)⟩ h201)
    (hi_h211 : Iv.mem ⟨(49607530789483 / 25000000000000 : ℚ), (99378713633501 / 50000000000000 : ℚ)⟩ h211)
    (hi_c00 : Iv.mem ⟨(-242821933483 / 10000000000000 : ℚ), (-605748386257 / 25000000000000 : ℚ)⟩ c00)
    (hi_c01 : Iv.mem ⟨(-83982931797507 / 100000000000000 : ℚ), (-20978118915459 / 25000000000000 : ℚ)⟩ c01)
    (hi_c10 : Iv.mem ⟨(-111602873927 / 100000000000000 : ℚ), (-101953565321 / 100000000000000 : ℚ)⟩ c10)
    (hi_c11 : Iv.mem ⟨(-3859921719129 / 100000000000000 : ℚ), (-706165815943 / 20000000000000 : ℚ)⟩ c11) :
    Iv.mem ⟨(18473490153453 / 50000000000000 : ℚ), (36949636454371 / 100000000000000 : ℚ)⟩ (ti1 + ((c00 * ((h200 * c00) + (h201 * c10))) + (c10 * ((h201 * c00) + (h211 * c10))))) ∧
    Iv.mem ⟨(197340158207 / 25000000000000 : ℚ), (399849184299 / 50000000000000 : ℚ)⟩ ((c00 * ((h200 * c01) + (h201 * c11))) + (c10 * ((h201 * c01) + (h211 * c11)))) ∧
    Iv.mem ⟨(227336929983429 / 100000000000000 : ℚ), (227658544920159 / 100000000000000 : ℚ)⟩ ((2 : ℝ) + ((c01 * ((h200 * c01) + (h201 * c11))) + (c11 * ((h201 * c01) + (h211 * c11))))) ∧
    Iv.mem ⟨(41993867788247 / 50000000000000 : ℚ), (10514096725403 / 12500000000000 : ℚ)⟩ (((ti1 + ((c00 * ((h200 * c00) + (h201 * c10))) + (c10 * ((h201 * c00) + (h211 * c10))))) * ((2 : ℝ) + ((c01 * ((h200 * c01) + (h201 * c11))) + (c11 * ((h201 * c01) + (h211 * c11)))))) - (((c00 * ((h200 * c01) + (h201 * c11))) + (c10 * ((h201 * c01) + (h211 * c11)))) ^ 2)) := by
  have h_c1 : Iv.mem ⟨(2 : ℚ), (2 : ℚ)⟩ (2 : ℝ) := Iv.mem_pt_r (2 : ℚ) (2 : ℝ) (by push_cast; norm_num)
  have h_m1 : Iv.mem ⟨(-218205265773 / 25000000000000 : ℚ), (-869117070403 / 100000000000000 : ℚ)⟩ (h200 * c00) := Iv.mem_mul_pn hi_h200 hi_c00 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m2 : Iv.mem ⟨(-8649913951 / 25000000000000 : ℚ), (-31532786093 / 100000000000000 : ℚ)⟩ (h201 * c10) := Iv.mem_mul_pn hi_h201 hi_c10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a3 : Iv.mem ⟨(-56713794931 / 6250000000000 : ℚ), (-56290616031 / 6250000000000 : ℚ)⟩ ((h200 * c00) + (h201 * c10)) := Iv.mem_add_b h_m1 h_m2 (by norm_num) (by norm_num)
  have h_m4 : Iv.mem ⟨(-30187582629633 / 100000000000000 : ℚ), (-15049516984297 / 50000000000000 : ℚ)⟩ (h200 * c01) := Iv.mem_mul_pn hi_h200 hi_c01 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m5 : Iv.mem ⟨(-598335679941 / 50000000000000 : ℚ), (-546017580421 / 50000000000000 : ℚ)⟩ (h201 * c11) := Iv.mem_mul_pn hi_h201 hi_c11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a6 : Iv.mem ⟨(-6276850797903 / 20000000000000 : ℚ), (-7797767282359 / 25000000000000 : ℚ)⟩ ((h200 * c01) + (h201 * c11)) := Iv.mem_add_b h_m4 h_m5 (by norm_num) (by norm_num)
  have h_m7 : Iv.mem ⟨(-75280815129 / 10000000000000 : ℚ), (-374698701909 / 50000000000000 : ℚ)⟩ (h201 * c00) := Iv.mem_mul_pn hi_h201 hi_c00 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m8 : Iv.mem ⟨(-110909500487 / 50000000000000 : ℚ), (-20230658523 / 10000000000000 : ℚ)⟩ (h211 * c10) := Iv.mem_mul_pn hi_h211 hi_c10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a9 : Iv.mem ⟨(-121828394033 / 12500000000000 : ℚ), (-118962998631 / 12500000000000 : ℚ)⟩ ((h201 * c00) + (h211 * c10)) := Iv.mem_add_b h_m7 h_m8 (by norm_num) (by norm_num)
  have h_m10 : Iv.mem ⟨(-26036789477589 / 100000000000000 : ℚ), (-5190586787817 / 20000000000000 : ℚ)⟩ (h201 * c01) := Iv.mem_mul_pn hi_h201 hi_c01 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m11 : Iv.mem ⟨(-3835940551731 / 50000000000000 : ℚ), (-3503114245687 / 50000000000000 : ℚ)⟩ (h211 * c11) := Iv.mem_mul_pn hi_h211 hi_c11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a12 : Iv.mem ⟨(-33708670581051 / 100000000000000 : ℚ), (-32959162430459 / 100000000000000 : ℚ)⟩ ((h201 * c01) + (h211 * c11)) := Iv.mem_add_b h_m10 h_m11 (by norm_num) (by norm_num)
  have h_m13 : Iv.mem ⟨(10911343943 / 50000000000000 : ℚ), (4406833069 / 20000000000000 : ℚ)⟩ (c00 * ((h200 * c00) + (h201 * c10))) := Iv.mem_mul_nn hi_c00 h_a3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m14 : Iv.mem ⟨(242574037 / 25000000000000 : ℚ), (135963989 / 12500000000000 : ℚ)⟩ (c10 * ((h201 * c00) + (h211 * c10))) := Iv.mem_mul_nn hi_c10 h_a9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a15 : Iv.mem ⟨(11396492017 / 50000000000000 : ℚ), (23121877257 / 100000000000000 : ℚ)⟩ ((c00 * ((h200 * c00) + (h201 * c10))) + (c10 * ((h201 * c00) + (h211 * c10)))) := Iv.mem_add_b h_m13 h_m14 (by norm_num) (by norm_num)
  have h_a16 : Iv.mem ⟨(18473490153453 / 50000000000000 : ℚ), (36949636454371 / 100000000000000 : ℚ)⟩ (ti1 + ((c00 * ((h200 * c00) + (h201 * c10))) + (c10 * ((h201 * c00) + (h211 * c10))))) := Iv.mem_add_b hi_ti1 h_a15 (by norm_num) (by norm_num)
  have h_m17 : Iv.mem ⟨(755757591631 / 100000000000000 : ℚ), (381039261733 / 50000000000000 : ℚ)⟩ (c00 * ((h200 * c01) + (h201 * c11))) := Iv.mem_mul_nn hi_c00 h_a6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m18 : Iv.mem ⟨(33603041197 / 100000000000000 : ℚ), (9404961283 / 25000000000000 : ℚ)⟩ (c10 * ((h201 * c01) + (h211 * c11))) := Iv.mem_mul_nn hi_c10 h_a12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a19 : Iv.mem ⟨(197340158207 / 25000000000000 : ℚ), (399849184299 / 50000000000000 : ℚ)⟩ ((c00 * ((h200 * c01) + (h201 * c11))) + (c10 * ((h201 * c01) + (h211 * c11)))) := Iv.mem_add_b h_m17 h_m18 (by norm_num) (by norm_num)
  have h_m20 : Iv.mem ⟨(408956223311 / 1562500000000 : ℚ), (26357416623171 / 100000000000000 : ℚ)⟩ (c01 * ((h200 * c01) + (h201 * c11))) := Iv.mem_mul_nn hi_c01 h_a6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m21 : Iv.mem ⟨(46549267661 / 4000000000000 : ℚ), (325282074247 / 25000000000000 : ℚ)⟩ (c11 * ((h201 * c01) + (h211 * c11))) := Iv.mem_mul_nn hi_c11 h_a12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a22 : Iv.mem ⟨(27336929983429 / 100000000000000 : ℚ), (27658544920159 / 100000000000000 : ℚ)⟩ ((c01 * ((h200 * c01) + (h201 * c11))) + (c11 * ((h201 * c01) + (h211 * c11)))) := Iv.mem_add_b h_m20 h_m21 (by norm_num) (by norm_num)
  have h_a23 : Iv.mem ⟨(227336929983429 / 100000000000000 : ℚ), (227658544920159 / 100000000000000 : ℚ)⟩ ((2 : ℝ) + ((c01 * ((h200 * c01) + (h201 * c11))) + (c11 * ((h201 * c01) + (h211 * c11))))) := Iv.mem_add_b h_c1 h_a22 (by norm_num) (by norm_num)
  have h_m24 : Iv.mem ⟨(41997065375651 / 50000000000000 : ℚ), (8411900470531 / 10000000000000 : ℚ)⟩ ((ti1 + ((c00 * ((h200 * c00) + (h201 * c10))) + (c10 * ((h201 * c00) + (h211 * c10))))) * ((2 : ℝ) + ((c01 * ((h200 * c01) + (h201 * c11))) + (c11 * ((h201 * c01) + (h211 * c11)))))) := Iv.mem_mul_pp h_a16 h_a23 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_q25 : Iv.mem ⟨(3115451043 / 50000000000000 : ℚ), (799396851 / 12500000000000 : ℚ)⟩ (((c00 * ((h200 * c01) + (h201 * c11))) + (c10 * ((h201 * c01) + (h211 * c11)))) ^ 2) := Iv.mem_sq_nn h_a19 (by norm_num) (by norm_num) (by norm_num)
  have h_s26 : Iv.mem ⟨(41993867788247 / 50000000000000 : ℚ), (10514096725403 / 12500000000000 : ℚ)⟩ (((ti1 + ((c00 * ((h200 * c00) + (h201 * c10))) + (c10 * ((h201 * c00) + (h211 * c10))))) * ((2 : ℝ) + ((c01 * ((h200 * c01) + (h201 * c11))) + (c11 * ((h201 * c01) + (h211 * c11)))))) - (((c00 * ((h200 * c01) + (h201 * c11))) + (c10 * ((h201 * c01) + (h211 * c11)))) ^ 2)) := Iv.mem_sub_b h_m24 h_q25 (by norm_num) (by norm_num)
  exact ⟨h_a16, h_a19, h_a23, h_s26⟩

set_option maxHeartbeats 800000 in
private lemma s1p_s8 (da2 : ℝ) (lam2 : ℝ) (q00 : ℝ) (q01 : ℝ) (q11 : ℝ) (detQ1 : ℝ)
    (hi_da2 : Iv.mem ⟨(1804703 / 62500000 : ℚ), (903539 / 31250000 : ℚ)⟩ da2)
    (hi_lam2 : Iv.mem ⟨(103033416575537 / 100000000000000 : ℚ), (103412011412437 / 100000000000000 : ℚ)⟩ lam2)
    (hi_q00 : Iv.mem ⟨(18473490153453 / 50000000000000 : ℚ), (36949636454371 / 100000000000000 : ℚ)⟩ q00)
    (hi_q01 : Iv.mem ⟨(197340158207 / 25000000000000 : ℚ), (399849184299 / 50000000000000 : ℚ)⟩ q01)
    (hi_q11 : Iv.mem ⟨(227336929983429 / 100000000000000 : ℚ), (227658544920159 / 100000000000000 : ℚ)⟩ q11)
    (hi_detQ1 : Iv.mem ⟨(41993867788247 / 50000000000000 : ℚ), (10514096725403 / 12500000000000 : ℚ)⟩ detQ1) :
    Iv.mem ⟨(141156965923 / 2000000000000 : ℚ), (7136319561717 / 100000000000000 : ℚ)⟩ (((q11 * (lam2 * da2)) - (q01 * lam2)) * (detQ1⁻¹)) ∧
    Iv.mem ⟨(22614772770631 / 50000000000000 : ℚ), (45467207342529 / 100000000000000 : ℚ)⟩ ((((-q01) * (lam2 * da2)) + (q00 * lam2)) * (detQ1⁻¹)) ∧
    Iv.mem ⟨(46811525208263 / 100000000000000 : ℚ), (23615963984473 / 50000000000000 : ℚ)⟩ (((lam2 * da2) * (((q11 * (lam2 * da2)) - (q01 * lam2)) * (detQ1⁻¹))) + (lam2 * ((((-q01) * (lam2 * da2)) + (q00 * lam2)) * (detQ1⁻¹)))) ∧
    Iv.mem ⟨(21172119009359 / 10000000000000 : ℚ), (21362260587559 / 10000000000000 : ℚ)⟩ ((((lam2 * da2) * (((q11 * (lam2 * da2)) - (q01 * lam2)) * (detQ1⁻¹))) + (lam2 * ((((-q01) * (lam2 * da2)) + (q00 * lam2)) * (detQ1⁻¹))))⁻¹) := by
  have h_m1 : Iv.mem ⟨(595023091181 / 20000000000000 : ℚ), (2989977132147 / 100000000000000 : ℚ)⟩ (lam2 * da2) := Iv.mem_mul_pp hi_lam2 hi_da2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i2 : Iv.mem ⟨(118888006516041 / 100000000000000 : ℚ), (29766250784593 / 25000000000000 : ℚ)⟩ (detQ1⁻¹) := Iv.mem_inv_pos_b hi_detQ1 (by norm_num) (by norm_num) (by norm_num)
  have h_m3 : Iv.mem ⟨(1690884035229 / 25000000000000 : ℚ), (1701734608123 / 25000000000000 : ℚ)⟩ (q11 * (lam2 * da2)) := Iv.mem_mul_pp hi_q11 h_m1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m4 : Iv.mem ⟨(50831576819 / 6250000000000 : ℚ), (4134920841 / 500000000000 : ℚ)⟩ (q01 * lam2) := Iv.mem_mul_pp hi_q01 hi_lam2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_s5 : Iv.mem ⟨(1484137993179 / 25000000000000 : ℚ), (1498408300847 / 25000000000000 : ℚ)⟩ ((q11 * (lam2 * da2)) - (q01 * lam2)) := Iv.mem_sub_b h_m3 h_m4 (by norm_num) (by norm_num)
  have h_m6 : Iv.mem ⟨(141156965923 / 2000000000000 : ℚ), (7136319561717 / 100000000000000 : ℚ)⟩ (((q11 * (lam2 * da2)) - (q01 * lam2)) * (detQ1⁻¹)) := Iv.mem_mul_pp h_s5 h_i2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_n7 : Iv.mem ⟨(-399849184299 / 50000000000000 : ℚ), (-197340158207 / 25000000000000 : ℚ)⟩ (-q01) := Iv.mem_neg_b hi_q01 (by norm_num) (by norm_num)
  have h_m8 : Iv.mem ⟨(-5977699587 / 25000000000000 : ℚ), (-2348439019 / 10000000000000 : ℚ)⟩ ((-q01) * (lam2 * da2)) := Iv.mem_mul_np h_n7 h_m1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m9 : Iv.mem ⟨(2379233508231 / 6250000000000 : ℚ), (38210362267049 / 100000000000000 : ℚ)⟩ (q00 * lam2) := Iv.mem_mul_pp hi_q00 hi_lam2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a10 : Iv.mem ⟨(9510956333337 / 25000000000000 : ℚ), (38186877876859 / 100000000000000 : ℚ)⟩ (((-q01) * (lam2 * da2)) + (q00 * lam2)) := Iv.mem_add_b h_m8 h_m9 (by norm_num) (by norm_num)
  have h_m11 : Iv.mem ⟨(22614772770631 / 50000000000000 : ℚ), (45467207342529 / 100000000000000 : ℚ)⟩ ((((-q01) * (lam2 * da2)) + (q00 * lam2)) * (detQ1⁻¹)) := Iv.mem_mul_pp h_a10 h_i2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m12 : Iv.mem ⟨(209979135513 / 100000000000000 : ℚ), (213374322973 / 100000000000000 : ℚ)⟩ ((lam2 * da2) * (((q11 * (lam2 * da2)) - (q01 * lam2)) * (detQ1⁻¹))) := Iv.mem_mul_pp h_m1 h_m6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m13 : Iv.mem ⟨(186406184291 / 400000000000 : ℚ), (47018553645973 / 100000000000000 : ℚ)⟩ (lam2 * ((((-q01) * (lam2 * da2)) + (q00 * lam2)) * (detQ1⁻¹))) := Iv.mem_mul_pp hi_lam2 h_m11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a14 : Iv.mem ⟨(46811525208263 / 100000000000000 : ℚ), (23615963984473 / 50000000000000 : ℚ)⟩ (((lam2 * da2) * (((q11 * (lam2 * da2)) - (q01 * lam2)) * (detQ1⁻¹))) + (lam2 * ((((-q01) * (lam2 * da2)) + (q00 * lam2)) * (detQ1⁻¹)))) := Iv.mem_add_b h_m12 h_m13 (by norm_num) (by norm_num)
  have h_i15 : Iv.mem ⟨(21172119009359 / 10000000000000 : ℚ), (21362260587559 / 10000000000000 : ℚ)⟩ ((((lam2 * da2) * (((q11 * (lam2 * da2)) - (q01 * lam2)) * (detQ1⁻¹))) + (lam2 * ((((-q01) * (lam2 * da2)) + (q00 * lam2)) * (detQ1⁻¹))))⁻¹) := Iv.mem_inv_pos_b h_a14 (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h_m6, h_m11, h_a14, h_i15⟩

set_option maxHeartbeats 800000 in
private lemma s1p_s9 (h200 : ℝ) (h201 : ℝ) (h211 : ℝ) (c00 : ℝ) (c01 : ℝ) (c10 : ℝ) (c11 : ℝ) (bq0 : ℝ) (bq1 : ℝ)
    (hi_h200 : Iv.mem ⟨(35869557811513 / 100000000000000 : ℚ), (17972451058519 / 50000000000000 : ℚ)⟩ h200)
    (hi_h201 : Iv.mem ⟨(30928576155559 / 100000000000000 : ℚ), (15501238716199 / 50000000000000 : ℚ)⟩ h201)
    (hi_h211 : Iv.mem ⟨(49607530789483 / 25000000000000 : ℚ), (99378713633501 / 50000000000000 : ℚ)⟩ h211)
    (hi_c00 : Iv.mem ⟨(-242821933483 / 10000000000000 : ℚ), (-605748386257 / 25000000000000 : ℚ)⟩ c00)
    (hi_c01 : Iv.mem ⟨(-83982931797507 / 100000000000000 : ℚ), (-20978118915459 / 25000000000000 : ℚ)⟩ c01)
    (hi_c10 : Iv.mem ⟨(-111602873927 / 100000000000000 : ℚ), (-101953565321 / 100000000000000 : ℚ)⟩ c10)
    (hi_c11 : Iv.mem ⟨(-3859921719129 / 100000000000000 : ℚ), (-706165815943 / 20000000000000 : ℚ)⟩ c11)
    (hi_bq0 : Iv.mem ⟨(141156965923 / 2000000000000 : ℚ), (7136319561717 / 100000000000000 : ℚ)⟩ bq0)
    (hi_bq1 : Iv.mem ⟨(22614772770631 / 50000000000000 : ℚ), (45467207342529 / 100000000000000 : ℚ)⟩ bq1) :
    Iv.mem ⟨(-14334300276589 / 100000000000000 : ℚ), (-7085572658627 / 50000000000000 : ℚ)⟩ ((h200 * ((c00 * bq0) + (c01 * bq1))) + (h201 * ((c10 * bq0) + (c11 * bq1)))) ∧
    Iv.mem ⟨(-15395943653619 / 100000000000000 : ℚ), (-7487224602637 / 50000000000000 : ℚ)⟩ ((h201 * ((c00 * bq0) + (c01 * bq1))) + (h211 * ((c10 * bq0) + (c11 * bq1)))) := by
  have h_m1 : Iv.mem ⟨(-173285491393 / 100000000000000 : ℚ), (-171011208633 / 100000000000000 : ℚ)⟩ (c00 * bq0) := Iv.mem_mul_np hi_c00 hi_bq0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m2 : Iv.mem ⟨(-9546173433177 / 25000000000000 : ℚ), (-3795323139427 / 10000000000000 : ℚ)⟩ (c01 * bq1) := Iv.mem_mul_np hi_c01 hi_bq1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a3 : Iv.mem ⟨(-38357979224101 / 100000000000000 : ℚ), (-38124242602903 / 100000000000000 : ℚ)⟩ ((c00 * bq0) + (c01 * bq1)) := Iv.mem_add_b h_m1 h_m2 (by norm_num) (by norm_num)
  have h_m4 : Iv.mem ⟨(-1991084431 / 25000000000000 : ℚ), (-1798931993 / 25000000000000 : ℚ)⟩ (c10 * bq0) := Iv.mem_mul_np hi_c10 hi_bq0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m5 : Iv.mem ⟨(-54843706603 / 3125000000000 : ℚ), (-1596977946593 / 100000000000000 : ℚ)⟩ (c11 * bq1) := Iv.mem_mul_np hi_c11 hi_bq1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a6 : Iv.mem ⟨(-88148147451 / 5000000000000 : ℚ), (-320834734913 / 20000000000000 : ℚ)⟩ ((c10 * bq0) + (c11 * bq1)) := Iv.mem_add_b h_m4 h_m5 (by norm_num) (by norm_num)
  have h_m7 : Iv.mem ⟨(-13787738086177 / 100000000000000 : ℚ), (-13674997240649 / 100000000000000 : ℚ)⟩ (h200 * ((c00 * bq0) + (c01 * bq1))) := Iv.mem_mul_pn hi_h200 h_a3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m8 : Iv.mem ⟨(-136640547603 / 25000000000000 : ℚ), (-99229615321 / 20000000000000 : ℚ)⟩ (h201 * ((c10 * bq0) + (c11 * bq1))) := Iv.mem_mul_pn hi_h201 h_a6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a9 : Iv.mem ⟨(-14334300276589 / 100000000000000 : ℚ), (-7085572658627 / 50000000000000 : ℚ)⟩ ((h200 * ((c00 * bq0) + (c01 * bq1))) + (h201 * ((c10 * bq0) + (c11 * bq1)))) := Iv.mem_add_b h_m7 h_m8 (by norm_num) (by norm_num)
  have h_m10 : Iv.mem ⟨(-2972980963119 / 25000000000000 : ℚ), (-184238834487 / 1562500000000 : ℚ)⟩ (h201 * ((c00 * bq0) + (c01 * bq1))) := Iv.mem_mul_pn hi_h201 h_a3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m11 : Iv.mem ⟨(-3504019801143 / 100000000000000 : ℚ), (-1591581899053 / 50000000000000 : ℚ)⟩ (h211 * ((c10 * bq0) + (c11 * bq1))) := Iv.mem_mul_pn hi_h211 h_a6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a12 : Iv.mem ⟨(-15395943653619 / 100000000000000 : ℚ), (-7487224602637 / 50000000000000 : ℚ)⟩ ((h201 * ((c00 * bq0) + (c01 * bq1))) + (h211 * ((c10 * bq0) + (c11 * bq1)))) := Iv.mem_add_b h_m10 h_m11 (by norm_num) (by norm_num)
  exact ⟨h_a9, h_a12⟩

private lemma s1p_chain (a1 a2 a3 : ℝ)
    (ha1 : Iv.mem ⟨(14544839 / 50000000 : ℚ), (14545839 / 50000000 : ℚ)⟩ a1)
    (ha2 : Iv.mem ⟨(5814007 / 20000000 : ℚ), (5814407 / 20000000 : ℚ)⟩ a2)
    (ha3 : Iv.mem ⟨(3615223 / 12500000 : ℚ), (3615473 / 12500000 : ℚ)⟩ a3) :
    Iv.mem ⟨(1804703 / 62500000 : ℚ), (903539 / 31250000 : ℚ)⟩ (da2D fn23Params a1 a2) ∧
    Iv.mem ⟨(3365523415359 / 12500000000000 : ℚ), (13463257288557 / 50000000000000 : ℚ)⟩ (tau1D fn23Params a1) ∧
    Iv.mem ⟨(6772735828071 / 25000000000000 : ℚ), (3386713719887 / 12500000000000 : ℚ)⟩ (tau2D fn23Params a1 a2) ∧
    Iv.mem ⟨(13540406012483 / 50000000000000 : ℚ), (27082518871867 / 100000000000000 : ℚ)⟩ (aE1Raw fn23Params a1) ∧
    Iv.mem ⟨(1342420811769 / 5000000000000 : ℚ), (26850712870299 / 100000000000000 : ℚ)⟩ (aP3Raw fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(53814099316219 / 50000000000000 : ℚ), (53832580816821 / 50000000000000 : ℚ)⟩ (lam3Raw fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(161906499573451 / 100000000000000 : ℚ), (81066663267851 / 50000000000000 : ℚ)⟩ (detS2Raw fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(49607530789483 / 25000000000000 : ℚ), (99378713633501 / 50000000000000 : ℚ)⟩ (h211Raw fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(25332930603443 / 100000000000000 : ℚ), (12714373358703 / 50000000000000 : ℚ)⟩ (aP2Raw fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(10892310515691 / 12500000000000 : ℚ), (21868520899103 / 25000000000000 : ℚ)⟩ (p2rD fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(103033416575537 / 100000000000000 : ℚ), (103412011412437 / 100000000000000 : ℚ)⟩ (lam2Raw fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(9702763135857 / 10000000000000 : ℚ), (97032741687099 / 100000000000000 : ℚ)⟩ (m00D fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(-83555155460913 / 100000000000000 : ℚ), (-83542231582983 / 100000000000000 : ℚ)⟩ (m01D fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(2967258312901 / 100000000000000 : ℚ), (297236864143 / 10000000000000 : ℚ)⟩ (m10D fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(-3931852013429 / 100000000000000 : ℚ), (-716665732923 / 20000000000000 : ℚ)⟩ (m11D fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(93794479962321 / 100000000000000 : ℚ), (5862730926543 / 6250000000000 : ℚ)⟩ (zfacD fn23Params a1 a2) ∧
    Iv.mem ⟨(41993867788247 / 50000000000000 : ℚ), (10514096725403 / 12500000000000 : ℚ)⟩ (detQ1Raw fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(46811525208263 / 100000000000000 : ℚ), (23615963984473 / 50000000000000 : ℚ)⟩ (denom1Raw fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(21172119009359 / 10000000000000 : ℚ), (21362260587559 / 10000000000000 : ℚ)⟩ (h1D fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(-14334300276589 / 100000000000000 : ℚ), (-7085572658627 / 50000000000000 : ℚ)⟩ (ht0D fn23Params a1 a2 a3) ∧
    Iv.mem ⟨(-15395943653619 / 100000000000000 : ℚ), (-7487224602637 / 50000000000000 : ℚ)⟩ (ht1D fn23Params a1 a2 a3) := by
  have ⟨hda2_, hda3_, htau1_, htau2_, htau3_, hti1_, hti2_, hti3_, hkap_⟩ := s1p_s1 a1 a2 a3 ha1 ha2 ha3
  have hda2 : Iv.mem ⟨(1804703 / 62500000 : ℚ), (903539 / 31250000 : ℚ)⟩ (da2D fn23Params a1 a2) := hda2_
  have hda3 : Iv.mem ⟨(1102781 / 40000000 : ℚ), (1104301 / 40000000 : ℚ)⟩ (da3D fn23Params a2 a3) := hda3_
  have htau1 : Iv.mem ⟨(3365523415359 / 12500000000000 : ℚ), (13463257288557 / 50000000000000 : ℚ)⟩ (tau1D fn23Params a1) := htau1_
  have htau2 : Iv.mem ⟨(6772735828071 / 25000000000000 : ℚ), (3386713719887 / 12500000000000 : ℚ)⟩ (tau2D fn23Params a1 a2) := htau2_
  have htau3 : Iv.mem ⟨(6810739763507 / 25000000000000 : ℚ), (13623072423211 / 50000000000000 : ℚ)⟩ (tau3D fn23Params a1 a2 a3) := htau3_
  have hti1 : Iv.mem ⟨(4615523415359 / 12500000000000 : ℚ), (18463257288557 / 50000000000000 : ℚ)⟩ (ti1D fn23Params a1) := hti1_
  have hti2 : Iv.mem ⟨(9272735828071 / 25000000000000 : ℚ), (4636713719887 / 12500000000000 : ℚ)⟩ (ti2D fn23Params a1 a2) := hti2_
  have hti3 : Iv.mem ⟨(9310739763507 / 25000000000000 : ℚ), (18623072423211 / 50000000000000 : ℚ)⟩ (ti3D fn23Params a1 a2 a3) := hti3_
  have hkap : Iv.mem ⟨(1862147952701 / 50000000000000 : ℚ), (3724614484643 / 100000000000000 : ℚ)⟩ (kapD fn23Params a1 a2 a3) := hkap_
  have ⟨haE1_, haP3_, hp3r_, hlam3_, hV3_, hcu_, hcv_⟩ := s1p_s2 a3 (da3D fn23Params a2 a3) (tau3D fn23Params a1 a2 a3) (ti1D fn23Params a1) (ti3D fn23Params a1 a2 a3) (kapD fn23Params a1 a2 a3) ha3 hda3 htau3 hti1 hti3 hkap
  have haE1 : Iv.mem ⟨(13540406012483 / 50000000000000 : ℚ), (27082518871867 / 100000000000000 : ℚ)⟩ (aE1Raw fn23Params a1) := haE1_
  have haP3 : Iv.mem ⟨(1342420811769 / 5000000000000 : ℚ), (26850712870299 / 100000000000000 : ℚ)⟩ (aP3Raw fn23Params a1 a2 a3) := haP3_
  have hp3r : Iv.mem ⟨(9282470175887 / 10000000000000 : ℚ), (23209765405809 / 25000000000000 : ℚ)⟩ (p3rD fn23Params a1 a2 a3) := hp3r_
  have hlam3 : Iv.mem ⟨(53814099316219 / 50000000000000 : ℚ), (53832580816821 / 50000000000000 : ℚ)⟩ (lam3Raw fn23Params a1 a2 a3) := hlam3_
  have hV3 : Iv.mem ⟨(278483307018997 / 100000000000000 : ℚ), (278507984110959 / 100000000000000 : ℚ)⟩ (V3D fn23Params a1 a2 a3) := hV3_
  have hcu : Iv.mem ⟨(-2901912499419 / 3125000000000 : ℚ), (-46401282047873 / 50000000000000 : ℚ)⟩ (cuD fn23Params a1 a2 a3) := hcu_
  have hcv : Iv.mem ⟨(-2563667900017 / 100000000000000 : ℚ), (-2558522610901 / 100000000000000 : ℚ)⟩ (cvD fn23Params a1 a2 a3) := hcv_
  have ⟨hdetS2_, hh200_, hh201_, hh211_⟩ := s1p_s3 (da3D fn23Params a2 a3) (ti2D fn23Params a1 a2) (lam3Raw fn23Params a1 a2 a3) (V3D fn23Params a1 a2 a3) (cuD fn23Params a1 a2 a3) (cvD fn23Params a1 a2 a3) hda3 hti2 hlam3 hV3 hcu hcv
  have hdetS2 : Iv.mem ⟨(161906499573451 / 100000000000000 : ℚ), (81066663267851 / 50000000000000 : ℚ)⟩ (detS2Raw fn23Params a1 a2 a3) := hdetS2_
  have hh200 : Iv.mem ⟨(35869557811513 / 100000000000000 : ℚ), (17972451058519 / 50000000000000 : ℚ)⟩ (h200D fn23Params a1 a2 a3) := hh200_
  have hh201 : Iv.mem ⟨(30928576155559 / 100000000000000 : ℚ), (15501238716199 / 50000000000000 : ℚ)⟩ (h201D fn23Params a1 a2 a3) := hh201_
  have hh211 : Iv.mem ⟨(49607530789483 / 25000000000000 : ℚ), (99378713633501 / 50000000000000 : ℚ)⟩ (h211Raw fn23Params a1 a2 a3) := hh211_
  have ⟨haP2_, hp2r_, hlam2_⟩ := s1p_s4 a2 (da2D fn23Params a1 a2) (tau2D fn23Params a1 a2) (p3rD fn23Params a1 a2 a3) (h201D fn23Params a1 a2 a3) (h211Raw fn23Params a1 a2 a3) ha2 hda2 htau2 hp3r hh201 hh211
  have haP2 : Iv.mem ⟨(25332930603443 / 100000000000000 : ℚ), (12714373358703 / 50000000000000 : ℚ)⟩ (aP2Raw fn23Params a1 a2 a3) := haP2_
  have hp2r : Iv.mem ⟨(10892310515691 / 12500000000000 : ℚ), (21868520899103 / 25000000000000 : ℚ)⟩ (p2rD fn23Params a1 a2 a3) := hp2r_
  have hlam2 : Iv.mem ⟨(103033416575537 / 100000000000000 : ℚ), (103412011412437 / 100000000000000 : ℚ)⟩ (lam2Raw fn23Params a1 a2 a3) := hlam2_
  have ⟨hm00_, hm01_, hm10_, hm11_, hkud_, hkvd_, hzfac_⟩ := s1p_s5 a2 (da2D fn23Params a1 a2) (da3D fn23Params a2 a3) (tau2D fn23Params a1 a2) (ti2D fn23Params a1 a2) (lam3Raw fn23Params a1 a2 a3) (p3rD fn23Params a1 a2 a3) (p2rD fn23Params a1 a2 a3) ha2 hda2 hda3 htau2 hti2 hlam3 hp3r hp2r
  have hm00 : Iv.mem ⟨(9702763135857 / 10000000000000 : ℚ), (97032741687099 / 100000000000000 : ℚ)⟩ (m00D fn23Params a1 a2 a3) := hm00_
  have hm01 : Iv.mem ⟨(-83555155460913 / 100000000000000 : ℚ), (-83542231582983 / 100000000000000 : ℚ)⟩ (m01D fn23Params a1 a2 a3) := hm01_
  have hm10 : Iv.mem ⟨(2967258312901 / 100000000000000 : ℚ), (297236864143 / 10000000000000 : ℚ)⟩ (m10D fn23Params a1 a2 a3) := hm10_
  have hm11 : Iv.mem ⟨(-3931852013429 / 100000000000000 : ℚ), (-716665732923 / 20000000000000 : ℚ)⟩ (m11D fn23Params a1 a2 a3) := hm11_
  have hkud : Iv.mem ⟨(-5776512815367 / 100000000000000 : ℚ), (-5724631140519 / 100000000000000 : ℚ)⟩ (kudD fn23Params a1 a2) := hkud_
  have hkvd : Iv.mem ⟨(-83508873803 / 50000000000000 : ℚ), (-165300143891 / 100000000000000 : ℚ)⟩ (kvdD fn23Params a1 a2) := hkvd_
  have hzfac : Iv.mem ⟨(93794479962321 / 100000000000000 : ℚ), (5862730926543 / 6250000000000 : ℚ)⟩ (zfacD fn23Params a1 a2) := hzfac_
  have ⟨hc00_, hc01_, hc10_, hc11_⟩ := s1p_s6 (da2D fn23Params a1 a2) (m00D fn23Params a1 a2 a3) (m01D fn23Params a1 a2 a3) (m10D fn23Params a1 a2 a3) (m11D fn23Params a1 a2 a3) (kudD fn23Params a1 a2) (kvdD fn23Params a1 a2) (zfacD fn23Params a1 a2) hda2 hm00 hm01 hm10 hm11 hkud hkvd hzfac
  have hc00 : Iv.mem ⟨(-242821933483 / 10000000000000 : ℚ), (-605748386257 / 25000000000000 : ℚ)⟩ (c00D fn23Params a1 a2 a3) := hc00_
  have hc01 : Iv.mem ⟨(-83982931797507 / 100000000000000 : ℚ), (-20978118915459 / 25000000000000 : ℚ)⟩ (c01D fn23Params a1 a2 a3) := hc01_
  have hc10 : Iv.mem ⟨(-111602873927 / 100000000000000 : ℚ), (-101953565321 / 100000000000000 : ℚ)⟩ (c10D fn23Params a1 a2 a3) := hc10_
  have hc11 : Iv.mem ⟨(-3859921719129 / 100000000000000 : ℚ), (-706165815943 / 20000000000000 : ℚ)⟩ (c11D fn23Params a1 a2 a3) := hc11_
  have ⟨hq00_, hq01_, hq11_, hdetQ1_⟩ := s1p_s7 (ti1D fn23Params a1) (h200D fn23Params a1 a2 a3) (h201D fn23Params a1 a2 a3) (h211Raw fn23Params a1 a2 a3) (c00D fn23Params a1 a2 a3) (c01D fn23Params a1 a2 a3) (c10D fn23Params a1 a2 a3) (c11D fn23Params a1 a2 a3) hti1 hh200 hh201 hh211 hc00 hc01 hc10 hc11
  have hq00 : Iv.mem ⟨(18473490153453 / 50000000000000 : ℚ), (36949636454371 / 100000000000000 : ℚ)⟩ (q00D fn23Params a1 a2 a3) := hq00_
  have hq01 : Iv.mem ⟨(197340158207 / 25000000000000 : ℚ), (399849184299 / 50000000000000 : ℚ)⟩ (q01D fn23Params a1 a2 a3) := hq01_
  have hq11 : Iv.mem ⟨(227336929983429 / 100000000000000 : ℚ), (227658544920159 / 100000000000000 : ℚ)⟩ (q11D fn23Params a1 a2 a3) := hq11_
  have hdetQ1 : Iv.mem ⟨(41993867788247 / 50000000000000 : ℚ), (10514096725403 / 12500000000000 : ℚ)⟩ (detQ1Raw fn23Params a1 a2 a3) := hdetQ1_
  have ⟨hbq0_, hbq1_, hdenom1_, hh1_⟩ := s1p_s8 (da2D fn23Params a1 a2) (lam2Raw fn23Params a1 a2 a3) (q00D fn23Params a1 a2 a3) (q01D fn23Params a1 a2 a3) (q11D fn23Params a1 a2 a3) (detQ1Raw fn23Params a1 a2 a3) hda2 hlam2 hq00 hq01 hq11 hdetQ1
  have hbq0 : Iv.mem ⟨(141156965923 / 2000000000000 : ℚ), (7136319561717 / 100000000000000 : ℚ)⟩ (bq0D fn23Params a1 a2 a3) := hbq0_
  have hbq1 : Iv.mem ⟨(22614772770631 / 50000000000000 : ℚ), (45467207342529 / 100000000000000 : ℚ)⟩ (bq1D fn23Params a1 a2 a3) := hbq1_
  have hdenom1 : Iv.mem ⟨(46811525208263 / 100000000000000 : ℚ), (23615963984473 / 50000000000000 : ℚ)⟩ (denom1Raw fn23Params a1 a2 a3) := hdenom1_
  have hh1 : Iv.mem ⟨(21172119009359 / 10000000000000 : ℚ), (21362260587559 / 10000000000000 : ℚ)⟩ (h1D fn23Params a1 a2 a3) := hh1_
  have ⟨hht0_, hht1_⟩ := s1p_s9 (h200D fn23Params a1 a2 a3) (h201D fn23Params a1 a2 a3) (h211Raw fn23Params a1 a2 a3) (c00D fn23Params a1 a2 a3) (c01D fn23Params a1 a2 a3) (c10D fn23Params a1 a2 a3) (c11D fn23Params a1 a2 a3) (bq0D fn23Params a1 a2 a3) (bq1D fn23Params a1 a2 a3) hh200 hh201 hh211 hc00 hc01 hc10 hc11 hbq0 hbq1
  have hht0 : Iv.mem ⟨(-14334300276589 / 100000000000000 : ℚ), (-7085572658627 / 50000000000000 : ℚ)⟩ (ht0D fn23Params a1 a2 a3) := hht0_
  have hht1 : Iv.mem ⟨(-15395943653619 / 100000000000000 : ℚ), (-7487224602637 / 50000000000000 : ℚ)⟩ (ht1D fn23Params a1 a2 a3) := hht1_
  exact ⟨hda2, htau1, htau2, haE1, haP3, hlam3, hdetS2, hh211, haP2, hp2r, hlam2, hm00, hm01, hm10, hm11, hzfac, hdetQ1, hdenom1, hh1, hht0, hht1⟩

set_option maxHeartbeats 800000 in
private lemma s1p_s11 (a1 : ℝ) (p2r : ℝ) (h1 : ℝ) (m01 : ℝ) (m11 : ℝ) (ht0 : ℝ) (ht1 : ℝ)
    (hi_a1 : Iv.mem ⟨(14544839 / 50000000 : ℚ), (14545839 / 50000000 : ℚ)⟩ a1)
    (hi_p2r : Iv.mem ⟨(10892310515691 / 12500000000000 : ℚ), (21868520899103 / 25000000000000 : ℚ)⟩ p2r)
    (hi_h1 : Iv.mem ⟨(21172119009359 / 10000000000000 : ℚ), (21362260587559 / 10000000000000 : ℚ)⟩ h1)
    (hi_m01 : Iv.mem ⟨(-83555155460913 / 100000000000000 : ℚ), (-83542231582983 / 100000000000000 : ℚ)⟩ m01)
    (hi_m11 : Iv.mem ⟨(-3931852013429 / 100000000000000 : ℚ), (-716665732923 / 20000000000000 : ℚ)⟩ m11)
    (hi_ht0 : Iv.mem ⟨(-14334300276589 / 100000000000000 : ℚ), (-7085572658627 / 50000000000000 : ℚ)⟩ ht0)
    (hi_ht1 : Iv.mem ⟨(-15395943653619 / 100000000000000 : ℚ), (-7487224602637 / 50000000000000 : ℚ)⟩ ht1) :
    Iv.mem ⟨(23884683725507 / 100000000000000 : ℚ), (976778943283 / 4000000000000 : ℚ)⟩ ((a1 * ((h1 * (((9 / 10 : ℝ) * p2r) - (((m01 * (9 / 10 : ℝ)) * ht0) + ((m11 * (9 / 10 : ℝ)) * ht1)))) + ((3 : ℝ)⁻¹))) * (h1⁻¹)) := by
  have h_c1 : Iv.mem ⟨(9 / 10 : ℚ), (9 / 10 : ℚ)⟩ (9 / 10 : ℝ) := Iv.mem_pt_r (9 / 10 : ℚ) (9 / 10 : ℝ) (by push_cast; norm_num)
  have h_c2 : Iv.mem ⟨(3 : ℚ), (3 : ℚ)⟩ (3 : ℝ) := Iv.mem_pt_r (3 : ℚ) (3 : ℝ) (by push_cast; norm_num)
  have h_m1 : Iv.mem ⟨(-37599819957411 / 50000000000000 : ℚ), (-18797002106171 / 25000000000000 : ℚ)⟩ (m01 * (9 / 10 : ℝ)) := Iv.mem_mul_np hi_m01 h_c1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m2 : Iv.mem ⟨(-3538666812087 / 100000000000000 : ℚ), (-3224995798153 / 100000000000000 : ℚ)⟩ (m11 * (9 / 10 : ℝ)) := Iv.mem_mul_np hi_m11 h_c1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m3 : Iv.mem ⟨(3136985428519 / 4000000000000 : ℚ), (78726675236771 / 100000000000000 : ℚ)⟩ ((9 / 10 : ℝ) * p2r) := Iv.mem_mul_pp h_c1 hi_p2r (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m4 : Iv.mem ⟨(10655001935011 / 100000000000000 : ℚ), (2155868438461 / 20000000000000 : ℚ)⟩ ((m01 * (9 / 10 : ℝ)) * ht0) := Iv.mem_mul_nn h_m1 hi_ht0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_m5 : Iv.mem ⟨(241462678833 / 50000000000000 : ℚ), (544811148479 / 100000000000000 : ℚ)⟩ ((m11 * (9 / 10 : ℝ)) * ht1) := Iv.mem_mul_nn h_m2 hi_ht1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_a6 : Iv.mem ⟨(11137927292677 / 100000000000000 : ℚ), (707759583799 / 6250000000000 : ℚ)⟩ (((m01 * (9 / 10 : ℝ)) * ht0) + ((m11 * (9 / 10 : ℝ)) * ht1)) := Iv.mem_add_b h_m4 h_m5 (by norm_num) (by norm_num)
  have h_s7 : Iv.mem ⟨(67100482372191 / 100000000000000 : ℚ), (33794373972047 / 50000000000000 : ℚ)⟩ (((9 / 10 : ℝ) * p2r) - (((m01 * (9 / 10 : ℝ)) * ht0) + ((m11 * (9 / 10 : ℝ)) * ht1))) := Iv.mem_sub_b h_m3 h_a6 (by norm_num) (by norm_num)
  have h_m8 : Iv.mem ⟨(71032969918471 / 50000000000000 : ℚ), (72192422318429 / 50000000000000 : ℚ)⟩ (h1 * (((9 / 10 : ℝ) * p2r) - (((m01 * (9 / 10 : ℝ)) * ht0) + ((m11 * (9 / 10 : ℝ)) * ht1)))) := Iv.mem_mul_pp hi_h1 h_s7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i9 : Iv.mem ⟨(33333333333333 / 100000000000000 : ℚ), (16666666666667 / 50000000000000 : ℚ)⟩ ((3 : ℝ)⁻¹) := Iv.mem_inv_pos_b h_c2 (by norm_num) (by norm_num) (by norm_num)
  have h_a10 : Iv.mem ⟨(7015970926811 / 4000000000000 : ℚ), (11107386123137 / 6250000000000 : ℚ)⟩ ((h1 * (((9 / 10 : ℝ) * p2r) - (((m01 * (9 / 10 : ℝ)) * ht0) + ((m11 * (9 / 10 : ℝ)) * ht1)))) + ((3 : ℝ)⁻¹)) := Iv.mem_add_b h_m8 h_i9 (by norm_num) (by norm_num)
  have h_m11 : Iv.mem ⟨(51023083779573 / 100000000000000 : ℚ), (12925300020639 / 25000000000000 : ℚ)⟩ (a1 * ((h1 * (((9 / 10 : ℝ) * p2r) - (((m01 * (9 / 10 : ℝ)) * ht0) + ((m11 * (9 / 10 : ℝ)) * ht1)))) + ((3 : ℝ)⁻¹))) := Iv.mem_mul_pp hi_a1 h_a10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_i12 : Iv.mem ⟨(23405762604131 / 50000000000000 : ℚ), (47231927968947 / 100000000000000 : ℚ)⟩ (h1⁻¹) := Iv.mem_inv_pos_b hi_h1 (by norm_num) (by norm_num) (by norm_num)
  have h_m13 : Iv.mem ⟨(23884683725507 / 100000000000000 : ℚ), (976778943283 / 4000000000000 : ℚ)⟩ ((a1 * ((h1 * (((9 / 10 : ℝ) * p2r) - (((m01 * (9 / 10 : ℝ)) * ht0) + ((m11 * (9 / 10 : ℝ)) * ht1)))) + ((3 : ℝ)⁻¹))) * (h1⁻¹)) := Iv.mem_mul_pp h_m11 h_i12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact h_m13

set_option maxHeartbeats 800000 in
private lemma s1_props (a1 a2 a3 : ℝ)
    (ha1 : Iv.mem ⟨(14544839 / 50000000 : ℚ), (14545839 / 50000000 : ℚ)⟩ a1)
    (ha2 : Iv.mem ⟨(5814007 / 20000000 : ℚ), (5814407 / 20000000 : ℚ)⟩ a2)
    (ha3 : Iv.mem ⟨(3615223 / 12500000 : ℚ), (3615473 / 12500000 : ℚ)⟩ a3) :
    0 < detS2Raw fn23Params a1 a2 a3 ∧
    0 < h211Raw fn23Params a1 a2 a3 ∧
    0 < detQ1Raw fn23Params a1 a2 a3 ∧
    0 < denom1Raw fn23Params a1 a2 a3 ∧
    0 < aP1Raw fn23Params a1 a2 a3 ∧
    0 < aP2Raw fn23Params a1 a2 a3 ∧
    0 < aP3Raw fn23Params a1 a2 a3 ∧
    0 < lam1Raw fn23Params a1 a2 a3 ∧
    0 < lam2Raw fn23Params a1 a2 a3 ∧
    0 < lam3Raw fn23Params a1 a2 a3 ∧
    aP1Raw fn23Params a1 a2 a3 < aE1Raw fn23Params a1 := by
  have ⟨_, _, _, haE1, haP3, hlam3, hdetS2, hh211, haP2, hp2r, hlam2, _, hm01, _, hm11, _, hdetQ1, hdenom1, hh1, hht0, hht1⟩ :=
    s1p_chain a1 a2 a3 ha1 ha2 ha3
  have haP1_ := s1p_s11 a1 (p2rD fn23Params a1 a2 a3) (h1D fn23Params a1 a2 a3) (m01D fn23Params a1 a2 a3) (m11D fn23Params a1 a2 a3) (ht0D fn23Params a1 a2 a3) (ht1D fn23Params a1 a2 a3) ha1 hp2r hh1 hm01 hm11 hht0 hht1
  have haP1 : Iv.mem ⟨(23884683725507 / 100000000000000 : ℚ), (976778943283 / 4000000000000 : ℚ)⟩ (aP1Raw fn23Params a1 a2 a3) := by
    unfold aP1Raw w1D qb01D qb11D
    rw [show fn23Params.β = (9 / 10 : ℝ) by rfl, show fn23Params.γ = (3 : ℝ) by rfl]
    exact haP1_
  have hP1_pos : 0 < aP1Raw fn23Params a1 a2 a3 := lt_of_lt_of_le (by norm_num) haP1.1
  have hP1_le : aP1Raw fn23Params a1 a2 a3 ≤ 1 := le_trans haP1.2 (by norm_num)
  have hlam1_pos : 0 < lam1Raw fn23Params a1 a2 a3 := lam1_pos_of_aP1 fn23Params a1 a2 a3 (lt_of_lt_of_le (by norm_num) ha1.1) hP1_pos hP1_le
  exact ⟨lt_of_lt_of_le (by norm_num) hdetS2.1,
         lt_of_lt_of_le (by norm_num) hh211.1,
         lt_of_lt_of_le (by norm_num) hdetQ1.1,
         lt_of_lt_of_le (by norm_num) hdenom1.1,
         hP1_pos,
         lt_of_lt_of_le (by norm_num) haP2.1,
         lt_of_lt_of_le (by norm_num) haP3.1,
         hlam1_pos,
         lt_of_lt_of_le (by norm_num) hlam2.1,
         lt_of_lt_of_le (by norm_num) hlam3.1,
         lt_of_le_of_lt haP1.2 (lt_of_lt_of_le (by norm_num) haE1.1)⟩

set_option maxHeartbeats 800000 in
private lemma continuousWithinAt_r1Raw_comp {x0 x1 y0 y1 z0 z1 : ℝ} {a3Fn : ℝ → ℝ → ℝ}
    (hx0_pos : 0 < x0) (hy0_pos : 0 < y0) (hz0_pos : 0 < z0)
    (q : ℝ × ℝ) (hq : q ∈ Set.Icc x0 x1 ×ˢ Set.Icc y0 y1)
    (ha3_m : a3Fn q.1 q.2 ∈ Set.Icc z0 z1)
    (ha3_c : ContinuousWithinAt (fun q : ℝ × ℝ => a3Fn q.1 q.2) (Set.Icc x0 x1 ×ˢ Set.Icc y0 y1) q)
    (hdetS : detS2Raw fn23Params q.1 q.2 (a3Fn q.1 q.2) ≠ 0)
    (hh211 : h211Raw fn23Params q.1 q.2 (a3Fn q.1 q.2) ≠ 0)
    (hdetQ : detQ1Raw fn23Params q.1 q.2 (a3Fn q.1 q.2) ≠ 0)
    (hden1 : denom1Raw fn23Params q.1 q.2 (a3Fn q.1 q.2) ≠ 0) :
    ContinuousWithinAt (fun q : ℝ × ℝ => r1Raw fn23Params q.1 q.2 (a3Fn q.1 q.2))
      (Set.Icc x0 x1 ×ˢ Set.Icc y0 y1) q := by
  have h1 : q.1 ≠ 0 := ne_of_gt (lt_of_lt_of_le hx0_pos hq.1.1)
  have h2 : q.2 ≠ 0 := ne_of_gt (lt_of_lt_of_le hy0_pos hq.2.1)
  have h3 : a3Fn q.1 q.2 ≠ 0 := ne_of_gt (lt_of_lt_of_le hz0_pos ha3_m.1)
  have ht1 : tau1D fn23Params q.1 ≠ 0 := by unfold tau1D fn23Params; positivity
  have ht2 : tau2D fn23Params q.1 q.2 ≠ 0 := by unfold tau2D tau1D fn23Params; positivity
  have ht3 : tau3D fn23Params q.1 q.2 (a3Fn q.1 q.2) ≠ 0 := by unfold tau3D tau2D tau1D fn23Params; positivity
  have hti1 : ti1D fn23Params q.1 ≠ 0 := by unfold ti1D tau1D fn23Params; positivity
  have hti2 : ti2D fn23Params q.1 q.2 ≠ 0 := by unfold ti2D tau2D tau1D fn23Params; positivity
  have hti3 : ti3D fn23Params q.1 q.2 (a3Fn q.1 q.2) ≠ 0 := by unfold ti3D tau3D tau2D tau1D fn23Params; positivity
  have c1 : ContinuousWithinAt (fun q : ℝ × ℝ => q.1) (Set.Icc x0 x1 ×ˢ Set.Icc y0 y1) q := continuousWithinAt_fst
  have c2 : ContinuousWithinAt (fun q : ℝ × ℝ => q.2) (Set.Icc x0 x1 ×ˢ Set.Icc y0 y1) q := continuousWithinAt_snd
  have c3 : ContinuousWithinAt (fun q : ℝ × ℝ => a3Fn q.1 q.2) (Set.Icc x0 x1 ×ˢ Set.Icc y0 y1) q := ha3_c
  have c_da2 : ContinuousWithinAt (fun q : ℝ × ℝ => da2D fn23Params q.1 q.2) _ q := c2.sub ((continuousWithinAt_const (b := fn23Params.β)).mul c1)
  have c_da3 : ContinuousWithinAt (fun q : ℝ × ℝ => da3D fn23Params q.2 (a3Fn q.1 q.2)) _ q := c3.sub ((continuousWithinAt_const (b := fn23Params.β)).mul c2)
  have c_tau1 : ContinuousWithinAt (fun q : ℝ × ℝ => tau1D fn23Params q.1) _ q := (continuousWithinAt_const (b := fn23Params.τv)).add ((continuousWithinAt_const (b := fn23Params.τu)).mul (c1.pow 2))
  have c_tau2 : ContinuousWithinAt (fun q : ℝ × ℝ => tau2D fn23Params q.1 q.2) _ q := c_tau1.add ((continuousWithinAt_const (b := fn23Params.τu)).mul (c_da2.pow 2))
  have c_tau3 : ContinuousWithinAt (fun q : ℝ × ℝ => tau3D fn23Params q.1 q.2 (a3Fn q.1 q.2)) _ q := c_tau2.add ((continuousWithinAt_const (b := fn23Params.τu)).mul (c_da3.pow 2))
  have c_ti1 : ContinuousWithinAt (fun q : ℝ × ℝ => ti1D fn23Params q.1) _ q := c_tau1.add (continuousWithinAt_const (b := fn23Params.τ1))
  have c_ti2 : ContinuousWithinAt (fun q : ℝ × ℝ => ti2D fn23Params q.1 q.2) _ q := c_tau2.add (continuousWithinAt_const (b := fn23Params.τ1))
  have c_ti3 : ContinuousWithinAt (fun q : ℝ × ℝ => ti3D fn23Params q.1 q.2 (a3Fn q.1 q.2)) _ q := c_tau3.add (continuousWithinAt_const (b := fn23Params.τ1))
  have c_kap : ContinuousWithinAt (fun q : ℝ × ℝ => kapD fn23Params q.1 q.2 (a3Fn q.1 q.2)) _ q := c_ti3.mul (continuousWithinAt_const (b := fn23Params.τδ⁻¹))
  have c_aE1 : ContinuousWithinAt (fun q : ℝ × ℝ => aE1Raw fn23Params q.1) _ q := (continuousWithinAt_const (b := fn23Params.τ1)).mul (c_ti1.inv₀ hti1)
  have c_aP3 : ContinuousWithinAt (fun q : ℝ × ℝ => aP3Raw fn23Params q.1 q.2 (a3Fn q.1 q.2)) _ q := (continuousWithinAt_const (b := fn23Params.τ1)).mul (c_ti3.inv₀ hti3)
  have c_p3r : ContinuousWithinAt (fun q : ℝ × ℝ => p3rD fn23Params q.1 q.2 (a3Fn q.1 q.2)) _ q := c_aP3.mul (c3.inv₀ h3)
  have c_lam3 : ContinuousWithinAt (fun q : ℝ × ℝ => lam3Raw fn23Params q.1 q.2 (a3Fn q.1 q.2)) _ q := c_p3r.add (((((continuousWithinAt_const (b := (1 : ℝ))).sub c_aP3).mul c_da3).mul (continuousWithinAt_const (b := fn23Params.τu))).mul (c_tau3.inv₀ ht3))
  have c_V3 : ContinuousWithinAt (fun q : ℝ × ℝ => V3D fn23Params q.1 q.2 (a3Fn q.1 q.2)) _ q := ((continuousWithinAt_const (b := (1 : ℝ))).add c_kap).mul (c_ti3.inv₀ hti3)
  have c_cu : ContinuousWithinAt (fun q : ℝ × ℝ => cuD fn23Params q.1 q.2 (a3Fn q.1 q.2)) _ q := (((continuousWithinAt_const (b := fn23Params.τu)).mul c_da3).mul (c_ti3.inv₀ hti3)).sub c_lam3
  have c_cv : ContinuousWithinAt (fun q : ℝ × ℝ => cvD fn23Params q.1 q.2 (a3Fn q.1 q.2)) _ q := c_cu.mul c_da3
  have c_cSc : ContinuousWithinAt (fun q : ℝ × ℝ => cScD fn23Params q.1 q.2 (a3Fn q.1 q.2)) _ q := ((c_cv.pow 2).mul (c_ti2.inv₀ hti2)).add ((c_cu.pow 2).mul (continuousWithinAt_const (b := fn23Params.τu⁻¹)))
  have c_bSb : ContinuousWithinAt (fun q : ℝ × ℝ => bSbD fn23Params q.1 q.2 (a3Fn q.1 q.2)) _ q := (c_lam3.pow 2).mul (((c_da3.pow 2).mul (c_ti2.inv₀ hti2)).add (continuousWithinAt_const (b := fn23Params.τu⁻¹)))
  have c_bSc : ContinuousWithinAt (fun q : ℝ × ℝ => bScD fn23Params q.1 q.2 (a3Fn q.1 q.2)) _ q := c_lam3.mul (((c_da3.mul c_cv).mul (c_ti2.inv₀ hti2)).add (c_cu.mul (continuousWithinAt_const (b := fn23Params.τu⁻¹))))
  have c_s00 : ContinuousWithinAt (fun q : ℝ × ℝ => s00D fn23Params q.1 q.2 (a3Fn q.1 q.2)) _ q := c_V3.add c_cSc
  have c_detS2 : ContinuousWithinAt (fun q : ℝ × ℝ => detS2Raw fn23Params q.1 q.2 (a3Fn q.1 q.2)) _ q := (c_s00.mul c_bSb).sub (c_bSc.pow 2)
  have c_h200 : ContinuousWithinAt (fun q : ℝ × ℝ => h200D fn23Params q.1 q.2 (a3Fn q.1 q.2)) _ q := c_bSb.mul (c_detS2.inv₀ hdetS)
  have c_h201 : ContinuousWithinAt (fun q : ℝ × ℝ => h201D fn23Params q.1 q.2 (a3Fn q.1 q.2)) _ q := c_bSc.neg.mul (c_detS2.inv₀ hdetS)
  have c_h211 : ContinuousWithinAt (fun q : ℝ × ℝ => h211Raw fn23Params q.1 q.2 (a3Fn q.1 q.2)) _ q := c_s00.mul (c_detS2.inv₀ hdetS)
  have c_Cz0 : ContinuousWithinAt (fun q : ℝ × ℝ => Cz0D fn23Params q.1 q.2 (a3Fn q.1 q.2)) _ q := (c_h211.sub c_h201).mul ((continuousWithinAt_const (b := fn23Params.β)).mul c_p3r)
  have c_aP2 : ContinuousWithinAt (fun q : ℝ × ℝ => aP2Raw fn23Params q.1 q.2 (a3Fn q.1 q.2)) _ q := (c2.mul (c_Cz0.add (continuousWithinAt_const (b := fn23Params.γ⁻¹)))).mul (c_h211.inv₀ hh211)
  have c_p2r : ContinuousWithinAt (fun q : ℝ × ℝ => p2rD fn23Params q.1 q.2 (a3Fn q.1 q.2)) _ q := c_aP2.mul (c2.inv₀ h2)
  have c_lam2 : ContinuousWithinAt (fun q : ℝ × ℝ => lam2Raw fn23Params q.1 q.2 (a3Fn q.1 q.2)) _ q := c_p2r.add (((((continuousWithinAt_const (b := (1 : ℝ))).sub c_aP2).mul c_da2).mul (continuousWithinAt_const (b := fn23Params.τu))).mul (c_tau2.inv₀ ht2))
  have c_m00 : ContinuousWithinAt (fun q : ℝ × ℝ => m00D fn23Params q.1 q.2 (a3Fn q.1 q.2)) _ q := (continuousWithinAt_const (b := (1 : ℝ))).sub (c_lam3.mul c_da3)
  have c_m01 : ContinuousWithinAt (fun q : ℝ × ℝ => m01D fn23Params q.1 q.2 (a3Fn q.1 q.2)) _ q := ((continuousWithinAt_const (b := fn23Params.β)).mul c_p3r).neg
  have c_m10 : ContinuousWithinAt (fun q : ℝ × ℝ => m10D fn23Params q.1 q.2 (a3Fn q.1 q.2)) _ q := c_lam3.mul c_da3
  have c_m11 : ContinuousWithinAt (fun q : ℝ × ℝ => m11D fn23Params q.1 q.2 (a3Fn q.1 q.2)) _ q := ((continuousWithinAt_const (b := fn23Params.β)).mul c_p3r).sub c_p2r
  have c_kud : ContinuousWithinAt (fun q : ℝ × ℝ => kudD fn23Params q.1 q.2) _ q := (((continuousWithinAt_const (b := fn23Params.τu)).mul c_da2).mul (c_ti2.inv₀ hti2)).sub (((continuousWithinAt_const (b := fn23Params.τu)).mul c_da2).mul (c_tau2.inv₀ ht2))
  have c_kvd : ContinuousWithinAt (fun q : ℝ × ℝ => kvdD fn23Params q.1 q.2) _ q := c_da2.mul c_kud
  have c_zfac : ContinuousWithinAt (fun q : ℝ × ℝ => zfacD fn23Params q.1 q.2) _ q := (continuousWithinAt_const (b := (1 : ℝ))).sub (((c2.mul (continuousWithinAt_const (b := fn23Params.τu))).mul c_da2).mul (c_tau2.inv₀ ht2))
  have c_c00 : ContinuousWithinAt (fun q : ℝ × ℝ => c00D fn23Params q.1 q.2 (a3Fn q.1 q.2)) _ q := (c_m00.mul c_kvd).add ((c_m01.mul c_zfac).mul c_da2)
  have c_c01 : ContinuousWithinAt (fun q : ℝ × ℝ => c01D fn23Params q.1 q.2 (a3Fn q.1 q.2)) _ q := (c_m00.mul c_kud).add (c_m01.mul c_zfac)
  have c_c10 : ContinuousWithinAt (fun q : ℝ × ℝ => c10D fn23Params q.1 q.2 (a3Fn q.1 q.2)) _ q := (c_m10.mul c_kvd).add ((c_m11.mul c_zfac).mul c_da2)
  have c_c11 : ContinuousWithinAt (fun q : ℝ × ℝ => c11D fn23Params q.1 q.2 (a3Fn q.1 q.2)) _ q := (c_m10.mul c_kud).add (c_m11.mul c_zfac)
  have c_hc00 : ContinuousWithinAt (fun q : ℝ × ℝ => hc00D fn23Params q.1 q.2 (a3Fn q.1 q.2)) _ q := (c_h200.mul c_c00).add (c_h201.mul c_c10)
  have c_hc01 : ContinuousWithinAt (fun q : ℝ × ℝ => hc01D fn23Params q.1 q.2 (a3Fn q.1 q.2)) _ q := (c_h200.mul c_c01).add (c_h201.mul c_c11)
  have c_hc10 : ContinuousWithinAt (fun q : ℝ × ℝ => hc10D fn23Params q.1 q.2 (a3Fn q.1 q.2)) _ q := (c_h201.mul c_c00).add (c_h211.mul c_c10)
  have c_hc11 : ContinuousWithinAt (fun q : ℝ × ℝ => hc11D fn23Params q.1 q.2 (a3Fn q.1 q.2)) _ q := (c_h201.mul c_c01).add (c_h211.mul c_c11)
  have c_q00 : ContinuousWithinAt (fun q : ℝ × ℝ => q00D fn23Params q.1 q.2 (a3Fn q.1 q.2)) _ q := c_ti1.add ((c_c00.mul c_hc00).add (c_c10.mul c_hc10))
  have c_q01 : ContinuousWithinAt (fun q : ℝ × ℝ => q01D fn23Params q.1 q.2 (a3Fn q.1 q.2)) _ q := (c_c00.mul c_hc01).add (c_c10.mul c_hc11)
  have c_q11 : ContinuousWithinAt (fun q : ℝ × ℝ => q11D fn23Params q.1 q.2 (a3Fn q.1 q.2)) _ q := (continuousWithinAt_const (b := fn23Params.τu)).add ((c_c01.mul c_hc01).add (c_c11.mul c_hc11))
  have c_detQ1 : ContinuousWithinAt (fun q : ℝ × ℝ => detQ1Raw fn23Params q.1 q.2 (a3Fn q.1 q.2)) _ q := (c_q00.mul c_q11).sub (c_q01.pow 2)
  have c_b0 : ContinuousWithinAt (fun q : ℝ × ℝ => b0D fn23Params q.1 q.2 (a3Fn q.1 q.2)) _ q := c_lam2.mul c_da2
  have c_bq0 : ContinuousWithinAt (fun q : ℝ × ℝ => bq0D fn23Params q.1 q.2 (a3Fn q.1 q.2)) _ q := ((c_q11.mul c_b0).sub (c_q01.mul c_lam2)).mul (c_detQ1.inv₀ hdetQ)
  have c_bq1 : ContinuousWithinAt (fun q : ℝ × ℝ => bq1D fn23Params q.1 q.2 (a3Fn q.1 q.2)) _ q := ((c_q01.neg.mul c_b0).add (c_q00.mul c_lam2)).mul (c_detQ1.inv₀ hdetQ)
  have c_denom1 : ContinuousWithinAt (fun q : ℝ × ℝ => denom1Raw fn23Params q.1 q.2 (a3Fn q.1 q.2)) _ q := (c_b0.mul c_bq0).add (c_lam2.mul c_bq1)
  have c_h1 : ContinuousWithinAt (fun q : ℝ × ℝ => h1D fn23Params q.1 q.2 (a3Fn q.1 q.2)) _ q := c_denom1.inv₀ hden1
  have c_g00 : ContinuousWithinAt (fun q : ℝ × ℝ => g00D fn23Params q.1 q.2) _ q := c_tau1.mul (c_tau2.inv₀ ht2)
  have c_g10 : ContinuousWithinAt (fun q : ℝ × ℝ => g10D fn23Params q.1 q.2) _ q := c_zfac.mul c_da2
  have c_qb00 : ContinuousWithinAt (fun q : ℝ × ℝ => qb00D fn23Params q.1 q.2 (a3Fn q.1 q.2)) _ q := (c_m00.mul c_g00).add (c_m01.mul c_g10)
  have c_qb10 : ContinuousWithinAt (fun q : ℝ × ℝ => qb10D fn23Params q.1 q.2 (a3Fn q.1 q.2)) _ q := (c_m10.mul c_g00).add (c_m11.mul c_g10)
  have c_t0 : ContinuousWithinAt (fun q : ℝ × ℝ => t0D fn23Params q.1 q.2 (a3Fn q.1 q.2)) _ q := (c_c00.mul c_bq0).add (c_c01.mul c_bq1)
  have c_t1v : ContinuousWithinAt (fun q : ℝ × ℝ => t1vD fn23Params q.1 q.2 (a3Fn q.1 q.2)) _ q := (c_c10.mul c_bq0).add (c_c11.mul c_bq1)
  have c_ht0 : ContinuousWithinAt (fun q : ℝ × ℝ => ht0D fn23Params q.1 q.2 (a3Fn q.1 q.2)) _ q := (c_h200.mul c_t0).add (c_h201.mul c_t1v)
  have c_ht1 : ContinuousWithinAt (fun q : ℝ × ℝ => ht1D fn23Params q.1 q.2 (a3Fn q.1 q.2)) _ q := (c_h201.mul c_t0).add (c_h211.mul c_t1v)
  have c_w0 : ContinuousWithinAt (fun q : ℝ × ℝ => w0D fn23Params q.1 q.2 (a3Fn q.1 q.2)) (Set.Icc x0 x1 ×ˢ Set.Icc y0 y1) q := c_h1.mul ((c_lam2.mul c_da2).sub ((c_qb00.mul c_ht0).add (c_qb10.mul c_ht1)))
  exact c1.sub (((continuousWithinAt_const (b := fn23Params.γ)).mul c_aE1).mul c_w0)

attribute [local irreducible] r1Raw w0D qb00D qb10D g00D g10D qb01D qb11D h1D denom1Raw detQ1Raw b0D bq0D bq1D ht0D ht1D t0D t1vD q00D q01D q11D hc00D hc01D hc10D hc11D c00D c01D c10D c11D h200D h201D h211Raw detS2Raw s00D bSbD bScD cScD cvD cuD V3D p3rD p2rD aP2Raw Cz0D lam2Raw m00D m01D m10D m11D kudD kvdD zfacD

set_option maxHeartbeats 1600000 in
/-- Helper: given a box certificate, invoke `exists_root_2d_box` on `r₁` and `r₂ ∘ a₃`. -/
private lemma exists_eq_in_box
    {x0 x1 y0 y1 z0 z1 : ℝ}
    (hx : x0 ≤ x1) (hy : y0 < y1) (hz : z0 < z1)
    (hx0_pos : 0 < x0) (hy0_pos : 0 < y0) (hz0_pos : 0 < z0)
    (hf3_lo : ∀ a1 ∈ Set.Icc x0 x1, ∀ a2 ∈ Set.Icc y0 y1, f3T23Z fn23Params a1 a2 z0 < 0)
    (hf3_hi : ∀ a1 ∈ Set.Icc x0 x1, ∀ a2 ∈ Set.Icc y0 y1, 0 < f3T23Z fn23Params a1 a2 z1)
    (hr2_lo : ∀ a1 ∈ Set.Icc x0 x1, ∀ a3 ∈ Set.Icc z0 z1, r2Raw fn23Params a1 y0 a3 < 0)
    (hr2_hi : ∀ a1 ∈ Set.Icc x0 x1, ∀ a3 ∈ Set.Icc z0 z1, 0 < r2Raw fn23Params a1 y1 a3)
    (hdr2 : ∀ a1 ∈ Set.Icc x0 x1, ∀ a2 ∈ Set.Icc y0 y1, ∀ a3 ∈ Set.Icc z0 z1,
      0 < dr2Raw fn23Params a1 a2 a3 ∧ 0 < df3da3 fn23Params a1 a2 a3 ∧ den2Raw fn23Params a1 a2 a3 ≠ 0)
    (hdetS2_pos : ∀ a1 ∈ Set.Icc x0 x1, ∀ a2 ∈ Set.Icc y0 y1, ∀ a3 ∈ Set.Icc z0 z1,
      0 < detS2Raw fn23Params a1 a2 a3)
    (hh211_pos : ∀ a1 ∈ Set.Icc x0 x1, ∀ a2 ∈ Set.Icc y0 y1, ∀ a3 ∈ Set.Icc z0 z1,
      0 < h211Raw fn23Params a1 a2 a3)
    (hdetQ1_pos : ∀ a1 ∈ Set.Icc x0 x1, ∀ a2 ∈ Set.Icc y0 y1, ∀ a3 ∈ Set.Icc z0 z1,
      0 < detQ1Raw fn23Params a1 a2 a3)
    (hdenom1_pos : ∀ a1 ∈ Set.Icc x0 x1, ∀ a2 ∈ Set.Icc y0 y1, ∀ a3 ∈ Set.Icc z0 z1,
      0 < denom1Raw fn23Params a1 a2 a3)
    (haP1_pos : ∀ a1 ∈ Set.Icc x0 x1, ∀ a2 ∈ Set.Icc y0 y1, ∀ a3 ∈ Set.Icc z0 z1,
      0 < aP1Raw fn23Params a1 a2 a3)
    (haP2_pos : ∀ a1 ∈ Set.Icc x0 x1, ∀ a2 ∈ Set.Icc y0 y1, ∀ a3 ∈ Set.Icc z0 z1,
      0 < aP2Raw fn23Params a1 a2 a3)
    (haP3_pos : ∀ a1 ∈ Set.Icc x0 x1, ∀ a2 ∈ Set.Icc y0 y1, ∀ a3 ∈ Set.Icc z0 z1,
      0 < aP3Raw fn23Params a1 a2 a3)
    (hr1_left : ∀ a2 ∈ Set.Icc y0 y1, ∀ a3 ∈ Set.Icc z0 z1,
      f3T23Z fn23Params x0 a2 a3 = 0 → r2Raw fn23Params x0 a2 a3 = 0 →
      r1Raw fn23Params x0 a2 a3 < 0)
    (hr1_right : ∀ a2 ∈ Set.Icc y0 y1, ∀ a3 ∈ Set.Icc z0 z1,
      f3T23Z fn23Params x1 a2 a3 = 0 → r2Raw fn23Params x1 a2 a3 = 0 →
      0 < r1Raw fn23Params x1 a2 a3) :
    ∃ a1 ∈ Set.Icc x0 x1, ∃ a2 ∈ Set.Icc y0 y1, ∃ a3 ∈ Set.Icc z0 z1,
      IsLinearEqT23Z fn23Params a1 a2 a3 := by
  obtain ⟨a3Fn, ha3_spec, _, ha3_cont, ha3_deriv⟩ :=
    continuous_a3_on_box hz hf3_lo hf3_hi (fun a1 h1 a2 h2 a3 h3 => (hdr2 a1 h1 a2 h2 a3 h3).2.1)
  let r2c : ℝ → ℝ → ℝ := fun a1 a2 => r2Raw fn23Params a1 a2 (a3Fn a1 a2)
  let r1c : ℝ → ℝ → ℝ := fun a1 a2 => r1Raw fn23Params a1 a2 (a3Fn a1 a2)
  have hden_ne : ∀ a1 ∈ Set.Icc x0 x1, ∀ a2 ∈ Set.Icc y0 y1,
      den2Raw fn23Params a1 a2 (a3Fn a1 a2) ≠ 0 :=
    fun a1 h1 a2 h2 => (hdr2 a1 h1 a2 h2 _ (ha3_spec a1 h1 a2 h2).1).2.2
  have htau3_pos : ∀ a1 a2 a3 : ℝ, 0 < tau3D fn23Params a1 a2 a3 := by
    intro a1 a2 a3; unfold tau3D tau2D tau1D fn23Params; positivity
  have hr2c_cont : ContinuousOn (fun q : ℝ × ℝ => r2c q.1 q.2) (Set.Icc x0 x1 ×ˢ Set.Icc y0 y1) := by
    intro q hq
    unfold r2c r2Raw
    dsimp only
    have ha3_at := ha3_cont q hq
    have hden_q := hden_ne q.1 hq.1 q.2 hq.2
    unfold den2Raw at hden_q; dsimp only at hden_q
    have hdq : 1 + (fn23Params.τv + fn23Params.τu * q.1 ^ 2 +
        fn23Params.τu * (q.2 - fn23Params.β * q.1) ^ 2 +
        fn23Params.τu * (a3Fn q.1 q.2 - fn23Params.β * q.2) ^ 2 + fn23Params.τ1) * fn23Params.τδ⁻¹ +
        fn23Params.γ * fn23Params.τu * (a3Fn q.1 q.2 - fn23Params.β * q.2) ≠ 0 := by
      intro h; exact hden_q (by linarith only [h])
    fun_prop (disch := assumption)
  have hr1c_cont : ContinuousOn (fun q : ℝ × ℝ => r1c q.1 q.2) (Set.Icc x0 x1 ×ˢ Set.Icc y0 y1) := by
    intro q hq
    have ha3_m := (ha3_spec q.1 hq.1 q.2 hq.2).1
    exact continuousWithinAt_r1Raw_comp hx0_pos hy0_pos hz0_pos q hq ha3_m (ha3_cont q hq)
      (ne_of_gt (hdetS2_pos q.1 hq.1 q.2 hq.2 _ ha3_m))
      (ne_of_gt (hh211_pos q.1 hq.1 q.2 hq.2 _ ha3_m))
      (ne_of_gt (hdetQ1_pos q.1 hq.1 q.2 hq.2 _ ha3_m))
      (ne_of_gt (hdenom1_pos q.1 hq.1 q.2 hq.2 _ ha3_m))
  have hr2c_mono : ∀ a1 ∈ Set.Icc x0 x1, StrictMonoOn (r2c a1) (Set.Icc y0 y1) := by
    intro a1 h1
    refine strictMonoOn_of_deriv_pos (convex_Icc y0 y1) ?_ ?_
    · intro y hy; exact (hasDerivWithinAt_r2_comp (ha3_deriv a1 h1 y hy) (hden_ne a1 h1 y hy)).continuousWithinAt
    · intro y hy_int
      have hy_m : y ∈ Set.Icc y0 y1 := interior_subset hy_int
      have hd_within := hasDerivWithinAt_r2_comp (ha3_deriv a1 h1 y hy_m) (hden_ne a1 h1 y hy_m)
      have hd_at : HasDerivAt (r2c a1) (dr2Raw fn23Params a1 y (a3Fn a1 y)) y :=
        hd_within.hasDerivAt (by rw [interior_Icc] at hy_int; exact Icc_mem_nhds hy_int.1 hy_int.2)
      rw [hd_at.deriv]
      exact (hdr2 a1 h1 y hy_m _ (ha3_spec a1 h1 y hy_m).1).1
  have hr2c_lo : ∀ a1 ∈ Set.Icc x0 x1, r2c a1 y0 < 0 :=
    fun a1 h1 => hr2_lo a1 h1 _ (ha3_spec a1 h1 y0 ⟨le_rfl, le_of_lt hy⟩).1
  have hr2c_hi : ∀ a1 ∈ Set.Icc x0 x1, 0 < r2c a1 y1 :=
    fun a1 h1 => hr2_hi a1 h1 _ (ha3_spec a1 h1 y1 ⟨le_of_lt hy, le_rfl⟩).1
  have hr1c_lo : ∀ a2 ∈ Set.Icc y0 y1, r2c x0 a2 = 0 → r1c x0 a2 < 0 :=
    fun a2 h2 hr20 => hr1_left a2 h2 _ (ha3_spec x0 ⟨le_rfl, hx⟩ a2 h2).1
      (ha3_spec x0 ⟨le_rfl, hx⟩ a2 h2).2 hr20
  have hr1c_hi : ∀ a2 ∈ Set.Icc y0 y1, r2c x1 a2 = 0 → 0 < r1c x1 a2 :=
    fun a2 h2 hr20 => hr1_right a2 h2 _ (ha3_spec x1 ⟨hx, le_rfl⟩ a2 h2).1
      (ha3_spec x1 ⟨hx, le_rfl⟩ a2 h2).2 hr20
  obtain ⟨a1, ha1_m, a2, ha2_m, hr1_eq, hr2_eq⟩ :=
    exists_root_2d_box hx hy hr1c_cont hr2c_cont hr2c_mono hr2c_lo hr2c_hi hr1c_lo hr1c_hi
  let a3 := a3Fn a1 a2
  have ha3_m := (ha3_spec a1 ha1_m a2 ha2_m).1
  have hf3_eq := (ha3_spec a1 ha1_m a2 ha2_m).2
  have hdetS := hdetS2_pos a1 ha1_m a2 ha2_m a3 ha3_m
  have hbell := r2Raw_zero_iff_bellman fn23Params a1 a2 a3
    (lt_of_lt_of_le hz0_pos ha3_m.1) hf3_eq hdetS (hden_ne a1 ha1_m a2 ha2_m) hr2_eq
  exact ⟨a1, ha1_m, a2, ha2_m, a3, ha3_m,
    lt_of_lt_of_le hx0_pos ha1_m.1,
    lt_of_lt_of_le hy0_pos ha2_m.1,
    lt_of_lt_of_le hz0_pos ha3_m.1,
    hf3_eq, hbell, hr1_eq, hdetS,
    hh211_pos a1 ha1_m a2 ha2_m a3 ha3_m,
    hdetQ1_pos a1 ha1_m a2 ha2_m a3 ha3_m,
    hdenom1_pos a1 ha1_m a2 ha2_m a3 ha3_m,
    haP1_pos a1 ha1_m a2 ha2_m a3 ha3_m,
    haP2_pos a1 ha1_m a2 ha2_m a3 ha3_m,
    haP3_pos a1 ha1_m a2 ha2_m a3 ha3_m⟩

/-- Helper: localize a root of `f₃(x, y, ·)` and `r₂(x, ·, a₃(x, ·))` into a tiny edge subbox. -/
private lemma localize_edge
    {x y0 y1 z0 z1 ye0 ye1 ze0 ze1 : ℝ}
    (hy_sub : ye0 ∈ Set.Icc y0 y1 ∧ ye1 ∈ Set.Icc y0 y1 ∧ ye0 < ye1)
    (hz_sub : ze0 ∈ Set.Icc z0 z1 ∧ ze1 ∈ Set.Icc z0 z1 ∧ ze0 < ze1)
    (hf3_e_lo : ∀ y ∈ Set.Icc ye0 ye1, f3T23Z fn23Params x y ze0 < 0)
    (hf3_e_hi : ∀ y ∈ Set.Icc ye0 ye1, 0 < f3T23Z fn23Params x y ze1)
    (hr2_e_lo : ∀ z ∈ Set.Icc ze0 ze1, r2Raw fn23Params x ye0 z < 0)
    (hr2_e_hi : ∀ z ∈ Set.Icc ze0 ze1, 0 < r2Raw fn23Params x ye1 z)
    (hf3_b_lo : ∀ y ∈ Set.Icc y0 y1, f3T23Z fn23Params x y z0 < 0)
    (hf3_b_hi : ∀ y ∈ Set.Icc y0 y1, 0 < f3T23Z fn23Params x y z1)
    (hdr2_b : ∀ y ∈ Set.Icc y0 y1, ∀ z ∈ Set.Icc z0 z1,
      0 < dr2Raw fn23Params x y z ∧ 0 < df3da3 fn23Params x y z ∧ den2Raw fn23Params x y z ≠ 0)
    (ha2 : ℝ) (ha2_m : ha2 ∈ Set.Icc y0 y1)
    (ha3 : ℝ) (ha3_m : ha3 ∈ Set.Icc z0 z1)
    (hf3_0 : f3T23Z fn23Params x ha2 ha3 = 0)
    (hr2_0 : r2Raw fn23Params x ha2 ha3 = 0) :
    ha2 ∈ Set.Icc ye0 ye1 ∧ ha3 ∈ Set.Icc ze0 ze1 := by
  obtain ⟨a3Fn, ha3_spec, ha3_uniq, _, ha3_deriv⟩ :=
    continuous_a3_on_box (x0 := x) (x1 := x) (y0 := y0) (y1 := y1) (z0 := z0) (z1 := z1)
      (by linarith [hz_sub.1.1, hz_sub.2.1.2, hz_sub.2.2])
      (fun a1 h1 a2 h2 => by have : a1 = x := le_antisymm h1.2 h1.1; subst this; exact hf3_b_lo a2 h2)
      (fun a1 h1 a2 h2 => by have : a1 = x := le_antisymm h1.2 h1.1; subst this; exact hf3_b_hi a2 h2)
      (fun a1 h1 a2 h2 a3 h3 => by have : a1 = x := le_antisymm h1.2 h1.1; subst this; exact (hdr2_b a2 h2 a3 h3).2.1)
  have hx_m : x ∈ Set.Icc x x := ⟨le_rfl, le_rfl⟩
  have ha3_in_e : ∀ y ∈ Set.Icc ye0 ye1, a3Fn x y ∈ Set.Icc ze0 ze1 := by
    intro y hy
    have hcont : ContinuousOn (fun z => f3T23Z fn23Params x y z) (Set.Icc ze0 ze1) := by
      unfold f3T23Z; fun_prop
    obtain ⟨z', hz'_m, hz'_eq⟩ := intermediate_value_Icc (le_of_lt hz_sub.2.2) hcont
      ⟨le_of_lt (hf3_e_lo y hy), le_of_lt (hf3_e_hi y hy)⟩
    have hy_b : y ∈ Set.Icc y0 y1 := ⟨le_trans hy_sub.1.1 hy.1, le_trans hy.2 hy_sub.2.1.2⟩
    have hz'_b : z' ∈ Set.Icc z0 z1 := ⟨le_trans hz_sub.1.1 hz'_m.1, le_trans hz'_m.2 hz_sub.2.1.2⟩
    have heq := ha3_uniq x hx_m y hy_b z' hz'_b hz'_eq
    rw [← heq]; exact hz'_m
  let r2c : ℝ → ℝ := fun y => r2Raw fn23Params x y (a3Fn x y)
  have hr2c_cont : ContinuousOn r2c (Set.Icc y0 y1) := by
    intro y hy
    have hden_ne := (hdr2_b y hy _ (ha3_spec x hx_m y hy).1).2.2
    exact (hasDerivWithinAt_r2_comp (ha3_deriv x hx_m y hy) hden_ne).continuousWithinAt
  have hr2c_mono : StrictMonoOn r2c (Set.Icc y0 y1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc y0 y1) hr2c_cont ?_
    intro y hy_int
    have hy_m : y ∈ Set.Icc y0 y1 := interior_subset hy_int
    have hden_ne := (hdr2_b y hy_m _ (ha3_spec x hx_m y hy_m).1).2.2
    have hd := (hasDerivWithinAt_r2_comp (ha3_deriv x hx_m y hy_m) hden_ne).hasDerivAt
      (by rw [interior_Icc] at hy_int; exact Icc_mem_nhds hy_int.1 hy_int.2)
    rw [hd.deriv]
    exact (hdr2_b y hy_m _ (ha3_spec x hx_m y hy_m).1).1
  have hr2c_ye0 : r2c ye0 < 0 := hr2_e_lo _ (ha3_in_e ye0 ⟨le_rfl, le_of_lt hy_sub.2.2⟩)
  have hr2c_ye1 : 0 < r2c ye1 := hr2_e_hi _ (ha3_in_e ye1 ⟨le_of_lt hy_sub.2.2, le_rfl⟩)
  have ha3_eq : ha3 = a3Fn x ha2 := ha3_uniq x hx_m ha2 ha2_m ha3 ha3_m hf3_0
  have hr2c_ha2 : r2c ha2 = 0 := by dsimp [r2c]; rw [← ha3_eq]; exact hr2_0
  have ha2_in_e : ha2 ∈ Set.Icc ye0 ye1 := by
    constructor
    · by_contra h; push Not at h
      exact lt_irrefl (0 : ℝ) (by linarith only [hr2c_mono ha2_m hy_sub.1 h, hr2c_ha2, hr2c_ye0])
    · by_contra h; push Not at h
      exact lt_irrefl (0 : ℝ) (by linarith only [hr2c_mono hy_sub.2.1 ha2_m h, hr2c_ha2, hr2c_ye1])
  exact ⟨ha2_in_e, by rw [ha3_eq]; exact ha3_in_e ha2 ha2_in_e⟩

set_option maxHeartbeats 2400000 in
set_option linter.constructorNameAsVariable false in
/-- **Main Theorem 1 — Refutation of `ρ₁ ≥ ρ₂ > 1` (and Table 1 `α_{P₁} > α_{E₁}`)
strictly inside Footnote 23's exact simulation box.** -/
theorem refutes_restud2012_rho1_ge_rho2_fn23 :
    ∃ a1 ∈ Set.Icc ((14783999 / 50000000 : ℚ) : ℝ) ((14784199 / 50000000 : ℚ) : ℝ),
    ∃ a2 ∈ Set.Icc ((656623 / 1250000 : ℚ) : ℝ) ((26264971 / 50000000 : ℚ) : ℝ),
    ∃ a3 ∈ Set.Icc ((14176569 / 50000000 : ℚ) : ℝ) ((14176591 / 50000000 : ℚ) : ℝ),
      IsLinearEqT23Z fn23Params a1 a2 a3 ∧
      0 < lam1Raw fn23Params a1 a2 a3 ∧
      0 < lam2Raw fn23Params a1 a2 a3 ∧
      lam3Raw fn23Params a1 a2 a3 < 0 ∧
      aP1Raw fn23Params a1 a2 a3 < aE1Raw fn23Params a1 ∧
      rhoRaw fn23Params a1 a2 a3 a1 < rhoRaw fn23Params a1 a2 a3 a2 := by
  have hex := exists_eq_in_box
    (x0 := ((14783999 / 50000000 : ℚ) : ℝ)) (x1 := ((14784199 / 50000000 : ℚ) : ℝ))
    (y0 := ((656623 / 1250000 : ℚ) : ℝ)) (y1 := ((26264971 / 50000000 : ℚ) : ℝ))
    (z0 := ((14176569 / 50000000 : ℚ) : ℝ)) (z1 := ((14176591 / 50000000 : ℚ) : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun a1 h1 a2 h2 => s2_f3_lo a1 a2 h1 h2)
    (fun a1 h1 a2 h2 => s2_f3_hi a1 a2 h1 h2)
    (fun a1 h1 a3 h3 => s2_r2_lo a1 a3 h1 h3)
    (fun a1 h1 a3 h3 => s2_r2_hi a1 a3 h1 h3)
    (fun a1 h1 a2 h2 a3 h3 => s2_dr2_pos a1 a2 a3 h1 h2 h3)
    (fun a1 h1 a2 h2 a3 h3 => (s2_props a1 a2 a3 h1 h2 h3).1)
    (fun a1 h1 a2 h2 a3 h3 => (s2_props a1 a2 a3 h1 h2 h3).2.1)
    (fun a1 h1 a2 h2 a3 h3 => (s2_props a1 a2 a3 h1 h2 h3).2.2.1)
    (fun a1 h1 a2 h2 a3 h3 => (s2_props a1 a2 a3 h1 h2 h3).2.2.2.1)
    (fun a1 h1 a2 h2 a3 h3 => (s2_props a1 a2 a3 h1 h2 h3).2.2.2.2.1)
    (fun a1 h1 a2 h2 a3 h3 => (s2_props a1 a2 a3 h1 h2 h3).2.2.2.2.2.1)
    (fun a1 h1 a2 h2 a3 h3 => (s2_props a1 a2 a3 h1 h2 h3).2.2.2.2.2.2.1)
    (fun a2 ha2 a3 ha3 hf3 hr2 => by
      have hloc := localize_edge
        (x := ((14783999 / 50000000 : ℚ) : ℝ))
        (y0 := ((656623 / 1250000 : ℚ) : ℝ)) (y1 := ((26264971 / 50000000 : ℚ) : ℝ))
        (z0 := ((14176569 / 50000000 : ℚ) : ℝ)) (z1 := ((14176591 / 50000000 : ℚ) : ℝ))
        (ye0 := ((10505978116023 / 20000000000000 : ℚ) : ℝ)) (ye1 := ((10505978120023 / 20000000000000 : ℚ) : ℝ))
        (ze0 := ((1417658079131 / 5000000000000 : ℚ) : ℝ)) (ze1 := ((1417658079231 / 5000000000000 : ℚ) : ℝ))
        ⟨by constructor <;> norm_num, by constructor <;> norm_num, by norm_num⟩
        ⟨by constructor <;> norm_num, by constructor <;> norm_num, by norm_num⟩
        (fun y hy => s2_left_f3_lo _ y ⟨le_rfl, le_rfl⟩ hy)
        (fun y hy => s2_left_f3_hi _ y ⟨le_rfl, le_rfl⟩ hy)
        (fun z hz => s2_left_r2_lo _ z ⟨le_rfl, le_rfl⟩ hz)
        (fun z hz => s2_left_r2_hi _ z ⟨le_rfl, le_rfl⟩ hz)
        (fun y hy => s2_f3_lo _ y ⟨le_rfl, by norm_num⟩ hy)
        (fun y hy => s2_f3_hi _ y ⟨le_rfl, by norm_num⟩ hy)
        (fun y hy z hz => s2_dr2_pos _ y z ⟨le_rfl, by norm_num⟩ hy hz)
        a2 ha2 a3 ha3 hf3 hr2
      exact s2_left_r1_neg a2 a3 hloc.1 hloc.2)
    (fun a2 ha2 a3 ha3 hf3 hr2 => by
      have hloc := localize_edge
        (x := ((14784199 / 50000000 : ℚ) : ℝ))
        (y0 := ((656623 / 1250000 : ℚ) : ℝ)) (y1 := ((26264971 / 50000000 : ℚ) : ℝ))
        (z0 := ((14176569 / 50000000 : ℚ) : ℝ)) (z1 := ((14176591 / 50000000 : ℚ) : ℝ))
        (ye0 := ((26264945946839 / 50000000000000 : ℚ) : ℝ)) (ye1 := ((26264945956839 / 50000000000000 : ℚ) : ℝ))
        (ze0 := ((28353158789449 / 100000000000000 : ℚ) : ℝ)) (ze1 := ((28353158791449 / 100000000000000 : ℚ) : ℝ))
        ⟨by constructor <;> norm_num, by constructor <;> norm_num, by norm_num⟩
        ⟨by constructor <;> norm_num, by constructor <;> norm_num, by norm_num⟩
        (fun y hy => s2_right_f3_lo _ y ⟨le_rfl, le_rfl⟩ hy)
        (fun y hy => s2_right_f3_hi _ y ⟨le_rfl, le_rfl⟩ hy)
        (fun z hz => s2_right_r2_lo _ z ⟨le_rfl, le_rfl⟩ hz)
        (fun z hz => s2_right_r2_hi _ z ⟨le_rfl, le_rfl⟩ hz)
        (fun y hy => s2_f3_lo _ y ⟨by norm_num, le_rfl⟩ hy)
        (fun y hy => s2_f3_hi _ y ⟨by norm_num, le_rfl⟩ hy)
        (fun y hy z hz => s2_dr2_pos _ y z ⟨by norm_num, le_rfl⟩ hy hz)
        a2 ha2 a3 ha3 hf3 hr2
      exact s2_right_r1_pos a2 a3 hloc.1 hloc.2)
  obtain ⟨a1, ha1, a2, ha2, a3, ha3, heq⟩ := hex
  have hp := s2_props a1 a2 a3 ha1 ha2 ha3
  refine ⟨a1, ha1, a2, ha2, a3, ha3, heq,
    hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2, ?_⟩
  unfold rhoRaw kapD ti3D tau3D tau2D tau1D da3D da2D fn23Params
  dsimp only
  have hfac : 0 < (1 + (1 / 10 + 2 * a1 ^ 2 + 2 * (a2 - 9 / 10 * a1) ^ 2 +
      2 * (a3 - 9 / 10 * a2) ^ 2 + 1 / 10) * (10 : ℝ)⁻¹) / (3 * (1 / 10)) := by positivity
  have hlt : a1 < a2 := lt_of_le_of_lt ha1.2 (lt_of_lt_of_le (by norm_num) ha2.1)
  have hmul := mul_lt_mul_of_pos_right hlt hfac
  rw [mul_div_assoc, mul_div_assoc]
  exact hmul

set_option maxHeartbeats 2400000 in
set_option linter.constructorNameAsVariable false in
/-- **Main Theorem 2 — Second distinct equilibrium (refuting uniqueness and Table 1)
at the exact same Footnote-23 parameter vector `fn23Params`.** -/
theorem refutes_restud2012_uniqueness_fn23 :
    ∃ a1 ∈ Set.Icc ((14544839 / 50000000 : ℚ) : ℝ) ((14545839 / 50000000 : ℚ) : ℝ),
    ∃ a2 ∈ Set.Icc ((5814007 / 20000000 : ℚ) : ℝ) ((5814407 / 20000000 : ℚ) : ℝ),
    ∃ a3 ∈ Set.Icc ((3615223 / 12500000 : ℚ) : ℝ) ((3615473 / 12500000 : ℚ) : ℝ),
      IsLinearEqT23Z fn23Params a1 a2 a3 ∧
      0 < lam1Raw fn23Params a1 a2 a3 ∧
      0 < lam2Raw fn23Params a1 a2 a3 ∧
      0 < lam3Raw fn23Params a1 a2 a3 ∧
      aP1Raw fn23Params a1 a2 a3 < aE1Raw fn23Params a1 ∧
      rhoRaw fn23Params a1 a2 a3 a2 < rhoRaw fn23Params a1 a2 a3 a1 := by
  have hex := exists_eq_in_box
    (x0 := ((14544839 / 50000000 : ℚ) : ℝ)) (x1 := ((14545839 / 50000000 : ℚ) : ℝ))
    (y0 := ((5814007 / 20000000 : ℚ) : ℝ)) (y1 := ((5814407 / 20000000 : ℚ) : ℝ))
    (z0 := ((3615223 / 12500000 : ℚ) : ℝ)) (z1 := ((3615473 / 12500000 : ℚ) : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun a1 h1 a2 h2 => s1_f3_lo a1 a2 h1 h2)
    (fun a1 h1 a2 h2 => s1_f3_hi a1 a2 h1 h2)
    (fun a1 h1 a3 h3 => s1_r2_lo a1 a3 h1 h3)
    (fun a1 h1 a3 h3 => s1_r2_hi a1 a3 h1 h3)
    (fun a1 h1 a2 h2 a3 h3 => s1_dr2_pos a1 a2 a3 h1 h2 h3)
    (fun a1 h1 a2 h2 a3 h3 => (s1_props a1 a2 a3 h1 h2 h3).1)
    (fun a1 h1 a2 h2 a3 h3 => (s1_props a1 a2 a3 h1 h2 h3).2.1)
    (fun a1 h1 a2 h2 a3 h3 => (s1_props a1 a2 a3 h1 h2 h3).2.2.1)
    (fun a1 h1 a2 h2 a3 h3 => (s1_props a1 a2 a3 h1 h2 h3).2.2.2.1)
    (fun a1 h1 a2 h2 a3 h3 => (s1_props a1 a2 a3 h1 h2 h3).2.2.2.2.1)
    (fun a1 h1 a2 h2 a3 h3 => (s1_props a1 a2 a3 h1 h2 h3).2.2.2.2.2.1)
    (fun a1 h1 a2 h2 a3 h3 => (s1_props a1 a2 a3 h1 h2 h3).2.2.2.2.2.2.1)
    (fun a2 ha2 a3 ha3 hf3 hr2 => by
      have hloc := localize_edge
        (x := ((14544839 / 50000000 : ℚ) : ℝ))
        (y0 := ((5814007 / 20000000 : ℚ) : ℝ)) (y1 := ((5814407 / 20000000 : ℚ) : ℝ))
        (z0 := ((3615223 / 12500000 : ℚ) : ℝ)) (z1 := ((3615473 / 12500000 : ℚ) : ℝ))
        (ye0 := ((5814210157013 / 20000000000000 : ℚ) : ℝ)) (ye1 := ((5814214157013 / 20000000000000 : ℚ) : ℝ))
        (ze0 := ((7230703080377 / 25000000000000 : ℚ) : ℝ)) (ze1 := ((7230703580377 / 25000000000000 : ℚ) : ℝ))
        ⟨by constructor <;> norm_num, by constructor <;> norm_num, by norm_num⟩
        ⟨by constructor <;> norm_num, by constructor <;> norm_num, by norm_num⟩
        (fun y hy => s1_left_f3_lo _ y ⟨le_rfl, le_rfl⟩ hy)
        (fun y hy => s1_left_f3_hi _ y ⟨le_rfl, le_rfl⟩ hy)
        (fun z hz => s1_left_r2_lo _ z ⟨le_rfl, le_rfl⟩ hz)
        (fun z hz => s1_left_r2_hi _ z ⟨le_rfl, le_rfl⟩ hz)
        (fun y hy => s1_f3_lo _ y ⟨le_rfl, by norm_num⟩ hy)
        (fun y hy => s1_f3_hi _ y ⟨le_rfl, by norm_num⟩ hy)
        (fun y hy z hz => s1_dr2_pos _ y z ⟨le_rfl, by norm_num⟩ hy hz)
        a2 ha2 a3 ha3 hf3 hr2
      exact s1_left_r1_neg a2 a3 hloc.1 hloc.2)
    (fun a2 ha2 a3 ha3 hf3 hr2 => by
      have hloc := localize_edge
        (x := ((14545839 / 50000000 : ℚ) : ℝ))
        (y0 := ((5814007 / 20000000 : ℚ) : ℝ)) (y1 := ((5814407 / 20000000 : ℚ) : ℝ))
        (z0 := ((3615223 / 12500000 : ℚ) : ℝ)) (z1 := ((3615473 / 12500000 : ℚ) : ℝ))
        (ye0 := ((29070999165047 / 100000000000000 : ℚ) : ℝ)) (ye1 := ((29071019165047 / 100000000000000 : ℚ) : ℝ))
        (ze0 := ((28922753433383 / 100000000000000 : ℚ) : ℝ)) (ze1 := ((28922755433383 / 100000000000000 : ℚ) : ℝ))
        ⟨by constructor <;> norm_num, by constructor <;> norm_num, by norm_num⟩
        ⟨by constructor <;> norm_num, by constructor <;> norm_num, by norm_num⟩
        (fun y hy => s1_right_f3_lo _ y ⟨le_rfl, le_rfl⟩ hy)
        (fun y hy => s1_right_f3_hi _ y ⟨le_rfl, le_rfl⟩ hy)
        (fun z hz => s1_right_r2_lo _ z ⟨le_rfl, le_rfl⟩ hz)
        (fun z hz => s1_right_r2_hi _ z ⟨le_rfl, le_rfl⟩ hz)
        (fun y hy => s1_f3_lo _ y ⟨by norm_num, le_rfl⟩ hy)
        (fun y hy => s1_f3_hi _ y ⟨by norm_num, le_rfl⟩ hy)
        (fun y hy z hz => s1_dr2_pos _ y z ⟨by norm_num, le_rfl⟩ hy hz)
        a2 ha2 a3 ha3 hf3 hr2
      exact s1_right_r1_pos a2 a3 hloc.1 hloc.2)
  obtain ⟨a1, ha1, a2, ha2, a3, ha3, heq⟩ := hex
  have hp := s1_props a1 a2 a3 ha1 ha2 ha3
  refine ⟨a1, ha1, a2, ha2, a3, ha3, heq,
    hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2, ?_⟩
  unfold rhoRaw kapD ti3D tau3D tau2D tau1D da3D da2D fn23Params
  dsimp only
  have hfac : 0 < (1 + (1 / 10 + 2 * a1 ^ 2 + 2 * (a2 - 9 / 10 * a1) ^ 2 +
      2 * (a3 - 9 / 10 * a2) ^ 2 + 1 / 10) * (10 : ℝ)⁻¹) / (3 * (1 / 10)) := by positivity
  have hlt : a2 < a1 := lt_of_le_of_lt ha2.2 (lt_of_lt_of_le (by norm_num) ha1.1)
  have hmul := mul_lt_mul_of_pos_right hlt hfac
  rw [mul_div_assoc, mul_div_assoc]
  exact hmul

set_option maxHeartbeats 1600000 in
set_option linter.constructorNameAsVariable false in
/-- **Combined Corollary:** Footnote 23's exact parameter vector `fn23Params` admits at least
two strictly distinct positive linear equilibria `(a₁, a₂, a₃)` and `(a₁', a₂', a₃')`,
one with `ρ₁ < ρ₂` and both with `α_{P₁} < α_{E₁}`. -/
theorem fn23_multiplicity_and_refutation :
    ∃ a1 a2 a3 a1' a2' a3' : ℝ,
      IsLinearEqT23Z fn23Params a1 a2 a3 ∧
      IsLinearEqT23Z fn23Params a1' a2' a3' ∧
      a1' < a1 ∧ a2' < a2 ∧
      rhoRaw fn23Params a1 a2 a3 a1 < rhoRaw fn23Params a1 a2 a3 a2 ∧
      rhoRaw fn23Params a1' a2' a3' a2' < rhoRaw fn23Params a1' a2' a3' a1' ∧
      aP1Raw fn23Params a1 a2 a3 < aE1Raw fn23Params a1 := by
  obtain ⟨a1, ha1, a2, ha2, a3, _, heq, _, _, _, ht1, hrho⟩ := refutes_restud2012_rho1_ge_rho2_fn23
  obtain ⟨a1', ha1', a2', ha2', a3', _, heq', _, _, _, _, hrho'⟩ := refutes_restud2012_uniqueness_fn23
  exact ⟨a1, a2, a3, a1', a2', a3', heq, heq',
    lt_of_le_of_lt ha1'.2 (lt_of_lt_of_le (by norm_num) ha1.1), lt_of_le_of_lt ha2'.2 (lt_of_lt_of_le (by norm_num) ha2.1), hrho, hrho', ht1⟩

end CespaVives2012

#print axioms CespaVives2012.exists_root_2d_box
#print axioms CespaVives2012.r2Raw_zero_iff_bellman
#print axioms CespaVives2012.refutes_restud2012_rho1_ge_rho2_fn23
#print axioms CespaVives2012.refutes_restud2012_uniqueness_fn23
#print axioms CespaVives2012.fn23_multiplicity_and_refutation
