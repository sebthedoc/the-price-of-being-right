import Mathlib

/-!
# Result 7: The cost and risk of correcting, and not the size of the mistake, can set the error

Formalization draft of **Result 7** (Theorem 7.2, `cr:thm:risk`; Assumption `cr:ass:risk`)
from *The Price of Being Right* (Sebastian Sonntag, Tampere University, Edition v53.52).

Status: Compiled cleanly under Lean 4.36 / Mathlib via `lean_slot.sh` (exit code 0, zero
errors, zero warnings, zero `sorry`, zero `admit`, zero `native_decide`, standard axioms only).

## Structure
1. Mean-variance optimal demand and certainty equivalent (`mv_complete_square`,
   `mv_optimal_demand_unique`, `mv_max_certainty_equiv`, `mv_total_risk_bearing_demand`).
2. Part (a): Unique market clearing and error absorption (`clearing_iff`,
   `clearing_existsUnique`, `corrector_holding`, `absorbed_share_bounds`,
   `absorbed_share_add_remaining`, `clearing_positive_supply`).
3. Finite discrete probability space `FinProb` with expectation linearity, triangle/Jensen
   inequality, and Cauchy–Schwarz inequality.
4. Part (b): Two-sided expected error bounds and `L²` variance decomposition
   (`gap_abs_eq`, `L2_decomp`, `L2_error`, `L2_lower_bound`, `gap_upper_bound`,
   `gap_lower_bound`, `gap_two_sided_bound`).
5. Part (c): Risk-bearing capacity requirement (`share_iff`,
   `capacity_requirement_of_gap_le`).
6. Part (d): Free entry — **Result 7** (`expectedEntryPayoff`,
   `expectedEntryPayoff_pos`, `expectedEntryPayoff_strictAntiOn`,
   `expectedEntryPayoff_tendsto_zero`, `FreeEntryEquil`, `freeEntry_existsUnique`,
   `freeEntry_mse_eq_min`, `result7_free_entry`, `result7_mistake_independence`,
   `result7_positive_floor`, `result7_population_floor`, `result7_rms_eq_min`).
7. Comparative statics for the cap `2 * χ * g * ω²` and equilibrium MSE `min V₁ (2 * χ * g * ω²)`.
8. CARA–normal remark (`cara_normal_gt_mv`).
9. Concrete nonvacuous witnesses from the worked numerical example and table (Section 3),
   plus the 4-state orthogonal finite-population witness verifying parts (a)–(d).
10. `#print axioms` verification block for all main theorems.
-/

open scoped BigOperators
open Finset Real Filter

namespace Result7

/-! ## 1. Mean-variance optimal demand and certainty equivalent -/

/-- Certainty-equivalent utility of a corrector holding `q` units at price `p`,
when payoff is `μ + η` with `E[η] = 0`, `Var(η) = ω²`, and risk aversion `g`. -/
noncomputable def mvUtility (μ p g ω2 q : ℝ) : ℝ :=
  q * (μ - p) - (1 / 2 : ℝ) * g * ω2 * q ^ 2

/-- Optimal corrector demand `q* = (μ - p) / (g * ω²)`. -/
noncomputable def optimalDemand (μ p g ω2 : ℝ) : ℝ :=
  (μ - p) / (g * ω2)

/-- Maximized certainty-equivalent gain `(μ - p)² / (2 * g * ω²)`. -/
noncomputable def maxCertaintyEquiv (μ p g ω2 : ℝ) : ℝ :=
  (μ - p) ^ 2 / (2 * g * ω2)

/-- Exact completion of the square for mean-variance utility. -/
theorem mv_complete_square (μ p g ω2 q : ℝ) (hg : g ≠ 0) (hω2 : ω2 ≠ 0) :
    mvUtility μ p g ω2 q =
      maxCertaintyEquiv μ p g ω2 -
        (1 / 2 : ℝ) * g * ω2 * (q - optimalDemand μ p g ω2) ^ 2 := by
  unfold mvUtility maxCertaintyEquiv optimalDemand
  field_simp [hg, hω2]
  ring

/-- `q* = (μ - p) / (g * ω²)` attains the maximum certainty-equivalent gain. -/
theorem mv_utility_at_optimal (μ p g ω2 : ℝ) (hg : g ≠ 0) (hω2 : ω2 ≠ 0) :
    mvUtility μ p g ω2 (optimalDemand μ p g ω2) = maxCertaintyEquiv μ p g ω2 := by
  rw [mv_complete_square μ p g ω2 _ hg hω2]
  ring

/-- `q* = (μ - p) / (g * ω²)` strictly dominates every other position when `g > 0, ω² > 0`. -/
theorem mv_optimal_demand_unique (μ p g ω2 q : ℝ) (hg : 0 < g) (hω2 : 0 < ω2) :
    mvUtility μ p g ω2 q ≤ maxCertaintyEquiv μ p g ω2 ∧
      (mvUtility μ p g ω2 q = maxCertaintyEquiv μ p g ω2 ↔ q = optimalDemand μ p g ω2) := by
  have hsq : mvUtility μ p g ω2 q =
      maxCertaintyEquiv μ p g ω2 -
        (1 / 2 : ℝ) * g * ω2 * (q - optimalDemand μ p g ω2) ^ 2 :=
    mv_complete_square μ p g ω2 q hg.ne' hω2.ne'
  have hc : 0 < (1 / 2 : ℝ) * g * ω2 := by positivity
  constructor
  · rw [hsq]
    have hnn : 0 ≤ (1 / 2 : ℝ) * g * ω2 * (q - optimalDemand μ p g ω2) ^ 2 := by
      exact mul_nonneg hc.le (sq_nonneg _)
    linarith
  · rw [hsq]
    constructor
    · intro heq
      have hz : (1 / 2 : ℝ) * g * ω2 * (q - optimalDemand μ p g ω2) ^ 2 = 0 := by linarith
      have hsqz : (q - optimalDemand μ p g ω2) ^ 2 = 0 :=
        (mul_eq_zero.mp hz).resolve_left hc.ne'
      have hqz : q - optimalDemand μ p g ω2 = 0 := sq_eq_zero_iff.mp hsqz
      linarith
    · intro hq
      rw [hq]
      ring

/-- Aggregate corrector demand equals `R * (μ - p)` where `R = ∑ j, 1 / (g j * ω²)`. -/
theorem mv_total_risk_bearing_demand {ι : Type*} (s : Finset ι) (μ p ω2 : ℝ) (g : ι → ℝ) :
    (∑ j ∈ s, optimalDemand μ p (g j) ω2) = (∑ j ∈ s, 1 / (g j * ω2)) * (μ - p) := by
  unfold optimalDemand
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-! ## 2. Part (a): Unique market clearing and error absorption -/

/-- Net excess demand with zero net supply: mistaken investors plus risk-bearing correctors. -/
def excessDemand {ι : Type*} [Fintype ι] (c : ι → ℝ) (ε : ι → ℝ) (μ R p : ℝ) : ℝ :=
  (∑ i, c i * (μ + ε i - p)) + R * (μ - p)

/-- Algebraic rewrite of excess demand in terms of `A = ∑ cᵢ` and `D = ∑ cᵢ εᵢ`. -/
theorem excessDemand_eq {ι : Type*} [Fintype ι] (c ε : ι → ℝ) (μ R p : ℝ) :
    excessDemand c ε μ R p =
      ((∑ i, c i) + R) * (μ - p) + (∑ i, c i * ε i) := by
  unfold excessDemand
  have hsum : (∑ i, c i * (μ + ε i - p)) = (∑ i, c i) * (μ - p) + ∑ i, c i * ε i := by
    calc (∑ i, c i * (μ + ε i - p))
        = ∑ i, (c i * (μ - p) + c i * ε i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            ring
      _ = (∑ i, c i * (μ - p)) + ∑ i, c i * ε i := Finset.sum_add_distrib
      _ = (∑ i, c i) * (μ - p) + ∑ i, c i * ε i := by rw [Finset.sum_mul]
  rw [hsum]
  ring

/-- Market clearing equation characterization: `p = μ + D / (A + R)`. -/
theorem clearing_iff {ι : Type*} [Fintype ι] (c ε : ι → ℝ) (μ R p : ℝ)
    (hA : 0 < ∑ i, c i) (hR : 0 ≤ R) :
    excessDemand c ε μ R p = 0 ↔ p - μ = (∑ i, c i * ε i) / ((∑ i, c i) + R) := by
  have hpos : 0 < (∑ i, c i) + R := add_pos_of_pos_of_nonneg hA hR
  rw [excessDemand_eq]
  constructor
  · intro h
    field_simp [hpos.ne']
    linarith
  · intro h
    have hmul : (p - μ) * ((∑ i, c i) + R) = ∑ i, c i * ε i := by
      have := congrArg (fun x => x * ((∑ i, c i) + R)) h
      simpa [div_mul_cancel₀ _ hpos.ne'] using this
    linarith

/-- Part (a): There exists a unique clearing price `p = μ + D / (A + R)`. -/
theorem clearing_existsUnique {ι : Type*} [Fintype ι] (c ε : ι → ℝ) (μ R : ℝ)
    (hA : 0 < ∑ i, c i) (hR : 0 ≤ R) :
    ∃! p : ℝ, excessDemand c ε μ R p = 0 ∧ p = μ + (∑ i, c i * ε i) / ((∑ i, c i) + R) := by
  refine ⟨μ + (∑ i, c i * ε i) / ((∑ i, c i) + R), ?_, ?_⟩
  · refine ⟨?_, rfl⟩
    rw [clearing_iff c ε μ R _ hA hR]
    ring
  · intro p ⟨_, hp⟩
    exact hp

/-- Correctors absorb the fraction `R / (A + R)` of every error realization `D`. -/
theorem corrector_holding (A R D μ p : ℝ) (hpos : 0 < A + R) (hp : p - μ = D / (A + R)) :
    R * (μ - p) = -(R / (A + R)) * D := by
  have hμp : μ - p = -(D / (A + R)) := by linarith
  rw [hμp]
  field_simp [hpos.ne']

/-- The absorbed share `R / (A + R)` and remaining share `A / (A + R)` sum to `1`. -/
theorem absorbed_share_add_remaining (A R : ℝ) (hpos : 0 < A + R) :
    R / (A + R) + A / (A + R) = 1 := by
  field_simp [hpos.ne']
  ring

/-- The absorbed share satisfies `0 ≤ R / (A + R) < 1`. -/
theorem absorbed_share_bounds (A R : ℝ) (hA : 0 < A) (hR : 0 ≤ R) :
    0 ≤ R / (A + R) ∧ R / (A + R) < 1 := by
  have hpos : 0 < A + R := add_pos_of_pos_of_nonneg hA hR
  constructor
  · exact div_nonneg hR hpos.le
  · rw [div_lt_one hpos]
    linarith

/-- Positive-supply sensitivity remark (ledger `V-00332` / `V-00799`):
with net supply `Q₀`, clearing shifts the price by `-Q₀ / (A + R)`. -/
theorem clearing_positive_supply {ι : Type*} [Fintype ι] (c ε : ι → ℝ) (μ R Q0 p : ℝ)
    (hA : 0 < ∑ i, c i) (hR : 0 ≤ R) :
    excessDemand c ε μ R p = Q0 ↔
      p - μ = (∑ i, c i * ε i) / ((∑ i, c i) + R) - Q0 / ((∑ i, c i) + R) := by
  have hpos : 0 < (∑ i, c i) + R := add_pos_of_pos_of_nonneg hA hR
  rw [excessDemand_eq]
  constructor
  · intro h
    field_simp [hpos.ne']
    linarith
  · intro h
    have hmul : (p - μ) * ((∑ i, c i) + R) = (∑ i, c i * ε i) - Q0 := by
      have := congrArg (fun x => x * ((∑ i, c i) + R)) h
      field_simp [hpos.ne'] at this ⊢
      linarith
    linarith

/-! ## 3. Finite discrete probability space -/

/-- A finite discrete probability distribution on `Ω`. -/
structure FinProb (Ω : Type*) [Fintype Ω] where
  prob : Ω → ℝ
  prob_nonneg : ∀ ω, 0 ≤ prob ω
  sum_prob : ∑ ω, prob ω = 1

namespace FinProb

variable {Ω : Type*} [Fintype Ω] (P : FinProb Ω)

/-- Expectation operator `E[X] = ∑ ω, P.prob ω * X ω`. -/
def E (X : Ω → ℝ) : ℝ := ∑ ω, P.prob ω * X ω

theorem E_const (a : ℝ) : P.E (fun _ => a) = a := by
  unfold E
  rw [← Finset.sum_mul, P.sum_prob, one_mul]

theorem E_add (X Y : Ω → ℝ) : P.E (fun ω => X ω + Y ω) = P.E X + P.E Y := by
  unfold E
  calc (∑ ω, P.prob ω * (X ω + Y ω))
      = ∑ ω, (P.prob ω * X ω + P.prob ω * Y ω) := by
          refine Finset.sum_congr rfl fun ω _ => ?_
          ring
    _ = (∑ ω, P.prob ω * X ω) + ∑ ω, P.prob ω * Y ω := Finset.sum_add_distrib

theorem E_smul (a : ℝ) (X : Ω → ℝ) : P.E (fun ω => a * X ω) = a * P.E X := by
  unfold E
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  ring

theorem E_div_const (X : Ω → ℝ) (a : ℝ) : P.E (fun ω => X ω / a) = P.E X / a := by
  simp_rw [div_eq_mul_inv]
  rw [show (fun ω => X ω * a⁻¹) = (fun ω => a⁻¹ * X ω) by ext ω; ring]
  rw [P.E_smul]
  ring

theorem E_sum {ι : Type*} (s : Finset ι) (X : ι → Ω → ℝ) :
    P.E (fun ω => ∑ i ∈ s, X i ω) = ∑ i ∈ s, P.E (X i) := by
  unfold E
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

theorem E_nonneg {X : Ω → ℝ} (hX : ∀ ω, 0 ≤ X ω) : 0 ≤ P.E X :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (P.prob_nonneg ω) (hX ω)

theorem E_mono {X Y : Ω → ℝ} (h : ∀ ω, X ω ≤ Y ω) : P.E X ≤ P.E Y :=
  Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (P.prob_nonneg ω)

/-- Triangle / Jensen inequality for `|·|`: `|E[X]| ≤ E[|X|]`. -/
theorem abs_E_le_E_abs (X : Ω → ℝ) : |P.E X| ≤ P.E (fun ω => |X ω|) := by
  unfold E
  calc |∑ ω, P.prob ω * X ω|
      ≤ ∑ ω, |P.prob ω * X ω| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ ω, P.prob ω * |X ω| := by
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [abs_mul, abs_of_nonneg (P.prob_nonneg ω)]

/-- Cauchy–Schwarz inequality for `L¹` vs `L²`: `(E[|X|])² ≤ E[X²]`. -/
theorem sq_E_abs_le_E_sq (X : Ω → ℝ) : (P.E (fun ω => |X ω|)) ^ 2 ≤ P.E (fun ω => X ω ^ 2) := by
  unfold E
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Ω)
    (fun ω => √(P.prob ω)) (fun ω => √(P.prob ω) * |X ω|)
  have hlhs : (∑ ω, √(P.prob ω) * (√(P.prob ω) * |X ω|)) = ∑ ω, P.prob ω * |X ω| := by
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [← mul_assoc, Real.mul_self_sqrt (P.prob_nonneg ω)]
  have hrhs1 : (∑ ω, √(P.prob ω) ^ 2) = 1 := by
    calc (∑ ω, √(P.prob ω) ^ 2)
        = ∑ ω, P.prob ω := by
            refine Finset.sum_congr rfl fun ω _ => Real.sq_sqrt (P.prob_nonneg ω)
      _ = 1 := P.sum_prob
  have hrhs2 : (∑ ω, (√(P.prob ω) * |X ω|) ^ 2) = ∑ ω, P.prob ω * X ω ^ 2 := by
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [mul_pow, Real.sq_sqrt (P.prob_nonneg ω), sq_abs]
  rw [hlhs, hrhs1, hrhs2, one_mul] at hcs
  exact hcs

/-- Corollary: `E[|X|] ≤ √(E[X²])`. -/
theorem E_abs_le_sqrt_E_sq (X : Ω → ℝ) : P.E (fun ω => |X ω|) ≤ √(P.E (fun ω => X ω ^ 2)) :=
  Real.le_sqrt_of_sq_le (P.sq_E_abs_le_E_sq X)

end FinProb

/-! ## 4. Part (b): Expected error bounds and L² variance decomposition -/

/-- Pointwise absolute price error from clearing: `|p - μ| = |D| / (A + R)`. -/
theorem gap_abs_eq (A R D μ p : ℝ) (hpos : 0 < A + R) (hp : p - μ = D / (A + R)) :
    |p - μ| = |D| / (A + R) := by
  rw [hp, abs_div, abs_of_pos hpos]

/-- Second moment of the idiosyncratic sum `U = ∑ᵢ cᵢ uᵢ` under pairwise orthogonality. -/
theorem idiosyncratic_L2 {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (P : FinProb Ω) (c : ι → ℝ) (u : ι → Ω → ℝ)
    (h_orth : ∀ i j, i ≠ j → P.E (fun ω => u i ω * u j ω) = 0) :
    P.E (fun ω => (∑ i, c i * u i ω) ^ 2) = ∑ i, c i ^ 2 * P.E (fun ω => u i ω ^ 2) := by
  classical
  have hexp : ∀ ω, (∑ i, c i * u i ω) ^ 2 = ∑ i, ∑ j, (c i * c j) * (u i ω * u j ω) := by
    intro ω
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [hexp]
  rw [P.E_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [P.E_sum]
  have hinner : ∀ j, P.E (fun ω => (c i * c j) * (u i ω * u j ω)) =
      if j = i then c i ^ 2 * P.E (fun ω => u i ω ^ 2) else 0 := by
    intro j
    rw [P.E_smul]
    by_cases hji : j = i
    · simp only [hji, ↓reduceIte]
      have hsq : (fun ω => u i ω * u i ω) = (fun ω => u i ω ^ 2) := by ext ω; ring
      rw [hsq]
      ring
    · simp only [hji, ↓reduceIte]
      rw [h_orth i j (Ne.symm hji), mul_zero]
  simp_rw [hinner]
  simp

/-- Part (b), `L²` decomposition of aggregate mistaken demand `D = B f + ∑ᵢ cᵢ uᵢ`. -/
theorem L2_decomp {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (P : FinProb Ω) (B : ℝ) (c : ι → ℝ) (f : Ω → ℝ) (u : ι → Ω → ℝ)
    (h_fu : ∀ i, P.E (fun ω => f ω * u i ω) = 0)
    (h_uu : ∀ i j, i ≠ j → P.E (fun ω => u i ω * u j ω) = 0) :
    P.E (fun ω => (B * f ω + ∑ i, c i * u i ω) ^ 2) =
      B ^ 2 * P.E (fun ω => f ω ^ 2) + ∑ i, c i ^ 2 * P.E (fun ω => u i ω ^ 2) := by
  have hexp : ∀ ω, (B * f ω + ∑ i, c i * u i ω) ^ 2 =
      B ^ 2 * f ω ^ 2 + (2 * B) * (∑ i, c i * (f ω * u i ω)) + (∑ i, c i * u i ω) ^ 2 := by
    intro ω
    have hmul : f ω * (∑ i, c i * u i ω) = ∑ i, c i * (f ω * u i ω) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    calc (B * f ω + ∑ i, c i * u i ω) ^ 2
        = B ^ 2 * f ω ^ 2 + (2 * B) * (f ω * ∑ i, c i * u i ω) + (∑ i, c i * u i ω) ^ 2 := by ring
      _ = B ^ 2 * f ω ^ 2 + (2 * B) * (∑ i, c i * (f ω * u i ω)) + (∑ i, c i * u i ω) ^ 2 := by
            rw [hmul]
  simp_rw [hexp]
  rw [P.E_add, P.E_add, P.E_smul, P.E_smul, P.E_sum]
  have hcross : (∑ i, P.E (fun ω => c i * (f ω * u i ω))) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [P.E_smul, h_fu i, mul_zero]
  rw [hcross, mul_zero, add_zero, idiosyncratic_L2 P c u h_uu]

/-- Part (b), equilibrium mean square error `E[(p - μ)²] = E[D²] / (A + R)²`. -/
theorem L2_error {Ω : Type*} [Fintype Ω] (P : FinProb Ω) (A R : ℝ) (D : Ω → ℝ) :
    P.E (fun ω => (D ω / (A + R)) ^ 2) = P.E (fun ω => D ω ^ 2) / (A + R) ^ 2 := by
  have hrew : (fun ω => (D ω / (A + R)) ^ 2) = (fun ω => D ω ^ 2 / (A + R) ^ 2) := by
    ext ω; exact div_pow (D ω) (A + R) 2
  rw [hrew, P.E_div_const]

/-- Lower bound `E[D²] ≥ B² E[f²]`. -/
theorem L2_lower_bound {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (P : FinProb Ω) (B : ℝ) (c : ι → ℝ) (f : Ω → ℝ) (u : ι → Ω → ℝ)
    (h_fu : ∀ i, P.E (fun ω => f ω * u i ω) = 0)
    (h_uu : ∀ i j, i ≠ j → P.E (fun ω => u i ω * u j ω) = 0) :
    B ^ 2 * P.E (fun ω => f ω ^ 2) ≤ P.E (fun ω => (B * f ω + ∑ i, c i * u i ω) ^ 2) := by
  rw [L2_decomp P B c f u h_fu h_uu]
  have hnn : 0 ≤ ∑ i, c i ^ 2 * P.E (fun ω => u i ω ^ 2) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (P.E_nonneg fun ω => sq_nonneg _)
  linarith

/-- Herfindahl index `H(w) = ∑ᵢ wᵢ²`. -/
def herfindahl {ι : Type*} [Fintype ι] (w : ι → ℝ) : ℝ := ∑ i, w i ^ 2

theorem herfindahl_nonneg {ι : Type*} [Fintype ι] (w : ι → ℝ) : 0 ≤ herfindahl w :=
  Finset.sum_nonneg fun i _ => sq_nonneg (w i)

/-- Part (b), upper bound on expected absolute error:
`E[|p - μ|] ≤ (|B| E[|f|] + A σ̄ √H(w)) / (A + R)`. -/
theorem gap_upper_bound {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (P : FinProb Ω) (A R B σbar : ℝ) (w : ι → ℝ) (f : Ω → ℝ) (u : ι → Ω → ℝ)
    (hA : 0 < A) (hR : 0 ≤ R) (hσ : 0 ≤ σbar)
    (h_uu : ∀ i j, i ≠ j → P.E (fun ω => u i ω * u j ω) = 0)
    (h_var : ∀ i, P.E (fun ω => u i ω ^ 2) ≤ σbar ^ 2) :
    P.E (fun ω => |B * f ω + ∑ i, (A * w i) * u i ω| / (A + R)) ≤
      (|B| * P.E (fun ω => |f ω|) + A * σbar * √(herfindahl w)) / (A + R) := by
  have hpos : 0 < A + R := add_pos_of_pos_of_nonneg hA hR
  rw [P.E_div_const]
  refine div_le_div_of_nonneg_right ?_ hpos.le
  have htri : P.E (fun ω => |B * f ω + ∑ i, (A * w i) * u i ω|) ≤
      |B| * P.E (fun ω => |f ω|) + P.E (fun ω => |∑ i, (A * w i) * u i ω|) := by
    calc P.E (fun ω => |B * f ω + ∑ i, (A * w i) * u i ω|)
        ≤ P.E (fun ω => |B * f ω| + |∑ i, (A * w i) * u i ω|) :=
            P.E_mono fun ω => abs_add_le _ _
      _ = P.E (fun ω => |B| * |f ω|) + P.E (fun ω => |∑ i, (A * w i) * u i ω|) := by
            rw [P.E_add]
            simp_rw [abs_mul]
      _ = |B| * P.E (fun ω => |f ω|) + P.E (fun ω => |∑ i, (A * w i) * u i ω|) := by
            rw [P.E_smul]
  have hu_cs : P.E (fun ω => |∑ i, (A * w i) * u i ω|) ≤ A * σbar * √(herfindahl w) := by
    have h1 := P.E_abs_le_sqrt_E_sq (fun ω => ∑ i, (A * w i) * u i ω)
    rw [idiosyncratic_L2 P (fun i => A * w i) u h_uu] at h1
    have h2 : ∑ i, (A * w i) ^ 2 * P.E (fun ω => u i ω ^ 2) ≤ (A * σbar) ^ 2 * herfindahl w := by
      unfold herfindahl
      calc ∑ i, (A * w i) ^ 2 * P.E (fun ω => u i ω ^ 2)
          ≤ ∑ i, (A * w i) ^ 2 * σbar ^ 2 :=
              Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h_var i) (sq_nonneg _)
        _ = (A * σbar) ^ 2 * ∑ i, w i ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by ring
    have h3 : √((A * σbar) ^ 2 * herfindahl w) = A * σbar * √(herfindahl w) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hA.le hσ)]
    calc P.E (fun ω => |∑ i, (A * w i) * u i ω|)
        ≤ √(∑ i, (A * w i) ^ 2 * P.E (fun ω => u i ω ^ 2)) := h1
      _ ≤ √((A * σbar) ^ 2 * herfindahl w) := Real.sqrt_le_sqrt h2
      _ = A * σbar * √(herfindahl w) := h3
  linarith

/-- Part (b), lower bound on expected absolute error under conditional-mean-zero noise
(`∀ i, E[uᵢ · sign(f)] = 0`): `|B| E[|f|] / (A + R) ≤ E[|p - μ|]`. -/
theorem gap_lower_bound {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (P : FinProb Ω) (A R B : ℝ) (c : ι → ℝ) (f : Ω → ℝ) (u : ι → Ω → ℝ)
    (hA : 0 < A) (hR : 0 ≤ R)
    (h_sign : ∀ i, P.E (fun ω => (if 0 ≤ f ω then (1 : ℝ) else -1) * u i ω) = 0) :
    |B| * P.E (fun ω => |f ω|) / (A + R) ≤
      P.E (fun ω => |B * f ω + ∑ i, c i * u i ω| / (A + R)) := by
  have hpos : 0 < A + R := add_pos_of_pos_of_nonneg hA hR
  rw [P.E_div_const]
  refine div_le_div_of_nonneg_right ?_ hpos.le
  let s : Ω → ℝ := fun ω => if 0 ≤ f ω then 1 else -1
  have hs_abs : ∀ ω, |s ω| = 1 := fun ω => by
    dsimp only [s]; split_ifs <;> norm_num
  have hs_f : ∀ ω, s ω * f ω = |f ω| := fun ω => by
    dsimp only [s]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · push Not at h; rw [neg_one_mul, abs_of_neg h]
  have hpt : ∀ ω, s ω * (B * f ω + ∑ i, c i * u i ω) ≤ |B * f ω + ∑ i, c i * u i ω| := by
    intro ω
    calc s ω * (B * f ω + ∑ i, c i * u i ω)
        ≤ |s ω * (B * f ω + ∑ i, c i * u i ω)| := le_abs_self _
      _ = |s ω| * |B * f ω + ∑ i, c i * u i ω| := abs_mul _ _
      _ = |B * f ω + ∑ i, c i * u i ω| := by rw [hs_abs ω, one_mul]
  have hpt_neg : ∀ ω, (-s ω) * (B * f ω + ∑ i, c i * u i ω) ≤ |B * f ω + ∑ i, c i * u i ω| := by
    intro ω
    calc (-s ω) * (B * f ω + ∑ i, c i * u i ω)
        ≤ |(-s ω) * (B * f ω + ∑ i, c i * u i ω)| := le_abs_self _
      _ = |-s ω| * |B * f ω + ∑ i, c i * u i ω| := abs_mul _ _
      _ = |B * f ω + ∑ i, c i * u i ω| := by rw [abs_neg, hs_abs ω, one_mul]
  have hE_s : P.E (fun ω => s ω * (B * f ω + ∑ i, c i * u i ω)) = B * P.E (fun ω => |f ω|) := by
    have hrew : (fun ω => s ω * (B * f ω + ∑ i, c i * u i ω)) =
        (fun ω => B * |f ω| + ∑ i, c i * (s ω * u i ω)) := by
      ext ω
      calc s ω * (B * f ω + ∑ i, c i * u i ω)
          = B * (s ω * f ω) + s ω * (∑ i, c i * u i ω) := by ring
        _ = B * |f ω| + ∑ i, c i * (s ω * u i ω) := by
              rw [hs_f ω, Finset.mul_sum]
              congr 1; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hrew, P.E_add, P.E_smul, P.E_sum]
    have hz : (∑ i, P.E (fun ω => c i * (s ω * u i ω))) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [P.E_smul, h_sign i, mul_zero]
    rw [hz, add_zero]
  have hpos_bound : B * P.E (fun ω => |f ω|) ≤ P.E (fun ω => |B * f ω + ∑ i, c i * u i ω|) := by
    rw [← hE_s]; exact P.E_mono hpt
  have hneg_bound : -(B * P.E (fun ω => |f ω|)) ≤ P.E (fun ω => |B * f ω + ∑ i, c i * u i ω|) := by
    have : P.E (fun ω => (-s ω) * (B * f ω + ∑ i, c i * u i ω)) = -(B * P.E (fun ω => |f ω|)) := by
      have : (fun ω => (-s ω) * (B * f ω + ∑ i, c i * u i ω)) =
          (fun ω => (-1 : ℝ) * (s ω * (B * f ω + ∑ i, c i * u i ω))) := by ext ω; ring
      rw [this, P.E_smul, hE_s]; ring
    rw [← this]; exact P.E_mono hpt_neg
  have habs : |B * P.E (fun ω => |f ω|)| ≤ P.E (fun ω => |B * f ω + ∑ i, c i * u i ω|) :=
    abs_le.mpr ⟨by linarith, hpos_bound⟩
  have hEf_nn : 0 ≤ P.E (fun ω => |f ω|) := P.E_nonneg fun ω => abs_nonneg _
  rw [abs_mul, abs_of_nonneg hEf_nn] at habs
  exact habs

/-- Part (b) combined two-sided bound. -/
theorem gap_two_sided_bound {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (P : FinProb Ω) (A R B σbar : ℝ) (w : ι → ℝ) (f : Ω → ℝ) (u : ι → Ω → ℝ)
    (hA : 0 < A) (hR : 0 ≤ R) (hσ : 0 ≤ σbar)
    (h_sign : ∀ i, P.E (fun ω => (if 0 ≤ f ω then (1 : ℝ) else -1) * u i ω) = 0)
    (h_uu : ∀ i j, i ≠ j → P.E (fun ω => u i ω * u j ω) = 0)
    (h_var : ∀ i, P.E (fun ω => u i ω ^ 2) ≤ σbar ^ 2) :
    |B| * P.E (fun ω => |f ω|) / (A + R) ≤
        P.E (fun ω => |B * f ω + ∑ i, (A * w i) * u i ω| / (A + R)) ∧
      P.E (fun ω => |B * f ω + ∑ i, (A * w i) * u i ω| / (A + R)) ≤
        (|B| * P.E (fun ω => |f ω|) + A * σbar * √(herfindahl w)) / (A + R) :=
  ⟨gap_lower_bound P A R B (fun i => A * w i) f u hA hR h_sign,
   gap_upper_bound P A R B σbar w f u hA hR hσ h_uu h_var⟩

/-! ## 5. Part (c): Required risk-bearing capacity ratio -/

/-- Part (c): `|B| E|f| / (A + R) ≤ δ ↔ R / A ≥ |β̄| E|f| / δ - 1`, independent of `N`. -/
theorem share_iff (A R B Ef_abs δ : ℝ) (hA : 0 < A) (hR : 0 ≤ R) (hδ : 0 < δ) :
    |B| * Ef_abs / (A + R) ≤ δ ↔ R / A ≥ |B / A| * Ef_abs / δ - 1 := by
  have hpos : 0 < A + R := add_pos_of_pos_of_nonneg hA hR
  rw [abs_div, abs_of_pos hA]
  constructor
  · intro h
    have hmul : |B| * Ef_abs ≤ δ * (A + R) := (div_le_iff₀ hpos).mp h
    have hdiv : |B| / A * Ef_abs / δ - 1 ≤ R / A := by
      have hAδ : 0 < A * δ := mul_pos hA hδ
      field_simp [hA.ne', hδ.ne']
      linarith
    exact hdiv
  · intro h
    rw [div_le_iff₀ hpos]
    have : |B| / A * Ef_abs / δ - 1 ≤ R / A := h
    field_simp [hA.ne', hδ.ne'] at this
    linarith

/-- Consequence of parts (b) and (c): achieving `E|p - μ| ≤ δ` requires
`R / A ≥ |β̄| E|f| / δ - 1`, independent of population size `N`. -/
theorem capacity_requirement_of_gap_le (A R B Ef_abs Egap δ : ℝ)
    (hA : 0 < A) (hR : 0 ≤ R) (hδ : 0 < δ)
    (hlb : |B| * Ef_abs / (A + R) ≤ Egap) (hgap : Egap ≤ δ) :
    R / A ≥ |B / A| * Ef_abs / δ - 1 :=
  (share_iff A R B Ef_abs δ hA hR hδ).mp (hlb.trans hgap)

/-! ## 6. Part (d): Free entry — Result 7 -/

/-- Expected certainty-equivalent payoff `Γ(R) = E[D²] / (2 * g * ω² * (A + R)²)`
from entering before observing the error realization. -/
noncomputable def expectedEntryPayoff (A g ω2 ED2 R : ℝ) : ℝ :=
  ED2 / (2 * g * ω2 * (A + R) ^ 2)

/-- `Γ(R) > 0` for all `R ≥ 0` when `A, g, ω², E[D²] > 0`. -/
theorem expectedEntryPayoff_pos (A g ω2 ED2 R : ℝ)
    (hA : 0 < A) (hg : 0 < g) (hω2 : 0 < ω2) (hED2 : 0 < ED2) (hR : 0 ≤ R) :
    0 < expectedEntryPayoff A g ω2 ED2 R := by
  unfold expectedEntryPayoff
  have hAR : 0 < A + R := add_pos_of_pos_of_nonneg hA hR
  positivity

/-- `Γ(R)` is strictly decreasing on `[0, ∞)`. -/
theorem expectedEntryPayoff_strictAntiOn (A g ω2 ED2 : ℝ)
    (hA : 0 < A) (hg : 0 < g) (hω2 : 0 < ω2) (hED2 : 0 < ED2) :
    StrictAntiOn (expectedEntryPayoff A g ω2 ED2) (Set.Ici 0) := by
  intro R1 hR1 R2 hR2 hlt
  unfold expectedEntryPayoff
  have h1 : 0 < A + R1 := add_pos_of_pos_of_nonneg hA hR1
  have h2 : 0 < A + R2 := add_pos_of_pos_of_nonneg hA hR2
  have hd1 : 0 < 2 * g * ω2 * (A + R1) ^ 2 := by positivity
  have hsq : (A + R1) ^ 2 < (A + R2) ^ 2 := by nlinarith
  have hd_lt : 2 * g * ω2 * (A + R1) ^ 2 < 2 * g * ω2 * (A + R2) ^ 2 := by nlinarith
  exact div_lt_div_of_pos_left hED2 hd1 hd_lt

/-- `Γ(R)` is continuous on `[0, ∞)`. -/
theorem expectedEntryPayoff_continuousOn (A g ω2 ED2 : ℝ)
    (hA : 0 < A) (hg : 0 < g) (hω2 : 0 < ω2) :
    ContinuousOn (expectedEntryPayoff A g ω2 ED2) (Set.Ici 0) := by
  unfold expectedEntryPayoff
  refine ContinuousOn.div continuousOn_const ?_ ?_
  · exact continuousOn_const.mul ((continuousOn_const.add continuousOn_id).pow 2)
  · intro R hR
    have hAR : 0 < A + R := add_pos_of_pos_of_nonneg hA hR
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hg.ne') hω2.ne') (pow_ne_zero 2 hAR.ne')

/-- `Γ(R) → 0` as `R → ∞`. -/
theorem expectedEntryPayoff_tendsto_zero (A g ω2 ED2 : ℝ)
    (hA : 0 < A) (hg : 0 < g) (hω2 : 0 < ω2) (hED2 : 0 < ED2) :
    Tendsto (expectedEntryPayoff A g ω2 ED2) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨max 1 (ED2 / (2 * g * ω2 * ε) + 1), fun R hR => ?_⟩
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
  have hR2 : ED2 / (2 * g * ω2 * ε) + 1 ≤ R := (le_max_right _ _).trans hR
  have hR0 : 0 ≤ R := by linarith
  have hAR : 0 < A + R := add_pos_of_pos_of_nonneg hA hR0
  have hpos : 0 < expectedEntryPayoff A g ω2 ED2 R :=
    expectedEntryPayoff_pos A g ω2 ED2 R hA hg hω2 hED2 hR0
  rw [Real.dist_eq, sub_zero, abs_of_pos hpos]
  unfold expectedEntryPayoff
  have hdenom_ge : 2 * g * ω2 * R ≤ 2 * g * ω2 * (A + R) ^ 2 := by
    have hsq : R ≤ (A + R) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left hsq (by positivity)
  have hεd : 0 < 2 * g * ω2 * ε := by positivity
  have hbound : ED2 < 2 * g * ω2 * ε * R := by
    have := (div_lt_iff₀ hεd).mp (show ED2 / (2 * g * ω2 * ε) < R by linarith)
    linarith
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

/-- Free-entry equilibrium condition (complementarity):
`R* ≥ 0`, `Γ(R*) ≤ χ`, and if `R* > 0` then `Γ(R*) = χ`. -/
def FreeEntryEquil (A g ω2 χ ED2 Rstar : ℝ) : Prop :=
  0 ≤ Rstar ∧
    expectedEntryPayoff A g ω2 ED2 Rstar ≤ χ ∧
    (0 < Rstar → expectedEntryPayoff A g ω2 ED2 Rstar = χ)

/-- Explicit closed-form equilibrium corrector capacity:
`R* = A * (√(max 1 (V₁ / (2 * χ * g * ω²))) - 1)`. -/
noncomputable def closedFormRstar (A g ω2 χ ED2 : ℝ) : ℝ :=
  A * (√(max 1 (ED2 / (A ^ 2 * (2 * χ * g * ω2)))) - 1)

/-- At `R* = closedFormRstar`, we have `A + R* = A * √(max 1 (V₁ / cap))`. -/
theorem add_closedFormRstar (A g ω2 χ ED2 : ℝ) :
    A + closedFormRstar A g ω2 χ ED2 =
      A * √(max 1 (ED2 / (A ^ 2 * (2 * χ * g * ω2)))) := by
  unfold closedFormRstar
  ring

/-- The closed-form capacity satisfies `FreeEntryEquil`. -/
theorem closedFormRstar_isEquil (A g ω2 χ ED2 : ℝ)
    (hA : 0 < A) (hg : 0 < g) (hω2 : 0 < ω2) (hχ : 0 < χ) (hED2 : 0 < ED2) :
    FreeEntryEquil A g ω2 χ ED2 (closedFormRstar A g ω2 χ ED2) := by
  set cap : ℝ := 2 * χ * g * ω2 with hcap_def
  have hcap_pos : 0 < cap := by positivity
  set ratio : ℝ := ED2 / (A ^ 2 * cap) with hratio_def
  have hmax_ge1 : 1 ≤ max 1 ratio := le_max_left 1 ratio
  have hsqrt_ge1 : 1 ≤ √(max 1 ratio) := by
    calc (1 : ℝ) = √1 := Real.sqrt_one.symm
      _ ≤ √(max 1 ratio) := Real.sqrt_le_sqrt hmax_ge1
  have hR_nn : 0 ≤ closedFormRstar A g ω2 χ ED2 := by
    unfold closedFormRstar
    exact mul_nonneg hA.le (by linarith)
  have hAR_sq : (A + closedFormRstar A g ω2 χ ED2) ^ 2 = A ^ 2 * max 1 ratio := by
    rw [add_closedFormRstar, mul_pow, Real.sq_sqrt (by linarith)]
  refine ⟨hR_nn, ?_, ?_⟩
  · unfold expectedEntryPayoff
    rw [hAR_sq]
    have h1 : ED2 ≤ A ^ 2 * cap * max 1 ratio := by
      have : ratio ≤ max 1 ratio := le_max_right 1 ratio
      rw [hratio_def] at this
      have := (div_le_iff₀ (by positivity : 0 < A ^ 2 * cap)).mp this
      linarith
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  · intro hR_pos
    have hsqrt_gt1 : 1 < √(max 1 ratio) := by
      unfold closedFormRstar at hR_pos
      nlinarith
    have hmax_gt1 : 1 < max 1 ratio := by
      by_contra hle
      push Not at hle
      have : √(max 1 ratio) ≤ 1 := by
        calc √(max 1 ratio) ≤ √1 := Real.sqrt_le_sqrt hle
          _ = 1 := by simp
      linarith
    have hmax_eq : max 1 ratio = ratio := by
      rcases max_choice 1 ratio with h1 | h2
      · linarith [h1.symm ▸ hmax_gt1]
      · exact h2
    unfold expectedEntryPayoff
    rw [hAR_sq, hmax_eq, hratio_def, hcap_def]
    field_simp [hA.ne', hg.ne', hω2.ne', hχ.ne', hED2.ne']

/-- Uniqueness of the free-entry equilibrium capacity. -/
theorem freeEntry_unique (A g ω2 χ ED2 R1 R2 : ℝ)
    (hA : 0 < A) (hg : 0 < g) (hω2 : 0 < ω2) (hED2 : 0 < ED2)
    (h1 : FreeEntryEquil A g ω2 χ ED2 R1) (h2 : FreeEntryEquil A g ω2 χ ED2 R2) :
    R1 = R2 := by
  have hanti := expectedEntryPayoff_strictAntiOn A g ω2 ED2 hA hg hω2 hED2
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hR2_pos : 0 < R2 := lt_of_le_of_lt h1.1 hlt
    have hγ_lt : expectedEntryPayoff A g ω2 ED2 R2 < expectedEntryPayoff A g ω2 ED2 R1 :=
      hanti h1.1 h2.1 hlt
    have hγ2_eq : expectedEntryPayoff A g ω2 ED2 R2 = χ := h2.2.2 hR2_pos
    linarith [h1.2.1]
  · have hR1_pos : 0 < R1 := lt_of_le_of_lt h2.1 hgt
    have hγ_lt : expectedEntryPayoff A g ω2 ED2 R1 < expectedEntryPayoff A g ω2 ED2 R2 :=
      hanti h2.1 h1.1 hgt
    have hγ1_eq : expectedEntryPayoff A g ω2 ED2 R1 = χ := h1.2.2 hR1_pos
    linarith [h2.2.1]

/-- Part (d) existence and uniqueness of the free-entry equilibrium capacity. -/
theorem freeEntry_existsUnique (A g ω2 χ ED2 : ℝ)
    (hA : 0 < A) (hg : 0 < g) (hω2 : 0 < ω2) (hχ : 0 < χ) (hED2 : 0 < ED2) :
    ∃! Rstar : ℝ, FreeEntryEquil A g ω2 χ ED2 Rstar :=
  ⟨closedFormRstar A g ω2 χ ED2,
   closedFormRstar_isEquil A g ω2 χ ED2 hA hg hω2 hχ hED2,
   fun R hR => freeEntry_unique A g ω2 χ ED2 R _ hA hg hω2 hED2 hR
     (closedFormRstar_isEquil A g ω2 χ ED2 hA hg hω2 hχ hED2)⟩

/-- At any free-entry equilibrium `R*`, the equilibrium mean square error equals
`min (E[D²] / A²) (2 * χ * g * ω²)`. -/
theorem freeEntry_mse_eq_min (A g ω2 χ ED2 Rstar : ℝ)
    (hA : 0 < A) (hg : 0 < g) (hω2 : 0 < ω2) (hχ : 0 < χ) (hED2 : 0 < ED2)
    (heq : FreeEntryEquil A g ω2 χ ED2 Rstar) :
    ED2 / (A + Rstar) ^ 2 = min (ED2 / A ^ 2) (2 * χ * g * ω2) := by
  have huniq : Rstar = closedFormRstar A g ω2 χ ED2 :=
    freeEntry_unique A g ω2 χ ED2 Rstar _ hA hg hω2 hED2 heq
      (closedFormRstar_isEquil A g ω2 χ ED2 hA hg hω2 hχ hED2)
  rw [huniq]
  set cap : ℝ := 2 * χ * g * ω2
  have hcap_pos : 0 < cap := by positivity
  have hAR_sq : (A + closedFormRstar A g ω2 χ ED2) ^ 2 =
      A ^ 2 * max 1 (ED2 / (A ^ 2 * cap)) := by
    rw [add_closedFormRstar, mul_pow, Real.sq_sqrt (by linarith [le_max_left 1 (ED2 / (A ^ 2 * cap))])]
  rw [hAR_sq]
  by_cases hle : ED2 / A ^ 2 ≤ cap
  · have hratio : ED2 / (A ^ 2 * cap) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have := (div_le_iff₀ (sq_pos_of_pos hA)).mp hle
      linarith
    rw [max_eq_left hratio, mul_one, min_eq_left hle]
  · push Not at hle
    have hratio : 1 ≤ ED2 / (A ^ 2 * cap) := by
      rw [le_div_iff₀ (by positivity)]
      have := (lt_div_iff₀ (sq_pos_of_pos hA)).mp hle
      linarith
    rw [max_eq_right hratio, min_eq_right hle.le]
    field_simp [hA.ne', hcap_pos.ne', hED2.ne']

/-- **Result 7 (Theorem 7.2, part (d))**: Under free entry before observing the error,
with `A, g, ω², χ, E[D²] > 0`, there is a unique equilibrium `R* ≥ 0`, and its equilibrium
mean square error is exactly `min (E[D²] / A²) (2 * χ * g * ω²)`. -/
theorem result7_free_entry (A g ω2 χ ED2 : ℝ)
    (hA : 0 < A) (hg : 0 < g) (hω2 : 0 < ω2) (hχ : 0 < χ) (hED2 : 0 < ED2) :
    ∃! Rstar : ℝ,
      FreeEntryEquil A g ω2 χ ED2 Rstar ∧
        ED2 / (A + Rstar) ^ 2 = min (ED2 / A ^ 2) (2 * χ * g * ω2) := by
  have heq := closedFormRstar_isEquil A g ω2 χ ED2 hA hg hω2 hχ hED2
  refine ⟨closedFormRstar A g ω2 χ ED2,
    ⟨heq, freeEntry_mse_eq_min A g ω2 χ ED2 _ hA hg hω2 hχ hED2 heq⟩,
    fun R ⟨hR, _⟩ => freeEntry_unique A g ω2 χ ED2 R _ hA hg hω2 hED2 hR heq⟩

/-- **Mistake-size independence above threshold**: for any two uncorrected variances
`V₁, V₂ ≥ 2 * χ * g * ω²`, the equilibrium MSE is identical and equals `2 * χ * g * ω²`. -/
theorem result7_mistake_independence (V1 V2 χ g ω2 : ℝ)
    (h1 : 2 * χ * g * ω2 ≤ V1) (h2 : 2 * χ * g * ω2 ≤ V2) :
    min V1 (2 * χ * g * ω2) = min V2 (2 * χ * g * ω2) := by
  rw [min_eq_right h1, min_eq_right h2]

/-- **Positive error floor even with zero information cost**:
whenever `V₁, χ, g, ω² > 0`, the equilibrium MSE is strictly positive. -/
theorem result7_positive_floor (V1 χ g ω2 : ℝ)
    (hV1 : 0 < V1) (hχ : 0 < χ) (hg : 0 < g) (hω2 : 0 < ω2) :
    0 < min V1 (2 * χ * g * ω2) :=
  lt_min hV1 (by positivity)

/-- **Population lower bound** from Theorem 7.2(d):
`min (E[D²] / A²) (2 * χ * g * ω²) ≥ min (β̄² E[f²]) (2 * χ * g * ω²)`. -/
theorem result7_population_floor {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (P : FinProb Ω) (A B χ g ω2 : ℝ) (c : ι → ℝ) (f : Ω → ℝ) (u : ι → Ω → ℝ)
    (_hA : 0 < A)
    (h_fu : ∀ i, P.E (fun ω => f ω * u i ω) = 0)
    (h_uu : ∀ i j, i ≠ j → P.E (fun ω => u i ω * u j ω) = 0) :
    min ((B / A) ^ 2 * P.E (fun ω => f ω ^ 2)) (2 * χ * g * ω2) ≤
      min (P.E (fun ω => (B * f ω + ∑ i, c i * u i ω) ^ 2) / A ^ 2) (2 * χ * g * ω2) := by
  have hlb := L2_lower_bound P B c f u h_fu h_uu
  have hV : (B / A) ^ 2 * P.E (fun ω => f ω ^ 2) ≤
      P.E (fun ω => (B * f ω + ∑ i, c i * u i ω) ^ 2) / A ^ 2 := by
    have hrew : (B / A) ^ 2 * P.E (fun ω => f ω ^ 2) = (B ^ 2 * P.E (fun ω => f ω ^ 2)) / A ^ 2 := by
      ring
    rw [hrew]
    exact div_le_div_of_nonneg_right hlb (sq_nonneg A)
  exact le_min ((min_le_left _ _).trans hV) (min_le_right _ _)

/-- **RMS equilibrium error formula**:
`√(min V₁ (2 * χ * g * ω²)) = min (√V₁) (√(2 * χ * g) * ω)`. -/
theorem result7_rms_eq_min (V1 χ g ω : ℝ)
    (hχ : 0 ≤ χ) (hg : 0 ≤ g) (hω : 0 ≤ ω) :
    √(min V1 (2 * χ * g * ω ^ 2)) = min (√V1) (√(2 * χ * g) * ω) := by
  have hcap_sqrt : √(2 * χ * g * ω ^ 2) = √(2 * χ * g) * ω := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hω]
  rw [← hcap_sqrt]
  by_cases h : V1 ≤ 2 * χ * g * ω ^ 2
  · rw [min_eq_left h, min_eq_left (Real.sqrt_le_sqrt h)]
  · push Not at h
    rw [min_eq_right h.le, min_eq_right (Real.sqrt_le_sqrt h.le)]

/-! ## 7. Comparative statics -/

theorem cap_mono_chi (χ1 χ2 g ω2 : ℝ) (hg : 0 ≤ g) (hω2 : 0 ≤ ω2) (h : χ1 ≤ χ2) :
    2 * χ1 * g * ω2 ≤ 2 * χ2 * g * ω2 := by
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hg) hω2

theorem cap_mono_g (χ g1 g2 ω2 : ℝ) (hχ : 0 ≤ χ) (hω2 : 0 ≤ ω2) (h : g1 ≤ g2) :
    2 * χ * g1 * ω2 ≤ 2 * χ * g2 * ω2 := by
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by linarith)) hω2

theorem cap_mono_omega (χ g ω1 ω2 : ℝ) (hχ : 0 ≤ χ) (hg : 0 ≤ g) (hω1 : 0 ≤ ω1) (h : ω1 ≤ ω2) :
    2 * χ * g * ω1 ^ 2 ≤ 2 * χ * g * ω2 ^ 2 := by
  exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

theorem cap_strictMono_chi (χ1 χ2 g ω2 : ℝ) (hg : 0 < g) (hω2 : 0 < ω2) (h : χ1 < χ2) :
    2 * χ1 * g * ω2 < 2 * χ2 * g * ω2 := by
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (by linarith) hg) hω2

theorem cap_strictMono_g (χ g1 g2 ω2 : ℝ) (hχ : 0 < χ) (hω2 : 0 < ω2) (h : g1 < g2) :
    2 * χ * g1 * ω2 < 2 * χ * g2 * ω2 := by
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h (by linarith)) hω2

theorem cap_strictMono_omega (χ g ω1 ω2 : ℝ) (hχ : 0 < χ) (hg : 0 < g) (hω1 : 0 ≤ ω1) (h : ω1 < ω2) :
    2 * χ * g * ω1 ^ 2 < 2 * χ * g * ω2 ^ 2 := by
  exact mul_lt_mul_of_pos_left (by nlinarith) (by positivity)

theorem eq_mse_mono_V1 (V1 V2 cap : ℝ) (h : V1 ≤ V2) :
    min V1 cap ≤ min V2 cap :=
  le_min ((min_le_left _ _).trans h) (min_le_right _ _)

theorem eq_mse_mono_chi (V1 χ1 χ2 g ω2 : ℝ) (hg : 0 ≤ g) (hω2 : 0 ≤ ω2) (h : χ1 ≤ χ2) :
    min V1 (2 * χ1 * g * ω2) ≤ min V1 (2 * χ2 * g * ω2) :=
  le_min (min_le_left _ _) ((min_le_right _ _).trans (cap_mono_chi χ1 χ2 g ω2 hg hω2 h))

theorem eq_mse_mono_g (V1 χ g1 g2 ω2 : ℝ) (hχ : 0 ≤ χ) (hω2 : 0 ≤ ω2) (h : g1 ≤ g2) :
    min V1 (2 * χ * g1 * ω2) ≤ min V1 (2 * χ * g2 * ω2) :=
  le_min (min_le_left _ _) ((min_le_right _ _).trans (cap_mono_g χ g1 g2 ω2 hχ hω2 h))

theorem eq_mse_mono_omega (V1 χ g ω1 ω2 : ℝ) (hχ : 0 ≤ χ) (hg : 0 ≤ g) (hω1 : 0 ≤ ω1) (h : ω1 ≤ ω2) :
    min V1 (2 * χ * g * ω1 ^ 2) ≤ min V1 (2 * χ * g * ω2 ^ 2) :=
  le_min (min_le_left _ _) ((min_le_right _ _).trans (cap_mono_omega χ g ω1 ω2 hχ hg hω1 h))

/-! ## 8. CARA–normal remark -/

/-- Under CARA–normal preferences, the entry threshold `2 * χ * g` is replaced by
`exp(2 * χ * g) - 1`, which strictly exceeds `2 * χ * g` whenever `χ * g > 0`. -/
theorem cara_normal_gt_mv (χ g : ℝ) (hχ : 0 < χ) (hg : 0 < g) :
    2 * χ * g < Real.exp (2 * χ * g) - 1 := by
  have hx : 2 * χ * g ≠ 0 := by positivity
  have h := Real.add_one_lt_exp hx
  linarith

/-! ## 9. Concrete nonvacuous witnesses from Section 3 worked table -/

/-- Helper: `√(2 * (1/100) * 2) * ω = (1/5) * ω`. -/
private lemma worked_rms_cap (ω : ℝ) (hω : 0 ≤ ω) :
    √(2 * (1 / 100 : ℝ) * 2 * ω ^ 2) = (1 / 5 : ℝ) * ω := by
  rw [show 2 * (1 / 100 : ℝ) * 2 * ω ^ 2 = ((1 / 5 : ℝ) * ω) ^ 2 by ring]
  exact Real.sqrt_sq (by linarith)

/-- Worked example (`ω = 30%`, `χ = 1%`, `g = 2`): RMS cap is `6%`. -/
theorem worked_example_omega30 :
    √(2 * (1 / 100 : ℝ) * 2 * (3 / 10 : ℝ) ^ 2) = (6 / 100 : ℝ) := by
  rw [worked_rms_cap (3 / 10) (by norm_num)]
  norm_num

/-- Worked example (`ω = 20%`, `χ = 1%`, `g = 2`): RMS cap is `4%`. -/
theorem worked_example_omega20 :
    √(2 * (1 / 100 : ℝ) * 2 * (2 / 10 : ℝ) ^ 2) = (4 / 100 : ℝ) := by
  rw [worked_rms_cap (2 / 10) (by norm_num)]
  norm_num

/-- Helper: instantiate `result7_free_entry` at `A = 1`, `g = 2`, `χ = 1%`. -/
private lemma worked_table_equil (ω rms₀ : ℝ) (hω : 0 < ω) (hrms : 0 < rms₀) :
    ∃! Rstar : ℝ,
      FreeEntryEquil 1 2 (ω ^ 2) (1 / 100 : ℝ) (rms₀ ^ 2) Rstar ∧
        rms₀ ^ 2 / (1 + Rstar) ^ 2 =
          min (rms₀ ^ 2) (2 * (1 / 100 : ℝ) * 2 * ω ^ 2) := by
  have h := result7_free_entry 1 2 (ω ^ 2) (1 / 100 : ℝ) (rms₀ ^ 2)
    (by norm_num) (by norm_num) (by positivity) (by norm_num) (by positivity)
  simpa only [one_pow, div_one] using h

/-- Table row 1 (`ω = 10%`): cap = `0.0004`, RMS cap = `2%`, both 8% and 20% yield 2%,
with unique free-entry equilibrium from `result7_free_entry`. -/
theorem worked_table_row1 :
    2 * (1 / 100 : ℝ) * 2 * (1 / 10 : ℝ) ^ 2 = (4 / 10000 : ℝ) ∧
    √(min ((8 / 100 : ℝ) ^ 2) (2 * (1 / 100 : ℝ) * 2 * (1 / 10 : ℝ) ^ 2)) = (2 / 100 : ℝ) ∧
    √(min ((20 / 100 : ℝ) ^ 2) (2 * (1 / 100 : ℝ) * 2 * (1 / 10 : ℝ) ^ 2)) = (2 / 100 : ℝ) ∧
    (∃! Rstar : ℝ,
      FreeEntryEquil 1 2 ((1 / 10 : ℝ) ^ 2) (1 / 100 : ℝ) ((8 / 100 : ℝ) ^ 2) Rstar ∧
        (8 / 100 : ℝ) ^ 2 / (1 + Rstar) ^ 2 = (4 / 10000 : ℝ)) ∧
    (∃! Rstar : ℝ,
      FreeEntryEquil 1 2 ((1 / 10 : ℝ) ^ 2) (1 / 100 : ℝ) ((20 / 100 : ℝ) ^ 2) Rstar ∧
        (20 / 100 : ℝ) ^ 2 / (1 + Rstar) ^ 2 = (4 / 10000 : ℝ)) := by
  refine ⟨by norm_num, ?_, ?_, ?_, ?_⟩
  · rw [show min ((8 / 100 : ℝ) ^ 2) (2 * (1 / 100 : ℝ) * 2 * (1 / 10 : ℝ) ^ 2) = (2 / 100 : ℝ) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  · rw [show min ((20 / 100 : ℝ) ^ 2) (2 * (1 / 100 : ℝ) * 2 * (1 / 10 : ℝ) ^ 2) = (2 / 100 : ℝ) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  · have h := worked_table_equil (1 / 10) (8 / 100) (by norm_num) (by norm_num)
    rw [show min ((8 / 100 : ℝ) ^ 2) (2 * (1 / 100 : ℝ) * 2 * (1 / 10 : ℝ) ^ 2) = (4 / 10000 : ℝ) by norm_num] at h
    exact h
  · have h := worked_table_equil (1 / 10) (20 / 100) (by norm_num) (by norm_num)
    rw [show min ((20 / 100 : ℝ) ^ 2) (2 * (1 / 100 : ℝ) * 2 * (1 / 10 : ℝ) ^ 2) = (4 / 10000 : ℝ) by norm_num] at h
    exact h

/-- Table row 2 (`ω = 20%`): cap = `0.0016`, RMS cap = `4%`, both 8% and 20% yield 4%,
with unique free-entry equilibrium from `result7_free_entry`. -/
theorem worked_table_row2 :
    2 * (1 / 100 : ℝ) * 2 * (2 / 10 : ℝ) ^ 2 = (16 / 10000 : ℝ) ∧
    √(min ((8 / 100 : ℝ) ^ 2) (2 * (1 / 100 : ℝ) * 2 * (2 / 10 : ℝ) ^ 2)) = (4 / 100 : ℝ) ∧
    √(min ((20 / 100 : ℝ) ^ 2) (2 * (1 / 100 : ℝ) * 2 * (2 / 10 : ℝ) ^ 2)) = (4 / 100 : ℝ) ∧
    (∃! Rstar : ℝ,
      FreeEntryEquil 1 2 ((2 / 10 : ℝ) ^ 2) (1 / 100 : ℝ) ((8 / 100 : ℝ) ^ 2) Rstar ∧
        (8 / 100 : ℝ) ^ 2 / (1 + Rstar) ^ 2 = (16 / 10000 : ℝ)) ∧
    (∃! Rstar : ℝ,
      FreeEntryEquil 1 2 ((2 / 10 : ℝ) ^ 2) (1 / 100 : ℝ) ((20 / 100 : ℝ) ^ 2) Rstar ∧
        (20 / 100 : ℝ) ^ 2 / (1 + Rstar) ^ 2 = (16 / 10000 : ℝ)) := by
  refine ⟨by norm_num, ?_, ?_, ?_, ?_⟩
  · rw [show min ((8 / 100 : ℝ) ^ 2) (2 * (1 / 100 : ℝ) * 2 * (2 / 10 : ℝ) ^ 2) = (4 / 100 : ℝ) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  · rw [show min ((20 / 100 : ℝ) ^ 2) (2 * (1 / 100 : ℝ) * 2 * (2 / 10 : ℝ) ^ 2) = (4 / 100 : ℝ) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  · have h := worked_table_equil (2 / 10) (8 / 100) (by norm_num) (by norm_num)
    rw [show min ((8 / 100 : ℝ) ^ 2) (2 * (1 / 100 : ℝ) * 2 * (2 / 10 : ℝ) ^ 2) = (16 / 10000 : ℝ) by norm_num] at h
    exact h
  · have h := worked_table_equil (2 / 10) (20 / 100) (by norm_num) (by norm_num)
    rw [show min ((20 / 100 : ℝ) ^ 2) (2 * (1 / 100 : ℝ) * 2 * (2 / 10 : ℝ) ^ 2) = (16 / 10000 : ℝ) by norm_num] at h
    exact h

/-- Table row 3 (`ω = 30%`): cap = `0.0036`, RMS cap = `6%`, both 8% and 20% yield 6%,
with unique free-entry equilibrium from `result7_free_entry`. -/
theorem worked_table_row3 :
    2 * (1 / 100 : ℝ) * 2 * (3 / 10 : ℝ) ^ 2 = (36 / 10000 : ℝ) ∧
    √(min ((8 / 100 : ℝ) ^ 2) (2 * (1 / 100 : ℝ) * 2 * (3 / 10 : ℝ) ^ 2)) = (6 / 100 : ℝ) ∧
    √(min ((20 / 100 : ℝ) ^ 2) (2 * (1 / 100 : ℝ) * 2 * (3 / 10 : ℝ) ^ 2)) = (6 / 100 : ℝ) ∧
    (∃! Rstar : ℝ,
      FreeEntryEquil 1 2 ((3 / 10 : ℝ) ^ 2) (1 / 100 : ℝ) ((8 / 100 : ℝ) ^ 2) Rstar ∧
        (8 / 100 : ℝ) ^ 2 / (1 + Rstar) ^ 2 = (36 / 10000 : ℝ)) ∧
    (∃! Rstar : ℝ,
      FreeEntryEquil 1 2 ((3 / 10 : ℝ) ^ 2) (1 / 100 : ℝ) ((20 / 100 : ℝ) ^ 2) Rstar ∧
        (20 / 100 : ℝ) ^ 2 / (1 + Rstar) ^ 2 = (36 / 10000 : ℝ)) := by
  refine ⟨by norm_num, ?_, ?_, ?_, ?_⟩
  · rw [show min ((8 / 100 : ℝ) ^ 2) (2 * (1 / 100 : ℝ) * 2 * (3 / 10 : ℝ) ^ 2) = (6 / 100 : ℝ) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  · rw [show min ((20 / 100 : ℝ) ^ 2) (2 * (1 / 100 : ℝ) * 2 * (3 / 10 : ℝ) ^ 2) = (6 / 100 : ℝ) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  · have h := worked_table_equil (3 / 10) (8 / 100) (by norm_num) (by norm_num)
    rw [show min ((8 / 100 : ℝ) ^ 2) (2 * (1 / 100 : ℝ) * 2 * (3 / 10 : ℝ) ^ 2) = (36 / 10000 : ℝ) by norm_num] at h
    exact h
  · have h := worked_table_equil (3 / 10) (20 / 100) (by norm_num) (by norm_num)
    rw [show min ((20 / 100 : ℝ) ^ 2) (2 * (1 / 100 : ℝ) * 2 * (3 / 10 : ℝ) ^ 2) = (36 / 10000 : ℝ) by norm_num] at h
    exact h

/-- Table row 4 (`ω = 40%`): cap = `0.0064`, RMS cap = `8%` (exact boundary for 8%),
with unique free-entry equilibrium from `result7_free_entry`. -/
theorem worked_table_row4 :
    2 * (1 / 100 : ℝ) * 2 * (4 / 10 : ℝ) ^ 2 = (64 / 10000 : ℝ) ∧
    √(min ((8 / 100 : ℝ) ^ 2) (2 * (1 / 100 : ℝ) * 2 * (4 / 10 : ℝ) ^ 2)) = (8 / 100 : ℝ) ∧
    √(min ((20 / 100 : ℝ) ^ 2) (2 * (1 / 100 : ℝ) * 2 * (4 / 10 : ℝ) ^ 2)) = (8 / 100 : ℝ) ∧
    (∃! Rstar : ℝ,
      FreeEntryEquil 1 2 ((4 / 10 : ℝ) ^ 2) (1 / 100 : ℝ) ((8 / 100 : ℝ) ^ 2) Rstar ∧
        (8 / 100 : ℝ) ^ 2 / (1 + Rstar) ^ 2 = (64 / 10000 : ℝ)) ∧
    (∃! Rstar : ℝ,
      FreeEntryEquil 1 2 ((4 / 10 : ℝ) ^ 2) (1 / 100 : ℝ) ((20 / 100 : ℝ) ^ 2) Rstar ∧
        (20 / 100 : ℝ) ^ 2 / (1 + Rstar) ^ 2 = (64 / 10000 : ℝ)) := by
  refine ⟨by norm_num, ?_, ?_, ?_, ?_⟩
  · rw [show min ((8 / 100 : ℝ) ^ 2) (2 * (1 / 100 : ℝ) * 2 * (4 / 10 : ℝ) ^ 2) = (8 / 100 : ℝ) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  · rw [show min ((20 / 100 : ℝ) ^ 2) (2 * (1 / 100 : ℝ) * 2 * (4 / 10 : ℝ) ^ 2) = (8 / 100 : ℝ) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  · have h := worked_table_equil (4 / 10) (8 / 100) (by norm_num) (by norm_num)
    rw [show min ((8 / 100 : ℝ) ^ 2) (2 * (1 / 100 : ℝ) * 2 * (4 / 10 : ℝ) ^ 2) = (64 / 10000 : ℝ) by norm_num] at h
    exact h
  · have h := worked_table_equil (4 / 10) (20 / 100) (by norm_num) (by norm_num)
    rw [show min ((20 / 100 : ℝ) ^ 2) (2 * (1 / 100 : ℝ) * 2 * (4 / 10 : ℝ) ^ 2) = (64 / 10000 : ℝ) by norm_num] at h
    exact h

/-- Table row 5 (`ω = 50%`): cap = `0.0100`, RMS cap = `10%`.
At 8% uncorrected error no corrector enters (`R* = 0`, error stays 8%);
at 20% uncorrected error, entry occurs (`R*/A = 1`, error drops to 10%). -/
theorem worked_table_row5 :
    2 * (1 / 100 : ℝ) * 2 * (5 / 10 : ℝ) ^ 2 = (1 / 100 : ℝ) ∧
    √(min ((8 / 100 : ℝ) ^ 2) (2 * (1 / 100 : ℝ) * 2 * (5 / 10 : ℝ) ^ 2)) = (8 / 100 : ℝ) ∧
    √(min ((20 / 100 : ℝ) ^ 2) (2 * (1 / 100 : ℝ) * 2 * (5 / 10 : ℝ) ^ 2)) = (10 / 100 : ℝ) ∧
    FreeEntryEquil 1 2 ((5 / 10 : ℝ) ^ 2) (1 / 100 : ℝ) ((8 / 100 : ℝ) ^ 2) 0 ∧
    FreeEntryEquil 1 2 ((5 / 10 : ℝ) ^ 2) (1 / 100 : ℝ) ((20 / 100 : ℝ) ^ 2) 1 ∧
    (∃! Rstar : ℝ,
      FreeEntryEquil 1 2 ((5 / 10 : ℝ) ^ 2) (1 / 100 : ℝ) ((8 / 100 : ℝ) ^ 2) Rstar ∧
        (8 / 100 : ℝ) ^ 2 / (1 + Rstar) ^ 2 = (8 / 100 : ℝ) ^ 2) ∧
    (∃! Rstar : ℝ,
      FreeEntryEquil 1 2 ((5 / 10 : ℝ) ^ 2) (1 / 100 : ℝ) ((20 / 100 : ℝ) ^ 2) Rstar ∧
        (20 / 100 : ℝ) ^ 2 / (1 + Rstar) ^ 2 = (1 / 100 : ℝ)) := by
  refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show min ((8 / 100 : ℝ) ^ 2) (2 * (1 / 100 : ℝ) * 2 * (5 / 10 : ℝ) ^ 2) = (8 / 100 : ℝ) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  · rw [show min ((20 / 100 : ℝ) ^ 2) (2 * (1 / 100 : ℝ) * 2 * (5 / 10 : ℝ) ^ 2) = (10 / 100 : ℝ) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  · refine ⟨le_rfl, ?_, fun h => absurd h (lt_irrefl 0)⟩
    unfold expectedEntryPayoff
    norm_num
  · refine ⟨by norm_num, ?_, fun _ => ?_⟩ <;> (unfold expectedEntryPayoff; norm_num)
  · have h := worked_table_equil (5 / 10) (8 / 100) (by norm_num) (by norm_num)
    rw [show min ((8 / 100 : ℝ) ^ 2) (2 * (1 / 100 : ℝ) * 2 * (5 / 10 : ℝ) ^ 2) = (8 / 100 : ℝ) ^ 2 by norm_num] at h
    exact h
  · have h := worked_table_equil (5 / 10) (20 / 100) (by norm_num) (by norm_num)
    rw [show min ((20 / 100 : ℝ) ^ 2) (2 * (1 / 100 : ℝ) * 2 * (5 / 10 : ℝ) ^ 2) = (1 / 100 : ℝ) by norm_num] at h
    exact h

/-- Concrete nonvacuous witness of the 4-state orthogonal probability space
matching `check_result7.py` section 4 (`A = 1`, `c₁ = c₂ = 1/2`, `B = 3/50`,
`σ̄ = 2/25`, `E[D²] = 17/2500`). -/
noncomputable def uniformFin4 : FinProb (Fin 4) where
  prob _ := (1 / 4 : ℝ)
  prob_nonneg _ := by norm_num
  sum_prob := by
    rw [Fin.sum_univ_four]
    norm_num

def witnessF : Fin 4 → ℝ := ![1, 1, -1, -1]
noncomputable def witnessU1 : Fin 4 → ℝ := ![2 / 25, -(2 / 25), 2 / 25, -(2 / 25)]
noncomputable def witnessU2 : Fin 4 → ℝ := ![2 / 25, -(2 / 25), -(2 / 25), 2 / 25]
noncomputable def witnessU : Fin 2 → Fin 4 → ℝ := ![witnessU1, witnessU2]
noncomputable def witnessW : Fin 2 → ℝ := ![1 / 2, 1 / 2]

/-- Sign orthogonality `E[sign(f) · uᵢ] = 0` for the 4-state witness. -/
theorem witness_h_sign :
    ∀ i : Fin 2,
      uniformFin4.E (fun ω => (if 0 ≤ witnessF ω then (1 : ℝ) else -1) * witnessU i ω) = 0 := by
  intro i
  fin_cases i <;>
    (unfold FinProb.E uniformFin4 witnessF witnessU witnessU1 witnessU2
     rw [Fin.sum_univ_four]
     norm_num)

/-- Common-factor orthogonality `E[f · uᵢ] = 0` for the 4-state witness. -/
theorem witness_h_fu :
    ∀ i : Fin 2, uniformFin4.E (fun ω => witnessF ω * witnessU i ω) = 0 := by
  intro i
  fin_cases i <;>
    (unfold FinProb.E uniformFin4 witnessF witnessU witnessU1 witnessU2
     rw [Fin.sum_univ_four]
     norm_num)

/-- Pairwise idiosyncratic orthogonality `E[uᵢ · uⱼ] = 0` (`i ≠ j`) for the 4-state witness. -/
theorem witness_h_uu :
    ∀ i j : Fin 2, i ≠ j → uniformFin4.E (fun ω => witnessU i ω * witnessU j ω) = 0 := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · unfold FinProb.E uniformFin4 witnessU witnessU1 witnessU2
    rw [Fin.sum_univ_four]
    norm_num
  · unfold FinProb.E uniformFin4 witnessU witnessU1 witnessU2
    rw [Fin.sum_univ_four]
    norm_num
  · exact absurd rfl hij

/-- Variance bound `E[uᵢ²] ≤ σ̄²` (`σ̄ = 2/25`) for the 4-state witness. -/
theorem witness_h_var :
    ∀ i : Fin 2, uniformFin4.E (fun ω => witnessU i ω ^ 2) ≤ (2 / 25 : ℝ) ^ 2 := by
  intro i
  fin_cases i <;>
    (unfold FinProb.E uniformFin4 witnessU witnessU1 witnessU2
     rw [Fin.sum_univ_four]
     norm_num)

/-- Variance evaluation `E[D²] = 17/2500` proved via `L2_decomp` using the verified
orthogonality hypotheses `witness_h_fu` and `witness_h_uu`. -/
theorem witness_four_state_ED2 :
    uniformFin4.E (fun ω =>
      ((3 / 50 : ℝ) * witnessF ω + ((1 / 2 : ℝ) * witnessU1 ω + (1 / 2 : ℝ) * witnessU2 ω)) ^ 2) =
      (17 / 2500 : ℝ) := by
  have hrew : (fun ω =>
      ((3 / 50 : ℝ) * witnessF ω + ((1 / 2 : ℝ) * witnessU1 ω + (1 / 2 : ℝ) * witnessU2 ω)) ^ 2) =
      (fun ω =>
        ((3 / 50 : ℝ) * witnessF ω + ∑ i : Fin 2, (1 * witnessW i) * witnessU i ω) ^ 2) := by
    ext ω
    rw [Fin.sum_univ_two]
    simp [witnessW, witnessU]
  rw [hrew, L2_decomp uniformFin4 (3 / 50) (fun i => 1 * witnessW i) witnessF witnessU
    witness_h_fu witness_h_uu]
  rw [Fin.sum_univ_two]
  unfold FinProb.E uniformFin4 witnessF witnessW witnessU witnessU1 witnessU2
  simp only [Fin.sum_univ_four]
  norm_num

/-- Two-sided `L¹` expected error bounds for the 4-state witness, obtained by invoking
`gap_two_sided_bound` with `witness_h_sign`, `witness_h_uu`, and `witness_h_var`. -/
theorem witness_four_state_gap_bounds :
    |(3 / 50 : ℝ)| * uniformFin4.E (fun ω => |witnessF ω|) / (1 + 0) ≤
        uniformFin4.E (fun ω =>
          |(3 / 50 : ℝ) * witnessF ω + ∑ i : Fin 2, (1 * witnessW i) * witnessU i ω| / (1 + 0)) ∧
      uniformFin4.E (fun ω =>
          |(3 / 50 : ℝ) * witnessF ω + ∑ i : Fin 2, (1 * witnessW i) * witnessU i ω| / (1 + 0)) ≤
        (|(3 / 50 : ℝ)| * uniformFin4.E (fun ω => |witnessF ω|) +
          1 * (2 / 25 : ℝ) * √(herfindahl witnessW)) / (1 + 0) :=
  gap_two_sided_bound uniformFin4 1 0 (3 / 50) (2 / 25) witnessW witnessF witnessU
    (by norm_num) (by norm_num) (by norm_num) witness_h_sign witness_h_uu witness_h_var

/-- Nonvacuous witness of `result7_free_entry` at row 3 (`ω = 30%`, `χ = 1%`, `g = 2`)
with `A = 1`, `E[D²] = 17/2500 > 36/10000 = 2 χ g ω²`. -/
theorem witness_result7_active_entry :
    ∃! Rstar : ℝ,
      FreeEntryEquil 1 2 ((3 / 10 : ℝ) ^ 2) (1 / 100 : ℝ) (17 / 2500 : ℝ) Rstar ∧
        (17 / 2500 : ℝ) / (1 + Rstar) ^ 2 = (36 / 10000 : ℝ) := by
  have h := result7_free_entry 1 2 ((3 / 10 : ℝ) ^ 2) (1 / 100 : ℝ) (17 / 2500 : ℝ)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hmin : min ((17 / 2500 : ℝ) / 1 ^ 2) (2 * (1 / 100 : ℝ) * 2 * (3 / 10 : ℝ) ^ 2) =
      (36 / 10000 : ℝ) := by norm_num
  rw [hmin] at h
  exact h

end Result7

/-! ## 10. Axiom checks -/
#print axioms Result7.mv_optimal_demand_unique
#print axioms Result7.clearing_existsUnique
#print axioms Result7.clearing_positive_supply
#print axioms Result7.L2_decomp
#print axioms Result7.L2_error
#print axioms Result7.gap_two_sided_bound
#print axioms Result7.share_iff
#print axioms Result7.capacity_requirement_of_gap_le
#print axioms Result7.expectedEntryPayoff_strictAntiOn
#print axioms Result7.expectedEntryPayoff_tendsto_zero
#print axioms Result7.freeEntry_existsUnique
#print axioms Result7.freeEntry_mse_eq_min
#print axioms Result7.result7_free_entry
#print axioms Result7.result7_mistake_independence
#print axioms Result7.result7_positive_floor
#print axioms Result7.result7_population_floor
#print axioms Result7.result7_rms_eq_min
#print axioms Result7.cara_normal_gt_mv
#print axioms Result7.worked_table_row1
#print axioms Result7.worked_table_row2
#print axioms Result7.worked_table_row3
#print axioms Result7.worked_table_row4
#print axioms Result7.worked_table_row5
#print axioms Result7.witness_h_sign
#print axioms Result7.witness_h_fu
#print axioms Result7.witness_h_uu
#print axioms Result7.witness_h_var
#print axioms Result7.witness_four_state_ED2
#print axioms Result7.witness_four_state_gap_bounds
#print axioms Result7.witness_result7_active_entry
