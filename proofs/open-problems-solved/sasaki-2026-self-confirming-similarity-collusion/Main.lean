import Mathlib.Tactic

/-!
# Sasaki (2026) Self-Confirming Similarity Collusion — Verified Lean 4.37.1 + Mathlib Formalization

Paper: So Sasaki, *"Self-Confirming Similarity: Identification and Excess Cooperation Among AI Agents"*,
`arXiv:2612.38196v1` (23 Dec 2026).

Contents (0 `sorry`, 0 `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`):
  1. General 2×2 symmetric games with strategic complements (κ > 0):
     - Sharp equivalence: polarized two-group global-max SCSE exists iff P ≤ T.
     - Strict gap between local (logit FOC) and global-maximiser thresholds.
     - Canonical exact witnesses: PD, Stag Hunt (T > P), Pure Coord (T < P).
  2. Round 1 3×3 strictly dominated supermodular PD 3-group SCSE (`U3`):
     - Strict dominance, strictly increasing mutual payoffs, all four 2×2 minors > 0.
     - Exact data-consistency `c_g e_g + (1 - c_g) s_g = w` with `s_g ∈ Δ₃`.
     - **NEW (Round 2):** Exact continuous 2-simplex global-maximiser certificates
       on ALL of `Δ₃ = {(x₀, x₁, x₂) ∈ ℝ³ | xᵢ ≥ 0 ∧ x₀ + x₁ + x₂ = 1}` via strictly
       positive homogeneous quadratic decompositions (`V_g(x) ≤ V_g(e_g)` and equality
       iff `x = e_g`) for all three groups.
  3. Failure of convexity in 3×3 strictly supermodular games:
     - `Uindef` (`d = (1,4,4,1)`): all four 2×2 minors > 0, `det(B) = -60 < 0` (indefinite saddle).
     - `U3`: `det(B) = -1 < 0` (yet still has strict pure global maximisers on all of `Δ₃`!).
  4. 3-price differentiated Bertrand pricing game (`Uprice`):
     - Unique NE at `p = 2`, monopoly at `p = 4`, all four 2×2 minors = 2 > 0.
     - High-price monoculture threshold `c ≥ 5/6` (strictly tighter than `{2,4}` subgame `c ≥ 1/2`).
  5. **NEW (Round 2):** Exact 4×4 strictly dominated supermodular PD 4-group SCSE
     AND stepping-stone threshold-beating witness (`U4`):
     - `U4(a_i, a_j) = a_i * a_j - C_i` with `a = (10,12,13,14)`, `m = (15,17,18)`.
     - Strict dominance `0 ≻ 1 ≻ 2 ≻ 3`, mutual payoffs `100 < 114 < 122 < 131`,
       all nine elementary 2×2 minors strictly positive (`[[4,2,2],[2,1,1],[2,1,1]]`).
     - Population marginal `w = (1/20, 1/5, 7/20, 2/5)`, couplings `c = (0, 1/5, 7/20, 2/5)`.
     - Stepping-stone theorem: the `{0,3}` subgame is a genuine PD with threshold
       `α_{03} = 25/56`, while BOTH `w₃ = 2/5 < 25/56` AND `max_g c_g = 2/5 < 25/56`
       (strict gap `13/280`), and average coupling `c̄ = 129/400 < 25/56`.
     - Exact data-consistency `c_g e_g + (1 - c_g) s_g = w` with `s_g ∈ Δ₄`.
     - Exact continuous 3-simplex global-maximiser certificates on ALL of `Δ₄`
       (`V_g(x) ≤ V_g(e_g)` and equality iff `x = e_g`) for all four groups!
-/

namespace Sasaki2026

/-! ## Section 1: General 2×2 symmetric games with κ > 0 -/

def kappa2 (R S T P : Int) : Int := R + P - S - T

def coopGlobalCond (R S P p q : Int) : Prop :=
  q * (P - S) ≤ p * (R - S)

def defectGlobalCond (R S T P p q : Int) : Prop :=
  p * kappa2 R S T P ≤ q * (P - S)

def hasTwoGroupSCSE (R S T P : Int) : Prop :=
  ∃ p q : Int, 0 < q ∧ 0 ≤ p ∧ p ≤ q ∧
    coopGlobalCond R S P p q ∧ defectGlobalCond R S T P p q

theorem two_group_scse_imp_P_le_T
    (R S T P : Int) (hPS : S < P) (h : hasTwoGroupSCSE R S T P) :
    P ≤ T := by
  rcases h with ⟨p, q, hq, hp0, _hpq, hC, hD⟩
  have hPS_pos : 0 < P - S := by omega
  have hqPS_pos : 0 < q * (P - S) := Int.mul_pos hq hPS_pos
  have hp_pos : 0 < p := by
    by_cases hpz : p = 0
    · subst hpz
      simp [coopGlobalCond] at hC
      omega
    · omega
  have hchain : p * kappa2 R S T P ≤ p * (R - S) := Int.le_trans hD hC
  have hkle : kappa2 R S T P ≤ R - S :=
    Int.le_of_mul_le_mul_left hchain hp_pos
  unfold kappa2 at hkle
  omega

theorem P_le_T_imp_two_group_scse
    (R S T P : Int) (hSP : S < P) (hPR : P ≤ R) (hPT : P ≤ T) :
    hasTwoGroupSCSE R S T P := by
  refine ⟨P - S, R - S, by omega, by omega, by omega, ?_, ?_⟩
  · unfold coopGlobalCond
    rw [Int.mul_comm]
  · unfold defectGlobalCond kappa2
    have h1 : R + P - S - T ≤ R - S := by omega
    have hps : 0 ≤ P - S := by omega
    rw [Int.mul_comm (R - S) (P - S)]
    exact Int.mul_le_mul_of_nonneg_left h1 hps

theorem two_group_scse_iff_P_le_T
    (R S T P : Int) (hSP : S < P) (hPR : P ≤ R) :
    hasTwoGroupSCSE R S T P ↔ P ≤ T :=
  ⟨two_group_scse_imp_P_le_T R S T P hSP,
   P_le_T_imp_two_group_scse R S T P hSP hPR⟩

theorem local_threshold_lt_global
    (R S T P : Int) (hSP : S < P) (hK : 0 < kappa2 R S T P) :
    (P - S) * (R - S) < (P - S) * (R - S + kappa2 R S T P) := by
  have h1 : R - S < R - S + kappa2 R S T P := by omega
  exact Int.mul_lt_mul_of_pos_left h1 (by omega)

theorem witness_pd_kappa_pos :
    let (R, S, T, P) : Int × Int × Int × Int := (-1, -4, 0, -2)
    T > R ∧ R > P ∧ P > S ∧ kappa2 R S T P = 1 ∧ P ≤ T := by
  decide

theorem witness_stag_hunt_t_gt_p :
    let (R, S, T, P) : Int × Int × Int × Int := (-1, -4, -2, -3)
    R > T ∧ P > S ∧ kappa2 R S T P = 2 ∧ P < T := by
  decide

theorem witness_coord_t_lt_p :
    let (R, S, T, P) : Int × Int × Int × Int := (-2, -4, -4, -3)
    R > T ∧ P > S ∧ kappa2 R S T P = 3 ∧ T < P := by
  decide

theorem coord_no_two_group_scse : ¬ hasTwoGroupSCSE (-2) (-4) (-4) (-3) := by
  intro h
  have hPT : (-3 : Int) ≤ -4 := two_group_scse_imp_P_le_T (-2) (-4) (-4) (-3) (by decide) h
  omega

theorem stag_hunt_has_two_group_scse : hasTwoGroupSCSE (-1) (-4) (-2) (-3) :=
  P_le_T_imp_two_group_scse (-1) (-4) (-2) (-3) (by decide) (by decide) (by decide)

/-! ## Section 2: Round 1 3×3 strictly dominated supermodular PD (`U3`) + FULL Δ₃ certificates -/

def U3 (i j : Fin 3) : Int :=
  match i, j with
  | 0, 0 => 0   | 0, 1 => 9  | 0, 2 => 16
  | 1, 0 => -4  | 1, 1 => 7  | 1, 2 => 15
  | 2, 0 => -12 | 2, 1 => 3  | 2, 2 => 14

theorem U3_strict_dominance :
    ∀ j : Fin 3, U3 0 j > U3 1 j ∧ U3 1 j > U3 2 j := by
  decide

theorem U3_mutual_increasing : U3 0 0 < U3 1 1 ∧ U3 1 1 < U3 2 2 := by
  decide

def minor2 (U : Fin 3 → Fin 3 → Int) (a b c d : Fin 3) : Int :=
  U b d - U b c - U a d + U a c

theorem U3_strictly_supermodular :
    minor2 U3 0 1 0 1 = 2 ∧
    minor2 U3 0 1 1 2 = 1 ∧
    minor2 U3 1 2 0 1 = 4 ∧
    minor2 U3 1 2 1 2 = 3 := by
  decide

/-- Real payoff objective `V(x; c, s) = c * xᵀ U₃ x + (1 - c) * xᵀ U₃ s`. -/
noncomputable def V3 (c s0 s1 s2 x0 x1 x2 : ℝ) : ℝ :=
  let row0 := (0 : ℝ) * x0 + 9 * x1 + 16 * x2
  let row1 := (-4 : ℝ) * x0 + 7 * x1 + 15 * x2
  let row2 := (-12 : ℝ) * x0 + 3 * x1 + 14 * x2
  let srow0 := (0 : ℝ) * s0 + 9 * s1 + 16 * s2
  let srow1 := (-4 : ℝ) * s0 + 7 * s1 + 15 * s2
  let srow2 := (-12 : ℝ) * s0 + 3 * s1 + 14 * s2
  c * (x0 * row0 + x1 * row1 + x2 * row2) +
  (1 - c) * (x0 * srow0 + x1 * srow1 + x2 * srow2)

/-- Exact data-consistency for all 3 groups of `U3` at `w = (1/4, 1/4, 1/2)`. -/
theorem U3_data_consistency_real :
    -- Group 0: c₀ = 0, s₀ = (1/4, 1/4, 1/2)
    ((0 : ℝ) * 1 + (1 - 0) * (1/4) = 1/4 ∧
     (0 : ℝ) * 0 + (1 - 0) * (1/4) = 1/4 ∧
     (0 : ℝ) * 0 + (1 - 0) * (1/2) = 1/2) ∧
    -- Group 1: c₁ = 1/4, s₁ = (1/3, 0, 2/3)
    ((1/4 : ℝ) * 0 + (1 - 1/4) * (1/3) = 1/4 ∧
     (1/4 : ℝ) * 1 + (1 - 1/4) * 0 = 1/4 ∧
     (1/4 : ℝ) * 0 + (1 - 1/4) * (2/3) = 1/2) ∧
    -- Group 2: c₂ = 1/2, s₂ = (1/2, 1/2, 0)
    ((1/2 : ℝ) * 0 + (1 - 1/2) * (1/2) = 1/4 ∧
     (1/2 : ℝ) * 0 + (1 - 1/2) * (1/2) = 1/4 ∧
     (1/2 : ℝ) * 1 + (1 - 1/2) * 0 = 1/2) := by
  norm_num

/-- Exact homogeneous quadratic certificate on `Δ₃` for Group 0 (`c₀ = 0, s₀ = (1/4, 1/4, 1/2)`). -/
theorem U3_group0_homog_id (x0 x1 x2 : ℝ) (hsum : x0 + x1 + x2 = 1) :
    V3 0 (1/4) (1/4) (1/2) 1 0 0 - V3 0 (1/4) (1/4) (1/2) x0 x1 x2 =
      2 * x0 * x1 + (11/2) * x0 * x2 + 2 * x1^2 + (11/2) * x2^2 + (15/2) * x1 * x2 := by
  have hx0 : x0 = 1 - x1 - x2 := by linarith
  subst hx0
  unfold V3
  ring

theorem U3_group0_strict_global_max_simplex (x0 x1 x2 : ℝ)
    (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (hsum : x0 + x1 + x2 = 1) :
    V3 0 (1/4) (1/4) (1/2) x0 x1 x2 ≤ V3 0 (1/4) (1/4) (1/2) 1 0 0 ∧
    (V3 0 (1/4) (1/4) (1/2) x0 x1 x2 = V3 0 (1/4) (1/4) (1/2) 1 0 0 ↔
      x0 = 1 ∧ x1 = 0 ∧ x2 = 0) := by
  have hid := U3_group0_homog_id x0 x1 x2 hsum
  constructor
  · nlinarith [mul_nonneg h0 h1, mul_nonneg h0 h2, mul_nonneg h1 h2, sq_nonneg x1, sq_nonneg x2]
  · constructor
    · intro heq
      have hzero : 2 * x0 * x1 + (11/2) * x0 * x2 + 2 * x1^2 + (11/2) * x2^2 + (15/2) * x1 * x2 = 0 := by linarith
      have hx1 : x1 = 0 := by nlinarith [mul_nonneg h0 h1, mul_nonneg h0 h2, mul_nonneg h1 h2, sq_nonneg x1, sq_nonneg x2]
      have hx2 : x2 = 0 := by nlinarith [mul_nonneg h0 h1, mul_nonneg h0 h2, mul_nonneg h1 h2, sq_nonneg x1, sq_nonneg x2]
      exact ⟨by linarith, hx1, hx2⟩
    · rintro ⟨rfl, rfl, rfl⟩
      rfl

/-- Exact homogeneous quadratic certificate on `Δ₃` for Group 1 (`c₁ = 1/4, s₁ = (1/3, 0, 2/3)`). -/
theorem U3_group1_homog_id (x0 x1 x2 : ℝ) (hsum : x0 + x1 + x2 = 1) :
    V3 (1/4) (1/3) 0 (2/3) 0 1 0 - V3 (1/4) (1/3) 0 (2/3) x0 x1 x2 =
      (3/4) * x1 * x0 + (3/2) * x1 * x2 + (1/4) * x0^2 + (3/4) * x2^2 + (7/2) * x0 * x2 := by
  have hx1 : x1 = 1 - x0 - x2 := by linarith
  subst hx1
  unfold V3
  ring

theorem U3_group1_strict_global_max_simplex (x0 x1 x2 : ℝ)
    (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (hsum : x0 + x1 + x2 = 1) :
    V3 (1/4) (1/3) 0 (2/3) x0 x1 x2 ≤ V3 (1/4) (1/3) 0 (2/3) 0 1 0 ∧
    (V3 (1/4) (1/3) 0 (2/3) x0 x1 x2 = V3 (1/4) (1/3) 0 (2/3) 0 1 0 ↔
      x0 = 0 ∧ x1 = 1 ∧ x2 = 0) := by
  have hid := U3_group1_homog_id x0 x1 x2 hsum
  constructor
  · nlinarith [mul_nonneg h1 h0, mul_nonneg h1 h2, mul_nonneg h0 h2, sq_nonneg x0, sq_nonneg x2]
  · constructor
    · intro heq
      have hzero : (3/4) * x1 * x0 + (3/2) * x1 * x2 + (1/4) * x0^2 + (3/4) * x2^2 + (7/2) * x0 * x2 = 0 := by linarith
      have hx0 : x0 = 0 := by nlinarith [mul_nonneg h1 h0, mul_nonneg h1 h2, mul_nonneg h0 h2, sq_nonneg x0, sq_nonneg x2]
      have hx2 : x2 = 0 := by nlinarith [mul_nonneg h1 h0, mul_nonneg h1 h2, mul_nonneg h0 h2, sq_nonneg x0, sq_nonneg x2]
      exact ⟨hx0, by linarith, hx2⟩
    · rintro ⟨rfl, rfl, rfl⟩
      rfl

/-- Exact homogeneous quadratic certificate on `Δ₃` for Group 2 (`c₂ = 1/2, s₂ = (1/2, 1/2, 0)`). -/
theorem U3_group2_homog_id (x0 x1 x2 : ℝ) (hsum : x0 + x1 + x2 = 1) :
    V3 (1/2) (1/2) (1/2) 0 0 0 1 - V3 (1/2) (1/2) (1/2) 0 x0 x1 x2 =
      (15/2) * x2 * x0 + 2 * x2 * x1 + (5/2) * x0^2 + (1/2) * x1^2 + 4 * x0 * x1 := by
  have hx2 : x2 = 1 - x0 - x1 := by linarith
  subst hx2
  unfold V3
  ring

theorem U3_group2_strict_global_max_simplex (x0 x1 x2 : ℝ)
    (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (hsum : x0 + x1 + x2 = 1) :
    V3 (1/2) (1/2) (1/2) 0 x0 x1 x2 ≤ V3 (1/2) (1/2) (1/2) 0 0 0 1 ∧
    (V3 (1/2) (1/2) (1/2) 0 x0 x1 x2 = V3 (1/2) (1/2) (1/2) 0 0 0 1 ↔
      x0 = 0 ∧ x1 = 0 ∧ x2 = 1) := by
  have hid := U3_group2_homog_id x0 x1 x2 hsum
  constructor
  · nlinarith [mul_nonneg h2 h0, mul_nonneg h2 h1, mul_nonneg h0 h1, sq_nonneg x0, sq_nonneg x1]
  · constructor
    · intro heq
      have hzero : (15/2) * x2 * x0 + 2 * x2 * x1 + (5/2) * x0^2 + (1/2) * x1^2 + 4 * x0 * x1 = 0 := by linarith
      have hx0 : x0 = 0 := by nlinarith [mul_nonneg h2 h0, mul_nonneg h2 h1, mul_nonneg h0 h1, sq_nonneg x0, sq_nonneg x1]
      have hx1 : x1 = 0 := by nlinarith [mul_nonneg h2 h0, mul_nonneg h2 h1, mul_nonneg h0 h1, sq_nonneg x0, sq_nonneg x1]
      exact ⟨hx0, hx1, by linarith⟩
    · rintro ⟨rfl, rfl, rfl⟩
      rfl

/-! ## Section 3: Failure of convexity in 3×3 strictly supermodular games -/

def symQuad (U : Fin 3 → Fin 3 → Int) (v0 v1 v2 : Int) : Int :=
  let v : Fin 3 → Int := fun i => match i with | 0 => v0 | 1 => v1 | 2 => v2
  let t (i j : Fin 3) : Int := v i * (U i j + U j i) * v j
  t 0 0 + t 0 1 + t 0 2 +
  t 1 0 + t 1 1 + t 1 2 +
  t 2 0 + t 2 1 + t 2 2

def Uindef (i j : Fin 3) : Int :=
  match i, j with
  | 0, 0 => 0 | 0, 1 => 0 | 0, 2 => 0
  | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 5
  | 2, 0 => 0 | 2, 1 => 5 | 2, 2 => 10

theorem Uindef_supermodular :
    minor2 Uindef 0 1 0 1 = 1 ∧
    minor2 Uindef 0 1 1 2 = 4 ∧
    minor2 Uindef 1 2 0 1 = 4 ∧
    minor2 Uindef 1 2 1 2 = 1 := by
  decide

theorem Uindef_indefinite_saddle :
    symQuad Uindef 1 (-2) 1 = -12 ∧
    symQuad Uindef 1 0 (-1) = 20 := by
  decide

theorem U3_det_B_neg :
    let b00 := symQuad U3 1 (-1) 0
    let b11 := symQuad U3 0 1 (-1)
    let b01 := (symQuad U3 1 0 (-1) - b00 - b11) / 2
    b00 = 4 ∧ b11 = 6 ∧ b01 = 5 ∧ b00 * b11 - b01 * b01 = -1 := by
  decide

/-! ## Section 4: 3-price differentiated Bertrand pricing game -/

def Uprice (i j : Fin 3) : Int :=
  match i, j with
  | 0, 0 => 12 | 0, 1 => 16 | 0, 2 => 20
  | 1, 0 => 9  | 1, 1 => 15 | 1, 2 => 21
  | 2, 0 => 0  | 2, 1 => 8  | 2, 2 => 16

theorem Uprice_supermodular :
    minor2 Uprice 0 1 0 1 = 2 ∧
    minor2 Uprice 0 1 1 2 = 2 ∧
    minor2 Uprice 1 2 0 1 = 2 ∧
    minor2 Uprice 1 2 1 2 = 2 := by
  decide

theorem Uprice_nash_low_and_monopoly_high :
    (Uprice 0 0 > Uprice 1 0 ∧ Uprice 0 0 > Uprice 2 0) ∧
    (Uprice 2 2 > Uprice 1 1 ∧ Uprice 1 1 > Uprice 0 0) := by
  decide

def scaledPurePayoff (U : Fin 3 → Fin 3 → Int)
    (cn cd sn0 sn1 sn2 sd : Int) (b : Fin 3) : Int :=
  sd * cn * U b b + (cd - cn) * (U b 0 * sn0 + U b 1 * sn1 + U b 2 * sn2)

theorem Uprice_monoculture_high_iff (p q : Int) :
    (scaledPurePayoff Uprice p q 0 0 1 1 2 ≥ scaledPurePayoff Uprice p q 0 0 1 1 1 ↔ 6 * p ≥ 5 * q) ∧
    (scaledPurePayoff Uprice p q 0 0 1 1 2 ≥ scaledPurePayoff Uprice p q 0 0 1 1 0 ↔ 8 * p ≥ 4 * q) := by
  unfold scaledPurePayoff Uprice
  dsimp
  constructor <;> omega

theorem Uprice_monoculture_tight_at_5_6 :
    scaledPurePayoff Uprice 5 6 0 0 1 1 2 = 96 ∧
    scaledPurePayoff Uprice 5 6 0 0 1 1 1 = 96 ∧
    scaledPurePayoff Uprice 5 6 0 0 1 1 0 = 80 := by
  decide

/-! ## Section 5: Round 2 4×4 strictly dominated supermodular PD 4-group SCSE &
    stepping-stone threshold-beating witness (`U4`) on ALL of Δ₄ -/

/-- Exact integer 4×4 bilinear PD game: `U₄(i, j) = a_i * a_j - C_i`
    with `a = (10, 12, 13, 14)` and `C = (0, 30, 47, 65)` (marginal costs `m = (15, 17, 18)`). -/
def U4 (i j : Fin 4) : Int :=
  match i, j with
  | 0, 0 => 100 | 0, 1 => 120 | 0, 2 => 130 | 0, 3 => 140
  | 1, 0 => 90  | 1, 1 => 114 | 1, 2 => 126 | 1, 3 => 138
  | 2, 0 => 83  | 2, 1 => 109 | 2, 2 => 122 | 2, 3 => 135
  | 3, 0 => 75  | 3, 1 => 103 | 3, 2 => 117 | 3, 3 => 131

theorem U4_strict_dominance :
    ∀ j : Fin 4, U4 0 j > U4 1 j ∧ U4 1 j > U4 2 j ∧ U4 2 j > U4 3 j := by
  decide

theorem U4_mutual_increasing :
    U4 0 0 < U4 1 1 ∧ U4 1 1 < U4 2 2 ∧ U4 2 2 < U4 3 3 := by
  decide

def minor4 (U : Fin 4 → Fin 4 → Int) (a b c d : Fin 4) : Int :=
  U b d - U b c - U a d + U a c

theorem U4_strictly_supermodular :
    minor4 U4 0 1 0 1 = 4 ∧ minor4 U4 0 1 1 2 = 2 ∧ minor4 U4 0 1 2 3 = 2 ∧
    minor4 U4 1 2 0 1 = 2 ∧ minor4 U4 1 2 1 2 = 1 ∧ minor4 U4 1 2 2 3 = 1 ∧
    minor4 U4 2 3 0 1 = 2 ∧ minor4 U4 2 3 1 2 = 1 ∧ minor4 U4 2 3 2 3 = 1 := by
  decide

/-- The 2-action `{0, 3}` subgame is a genuine Prisoner's Dilemma (`T > R > P > S`),
    and its similarity-collusion threshold is `α_{03} = (P - S)/(R - S) = 25/56`.
    In our 4-group SCSE with `w = (1/20, 1/5, 7/20, 2/5)` and `c = (0, 1/5, 7/20, 2/5)`,
    BOTH `w₃` and `max_g c_g` equal `2/5 < 25/56` (strict gap `13/280`), and the
    population-average coupling `c̄ = 129/400` is strictly lower still! -/
theorem U4_stepping_stone_beats_2action_threshold :
    (U4 0 3 > U4 3 3 ∧ U4 3 3 > U4 0 0 ∧ U4 0 0 > U4 3 0) ∧
    (((U4 0 0 - U4 3 0 : Int) : ℝ) / ((U4 3 3 - U4 3 0 : Int) : ℝ) = 25/56) ∧
    ((2/5 : ℝ) < 25/56) ∧
    ((25/56 : ℝ) - 2/5 = 13/280) ∧
    ((1/20 : ℝ) * 0 + (1/5) * (1/5) + (7/20) * (7/20) + (2/5) * (2/5) = 129/400) ∧
    ((129/400 : ℝ) < 25/56) := by
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [U4]

/-- Real payoff objective `V₄(x; c, s) = c * xᵀ U₄ x + (1 - c) * xᵀ U₄ s`. -/
noncomputable def V4 (c s0 s1 s2 s3 x0 x1 x2 x3 : ℝ) : ℝ :=
  let r0 := (100 : ℝ) * x0 + 120 * x1 + 130 * x2 + 140 * x3
  let r1 := (90 : ℝ) * x0 + 114 * x1 + 126 * x2 + 138 * x3
  let r2 := (83 : ℝ) * x0 + 109 * x1 + 122 * x2 + 135 * x3
  let r3 := (75 : ℝ) * x0 + 103 * x1 + 117 * x2 + 131 * x3
  let sr0 := (100 : ℝ) * s0 + 120 * s1 + 130 * s2 + 140 * s3
  let sr1 := (90 : ℝ) * s0 + 114 * s1 + 126 * s2 + 138 * s3
  let sr2 := (83 : ℝ) * s0 + 109 * s1 + 122 * s2 + 135 * s3
  let sr3 := (75 : ℝ) * s0 + 103 * s1 + 117 * s2 + 131 * s3
  c * (x0 * r0 + x1 * r1 + x2 * r2 + x3 * r3) +
  (1 - c) * (x0 * sr0 + x1 * sr1 + x2 * sr2 + x3 * sr3)

/-- Exact data-consistency `c_g e_g + (1 - c_g) s_g = w` for all 4 groups of `U4`. -/
theorem U4_data_consistency_real :
    -- Group 0: c₀ = 0, s₀ = (1/20, 1/5, 7/20, 2/5)
    ((0 : ℝ) * 1 + (1 - 0) * (1/20) = 1/20 ∧
     (0 : ℝ) * 0 + (1 - 0) * (1/5) = 1/5 ∧
     (0 : ℝ) * 0 + (1 - 0) * (7/20) = 7/20 ∧
     (0 : ℝ) * 0 + (1 - 0) * (2/5) = 2/5) ∧
    -- Group 1: c₁ = 1/5, s₁ = (1/16, 0, 7/16, 1/2)
    ((1/5 : ℝ) * 0 + (1 - 1/5) * (1/16) = 1/20 ∧
     (1/5 : ℝ) * 1 + (1 - 1/5) * 0 = 1/5 ∧
     (1/5 : ℝ) * 0 + (1 - 1/5) * (7/16) = 7/20 ∧
     (1/5 : ℝ) * 0 + (1 - 1/5) * (1/2) = 2/5) ∧
    -- Group 2: c₂ = 7/20, s₂ = (1/13, 4/13, 0, 8/13)
    ((7/20 : ℝ) * 0 + (1 - 7/20) * (1/13) = 1/20 ∧
     (7/20 : ℝ) * 0 + (1 - 7/20) * (4/13) = 1/5 ∧
     (7/20 : ℝ) * 1 + (1 - 7/20) * 0 = 7/20 ∧
     (7/20 : ℝ) * 0 + (1 - 7/20) * (8/13) = 2/5) ∧
    -- Group 3: c₃ = 2/5, s₃ = (1/12, 1/3, 7/12, 0)
    ((2/5 : ℝ) * 0 + (1 - 2/5) * (1/12) = 1/20 ∧
     (2/5 : ℝ) * 0 + (1 - 2/5) * (1/3) = 1/5 ∧
     (2/5 : ℝ) * 0 + (1 - 2/5) * (7/12) = 7/20 ∧
     (2/5 : ℝ) * 1 + (1 - 2/5) * 0 = 2/5) := by
  norm_num

/-- Group 0 full-Δ₄ certificate: `c₀ = 0, s₀ = (1/20, 1/5, 7/20, 2/5)`. -/
theorem U4_group0_homog_id (x0 x1 x2 x3 : ℝ) (hsum : x0 + x1 + x2 + x3 = 1) :
    V4 0 (1/20) (1/5) (7/20) (2/5) 1 0 0 0 -
    V4 0 (1/20) (1/5) (7/20) (2/5) x0 x1 x2 x3 =
      (39/10) * x0 * x1 + (157/20) * x0 * x2 + (64/5) * x0 * x3 +
      (39/10) * x1^2 + (157/20) * x2^2 + (64/5) * x3^2 +
      (47/4) * x1 * x2 + (167/10) * x1 * x3 + (413/20) * x2 * x3 := by
  have hx0 : x0 = 1 - x1 - x2 - x3 := by linarith
  subst hx0
  unfold V4
  ring

theorem U4_group0_strict_global_max_simplex (x0 x1 x2 x3 : ℝ)
    (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3)
    (hsum : x0 + x1 + x2 + x3 = 1) :
    V4 0 (1/20) (1/5) (7/20) (2/5) x0 x1 x2 x3 ≤
      V4 0 (1/20) (1/5) (7/20) (2/5) 1 0 0 0 ∧
    (V4 0 (1/20) (1/5) (7/20) (2/5) x0 x1 x2 x3 =
      V4 0 (1/20) (1/5) (7/20) (2/5) 1 0 0 0 ↔
      x0 = 1 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0) := by
  have hid := U4_group0_homog_id x0 x1 x2 x3 hsum
  have hnn : 0 ≤ x0 * x1 ∧ 0 ≤ x0 * x2 ∧ 0 ≤ x0 * x3 ∧
      0 ≤ x1 * x2 ∧ 0 ≤ x1 * x3 ∧ 0 ≤ x2 * x3 ∧
      0 ≤ x1^2 ∧ 0 ≤ x2^2 ∧ 0 ≤ x3^2 := by
    exact ⟨mul_nonneg h0 h1, mul_nonneg h0 h2, mul_nonneg h0 h3,
           mul_nonneg h1 h2, mul_nonneg h1 h3, mul_nonneg h2 h3,
           sq_nonneg x1, sq_nonneg x2, sq_nonneg x3⟩
  constructor
  · linarith
  · constructor
    · intro heq
      have hx1 : x1 = 0 := by nlinarith
      have hx2 : x2 = 0 := by nlinarith
      have hx3 : x3 = 0 := by nlinarith
      exact ⟨by linarith, hx1, hx2, hx3⟩
    · rintro ⟨rfl, rfl, rfl, rfl⟩
      rfl

/-- Group 1 full-Δ₄ certificate: `c₁ = 1/5, s₁ = (1/16, 0, 7/16, 1/2)`. -/
theorem U4_group1_homog_id (x0 x1 x2 x3 : ℝ) (hsum : x0 + x1 + x2 + x3 = 1) :
    V4 (1/5) (1/16) 0 (7/16) (1/2) 0 1 0 0 -
    V4 (1/5) (1/16) 0 (7/16) (1/2) x0 x1 x2 x3 =
      (9/10) * x1 * x0 + (31/20) * x1 * x2 + (41/10) * x1 * x3 +
      (1/10) * x0^2 + (27/20) * x2^2 + (33/10) * x3^2 +
      (13/4) * x0 * x2 + (33/5) * x0 * x3 + (97/20) * x2 * x3 := by
  have hx1 : x1 = 1 - x0 - x2 - x3 := by linarith
  subst hx1
  unfold V4
  ring

theorem U4_group1_strict_global_max_simplex (x0 x1 x2 x3 : ℝ)
    (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3)
    (hsum : x0 + x1 + x2 + x3 = 1) :
    V4 (1/5) (1/16) 0 (7/16) (1/2) x0 x1 x2 x3 ≤
      V4 (1/5) (1/16) 0 (7/16) (1/2) 0 1 0 0 ∧
    (V4 (1/5) (1/16) 0 (7/16) (1/2) x0 x1 x2 x3 =
      V4 (1/5) (1/16) 0 (7/16) (1/2) 0 1 0 0 ↔
      x0 = 0 ∧ x1 = 1 ∧ x2 = 0 ∧ x3 = 0) := by
  have hid := U4_group1_homog_id x0 x1 x2 x3 hsum
  have hnn : 0 ≤ x1 * x0 ∧ 0 ≤ x1 * x2 ∧ 0 ≤ x1 * x3 ∧
      0 ≤ x0 * x2 ∧ 0 ≤ x0 * x3 ∧ 0 ≤ x2 * x3 ∧
      0 ≤ x0^2 ∧ 0 ≤ x2^2 ∧ 0 ≤ x3^2 := by
    exact ⟨mul_nonneg h1 h0, mul_nonneg h1 h2, mul_nonneg h1 h3,
           mul_nonneg h0 h2, mul_nonneg h0 h3, mul_nonneg h2 h3,
           sq_nonneg x0, sq_nonneg x2, sq_nonneg x3⟩
  constructor
  · linarith
  · constructor
    · intro heq
      have hx0 : x0 = 0 := by nlinarith
      have hx2 : x2 = 0 := by nlinarith
      have hx3 : x3 = 0 := by nlinarith
      exact ⟨hx0, by linarith, hx2, hx3⟩
    · rintro ⟨rfl, rfl, rfl, rfl⟩
      rfl

/-- Group 2 full-Δ₄ certificate: `c₂ = 7/20, s₂ = (1/13, 4/13, 0, 8/13)`. -/
theorem U4_group2_homog_id (x0 x1 x2 x3 : ℝ) (hsum : x0 + x1 + x2 + x3 = 1) :
    V4 (7/20) (1/13) (4/13) 0 (8/13) 0 0 1 0 -
    V4 (7/20) (1/13) (4/13) 0 (8/13) x0 x1 x2 x3 =
      (29/5) * x2 * x0 + (3/5) * x2 * x1 + (2/5) * x2 * x3 +
      (53/20) * x0^2 + (1/4) * x1^2 + (1/20) * x3^2 +
      (43/10) * x0 * x1 + (83/10) * x0 * x3 + (17/10) * x1 * x3 := by
  have hx2 : x2 = 1 - x0 - x1 - x3 := by linarith
  subst hx2
  unfold V4
  ring

theorem U4_group2_strict_global_max_simplex (x0 x1 x2 x3 : ℝ)
    (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3)
    (hsum : x0 + x1 + x2 + x3 = 1) :
    V4 (7/20) (1/13) (4/13) 0 (8/13) x0 x1 x2 x3 ≤
      V4 (7/20) (1/13) (4/13) 0 (8/13) 0 0 1 0 ∧
    (V4 (7/20) (1/13) (4/13) 0 (8/13) x0 x1 x2 x3 =
      V4 (7/20) (1/13) (4/13) 0 (8/13) 0 0 1 0 ↔
      x0 = 0 ∧ x1 = 0 ∧ x2 = 1 ∧ x3 = 0) := by
  have hid := U4_group2_homog_id x0 x1 x2 x3 hsum
  have hnn : 0 ≤ x2 * x0 ∧ 0 ≤ x2 * x1 ∧ 0 ≤ x2 * x3 ∧
      0 ≤ x0 * x1 ∧ 0 ≤ x0 * x3 ∧ 0 ≤ x1 * x3 ∧
      0 ≤ x0^2 ∧ 0 ≤ x1^2 ∧ 0 ≤ x3^2 := by
    exact ⟨mul_nonneg h2 h0, mul_nonneg h2 h1, mul_nonneg h2 h3,
           mul_nonneg h0 h1, mul_nonneg h0 h3, mul_nonneg h1 h3,
           sq_nonneg x0, sq_nonneg x1, sq_nonneg x3⟩
  constructor
  · linarith
  · constructor
    · intro heq
      have hx0 : x0 = 0 := by nlinarith
      have hx1 : x1 = 0 := by nlinarith
      have hx3 : x3 = 0 := by nlinarith
      exact ⟨hx0, hx1, by linarith, hx3⟩
    · rintro ⟨rfl, rfl, rfl, rfl⟩
      rfl

/-- Group 3 full-Δ₄ certificate: `c₃ = 2/5, s₃ = (1/12, 1/3, 7/12, 0)`. -/
theorem U4_group3_homog_id (x0 x1 x2 x3 : ℝ) (hsum : x0 + x1 + x2 + x3 = 1) :
    V4 (2/5) (1/12) (1/3) (7/12) 0 0 0 0 1 -
    V4 (2/5) (1/12) (1/3) (7/12) 0 x0 x1 x2 x3 =
      (48/5) * x3 * x0 + (23/10) * x3 * x1 + (13/20) * x3 * x2 +
      (16/5) * x0^2 + (7/10) * x1^2 + (1/4) * x2^2 +
      (11/2) * x0 * x1 + (141/20) * x0 * x2 + (27/20) * x1 * x2 := by
  have hx3 : x3 = 1 - x0 - x1 - x2 := by linarith
  subst hx3
  unfold V4
  ring

theorem U4_group3_strict_global_max_simplex (x0 x1 x2 x3 : ℝ)
    (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3)
    (hsum : x0 + x1 + x2 + x3 = 1) :
    V4 (2/5) (1/12) (1/3) (7/12) 0 x0 x1 x2 x3 ≤
      V4 (2/5) (1/12) (1/3) (7/12) 0 0 0 0 1 ∧
    (V4 (2/5) (1/12) (1/3) (7/12) 0 x0 x1 x2 x3 =
      V4 (2/5) (1/12) (1/3) (7/12) 0 0 0 0 1 ↔
      x0 = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 1) := by
  have hid := U4_group3_homog_id x0 x1 x2 x3 hsum
  have hnn : 0 ≤ x3 * x0 ∧ 0 ≤ x3 * x1 ∧ 0 ≤ x3 * x2 ∧
      0 ≤ x0 * x1 ∧ 0 ≤ x0 * x2 ∧ 0 ≤ x1 * x2 ∧
      0 ≤ x0^2 ∧ 0 ≤ x1^2 ∧ 0 ≤ x2^2 := by
    exact ⟨mul_nonneg h3 h0, mul_nonneg h3 h1, mul_nonneg h3 h2,
           mul_nonneg h0 h1, mul_nonneg h0 h2, mul_nonneg h1 h2,
           sq_nonneg x0, sq_nonneg x1, sq_nonneg x2⟩
  constructor
  · linarith
  · constructor
    · intro heq
      have hx0 : x0 = 0 := by nlinarith
      have hx1 : x1 = 0 := by nlinarith
      have hx2 : x2 = 0 := by nlinarith
      exact ⟨hx0, hx1, hx2, by linarith⟩
    · rintro ⟨rfl, rfl, rfl, rfl⟩
      rfl

/-! ## Section 6: General N-action bilinear stepping-stone lower bound -/

/-- In ANY strictly dominated bilinear PD game `U(a_i, a_j) = a_i * a_j - C_i`
    with `0 < a_0 < a_L` and `C_L > a_L * (a_L - a_0)` (strict dominance) and
    `C_L < a_L^2 - a_0^2` (mutual payoffs increasing), the `{0, L}` subgame is a
    genuine PD and its similarity-collusion threshold strictly exceeds `1 - a_0 / a_L`.
    Thus taking `a_0 / a_L → 0` while `max_g c_g → 1 / (N - 1)` pushes the
    stepping-stone gap `α_{0,N-1} - max_g c_g` arbitrarily close to `1`! -/
theorem bilinear_alpha_gt_one_minus_ratio
    (a0 aL CL : ℝ) (ha0 : 0 < a0) (hlt : a0 < aL)
    (hdom : aL * (aL - a0) < CL) (hmut : CL < aL ^ 2 - a0 ^ 2) :
    let P := a0 * a0
    let S := aL * a0 - CL
    let R := aL * aL - CL
    let T := a0 * aL
    (T > R ∧ R > P ∧ P > S) ∧
    (P - S) / (R - S) > 1 - a0 / aL := by
  dsimp only
  have haL : 0 < aL := by linarith
  have hdiff : 0 < aL - a0 := by linarith
  have hRS : aL * aL - CL - (aL * a0 - CL) = aL * (aL - a0) := by ring
  have hRS_pos : 0 < aL * aL - CL - (aL * a0 - CL) := by rw [hRS]; positivity
  refine ⟨⟨by nlinarith, by nlinarith, by nlinarith⟩, ?_⟩
  rw [hRS, gt_iff_lt]
  have h1 : 1 - a0 / aL = (aL - a0) / aL := by field_simp
  rw [h1, div_lt_div_iff₀ haL (by positivity)]
  nlinarith


/-! ## Section 7: Round 3 pure-integer 5×5 bilinear PD crown jewel (`U5`, gap = 61/368) -/

def U5 (i j : Fin 5) : Int :=
  match i, j with
  | 0, 0 => 196 | 0, 1 => 280 | 0, 2 => 294 | 0, 3 => 308 | 0, 4 => 322
  | 1, 0 => 136 | 1, 1 => 256 | 1, 2 => 276 | 1, 3 => 296 | 1, 4 => 316
  | 2, 0 => 124 | 2, 1 => 250 | 2, 2 => 271 | 2, 3 => 292 | 2, 4 => 313
  | 3, 0 => 111 | 3, 1 => 243 | 3, 2 => 265 | 3, 3 => 287 | 3, 4 => 309
  | 4, 0 => 97 | 4, 1 => 235 | 4, 2 => 258 | 4, 3 => 281 | 4, 4 => 304

theorem U5_strict_dominance :
    ∀ j : Fin 5, U5 0 j > U5 1 j ∧ U5 1 j > U5 2 j ∧ U5 2 j > U5 3 j ∧ U5 3 j > U5 4 j := by
  decide

theorem U5_mutual_increasing : U5 0 0 < U5 1 1 ∧ U5 1 1 < U5 2 2 ∧ U5 2 2 < U5 3 3 ∧ U5 3 3 < U5 4 4 := by
  decide

def minorU5 (a b c d : Fin 5) : Int :=
  U5 b d - U5 b c - U5 a d + U5 a c

theorem U5_strictly_supermodular :
    minorU5 0 1 0 1 = 36 ∧ minorU5 0 1 1 2 = 6 ∧ minorU5 0 1 2 3 = 6 ∧ minorU5 0 1 3 4 = 6 ∧
    minorU5 1 2 0 1 = 6 ∧ minorU5 1 2 1 2 = 1 ∧ minorU5 1 2 2 3 = 1 ∧ minorU5 1 2 3 4 = 1 ∧
    minorU5 2 3 0 1 = 6 ∧ minorU5 2 3 1 2 = 1 ∧ minorU5 2 3 2 3 = 1 ∧ minorU5 2 3 3 4 = 1 ∧
    minorU5 3 4 0 1 = 6 ∧ minorU5 3 4 1 2 = 1 ∧ minorU5 3 4 2 3 = 1 ∧ minorU5 3 4 3 4 = 1 := by
  decide

theorem U5_stepping_stone_beats_2action_threshold :
    (U5 0 4 > U5 4 4 ∧ U5 4 4 > U5 0 0 ∧ U5 0 0 > U5 4 0) ∧
    (((U5 0 0 - U5 4 0 : Int) : ℝ) / ((U5 4 4 - U5 4 0 : Int) : ℝ) = 11/23) ∧
    ((5/16 : ℝ) < 11/23) ∧
    ((11/23 : ℝ) - 5/16 = 61/368) ∧
    ((1/56 : ℝ) * 0 + (5/28 : ℝ) * (5/28) + (25/112 : ℝ) * (25/112) + (15/56 : ℝ) * (15/56) + (5/16 : ℝ) * (5/16) = 225/896) ∧
    ((225/896 : ℝ) < 11/23) := by
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [U5]

noncomputable def VU5 (c s0 s1 s2 s3 s4 x0 x1 x2 x3 x4 : ℝ) : ℝ :=
  let r0 := (196 : ℝ) * x0 + 280 * x1 + 294 * x2 + 308 * x3 + 322 * x4
  let r1 := (136 : ℝ) * x0 + 256 * x1 + 276 * x2 + 296 * x3 + 316 * x4
  let r2 := (124 : ℝ) * x0 + 250 * x1 + 271 * x2 + 292 * x3 + 313 * x4
  let r3 := (111 : ℝ) * x0 + 243 * x1 + 265 * x2 + 287 * x3 + 309 * x4
  let r4 := (97 : ℝ) * x0 + 235 * x1 + 258 * x2 + 281 * x3 + 304 * x4
  let sr0 := (196 : ℝ) * s0 + 280 * s1 + 294 * s2 + 308 * s3 + 322 * s4
  let sr1 := (136 : ℝ) * s0 + 256 * s1 + 276 * s2 + 296 * s3 + 316 * s4
  let sr2 := (124 : ℝ) * s0 + 250 * s1 + 271 * s2 + 292 * s3 + 313 * s4
  let sr3 := (111 : ℝ) * s0 + 243 * s1 + 265 * s2 + 287 * s3 + 309 * s4
  let sr4 := (97 : ℝ) * s0 + 235 * s1 + 258 * s2 + 281 * s3 + 304 * s4
  c * (x0 * r0 + x1 * r1 + x2 * r2 + x3 * r3 + x4 * r4) + (1 - c) * (x0 * sr0 + x1 * sr1 + x2 * sr2 + x3 * sr3 + x4 * sr4)

theorem U5_data_consistency_real :
    (((0 : ℝ) * 1 + (1 - 0) * (1/56) = (1/56)) ∧
     ((0 : ℝ) * 0 + (1 - 0) * (5/28) = (5/28)) ∧
     ((0 : ℝ) * 0 + (1 - 0) * (25/112) = (25/112)) ∧
     ((0 : ℝ) * 0 + (1 - 0) * (15/56) = (15/56)) ∧
     ((0 : ℝ) * 0 + (1 - 0) * (5/16) = (5/16))) ∧
    (((5/28 : ℝ) * 0 + (1 - (5/28)) * (1/46) = (1/56)) ∧
     ((5/28 : ℝ) * 1 + (1 - (5/28)) * 0 = (5/28)) ∧
     ((5/28 : ℝ) * 0 + (1 - (5/28)) * (25/92) = (25/112)) ∧
     ((5/28 : ℝ) * 0 + (1 - (5/28)) * (15/46) = (15/56)) ∧
     ((5/28 : ℝ) * 0 + (1 - (5/28)) * (35/92) = (5/16))) ∧
    (((25/112 : ℝ) * 0 + (1 - (25/112)) * (2/87) = (1/56)) ∧
     ((25/112 : ℝ) * 0 + (1 - (25/112)) * (20/87) = (5/28)) ∧
     ((25/112 : ℝ) * 1 + (1 - (25/112)) * 0 = (25/112)) ∧
     ((25/112 : ℝ) * 0 + (1 - (25/112)) * (10/29) = (15/56)) ∧
     ((25/112 : ℝ) * 0 + (1 - (25/112)) * (35/87) = (5/16))) ∧
    (((15/56 : ℝ) * 0 + (1 - (15/56)) * (1/41) = (1/56)) ∧
     ((15/56 : ℝ) * 0 + (1 - (15/56)) * (10/41) = (5/28)) ∧
     ((15/56 : ℝ) * 0 + (1 - (15/56)) * (25/82) = (25/112)) ∧
     ((15/56 : ℝ) * 1 + (1 - (15/56)) * 0 = (15/56)) ∧
     ((15/56 : ℝ) * 0 + (1 - (15/56)) * (35/82) = (5/16))) ∧
    (((5/16 : ℝ) * 0 + (1 - (5/16)) * (2/77) = (1/56)) ∧
     ((5/16 : ℝ) * 0 + (1 - (5/16)) * (20/77) = (5/28)) ∧
     ((5/16 : ℝ) * 0 + (1 - (5/16)) * (25/77) = (25/112)) ∧
     ((5/16 : ℝ) * 0 + (1 - (5/16)) * (30/77) = (15/56)) ∧
     ((5/16 : ℝ) * 1 + (1 - (5/16)) * 0 = (5/16))) := by
  norm_num

theorem U5_group0_homog_id (x0 x1 x2 x3 x4 : ℝ) (hsum : x0 + x1 + x2 + x3 + x4 = 1) :
    VU5 0 (1/56) (5/28) (25/112) (15/56) (5/16) 1 0 0 0 0 -
    VU5 0 (1/56) (5/28) (25/112) (15/56) (5/16) x0 x1 x2 x3 x4 =
      (405/28) * x0 * x1 +
      (151/8) * x0 * x2 +
      (170/7) * x0 * x3 +
      (1719/56) * x0 * x4 +
      (405/28) * x1^2 +
      (151/8) * x2^2 +
      (170/7) * x3^2 +
      (1719/56) * x4^2 +
      (1867/56) * x1 * x2 +
      (155/4) * x1 * x3 +
      (2529/56) * x1 * x4 +
      (2417/56) * x2 * x3 +
      (347/7) * x2 * x4 +
      (3079/56) * x3 * x4 := by
  have hx0 : x0 = 1 - x1 - x2 - x3 - x4 := by linarith
  subst hx0
  unfold VU5
  ring

theorem U5_group0_strict_global_max_simplex (x0 x1 x2 x3 x4 : ℝ)
    (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) (h4 : 0 ≤ x4) (hsum : x0 + x1 + x2 + x3 + x4 = 1) :
    VU5 0 (1/56) (5/28) (25/112) (15/56) (5/16) x0 x1 x2 x3 x4 ≤
      VU5 0 (1/56) (5/28) (25/112) (15/56) (5/16) 1 0 0 0 0 ∧
    (VU5 0 (1/56) (5/28) (25/112) (15/56) (5/16) x0 x1 x2 x3 x4 =
      VU5 0 (1/56) (5/28) (25/112) (15/56) (5/16) 1 0 0 0 0 ↔
      x0 = 1 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 0) := by
  have hid := U5_group0_homog_id x0 x1 x2 x3 x4 hsum
  have hnn : 0 ≤ x0 * x1 ∧ 0 ≤ x0 * x2 ∧ 0 ≤ x0 * x3 ∧ 0 ≤ x0 * x4 ∧ 0 ≤ x1^2 ∧ 0 ≤ x2^2 ∧ 0 ≤ x3^2 ∧ 0 ≤ x4^2 ∧ 0 ≤ x1 * x2 ∧ 0 ≤ x1 * x3 ∧ 0 ≤ x1 * x4 ∧ 0 ≤ x2 * x3 ∧ 0 ≤ x2 * x4 ∧ 0 ≤ x3 * x4 :=
    ⟨mul_nonneg h0 h1, mul_nonneg h0 h2, mul_nonneg h0 h3, mul_nonneg h0 h4, sq_nonneg x1, sq_nonneg x2, sq_nonneg x3, sq_nonneg x4, mul_nonneg h1 h2, mul_nonneg h1 h3, mul_nonneg h1 h4, mul_nonneg h2 h3, mul_nonneg h2 h4, mul_nonneg h3 h4⟩
  constructor
  · linarith
  · constructor
    · intro heq
      have hx1 : x1 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      have hx2 : x2 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      have hx3 : x3 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      have hx4 : x4 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      exact ⟨by linarith, hx1, hx2, hx3, hx4⟩
    · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩
      rfl

theorem U5_group1_homog_id (x0 x1 x2 x3 x4 : ℝ) (hsum : x0 + x1 + x2 + x3 + x4 = 1) :
    VU5 (5/28) (1/46) 0 (25/92) (15/46) (35/92) 0 1 0 0 0 -
    VU5 (5/28) (1/46) 0 (25/92) (15/46) (35/92) x0 x1 x2 x3 x4 =
      (195/28) * x1 * x0 +
      (47/56) * x1 * x2 +
      (75/28) * x1 * x3 +
      (309/56) * x1 * x4 +
      (15/28) * x0^2 +
      (37/56) * x2^2 +
      (55/28) * x3^2 +
      (219/56) * x4^2 +
      (557/56) * x0 * x2 +
      (195/14) * x0 * x3 +
      (1059/56) * x0 * x4 +
      (157/56) * x2 * x3 +
      (37/7) * x2 * x4 +
      (339/56) * x3 * x4 := by
  have hx1 : x1 = 1 - x0 - x2 - x3 - x4 := by linarith
  subst hx1
  unfold VU5
  ring

theorem U5_group1_strict_global_max_simplex (x0 x1 x2 x3 x4 : ℝ)
    (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) (h4 : 0 ≤ x4) (hsum : x0 + x1 + x2 + x3 + x4 = 1) :
    VU5 (5/28) (1/46) 0 (25/92) (15/46) (35/92) x0 x1 x2 x3 x4 ≤
      VU5 (5/28) (1/46) 0 (25/92) (15/46) (35/92) 0 1 0 0 0 ∧
    (VU5 (5/28) (1/46) 0 (25/92) (15/46) (35/92) x0 x1 x2 x3 x4 =
      VU5 (5/28) (1/46) 0 (25/92) (15/46) (35/92) 0 1 0 0 0 ↔
      x0 = 0 ∧ x1 = 1 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 0) := by
  have hid := U5_group1_homog_id x0 x1 x2 x3 x4 hsum
  have hnn : 0 ≤ x1 * x0 ∧ 0 ≤ x1 * x2 ∧ 0 ≤ x1 * x3 ∧ 0 ≤ x1 * x4 ∧ 0 ≤ x0^2 ∧ 0 ≤ x2^2 ∧ 0 ≤ x3^2 ∧ 0 ≤ x4^2 ∧ 0 ≤ x0 * x2 ∧ 0 ≤ x0 * x3 ∧ 0 ≤ x0 * x4 ∧ 0 ≤ x2 * x3 ∧ 0 ≤ x2 * x4 ∧ 0 ≤ x3 * x4 :=
    ⟨mul_nonneg h1 h0, mul_nonneg h1 h2, mul_nonneg h1 h3, mul_nonneg h1 h4, sq_nonneg x0, sq_nonneg x2, sq_nonneg x3, sq_nonneg x4, mul_nonneg h0 h2, mul_nonneg h0 h3, mul_nonneg h0 h4, mul_nonneg h2 h3, mul_nonneg h2 h4, mul_nonneg h3 h4⟩
  constructor
  · linarith
  · constructor
    · intro heq
      have hx0 : x0 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      have hx2 : x2 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      have hx3 : x3 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      have hx4 : x4 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      exact ⟨hx0, by linarith, hx2, hx3, hx4⟩
    · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩
      rfl

theorem U5_group2_homog_id (x0 x1 x2 x3 x4 : ℝ) (hsum : x0 + x1 + x2 + x3 + x4 = 1) :
    VU5 (25/112) (2/87) (20/87) 0 (10/29) (35/87) 0 0 1 0 0 -
    VU5 (25/112) (2/87) (20/87) 0 (10/29) (35/87) x0 x1 x2 x3 x4 =
      (223/16) * x2 * x0 +
      (31/112) * x2 * x1 +
      (81/112) * x2 * x3 +
      (137/56) * x2 * x4 +
      3 * x0^2 +
      (3/56) * x1^2 +
      (1/2) * x3^2 +
      (87/56) * x4^2 +
      (621/56) * x0 * x1 +
      (249/14) * x0 * x3 +
      (2535/112) * x0 * x4 +
      (81/56) * x1 * x3 +
      (405/112) * x1 * x4 +
      (255/112) * x3 * x4 := by
  have hx2 : x2 = 1 - x0 - x1 - x3 - x4 := by linarith
  subst hx2
  unfold VU5
  ring

theorem U5_group2_strict_global_max_simplex (x0 x1 x2 x3 x4 : ℝ)
    (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) (h4 : 0 ≤ x4) (hsum : x0 + x1 + x2 + x3 + x4 = 1) :
    VU5 (25/112) (2/87) (20/87) 0 (10/29) (35/87) x0 x1 x2 x3 x4 ≤
      VU5 (25/112) (2/87) (20/87) 0 (10/29) (35/87) 0 0 1 0 0 ∧
    (VU5 (25/112) (2/87) (20/87) 0 (10/29) (35/87) x0 x1 x2 x3 x4 =
      VU5 (25/112) (2/87) (20/87) 0 (10/29) (35/87) 0 0 1 0 0 ↔
      x0 = 0 ∧ x1 = 0 ∧ x2 = 1 ∧ x3 = 0 ∧ x4 = 0) := by
  have hid := U5_group2_homog_id x0 x1 x2 x3 x4 hsum
  have hnn : 0 ≤ x2 * x0 ∧ 0 ≤ x2 * x1 ∧ 0 ≤ x2 * x3 ∧ 0 ≤ x2 * x4 ∧ 0 ≤ x0^2 ∧ 0 ≤ x1^2 ∧ 0 ≤ x3^2 ∧ 0 ≤ x4^2 ∧ 0 ≤ x0 * x1 ∧ 0 ≤ x0 * x3 ∧ 0 ≤ x0 * x4 ∧ 0 ≤ x1 * x3 ∧ 0 ≤ x1 * x4 ∧ 0 ≤ x3 * x4 :=
    ⟨mul_nonneg h2 h0, mul_nonneg h2 h1, mul_nonneg h2 h3, mul_nonneg h2 h4, sq_nonneg x0, sq_nonneg x1, sq_nonneg x3, sq_nonneg x4, mul_nonneg h0 h1, mul_nonneg h0 h3, mul_nonneg h0 h4, mul_nonneg h1 h3, mul_nonneg h1 h4, mul_nonneg h3 h4⟩
  constructor
  · linarith
  · constructor
    · intro heq
      have hx0 : x0 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      have hx1 : x1 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      have hx3 : x3 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      have hx4 : x4 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      exact ⟨hx0, hx1, by linarith, hx3, hx4⟩
    · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩
      rfl

theorem U5_group3_homog_id (x0 x1 x2 x3 x4 : ℝ) (hsum : x0 + x1 + x2 + x3 + x4 = 1) :
    VU5 (15/56) (1/41) (10/41) (25/82) 0 (35/82) 0 0 0 1 0 -
    VU5 (15/56) (1/41) (10/41) (25/82) 0 (35/82) x0 x1 x2 x3 x4 =
      (160/7) * x3 * x0 +
      (55/28) * x3 * x1 +
      (27/56) * x3 * x2 +
      (29/56) * x3 * x4 +
      (40/7) * x0^2 +
      (25/28) * x1^2 +
      (3/14) * x2^2 +
      (1/4) * x4^2 +
      (65/4) * x0 * x1 +
      (1067/56) * x0 * x2 +
      (1549/56) * x0 * x4 +
      (11/8) * x1 * x2 +
      (199/56) * x1 * x4 +
      (43/28) * x2 * x4 := by
  have hx3 : x3 = 1 - x0 - x1 - x2 - x4 := by linarith
  subst hx3
  unfold VU5
  ring

theorem U5_group3_strict_global_max_simplex (x0 x1 x2 x3 x4 : ℝ)
    (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) (h4 : 0 ≤ x4) (hsum : x0 + x1 + x2 + x3 + x4 = 1) :
    VU5 (15/56) (1/41) (10/41) (25/82) 0 (35/82) x0 x1 x2 x3 x4 ≤
      VU5 (15/56) (1/41) (10/41) (25/82) 0 (35/82) 0 0 0 1 0 ∧
    (VU5 (15/56) (1/41) (10/41) (25/82) 0 (35/82) x0 x1 x2 x3 x4 =
      VU5 (15/56) (1/41) (10/41) (25/82) 0 (35/82) 0 0 0 1 0 ↔
      x0 = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 1 ∧ x4 = 0) := by
  have hid := U5_group3_homog_id x0 x1 x2 x3 x4 hsum
  have hnn : 0 ≤ x3 * x0 ∧ 0 ≤ x3 * x1 ∧ 0 ≤ x3 * x2 ∧ 0 ≤ x3 * x4 ∧ 0 ≤ x0^2 ∧ 0 ≤ x1^2 ∧ 0 ≤ x2^2 ∧ 0 ≤ x4^2 ∧ 0 ≤ x0 * x1 ∧ 0 ≤ x0 * x2 ∧ 0 ≤ x0 * x4 ∧ 0 ≤ x1 * x2 ∧ 0 ≤ x1 * x4 ∧ 0 ≤ x2 * x4 :=
    ⟨mul_nonneg h3 h0, mul_nonneg h3 h1, mul_nonneg h3 h2, mul_nonneg h3 h4, sq_nonneg x0, sq_nonneg x1, sq_nonneg x2, sq_nonneg x4, mul_nonneg h0 h1, mul_nonneg h0 h2, mul_nonneg h0 h4, mul_nonneg h1 h2, mul_nonneg h1 h4, mul_nonneg h2 h4⟩
  constructor
  · linarith
  · constructor
    · intro heq
      have hx0 : x0 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      have hx1 : x1 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      have hx2 : x2 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      have hx4 : x4 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      exact ⟨hx0, hx1, hx2, by linarith, hx4⟩
    · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩
      rfl

theorem U5_group4_homog_id (x0 x1 x2 x3 x4 : ℝ) (hsum : x0 + x1 + x2 + x3 + x4 = 1) :
    VU5 (5/16) (2/77) (20/77) (25/77) (30/77) 0 0 0 0 0 1 -
    VU5 (5/16) (2/77) (20/77) (25/77) (30/77) 0 x0 x1 x2 x3 x4 =
      (3807/112) * x4 * x0 +
      (597/112) * x4 * x1 +
      (143/56) * x4 * x2 +
      (87/112) * x4 * x3 +
      (243/28) * x0^2 +
      (141/56) * x1^2 +
      (73/56) * x2^2 +
      (13/28) * x3^2 +
      (1257/56) * x0 * x1 +
      (2833/112) * x0 * x2 +
      (204/7) * x0 * x3 +
      (463/112) * x1 * x2 +
      (237/56) * x1 * x3 +
      (233/112) * x2 * x3 := by
  have hx4 : x4 = 1 - x0 - x1 - x2 - x3 := by linarith
  subst hx4
  unfold VU5
  ring

theorem U5_group4_strict_global_max_simplex (x0 x1 x2 x3 x4 : ℝ)
    (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) (h4 : 0 ≤ x4) (hsum : x0 + x1 + x2 + x3 + x4 = 1) :
    VU5 (5/16) (2/77) (20/77) (25/77) (30/77) 0 x0 x1 x2 x3 x4 ≤
      VU5 (5/16) (2/77) (20/77) (25/77) (30/77) 0 0 0 0 0 1 ∧
    (VU5 (5/16) (2/77) (20/77) (25/77) (30/77) 0 x0 x1 x2 x3 x4 =
      VU5 (5/16) (2/77) (20/77) (25/77) (30/77) 0 0 0 0 0 1 ↔
      x0 = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 1) := by
  have hid := U5_group4_homog_id x0 x1 x2 x3 x4 hsum
  have hnn : 0 ≤ x4 * x0 ∧ 0 ≤ x4 * x1 ∧ 0 ≤ x4 * x2 ∧ 0 ≤ x4 * x3 ∧ 0 ≤ x0^2 ∧ 0 ≤ x1^2 ∧ 0 ≤ x2^2 ∧ 0 ≤ x3^2 ∧ 0 ≤ x0 * x1 ∧ 0 ≤ x0 * x2 ∧ 0 ≤ x0 * x3 ∧ 0 ≤ x1 * x2 ∧ 0 ≤ x1 * x3 ∧ 0 ≤ x2 * x3 :=
    ⟨mul_nonneg h4 h0, mul_nonneg h4 h1, mul_nonneg h4 h2, mul_nonneg h4 h3, sq_nonneg x0, sq_nonneg x1, sq_nonneg x2, sq_nonneg x3, mul_nonneg h0 h1, mul_nonneg h0 h2, mul_nonneg h0 h3, mul_nonneg h1 h2, mul_nonneg h1 h3, mul_nonneg h2 h3⟩
  constructor
  · linarith
  · constructor
    · intro heq
      have hx0 : x0 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      have hx1 : x1 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      have hx2 : x2 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      have hx3 : x3 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      exact ⟨hx0, hx1, hx2, hx3, by linarith⟩
    · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩
      rfl

/-! ## Section 8: Round 3 pure-integer 5×5 bilinear PD breaking gap > 1/2 (`U5big`, gap = 63835868/101784663 ≈ 0.6272) -/

def U5big (i j : Fin 5) : Int :=
  match i, j with
  | 0, 0 => 14400 | 0, 1 => 100800 | 0, 2 => 100920 | 0, 3 => 101040 | 0, 4 => 101160
  | 1, 0 => -522000 | 1, 1 => 82800 | 1, 2 => 83640 | 1, 3 => 84480 | 1, 4 => 85320
  | 2, 0 => -522923 | 2, 1 => 82597 | 2, 2 => 83438 | 2, 3 => 84279 | 2, 4 => 85120
  | 3, 0 => -523851 | 3, 1 => 82389 | 3, 2 => 83231 | 3, 3 => 84073 | 3, 4 => 84915
  | 4, 0 => -524785 | 4, 1 => 82175 | 4, 2 => 83018 | 4, 3 => 83861 | 4, 4 => 84704

theorem U5big_strict_dominance :
    ∀ j : Fin 5, U5big 0 j > U5big 1 j ∧ U5big 1 j > U5big 2 j ∧ U5big 2 j > U5big 3 j ∧ U5big 3 j > U5big 4 j := by
  decide

theorem U5big_mutual_increasing : U5big 0 0 < U5big 1 1 ∧ U5big 1 1 < U5big 2 2 ∧ U5big 2 2 < U5big 3 3 ∧ U5big 3 3 < U5big 4 4 := by
  decide

def minorU5big (a b c d : Fin 5) : Int :=
  U5big b d - U5big b c - U5big a d + U5big a c

theorem U5big_strictly_supermodular :
    minorU5big 0 1 0 1 = 518400 ∧ minorU5big 0 1 1 2 = 720 ∧ minorU5big 0 1 2 3 = 720 ∧ minorU5big 0 1 3 4 = 720 ∧
    minorU5big 1 2 0 1 = 720 ∧ minorU5big 1 2 1 2 = 1 ∧ minorU5big 1 2 2 3 = 1 ∧ minorU5big 1 2 3 4 = 1 ∧
    minorU5big 2 3 0 1 = 720 ∧ minorU5big 2 3 1 2 = 1 ∧ minorU5big 2 3 2 3 = 1 ∧ minorU5big 2 3 3 4 = 1 ∧
    minorU5big 3 4 0 1 = 720 ∧ minorU5big 3 4 1 2 = 1 ∧ minorU5big 3 4 2 3 = 1 ∧ minorU5big 3 4 3 4 = 1 := by
  decide

theorem U5big_stepping_stone_beats_2action_threshold :
    (U5big 0 4 > U5big 4 4 ∧ U5big 4 4 > U5big 0 0 ∧ U5big 0 0 > U5big 4 0) ∧
    (((U5big 0 0 - U5big 4 0 : Int) : ℝ) / ((U5big 4 4 - U5big 4 0 : Int) : ℝ) = 539185/609489) ∧
    ((43/167 : ℝ) < 539185/609489) ∧
    ((539185/609489 : ℝ) - 43/167 = 63835868/101784663) ∧
    ((1/167 : ℝ) * 0 + (40/167 : ℝ) * (40/167) + (41/167 : ℝ) * (41/167) + (42/167 : ℝ) * (42/167) + (43/167 : ℝ) * (43/167) = 6894/27889) ∧
    ((6894/27889 : ℝ) < 539185/609489) := by
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [U5big]

noncomputable def VU5big (c s0 s1 s2 s3 s4 x0 x1 x2 x3 x4 : ℝ) : ℝ :=
  let r0 := (14400 : ℝ) * x0 + 100800 * x1 + 100920 * x2 + 101040 * x3 + 101160 * x4
  let r1 := (-522000 : ℝ) * x0 + 82800 * x1 + 83640 * x2 + 84480 * x3 + 85320 * x4
  let r2 := (-522923 : ℝ) * x0 + 82597 * x1 + 83438 * x2 + 84279 * x3 + 85120 * x4
  let r3 := (-523851 : ℝ) * x0 + 82389 * x1 + 83231 * x2 + 84073 * x3 + 84915 * x4
  let r4 := (-524785 : ℝ) * x0 + 82175 * x1 + 83018 * x2 + 83861 * x3 + 84704 * x4
  let sr0 := (14400 : ℝ) * s0 + 100800 * s1 + 100920 * s2 + 101040 * s3 + 101160 * s4
  let sr1 := (-522000 : ℝ) * s0 + 82800 * s1 + 83640 * s2 + 84480 * s3 + 85320 * s4
  let sr2 := (-522923 : ℝ) * s0 + 82597 * s1 + 83438 * s2 + 84279 * s3 + 85120 * s4
  let sr3 := (-523851 : ℝ) * s0 + 82389 * s1 + 83231 * s2 + 84073 * s3 + 84915 * s4
  let sr4 := (-524785 : ℝ) * s0 + 82175 * s1 + 83018 * s2 + 83861 * s3 + 84704 * s4
  c * (x0 * r0 + x1 * r1 + x2 * r2 + x3 * r3 + x4 * r4) + (1 - c) * (x0 * sr0 + x1 * sr1 + x2 * sr2 + x3 * sr3 + x4 * sr4)

theorem U5big_data_consistency_real :
    (((0 : ℝ) * 1 + (1 - 0) * (1/167) = (1/167)) ∧
     ((0 : ℝ) * 0 + (1 - 0) * (40/167) = (40/167)) ∧
     ((0 : ℝ) * 0 + (1 - 0) * (41/167) = (41/167)) ∧
     ((0 : ℝ) * 0 + (1 - 0) * (42/167) = (42/167)) ∧
     ((0 : ℝ) * 0 + (1 - 0) * (43/167) = (43/167))) ∧
    (((40/167 : ℝ) * 0 + (1 - (40/167)) * (1/127) = (1/167)) ∧
     ((40/167 : ℝ) * 1 + (1 - (40/167)) * 0 = (40/167)) ∧
     ((40/167 : ℝ) * 0 + (1 - (40/167)) * (41/127) = (41/167)) ∧
     ((40/167 : ℝ) * 0 + (1 - (40/167)) * (42/127) = (42/167)) ∧
     ((40/167 : ℝ) * 0 + (1 - (40/167)) * (43/127) = (43/167))) ∧
    (((41/167 : ℝ) * 0 + (1 - (41/167)) * (1/126) = (1/167)) ∧
     ((41/167 : ℝ) * 0 + (1 - (41/167)) * (20/63) = (40/167)) ∧
     ((41/167 : ℝ) * 1 + (1 - (41/167)) * 0 = (41/167)) ∧
     ((41/167 : ℝ) * 0 + (1 - (41/167)) * (1/3) = (42/167)) ∧
     ((41/167 : ℝ) * 0 + (1 - (41/167)) * (43/126) = (43/167))) ∧
    (((42/167 : ℝ) * 0 + (1 - (42/167)) * (1/125) = (1/167)) ∧
     ((42/167 : ℝ) * 0 + (1 - (42/167)) * (8/25) = (40/167)) ∧
     ((42/167 : ℝ) * 0 + (1 - (42/167)) * (41/125) = (41/167)) ∧
     ((42/167 : ℝ) * 1 + (1 - (42/167)) * 0 = (42/167)) ∧
     ((42/167 : ℝ) * 0 + (1 - (42/167)) * (43/125) = (43/167))) ∧
    (((43/167 : ℝ) * 0 + (1 - (43/167)) * (1/124) = (1/167)) ∧
     ((43/167 : ℝ) * 0 + (1 - (43/167)) * (10/31) = (40/167)) ∧
     ((43/167 : ℝ) * 0 + (1 - (43/167)) * (41/124) = (41/167)) ∧
     ((43/167 : ℝ) * 0 + (1 - (43/167)) * (21/62) = (42/167)) ∧
     ((43/167 : ℝ) * 1 + (1 - (43/167)) * 0 = (43/167))) := by
  norm_num

theorem U5big_group0_homog_id (x0 x1 x2 x3 x4 : ℝ) (hsum : x0 + x1 + x2 + x3 + x4 = 1) :
    VU5big 0 (1/167) (40/167) (41/167) (42/167) (43/167) 1 0 0 0 0 -
    VU5big 0 (1/167) (40/167) (41/167) (42/167) (43/167) x0 x1 x2 x3 x4 =
      (3341520/167) * x0 * x1 +
      (3375887/167) * x0 * x2 +
      (3411089/167) * x0 * x3 +
      (3447293/167) * x0 * x4 +
      (3341520/167) * x1^2 +
      (3375887/167) * x2^2 +
      (3411089/167) * x3^2 +
      (3447293/167) * x4^2 +
      (6717407/167) * x1 * x2 +
      (6752609/167) * x1 * x3 +
      (6788813/167) * x1 * x4 +
      (6786976/167) * x2 * x3 +
      (6823180/167) * x2 * x4 +
      (6858382/167) * x3 * x4 := by
  have hx0 : x0 = 1 - x1 - x2 - x3 - x4 := by linarith
  subst hx0
  unfold VU5big
  ring

theorem U5big_group0_strict_global_max_simplex (x0 x1 x2 x3 x4 : ℝ)
    (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) (h4 : 0 ≤ x4) (hsum : x0 + x1 + x2 + x3 + x4 = 1) :
    VU5big 0 (1/167) (40/167) (41/167) (42/167) (43/167) x0 x1 x2 x3 x4 ≤
      VU5big 0 (1/167) (40/167) (41/167) (42/167) (43/167) 1 0 0 0 0 ∧
    (VU5big 0 (1/167) (40/167) (41/167) (42/167) (43/167) x0 x1 x2 x3 x4 =
      VU5big 0 (1/167) (40/167) (41/167) (42/167) (43/167) 1 0 0 0 0 ↔
      x0 = 1 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 0) := by
  have hid := U5big_group0_homog_id x0 x1 x2 x3 x4 hsum
  have hnn : 0 ≤ x0 * x1 ∧ 0 ≤ x0 * x2 ∧ 0 ≤ x0 * x3 ∧ 0 ≤ x0 * x4 ∧ 0 ≤ x1^2 ∧ 0 ≤ x2^2 ∧ 0 ≤ x3^2 ∧ 0 ≤ x4^2 ∧ 0 ≤ x1 * x2 ∧ 0 ≤ x1 * x3 ∧ 0 ≤ x1 * x4 ∧ 0 ≤ x2 * x3 ∧ 0 ≤ x2 * x4 ∧ 0 ≤ x3 * x4 :=
    ⟨mul_nonneg h0 h1, mul_nonneg h0 h2, mul_nonneg h0 h3, mul_nonneg h0 h4, sq_nonneg x1, sq_nonneg x2, sq_nonneg x3, sq_nonneg x4, mul_nonneg h1 h2, mul_nonneg h1 h3, mul_nonneg h1 h4, mul_nonneg h2 h3, mul_nonneg h2 h4, mul_nonneg h3 h4⟩
  constructor
  · linarith
  · constructor
    · intro heq
      have hx1 : x1 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      have hx2 : x2 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      have hx3 : x3 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      have hx4 : x4 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      exact ⟨by linarith, hx1, hx2, hx3, hx4⟩
    · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩
      rfl

theorem U5big_group1_homog_id (x0 x1 x2 x3 x4 : ℝ) (hsum : x0 + x1 + x2 + x3 + x4 = 1) :
    VU5big (40/167) (1/127) 0 (41/127) (42/127) (43/127) 0 1 0 0 0 -
    VU5big (40/167) (1/127) 0 (41/127) (42/127) (43/127) x0 x1 x2 x3 x4 =
      (20850480/167) * x1 * x0 +
      (767/167) * x1 * x2 +
      (2369/167) * x1 * x3 +
      (4973/167) * x1 * x4 +
      (114480/167) * x0^2 +
      (727/167) * x2^2 +
      (2209/167) * x3^2 +
      (4613/167) * x4^2 +
      (20908847/167) * x0 * x2 +
      (20968049/167) * x0 * x3 +
      (21028253/167) * x0 * x4 +
      (2976/167) * x2 * x3 +
      (5500/167) * x2 * x4 +
      (6862/167) * x3 * x4 := by
  have hx1 : x1 = 1 - x0 - x2 - x3 - x4 := by linarith
  subst hx1
  unfold VU5big
  ring

theorem U5big_group1_strict_global_max_simplex (x0 x1 x2 x3 x4 : ℝ)
    (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) (h4 : 0 ≤ x4) (hsum : x0 + x1 + x2 + x3 + x4 = 1) :
    VU5big (40/167) (1/127) 0 (41/127) (42/127) (43/127) x0 x1 x2 x3 x4 ≤
      VU5big (40/167) (1/127) 0 (41/127) (42/127) (43/127) 0 1 0 0 0 ∧
    (VU5big (40/167) (1/127) 0 (41/127) (42/127) (43/127) x0 x1 x2 x3 x4 =
      VU5big (40/167) (1/127) 0 (41/127) (42/127) (43/127) 0 1 0 0 0 ↔
      x0 = 0 ∧ x1 = 1 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 0) := by
  have hid := U5big_group1_homog_id x0 x1 x2 x3 x4 hsum
  have hnn : 0 ≤ x1 * x0 ∧ 0 ≤ x1 * x2 ∧ 0 ≤ x1 * x3 ∧ 0 ≤ x1 * x4 ∧ 0 ≤ x0^2 ∧ 0 ≤ x2^2 ∧ 0 ≤ x3^2 ∧ 0 ≤ x4^2 ∧ 0 ≤ x0 * x2 ∧ 0 ≤ x0 * x3 ∧ 0 ≤ x0 * x4 ∧ 0 ≤ x2 * x3 ∧ 0 ≤ x2 * x4 ∧ 0 ≤ x3 * x4 :=
    ⟨mul_nonneg h1 h0, mul_nonneg h1 h2, mul_nonneg h1 h3, mul_nonneg h1 h4, sq_nonneg x0, sq_nonneg x2, sq_nonneg x3, sq_nonneg x4, mul_nonneg h0 h2, mul_nonneg h0 h3, mul_nonneg h0 h4, mul_nonneg h2 h3, mul_nonneg h2 h4, mul_nonneg h3 h4⟩
  constructor
  · linarith
  · constructor
    · intro heq
      have hx0 : x0 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      have hx2 : x2 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      have hx3 : x3 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      have hx4 : x4 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      exact ⟨hx0, by linarith, hx2, hx3, hx4⟩
    · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩
      rfl

theorem U5big_group2_homog_id (x0 x1 x2 x3 x4 : ℝ) (hsum : x0 + x1 + x2 + x3 + x4 = 1) :
    VU5big (41/167) (1/126) (20/63) 0 (1/3) (43/126) 0 0 1 0 0 -
    VU5big (41/167) (1/126) (20/63) 0 (1/3) (43/126) x0 x1 x2 x3 x4 =
      (21484914/167) * x2 * x0 +
      (114/167) * x2 * x1 +
      (721/167) * x2 * x3 +
      (2444/167) * x2 * x4 +
      (171433/167) * x0^2 +
      (73/167) * x1^2 +
      (680/167) * x3^2 +
      (2280/167) * x4^2 +
      (21425906/167) * x0 * x1 +
      (21544757/167) * x0 * x3 +
      (21605602/167) * x0 * x4 +
      (917/167) * x1 * x3 +
      (2722/167) * x1 * x4 +
      (3001/167) * x3 * x4 := by
  have hx2 : x2 = 1 - x0 - x1 - x3 - x4 := by linarith
  subst hx2
  unfold VU5big
  ring

theorem U5big_group2_strict_global_max_simplex (x0 x1 x2 x3 x4 : ℝ)
    (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) (h4 : 0 ≤ x4) (hsum : x0 + x1 + x2 + x3 + x4 = 1) :
    VU5big (41/167) (1/126) (20/63) 0 (1/3) (43/126) x0 x1 x2 x3 x4 ≤
      VU5big (41/167) (1/126) (20/63) 0 (1/3) (43/126) 0 0 1 0 0 ∧
    (VU5big (41/167) (1/126) (20/63) 0 (1/3) (43/126) x0 x1 x2 x3 x4 =
      VU5big (41/167) (1/126) (20/63) 0 (1/3) (43/126) 0 0 1 0 0 ↔
      x0 = 0 ∧ x1 = 0 ∧ x2 = 1 ∧ x3 = 0 ∧ x4 = 0) := by
  have hid := U5big_group2_homog_id x0 x1 x2 x3 x4 hsum
  have hnn : 0 ≤ x2 * x0 ∧ 0 ≤ x2 * x1 ∧ 0 ≤ x2 * x3 ∧ 0 ≤ x2 * x4 ∧ 0 ≤ x0^2 ∧ 0 ≤ x1^2 ∧ 0 ≤ x3^2 ∧ 0 ≤ x4^2 ∧ 0 ≤ x0 * x1 ∧ 0 ≤ x0 * x3 ∧ 0 ≤ x0 * x4 ∧ 0 ≤ x1 * x3 ∧ 0 ≤ x1 * x4 ∧ 0 ≤ x3 * x4 :=
    ⟨mul_nonneg h2 h0, mul_nonneg h2 h1, mul_nonneg h2 h3, mul_nonneg h2 h4, sq_nonneg x0, sq_nonneg x1, sq_nonneg x3, sq_nonneg x4, mul_nonneg h0 h1, mul_nonneg h0 h3, mul_nonneg h0 h4, mul_nonneg h1 h3, mul_nonneg h1 h4, mul_nonneg h3 h4⟩
  constructor
  · linarith
  · constructor
    · intro heq
      have hx0 : x0 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      have hx1 : x1 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      have hx3 : x3 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      have hx4 : x4 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      exact ⟨hx0, hx1, by linarith, hx3, hx4⟩
    · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩
      rfl

theorem U5big_group3_homog_id (x0 x1 x2 x3 x4 : ℝ) (hsum : x0 + x1 + x2 + x3 + x4 = 1) :
    VU5big (42/167) (1/125) (8/25) (41/125) 0 (43/125) 0 0 0 1 0 -
    VU5big (42/167) (1/125) (8/25) (41/125) 0 (43/125) x0 x1 x2 x3 x4 =
      (22121719/167) * x3 * x0 +
      (1159/167) * x3 * x1 +
      (162/167) * x3 * x2 +
      (840/167) * x3 * x4 +
      (227791/167) * x0^2 +
      (991/167) * x1^2 +
      (120/167) * x2^2 +
      (798/167) * x4^2 +
      131746 * x0 * x1 +
      (22061233/167) * x0 * x2 +
      (22183207/167) * x0 * x4 +
      (1153/167) * x1 * x2 +
      (2167/167) * x1 * x4 +
      (1086/167) * x2 * x4 := by
  have hx3 : x3 = 1 - x0 - x1 - x2 - x4 := by linarith
  subst hx3
  unfold VU5big
  ring

theorem U5big_group3_strict_global_max_simplex (x0 x1 x2 x3 x4 : ℝ)
    (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) (h4 : 0 ≤ x4) (hsum : x0 + x1 + x2 + x3 + x4 = 1) :
    VU5big (42/167) (1/125) (8/25) (41/125) 0 (43/125) x0 x1 x2 x3 x4 ≤
      VU5big (42/167) (1/125) (8/25) (41/125) 0 (43/125) 0 0 0 1 0 ∧
    (VU5big (42/167) (1/125) (8/25) (41/125) 0 (43/125) x0 x1 x2 x3 x4 =
      VU5big (42/167) (1/125) (8/25) (41/125) 0 (43/125) 0 0 0 1 0 ↔
      x0 = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 1 ∧ x4 = 0) := by
  have hid := U5big_group3_homog_id x0 x1 x2 x3 x4 hsum
  have hnn : 0 ≤ x3 * x0 ∧ 0 ≤ x3 * x1 ∧ 0 ≤ x3 * x2 ∧ 0 ≤ x3 * x4 ∧ 0 ≤ x0^2 ∧ 0 ≤ x1^2 ∧ 0 ≤ x2^2 ∧ 0 ≤ x4^2 ∧ 0 ≤ x0 * x1 ∧ 0 ≤ x0 * x2 ∧ 0 ≤ x0 * x4 ∧ 0 ≤ x1 * x2 ∧ 0 ≤ x1 * x4 ∧ 0 ≤ x2 * x4 :=
    ⟨mul_nonneg h3 h0, mul_nonneg h3 h1, mul_nonneg h3 h2, mul_nonneg h3 h4, sq_nonneg x0, sq_nonneg x1, sq_nonneg x2, sq_nonneg x4, mul_nonneg h0 h1, mul_nonneg h0 h2, mul_nonneg h0 h4, mul_nonneg h1 h2, mul_nonneg h1 h4, mul_nonneg h2 h4⟩
  constructor
  · linarith
  · constructor
    · intro heq
      have hx0 : x0 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      have hx1 : x1 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      have hx2 : x2 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      have hx4 : x4 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      exact ⟨hx0, hx1, hx2, by linarith, hx4⟩
    · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩
      rfl

theorem U5big_group4_homog_id (x0 x1 x2 x3 x4 : ℝ) (hsum : x0 + x1 + x2 + x3 + x4 = 1) :
    VU5big (43/167) (1/124) (10/31) (41/124) (21/62) 0 0 0 0 0 1 -
    VU5big (43/167) (1/124) (10/31) (41/124) (21/62) 0 x0 x1 x2 x3 x4 =
      (22760734/167) * x4 * x0 +
      (2974/167) * x4 * x1 +
      (1092/167) * x4 * x2 +
      (45/167) * x4 * x3 +
      (283387/167) * x0^2 +
      (2587/167) * x1^2 +
      (920/167) * x2^2 +
      (2/167) * x3^2 +
      (22577174/167) * x0 * x1 +
      (22637470/167) * x0 * x2 +
      (22698601/167) * x0 * x3 +
      (3550/167) * x1 * x2 +
      (2761/167) * x1 * x3 +
      (965/167) * x2 * x3 := by
  have hx4 : x4 = 1 - x0 - x1 - x2 - x3 := by linarith
  subst hx4
  unfold VU5big
  ring

theorem U5big_group4_strict_global_max_simplex (x0 x1 x2 x3 x4 : ℝ)
    (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) (h4 : 0 ≤ x4) (hsum : x0 + x1 + x2 + x3 + x4 = 1) :
    VU5big (43/167) (1/124) (10/31) (41/124) (21/62) 0 x0 x1 x2 x3 x4 ≤
      VU5big (43/167) (1/124) (10/31) (41/124) (21/62) 0 0 0 0 0 1 ∧
    (VU5big (43/167) (1/124) (10/31) (41/124) (21/62) 0 x0 x1 x2 x3 x4 =
      VU5big (43/167) (1/124) (10/31) (41/124) (21/62) 0 0 0 0 0 1 ↔
      x0 = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 1) := by
  have hid := U5big_group4_homog_id x0 x1 x2 x3 x4 hsum
  have hnn : 0 ≤ x4 * x0 ∧ 0 ≤ x4 * x1 ∧ 0 ≤ x4 * x2 ∧ 0 ≤ x4 * x3 ∧ 0 ≤ x0^2 ∧ 0 ≤ x1^2 ∧ 0 ≤ x2^2 ∧ 0 ≤ x3^2 ∧ 0 ≤ x0 * x1 ∧ 0 ≤ x0 * x2 ∧ 0 ≤ x0 * x3 ∧ 0 ≤ x1 * x2 ∧ 0 ≤ x1 * x3 ∧ 0 ≤ x2 * x3 :=
    ⟨mul_nonneg h4 h0, mul_nonneg h4 h1, mul_nonneg h4 h2, mul_nonneg h4 h3, sq_nonneg x0, sq_nonneg x1, sq_nonneg x2, sq_nonneg x3, mul_nonneg h0 h1, mul_nonneg h0 h2, mul_nonneg h0 h3, mul_nonneg h1 h2, mul_nonneg h1 h3, mul_nonneg h2 h3⟩
  constructor
  · linarith
  · constructor
    · intro heq
      have hx0 : x0 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      have hx1 : x1 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      have hx2 : x2 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      have hx3 : x3 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      exact ⟨hx0, hx1, hx2, hx3, by linarith⟩
    · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩
      rfl

/-! ## Section 9: Round 3 pure-integer 6×6 bilinear PD breaking gap > 2/3 (`U6big`, gap = 234976/350471 ≈ 0.6705) -/

def U6big (i j : Fin 6) : Int :=
  match i, j with
  | 0, 0 => 10000 | 0, 1 => 70000 | 0, 2 => 70100 | 0, 3 => 70200 | 0, 4 => 70300 | 0, 5 => 70400
  | 1, 0 => -360800 | 1, 1 => 59200 | 1, 2 => 59900 | 1, 3 => 60600 | 1, 4 => 61300 | 1, 5 => 62000
  | 2, 0 => -361535 | 2, 1 => 59065 | 2, 2 => 59766 | 2, 3 => 60467 | 2, 4 => 61168 | 2, 5 => 61869
  | 3, 0 => -362273 | 3, 1 => 58927 | 3, 2 => 59629 | 3, 3 => 60331 | 3, 4 => 61033 | 3, 5 => 61735
  | 4, 0 => -363015 | 4, 1 => 58785 | 4, 2 => 59488 | 4, 3 => 60191 | 4, 4 => 60894 | 4, 5 => 61597
  | 5, 0 => -363760 | 5, 1 => 58640 | 5, 2 => 59344 | 5, 3 => 60048 | 5, 4 => 60752 | 5, 5 => 61456

theorem U6big_strict_dominance :
    ∀ j : Fin 6, U6big 0 j > U6big 1 j ∧ U6big 1 j > U6big 2 j ∧ U6big 2 j > U6big 3 j ∧ U6big 3 j > U6big 4 j ∧ U6big 4 j > U6big 5 j := by
  decide

theorem U6big_mutual_increasing : U6big 0 0 < U6big 1 1 ∧ U6big 1 1 < U6big 2 2 ∧ U6big 2 2 < U6big 3 3 ∧ U6big 3 3 < U6big 4 4 ∧ U6big 4 4 < U6big 5 5 := by
  decide

def minorU6big (a b c d : Fin 6) : Int :=
  U6big b d - U6big b c - U6big a d + U6big a c

theorem U6big_strictly_supermodular :
    minorU6big 0 1 0 1 = 360000 ∧ minorU6big 0 1 1 2 = 600 ∧ minorU6big 0 1 2 3 = 600 ∧ minorU6big 0 1 3 4 = 600 ∧ minorU6big 0 1 4 5 = 600 ∧
    minorU6big 1 2 0 1 = 600 ∧ minorU6big 1 2 1 2 = 1 ∧ minorU6big 1 2 2 3 = 1 ∧ minorU6big 1 2 3 4 = 1 ∧ minorU6big 1 2 4 5 = 1 ∧
    minorU6big 2 3 0 1 = 600 ∧ minorU6big 2 3 1 2 = 1 ∧ minorU6big 2 3 2 3 = 1 ∧ minorU6big 2 3 3 4 = 1 ∧ minorU6big 2 3 4 5 = 1 ∧
    minorU6big 3 4 0 1 = 600 ∧ minorU6big 3 4 1 2 = 1 ∧ minorU6big 3 4 2 3 = 1 ∧ minorU6big 3 4 3 4 = 1 ∧ minorU6big 3 4 4 5 = 1 ∧
    minorU6big 4 5 0 1 = 600 ∧ minorU6big 4 5 1 2 = 1 ∧ minorU6big 4 5 2 3 = 1 ∧ minorU6big 4 5 3 4 = 1 ∧ minorU6big 4 5 4 5 = 1 := by
  decide

theorem U6big_stepping_stone_beats_2action_threshold :
    (U6big 0 5 > U6big 5 5 ∧ U6big 5 5 > U6big 0 0 ∧ U6big 0 0 > U6big 5 0) ∧
    (((U6big 0 0 - U6big 5 0 : Int) : ℝ) / ((U6big 5 5 - U6big 5 0 : Int) : ℝ) = 1460/1661) ∧
    ((44/211 : ℝ) < 1460/1661) ∧
    ((1460/1661 : ℝ) - 44/211 = 234976/350471) ∧
    ((1/211 : ℝ) * 0 + (40/211 : ℝ) * (40/211) + (41/211 : ℝ) * (41/211) + (42/211 : ℝ) * (42/211) + (43/211 : ℝ) * (43/211) + (44/211 : ℝ) * (44/211) = 8830/44521) ∧
    ((8830/44521 : ℝ) < 1460/1661) := by
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [U6big]

noncomputable def VU6big (c s0 s1 s2 s3 s4 s5 x0 x1 x2 x3 x4 x5 : ℝ) : ℝ :=
  let r0 := (10000 : ℝ) * x0 + 70000 * x1 + 70100 * x2 + 70200 * x3 + 70300 * x4 + 70400 * x5
  let r1 := (-360800 : ℝ) * x0 + 59200 * x1 + 59900 * x2 + 60600 * x3 + 61300 * x4 + 62000 * x5
  let r2 := (-361535 : ℝ) * x0 + 59065 * x1 + 59766 * x2 + 60467 * x3 + 61168 * x4 + 61869 * x5
  let r3 := (-362273 : ℝ) * x0 + 58927 * x1 + 59629 * x2 + 60331 * x3 + 61033 * x4 + 61735 * x5
  let r4 := (-363015 : ℝ) * x0 + 58785 * x1 + 59488 * x2 + 60191 * x3 + 60894 * x4 + 61597 * x5
  let r5 := (-363760 : ℝ) * x0 + 58640 * x1 + 59344 * x2 + 60048 * x3 + 60752 * x4 + 61456 * x5
  let sr0 := (10000 : ℝ) * s0 + 70000 * s1 + 70100 * s2 + 70200 * s3 + 70300 * s4 + 70400 * s5
  let sr1 := (-360800 : ℝ) * s0 + 59200 * s1 + 59900 * s2 + 60600 * s3 + 61300 * s4 + 62000 * s5
  let sr2 := (-361535 : ℝ) * s0 + 59065 * s1 + 59766 * s2 + 60467 * s3 + 61168 * s4 + 61869 * s5
  let sr3 := (-362273 : ℝ) * s0 + 58927 * s1 + 59629 * s2 + 60331 * s3 + 61033 * s4 + 61735 * s5
  let sr4 := (-363015 : ℝ) * s0 + 58785 * s1 + 59488 * s2 + 60191 * s3 + 60894 * s4 + 61597 * s5
  let sr5 := (-363760 : ℝ) * s0 + 58640 * s1 + 59344 * s2 + 60048 * s3 + 60752 * s4 + 61456 * s5
  c * (x0 * r0 + x1 * r1 + x2 * r2 + x3 * r3 + x4 * r4 + x5 * r5) + (1 - c) * (x0 * sr0 + x1 * sr1 + x2 * sr2 + x3 * sr3 + x4 * sr4 + x5 * sr5)

theorem U6big_data_consistency_real :
    (((0 : ℝ) * 1 + (1 - 0) * (1/211) = (1/211)) ∧
     ((0 : ℝ) * 0 + (1 - 0) * (40/211) = (40/211)) ∧
     ((0 : ℝ) * 0 + (1 - 0) * (41/211) = (41/211)) ∧
     ((0 : ℝ) * 0 + (1 - 0) * (42/211) = (42/211)) ∧
     ((0 : ℝ) * 0 + (1 - 0) * (43/211) = (43/211)) ∧
     ((0 : ℝ) * 0 + (1 - 0) * (44/211) = (44/211))) ∧
    (((40/211 : ℝ) * 0 + (1 - (40/211)) * (1/171) = (1/211)) ∧
     ((40/211 : ℝ) * 1 + (1 - (40/211)) * 0 = (40/211)) ∧
     ((40/211 : ℝ) * 0 + (1 - (40/211)) * (41/171) = (41/211)) ∧
     ((40/211 : ℝ) * 0 + (1 - (40/211)) * (14/57) = (42/211)) ∧
     ((40/211 : ℝ) * 0 + (1 - (40/211)) * (43/171) = (43/211)) ∧
     ((40/211 : ℝ) * 0 + (1 - (40/211)) * (44/171) = (44/211))) ∧
    (((41/211 : ℝ) * 0 + (1 - (41/211)) * (1/170) = (1/211)) ∧
     ((41/211 : ℝ) * 0 + (1 - (41/211)) * (4/17) = (40/211)) ∧
     ((41/211 : ℝ) * 1 + (1 - (41/211)) * 0 = (41/211)) ∧
     ((41/211 : ℝ) * 0 + (1 - (41/211)) * (21/85) = (42/211)) ∧
     ((41/211 : ℝ) * 0 + (1 - (41/211)) * (43/170) = (43/211)) ∧
     ((41/211 : ℝ) * 0 + (1 - (41/211)) * (22/85) = (44/211))) ∧
    (((42/211 : ℝ) * 0 + (1 - (42/211)) * (1/169) = (1/211)) ∧
     ((42/211 : ℝ) * 0 + (1 - (42/211)) * (40/169) = (40/211)) ∧
     ((42/211 : ℝ) * 0 + (1 - (42/211)) * (41/169) = (41/211)) ∧
     ((42/211 : ℝ) * 1 + (1 - (42/211)) * 0 = (42/211)) ∧
     ((42/211 : ℝ) * 0 + (1 - (42/211)) * (43/169) = (43/211)) ∧
     ((42/211 : ℝ) * 0 + (1 - (42/211)) * (44/169) = (44/211))) ∧
    (((43/211 : ℝ) * 0 + (1 - (43/211)) * (1/168) = (1/211)) ∧
     ((43/211 : ℝ) * 0 + (1 - (43/211)) * (5/21) = (40/211)) ∧
     ((43/211 : ℝ) * 0 + (1 - (43/211)) * (41/168) = (41/211)) ∧
     ((43/211 : ℝ) * 0 + (1 - (43/211)) * (1/4) = (42/211)) ∧
     ((43/211 : ℝ) * 1 + (1 - (43/211)) * 0 = (43/211)) ∧
     ((43/211 : ℝ) * 0 + (1 - (43/211)) * (11/42) = (44/211))) ∧
    (((44/211 : ℝ) * 0 + (1 - (44/211)) * (1/167) = (1/211)) ∧
     ((44/211 : ℝ) * 0 + (1 - (44/211)) * (40/167) = (40/211)) ∧
     ((44/211 : ℝ) * 0 + (1 - (44/211)) * (41/167) = (41/211)) ∧
     ((44/211 : ℝ) * 0 + (1 - (44/211)) * (42/167) = (42/211)) ∧
     ((44/211 : ℝ) * 0 + (1 - (44/211)) * (43/167) = (43/211)) ∧
     ((44/211 : ℝ) * 1 + (1 - (44/211)) * 0 = (44/211))) := by
  norm_num

theorem U6big_group0_homog_id (x0 x1 x2 x3 x4 x5 : ℝ) (hsum : x0 + x1 + x2 + x3 + x4 + x5 = 1) :
    VU6big 0 (1/211) (40/211) (41/211) (42/211) (43/211) (44/211) 1 0 0 0 0 0 -
    VU6big 0 (1/211) (40/211) (41/211) (42/211) (43/211) (44/211) x0 x1 x2 x3 x4 x5 =
      (2380800/211) * x0 * x1 +
      (2409455/211) * x0 * x2 +
      (2438743/211) * x0 * x3 +
      (2468875/211) * x0 * x4 +
      (2499640/211) * x0 * x5 +
      (2380800/211) * x1^2 +
      (2409455/211) * x2^2 +
      (2438743/211) * x3^2 +
      (2468875/211) * x4^2 +
      (2499640/211) * x5^2 +
      (4790255/211) * x1 * x2 +
      (4819543/211) * x1 * x3 +
      (4849675/211) * x1 * x4 +
      (4880440/211) * x1 * x5 +
      (4848198/211) * x2 * x3 +
      (4878330/211) * x2 * x4 +
      (4909095/211) * x2 * x5 +
      (4907618/211) * x3 * x4 +
      (4938383/211) * x3 * x5 +
      (4968515/211) * x4 * x5 := by
  have hx0 : x0 = 1 - x1 - x2 - x3 - x4 - x5 := by linarith
  subst hx0
  unfold VU6big
  ring

theorem U6big_group0_strict_global_max_simplex (x0 x1 x2 x3 x4 x5 : ℝ)
    (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) (h4 : 0 ≤ x4) (h5 : 0 ≤ x5) (hsum : x0 + x1 + x2 + x3 + x4 + x5 = 1) :
    VU6big 0 (1/211) (40/211) (41/211) (42/211) (43/211) (44/211) x0 x1 x2 x3 x4 x5 ≤
      VU6big 0 (1/211) (40/211) (41/211) (42/211) (43/211) (44/211) 1 0 0 0 0 0 ∧
    (VU6big 0 (1/211) (40/211) (41/211) (42/211) (43/211) (44/211) x0 x1 x2 x3 x4 x5 =
      VU6big 0 (1/211) (40/211) (41/211) (42/211) (43/211) (44/211) 1 0 0 0 0 0 ↔
      x0 = 1 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 0 ∧ x5 = 0) := by
  have hid := U6big_group0_homog_id x0 x1 x2 x3 x4 x5 hsum
  have hnn : 0 ≤ x0 * x1 ∧ 0 ≤ x0 * x2 ∧ 0 ≤ x0 * x3 ∧ 0 ≤ x0 * x4 ∧ 0 ≤ x0 * x5 ∧ 0 ≤ x1^2 ∧ 0 ≤ x2^2 ∧ 0 ≤ x3^2 ∧ 0 ≤ x4^2 ∧ 0 ≤ x5^2 ∧ 0 ≤ x1 * x2 ∧ 0 ≤ x1 * x3 ∧ 0 ≤ x1 * x4 ∧ 0 ≤ x1 * x5 ∧ 0 ≤ x2 * x3 ∧ 0 ≤ x2 * x4 ∧ 0 ≤ x2 * x5 ∧ 0 ≤ x3 * x4 ∧ 0 ≤ x3 * x5 ∧ 0 ≤ x4 * x5 :=
    ⟨mul_nonneg h0 h1, mul_nonneg h0 h2, mul_nonneg h0 h3, mul_nonneg h0 h4, mul_nonneg h0 h5, sq_nonneg x1, sq_nonneg x2, sq_nonneg x3, sq_nonneg x4, sq_nonneg x5, mul_nonneg h1 h2, mul_nonneg h1 h3, mul_nonneg h1 h4, mul_nonneg h1 h5, mul_nonneg h2 h3, mul_nonneg h2 h4, mul_nonneg h2 h5, mul_nonneg h3 h4, mul_nonneg h3 h5, mul_nonneg h4 h5⟩
  constructor
  · linarith
  · constructor
    · intro heq
      have hx1 : x1 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      have hx2 : x2 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      have hx3 : x3 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      have hx4 : x4 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      have hx5 : x5 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      exact ⟨by linarith, hx1, hx2, hx3, hx4, hx5⟩
    · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      rfl

theorem U6big_group1_homog_id (x0 x1 x2 x3 x4 x5 : ℝ) (hsum : x0 + x1 + x2 + x3 + x4 + x5 = 1) :
    VU6big (40/211) (1/171) 0 (41/171) (14/57) (43/171) (44/171) 0 1 0 0 0 0 -
    VU6big (40/211) (1/171) 0 (41/171) (14/57) (43/171) (44/171) x0 x1 x2 x3 x4 x5 =
      (14419200/211) * x1 * x0 +
      (655/211) * x1 * x2 +
      (1943/211) * x1 * x3 +
      (4075/211) * x1 * x4 +
      (6840/211) * x1 * x5 +
      (19200/211) * x0^2 +
      (615/211) * x2^2 +
      (1783/211) * x3^2 +
      (3715/211) * x4^2 +
      (6200/211) * x5^2 +
      (14467855/211) * x0 * x2 +
      (14517143/211) * x0 * x3 +
      (14567275/211) * x0 * x4 +
      (14618040/211) * x0 * x5 +
      (2438/211) * x2 * x3 +
      (4490/211) * x2 * x4 +
      (7175/211) * x2 * x5 +
      (5538/211) * x3 * x4 +
      (8143/211) * x3 * x5 +
      (9955/211) * x4 * x5 := by
  have hx1 : x1 = 1 - x0 - x2 - x3 - x4 - x5 := by linarith
  subst hx1
  unfold VU6big
  ring

theorem U6big_group1_strict_global_max_simplex (x0 x1 x2 x3 x4 x5 : ℝ)
    (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) (h4 : 0 ≤ x4) (h5 : 0 ≤ x5) (hsum : x0 + x1 + x2 + x3 + x4 + x5 = 1) :
    VU6big (40/211) (1/171) 0 (41/171) (14/57) (43/171) (44/171) x0 x1 x2 x3 x4 x5 ≤
      VU6big (40/211) (1/171) 0 (41/171) (14/57) (43/171) (44/171) 0 1 0 0 0 0 ∧
    (VU6big (40/211) (1/171) 0 (41/171) (14/57) (43/171) (44/171) x0 x1 x2 x3 x4 x5 =
      VU6big (40/211) (1/171) 0 (41/171) (14/57) (43/171) (44/171) 0 1 0 0 0 0 ↔
      x0 = 0 ∧ x1 = 1 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 0 ∧ x5 = 0) := by
  have hid := U6big_group1_homog_id x0 x1 x2 x3 x4 x5 hsum
  have hnn : 0 ≤ x1 * x0 ∧ 0 ≤ x1 * x2 ∧ 0 ≤ x1 * x3 ∧ 0 ≤ x1 * x4 ∧ 0 ≤ x1 * x5 ∧ 0 ≤ x0^2 ∧ 0 ≤ x2^2 ∧ 0 ≤ x3^2 ∧ 0 ≤ x4^2 ∧ 0 ≤ x5^2 ∧ 0 ≤ x0 * x2 ∧ 0 ≤ x0 * x3 ∧ 0 ≤ x0 * x4 ∧ 0 ≤ x0 * x5 ∧ 0 ≤ x2 * x3 ∧ 0 ≤ x2 * x4 ∧ 0 ≤ x2 * x5 ∧ 0 ≤ x3 * x4 ∧ 0 ≤ x3 * x5 ∧ 0 ≤ x4 * x5 :=
    ⟨mul_nonneg h1 h0, mul_nonneg h1 h2, mul_nonneg h1 h3, mul_nonneg h1 h4, mul_nonneg h1 h5, sq_nonneg x0, sq_nonneg x2, sq_nonneg x3, sq_nonneg x4, sq_nonneg x5, mul_nonneg h0 h2, mul_nonneg h0 h3, mul_nonneg h0 h4, mul_nonneg h0 h5, mul_nonneg h2 h3, mul_nonneg h2 h4, mul_nonneg h2 h5, mul_nonneg h3 h4, mul_nonneg h3 h5, mul_nonneg h4 h5⟩
  constructor
  · linarith
  · constructor
    · intro heq
      have hx0 : x0 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      have hx2 : x2 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      have hx3 : x3 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      have hx4 : x4 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      have hx5 : x5 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      exact ⟨hx0, by linarith, hx2, hx3, hx4, hx5⟩
    · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      rfl

theorem U6big_group2_homog_id (x0 x1 x2 x3 x4 x5 : ℝ) (hsum : x0 + x1 + x2 + x3 + x4 + x5 = 1) :
    VU6big (41/211) (1/170) (4/17) 0 (21/85) (43/170) (22/85) 0 0 1 0 0 0 -
    VU6big (41/211) (1/170) (4/17) 0 (21/85) (43/170) (22/85) x0 x1 x2 x3 x4 x5 =
      (14863886/211) * x2 * x0 +
      (86/211) * x2 * x1 +
      (547/211) * x2 * x3 +
      (1938/211) * x2 * x4 +
      (3962/211) * x2 * x5 +
      (54645/211) * x0^2 +
      (45/211) * x1^2 +
      (506/211) * x3^2 +
      (1774/211) * x4^2 +
      (3593/211) * x5^2 +
      (14814690/211) * x0 * x1 +
      (14913715/211) * x0 * x3 +
      (14964388/211) * x0 * x4 +
      (15015694/211) * x0 * x5 +
      (715/211) * x1 * x3 +
      (2188/211) * x1 * x4 +
      (4294/211) * x1 * x5 +
      11 * x3 * x4 +
      (4263/211) * x3 * x5 +
      (5408/211) * x4 * x5 := by
  have hx2 : x2 = 1 - x0 - x1 - x3 - x4 - x5 := by linarith
  subst hx2
  unfold VU6big
  ring

theorem U6big_group2_strict_global_max_simplex (x0 x1 x2 x3 x4 x5 : ℝ)
    (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) (h4 : 0 ≤ x4) (h5 : 0 ≤ x5) (hsum : x0 + x1 + x2 + x3 + x4 + x5 = 1) :
    VU6big (41/211) (1/170) (4/17) 0 (21/85) (43/170) (22/85) x0 x1 x2 x3 x4 x5 ≤
      VU6big (41/211) (1/170) (4/17) 0 (21/85) (43/170) (22/85) 0 0 1 0 0 0 ∧
    (VU6big (41/211) (1/170) (4/17) 0 (21/85) (43/170) (22/85) x0 x1 x2 x3 x4 x5 =
      VU6big (41/211) (1/170) (4/17) 0 (21/85) (43/170) (22/85) 0 0 1 0 0 0 ↔
      x0 = 0 ∧ x1 = 0 ∧ x2 = 1 ∧ x3 = 0 ∧ x4 = 0 ∧ x5 = 0) := by
  have hid := U6big_group2_homog_id x0 x1 x2 x3 x4 x5 hsum
  have hnn : 0 ≤ x2 * x0 ∧ 0 ≤ x2 * x1 ∧ 0 ≤ x2 * x3 ∧ 0 ≤ x2 * x4 ∧ 0 ≤ x2 * x5 ∧ 0 ≤ x0^2 ∧ 0 ≤ x1^2 ∧ 0 ≤ x3^2 ∧ 0 ≤ x4^2 ∧ 0 ≤ x5^2 ∧ 0 ≤ x0 * x1 ∧ 0 ≤ x0 * x3 ∧ 0 ≤ x0 * x4 ∧ 0 ≤ x0 * x5 ∧ 0 ≤ x1 * x3 ∧ 0 ≤ x1 * x4 ∧ 0 ≤ x1 * x5 ∧ 0 ≤ x3 * x4 ∧ 0 ≤ x3 * x5 ∧ 0 ≤ x4 * x5 :=
    ⟨mul_nonneg h2 h0, mul_nonneg h2 h1, mul_nonneg h2 h3, mul_nonneg h2 h4, mul_nonneg h2 h5, sq_nonneg x0, sq_nonneg x1, sq_nonneg x3, sq_nonneg x4, sq_nonneg x5, mul_nonneg h0 h1, mul_nonneg h0 h3, mul_nonneg h0 h4, mul_nonneg h0 h5, mul_nonneg h1 h3, mul_nonneg h1 h4, mul_nonneg h1 h5, mul_nonneg h3 h4, mul_nonneg h3 h5, mul_nonneg h4 h5⟩
  constructor
  · linarith
  · constructor
    · intro heq
      have hx0 : x0 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      have hx1 : x1 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      have hx3 : x3 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      have hx4 : x4 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      have hx5 : x5 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      exact ⟨hx0, hx1, by linarith, hx3, hx4, hx5⟩
    · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      rfl

theorem U6big_group3_homog_id (x0 x1 x2 x3 x4 x5 : ℝ) (hsum : x0 + x1 + x2 + x3 + x4 + x5 = 1) :
    VU6big (42/211) (1/169) (40/169) (41/169) 0 (43/169) (44/169) 0 0 0 1 0 0 -
    VU6big (42/211) (1/169) (40/169) (41/169) 0 (43/169) (44/169) x0 x1 x2 x3 x4 x5 =
      (15310625/211) * x3 * x0 +
      (1025/211) * x3 * x1 +
      (196/211) * x3 * x2 +
      (648/211) * x3 * x4 +
      (1929/211) * x3 * x5 +
      (89657/211) * x0^2 +
      (857/211) * x1^2 +
      (154/211) * x2^2 +
      (606/211) * x4^2 +
      (1761/211) * x5^2 +
      (15210514/211) * x0 * x1 +
      (15260253/211) * x0 * x2 +
      (15361841/211) * x0 * x4 +
      (15413690/211) * x0 * x5 +
      (1053/211) * x1 * x2 +
      (1841/211) * x1 * x4 +
      (3290/211) * x1 * x5 +
      (928/211) * x2 * x4 +
      (2293/211) * x2 * x5 +
      (2409/211) * x4 * x5 := by
  have hx3 : x3 = 1 - x0 - x1 - x2 - x4 - x5 := by linarith
  subst hx3
  unfold VU6big
  ring

theorem U6big_group3_strict_global_max_simplex (x0 x1 x2 x3 x4 x5 : ℝ)
    (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) (h4 : 0 ≤ x4) (h5 : 0 ≤ x5) (hsum : x0 + x1 + x2 + x3 + x4 + x5 = 1) :
    VU6big (42/211) (1/169) (40/169) (41/169) 0 (43/169) (44/169) x0 x1 x2 x3 x4 x5 ≤
      VU6big (42/211) (1/169) (40/169) (41/169) 0 (43/169) (44/169) 0 0 0 1 0 0 ∧
    (VU6big (42/211) (1/169) (40/169) (41/169) 0 (43/169) (44/169) x0 x1 x2 x3 x4 x5 =
      VU6big (42/211) (1/169) (40/169) (41/169) 0 (43/169) (44/169) 0 0 0 1 0 0 ↔
      x0 = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 1 ∧ x4 = 0 ∧ x5 = 0) := by
  have hid := U6big_group3_homog_id x0 x1 x2 x3 x4 x5 hsum
  have hnn : 0 ≤ x3 * x0 ∧ 0 ≤ x3 * x1 ∧ 0 ≤ x3 * x2 ∧ 0 ≤ x3 * x4 ∧ 0 ≤ x3 * x5 ∧ 0 ≤ x0^2 ∧ 0 ≤ x1^2 ∧ 0 ≤ x2^2 ∧ 0 ≤ x4^2 ∧ 0 ≤ x5^2 ∧ 0 ≤ x0 * x1 ∧ 0 ≤ x0 * x2 ∧ 0 ≤ x0 * x4 ∧ 0 ≤ x0 * x5 ∧ 0 ≤ x1 * x2 ∧ 0 ≤ x1 * x4 ∧ 0 ≤ x1 * x5 ∧ 0 ≤ x2 * x4 ∧ 0 ≤ x2 * x5 ∧ 0 ≤ x4 * x5 :=
    ⟨mul_nonneg h3 h0, mul_nonneg h3 h1, mul_nonneg h3 h2, mul_nonneg h3 h4, mul_nonneg h3 h5, sq_nonneg x0, sq_nonneg x1, sq_nonneg x2, sq_nonneg x4, sq_nonneg x5, mul_nonneg h0 h1, mul_nonneg h0 h2, mul_nonneg h0 h4, mul_nonneg h0 h5, mul_nonneg h1 h2, mul_nonneg h1 h4, mul_nonneg h1 h5, mul_nonneg h2 h4, mul_nonneg h2 h5, mul_nonneg h4 h5⟩
  constructor
  · linarith
  · constructor
    · intro heq
      have hx0 : x0 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      have hx1 : x1 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      have hx2 : x2 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      have hx4 : x4 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      have hx5 : x5 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      exact ⟨hx0, hx1, hx2, by linarith, hx4, hx5⟩
    · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      rfl

theorem U6big_group4_homog_id (x0 x1 x2 x3 x4 x5 : ℝ) (hsum : x0 + x1 + x2 + x3 + x4 + x5 = 1) :
    VU6big (43/211) (1/168) (5/21) (41/168) (1/4) 0 (11/42) 0 0 0 0 1 0 -
    VU6big (43/211) (1/168) (5/21) (41/168) (1/4) 0 (11/42) x0 x1 x2 x3 x4 x5 =
      (15759212/211) * x4 * x0 +
      (2612/211) * x4 * x1 +
      (1038/211) * x4 * x2 +
      (97/211) * x4 * x3 +
      (536/211) * x4 * x5 +
      (124025/211) * x0^2 +
      (2225/211) * x1^2 +
      (866/211) * x2^2 +
      (54/211) * x3^2 +
      (493/211) * x5^2 +
      (15606250/211) * x0 * x1 +
      (15656534/211) * x0 * x2 +
      (15707451/211) * x0 * x3 +
      (15811606/211) * x0 * x5 +
      (3134/211) * x1 * x2 +
      (2451/211) * x1 * x3 +
      (3406/211) * x1 * x5 +
      (963/211) * x2 * x3 +
      (1746/211) * x2 * x5 +
      (719/211) * x3 * x5 := by
  have hx4 : x4 = 1 - x0 - x1 - x2 - x3 - x5 := by linarith
  subst hx4
  unfold VU6big
  ring

theorem U6big_group4_strict_global_max_simplex (x0 x1 x2 x3 x4 x5 : ℝ)
    (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) (h4 : 0 ≤ x4) (h5 : 0 ≤ x5) (hsum : x0 + x1 + x2 + x3 + x4 + x5 = 1) :
    VU6big (43/211) (1/168) (5/21) (41/168) (1/4) 0 (11/42) x0 x1 x2 x3 x4 x5 ≤
      VU6big (43/211) (1/168) (5/21) (41/168) (1/4) 0 (11/42) 0 0 0 0 1 0 ∧
    (VU6big (43/211) (1/168) (5/21) (41/168) (1/4) 0 (11/42) x0 x1 x2 x3 x4 x5 =
      VU6big (43/211) (1/168) (5/21) (41/168) (1/4) 0 (11/42) 0 0 0 0 1 0 ↔
      x0 = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 1 ∧ x5 = 0) := by
  have hid := U6big_group4_homog_id x0 x1 x2 x3 x4 x5 hsum
  have hnn : 0 ≤ x4 * x0 ∧ 0 ≤ x4 * x1 ∧ 0 ≤ x4 * x2 ∧ 0 ≤ x4 * x3 ∧ 0 ≤ x4 * x5 ∧ 0 ≤ x0^2 ∧ 0 ≤ x1^2 ∧ 0 ≤ x2^2 ∧ 0 ≤ x3^2 ∧ 0 ≤ x5^2 ∧ 0 ≤ x0 * x1 ∧ 0 ≤ x0 * x2 ∧ 0 ≤ x0 * x3 ∧ 0 ≤ x0 * x5 ∧ 0 ≤ x1 * x2 ∧ 0 ≤ x1 * x3 ∧ 0 ≤ x1 * x5 ∧ 0 ≤ x2 * x3 ∧ 0 ≤ x2 * x5 ∧ 0 ≤ x3 * x5 :=
    ⟨mul_nonneg h4 h0, mul_nonneg h4 h1, mul_nonneg h4 h2, mul_nonneg h4 h3, mul_nonneg h4 h5, sq_nonneg x0, sq_nonneg x1, sq_nonneg x2, sq_nonneg x3, sq_nonneg x5, mul_nonneg h0 h1, mul_nonneg h0 h2, mul_nonneg h0 h3, mul_nonneg h0 h5, mul_nonneg h1 h2, mul_nonneg h1 h3, mul_nonneg h1 h5, mul_nonneg h2 h3, mul_nonneg h2 h5, mul_nonneg h3 h5⟩
  constructor
  · linarith
  · constructor
    · intro heq
      have hx0 : x0 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      have hx1 : x1 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      have hx2 : x2 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      have hx3 : x3 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      have hx5 : x5 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      exact ⟨hx0, hx1, hx2, hx3, by linarith, hx5⟩
    · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      rfl

theorem U6big_group5_homog_id (x0 x1 x2 x3 x4 x5 : ℝ) (hsum : x0 + x1 + x2 + x3 + x4 + x5 = 1) :
    VU6big (44/211) (1/167) (40/167) (41/167) (42/167) (43/167) 0 0 0 0 0 0 1 -
    VU6big (44/211) (1/167) (40/167) (41/167) (42/167) (43/167) 0 x0 x1 x2 x3 x4 x5 =
      76824 * x5 * x0 +
      24 * x5 * x1 +
      13 * x5 * x2 +
      5 * x5 * x3 +
      1 * x5 * x4 +
      (157960/211) * x0^2 +
      (4360/211) * x1^2 +
      (2347/211) * x2^2 +
      (879/211) * x3^2 +
      (167/211) * x4^2 +
      (16002320/211) * x0 * x1 +
      (16053151/211) * x0 * x2 +
      (16104615/211) * x0 * x3 +
      (16156923/211) * x0 * x4 +
      (6751/211) * x1 * x2 +
      (5415/211) * x1 * x3 +
      (4923/211) * x1 * x4 +
      (3270/211) * x2 * x3 +
      (2690/211) * x2 * x4 +
      (1090/211) * x3 * x4 := by
  have hx5 : x5 = 1 - x0 - x1 - x2 - x3 - x4 := by linarith
  subst hx5
  unfold VU6big
  ring

theorem U6big_group5_strict_global_max_simplex (x0 x1 x2 x3 x4 x5 : ℝ)
    (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) (h4 : 0 ≤ x4) (h5 : 0 ≤ x5) (hsum : x0 + x1 + x2 + x3 + x4 + x5 = 1) :
    VU6big (44/211) (1/167) (40/167) (41/167) (42/167) (43/167) 0 x0 x1 x2 x3 x4 x5 ≤
      VU6big (44/211) (1/167) (40/167) (41/167) (42/167) (43/167) 0 0 0 0 0 0 1 ∧
    (VU6big (44/211) (1/167) (40/167) (41/167) (42/167) (43/167) 0 x0 x1 x2 x3 x4 x5 =
      VU6big (44/211) (1/167) (40/167) (41/167) (42/167) (43/167) 0 0 0 0 0 0 1 ↔
      x0 = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 0 ∧ x5 = 1) := by
  have hid := U6big_group5_homog_id x0 x1 x2 x3 x4 x5 hsum
  have hnn : 0 ≤ x5 * x0 ∧ 0 ≤ x5 * x1 ∧ 0 ≤ x5 * x2 ∧ 0 ≤ x5 * x3 ∧ 0 ≤ x5 * x4 ∧ 0 ≤ x0^2 ∧ 0 ≤ x1^2 ∧ 0 ≤ x2^2 ∧ 0 ≤ x3^2 ∧ 0 ≤ x4^2 ∧ 0 ≤ x0 * x1 ∧ 0 ≤ x0 * x2 ∧ 0 ≤ x0 * x3 ∧ 0 ≤ x0 * x4 ∧ 0 ≤ x1 * x2 ∧ 0 ≤ x1 * x3 ∧ 0 ≤ x1 * x4 ∧ 0 ≤ x2 * x3 ∧ 0 ≤ x2 * x4 ∧ 0 ≤ x3 * x4 :=
    ⟨mul_nonneg h5 h0, mul_nonneg h5 h1, mul_nonneg h5 h2, mul_nonneg h5 h3, mul_nonneg h5 h4, sq_nonneg x0, sq_nonneg x1, sq_nonneg x2, sq_nonneg x3, sq_nonneg x4, mul_nonneg h0 h1, mul_nonneg h0 h2, mul_nonneg h0 h3, mul_nonneg h0 h4, mul_nonneg h1 h2, mul_nonneg h1 h3, mul_nonneg h1 h4, mul_nonneg h2 h3, mul_nonneg h2 h4, mul_nonneg h3 h4⟩
  constructor
  · linarith
  · constructor
    · intro heq
      have hx0 : x0 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      have hx1 : x1 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      have hx2 : x2 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      have hx3 : x3 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      have hx4 : x4 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      exact ⟨hx0, hx1, hx2, hx3, hx4, by linarith⟩
    · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      rfl

end Sasaki2026
