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

end Sasaki2026
