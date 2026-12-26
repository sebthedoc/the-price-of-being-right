/-!
# Karatzas & Kardaras (2007), Remark 3.17: Instant Arbitrage in the Presence of Jumps

Zero-dependency Lean 4.36 formalization of the sharp jump-support characterization
for instant arbitrage (no Mathlib required; pure `Init` core).

## Main Results
1. `jump_survival_cone`:
   For any excess wealth `Y ≥ 0` and two-sided jump bounds `dx_neg < 0 < dx_pos`,
   survival `Y + pi * dx_neg ≥ 0 ∧ Y + pi * dx_pos ≥ 0` forces the proportional bound
   `(-dx_neg) * pi ≤ Y ∧ dx_pos * (-pi) ≤ Y`.
2. `zero_cushion_forces_zero_pi`:
   At zero cushion `Y = 0`, two-sided jump support forces `pi = 0`.
3. `sharp_two_sided_iff`:
   EXACT necessary-and-sufficient condition for one-step no-instant-arbitrage at zero cushion:
     `(∀ pi : Int, pi * dx_min ≥ 0 ∧ pi * dx_max ≥ 0 → pi = 0) ↔ dx_min < 0 ∧ dx_max > 0`.
4. `no_instant_arbitrage_two_sided`:
   Multi-step inductive collapse theorem: if `W 0 = 1`, `W k ≥ 1`, and at every step
   `k < n` both a strictly negative jump `dx_neg k < 0` and a strictly positive jump
   `dx_pos k > 0` are admissible, then `∀ k ≤ n, W k = 1` and `∀ k < n, pi k = 0`.
5. `discrete_gronwall_envelope`:
   Quantitative discrete Grönwall upper bound for arbitrary initial cushion `Y 0 ≥ 0`:
   `c ^ k * Y k ≤ (c + B) ^ k * Y 0` for all `k ≤ n`.
6. `gronwall_zero_cushion_corollary`:
   Setting `Y 0 = 0` in `discrete_gronwall_envelope` forces `Y k = 0` for all `k ≤ n`.
7. `unbounded_two_sided_kills_any_cushion`:
   If jumps are unbounded on both sides (`∀ M, ∃ dx_neg < -M, ∃ dx_pos > M`), then
   `pi = 0` is forced even for arbitrary positive initial cushion `Y ≥ 0`.
8. Concrete nonvacuous witnesses:
   - `witness_one_sided_positive`: `pi = 1` gives instant arbitrage with `W 0 = 1`, `W k ≥ 1`, `W 1 = 3 > 1`.
   - `witness_one_sided_negative`: `pi = -1` gives instant arbitrage with `W 0 = 1`, `W k ≥ 1`, `W 1 = 3 > 1`.
   - `witness_positive_cushion_bounded_sym`: `η = 1`, drift `+1`, jumps `{-2, +2}`, `pi = 1`
     survives all branches (`Y_down = 0`, `Y_nojump = 2`, `Y_up = 4 > 1`), matching
     `results.json` row `M = 2` of `unbounded_jump_sweep_eta1`.
   - `witness_one_sided_opposing_no_ia`: negative jump `-2` with positive drift `+1`
     (`dx_min = -1 < 0 < 1 = dx_max`) blocks all `pi ≠ 0` at zero cushion.
-/

namespace KK2007Remark317

/-! ### 1. Elementary Int sign lemmas (self-contained, zero Mathlib) -/

private theorem int_eq_zero_of_mul_nonneg_of_pos_neg
    {pi dx_neg dx_pos : Int}
    (h_neg : dx_neg < 0) (h_pos : 0 < dx_pos)
    (hs_neg : 0 ≤ pi * dx_neg) (hs_pos : 0 ≤ pi * dx_pos) :
    pi = 0 := by
  by_cases hgt : 0 < pi
  · have hcontra : pi * dx_neg < 0 := Int.mul_neg_of_pos_of_neg hgt h_neg
    omega
  · by_cases hlt : pi < 0
    · have hcontra : pi * dx_pos < 0 := Int.mul_neg_of_neg_of_pos hlt h_pos
      omega
    · omega

private theorem int_mul_nonpos_of_nonneg_of_nonpos {a b : Int}
    (ha : 0 ≤ a) (hb : b ≤ 0) : a * b ≤ 0 := by
  have h : 0 ≤ a * (-b) := Int.mul_nonneg ha (by omega)
  have heq : a * (-b) = -(a * b) := Int.mul_neg a b
  omega

private theorem int_mul_nonpos_of_nonpos_of_nonneg {a b : Int}
    (ha : a ≤ 0) (hb : 0 ≤ b) : a * b ≤ 0 := by
  have h : 0 ≤ (-a) * b := Int.mul_nonneg (by omega) hb
  have heq : (-a) * b = -(a * b) := Int.neg_mul a b
  omega

private theorem int_pow_pos {c : Int} (hc : 0 < c) : ∀ k : Nat, 0 < c ^ k
  | 0 => by simp
  | k + 1 => by
      have ih : 0 < c ^ k := int_pow_pos hc k
      rw [Int.pow_succ]
      exact Int.mul_pos ih hc

private theorem int_eq_zero_of_pos_mul_eq_zero {a b : Int}
    (ha : 0 < a) (hb : 0 ≤ b) (hle : a * b ≤ 0) : b = 0 := by
  by_cases hgt : 0 < b
  · have hp : 0 < a * b := Int.mul_pos ha hgt
    omega
  · omega

/-! ### 2. Jump-Survival Cone & Zero-Cushion Collapse -/

/-- Proportional jump-survival cone (division-free form):
    if `dx_neg < 0 < dx_pos` and both jump branches keep excess wealth `Y ≥ 0`,
    then `(-dx_neg) * pi ≤ Y` and `dx_pos * (-pi) ≤ Y`. -/
theorem jump_survival_cone
    {Y pi dx_neg dx_pos : Int}
    (hs_neg : 0 ≤ Y + pi * dx_neg)
    (hs_pos : 0 ≤ Y + pi * dx_pos) :
    (-dx_neg) * pi ≤ Y ∧ dx_pos * (-pi) ≤ Y := by
  constructor
  · have h1 : (-dx_neg) * pi = -(pi * dx_neg) := by
      rw [Int.neg_mul, Int.mul_comm]
    omega
  · have h2 : dx_pos * (-pi) = -(pi * dx_pos) := by
      rw [Int.mul_neg, Int.mul_comm]
    omega

/-- At zero cushion (`Y = 0`), strictly two-sided jump support forces `pi = 0`. -/
theorem zero_cushion_forces_zero_pi
    {pi dx_neg dx_pos : Int}
    (h_neg : dx_neg < 0) (h_pos : 0 < dx_pos)
    (hs_neg : 0 ≤ 0 + pi * dx_neg)
    (hs_pos : 0 ≤ 0 + pi * dx_pos) :
    pi = 0 := by
  apply int_eq_zero_of_mul_nonneg_of_pos_neg h_neg h_pos
  · omega
  · omega

/-! ### 3. Exact Necessary-and-Sufficient Jump-Support Condition -/

/-- Sharp necessary-and-sufficient condition at zero cushion:
    no non-zero admissible position exists if and only if the increment support
    straddles `0` strictly (`dx_min < 0 ∧ dx_max > 0`). -/
theorem sharp_two_sided_iff {dx_min dx_max : Int} (hord : dx_min ≤ dx_max) :
    (∀ pi : Int, 0 ≤ pi * dx_min ∧ 0 ≤ pi * dx_max → pi = 0) ↔
    (dx_min < 0 ∧ 0 < dx_max) := by
  constructor
  · intro hall
    constructor
    · by_cases hlt : dx_min < 0
      · exact hlt
      · have hmin_nn : 0 ≤ dx_min := by omega
        have hmax_nn : 0 ≤ dx_max := by omega
        have h1 : (1 : Int) = 0 := hall 1 ⟨by simpa using hmin_nn, by simpa using hmax_nn⟩
        omega
    · by_cases hgt : 0 < dx_max
      · exact hgt
      · have hmax_np : dx_max ≤ 0 := by omega
        have hmin_np : dx_min ≤ 0 := by omega
        have h1 : (-1 : Int) = 0 := hall (-1)
          ⟨by
            have : (-1 : Int) * dx_min = -dx_min := by omega
            omega,
           by
            have : (-1 : Int) * dx_max = -dx_max := by omega
            omega⟩
        omega
  · intro ⟨hneg, hpos⟩ pi ⟨hs_neg, hs_pos⟩
    exact int_eq_zero_of_mul_nonneg_of_pos_neg hneg hpos hs_neg hs_pos

/-! ### 4. Multi-Step No-Instant-Arbitrage Theorem (Zero Cushion) -/

/-- Wealth process `W : Nat → Int` with initial capital `W 0 = 1`,
    predictable strategy `pi : Nat → Int`, realized increments `actual_dx`,
    and admissible two-sided jump support `(dx_neg k, dx_pos k)` at every step. -/
theorem no_instant_arbitrage_two_sided
    (n : Nat)
    (W pi actual_dx dx_neg dx_pos : Nat → Int)
    (hW0 : W 0 = 1)
    (hstep : ∀ k, k < n → W (k + 1) = W k + pi k * actual_dx k)
    (hneg : ∀ k, k < n → dx_neg k < 0)
    (hpos : ∀ k, k < n → 0 < dx_pos k)
    (hs_neg : ∀ k, k < n → 1 ≤ W k + pi k * dx_neg k)
    (hs_pos : ∀ k, k < n → 1 ≤ W k + pi k * dx_pos k) :
    (∀ k, k ≤ n → W k = 1) ∧ (∀ k, k < n → pi k = 0) := by
  have hW_eq : ∀ k, k ≤ n → W k = 1 := by
    intro k
    induction k with
    | zero =>
        intro _
        exact hW0
    | succ k ih =>
        intro hk
        have hk_lt : k < n := by omega
        have hWk : W k = 1 := ih (by omega)
        have hpi0 : pi k = 0 := by
          apply zero_cushion_forces_zero_pi (hneg k hk_lt) (hpos k hk_lt)
          · have h := hs_neg k hk_lt; rw [hWk] at h; omega
          · have h := hs_pos k hk_lt; rw [hWk] at h; omega
        rw [hstep k hk_lt, hWk, hpi0]
        simp
  refine ⟨hW_eq, ?_⟩
  intro k hk
  have hWk : W k = 1 := hW_eq k (by omega)
  apply zero_cushion_forces_zero_pi (hneg k hk) (hpos k hk)
  · have h := hs_neg k hk; rw [hWk] at h; omega
  · have h := hs_pos k hk; rw [hWk] at h; omega

/-! ### 5. Quantitative Discrete Grönwall Envelope (Arbitrary Initial Cushion) -/

/-- One-step proportional bound: if `|dx_neg| ≥ c > 0`, `dx_pos ≥ c > 0`,
    and `|actual_dx| ≤ B`, then survival implies `c * Y_next ≤ (c + B) * Y`. -/
theorem one_step_gronwall_bound
    {Y Y_next pi actual_dx dx_neg dx_pos c B : Int}
    (hc : 0 < c)
    (hB : 0 ≤ B)
    (hY : 0 ≤ Y)
    (hd_neg : dx_neg ≤ -c)
    (hd_pos : c ≤ dx_pos)
    (hact_lo : -B ≤ actual_dx)
    (hact_hi : actual_dx ≤ B)
    (hnext : Y_next = Y + pi * actual_dx)
    (hs_neg : 0 ≤ Y + pi * dx_neg)
    (hs_pos : 0 ≤ Y + pi * dx_pos) :
    c * Y_next ≤ (c + B) * Y := by
  have hcone : (-dx_neg) * pi ≤ Y ∧ dx_pos * (-pi) ≤ Y :=
    jump_survival_cone hs_neg hs_pos
  have hpi_ub : c * pi ≤ Y := by
    by_cases hpi : 0 ≤ pi
    · have hmul : c * pi ≤ (-dx_neg) * pi :=
        Int.mul_le_mul_of_nonneg_right (by omega) hpi
      omega
    · have hneg_prod : c * pi ≤ 0 := int_mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
      omega
  have hpi_lb : c * (-pi) ≤ Y := by
    by_cases hpi : 0 ≤ -pi
    · have hmul : c * (-pi) ≤ dx_pos * (-pi) :=
        Int.mul_le_mul_of_nonneg_right hd_pos hpi
      omega
    · have hneg_prod : c * (-pi) ≤ 0 := int_mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
      omega
  have hgain : c * (pi * actual_dx) ≤ B * Y := by
    by_cases hpi : 0 ≤ pi
    · have h1 : pi * actual_dx ≤ pi * B := Int.mul_le_mul_of_nonneg_left hact_hi hpi
      have h2 : c * (pi * actual_dx) ≤ c * (pi * B) :=
        Int.mul_le_mul_of_nonneg_left h1 (by omega)
      have h3 : c * (pi * B) = B * (c * pi) := by
        rw [Int.mul_comm pi B, ← Int.mul_assoc, Int.mul_comm c B, Int.mul_assoc]
      have h4 : B * (c * pi) ≤ B * Y := Int.mul_le_mul_of_nonneg_left hpi_ub hB
      omega
    · have hnpi : 0 ≤ -pi := by omega
      have h1 : (-pi) * (-actual_dx) ≤ (-pi) * B :=
        Int.mul_le_mul_of_nonneg_left (by omega) hnpi
      have heq1 : (-pi) * (-actual_dx) = pi * actual_dx := by
        rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
      have h2 : c * (pi * actual_dx) ≤ c * ((-pi) * B) := by
        rw [← heq1]
        exact Int.mul_le_mul_of_nonneg_left h1 (by omega)
      have h3 : c * ((-pi) * B) = B * (c * (-pi)) := by
        rw [Int.mul_comm (-pi) B, ← Int.mul_assoc, Int.mul_comm c B, Int.mul_assoc]
      have h4 : B * (c * (-pi)) ≤ B * Y := Int.mul_le_mul_of_nonneg_left hpi_lb hB
      omega
  rw [hnext, Int.mul_add, Int.add_mul]
  omega

/-- Multi-step discrete Grönwall envelope:
    `c ^ k * Y k ≤ (c + B) ^ k * Y 0` for all `k ≤ n`. -/
theorem discrete_gronwall_envelope
    (n : Nat)
    (Y pi actual_dx dx_neg dx_pos : Nat → Int)
    (c B : Int)
    (hc : 0 < c) (hB : 0 ≤ B)
    (hY_nn : ∀ k, k ≤ n → 0 ≤ Y k)
    (hnext : ∀ k, k < n → Y (k + 1) = Y k + pi k * actual_dx k)
    (hd_neg : ∀ k, k < n → dx_neg k ≤ -c)
    (hd_pos : ∀ k, k < n → c ≤ dx_pos k)
    (hact_lo : ∀ k, k < n → -B ≤ actual_dx k)
    (hact_hi : ∀ k, k < n → actual_dx k ≤ B)
    (hs_neg : ∀ k, k < n → 0 ≤ Y k + pi k * dx_neg k)
    (hs_pos : ∀ k, k < n → 0 ≤ Y k + pi k * dx_pos k) :
    ∀ k, k ≤ n → c ^ k * Y k ≤ (c + B) ^ k * Y 0 := by
  intro k
  induction k with
  | zero =>
      intro _
      simp
  | succ k ih =>
      intro hk
      have hk_lt : k < n := by omega
      have ihk : c ^ k * Y k ≤ (c + B) ^ k * Y 0 := ih (by omega)
      have hone : c * Y (k + 1) ≤ (c + B) * Y k :=
        one_step_gronwall_bound hc hB (hY_nn k (by omega))
          (hd_neg k hk_lt) (hd_pos k hk_lt)
          (hact_lo k hk_lt) (hact_hi k hk_lt)
          (hnext k hk_lt) (hs_neg k hk_lt) (hs_pos k hk_lt)
      have hck_pos : 0 < c ^ k := int_pow_pos hc k
      have hcb_nn : 0 ≤ c + B := by omega
      have hstep1 : c ^ k * (c * Y (k + 1)) ≤ c ^ k * ((c + B) * Y k) :=
        Int.mul_le_mul_of_nonneg_left hone (by omega)
      have hstep2 : (c + B) * (c ^ k * Y k) ≤ (c + B) * ((c + B) ^ k * Y 0) :=
        Int.mul_le_mul_of_nonneg_left ihk hcb_nn
      have hlhs : c ^ (k + 1) * Y (k + 1) = c ^ k * (c * Y (k + 1)) := by
        rw [Int.pow_succ, Int.mul_assoc]
      have hmid : c ^ k * ((c + B) * Y k) = (c + B) * (c ^ k * Y k) := by
        rw [← Int.mul_assoc, Int.mul_comm (c ^ k) (c + B), Int.mul_assoc]
      have hrhs : (c + B) ^ (k + 1) * Y 0 = (c + B) * ((c + B) ^ k * Y 0) := by
        rw [Int.pow_succ, Int.mul_comm ((c + B) ^ k) (c + B), Int.mul_assoc]
      rw [hlhs, hrhs]
      rw [hmid] at hstep1
      omega

/-- Zero-cushion corollary of `discrete_gronwall_envelope`. -/
theorem gronwall_zero_cushion_corollary
    (n : Nat)
    (Y pi actual_dx dx_neg dx_pos : Nat → Int)
    (c B : Int)
    (hc : 0 < c) (hB : 0 ≤ B)
    (hY0 : Y 0 = 0)
    (hY_nn : ∀ k, k ≤ n → 0 ≤ Y k)
    (hnext : ∀ k, k < n → Y (k + 1) = Y k + pi k * actual_dx k)
    (hd_neg : ∀ k, k < n → dx_neg k ≤ -c)
    (hd_pos : ∀ k, k < n → c ≤ dx_pos k)
    (hact_lo : ∀ k, k < n → -B ≤ actual_dx k)
    (hact_hi : ∀ k, k < n → actual_dx k ≤ B)
    (hs_neg : ∀ k, k < n → 0 ≤ Y k + pi k * dx_neg k)
    (hs_pos : ∀ k, k < n → 0 ≤ Y k + pi k * dx_pos k) :
    ∀ k, k ≤ n → Y k = 0 := by
  intro k hk
  have henv := discrete_gronwall_envelope n Y pi actual_dx dx_neg dx_pos c B
    hc hB hY_nn hnext hd_neg hd_pos hact_lo hact_hi hs_neg hs_pos k hk
  rw [hY0, Int.mul_zero] at henv
  exact int_eq_zero_of_pos_mul_eq_zero (int_pow_pos hc k) (hY_nn k hk) henv

/-! ### 6. Unbounded Two-Sided Jump Support Kills Arbitrary Initial Cushion -/

/-- If jumps are unbounded on both sides, survival forces `pi = 0` even when
    the initial cushion `Y` is strictly positive! -/
theorem unbounded_two_sided_kills_any_cushion
    {Y pi : Int}
    (hY : 0 ≤ Y)
    (hsurv : ∀ M : Int, 0 ≤ M →
      (∃ dx_neg : Int, dx_neg < -M ∧ 0 ≤ Y + pi * dx_neg) ∧
      (∃ dx_pos : Int, M < dx_pos ∧ 0 ≤ Y + pi * dx_pos)) :
    pi = 0 := by
  obtain ⟨⟨dx_neg, hd_neg, hs_neg⟩, ⟨dx_pos, hd_pos, hs_pos⟩⟩ := hsurv Y hY
  by_cases hgt : 0 < pi
  · have hpos_neg : 0 ≤ -dx_neg := by omega
    have hmul : 1 * (-dx_neg) ≤ pi * (-dx_neg) :=
      Int.mul_le_mul_of_nonneg_right (by omega) hpos_neg
    have hneg_eq : pi * (-dx_neg) = -(pi * dx_neg) := Int.mul_neg pi dx_neg
    omega
  · by_cases hlt : pi < 0
    · have hmul : pi * dx_pos ≤ (-1 : Int) * dx_pos :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      have hneg1 : (-1 : Int) * dx_pos = -dx_pos := by rw [Int.neg_mul, Int.one_mul]
      omega
    · omega

/-! ### 7. Concrete Nonvacuous Witnesses -/

/-- Witness 1: One-sided positive jump + positive drift (aligned).
    With `pi = 1`, `W k = 1 + 2 * k` satisfies `W 0 = 1`, `∀ k, W k ≥ 1`, and `W 1 = 3 > 1`. -/
theorem witness_one_sided_positive :
    let W : Nat → Int := fun k => 1 + 2 * (k : Int)
    let pi : Nat → Int := fun _ => 1
    let dx_no_jump : Int := 1
    let dx_pos_jump : Int := 2
    W 0 = 1 ∧
    (∀ k : Nat, 1 ≤ W k) ∧
    (∀ k : Nat, 1 ≤ W k + pi k * dx_no_jump) ∧
    (∀ k : Nat, 1 ≤ W k + pi k * dx_pos_jump) ∧
    W 1 > 1 := by
  refine ⟨by decide, ?_, ?_, ?_, by decide⟩
  · intro k; dsimp; omega
  · intro k; dsimp; omega
  · intro k; dsimp; omega

/-- Witness 2: One-sided negative jump + negative drift (aligned).
    With `pi = -1`, `W k = 1 + 2 * k` satisfies `W 0 = 1`, `∀ k, W k ≥ 1`, and `W 1 = 3 > 1`. -/
theorem witness_one_sided_negative :
    let W : Nat → Int := fun k => 1 + 2 * (k : Int)
    let pi : Nat → Int := fun _ => -1
    let dx_no_jump : Int := -1
    let dx_neg_jump : Int := -2
    W 0 = 1 ∧
    (∀ k : Nat, 1 ≤ W k) ∧
    (∀ k : Nat, 1 ≤ W k + pi k * dx_no_jump) ∧
    (∀ k : Nat, 1 ≤ W k + pi k * dx_neg_jump) ∧
    W 1 > 1 := by
  refine ⟨by decide, ?_, ?_, ?_, by decide⟩
  · intro k; dsimp; omega
  · intro k; dsimp; omega
  · intro k; dsimp; omega

/-- Witness 3: Positive initial cushion `η = 1` with bounded symmetric jumps `{-2, +2}`
    and drift `+1` (exact match to `results.json` row `M = 2` of `unbounded_jump_sweep_eta1`).
    Scaled position `pi = 1` survives all three branches and reaches `Y_up = 4 > 1`. -/
theorem witness_positive_cushion_bounded_sym :
    let Y : Int := 1
    let pi : Int := 1
    let drift : Int := 1
    let j_down : Int := -2
    let j_up : Int := 2
    0 ≤ Y + pi * drift ∧
    0 ≤ Y + pi * (drift + j_down) ∧
    0 ≤ Y + pi * (drift + j_up) ∧
    Y + pi * (drift + j_up) = 4 ∧
    pi ≠ 0 := by
  decide

/-- Witness 4: One-sided opposing jump (`jump = -2` with `drift = +1`).
    Because `dx_min = drift + jump = -1 < 0 < 1 = drift = dx_max`,
    zero-cushion survival forces `pi = 0`! -/
theorem witness_one_sided_opposing_no_ia :
    ∀ pi : Int, 0 ≤ pi * (-1) ∧ 0 ≤ pi * 1 → pi = 0 := by
  intro pi h
  exact (sharp_two_sided_iff (dx_min := -1) (dx_max := 1) (by decide)).mpr (by decide) pi h

end KK2007Remark317
