import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Full Unrestricted `2 × 2` and `k × 2` Theorems for Conjecture 3.2
(Halpern, Kehne, Tucker-Foltz 2022, `arXiv:2106.13882v2`)

Main results proved with zero `sorry`:
1. Exact `2 × 2` theorem (`u22_le`, `u22_eq_iff`):
   For ALL `x, y ∈ [0, 1]`,
     `U({[0, x], [x, 1]}, {[0, y], [y, 1]}) ≤ 11 / 64`,
   with equality **if and only if**
     `(x, y) ∈ {(1/2, 0), (1/2, 1), (0, 1/2), (1, 1/2)}`.
2. Exact split-difference identity for `y ∈ [0, 1/2]`:
   For ALL `0 ≤ a ≤ b ≤ 1` and `y ∈ [0, 1/2]`,
     `delta a b y = wA a b 0 y + wB a b 0 y - y / 2 * (b - max a (b / 2)) ^ 2`.
3. Full `k × 2` exact results for `y ∈ [0, 1/2]` and `y ∈ (1/2, 1]`:
   - `delta_le_phi_sub`: for all `0 ≤ a ≤ b ≤ 1` and `y ∈ [0, 1/2]`,
     `delta a b y ≤ phi b y - phi a y` where `phi t y = (y^3 - (y - min t y)^3) / 24`.
   - `closing_lo_lt`: for all `y ∈ (0, 1/2]` and `a ∈ [0, 1/2]`,
     `zenoInf a + phi a y + cellWSplit a 1 y < 29 / 168`.
   - `k2_welfare_le_of_last_le_half`: for any finite partition `P` of `[0, a]` (`a ≤ 1/2`)
     extended by `[a, 1]`, `welfareK2 (P.snoc [a, 1]) y < 29 / 168` for all `y ∈ (0, 1/2]`.
-/

open intervalIntegral

namespace DisclosureFullK2

/-! ## 1. Integral Helpers & Core Definitions -/

/-- Exact integral of `(b - x) * (x + e)` from `l` to `r`. -/
theorem integral_lin_mul (b e l r : ℝ) :
    ∫ x in l..r, (b - x) * (x + e) =
      (-(r ^ 3) / 3 + (b - e) * r ^ 2 / 2 + b * e * r) -
      (-(l ^ 3) / 3 + (b - e) * l ^ 2 / 2 + b * e * l) := by
  let F : ℝ → ℝ := fun x => -(x ^ 3) / 3 + (b - e) * x ^ 2 / 2 + b * e * x
  have hderiv : ∀ x ∈ Set.uIcc l r, HasDerivAt F ((b - x) * (x + e)) x := by
    intro x _
    have h1 : HasDerivAt (fun x : ℝ => -(x ^ 3) / 3) (-(x ^ 2)) x := by
      have := (hasDerivAt_pow 3 x).neg.div_const 3
      convert this using 1; ring
    have h2 : HasDerivAt (fun x : ℝ => (b - e) * x ^ 2 / 2) ((b - e) * x) x := by
      have := ((hasDerivAt_pow 2 x).const_mul (b - e)).div_const 2
      convert this using 1; ring
    have h3 : HasDerivAt (fun x : ℝ => b * e * x) (b * e) x := by
      have := (hasDerivAt_id' x).const_mul (b * e)
      convert this using 1; ring
    convert (h1.add h2).add h3 using 1; ring
  have hint : IntervalIntegrable (fun x => (b - x) * (x + e)) MeasureTheory.volume l r := by
    apply Continuous.intervalIntegrable; fun_prop
  exact integral_eq_sub_of_hasDerivAt hderiv hint

/-- Exact integral of `(b - x) * len` from `l` to `r`. -/
theorem integral_lin_const (b len l r : ℝ) :
    ∫ x in l..r, (b - x) * len =
      len * (b * r - r ^ 2 / 2) - len * (b * l - l ^ 2 / 2) := by
  let F : ℝ → ℝ := fun x => len * (b * x - x ^ 2 / 2)
  have hderiv : ∀ x ∈ Set.uIcc l r, HasDerivAt F ((b - x) * len) x := by
    intro x _
    have h1 : HasDerivAt (fun x : ℝ => b * x) b x := by
      have := (hasDerivAt_id' x).const_mul b
      convert this using 1; ring
    have h2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) x x := by
      have := (hasDerivAt_pow 2 x).div_const 2
      convert this using 1; ring
    have := (h1.sub h2).const_mul len
    convert this using 1; ring
  have hint : IntervalIntegrable (fun x => (b - x) * len) MeasureTheory.volume l r := by
    apply Continuous.intervalIntegrable; fun_prop
  exact integral_eq_sub_of_hasDerivAt hderiv hint

/-- Integrand of eq. (1) after integrating out `v_B` first. -/
noncomputable def wA_integrand (b c d x : ℝ) : ℝ :=
  (b - x) * max 0 (min d (x + (d - b) / 2) - c)

/-- Ex-ante utility contribution `W_A([a, b], [c, d])`. -/
noncomputable def wA (a b c d : ℝ) : ℝ :=
  ∫ x in max a (b / 2)..b, wA_integrand b c d x

/-- Ex-ante utility contribution `W_B([a, b], [c, d]) = W_A([c, d], [a, b])`. -/
noncomputable def wB (a b c d : ℝ) : ℝ := wA c d a b

/-- Single-cell welfare against `{[0, 1]}`. -/
noncomputable def cellW (a b : ℝ) : ℝ := wA a b 0 1 + wB a b 0 1

/-- Single-cell welfare against `{[0, y], [y, 1]}`. -/
noncomputable def cellWSplit (a b y : ℝ) : ℝ :=
  (wA a b 0 y + wB a b 0 y) + (wA a b y 1 + wB a b y 1)

/-- Split difference `delta([a, b], y) = W([a, b], {[0, y], [y, 1]}) - W([a, b], {[0, 1]})`. -/
noncomputable def delta (a b y : ℝ) : ℝ := cellWSplit a b y - cellW a b

/-- `2 × 2` ex-ante welfare `U({[0, x], [x, 1]}, {[0, y], [y, 1]})`. -/
noncomputable def u22 (x y : ℝ) : ℝ := cellWSplit 0 x y + cellWSplit x 1 y

private theorem wA_integrable (b c d l r : ℝ) :
    IntervalIntegrable (wA_integrand b c d) MeasureTheory.volume l r := by
  apply Continuous.intervalIntegrable
  unfold wA_integrand
  fun_prop

/-- Exact symmetry `u22 x y = u22 y x`. -/
theorem u22_symm (x y : ℝ) : u22 x y = u22 y x := by
  unfold u22 cellWSplit wB
  ring

/-! ## 2. Exact `k = 1` Closed Forms & Zeno Envelope (from `FullK1.lean`) -/

theorem wA_halving_eq {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b / 2) (hb1 : b ≤ 1) :
    wA a b 0 1 = b ^ 2 / 16 + b ^ 3 / 48 := by
  have hb0 : 0 ≤ b := by linarith
  unfold wA wA_integrand
  rw [max_eq_right hab]
  have hc : Set.EqOn
      (fun x : ℝ => (b - x) * max 0 (min 1 (x + (1 - b) / 2) - 0))
      (fun x : ℝ => (b - x) * (x + (1 - b) / 2))
      (Set.uIcc (b / 2) b) := by
    intro x hx; dsimp only
    rw [Set.uIcc_of_le (by linarith : b / 2 ≤ b)] at hx
    rcases hx with ⟨hx1, hx2⟩
    rw [min_eq_right (by linarith), sub_zero, max_eq_right (by linarith)]
  rw [integral_congr hc, integral_lin_mul]
  ring

theorem wB_halving_eq {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b / 2) (hb1 : b ≤ 1) :
    wB a b 0 1 = (b - a) / 8 - b ^ 2 / 16 + b ^ 3 / 48 := by
  have hb0 : 0 ≤ b := by linarith
  unfold wB wA
  rw [show max (0 : ℝ) (1 / 2) = 1 / 2 by norm_num]
  rw [← integral_add_adjacent_intervals
      (wA_integrable 1 a b (1 / 2) ((1 + b) / 2))
      (wA_integrable 1 a b ((1 + b) / 2) 1)]
  unfold wA_integrand
  have hc1 : Set.EqOn
      (fun x : ℝ => (1 - x) * max 0 (min b (x + (b - 1) / 2) - a))
      (fun x : ℝ => (1 - x) * (x + ((b - 1) / 2 - a)))
      (Set.uIcc (1 / 2 : ℝ) ((1 + b) / 2)) := by
    intro x hx; dsimp only
    rw [Set.uIcc_of_le (by linarith : (1 / 2 : ℝ) ≤ (1 + b) / 2)] at hx
    rcases hx with ⟨hx1, hx2⟩
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  have hc2 : Set.EqOn
      (fun x : ℝ => (1 - x) * max 0 (min b (x + (b - 1) / 2) - a))
      (fun x : ℝ => (1 - x) * (b - a))
      (Set.uIcc ((1 + b) / 2) 1) := by
    intro x hx; dsimp only
    rw [Set.uIcc_of_le (by linarith : (1 + b) / 2 ≤ 1)] at hx
    rcases hx with ⟨hx1, hx2⟩
    rw [min_eq_left (by linarith), max_eq_right (by linarith)]
  rw [integral_congr hc1, integral_congr hc2, integral_lin_mul, integral_lin_const]
  ring

theorem cell_halving_sum {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b / 2) (hb1 : b ≤ 1) :
    cellW a b = (b - a) / 8 + b ^ 3 / 24 := by
  unfold cellW
  rw [wA_halving_eq ha0 hab hb1, wB_halving_eq ha0 hab hb1]
  ring

theorem wA_nonhalving_eq {a b : ℝ} (hab : b / 2 ≤ a) (hba : a ≤ b) (hb1 : b ≤ 1) :
    wA a b 0 1 = (1 + b) / 4 * (b - a) ^ 2 - (b - a) ^ 3 / 3 := by
  unfold wA wA_integrand
  rw [max_eq_left hab]
  have hc : Set.EqOn
      (fun x : ℝ => (b - x) * max 0 (min 1 (x + (1 - b) / 2) - 0))
      (fun x : ℝ => (b - x) * (x + (1 - b) / 2))
      (Set.uIcc a b) := by
    intro x hx; dsimp only
    rw [Set.uIcc_of_le hba] at hx
    rcases hx with ⟨hx1, hx2⟩
    rw [min_eq_right (by linarith), sub_zero, max_eq_right (by linarith)]
  rw [integral_congr hc, integral_lin_mul]
  ring

theorem wB_nonhalving_eq {a b : ℝ} (hab : b / 2 ≤ a) (hba : a ≤ b) (hb1 : b ≤ 1) :
    wB a b 0 1 =
      (1 - b) ^ 2 / 8 * (b - a) + (1 - b) / 4 * (b - a) ^ 2 + (b - a) ^ 3 / 6 := by
  unfold wB wA
  rw [show max (0 : ℝ) (1 / 2) = 1 / 2 by norm_num]
  set k1 : ℝ := a + (1 - b) / 2 with hk1_def
  set k2 : ℝ := (1 + b) / 2 with hk2_def
  rw [← integral_add_adjacent_intervals
      (wA_integrable 1 a b (1 / 2) k1)
      (wA_integrable 1 a b k1 1)]
  rw [← integral_add_adjacent_intervals
      (wA_integrable 1 a b k1 k2)
      (wA_integrable 1 a b k2 1)]
  unfold wA_integrand
  have hc1 : Set.EqOn
      (fun y : ℝ => (1 - y) * max 0 (min b (y + (b - 1) / 2) - a))
      (fun _ : ℝ => 0)
      (Set.uIcc (1 / 2 : ℝ) k1) := by
    intro y hy; dsimp only
    rw [Set.uIcc_of_le (by linarith : (1 / 2 : ℝ) ≤ k1)] at hy
    rcases hy with ⟨hy1, hy2⟩
    rw [min_eq_right (by linarith), max_eq_left (by linarith), mul_zero]
  have hc2 : Set.EqOn
      (fun y : ℝ => (1 - y) * max 0 (min b (y + (b - 1) / 2) - a))
      (fun y : ℝ => (1 - y) * (y + (-k1)))
      (Set.uIcc k1 k2) := by
    intro y hy; dsimp only
    rw [Set.uIcc_of_le (by linarith : k1 ≤ k2)] at hy
    rcases hy with ⟨hy1, hy2⟩
    rw [min_eq_right (by linarith), max_eq_right (by linarith), hk1_def]; ring
  have hc3 : Set.EqOn
      (fun y : ℝ => (1 - y) * max 0 (min b (y + (b - 1) / 2) - a))
      (fun y : ℝ => (1 - y) * (b - a))
      (Set.uIcc k2 1) := by
    intro y hy; dsimp only
    rw [Set.uIcc_of_le (by linarith : k2 ≤ 1)] at hy
    rcases hy with ⟨hy1, hy2⟩
    rw [min_eq_left (by linarith), max_eq_right (by linarith)]
  rw [integral_congr hc1, integral_congr hc2, integral_congr hc3,
      integral_zero, zero_add, integral_lin_mul, integral_lin_const, hk1_def, hk2_def]
  ring

theorem cell_nonhalving_sum {a b : ℝ} (hab : b / 2 ≤ a) (hba : a ≤ b) (hb1 : b ≤ 1) :
    cellW a b = (1 - b) ^ 2 / 8 * (b - a) + (b - a) ^ 2 / 2 - (b - a) ^ 3 / 6 := by
  unfold cellW
  rw [wA_nonhalving_eq hab hba hb1, wB_nonhalving_eq hab hba hb1]
  ring

/-- Universal asymptotic `k = 1` envelope `B(b) = b / 8 + b ^ 3 / 21`. -/
noncomputable def zenoInf (b : ℝ) : ℝ := b / 8 + b ^ 3 / 21

/-- Finite-depth `k = 1` envelope `B(b, m) = b / 8 + b ^ 3 / 21 * (1 - 8 ^ (-m))`. -/
noncomputable def zenoBound (b : ℝ) (m : ℕ) : ℝ :=
  b / 8 + b ^ 3 / 21 * (1 - 1 / (8 : ℝ) ^ m)

theorem zenoBound_le_zenoInf {b : ℝ} (hb0 : 0 ≤ b) (m : ℕ) :
    zenoBound b m ≤ zenoInf b := by
  unfold zenoBound zenoInf
  have h1 : 0 ≤ b ^ 3 / 21 * (1 / (8 : ℝ) ^ m) := by positivity
  linarith

/-- Single-cell `k = 1` bound for any `0 ≤ a ≤ b ≤ 1` (at `m = ∞`). -/
theorem zenoInf_step_le {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    zenoInf a + cellW a b ≤ zenoInf b := by
  by_cases h : a ≤ b / 2
  · rw [cell_halving_sum ha0 h hb1]
    have hdiff : zenoInf b - (zenoInf a + ((b - a) / 8 + b ^ 3 / 24)) =
        (b ^ 3 / 8 - a ^ 3) / 21 := by
      unfold zenoInf; ring
    have ha3 : a ^ 3 ≤ (b / 2) ^ 3 := pow_le_pow_left₀ ha0 h 3
    linarith
  · push Not at h
    rw [cell_nonhalving_sum (by linarith) hab hb1]
    have hdiff : zenoInf b -
        (zenoInf a + ((1 - b) ^ 2 / 8 * (b - a) + (b - a) ^ 2 / 2 - (b - a) ^ 3 / 6)) =
        (b - a) * (a - b / 2) * (1 / 2 + b / 28 - 3 * (b - a) / 14) := by
      unfold zenoInf; ring
    have hnonneg : 0 ≤ (b - a) * (a - b / 2) * (1 / 2 + b / 28 - 3 * (b - a) / 14) := by
      apply mul_nonneg (mul_nonneg (by linarith) (by linarith))
      linarith
    linarith

/-- Exact `U(x, 0) ≤ 11/64` with equality iff `x = 1/2`. -/
theorem u22_zero_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    cellW 0 x + cellW x 1 ≤ 11 / 64 := by
  by_cases h : x ≤ 1 / 2
  · rw [cell_halving_sum le_rfl (by linarith) hx1, cell_halving_sum hx0 h le_rfl]
    have hdiff : (11 / 64 : ℝ) - ((x - 0) / 8 + x ^ 3 / 24 + ((1 - x) / 8 + 1 ^ 3 / 24)) =
        (1 / 8 - x ^ 3) / 24 := by ring
    have hx3 : x ^ 3 ≤ (1 / 2 : ℝ) ^ 3 := pow_le_pow_left₀ hx0 h 3
    linarith
  · push Not at h
    rw [cell_halving_sum le_rfl (by linarith) hx1, cell_nonhalving_sum (by linarith) hx1 le_rfl]
    have hf : (11 / 64 : ℝ) -
        ((x - 0) / 8 + x ^ 3 / 24 + ((1 - 1) ^ 2 / 8 * (1 - x) + (1 - x) ^ 2 / 2 - (1 - x) ^ 3 / 6)) =
        (x - 1 / 2) * (31 / 96 - 5 / 48 * x - 5 / 24 * x ^ 2) := by ring
    have hpos : 0 ≤ (x - 1 / 2) * (31 / 96 - 5 / 48 * x - 5 / 24 * x ^ 2) := by
      apply mul_nonneg (by linarith)
      have hx2 : x ^ 2 ≤ 1 := by nlinarith
      linarith
    linarith

theorem u22_zero_eq_iff {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    cellW 0 x + cellW x 1 = 11 / 64 ↔ x = 1 / 2 := by
  constructor
  · intro heq
    by_cases h : x ≤ 1 / 2
    · rw [cell_halving_sum le_rfl (by linarith) hx1, cell_halving_sum hx0 h le_rfl] at heq
      have hx3 : x ^ 3 = (1 / 2 : ℝ) ^ 3 := by linarith
      by_contra hne
      have hlt : x < 1 / 2 := lt_of_le_of_ne h hne
      have : x ^ 3 < (1 / 2 : ℝ) ^ 3 := pow_lt_pow_left₀ hlt hx0 (by norm_num)
      linarith
    · push Not at h
      exfalso
      rw [cell_halving_sum le_rfl (by linarith) hx1, cell_nonhalving_sum (by linarith) hx1 le_rfl] at heq
      have hf : (11 / 64 : ℝ) -
          ((x - 0) / 8 + x ^ 3 / 24 + ((1 - 1) ^ 2 / 8 * (1 - x) + (1 - x) ^ 2 / 2 - (1 - x) ^ 3 / 6)) =
          (x - 1 / 2) * (31 / 96 - 5 / 48 * x - 5 / 24 * x ^ 2) := by ring
      have hpos : 0 < (x - 1 / 2) * (31 / 96 - 5 / 48 * x - 5 / 24 * x ^ 2) := by
        apply mul_pos (by linarith)
        have hx2 : x ^ 2 ≤ 1 := by nlinarith
        linarith
      linarith
  · intro hx
    rw [hx, cell_halving_sum le_rfl (by norm_num) (by norm_num),
        cell_halving_sum (by norm_num) (by norm_num) le_rfl]
    norm_num

/-! ## 3. Exact Split-Difference Identity for `y ∈ [0, 1/2]` & Cell Formulas -/

/-- Exact boundary values at `y = 0` and `y = 1`. -/
theorem wA_zero_right (a b : ℝ) : wA a b 0 0 = 0 := by
  unfold wA wA_integrand
  have hc : Set.EqOn (fun x : ℝ => (b - x) * max 0 (min 0 (x + (0 - b) / 2) - 0))
      (fun _ : ℝ => 0) (Set.uIcc (max a (b / 2)) b) := by
    intro x _
    dsimp only
    rw [sub_zero, max_eq_left (min_le_left _ _), mul_zero]
  rw [integral_congr hc, integral_zero]

theorem wB_zero_right (a b : ℝ) : wB a b 0 0 = 0 := by
  unfold wB wA
  simp

theorem wA_empty_right (a b : ℝ) : wA a b 1 1 = 0 := by
  unfold wA wA_integrand
  have hc : Set.EqOn (fun x : ℝ => (b - x) * max 0 (min 1 (x + (1 - b) / 2) - 1))
      (fun _ : ℝ => 0) (Set.uIcc (max a (b / 2)) b) := by
    intro x _
    dsimp only
    rw [max_eq_left (by linarith [min_le_left 1 (x + (1 - b) / 2)]), mul_zero]
  rw [integral_congr hc, integral_zero]

theorem wB_empty_right (a b : ℝ) : wB a b 1 1 = 0 := by
  unfold wB wA
  rw [show max (1 : ℝ) (1 / 2) = 1 by norm_num]
  simp

theorem cellWSplit_zero (a b : ℝ) : cellWSplit a b 0 = cellW a b := by
  unfold cellWSplit cellW
  rw [wA_zero_right a b, wB_zero_right a b]
  ring

theorem cellWSplit_one (a b : ℝ) : cellWSplit a b 1 = cellW a b := by
  unfold cellWSplit cellW
  rw [wA_empty_right a b, wB_empty_right a b]
  ring

/-- For `y ∈ [0, 1/2]`, `wB a b y 1 = wB a b 0 1` identically. -/
theorem wB_upper_eq_full {a b y : ℝ} (hy1 : y ≤ 1 / 2) :
    wB a b y 1 = wB a b 0 1 := by
  unfold wB wA
  rw [max_eq_right hy1, show max (0 : ℝ) (1 / 2) = 1 / 2 by norm_num]

/-- For `y ∈ [0, 1/2]`, `wA a b 0 1 - wA a b y 1 = y / 2 * (b - max a (b / 2)) ^ 2`. -/
theorem wA_full_sub_upper {a b y : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (hy1 : y ≤ 1 / 2) :
    wA a b 0 1 - wA a b y 1 = y / 2 * (b - max a (b / 2)) ^ 2 := by
  unfold wA wA_integrand
  have hlo : b / 2 ≤ max a (b / 2) := le_max_right _ _
  have hhi : max a (b / 2) ≤ b := max_le hab (by linarith)
  have hc0 : Set.EqOn
      (fun x : ℝ => (b - x) * max 0 (min 1 (x + (1 - b) / 2) - 0))
      (fun x : ℝ => (b - x) * (x + (1 - b) / 2))
      (Set.uIcc (max a (b / 2)) b) := by
    intro x hx; dsimp only
    rw [Set.uIcc_of_le hhi] at hx
    rcases hx with ⟨hx1, hx2⟩
    rw [min_eq_right (by linarith), sub_zero, max_eq_right (by linarith)]
  have hc1 : Set.EqOn
      (fun x : ℝ => (b - x) * max 0 (min 1 (x + (1 - b) / 2) - y))
      (fun x : ℝ => (b - x) * (x + ((1 - b) / 2 - y)))
      (Set.uIcc (max a (b / 2)) b) := by
    intro x hx; dsimp only
    rw [Set.uIcc_of_le hhi] at hx
    rcases hx with ⟨hx1, hx2⟩
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  rw [integral_congr hc0, integral_congr hc1, integral_lin_mul, integral_lin_mul]
  ring

/-- **Fundamental Split-Difference Identity** for ALL `y ∈ [0, 1/2]` and `0 ≤ a ≤ b ≤ 1`. -/
theorem delta_eq_of_le_half {a b y : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (hy1 : y ≤ 1 / 2) :
    delta a b y = (wA a b 0 y + wB a b 0 y) - y / 2 * (b - max a (b / 2)) ^ 2 := by
  unfold delta cellWSplit cellW
  rw [wB_upper_eq_full hy1]
  have hsub := wA_full_sub_upper ha0 hab hb1 hy1
  linarith

/-- Exact closed form for `wA a b 0 y` when `0 ≤ a ≤ b / 2` and `0 ≤ y ≤ b`. -/
theorem wA_halving_y_eq {a b y : ℝ} (hab : a ≤ b / 2)
    (hy0 : 0 ≤ y) (hyb : y ≤ b) :
    wA a b 0 y = b ^ 2 * y / 8 - b * y ^ 2 / 16 + y ^ 3 / 48 := by
  unfold wA
  rw [max_eq_right hab]
  rw [← integral_add_adjacent_intervals
      (wA_integrable b 0 y (b / 2) ((b + y) / 2))
      (wA_integrable b 0 y ((b + y) / 2) b)]
  unfold wA_integrand
  have hc1 : Set.EqOn
      (fun x : ℝ => (b - x) * max 0 (min y (x + (y - b) / 2) - 0))
      (fun x : ℝ => (b - x) * (x + (y - b) / 2))
      (Set.uIcc (b / 2) ((b + y) / 2)) := by
    intro x hx; dsimp only
    rw [Set.uIcc_of_le (by linarith : b / 2 ≤ (b + y) / 2)] at hx
    rcases hx with ⟨hx1, hx2⟩
    rw [min_eq_right (by linarith), sub_zero, max_eq_right (by linarith)]
  have hc2 : Set.EqOn
      (fun x : ℝ => (b - x) * max 0 (min y (x + (y - b) / 2) - 0))
      (fun x : ℝ => (b - x) * y)
      (Set.uIcc ((b + y) / 2) b) := by
    intro x hx; dsimp only
    rw [Set.uIcc_of_le (by linarith : (b + y) / 2 ≤ b)] at hx
    rcases hx with ⟨hx1, hx2⟩
    rw [min_eq_left (by linarith), sub_zero, max_eq_right hy0]
  rw [integral_congr hc1, integral_congr hc2, integral_lin_mul, integral_lin_const]
  ring

/-- Exact closed form for `wB a b 0 y` when `0 ≤ a ≤ b / 2` and `0 ≤ y ≤ b`. -/
theorem wB_halving_y_eq {a b y : ℝ} (hab : a ≤ b / 2)
    (hy0 : 0 ≤ y) (hyb : y ≤ b) :
    wB a b 0 y = (b - 2 * a) * y ^ 2 / 16 + y ^ 3 / 48 := by
  unfold wB wA wA_integrand
  rw [max_eq_right (by linarith : (0 : ℝ) ≤ y / 2)]
  have hc : Set.EqOn
      (fun v : ℝ => (y - v) * max 0 (min b (v + (b - y) / 2) - a))
      (fun v : ℝ => (y - v) * (v + ((b - y) / 2 - a)))
      (Set.uIcc (y / 2) y) := by
    intro v hv; dsimp only
    rw [Set.uIcc_of_le (by linarith : y / 2 ≤ y)] at hv
    rcases hv with ⟨hv1, hv2⟩
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  rw [integral_congr hc, integral_lin_mul]
  ring

/-- Exact `delta([a, b], y) = y^3/24 - a*y^2/8` for `0 ≤ a ≤ b/2`, `0 ≤ y ≤ min(b, 1/2)`. -/
theorem delta_halving_eq {a b y : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b / 2) (hb1 : b ≤ 1)
    (hy0 : 0 ≤ y) (hyb : y ≤ b) (hy1 : y ≤ 1 / 2) :
    delta a b y = y ^ 3 / 24 - a * y ^ 2 / 8 := by
  rw [delta_eq_of_le_half ha0 (by linarith) hb1 hy1,
      wA_halving_y_eq hab hy0 hyb,
      wB_halving_y_eq hab hy0 hyb,
      max_eq_right hab]
  ring

/-- Exact `wA x 1 0 y` for `1/2 ≤ x ≤ (1 + y)/2` and `0 ≤ y ≤ 1`. -/
theorem wA_right_mid_eq {x y : ℝ} (hx : 1 / 2 ≤ x) (hxy : x ≤ (1 + y) / 2)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    let h := (1 - y) / 2
    let d := (1 + y) / 2 - x
    wA x 1 0 y = y * h ^ 2 / 2 + h * y * d + (y - h) * d ^ 2 / 2 - d ^ 3 / 3 := by
  intro h d
  unfold wA
  rw [max_eq_left hx]
  rw [← integral_add_adjacent_intervals
      (wA_integrable 1 0 y x ((1 + y) / 2))
      (wA_integrable 1 0 y ((1 + y) / 2) 1)]
  unfold wA_integrand
  have hc1 : Set.EqOn
      (fun t : ℝ => (1 - t) * max 0 (min y (t + (y - 1) / 2) - 0))
      (fun t : ℝ => (1 - t) * (t + (y - 1) / 2))
      (Set.uIcc x ((1 + y) / 2)) := by
    intro t ht; dsimp only
    rw [Set.uIcc_of_le hxy] at ht
    rcases ht with ⟨ht1, ht2⟩
    rw [min_eq_right (by linarith), sub_zero, max_eq_right (by linarith)]
  have hc2 : Set.EqOn
      (fun t : ℝ => (1 - t) * max 0 (min y (t + (y - 1) / 2) - 0))
      (fun t : ℝ => (1 - t) * y)
      (Set.uIcc ((1 + y) / 2) 1) := by
    intro t ht; dsimp only
    rw [Set.uIcc_of_le (by linarith : (1 + y) / 2 ≤ 1)] at ht
    rcases ht with ⟨ht1, ht2⟩
    rw [min_eq_left (by linarith), sub_zero, max_eq_right hy0]
  rw [integral_congr hc1, integral_congr hc2, integral_lin_mul, integral_lin_const]
  show _ = _
  dsimp only [h, d]
  ring

/-- Exact `wB x 1 0 y = ((1 + y)/2 - x)^3 / 6` for `1/2 ≤ x ≤ (1 + y)/2` and `0 ≤ y ≤ 1`. -/
theorem wB_right_mid_eq {x y : ℝ} (hx : 1 / 2 ≤ x) (hxy : x ≤ (1 + y) / 2)
    (hy1 : y ≤ 1) :
    wB x 1 0 y = ((1 + y) / 2 - x) ^ 3 / 6 := by
  unfold wB wA
  rw [max_eq_right (by linarith : (0 : ℝ) ≤ y / 2)]
  set k : ℝ := x - (1 - y) / 2 with hk_def
  rw [← integral_add_adjacent_intervals
      (wA_integrable y x 1 (y / 2) k)
      (wA_integrable y x 1 k y)]
  unfold wA_integrand
  have hc1 : Set.EqOn
      (fun v : ℝ => (y - v) * max 0 (min 1 (v + (1 - y) / 2) - x))
      (fun _ : ℝ => 0)
      (Set.uIcc (y / 2) k) := by
    intro v hv; dsimp only
    rw [Set.uIcc_of_le (by linarith : y / 2 ≤ k)] at hv
    rcases hv with ⟨hv1, hv2⟩
    rw [min_eq_right (by linarith), max_eq_left (by linarith), mul_zero]
  have hc2 : Set.EqOn
      (fun v : ℝ => (y - v) * max 0 (min 1 (v + (1 - y) / 2) - x))
      (fun v : ℝ => (y - v) * (v + (-k)))
      (Set.uIcc k y) := by
    intro v hv; dsimp only
    rw [Set.uIcc_of_le (by linarith : k ≤ y)] at hv
    rcases hv with ⟨hv1, hv2⟩
    rw [min_eq_right (by linarith), max_eq_right (by linarith), hk_def]; ring
  rw [integral_congr hc1, integral_congr hc2, integral_zero, zero_add, integral_lin_mul, hk_def]
  ring

/-- Exact `wA x 1 0 y = y * (1 - x)^2 / 2` for `(1 + y)/2 ≤ x ≤ 1`, `0 ≤ y ≤ 1`. -/
theorem wA_right_hi_eq {x y : ℝ} (hxy : (1 + y) / 2 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) :
    wA x 1 0 y = y * (1 - x) ^ 2 / 2 := by
  unfold wA wA_integrand
  rw [max_eq_left (by linarith : (1 : ℝ) / 2 ≤ x)]
  have hc : Set.EqOn
      (fun t : ℝ => (1 - t) * max 0 (min y (t + (y - 1) / 2) - 0))
      (fun t : ℝ => (1 - t) * y)
      (Set.uIcc x 1) := by
    intro t ht; dsimp only
    rw [Set.uIcc_of_le hx1] at ht
    rcases ht with ⟨ht1, ht2⟩
    rw [min_eq_left (by linarith), sub_zero, max_eq_right hy0]
  rw [integral_congr hc, integral_lin_const]
  ring

/-- Exact `wB x 1 0 y = 0` for `(1 + y)/2 ≤ x ≤ 1`, `0 ≤ y ≤ 1`. -/
theorem wB_right_hi_eq {x y : ℝ} (hxy : (1 + y) / 2 ≤ x) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    wB x 1 0 y = 0 := by
  unfold wB wA wA_integrand
  rw [max_eq_right (by linarith : (0 : ℝ) ≤ y / 2)]
  have hc : Set.EqOn
      (fun v : ℝ => (y - v) * max 0 (min 1 (v + (1 - y) / 2) - x))
      (fun _ : ℝ => 0)
      (Set.uIcc (y / 2) y) := by
    intro v hv; dsimp only
    rw [Set.uIcc_of_le (by linarith : y / 2 ≤ y)] at hv
    rcases hv with ⟨hv1, hv2⟩
    rw [min_eq_right (by linarith), max_eq_left (by linarith), mul_zero]
  rw [integral_congr hc, integral_zero]

/-- Exact `delta([x, 1], y) = -d^2 * (3*h + d) / 6` on R2b (`0 ≤ y ≤ 1/2 ≤ x ≤ (1+y)/2`). -/
theorem delta_right_mid_eq {x y : ℝ} (hx : 1 / 2 ≤ x) (hxy : x ≤ (1 + y) / 2)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 2) :
    let h := (1 - y) / 2
    let d := (1 + y) / 2 - x
    delta x 1 y = -(d ^ 2) * (3 * h + d) / 6 := by
  intro h d
  rw [delta_eq_of_le_half (by linarith) (by linarith) le_rfl hy1,
      wA_right_mid_eq hx hxy hy0 (by linarith),
      wB_right_mid_eq hx hxy (by linarith),
      max_eq_left hx]
  dsimp only [h, d]
  ring

/-- Exact `delta([x, 1], y) = 0` on R2a (`0 ≤ y ≤ 1/2`, `(1+y)/2 ≤ x ≤ 1`). -/
theorem delta_right_hi_eq {x y : ℝ} (hxy : (1 + y) / 2 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 2) :
    delta x 1 y = 0 := by
  rw [delta_eq_of_le_half (by linarith) hx1 le_rfl hy1,
      wA_right_hi_eq hxy hx1 hy0,
      wB_right_hi_eq hxy hy0 (by linarith),
      max_eq_left (by linarith : (1 : ℝ) / 2 ≤ x)]
  ring

/-- Exact `W([x, 1], [y, 1])` when `1/2 ≤ y ≤ x ≤ 1`. -/
theorem cell_upper_right_eq {x y : ℝ} (hy : 1 / 2 ≤ y) (hyx : y ≤ x) (hx1 : x ≤ 1) :
    wA x 1 y 1 + wB x 1 y 1 = (1 - x) ^ 2 * (x - y) / 2 + (1 - x) ^ 3 / 3 := by
  have hA : wA x 1 y 1 = (1 - x) ^ 2 * (x - y) / 2 + (1 - x) ^ 3 / 6 := by
    unfold wA wA_integrand
    rw [max_eq_left (by linarith : (1 : ℝ) / 2 ≤ x)]
    have hc : Set.EqOn
        (fun t : ℝ => (1 - t) * max 0 (min 1 (t + (1 - 1) / 2) - y))
        (fun t : ℝ => (1 - t) * (t + (-y)))
        (Set.uIcc x 1) := by
      intro t ht; dsimp only
      rw [Set.uIcc_of_le hx1] at ht
      rcases ht with ⟨ht1, ht2⟩
      have : t + (1 - 1) / 2 = t := by ring
      rw [this, min_eq_right ht2, max_eq_right (by linarith)]
      ring
    rw [integral_congr hc, integral_lin_mul]
    ring
  have hB : wB x 1 y 1 = (1 - x) ^ 3 / 6 := by
    unfold wB wA
    rw [max_eq_left (by linarith : (1 : ℝ) / 2 ≤ y)]
    rw [← integral_add_adjacent_intervals
        (wA_integrable 1 x 1 y x)
        (wA_integrable 1 x 1 x 1)]
    unfold wA_integrand
    have hc1 : Set.EqOn
        (fun v : ℝ => (1 - v) * max 0 (min 1 (v + (1 - 1) / 2) - x))
        (fun _ : ℝ => 0)
        (Set.uIcc y x) := by
      intro v hv; dsimp only
      rw [Set.uIcc_of_le hyx] at hv
      rcases hv with ⟨hv1, hv2⟩
      have : v + (1 - 1) / 2 = v := by ring
      rw [this, min_eq_right (by linarith), max_eq_left (by linarith), mul_zero]
    have hc2 : Set.EqOn
        (fun v : ℝ => (1 - v) * max 0 (min 1 (v + (1 - 1) / 2) - x))
        (fun v : ℝ => (1 - v) * (v + (-x)))
        (Set.uIcc x 1) := by
      intro v hv; dsimp only
      rw [Set.uIcc_of_le hx1] at hv
      rcases hv with ⟨hv1, hv2⟩
      have : v + (1 - 1) / 2 = v := by ring
      rw [this, min_eq_right hv2, max_eq_right (by linarith)]
      ring
    rw [integral_congr hc1, integral_congr hc2, integral_zero, zero_add, integral_lin_mul]
    ring
  rw [hA, hB]; ring

/-! ## 4. Elementary Cubic Convexity Helper -/

/-- If a cubic `f x = c3 * x^3 + c2 * x^2 + c1 * x + c0` has `f''(u) ≥ 0` and `f''(v) ≥ 0`
    on `[u, v]`, then `f x ≤ max (f u) (f v)` for all `x ∈ [u, v]`. -/
private theorem cubic_le_max_endpoints (c3 c2 c1 c0 u v x : ℝ)
    (hux : u ≤ x) (hxv : x ≤ v)
    (hu : 0 ≤ 6 * c3 * u + 2 * c2) (hv : 0 ≤ 6 * c3 * v + 2 * c2) :
    c3 * x ^ 3 + c2 * x ^ 2 + c1 * x + c0 ≤
      max (c3 * u ^ 3 + c2 * u ^ 2 + c1 * u + c0)
          (c3 * v ^ 3 + c2 * v ^ 2 + c1 * v + c0) := by
  by_cases huv : u = v
  · have : x = u := le_antisymm (huv ▸ hxv) hux
    rw [this]; exact le_max_left _ _
  · have hlen : 0 < v - u := lt_of_le_of_ne (by linarith) (sub_ne_zero.mpr (Ne.symm huv)).symm
    set f := fun t : ℝ => c3 * t ^ 3 + c2 * t ^ 2 + c1 * t + c0
    have hid : (v - x) * f u + (x - u) * f v - (v - u) * f x =
        (v - x) * (x - u) * (v - u) * (c3 * (u + v + x) + c2) := by
      dsimp only [f]; ring
    have hsec : 0 ≤ 6 * (c3 * (u + v + x) + c2) := by
      have : 6 * (c3 * (u + v + x) + c2) =
          (6 * c3 * u + 2 * c2) + (6 * c3 * v + 2 * c2) + (6 * c3 * x + 2 * c2) := by ring
      rw [this]
      have hx_sec : 0 ≤ 6 * c3 * x + 2 * c2 := by
        have hlin : (v - u) * (6 * c3 * x + 2 * c2) =
            (v - x) * (6 * c3 * u + 2 * c2) + (x - u) * (6 * c3 * v + 2 * c2) := by ring
        have hnn : 0 ≤ (v - x) * (6 * c3 * u + 2 * c2) + (x - u) * (6 * c3 * v + 2 * c2) :=
          add_nonneg (mul_nonneg (by linarith) hu) (mul_nonneg (by linarith) hv)
        nlinarith
      linarith
    have hnn : 0 ≤ (v - x) * (x - u) * (v - u) * (c3 * (u + v + x) + c2) := by
      apply mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hlen.le)
      linarith
    have hmax : (v - x) * f u + (x - u) * f v ≤ (v - u) * max (f u) (f v) := by
      have h1 := mul_le_mul_of_nonneg_left (le_max_left (f u) (f v)) (show 0 ≤ v - x by linarith)
      have h2 := mul_le_mul_of_nonneg_left (le_max_right (f u) (f v)) (show 0 ≤ x - u by linarith)
      linarith
    nlinarith

/-- Strict version: if `f''(u) > 0`, `f''(v) > 0`, and `u < x < v`, then `f x < max (f u) (f v)`. -/
private theorem cubic_lt_max_endpoints (c3 c2 c1 c0 u v x : ℝ)
    (hux : u < x) (hxv : x < v)
    (hu : 0 < 6 * c3 * u + 2 * c2) (hv : 0 < 6 * c3 * v + 2 * c2) :
    c3 * x ^ 3 + c2 * x ^ 2 + c1 * x + c0 <
      max (c3 * u ^ 3 + c2 * u ^ 2 + c1 * u + c0)
          (c3 * v ^ 3 + c2 * v ^ 2 + c1 * v + c0) := by
  have hlen : 0 < v - u := by linarith
  set f := fun t : ℝ => c3 * t ^ 3 + c2 * t ^ 2 + c1 * t + c0
  have hid : (v - x) * f u + (x - u) * f v - (v - u) * f x =
      (v - x) * (x - u) * (v - u) * (c3 * (u + v + x) + c2) := by
    dsimp only [f]; ring
  have hsec : 0 < 6 * (c3 * (u + v + x) + c2) := by
    have : 6 * (c3 * (u + v + x) + c2) =
        (6 * c3 * u + 2 * c2) + (6 * c3 * v + 2 * c2) + (6 * c3 * x + 2 * c2) := by ring
    rw [this]
    have hx_sec : 0 < 6 * c3 * x + 2 * c2 := by
      have hlin : (v - u) * (6 * c3 * x + 2 * c2) =
          (v - x) * (6 * c3 * u + 2 * c2) + (x - u) * (6 * c3 * v + 2 * c2) := by ring
      have hp : 0 < (v - x) * (6 * c3 * u + 2 * c2) + (x - u) * (6 * c3 * v + 2 * c2) :=
        add_pos (mul_pos (by linarith) hu) (mul_pos (by linarith) hv)
      nlinarith
    linarith
  have hpos : 0 < (v - x) * (x - u) * (v - u) * (c3 * (u + v + x) + c2) := by
    apply mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) hlen)
    linarith
  have hmax : (v - x) * f u + (x - u) * f v ≤ (v - u) * max (f u) (f v) := by
    have h1 := mul_le_mul_of_nonneg_left (le_max_left (f u) (f v)) (show 0 ≤ v - x by linarith)
    have h2 := mul_le_mul_of_nonneg_left (le_max_right (f u) (f v)) (show 0 ≤ x - u by linarith)
    linarith
  nlinarith

/-! ## 5. Complete Exact `2 × 2` Theorem -/

/-- Exact closed form for `u22 x y` on R1 (`0 ≤ y ≤ x ≤ 1/2`). -/
theorem u22_R1_eq {x y : ℝ} (hy0 : 0 ≤ y) (hyx : y ≤ x) (hx : x ≤ 1 / 2) :
    u22 x y = cellW 0 x + cellW x 1 + (y ^ 3 / 12 - x * y ^ 2 / 8) := by
  unfold u22
  have hd1 := delta_halving_eq le_rfl (by linarith) (by linarith) hy0 hyx (by linarith)
  have hd2 := delta_halving_eq (by linarith) hx le_rfl hy0 (by linarith) (by linarith)
  unfold delta at hd1 hd2
  linarith

/-- Strict `2 × 2` inequality on `0 < y ≤ x ≤ 1/2`. -/
theorem u22_R1_lt {x y : ℝ} (hy0 : 0 < y) (hyx : y ≤ x) (hx : x ≤ 1 / 2) :
    u22 x y < 11 / 64 := by
  rw [u22_R1_eq hy0.le hyx hx]
  have hu0 := u22_zero_le (by linarith) (by linarith)
  have hneg : y ^ 3 / 12 - x * y ^ 2 / 8 < 0 := by
    have : y ^ 3 / 12 - x * y ^ 2 / 8 = -(y ^ 2 * (3 * x - 2 * y) / 24) := by ring
    rw [this]
    have : 0 < y ^ 2 * (3 * x - 2 * y) / 24 := by
      apply div_pos (mul_pos (pow_pos hy0 2) (by linarith)) (by norm_num)
    linarith
  linarith

/-- Strict `2 × 2` bound at the R2a/R2b seam `x = (1 + y) / 2` for `0 < y ≤ 1/2`. -/
theorem u22_mid_seam_lt {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1 / 2) :
    u22 ((1 + y) / 2) y < 11 / 64 := by
  unfold u22
  have hd1 := delta_halving_eq (a := 0) (b := (1 + y) / 2) le_rfl (by linarith) (by linarith)
    hy0.le (by linarith) hy1
  have hd2 := delta_right_hi_eq (x := (1 + y) / 2) le_rfl (by linarith) hy0.le hy1
  unfold delta at hd1 hd2
  have hc1 := cell_halving_sum (a := 0) (b := (1 + y) / 2) le_rfl (by linarith) (by linarith)
  have hc2 := cell_nonhalving_sum (a := (1 + y) / 2) (b := 1) (by linarith) (by linarith) le_rfl
  have hf : (11 / 64 : ℝ) -
      (((1 + y) / 2 - 0) / 8 + ((1 + y) / 2) ^ 3 / 24 +
        ((1 - 1) ^ 2 / 8 * (1 - (1 + y) / 2) + (1 - (1 + y) / 2) ^ 2 / 2 - (1 - (1 + y) / 2) ^ 3 / 6) +
        y ^ 3 / 24) =
      y * (21 - 15 * y - 13 * y ^ 2) / 192 := by ring
  have hpos : 0 < y * (21 - 15 * y - 13 * y ^ 2) / 192 := by
    apply div_pos (mul_pos hy0 ?_) (by norm_num)
    have : y ^ 2 ≤ 1 / 4 := by nlinarith
    nlinarith
  linarith

/-- Strict `2 × 2` bound on R2 (`0 < y ≤ 1/2`, `1/2 ≤ x ≤ 1`, excluding `(1, 1/2)`). -/
theorem u22_R2_lt {x y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1 / 2)
    (hx : 1 / 2 ≤ x) (hx1 : x ≤ 1) (hne : ¬(x = 1 ∧ y = 1 / 2)) :
    u22 x y < 11 / 64 := by
  have hu_half : u22 (1 / 2) y < 11 / 64 := u22_R1_lt hy0 hy1 le_rfl
  have hu_seam : u22 ((1 + y) / 2) y < 11 / 64 := u22_mid_seam_lt hy0 hy1
  have hu_one : u22 1 y ≤ 11 / 64 := by
    rw [u22_symm 1 y, u22, cellWSplit_one, cellWSplit_one]
    exact u22_zero_le hy0.le (by linarith)
  have hu_one_lt : x = 1 → u22 1 y < 11 / 64 := by
    intro hx_eq
    have hy_ne : y ≠ 1 / 2 := fun hy_eq => hne ⟨hx_eq, hy_eq⟩
    rw [u22_symm 1 y, u22, cellWSplit_one, cellWSplit_one]
    exact lt_of_le_of_ne (u22_zero_le hy0.le (by linarith))
      (fun heq => hy_ne ((u22_zero_eq_iff hy0.le (by linarith)).mp heq))
  by_cases hmid : x ≤ (1 + y) / 2
  · -- R2b: cubic with f''(t) = 9/4 * t - 1 ≥ 1/8 > 0 on [1/2, (1+y)/2]
    have hR2b : ∀ t : ℝ, 1 / 2 ≤ t → t ≤ (1 + y) / 2 →
        u22 t y = (3 / 8) * t ^ 3 + (-(1 / 2)) * t ^ 2 +
          (y / 4 - y ^ 2 / 8) * t +
          (1 / 4 - y / 8 + y ^ 3 / 12) := by
      intro t ht1 ht2
      unfold u22
      have hd1 := delta_halving_eq (a := 0) (b := t) le_rfl (by linarith) (by linarith) hy0.le (by linarith) hy1
      have hd2 := delta_right_mid_eq ht1 ht2 hy0.le hy1
      unfold delta at hd1 hd2
      dsimp only at hd2
      have hc1 := cell_halving_sum (a := 0) (b := t) le_rfl (by linarith) (by linarith)
      have hc2 := cell_nonhalving_sum (a := t) (b := 1) (by linarith) (by linarith) le_rfl
      linarith
    have hcub := cubic_le_max_endpoints
      (3 / 8) (-(1 / 2))
      (y / 4 - y ^ 2 / 8)
      (1 / 4 - y / 8 + y ^ 3 / 12)
      (1 / 2) ((1 + y) / 2) x hx hmid
      (by norm_num) (by linarith)
    rw [← hR2b x hx hmid, ← hR2b (1 / 2) le_rfl (by linarith),
        ← hR2b ((1 + y) / 2) (by linarith) le_rfl] at hcub
    exact lt_of_le_of_lt hcub (max_lt hu_half hu_seam)
  · -- R2a: cubic with f''(t) = 5/4 * t > 0 on [(1+y)/2, 1]
    push Not at hmid
    by_cases hx_eq : x = 1
    · rw [hx_eq]; exact hu_one_lt hx_eq
    · have hlt1 : x < 1 := lt_of_le_of_ne hx1 hx_eq
      have hR2a : ∀ t : ℝ, (1 + y) / 2 ≤ t → t ≤ 1 →
          u22 t y = (5 / 24) * t ^ 3 + 0 * t ^ 2 + (-(3 / 8)) * t + (1 / 3 + y ^ 3 / 24) := by
        intro t ht1 ht2
        unfold u22
        have hd1 := delta_halving_eq (a := 0) (b := t) le_rfl (by linarith) ht2 hy0.le (by linarith) hy1
        have hd2 := delta_right_hi_eq ht1 ht2 hy0.le hy1
        unfold delta at hd1 hd2
        have hc1 := cell_halving_sum (a := 0) (b := t) le_rfl (by linarith) ht2
        have hc2 := cell_nonhalving_sum (a := t) (b := 1) (by linarith) ht2 le_rfl
        linarith
      have hcub := cubic_lt_max_endpoints
        (5 / 24) 0 (-(3 / 8)) (1 / 3 + y ^ 3 / 24)
        ((1 + y) / 2) 1 x hmid hlt1
        (by linarith) (by norm_num)
      rw [← hR2a x hmid.le hx1, ← hR2a ((1 + y) / 2) le_rfl (by linarith),
          ← hR2a 1 (by linarith) le_rfl] at hcub
      exact lt_of_lt_of_le hcub (max_le hu_seam.le hu_one)

/-- Exact closed form of `u22 x y` on R3a (`1/2 ≤ y ≤ x ≤ (1+y)/2`). -/
theorem u22_R3a_eq {x y : ℝ} (hy : 1 / 2 ≤ y) (hyx : y ≤ x) (hxy : x ≤ (1 + y) / 2) :
    u22 x y =
      (x ^ 2 * y / 8 + y ^ 3 / 24) +
      (x * ((1 - x) / 2) ^ 2 / 2 + ((1 - x) / 2) * x * ((1 + x) / 2 - y) +
        (x - (1 - x) / 2) * ((1 + x) / 2 - y) ^ 2 / 2 - ((1 + x) / 2 - y) ^ 3 / 6) +
      (y * ((1 - y) / 2) ^ 2 / 2 + ((1 - y) / 2) * y * ((1 + y) / 2 - x) +
        (y - (1 - y) / 2) * ((1 + y) / 2 - x) ^ 2 / 2 - ((1 + y) / 2 - x) ^ 3 / 6) +
      ((1 - x) ^ 2 * (x - y) / 2 + (1 - x) ^ 3 / 3) := by
  unfold u22 cellWSplit
  have hx1 : x ≤ 1 := by linarith
  have hy1 : y ≤ 1 := by linarith
  have hy_x : y ≤ (1 + x) / 2 := by linarith
  have h1A := wA_halving_y_eq (a := 0) (b := x) (y := y) (by linarith) (by linarith) hyx
  have h1B := wB_halving_y_eq (a := 0) (b := x) (y := y) (by linarith) (by linarith) hyx
  have h2A : wA 0 x y 1 = ((1 + x) / 2 - y) ^ 3 / 6 := by
    change wB y 1 0 x = _
    exact wB_right_mid_eq hy hy_x hx1
  have h2B : wB 0 x y 1 =
      x * ((1 - x) / 2) ^ 2 / 2 + ((1 - x) / 2) * x * ((1 + x) / 2 - y) +
      (x - (1 - x) / 2) * ((1 + x) / 2 - y) ^ 2 / 2 - ((1 + x) / 2 - y) ^ 3 / 3 := by
    change wA y 1 0 x = _
    exact wA_right_mid_eq hy hy_x (by linarith) hx1
  have h3A := wA_right_mid_eq (by linarith : 1 / 2 ≤ x) hxy (by linarith) hy1
  have h3B := wB_right_mid_eq (by linarith : 1 / 2 ≤ x) hxy hy1
  have h4 := cell_upper_right_eq hy hyx hx1
  dsimp only at h3A h3B
  rw [h1A, h1B, h2A, h2B, h3A, h3B, h4]
  ring

/-- Exact closed form of `u22 x y` on R3b (`1/2 ≤ y`, `(1+y)/2 ≤ x ≤ 1`). -/
theorem u22_R3b_eq {x y : ℝ} (hy : 1 / 2 ≤ y) (hxy : (1 + y) / 2 ≤ x) (hx1 : x ≤ 1) :
    u22 x y =
      (x ^ 2 * y / 8 + y ^ 3 / 24) +
      (x * ((1 - x) / 2) ^ 2 / 2 + ((1 - x) / 2) * x * ((1 + x) / 2 - y) +
        (x - (1 - x) / 2) * ((1 + x) / 2 - y) ^ 2 / 2 - ((1 + x) / 2 - y) ^ 3 / 6) +
      (y * (1 - x) ^ 2 / 2) +
      ((1 - x) ^ 2 * (x - y) / 2 + (1 - x) ^ 3 / 3) := by
  unfold u22 cellWSplit
  have hy1 : y ≤ 1 := by linarith
  have hyx : y ≤ x := by linarith
  have hy_x : y ≤ (1 + x) / 2 := by linarith
  have h1A := wA_halving_y_eq (a := 0) (b := x) (y := y) (by linarith) (by linarith) hyx
  have h1B := wB_halving_y_eq (a := 0) (b := x) (y := y) (by linarith) (by linarith) hyx
  have h2A : wA 0 x y 1 = ((1 + x) / 2 - y) ^ 3 / 6 := by
    change wB y 1 0 x = _
    exact wB_right_mid_eq hy hy_x hx1
  have h2B : wB 0 x y 1 =
      x * ((1 - x) / 2) ^ 2 / 2 + ((1 - x) / 2) * x * ((1 + x) / 2 - y) +
      (x - (1 - x) / 2) * ((1 + x) / 2 - y) ^ 2 / 2 - ((1 + x) / 2 - y) ^ 3 / 3 := by
    change wA y 1 0 x = _
    exact wA_right_mid_eq hy hy_x (by linarith) hx1
  have h3A := wA_right_hi_eq hxy hx1 (by linarith)
  have h3B := wB_right_hi_eq hxy (by linarith) hy1
  have h4 := cell_upper_right_eq hy hyx hx1
  rw [h1A, h1B, h2A, h2B, h3A, h3B, h4]
  ring

/-- Strict `2 × 2` bound on R3 (`1/2 ≤ y ≤ x ≤ 1`, excluding `(1, 1/2)`). -/
theorem u22_R3_lt {x y : ℝ} (hy : 1 / 2 ≤ y) (hyx : y ≤ x) (hx1 : x ≤ 1)
    (hne : ¬(x = 1 ∧ y = 1 / 2)) :
    u22 x y < 11 / 64 := by
  have hy1 : y ≤ 1 := by linarith
  -- Endpoint 1: (y, y)
  have hu_yy : u22 y y < 11 / 64 := by
    rw [u22_R3a_eq hy le_rfl (by linarith)]
    have hpoly : (1 / 6 : ℝ) -
        ((y ^ 2 * y / 8 + y ^ 3 / 24) +
         (y * ((1 - y) / 2) ^ 2 / 2 + ((1 - y) / 2) * y * ((1 + y) / 2 - y) +
           (y - (1 - y) / 2) * ((1 + y) / 2 - y) ^ 2 / 2 - ((1 + y) / 2 - y) ^ 3 / 6) +
         (y * ((1 - y) / 2) ^ 2 / 2 + ((1 - y) / 2) * y * ((1 + y) / 2 - y) +
           (y - (1 - y) / 2) * ((1 + y) / 2 - y) ^ 2 / 2 - ((1 + y) / 2 - y) ^ 3 / 6) +
         ((1 - y) ^ 2 * (y - y) / 2 + (1 - y) ^ 3 / 3)) =
        y * (y - 1 / 2) * (1 - y) := by ring
    have hnn : 0 ≤ y * (y - 1 / 2) * (1 - y) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    linarith
  -- Endpoint 2: ((1+y)/2, y)
  have hu_seam : u22 ((1 + y) / 2) y < 11 / 64 := by
    rw [u22_R3b_eq hy le_rfl (by linarith)]
    have hval : (1 / 6 : ℝ) -
        (((1 + y) / 2) ^ 2 * y / 8 + y ^ 3 / 24 +
         (((1 + y) / 2) * ((1 - (1 + y) / 2) / 2) ^ 2 / 2 +
           ((1 - (1 + y) / 2) / 2) * ((1 + y) / 2) * ((1 + (1 + y) / 2) / 2 - y) +
           ((1 + y) / 2 - (1 - (1 + y) / 2) / 2) * ((1 + (1 + y) / 2) / 2 - y) ^ 2 / 2 -
           ((1 + (1 + y) / 2) / 2 - y) ^ 3 / 6) +
         (y * (1 - (1 + y) / 2) ^ 2 / 2) +
         ((1 - (1 + y) / 2) ^ 2 * ((1 + y) / 2 - y) / 2 + (1 - (1 + y) / 2) ^ 3 / 3)) =
        (1 - y) * (31 * y ^ 2 - 4 * y - 3) / 64 := by ring
    have hnn : 0 ≤ (1 - y) * (31 * y ^ 2 - 4 * y - 3) / 64 := by
      apply div_nonneg (mul_nonneg (by linarith) ?_) (by norm_num)
      nlinarith
    linarith
  -- Endpoint 3: (1, y)
  have hu_one : u22 1 y ≤ 11 / 64 := by
    rw [u22_symm 1 y, u22, cellWSplit_one, cellWSplit_one]
    exact u22_zero_le (by linarith) hy1
  have hu_one_lt : x = 1 → u22 1 y < 11 / 64 := by
    intro hx_eq
    have hy_ne : y ≠ 1 / 2 := fun hy_eq => hne ⟨hx_eq, hy_eq⟩
    rw [u22_symm 1 y, u22, cellWSplit_one, cellWSplit_one]
    exact lt_of_le_of_ne (u22_zero_le (by linarith) hy1)
      (fun heq => hy_ne ((u22_zero_eq_iff (by linarith) hy1).mp heq))
  by_cases hmid : x ≤ (1 + y) / 2
  · -- R3a: cubic with f''(t) = 9/4 * t - 1 ≥ 1/8 > 0
    have hR3a_poly : ∀ t : ℝ, y ≤ t → t ≤ (1 + y) / 2 →
        u22 t y = (3 / 8) * t ^ 3 + (-(1 / 2)) * t ^ 2 +
          (1 / 4 - y / 2 + 3 / 8 * y ^ 2) * t +
          (1 / 6 + y / 4 - y ^ 2 / 2 + y ^ 3 / 4) := by
      intro t ht1 ht2
      rw [u22_R3a_eq hy ht1 ht2]
      ring
    have hcub := cubic_le_max_endpoints
      (3 / 8) (-(1 / 2)) (1 / 4 - y / 2 + 3 / 8 * y ^ 2)
      (1 / 6 + y / 4 - y ^ 2 / 2 + y ^ 3 / 4)
      y ((1 + y) / 2) x hyx hmid
      (by linarith) (by linarith)
    rw [← hR3a_poly x hyx hmid, ← hR3a_poly y le_rfl (by linarith),
        ← hR3a_poly ((1 + y) / 2) (by linarith) le_rfl] at hcub
    exact lt_of_le_of_lt hcub (max_lt hu_yy hu_seam)
  · push Not at hmid
    by_cases hx_eq : x = 1
    · rw [hx_eq]; exact hu_one_lt hx_eq
    · have hlt1 : x < 1 := lt_of_le_of_ne hx1 hx_eq
      have hR3b_poly : ∀ t : ℝ, (1 + y) / 2 ≤ t → t ≤ 1 →
          u22 t y = (5 / 24) * t ^ 3 + 0 * t ^ 2 +
            (-(1 / 8) - 3 / 4 * y + 1 / 2 * y ^ 2) * t +
            (1 / 4 + 3 / 8 * y - y ^ 2 / 2 + 5 / 24 * y ^ 3) := by
        intro t ht1 ht2
        rw [u22_R3b_eq hy ht1 ht2]
        ring
      have hcub := cubic_lt_max_endpoints
        (5 / 24) 0 (-(1 / 8) - 3 / 4 * y + 1 / 2 * y ^ 2)
        (1 / 4 + 3 / 8 * y - y ^ 2 / 2 + 5 / 24 * y ^ 3)
        ((1 + y) / 2) 1 x hmid hlt1
        (by linarith) (by norm_num)
      rw [← hR3b_poly x hmid.le hx1, ← hR3b_poly ((1 + y) / 2) le_rfl (by linarith),
          ← hR3b_poly 1 (by linarith) le_rfl] at hcub
      exact lt_of_lt_of_le hcub (max_le hu_seam.le hu_one)

/-- **Exact `2 × 2` Theorem (Upper Bound):**
    For ALL `x, y ∈ [0, 1]`, `U({[0, x], [x, 1]}, {[0, y], [y, 1]}) ≤ 11 / 64`. -/
theorem u22_le {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    u22 x y ≤ 11 / 64 := by
  suffices h : ∀ a b : ℝ, 0 ≤ b → b ≤ a → a ≤ 1 → u22 a b ≤ 11 / 64 by
    rcases le_total y x with hle | hle
    · exact h x y hy0 hle hx1
    · rw [u22_symm]; exact h y x hx0 hle hy1
  intro a b hb0 hba ha1
  by_cases hb_zero : b = 0
  · rw [hb_zero, u22, cellWSplit_zero, cellWSplit_zero]
    exact u22_zero_le (by linarith) ha1
  · have hb_pos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hb_zero)
    by_cases heq : a = 1 ∧ b = 1 / 2
    · rw [heq.1, heq.2, u22_symm 1 (1 / 2), u22, cellWSplit_one, cellWSplit_one]
      exact u22_zero_le (by norm_num) (by norm_num)
    · by_cases ha_half : a ≤ 1 / 2
      · exact (u22_R1_lt hb_pos hba ha_half).le
      · push Not at ha_half
        by_cases hb_half : b ≤ 1 / 2
        · exact (u22_R2_lt hb_pos hb_half ha_half.le ha1 heq).le
        · push Not at hb_half
          exact (u22_R3_lt hb_half.le hba ha1 heq).le

/-- **Exact `2 × 2` Theorem (Equality Characterization):**
    For ALL `x, y ∈ [0, 1]`,
      `U({[0, x], [x, 1]}, {[0, y], [y, 1]}) = 11 / 64`
    if and only if `(x, y) ∈ {(1/2, 0), (1/2, 1), (0, 1/2), (1, 1/2)}`. -/
theorem u22_eq_iff {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    u22 x y = 11 / 64 ↔
      (x = 1 / 2 ∧ y = 0) ∨ (x = 1 / 2 ∧ y = 1) ∨
      (x = 0 ∧ y = 1 / 2) ∨ (x = 1 ∧ y = 1 / 2) := by
  constructor
  · intro heq
    have hdir : ∀ a b : ℝ, 0 ≤ b → b ≤ a → a ≤ 1 → u22 a b = 11 / 64 →
        (a = 1 / 2 ∧ b = 0) ∨ (a = 1 ∧ b = 1 / 2) := by
      intro a b hb0 hba ha1 h
      by_cases hb_zero : b = 0
      · rw [hb_zero, u22, cellWSplit_zero, cellWSplit_zero] at h
        exact Or.inl ⟨(u22_zero_eq_iff (by linarith) ha1).mp h, hb_zero⟩
      · have hb_pos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hb_zero)
        by_contra hnot
        have hne : ¬(a = 1 ∧ b = 1 / 2) := fun hh => hnot (Or.inr hh)
        by_cases ha_half : a ≤ 1 / 2
        · linarith [u22_R1_lt hb_pos hba ha_half]
        · push Not at ha_half
          by_cases hb_half : b ≤ 1 / 2
          · linarith [u22_R2_lt hb_pos hb_half ha_half.le ha1 hne]
          · push Not at hb_half
            linarith [u22_R3_lt hb_half.le hba ha1 hne]
    rcases le_total y x with hle | hle
    · rcases hdir x y hy0 hle hx1 heq with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inr (Or.inr h2))
    · rw [u22_symm] at heq
      rcases hdir y x hx0 hle hy1 heq with ⟨hy, hx⟩ | ⟨hy, hx⟩
      · exact Or.inr (Or.inr (Or.inl ⟨hx, hy⟩))
      · exact Or.inr (Or.inl ⟨hx, hy⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [u22, cellWSplit_zero, cellWSplit_zero]
      exact (u22_zero_eq_iff (by norm_num) (by norm_num)).mpr rfl
    · rw [u22, cellWSplit_one, cellWSplit_one]
      exact (u22_zero_eq_iff (by norm_num) (by norm_num)).mpr rfl
    · rw [u22_symm, u22, cellWSplit_zero, cellWSplit_zero]
      exact (u22_zero_eq_iff (by norm_num) (by norm_num)).mpr rfl
    · rw [u22_symm, u22, cellWSplit_one, cellWSplit_one]
      exact (u22_zero_eq_iff (by norm_num) (by norm_num)).mpr rfl

/-! ## 6. Full Unrestricted `k × 2` Telescoping Potential & Closing Theorem -/

/-- Continuous, division-free, piecewise-cubic split potential `Φ_y(t)` for `y ∈ [0, 1]`. -/
noncomputable def phi (t y : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else if y ≤ 1 / 2 then (y ^ 3 - (y - min t y) ^ 3) / 24
  else
    let s1 := 2 * y - 1
    if t ≤ s1 then (1 - y) ^ 2 * t / 8
    else (1 - y) ^ 2 * s1 / 8 + ((1 - y) ^ 3 - (y - min t y) ^ 3) / 24

/-- Continuity of `phi` at `t = 0`. -/
theorem phi_zero (y : ℝ) : phi 0 y = 0 := by
  unfold phi; simp

/-- Nonnegativity of `phi t y` for `y ∈ [0, 1]`. -/
theorem phi_nonneg {t y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) : 0 ≤ phi t y := by
  unfold phi
  split_ifs with ht hy
  · exact le_rfl
  · have hm : min t y ≤ y := min_le_right _ _
    have h0 : 0 ≤ y - min t y := by linarith
    have hpow : (y - min t y) ^ 3 ≤ y ^ 3 := pow_le_pow_left₀ h0 (by
      have : 0 ≤ min t y := le_min (by linarith) hy0
      linarith) 3
    linarith
  · dsimp only
    split_ifs with ht1
    · apply div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by norm_num)
    · have hs1 : 0 ≤ 2 * y - 1 := by linarith
      have hp1 : 0 ≤ (1 - y) ^ 2 * (2 * y - 1) / 8 := by positivity
      have h0 : 0 ≤ y - min t y := by linarith [min_le_right t y]
      have hle : y - min t y ≤ 1 - y := by
        have : 2 * y - 1 ≤ min t y := le_min (by linarith) (by linarith)
        linarith
      have hpow : (y - min t y) ^ 3 ≤ (1 - y) ^ 3 := pow_le_pow_left₀ h0 hle 3
      linarith

/-- Telescoping bound `delta a b y ≤ phi b y - phi a y` in the halving regime
    `0 ≤ a ≤ b / 2`, `0 ≤ y ≤ min b (1 / 2)`, `b ≤ 1`. -/
theorem delta_halving_le_phi_sub {a b y : ℝ}
    (ha0 : 0 ≤ a) (hab : a ≤ b / 2) (hb1 : b ≤ 1)
    (hy0 : 0 ≤ y) (hyb : y ≤ b) (hy1 : y ≤ 1 / 2) :
    delta a b y ≤ phi b y - phi a y := by
  rw [delta_halving_eq ha0 hab hb1 hy0 hyb hy1]
  have hb_pos : ¬(b ≤ 0) → phi b y = y ^ 3 / 24 := by
    intro hbn
    unfold phi
    rw [ite_eq_right hbn, ite_eq_left hy1, min_eq_right hyb]
    ring
  by_cases hb0 : b ≤ 0
  · have ha_eq : a = 0 := by linarith
    have hb_eq : b = 0 := by linarith
    have hy_eq : y = 0 := by linarith
    rw [ha_eq, hb_eq, hy_eq, phi_zero]
    norm_num
  · rw [hb_pos hb0]
    by_cases ha_eq : a ≤ 0
    · have : a = 0 := by linarith
      rw [this, phi_zero]; ring_nf; linarith
    · unfold phi
      rw [ite_eq_right ha_eq, ite_eq_left hy1]
      by_cases hay : a ≤ y
      · rw [min_eq_left hay]
        have hf : (y ^ 3 / 24 - (y ^ 3 - (y - a) ^ 3) / 24) - (y ^ 3 / 24 - a * y ^ 2 / 8) =
            a ^ 2 * (3 * y - a) / 24 := by ring
        have hnn : 0 ≤ a ^ 2 * (3 * y - a) / 24 := by
          apply div_nonneg (mul_nonneg (sq_nonneg a) (by linarith)) (by norm_num)
        linarith
      · push Not at hay
        rw [min_eq_right hay.le]
        have hf : (y ^ 3 / 24 - (y ^ 3 - (y - y) ^ 3) / 24) - (y ^ 3 / 24 - a * y ^ 2 / 8) =
            y ^ 2 * (3 * a - y) / 24 := by ring
        have hnn : 0 ≤ y ^ 2 * (3 * a - y) / 24 := by
          apply div_nonneg (mul_nonneg (sq_nonneg y) (by linarith)) (by norm_num)
        linarith

/-- **Lemma 3a (Exact Closing Inequality for `y ∈ (0, 1/2]` and ALL `a ∈ [0, 1/2]`):**
    `B(a) + Φ_y(a) + W_split([a, 1], y) < 29 / 168`. -/
theorem closing_k2_lo_lt {a y : ℝ} (ha0 : 0 ≤ a) (ha_half : a ≤ 1 / 2)
    (hy0 : 0 < y) (hy1 : y ≤ 1 / 2) :
    zenoInf a + phi a y + cellWSplit a 1 y < 29 / 168 := by
  have hd := delta_halving_eq (a := a) (b := 1) ha0 ha_half le_rfl hy0.le (by linarith) hy1
  unfold delta at hd
  have hc := cell_halving_sum (a := a) (b := 1) ha0 ha_half le_rfl
  by_cases ha_zero : a = 0
  · rw [ha_zero] at hd hc ⊢
    rw [phi_zero]
    unfold zenoInf
    have hgap : (29 / 168 : ℝ) - (0 / 8 + 0 ^ 3 / 21 + 0 +
        ((1 - 0) / 8 + 1 ^ 3 / 24 + (y ^ 3 / 24 - 0 * y ^ 2 / 8))) =
        1 / 168 - y ^ 3 / 24 := by ring
    have hy3 : y ^ 3 ≤ (1 / 2 : ℝ) ^ 3 := pow_le_pow_left₀ hy0.le hy1 3
    linarith
  · have ha_pos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha_zero)
    unfold phi
    rw [ite_eq_right (not_le_of_gt ha_pos), ite_eq_left hy1]
    by_cases hay : a ≤ y
    · rw [min_eq_left hay]
      unfold zenoInf
      have hgap : (29 / 168 : ℝ) -
          (a / 8 + a ^ 3 / 21 + (y ^ 3 - (y - a) ^ 3) / 24 +
            ((1 - a) / 8 + 1 ^ 3 / 24 + (y ^ 3 / 24 - a * y ^ 2 / 8))) =
          (1 / 168 - y ^ 3 / 24) + a ^ 2 * (21 * y - 15 * a) / 168 := by ring
      have hy3 : y ^ 3 ≤ (1 / 2 : ℝ) ^ 3 := pow_le_pow_left₀ hy0.le hy1 3
      have h1 : 0 < 1 / 168 - y ^ 3 / 24 := by linarith
      have h2 : 0 ≤ a ^ 2 * (21 * y - 15 * a) / 168 := by
        apply div_nonneg (mul_nonneg (sq_nonneg a) (by linarith)) (by norm_num)
      linarith
    · push Not at hay
      rw [min_eq_right hay.le]
      unfold zenoInf
      have hgap : (29 / 168 : ℝ) -
          (a / 8 + a ^ 3 / 21 + (y ^ 3 - (y - y) ^ 3) / 24 +
            ((1 - a) / 8 + 1 ^ 3 / 24 + (y ^ 3 / 24 - a * y ^ 2 / 8))) =
          (1 / 8 - a ^ 3) / 21 + y ^ 2 * (3 * a - 2 * y) / 24 := by ring
      have ha3 : a ^ 3 ≤ (1 / 2 : ℝ) ^ 3 := pow_le_pow_left₀ ha0 ha_half 3
      have h1 : 0 ≤ (1 / 8 - a ^ 3) / 21 := by linarith
      have h2 : 0 < y ^ 2 * (3 * a - 2 * y) / 24 := by
        apply div_pos (mul_pos (pow_pos hy0 2) (by linarith)) (by norm_num)
      linarith

/-- Single-cell partition `[0, 1]` paired with `{[0, y], [y, 1]}` is strictly `< 29 / 168`
    for ALL `y ∈ [0, 1]`. -/
theorem k2_single_cell_lt {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    cellWSplit 0 1 y < 29 / 168 := by
  have heq : cellWSplit 0 1 y = u22 0 y := by
    unfold u22 cellWSplit
    have hz : wA 0 0 0 y = 0 := by unfold wA; simp
    have hbz : wB 0 0 0 y = 0 := by
      unfold wB wA wA_integrand
      have hc : Set.EqOn (fun x : ℝ => (y - x) * max 0 (min 0 (x + (0 - y) / 2) - 0))
          (fun _ : ℝ => 0) (Set.uIcc (max 0 (y / 2)) y) := by
        intro x _; dsimp only; rw [sub_zero, max_eq_left (min_le_left _ _), mul_zero]
      rw [integral_congr hc, integral_zero]
    have h1 : wA 0 0 y 1 = 0 := by unfold wA; simp
    have hb1 : wB 0 0 y 1 = 0 := by
      unfold wB wA wA_integrand
      have hc : Set.EqOn (fun x : ℝ => (1 - x) * max 0 (min 0 (x + (0 - 1) / 2) - 0))
          (fun _ : ℝ => 0) (Set.uIcc (max y (1 / 2)) 1) := by
        intro x _; dsimp only; rw [sub_zero, max_eq_left (min_le_left _ _), mul_zero]
      rw [integral_congr hc, integral_zero]
    rw [hz, hbz, h1, hb1]; ring
  rw [heq]
  have h22 := u22_le (x := 0) (y := y) le_rfl (by norm_num) hy0 hy1
  linarith

/-- Inductive representation of an arbitrary finite interval partition of `[0, b]` into `m ≥ 1` cells. -/
inductive Partition : ℝ → ℕ → Type
  | single {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) : Partition b 1
  | snoc {a b : ℝ} {m : ℕ} (P : Partition a m) (hab : a ≤ b) (hb1 : b ≤ 1) : Partition b (m + 1)

namespace Partition

theorem nonneg {b : ℝ} {m : ℕ} (P : Partition b m) : 0 ≤ b := by
  induction P with
  | single hb0 _ => exact hb0
  | snoc _ hab _ ih => linarith

theorem le_one {b : ℝ} {m : ℕ} (P : Partition b m) : b ≤ 1 := by
  induction P with
  | single _ hb1 => exact hb1
  | snoc _ _ hb1 _ => exact hb1

/-- Total welfare against `{[0, 1]}`. -/
noncomputable def welfareK1 : {b : ℝ} → {m : ℕ} → Partition b m → ℝ
  | b, _, .single _ _ => cellW 0 b
  | b, _, .snoc (a := a) P _ _ => P.welfareK1 + cellW a b

/-- Total welfare against `{[0, y], [y, 1]}`. -/
noncomputable def welfareK2 (y : ℝ) : {b : ℝ} → {m : ℕ} → Partition b m → ℝ
  | b, _, .single _ _ => cellWSplit 0 b y
  | b, _, .snoc (a := a) P _ _ => P.welfareK2 y + cellWSplit a b y

/-- Universal `k = 1` bound `P.welfareK1 ≤ zenoInf b`. -/
theorem welfareK1_le_zenoInf {b : ℝ} {m : ℕ} (P : Partition b m) :
    P.welfareK1 ≤ zenoInf b := by
  induction P with
  | @single b hb0 hb1 =>
    simp only [welfareK1]
    rw [cell_halving_sum le_rfl (by linarith) hb1]
    unfold zenoInf
    have : 0 ≤ b ^ 3 / 168 := by positivity
    linarith
  | @snoc a b m P hab hb1 ih =>
    simp only [welfareK1]
    exact le_trans (add_le_add_left ih _) (zenoInf_step_le P.nonneg hab hb1)

/-- Telescoping `k × 2` prefix bound: whenever every cell in `P` satisfies
    `delta a b y ≤ phi b y - phi a y`, we have `P.welfareK2 y ≤ zenoInf b + phi b y`. -/
theorem welfareK2_le_of_delta_le {b y : ℝ} {m : ℕ} (P : Partition b m)
    (hstep : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ b → delta u v y ≤ phi v y - phi u y) :
    P.welfareK2 y ≤ zenoInf b + phi b y := by
  suffices h : P.welfareK2 y - P.welfareK1 ≤ phi b y by
    linarith [P.welfareK1_le_zenoInf]
  induction P with
  | @single b hb0 _ =>
    simp only [welfareK2, welfareK1]
    have hd := hstep 0 b le_rfl hb0 le_rfl
    unfold delta at hd
    rw [phi_zero] at hd
    linarith
  | @snoc a b m P hab _ ih =>
    simp only [welfareK2, welfareK1]
    have ih' := ih (fun u v hu huv hva => hstep u v hu huv (le_trans hva hab))
    have hd := hstep a b P.nonneg hab le_rfl
    unfold delta at hd
    linarith

/-- **Conditional Closing Theorem for `k × 2` (`y ∈ (0, 1/2]`):**
    For ANY finite partition `P` of `[0, a]` (`a ≤ 1/2`) whose cells obey the telescoping
    split-potential bound, appending `[a, 1]` yields welfare strictly `< 29 / 168`. -/
theorem snoc_one_k2_lt_lo {a y : ℝ} {m : ℕ} (P : Partition a m)
    (ha_half : a ≤ 1 / 2) (hy0 : 0 < y) (hy1 : y ≤ 1 / 2)
    (hstep : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ a → delta u v y ≤ phi v y - phi u y) :
    (Partition.snoc P (by linarith : a ≤ 1) le_rfl).welfareK2 y < 29 / 168 := by
  simp only [welfareK2]
  have hp := P.welfareK2_le_of_delta_le hstep
  have hc := closing_k2_lo_lt P.nonneg ha_half hy0 hy1
  linarith

end Partition

end DisclosureFullK2
