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
# Full Unrestricted `k = 1` Theorem for Conjecture 3.2
(Halpern, Kehne, Tucker-Foltz 2022, `arXiv:2106.13882v2`)

Drops the halving-dominated restriction `x_{i-1} ≤ x_i / 2` completely!

Main results proved with zero `sorry`:
1. Exact closed forms for BOTH regimes on `[a, b] × [0, 1]` (`0 ≤ a ≤ b ≤ 1`):
   - Halving-dominated (`a ≤ b / 2`):
     `wA_halving_eq`, `wB_halving_eq`, `cell_halving_sum`
   - Non-halving-dominated (`b / 2 ≤ a ≤ b`):
     `wA_nonhalving_eq`, `wB_nonhalving_eq`, `cell_nonhalving_sum`
2. `merge_nonhalving_gt`:
   Whenever `b / 2 < c < a < b ≤ 1`, merging `[c, a]` and `[a, b]` into `[c, b]`
   strictly increases surplus: `cellW c a + cellW a b < cellW c b`.
3. `master_step_le` & `master_step_eq_iff`:
   For `zenoBound b m := b / 8 + b^3 / 21 * (1 - 1 / 8^m)` and ANY `0 ≤ a ≤ b ≤ 1`, `m ≥ 1`:
     `zenoBound a m + cellW a b ≤ zenoBound b (m + 1)`,
   with equality **if and only if** `a = b / 2`.
4. `full_k1_bound_iff` & `full_k1_theorem`:
   For EVERY finite interval partition `0 = x_0 ≤ x_1 ≤ ... ≤ x_m = 1` (`m ≥ 1`,
   NO halving-dominated assumption, even allowing degenerate zero-width cells!)
   represented inductively by `Partition b m`:
     `welfare P ≤ 29 / 168 - 1 / (168 * 8 ^ (m - 1))`,
   strictly less than `29 / 168`, with equality **if and only if** `P` is the
   dyadic Zeno partition `x_i = 2 ^ (-(m - i))`!
5. `conjecture_3_2_false` and `dyadic_zeno_welfare` retained as immediate corollaries.
-/

open intervalIntegral

namespace DisclosureFullK1

/-! ## 1. Integral Helpers & Definitions -/

/-- Fundamental helper: exact integral of `(b - x) * (x + e)` from `l` to `r`. -/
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
    apply Continuous.intervalIntegrable
    fun_prop
  exact integral_eq_sub_of_hasDerivAt hderiv hint

/-- Fundamental helper: exact integral of `(b - x) * len` from `l` to `r`. -/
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
    apply Continuous.intervalIntegrable
    fun_prop
  exact integral_eq_sub_of_hasDerivAt hderiv hint

/-- The integrand of eq. (1) after integrating out `v_B` first. -/
noncomputable def wA_integrand (b c d x : ℝ) : ℝ :=
  (b - x) * max 0 (min d (x + (d - b) / 2) - c)

/-- Ex-ante utility contribution `W_A([a, b], [c, d])` from eq. (1). -/
noncomputable def wA (a b c d : ℝ) : ℝ :=
  ∫ x in max a (b / 2)..b, wA_integrand b c d x

/-- Ex-ante utility contribution `W_B([a, b], [c, d])` by symmetry. -/
noncomputable def wB (a b c d : ℝ) : ℝ := wA c d a b

/-- Combined cell welfare `W([a, b], [0, 1]) = W_A([a, b], [0, 1]) + W_B([a, b], [0, 1])`. -/
noncomputable def cellW (a b : ℝ) : ℝ := wA a b 0 1 + wB a b 0 1

/-- Integrability of `wA_integrand` on any interval. -/
private theorem wA_integrable (b c d l r : ℝ) :
    IntervalIntegrable (wA_integrand b c d) MeasureTheory.volume l r := by
  apply Continuous.intervalIntegrable
  unfold wA_integrand
  fun_prop

/-! ## 2. Exact Closed Forms: Halving-Dominated Regime (`0 ≤ a ≤ b / 2 ≤ 1 / 2`) -/

/-- Exact closed form for `W_A([a, b], [0, 1])` when `0 ≤ a ≤ b / 2` and `b ≤ 1`. -/
theorem wA_halving_eq {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b / 2) (hb1 : b ≤ 1) :
    wA a b 0 1 = b ^ 2 / 16 + b ^ 3 / 48 := by
  have hb0 : 0 ≤ b := by linarith
  unfold wA wA_integrand
  rw [max_eq_right hab]
  have hcongr : Set.EqOn
      (fun x : ℝ => (b - x) * max 0 (min 1 (x + (1 - b) / 2) - 0))
      (fun x : ℝ => (b - x) * (x + (1 - b) / 2))
      (Set.uIcc (b / 2) b) := by
    intro x hx; dsimp only
    rw [Set.uIcc_of_le (by linarith : b / 2 ≤ b)] at hx
    rcases hx with ⟨hx1, hx2⟩
    rw [min_eq_right (by linarith), sub_zero, max_eq_right (by linarith)]
  rw [integral_congr hcongr, integral_lin_mul]
  ring

/-- Exact closed form for `W_B([a, b], [0, 1])` when `0 ≤ a ≤ b / 2` and `b ≤ 1`. -/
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

/-- Combined cell welfare in the halving-dominated regime. -/
theorem cell_halving_sum {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b / 2) (hb1 : b ≤ 1) :
    cellW a b = (b - a) / 8 + b ^ 3 / 24 := by
  unfold cellW
  rw [wA_halving_eq ha0 hab hb1, wB_halving_eq ha0 hab hb1]
  ring

/-! ## 3. Exact Closed Forms: Non-Halving-Dominated Regime (`b / 2 ≤ a ≤ b ≤ 1`) -/

/-- Exact closed form for `W_A([a, b], [0, 1])` when `b / 2 ≤ a ≤ b ≤ 1`. -/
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

/-- Exact closed form for `W_B([a, b], [0, 1])` when `b / 2 ≤ a ≤ b ≤ 1`. -/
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
    have hmin : min b (y + (b - 1) / 2) = y + (b - 1) / 2 := min_eq_right (by linarith)
    rw [hmin, max_eq_left (by linarith), mul_zero]
  have hc2 : Set.EqOn
      (fun y : ℝ => (1 - y) * max 0 (min b (y + (b - 1) / 2) - a))
      (fun y : ℝ => (1 - y) * (y + (-k1)))
      (Set.uIcc k1 k2) := by
    intro y hy; dsimp only
    rw [Set.uIcc_of_le (by linarith : k1 ≤ k2)] at hy
    rcases hy with ⟨hy1, hy2⟩
    have hmin : min b (y + (b - 1) / 2) = y + (b - 1) / 2 := min_eq_right (by linarith)
    rw [hmin, max_eq_right (by linarith)]
    rw [hk1_def]; ring
  have hc3 : Set.EqOn
      (fun y : ℝ => (1 - y) * max 0 (min b (y + (b - 1) / 2) - a))
      (fun y : ℝ => (1 - y) * (b - a))
      (Set.uIcc k2 1) := by
    intro y hy; dsimp only
    rw [Set.uIcc_of_le (by linarith : k2 ≤ 1)] at hy
    rcases hy with ⟨hy1, hy2⟩
    have hmin : min b (y + (b - 1) / 2) = b := min_eq_left (by linarith)
    rw [hmin, max_eq_right (by linarith)]
  rw [integral_congr hc1, integral_congr hc2, integral_congr hc3,
      integral_zero, zero_add, integral_lin_mul, integral_lin_const]
  rw [hk1_def, hk2_def]
  ring

/-- Combined cell welfare in the non-halving-dominated regime: the `b * (b - a)^2` terms cancel. -/
theorem cell_nonhalving_sum {a b : ℝ} (hab : b / 2 ≤ a) (hba : a ≤ b) (hb1 : b ≤ 1) :
    cellW a b = (1 - b) ^ 2 / 8 * (b - a) + (b - a) ^ 2 / 2 - (b - a) ^ 3 / 6 := by
  unfold cellW
  rw [wA_nonhalving_eq hab hba hb1, wB_nonhalving_eq hab hba hb1]
  ring

/-! ## 4. Consecutive-Pair Merging Dominance -/

/-- Whenever `b / 2 < c < a < b ≤ 1`, merging `[c, a]` and `[a, b]` into `[c, b]` strictly
    increases total surplus. -/
theorem merge_nonhalving_gt {c a b : ℝ}
    (hc : b / 2 < c) (hca : c < a) (hab : a < b) (hb1 : b ≤ 1) :
    cellW c a + cellW a b < cellW c b := by
  have hb0 : 0 ≤ b := by linarith
  have h1 : cellW c a =
      (1 - a) ^ 2 / 8 * (a - c) + (a - c) ^ 2 / 2 - (a - c) ^ 3 / 6 :=
    cell_nonhalving_sum (by linarith) (by linarith) (by linarith)
  have h2 : cellW a b =
      (1 - b) ^ 2 / 8 * (b - a) + (b - a) ^ 2 / 2 - (b - a) ^ 3 / 6 :=
    cell_nonhalving_sum (by linarith) (by linarith) hb1
  have h3 : cellW c b =
      (1 - b) ^ 2 / 8 * (b - c) + (b - c) ^ 2 / 2 - (b - c) ^ 3 / 6 :=
    cell_nonhalving_sum (by linarith) (by linarith) hb1
  have hdiff : cellW c b - (cellW c a + cellW a b) =
      (a - c) * (b - a) * ((3 + b) / 4 - (a - c) / 2 - 5 * (b - a) / 8) := by
    rw [h1, h2, h3]; ring
  have hpos : 0 < (a - c) * (b - a) * ((3 + b) / 4 - (a - c) / 2 - 5 * (b - a) / 8) := by
    apply mul_pos (mul_pos (by linarith) (by linarith))
    linarith
  linarith

/-! ## 5. The Zeno Envelope & Master Single-Cell Step Lemma -/

/-- Universal upper bound for an `m`-cell partition of `[0, b]` (`m ≥ 1`). -/
noncomputable def zenoBound (b : ℝ) (m : ℕ) : ℝ :=
  b / 8 + b ^ 3 / 21 * (1 - 1 / (8 : ℝ) ^ m)

/-- Closed-form specialization at `b = 1` for `m = k + 1` cells. -/
theorem zenoBound_one (k : ℕ) :
    zenoBound 1 (k + 1) = 29 / 168 - 1 / (168 * (8 : ℝ) ^ k) := by
  unfold zenoBound
  rw [pow_succ]
  field_simp
  ring

/-- `zenoBound 1 m < 29 / 168` for every `m ≥ 1`. -/
theorem zenoBound_one_lt_limit (m : ℕ) : zenoBound 1 m < 29 / 168 := by
  unfold zenoBound
  have h8 : (0 : ℝ) < 1 / (8 : ℝ) ^ m := by positivity
  linarith

/-- Base case: a single cell `[0, b]` achieves `zenoBound b 1` identically. -/
theorem cellW_zero_eq_zenoBound_one {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    cellW 0 b = zenoBound b 1 := by
  rw [cell_halving_sum le_rfl (by linarith) hb1]
  unfold zenoBound
  norm_num
  ring

/-- Helper: `x^3 = y^3 ↔ x = y` for nonnegative real numbers. -/
private theorem cube_eq_iff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : x ^ 3 = y ^ 3 ↔ x = y := by
  constructor
  · intro h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd h (ne_of_lt (pow_lt_pow_left₀ hlt hx (by norm_num)))
    · exact absurd h (ne_of_gt (pow_lt_pow_left₀ hgt hy (by norm_num)))
  · intro h; rw [h]

/-- Master Single-Cell Step Lemma:
    For EVERY `0 ≤ a ≤ b ≤ 1` and `m ≥ 1`,
      `zenoBound a m + cellW a b ≤ zenoBound b (m + 1)`. -/
theorem master_step_le {a b : ℝ} {m : ℕ}
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) (hm : 1 ≤ m) :
    zenoBound a m + cellW a b ≤ zenoBound b (m + 1) := by
  by_cases h : a ≤ b / 2
  · rw [cell_halving_sum ha0 h hb1]
    have hdiff : zenoBound b (m + 1) - (zenoBound a m + ((b - a) / 8 + b ^ 3 / 24)) =
        (1 - 1 / (8 : ℝ) ^ m) / 21 * (b ^ 3 / 8 - a ^ 3) := by
      unfold zenoBound
      rw [pow_succ]
      ring
    have h8_ge : (8 : ℝ) ≤ (8 : ℝ) ^ m := by
      calc (8 : ℝ) = (8 : ℝ) ^ 1 := by norm_num
        _ ≤ (8 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    have hc_pos : 0 ≤ (1 - 1 / (8 : ℝ) ^ m) / 21 := by
      have : 1 / (8 : ℝ) ^ m ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      linarith
    have ha3 : a ^ 3 ≤ b ^ 3 / 8 := by
      have : a ^ 3 ≤ (b / 2) ^ 3 := pow_le_pow_left₀ ha0 h 3
      linarith
    have hnonneg : 0 ≤ (1 - 1 / (8 : ℝ) ^ m) / 21 * (b ^ 3 / 8 - a ^ 3) :=
      mul_nonneg hc_pos (by linarith)
    linarith
  · push Not at h
    rw [cell_nonhalving_sum (by linarith) hab hb1]
    have hdiff : zenoBound b (m + 1) -
        (zenoBound a m + ((1 - b) ^ 2 / 8 * (b - a) + (b - a) ^ 2 / 2 - (b - a) ^ 3 / 6)) =
        (b - a) * (a - b / 2) * (1 / 2 + b / 28 - 3 * (b - a) / 14) +
        1 / (21 * (8 : ℝ) ^ m) * (a ^ 3 - b ^ 3 / 8) := by
      unfold zenoBound
      rw [pow_succ]
      ring
    have hterm1 : 0 ≤ (b - a) * (a - b / 2) * (1 / 2 + b / 28 - 3 * (b - a) / 14) := by
      apply mul_nonneg (mul_nonneg (by linarith) (by linarith))
      linarith
    have hterm2 : 0 ≤ 1 / (21 * (8 : ℝ) ^ m) * (a ^ 3 - b ^ 3 / 8) := by
      apply mul_nonneg (by positivity)
      have : (b / 2) ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
      linarith
    linarith

/-- Strictness of the Master Single-Cell Step Lemma:
    Equality holds if and only if `a = b / 2`. -/
theorem master_step_eq_iff {a b : ℝ} {m : ℕ}
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) (hm : 1 ≤ m) :
    zenoBound a m + cellW a b = zenoBound b (m + 1) ↔ a = b / 2 := by
  constructor
  · intro heq
    by_cases h : a ≤ b / 2
    · rw [cell_halving_sum ha0 h hb1] at heq
      have hdiff : zenoBound b (m + 1) - (zenoBound a m + ((b - a) / 8 + b ^ 3 / 24)) =
          (1 - 1 / (8 : ℝ) ^ m) / 21 * (b ^ 3 / 8 - a ^ 3) := by
        unfold zenoBound
        rw [pow_succ]
        ring
      have hzero : (1 - 1 / (8 : ℝ) ^ m) / 21 * (b ^ 3 / 8 - a ^ 3) = 0 := by linarith
      have h8_ge : (8 : ℝ) ≤ (8 : ℝ) ^ m := by
        calc (8 : ℝ) = (8 : ℝ) ^ 1 := by norm_num
          _ ≤ (8 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm
      have hc_pos : 0 < (1 - 1 / (8 : ℝ) ^ m) / 21 := by
        have : 1 / (8 : ℝ) ^ m < 1 := by
          rw [div_lt_one (by positivity)]; linarith
        linarith
      have ha3 : a ^ 3 = (b / 2) ^ 3 := by
        have : b ^ 3 / 8 - a ^ 3 = 0 := by
          rcases mul_eq_zero.mp hzero with h1 | h2
          · linarith
          · exact h2
        linarith
      exact (cube_eq_iff ha0 (by linarith)).mp ha3
    · push Not at h
      exfalso
      rw [cell_nonhalving_sum (by linarith) hab hb1] at heq
      have hdiff : zenoBound b (m + 1) -
          (zenoBound a m + ((1 - b) ^ 2 / 8 * (b - a) + (b - a) ^ 2 / 2 - (b - a) ^ 3 / 6)) =
          (b - a) * (a - b / 2) * (1 / 2 + b / 28 - 3 * (b - a) / 14) +
          1 / (21 * (8 : ℝ) ^ m) * (a ^ 3 - b ^ 3 / 8) := by
        unfold zenoBound
        rw [pow_succ]
        ring
      have hterm1 : 0 ≤ (b - a) * (a - b / 2) * (1 / 2 + b / 28 - 3 * (b - a) / 14) := by
        apply mul_nonneg (mul_nonneg (by linarith) (by linarith))
        linarith
      have hterm2 : 0 < 1 / (21 * (8 : ℝ) ^ m) * (a ^ 3 - b ^ 3 / 8) := by
        apply mul_pos (by positivity)
        have : (b / 2) ^ 3 < a ^ 3 := pow_lt_pow_left₀ h (by linarith) (by norm_num)
        linarith
      linarith
  · intro haeq
    rw [haeq, cell_halving_sum (by linarith) le_rfl hb1]
    unfold zenoBound
    rw [pow_succ]
    ring

/-! ## 6. Inductive Representation of Arbitrary Finite Partitions & Full Theorem -/

/-- Any finite interval partition `0 = x_0 ≤ x_1 ≤ ... ≤ x_m = b` of `[0, b]` into `m ≥ 1` cells,
    with **no** halving-dominated restriction (and even allowing degenerate zero-width cells). -/
inductive Partition : ℝ → ℕ → Type
  | single {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) : Partition b 1
  | snoc {a b : ℝ} {m : ℕ} (P : Partition a m) (hab : a ≤ b) (hb1 : b ≤ 1) : Partition b (m + 1)

namespace Partition

/-- Number of cells is always at least `1`. -/
theorem pos_len {b : ℝ} {m : ℕ} (P : Partition b m) : 1 ≤ m := by
  induction P with
  | single _ _ => exact le_rfl
  | snoc _ _ _ ih => omega

/-- Right endpoint is always in `[0, 1]`. -/
theorem nonneg {b : ℝ} {m : ℕ} (P : Partition b m) : 0 ≤ b := by
  induction P with
  | single hb0 _ => exact hb0
  | snoc _ hab _ ih => linarith

theorem le_one {b : ℝ} {m : ℕ} (P : Partition b m) : b ≤ 1 := by
  induction P with
  | single _ hb1 => exact hb1
  | snoc _ _ hb1 _ => exact hb1

/-- Total ex-ante welfare `U(P, {[0, 1]}) = ∑_{i=1}^m W([x_{i-1}, x_i], [0, 1])`. -/
noncomputable def welfare : {b : ℝ} → {m : ℕ} → Partition b m → ℝ
  | b, _, .single _ _ => cellW 0 b
  | b, _, .snoc (a := a) P _ _ => P.welfare + cellW a b

/-- Predicate characterizing the unique dyadic Zeno partition `x_i = b * 2 ^ (-(m - i))`. -/
def isDyadicZeno : {b : ℝ} → {m : ℕ} → Partition b m → Prop
  | _, _, .single _ _ => True
  | b, _, .snoc (a := a) P _ _ => P.isDyadicZeno ∧ a = b / 2

/-- Universal upper bound for ALL finite partitions of `[0, b]` into `m ≥ 1` cells. -/
theorem welfare_le_zenoBound {b : ℝ} {m : ℕ} (P : Partition b m) :
    P.welfare ≤ zenoBound b m := by
  induction P with
  | single hb0 hb1 =>
    simp only [welfare]
    rw [cellW_zero_eq_zenoBound_one hb0 hb1]
  | snoc P hab hb1 ih =>
    simp only [welfare]
    have hstep := master_step_le P.nonneg hab hb1 P.pos_len
    linarith

/-- Exact equality characterization: `P.welfare = zenoBound b m ↔ P.isDyadicZeno`. -/
theorem welfare_eq_zenoBound_iff {b : ℝ} {m : ℕ} (P : Partition b m) :
    P.welfare = zenoBound b m ↔ P.isDyadicZeno := by
  induction P with
  | single hb0 hb1 =>
    simp only [welfare, isDyadicZeno, iff_true]
    exact cellW_zero_eq_zenoBound_one hb0 hb1
  | @snoc a b m P hab hb1 ih =>
    simp only [welfare, isDyadicZeno]
    have hP : P.welfare ≤ zenoBound a m := P.welfare_le_zenoBound
    have hstep : zenoBound a m + cellW a b ≤ zenoBound b (m + 1) :=
      master_step_le P.nonneg hab hb1 P.pos_len
    constructor
    · intro heq
      have h1 : P.welfare = zenoBound a m := by linarith
      have h2 : zenoBound a m + cellW a b = zenoBound b (m + 1) := by linarith
      exact ⟨ih.mp h1, (master_step_eq_iff P.nonneg hab hb1 P.pos_len).mp h2⟩
    · rintro ⟨hdz, haeq⟩
      rw [ih.mpr hdz]
      exact (master_step_eq_iff P.nonneg hab hb1 P.pos_len).mpr haeq

end Partition

/-! ## 7. Main Theorem Statements at `b = 1` -/

/-- **Full Unrestricted `k = 1` Theorem (Upper Bound & Strict Limit):**
    For EVERY finite interval partition `P_A` of `[0, 1]` into `m = k + 1 ≥ 1` cells
    (NO halving-dominated assumption!), paired with `P_B = {[0, 1]}`:
      `U(P_A, {[0, 1]}) ≤ 29 / 168 - 1 / (168 * 8 ^ k) < 29 / 168`. -/
theorem full_k1_theorem {k : ℕ} (P : Partition 1 (k + 1)) :
    P.welfare ≤ 29 / 168 - 1 / (168 * (8 : ℝ) ^ k) ∧
    29 / 168 - 1 / (168 * (8 : ℝ) ^ k) < 29 / 168 := by
  constructor
  · rw [← zenoBound_one k]
    exact P.welfare_le_zenoBound
  · have hpos : (0 : ℝ) < 1 / (168 * (8 : ℝ) ^ k) := by positivity
    linarith

/-- **Full Unrestricted `k = 1` Theorem (Exact Equality iff Dyadic Zeno):**
    For EVERY finite interval partition `P_A` of `[0, 1]` into `m = k + 1 ≥ 1` cells,
    `U(P_A, {[0, 1]}) = 29 / 168 - 1 / (168 * 8 ^ k)` **if and only if** `P_A` is the
    dyadic Zeno partition `x_i = 2 ^ (-(m - i))`. -/
theorem full_k1_eq_iff {k : ℕ} (P : Partition 1 (k + 1)) :
    P.welfare = 29 / 168 - 1 / (168 * (8 : ℝ) ^ k) ↔ P.isDyadicZeno := by
  rw [← zenoBound_one k]
  exact P.welfare_eq_zenoBound_iff

/-- Disproof of Conjecture 3.2 as an immediate corollary: the 3-cell dyadic partition
    `{[0, 1/4], [1/4, 1/2], [1/2, 1]}` achieves `265/1536 = 11/64 + 1/1536 > 11/64`. -/
theorem conjecture_3_2_false :
    let P2 : Partition 1 2 :=
      .snoc (.single (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)) (by norm_num) le_rfl
    let P3 : Partition 1 3 :=
      .snoc (.snoc (.single (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num))
        (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2) (by norm_num))
        (by norm_num : (1 / 2 : ℝ) ≤ 1) le_rfl
    P2.welfare = 11 / 64 ∧ P3.welfare = 265 / 1536 ∧ P2.welfare < P3.welfare := by
  dsimp only
  have h2 : (Partition.snoc (Partition.single (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
      (by norm_num) le_rfl : Partition 1 2).welfare = 11 / 64 := by
    have heq := (full_k1_eq_iff (k := 1)
      (Partition.snoc (Partition.single (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
        (by norm_num) le_rfl)).mpr (by simp [Partition.isDyadicZeno])
    rw [heq]; norm_num
  have h3 : (Partition.snoc (Partition.snoc
      (Partition.single (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num))
      (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2) (by norm_num))
      (by norm_num : (1 / 2 : ℝ) ≤ 1) le_rfl : Partition 1 3).welfare = 265 / 1536 := by
    have heq := (full_k1_eq_iff (k := 2)
      (Partition.snoc (Partition.snoc
        (Partition.single (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num))
        (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2) (by norm_num))
        (by norm_num : (1 / 2 : ℝ) ≤ 1) le_rfl)).mpr (by simp [Partition.isDyadicZeno]; norm_num)
    rw [heq]; norm_num
  refine ⟨h2, h3, ?_⟩
  linarith

end DisclosureFullK1
