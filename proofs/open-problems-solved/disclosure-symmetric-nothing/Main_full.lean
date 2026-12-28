import Mathlib

/-!
# Full Proof of Conjecture 3.3: Symmetric Interval Disclosure in Two-Buyer Myerson Auctions

Source:
  D. Halpern, G. Kehne, and J. Tucker-Foltz,
  *"Can Buyers Reveal for a Better Deal?"*, `arXiv:2106.13882v2` (IJCAI 2022),
  Conjecture 3.3:
    "For vA, vB ~ U[0,1] nondisclosure maximizes expected buyer welfare for the class of
     all symmetric message sets which are interval partitions."

Proof (Leftmost-Merge Monotonicity):
  For any finite symmetric interval partition `[(0, t₁), (t₁, t₂), ..., (t_{k-1}, 1)]`
  of `[0, 1]`, merging the leftmost two intervals `[0, m]` and `[m, b]` into `[0, b]`
  increases total expected buyer welfare by
    `2 * (selfTerm m b + ∑ K ∈ rest, crossRight m b K.1 K.2)`.
  We prove both terms are unconditionally nonnegative:
  1. `selfTerm_nonneg`: for all `0 ≤ m ≤ b`, `0 ≤ selfTerm m b`.
     (By scaling to `b = 1`, `selfTerm t 1 = 0` for `t ≤ 1/2` and `t*(t - 1/2)*(1 - t)/2 ≥ 0`
     for `t ≥ 1/2`.)
  2. `crossRight_nonneg`: for all `0 ≤ m ≤ b ≤ c ≤ d`, `0 ≤ crossRight m b c d`.
     (By degree-3 homogeneity `uA_scale`, reduce to `d = 1`, where all 9 piecewise-polynomial
     regions collapse to 0 or explicit nonnegative polynomials:
       - R2, R3, R6, R7: `0`
       - R1: `m^2 * (3c - m) / 24 ≥ 0`
       - R4, R8: `(1 + m - 2c)^2 * (2 - c - m) / 24 ≥ 0`
       - R9: `(b - m) * (6su + 3r(u - s) - r^2) / 24 ≥ (b - m) * (6su + 5r^2) / 24 ≥ 0`
       - R5: `(b - m) * (6(2m - b) + 3c(3b - 5m) + (b - m)(2b - 5m)) / 24 ≥ 0`.)
  By induction on the number of cells, every finite symmetric interval partition has
  expected buyer welfare at most `welfare [(0, 1)] = 1 / 6`.

  Parts 1-3 treat finite partitions. Part 4 treats every partition of `[0, 1]` into intervals
  (`IntervalPartition`), with welfare the integral of the two buyers' ex-post payoffs:
  `IntervalPartition.welfare_le_one_sixth`, `welfare_nondisclosure`, `isGreatest_welfare`.
  The proof takes as cut points the endpoints of the cells hit by the dyadic points of level `n`,
  applies the finite theorem, and passes to the limit by dominated convergence.
-/

noncomputable section

namespace DisclosureSymmetricNothingFull

/-- Exact integral of `(m - v)^2 / 2` from `lo` to `hi` (returns `0` if `hi ≤ lo`). -/
def intSqLinear (lo hi m : ℝ) : ℝ :=
  if hi ≤ lo then 0 else ((m - lo) ^ 3 - (m - hi) ^ 3) / 6

/-- Exact unnormalized buyer A expected utility on cell pair `[a, b] × [c, d]`:
`∫_c^d (1/2) max(0, b - max(a, b/2, v + (b - d)/2))^2 dv`. -/
def uA (a b c d : ℝ) : ℝ :=
  let L := max a (b / 2)
  if b ≤ L then 0
  else
    let shift := (b - d) / 2
    let v1 := L - shift
    let v2 := b - shift
    let r1_hi := min d v1
    let term1 := if r1_hi ≤ c then 0 else (r1_hi - c) * (b - L) ^ 2 / 2
    let r2_lo := max c v1
    let r2_hi := min d v2
    let term2 := intSqLinear r2_lo r2_hi v2
    term1 + term2

/-- Self-term of merging `[0, m]` and `[m, b]` into `[0, b]`. -/
def selfTerm (m b : ℝ) : ℝ :=
  uA 0 b 0 b - uA 0 m 0 m - uA 0 m m b - uA m b 0 m - uA m b m b

/-- Cross-term between merged pair `[0, m] ∪ [m, b]` and any cell `[c, d]` to its right. -/
def crossRight (m b c d : ℝ) : ℝ :=
  (uA 0 b c d - uA 0 m c d - uA m b c d) + (uA c d 0 b - uA c d 0 m - uA c d m b)

/-! ### Homogeneity & Basic `uA` Lemmas -/

lemma intSqLinear_scale {s : ℝ} (hs : 0 < s) (lo hi m : ℝ) :
    intSqLinear (s * lo) (s * hi) (s * m) = s ^ 3 * intSqLinear lo hi m := by
  unfold intSqLinear
  by_cases h : hi ≤ lo
  · rw [ite_eq_left (mul_le_mul_of_nonneg_left h hs.le), ite_eq_left h, mul_zero]
  · rw [ite_eq_right (fun hh => h (le_of_mul_le_mul_left hh hs)), ite_eq_right h]; ring

lemma uA_scale {s : ℝ} (hs : 0 < s) (a b c d : ℝ) :
    uA (s * a) (s * b) (s * c) (s * d) = s ^ 3 * uA a b c d := by
  unfold uA; dsimp only
  have hL : max (s * a) (s * b / 2) = s * max a (b / 2) := by
    rw [mul_div_assoc, ← mul_max_of_nonneg _ _ hs.le]
  rw [hL]
  by_cases hb : b ≤ max a (b / 2)
  · rw [ite_eq_left (mul_le_mul_of_nonneg_left hb hs.le), ite_eq_left hb, mul_zero]
  · rw [ite_eq_right (fun hh => hb (le_of_mul_le_mul_left hh hs)), ite_eq_right hb]
    have hsh : (s * b - s * d) / 2 = s * ((b - d) / 2) := by ring
    have hv1 : s * max a (b / 2) - s * ((b - d) / 2) = s * (max a (b / 2) - (b - d) / 2) := by ring
    have hv2 : s * b - s * ((b - d) / 2) = s * (b - (b - d) / 2) := by ring
    rw [hsh, hv1, hv2, ← mul_min_of_nonneg _ _ hs.le, ← mul_max_of_nonneg _ _ hs.le,
        ← mul_min_of_nonneg _ _ hs.le, intSqLinear_scale hs]
    by_cases ht : min d (max a (b / 2) - (b - d) / 2) ≤ c
    · rw [ite_eq_left (mul_le_mul_of_nonneg_left ht hs.le), ite_eq_left ht]; ring
    · rw [ite_eq_right (fun hh => ht (le_of_mul_le_mul_left hh hs)), ite_eq_right ht]; ring

lemma uA_zero_left (c d : ℝ) : uA 0 0 c d = 0 := by
  unfold uA; norm_num

lemma uA_zero_right (a b c : ℝ) : uA a b c c = 0 := by
  unfold uA intSqLinear; dsimp only
  by_cases h : b ≤ max a (b / 2)
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]
    have h1 : min c (max a (b / 2) - (b - c) / 2) ≤ c := min_le_left _ _
    have h2 : min c (b - (b - c) / 2) ≤ max c (max a (b / 2) - (b - c) / 2) :=
      le_trans (min_le_left _ _) (le_max_left _ _)
    rw [ite_eq_left h1, ite_eq_left h2, add_zero]

lemma uA_0_diag {b : ℝ} (hb : 0 ≤ b) : uA 0 b 0 b = b ^ 3 / 12 := by
  by_cases h0 : b = 0
  · subst h0; unfold uA intSqLinear; norm_num
  · have hpos : 0 < b := lt_of_le_of_ne hb (Ne.symm h0)
    unfold uA intSqLinear; dsimp only
    rw [max_eq_right (by linarith : (0 : ℝ) ≤ b / 2),
        ite_eq_right (by linarith : ¬ b ≤ b / 2),
        min_eq_right (by linarith : b / 2 - (b - b) / 2 ≤ b),
        ite_eq_right (by linarith : ¬ b / 2 - (b - b) / 2 ≤ 0),
        max_eq_right (by linarith : (0 : ℝ) ≤ b / 2 - (b - b) / 2),
        min_eq_left (by linarith : b ≤ b - (b - b) / 2),
        ite_eq_right (by linarith : ¬ b ≤ b / 2 - (b - b) / 2)]
    ring

lemma uA_le_half_high {a b c d : ℝ}
    (hb : 0 < b) (hab : a ≤ b / 2) (hbd : b ≤ d) (hcv : c ≤ d / 2) :
    uA a b c d = (d / 2 - c) * (b / 2) ^ 2 / 2 + b ^ 3 / 48 := by
  unfold uA intSqLinear; dsimp only
  rw [max_eq_right hab,
      ite_eq_right (by linarith : ¬ b ≤ b / 2),
      min_eq_right (by linarith : b / 2 - (b - d) / 2 ≤ d),
      max_eq_right (by linarith : c ≤ b / 2 - (b - d) / 2),
      min_eq_right (by linarith : b - (b - d) / 2 ≤ d),
      ite_eq_right (by linarith : ¬ b - (b - d) / 2 ≤ b / 2 - (b - d) / 2)]
  by_cases heq : c = d / 2
  · rw [ite_eq_left (by linarith : b / 2 - (b - d) / 2 ≤ c), heq]; ring
  · rw [ite_eq_right (fun h => heq (by linarith) : ¬ b / 2 - (b - d) / 2 ≤ c)]; ring

lemma uA_le_half_low {a b c d : ℝ}
    (hb : 0 < b) (hab : a ≤ b / 2) (hd : 0 < d) (hdb : d ≤ b) (hcv : c ≤ d / 2) :
    uA a b c d = (d / 2 - c) * (b / 2) ^ 2 / 2 + (b ^ 3 - (b - d) ^ 3) / 48 := by
  unfold uA intSqLinear; dsimp only
  rw [max_eq_right hab,
      ite_eq_right (by linarith : ¬ b ≤ b / 2),
      min_eq_right (by linarith : b / 2 - (b - d) / 2 ≤ d),
      max_eq_right (by linarith : c ≤ b / 2 - (b - d) / 2),
      min_eq_left (by linarith : d ≤ b - (b - d) / 2),
      ite_eq_right (by linarith : ¬ d ≤ b / 2 - (b - d) / 2)]
  by_cases heq : c = d / 2
  · rw [ite_eq_left (by linarith : b / 2 - (b - d) / 2 ≤ c), heq]; ring
  · rw [ite_eq_right (fun h => heq (by linarith) : ¬ b / 2 - (b - d) / 2 ≤ c)]; ring

lemma uA_diag_of_ge_half {a b : ℝ} (hab : b / 2 ≤ a) (hba : a ≤ b) :
    uA a b a b = (b - a) ^ 3 / 6 := by
  by_cases heq : a = b
  · subst heq; unfold uA intSqLinear; dsimp only
    rw [max_eq_left hab, ite_eq_left le_rfl]; ring
  · have hlt : a < b := lt_of_le_of_ne hba heq
    unfold uA intSqLinear; dsimp only
    rw [max_eq_left hab,
        ite_eq_right (by linarith : ¬ b ≤ a),
        min_eq_right (by linarith : a - (b - b) / 2 ≤ b),
        ite_eq_left (by linarith : a - (b - b) / 2 ≤ a),
        max_eq_right (by linarith : a ≤ a - (b - b) / 2),
        min_eq_left (by linarith : b ≤ b - (b - b) / 2),
        ite_eq_right (by linarith : ¬ b ≤ a - (b - b) / 2)]
    ring

lemma uA_off_pos_high {a b c d : ℝ} (hab : a ≤ b / 2) (hb : 0 < b)
    (h_v1 : b / 2 - (b - d) / 2 ≤ c) (h_v2 : c ≤ (b + d) / 2)
    (h_d : (b + d) / 2 ≤ d) :
    uA a b c d = ((b + d) / 2 - c) ^ 3 / 6 := by
  unfold uA intSqLinear; dsimp only
  rw [max_eq_right hab,
      ite_eq_right (by linarith : ¬ b ≤ b / 2),
      min_eq_right (by linarith : b / 2 - (b - d) / 2 ≤ d),
      ite_eq_left h_v1,
      max_eq_left h_v1,
      min_eq_right (by linarith : b - (b - d) / 2 ≤ d)]
  by_cases hcc : c = (b + d) / 2
  · rw [ite_eq_left (by linarith : b - (b - d) / 2 ≤ c), hcc]; ring
  · rw [ite_eq_right (fun h => hcc (by linarith) : ¬ b - (b - d) / 2 ≤ c)]; ring

lemma uA_zero_of_v2_le {a b c d : ℝ} (hv2 : b - (b - d) / 2 ≤ c) :
    uA a b c d = 0 := by
  unfold uA intSqLinear; dsimp only
  by_cases h : b ≤ max a (b / 2)
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]
    have hL : max a (b / 2) ≤ b := le_of_not_ge h
    have hv1 : max a (b / 2) - (b - d) / 2 ≤ c := by linarith
    have h1 : min d (max a (b / 2) - (b - d) / 2) ≤ c := le_trans (min_le_right _ _) hv1
    have h2 : min d (b - (b - d) / 2) ≤ max c (max a (b / 2) - (b - d) / 2) :=
      le_trans (min_le_right _ _) (le_trans hv2 (le_max_left _ _))
    rw [ite_eq_left h1, ite_eq_left h2, add_zero]

lemma uA_ge_half_flat {a b c d : ℝ} (hab : b / 2 ≤ a) (hba : a < b)
    (hcd : c ≤ d) (hv1 : d ≤ a - (b - d) / 2) :
    uA a b c d = (d - c) * (b - a) ^ 2 / 2 := by
  unfold uA intSqLinear; dsimp only
  rw [max_eq_left hab,
      ite_eq_right (by linarith : ¬ b ≤ a),
      min_eq_left hv1,
      max_eq_right (by linarith : c ≤ a - (b - d) / 2),
      min_eq_left (by linarith : d ≤ b - (b - d) / 2),
      ite_eq_left (by linarith : d ≤ a - (b - d) / 2)]
  by_cases hcd' : d ≤ c
  · rw [ite_eq_left hcd']; have : d = c := le_antisymm hcd' hcd; subst this; ring
  · rw [ite_eq_right hcd']; ring

lemma uA_ge_half_mm {a b c d : ℝ} (hab : b / 2 ≤ a) (hba : a < b)
    (hc : c ≤ a - (b - d) / 2) (hv1d : a - (b - d) / 2 ≤ d)
    (hv2d : b - (b - d) / 2 ≤ d) :
    uA a b c d = (a - (b - d) / 2 - c) * (b - a) ^ 2 / 2 + (b - a) ^ 3 / 6 := by
  unfold uA intSqLinear; dsimp only
  rw [max_eq_left hab,
      ite_eq_right (by linarith : ¬ b ≤ a),
      min_eq_right hv1d,
      max_eq_right hc,
      min_eq_right hv2d,
      ite_eq_right (by linarith : ¬ b - (b - d) / 2 ≤ a - (b - d) / 2)]
  by_cases heq : a - (b - d) / 2 ≤ c
  · have hca : c = a - (b - d) / 2 := le_antisymm hc heq
    rw [ite_eq_left heq, hca]; ring
  · rw [ite_eq_right heq]; ring

lemma uA_ge_half_lm {a b c d : ℝ} (hab : b / 2 ≤ a) (hba : a < b)
    (hc : a - (b - d) / 2 ≤ c) (hcv2 : c ≤ b - (b - d) / 2) (hv2d : b - (b - d) / 2 ≤ d) :
    uA a b c d = (b - (b - d) / 2 - c) ^ 3 / 6 := by
  unfold uA intSqLinear; dsimp only
  rw [max_eq_left hab,
      ite_eq_right (by linarith : ¬ b ≤ a),
      min_eq_right (by linarith : a - (b - d) / 2 ≤ d),
      ite_eq_left hc,
      max_eq_left hc,
      min_eq_right hv2d]
  by_cases heq : b - (b - d) / 2 ≤ c
  · rw [ite_eq_left heq]; have : b - (b - d) / 2 = c := le_antisymm heq hcv2; rw [this]; ring
  · rw [ite_eq_right heq]; ring

lemma uA_ge_half_mr {a b c d : ℝ} (hab : b / 2 ≤ a) (hba : a < b)
    (hc : c ≤ a - (b - d) / 2) (hv1d : a - (b - d) / 2 ≤ d) (hdv2 : d ≤ b - (b - d) / 2) :
    uA a b c d = (a - (b - d) / 2 - c) * (b - a) ^ 2 / 2 +
      ((b - a) ^ 3 - (b - (b - d) / 2 - d) ^ 3) / 6 := by
  unfold uA intSqLinear; dsimp only
  rw [max_eq_left hab,
      ite_eq_right (by linarith : ¬ b ≤ a),
      min_eq_right hv1d,
      max_eq_right hc,
      min_eq_left hdv2]
  have h1 : (if a - (b - d) / 2 ≤ c then 0
      else (a - (b - d) / 2 - c) * (b - a) ^ 2 / 2) =
      (a - (b - d) / 2 - c) * (b - a) ^ 2 / 2 := by
    by_cases hce : a - (b - d) / 2 ≤ c
    · rw [ite_eq_left hce]; have : a - (b - d) / 2 = c := le_antisymm hce hc; rw [this]; ring
    · rw [ite_eq_right hce]
  have h2 : (if d ≤ a - (b - d) / 2 then 0
      else ((b - (b - d) / 2 - (a - (b - d) / 2)) ^ 3 - (b - (b - d) / 2 - d) ^ 3) / 6) =
      ((b - a) ^ 3 - (b - (b - d) / 2 - d) ^ 3) / 6 := by
    by_cases hde : d ≤ a - (b - d) / 2
    · have hda : d = a - (b - d) / 2 := le_antisymm hde hv1d
      rw [ite_eq_left hde]
      have hba_eq : b - a = b - (b - d) / 2 - d := by linarith
      rw [hba_eq]; ring
    · rw [ite_eq_right hde]; ring
  rw [h1, h2]

lemma uA_ge_half_lr {a b c d : ℝ} (hab : b / 2 ≤ a) (hba : a < b)
    (hc : a - (b - d) / 2 ≤ c) (hcd : c ≤ d) (hdv2 : d ≤ b - (b - d) / 2) :
    uA a b c d = ((b - (b - d) / 2 - c) ^ 3 - (b - (b - d) / 2 - d) ^ 3) / 6 := by
  unfold uA intSqLinear; dsimp only
  rw [max_eq_left hab,
      ite_eq_right (by linarith : ¬ b ≤ a),
      min_eq_right (by linarith : a - (b - d) / 2 ≤ d),
      ite_eq_left hc,
      max_eq_left hc,
      min_eq_left hdv2]
  by_cases heq : d ≤ c
  · rw [ite_eq_left heq]; have : d = c := le_antisymm heq hcd; subst this; ring
  · rw [ite_eq_right heq]; ring

/-! ### Part 1: Self-term Nonnegativity (`selfTerm m b ≥ 0`) -/

lemma selfTerm_unit_nonneg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : 0 ≤ selfTerm t 1 := by
  unfold selfTerm
  by_cases h0 : t = 0
  · subst h0
    have hz1 : uA 0 0 0 0 = 0 := uA_zero_left 0 0
    have hz2 : uA 0 0 0 1 = 0 := uA_zero_left 0 1
    have hz3 : uA 0 1 0 0 = 0 := uA_zero_right 0 1 0
    rw [hz1, hz2, hz3]; linarith
  · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h0)
    by_cases hth : t ≤ 1 / 2
    · have h1 := uA_0_diag (by norm_num : (0 : ℝ) ≤ 1)
      have h2 := uA_0_diag ht0
      have h3 := uA_le_half_high htpos (by linarith : (0 : ℝ) ≤ t / 2) ht1
        (by linarith : t ≤ 1 / 2)
      have h4 := uA_le_half_low (by norm_num : (0 : ℝ) < 1) (by linarith : t ≤ 1 / 2)
        htpos ht1 (by linarith : (0 : ℝ) ≤ t / 2)
      have h5 := uA_le_half_high (by norm_num : (0 : ℝ) < 1) (by linarith : t ≤ 1 / 2)
        le_rfl (by linarith : t ≤ 1 / 2)
      have : uA 0 1 0 1 - uA 0 t 0 t - uA 0 t t 1 - uA t 1 0 t - uA t 1 t 1 = 0 := by
        rw [h1, h2, h3, h4, h5]; ring
      linarith
    · push Not at hth
      by_cases h1eq : t = 1
      · subst h1eq
        have hz1 : uA 1 1 0 1 = 0 := by unfold uA; norm_num
        have hz2 : uA 1 1 1 1 = 0 := by unfold uA; norm_num
        have hz3 : uA 0 1 1 1 = 0 := uA_zero_right 0 1 1
        rw [hz1, hz2, hz3]; linarith
      · have htlt : t < 1 := lt_of_le_of_ne ht1 h1eq
        have h1 := uA_0_diag (by norm_num : (0 : ℝ) ≤ 1)
        have h2 := uA_0_diag ht0
        have h3 := uA_off_pos_high (by linarith : (0 : ℝ) ≤ t / 2) htpos
          (by linarith : t / 2 - (t - 1) / 2 ≤ t)
          (by linarith : t ≤ (t + 1) / 2)
          (by linarith : (t + 1) / 2 ≤ 1)
        have h4 : uA t 1 0 t =
            ((3 * t - 1) / 2) * (1 - t) ^ 2 / 2 +
            (((1 + t) / 2 - (3 * t - 1) / 2) ^ 3 - ((1 + t) / 2 - t) ^ 3) / 6 := by
          unfold uA intSqLinear; dsimp only
          rw [max_eq_left hth.le,
              ite_eq_right (by linarith : ¬ (1 : ℝ) ≤ t),
              min_eq_right (by linarith : t - (1 - t) / 2 ≤ t),
              ite_eq_right (by linarith : ¬ t - (1 - t) / 2 ≤ 0),
              max_eq_right (by linarith : (0 : ℝ) ≤ t - (1 - t) / 2),
              min_eq_left (by linarith : t ≤ 1 - (1 - t) / 2),
              ite_eq_right (by linarith : ¬ t ≤ t - (1 - t) / 2)]
          ring
        have h5 := uA_diag_of_ge_half (by linarith : (1 : ℝ) / 2 ≤ t) ht1
        have heq : uA 0 1 0 1 - uA 0 t 0 t - uA 0 t t 1 - uA t 1 0 t - uA t 1 t 1 =
            t * (t - 1 / 2) * (1 - t) / 2 := by
          rw [h1, h2, h3, h4, h5]; ring
        rw [heq]
        have h1 : 0 ≤ t * (t - 1 / 2) := mul_nonneg ht0 (by linarith)
        have h2 : 0 ≤ 1 - t := by linarith
        exact div_nonneg (mul_nonneg h1 h2) (by norm_num)

lemma selfTerm_nonneg {m b : ℝ} (hm : 0 ≤ m) (hmb : m ≤ b) : 0 ≤ selfTerm m b := by
  by_cases hb0 : b = 0
  · subst hb0
    have hm0 : m = 0 := le_antisymm hmb hm
    subst hm0; unfold selfTerm; rw [uA_zero_left]; ring_nf; linarith
  · have hbpos : 0 < b := lt_of_le_of_ne (le_trans hm hmb) (Ne.symm hb0)
    have hscale : selfTerm m b = b ^ 3 * selfTerm (m / b) 1 := by
      unfold selfTerm
      have hm_eq : b * (m / b) = m := mul_div_cancel₀ m (ne_of_gt hbpos)
      have h1_eq : b * (1 : ℝ) = b := mul_one b
      have h0_eq : b * (0 : ℝ) = 0 := mul_zero b
      have hs : ∀ a1 b1 c1 d1 : ℝ,
          b ^ 3 * uA a1 b1 c1 d1 = uA (b * a1) (b * b1) (b * c1) (b * d1) :=
        fun a1 b1 c1 d1 => (uA_scale hbpos a1 b1 c1 d1).symm
      rw [mul_sub, mul_sub, mul_sub, mul_sub, hs, hs, hs, hs, hs, hm_eq, h1_eq, h0_eq]
    rw [hscale]
    exact mul_nonneg (by positivity)
      (selfTerm_unit_nonneg (div_nonneg hm hbpos.le) ((div_le_one hbpos).mpr hmb))

/-! ### Part 2: Right Cross-term Nonnegativity (`crossRight m b c d ≥ 0`) -/

lemma uA_0_x_c_1_ge_half {x c : ℝ} (hx0 : 0 ≤ x) (hxc : x ≤ c) (hc : 1 / 2 ≤ c) (hc1 : c ≤ 1) :
    uA 0 x c 1 = if x ≤ 2 * c - 1 then 0 else ((x + 1) / 2 - c) ^ 3 / 6 := by
  by_cases hx0' : x = 0
  · subst hx0'
    rw [uA_zero_left, ite_eq_left (by linarith)]
  · have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx0')
    by_cases h : x ≤ 2 * c - 1
    · rw [ite_eq_left h]
      exact uA_zero_of_v2_le (by linarith)
    · rw [ite_eq_right h]
      exact uA_off_pos_high (by linarith) hxpos (by linarith) (by linarith) (by linarith)

lemma uA_c_1_0_x_ge_half {x c : ℝ} (hx0 : 0 ≤ x) (hxc : x ≤ c) (hc : 1 / 2 ≤ c) (hc1 : c ≤ 1) :
    uA c 1 0 x = if x ≤ 2 * c - 1 then x * (1 - c) ^ 2 / 2
                 else (c - (1 - x) / 2) * (1 - c) ^ 2 / 2 +
                   ((1 - c) ^ 3 - (1 - (1 - x) / 2 - x) ^ 3) / 6 := by
  by_cases hc1' : c = 1
  · subst hc1'
    have h0 : uA 1 1 0 x = 0 := by unfold uA; norm_num
    rw [h0]
    split_ifs with h
    · ring
    · have : x = 1 := by linarith
      subst this; ring
  · have hclt : c < 1 := lt_of_le_of_ne hc1 hc1'
    by_cases h : x ≤ 2 * c - 1
    · rw [ite_eq_left h]
      have := uA_ge_half_flat (by linarith : (1 : ℝ) / 2 ≤ c) hclt hx0 (by linarith : x ≤ c - (1 - x) / 2)
      linarith
    · rw [ite_eq_right h]
      have := uA_ge_half_mr (by linarith : (1 : ℝ) / 2 ≤ c) hclt
        (by linarith : (0 : ℝ) ≤ c - (1 - x) / 2)
        (by linarith : c - (1 - x) / 2 ≤ x)
        (by linarith : x ≤ 1 - (1 - x) / 2)
      linarith

lemma crossRight_unit_nonneg {m b c : ℝ}
    (hm : 0 ≤ m) (hmb : m ≤ b) (hbc : b ≤ c) (hc1 : c ≤ 1) :
    0 ≤ crossRight m b c 1 := by
  unfold crossRight
  by_cases hc_half : 1 / 2 ≤ c
  · -- Case c ≥ 1/2: regions R2, R3, R4, R6, R7, R8, R9
    have hc1_cases : c = 1 ∨ c < 1 := eq_or_lt_of_le hc1
    rcases hc1_cases with rfl | hclt
    · -- Subcase c = 1: all 6 terms vanish!
      have hz1 : uA 1 1 0 b = 0 := by unfold uA; norm_num
      have hz2 : uA 1 1 0 m = 0 := by unfold uA; norm_num
      have hz3 : uA 1 1 m b = 0 := by unfold uA; norm_num
      have hz4 : uA 0 b 1 1 = 0 := uA_zero_right 0 b 1
      have hz5 : uA 0 m 1 1 = 0 := uA_zero_right 0 m 1
      have hz6 : uA m b 1 1 = 0 := uA_zero_right m b 1
      rw [hz1, hz2, hz3, hz4, hz5, hz6]; norm_num
    · have h0b := uA_0_x_c_1_ge_half (le_trans hm hmb) hbc hc_half hc1
      have h0m := uA_0_x_c_1_ge_half hm (le_trans hmb hbc) hc_half hc1
      have hc0b := uA_c_1_0_x_ge_half (le_trans hm hmb) hbc hc_half hc1
      have hc0m := uA_c_1_0_x_ge_half hm (le_trans hmb hbc) hc_half hc1
      by_cases hmb_eq : m = b
      · subst hmb_eq
        have hz1 : uA m m c 1 = 0 := by unfold uA; rw [max_eq_left (by linarith : m / 2 ≤ m), ite_eq_left le_rfl]
        have hz2 : uA c 1 m m = 0 := uA_zero_right c 1 m
        rw [hz1, hz2]; linarith
      · have hmblt : m < b := lt_of_le_of_ne hmb hmb_eq
        by_cases hb_cut : b ≤ 2 * c - 1
        · -- R2, R6: all terms cancel to 0!
          have hm_cut : m ≤ 2 * c - 1 := le_trans hmb hb_cut
          have hmb_c : uA m b c 1 = 0 := uA_zero_of_v2_le (by linarith)
          have hcm_b : uA c 1 m b = (b - m) * (1 - c) ^ 2 / 2 :=
            uA_ge_half_flat (by linarith) hclt hmb (by linarith)
          have hzero : (uA 0 b c 1 - uA 0 m c 1 - uA m b c 1) +
              (uA c 1 0 b - uA c 1 0 m - uA c 1 m b) = 0 := by
            rw [h0b, h0m, hc0b, hc0m, ite_eq_left hb_cut, ite_eq_left hm_cut,
                ite_eq_left hb_cut, ite_eq_left hm_cut, hmb_c, hcm_b]; ring
          linarith
        · -- R3, R7: m ≤ 2c - 1 < b
          push Not at hb_cut
          by_cases hm_cut : m ≤ 2 * c - 1
          · have hmb_c : uA m b c 1 = ((b + 1) / 2 - c) ^ 3 / 6 := by
              by_cases hm_half : m ≤ b / 2
              · exact uA_off_pos_high hm_half (by linarith) (by linarith) (by linarith) (by linarith)
              · push Not at hm_half
                have := uA_ge_half_lm (c := c) (d := 1) hm_half.le hmblt (by linarith) (by linarith) (by linarith)
                linarith
            have hcm_b : uA c 1 m b = (c - (1 - b) / 2 - m) * (1 - c) ^ 2 / 2 +
                ((1 - c) ^ 3 - (1 - (1 - b) / 2 - b) ^ 3) / 6 := by
              have := uA_ge_half_mr (by linarith : (1 : ℝ) / 2 ≤ c) hclt
                (by linarith : m ≤ c - (1 - b) / 2)
                (by linarith : c - (1 - b) / 2 ≤ b)
                (by linarith : b ≤ 1 - (1 - b) / 2)
              linarith
            have hzero : (uA 0 b c 1 - uA 0 m c 1 - uA m b c 1) +
                (uA c 1 0 b - uA c 1 0 m - uA c 1 m b) = 0 := by
              rw [h0b, h0m, hc0b, hc0m, ite_eq_right (not_le.mpr hb_cut), ite_eq_left hm_cut,
                  ite_eq_right (not_le.mpr hb_cut), ite_eq_left hm_cut, hmb_c, hcm_b]; ring
            linarith
          · push Not at hm_cut
            by_cases h2mb : 2 * m - b ≤ 2 * c - 1
            · -- R4, R8: (1 + m - 2c)^2 * (2 - c - m) / 24 ≥ 0!
              have hmb_c : uA m b c 1 = ((b + 1) / 2 - c) ^ 3 / 6 := by
                by_cases hm_half : m ≤ b / 2
                · exact uA_off_pos_high hm_half (by linarith) (by linarith) (by linarith) (by linarith)
                · push Not at hm_half
                  have := uA_ge_half_lm (c := c) (d := 1) hm_half.le hmblt (by linarith) (by linarith) (by linarith)
                  linarith
              have hcm_b : uA c 1 m b =
                  (c - (1 - b) / 2 - m) * (1 - c) ^ 2 / 2 +
                  ((1 - c) ^ 3 - (1 - (1 - b) / 2 - b) ^ 3) / 6 := by
                have := uA_ge_half_mr (by linarith : (1 : ℝ) / 2 ≤ c) hclt
                  (by linarith : m ≤ c - (1 - b) / 2)
                  (by linarith : c - (1 - b) / 2 ≤ b)
                  (by linarith : b ≤ 1 - (1 - b) / 2)
                linarith
              have heq :
                  (uA 0 b c 1 - uA 0 m c 1 - uA m b c 1) +
                    (uA c 1 0 b - uA c 1 0 m - uA c 1 m b) =
                  (1 + m - 2 * c) ^ 2 * (2 - c - m) / 24 := by
                rw [h0b, h0m, hc0b, hc0m, ite_eq_right (not_le.mpr hb_cut),
                    ite_eq_right (not_le.mpr hm_cut), ite_eq_right (not_le.mpr hb_cut),
                    ite_eq_right (not_le.mpr hm_cut), hmb_c, hcm_b]
                ring
              rw [heq]
              have h2cm : 0 ≤ 2 - c - m := by linarith
              exact div_nonneg (mul_nonneg (sq_nonneg _) h2cm) (by norm_num)
            · -- R9: 24 * crossRight = (b - m) * (6su + 3r(u - s) - r^2) ≥ (b - m) * (6su + 5r^2) ≥ 0!
              push Not at h2mb
              have hm_half : b / 2 ≤ m := by linarith
              have hmb_c : uA m b c 1 =
                  (m - (b - 1) / 2 - c) * (b - m) ^ 2 / 2 + (b - m) ^ 3 / 6 :=
                uA_ge_half_mm hm_half hmblt (by linarith) (by linarith) (by linarith)
              have hcm_b : uA c 1 m b =
                  ((1 - (1 - b) / 2 - m) ^ 3 - (1 - (1 - b) / 2 - b) ^ 3) / 6 :=
                uA_ge_half_lr (by linarith : (1 : ℝ) / 2 ≤ c) hclt
                  (by linarith : c - (1 - b) / 2 ≤ m) hmb (by linarith : b ≤ 1 - (1 - b) / 2)
              set u : ℝ := 1 - c
              set s : ℝ := (2 * m - b) - (2 * c - 1)
              set r : ℝ := b - m
              have hu : 0 ≤ u := by linarith
              have hs : 0 ≤ s := by linarith
              have hr : 0 ≤ r := by linarith
              have hsr : s + 2 * r ≤ u := by simp only [u, s, r]; linarith
              have heq :
                  (uA 0 b c 1 - uA 0 m c 1 - uA m b c 1) +
                    (uA c 1 0 b - uA c 1 0 m - uA c 1 m b) =
                  r * (6 * s * u + 3 * r * (u - s) - r ^ 2) / 24 := by
                rw [h0b, h0m, hc0b, hc0m, ite_eq_right (not_le.mpr hb_cut),
                    ite_eq_right (not_le.mpr hm_cut), ite_eq_right (not_le.mpr hb_cut),
                    ite_eq_right (not_le.mpr hm_cut), hmb_c, hcm_b]
                simp only [u, s, r]; ring
              rw [heq]
              have hinner : 0 ≤ 6 * s * u + 3 * r * (u - s) - r ^ 2 := by nlinarith
              exact div_nonneg (mul_nonneg hr hinner) (by norm_num)
  · -- Case c < 1/2: regions R1 and R5
    push Not at hc_half
    by_cases hm0 : m = 0
    · subst hm0
      rw [uA_zero_left, uA_zero_right c 1 0]; ring_nf; linarith
    · have hmpos : 0 < m := lt_of_le_of_ne hm (Ne.symm hm0)
      have hbpos : 0 < b := lt_of_lt_of_le hmpos hmb
      have h0b := uA_le_half_high hbpos (by linarith : (0 : ℝ) ≤ b / 2) (le_trans hbc hc1)
        (by linarith : c ≤ 1 / 2)
      have h0m := uA_le_half_high hmpos (by linarith : (0 : ℝ) ≤ m / 2) (le_trans hmb (le_trans hbc hc1))
        (by linarith : c ≤ 1 / 2)
      have hc0b := uA_le_half_low (by norm_num : (0 : ℝ) < 1) hc_half.le hbpos (le_trans hbc hc1)
        (by linarith : (0 : ℝ) ≤ b / 2)
      have hc0m := uA_le_half_low (by norm_num : (0 : ℝ) < 1) hc_half.le hmpos (le_trans hmb (le_trans hbc hc1))
        (by linarith : (0 : ℝ) ≤ m / 2)
      by_cases hm_half : m ≤ b / 2
      · -- R1: crossRight = m^2 * (3c - m) / 24 ≥ 0!
        have hmb_c := uA_le_half_high hbpos hm_half (le_trans hbc hc1) (by linarith : c ≤ 1 / 2)
        have hcm_b := uA_le_half_low (by norm_num : (0 : ℝ) < 1) hc_half.le hbpos (le_trans hbc hc1) hm_half
        have heq :
            (uA 0 b c 1 - uA 0 m c 1 - uA m b c 1) +
              (uA c 1 0 b - uA c 1 0 m - uA c 1 m b) =
            m ^ 2 * (3 * c - m) / 24 := by
          rw [h0b, h0m, hc0b, hc0m, hmb_c, hcm_b]; ring
        rw [heq]
        have h3cm : 0 ≤ 3 * c - m := by linarith
        exact div_nonneg (mul_nonneg (sq_nonneg m) h3cm) (by norm_num)
      · -- R5: 24 * crossRight = (b - m) * Q5(m, b, c) ≥ 0!
        push Not at hm_half
        by_cases hmb_eq : m = b
        · subst hmb_eq
          have hz1 : uA m m c 1 = 0 := by unfold uA; rw [max_eq_left (by linarith : m / 2 ≤ m), ite_eq_left le_rfl]
          have hz2 : uA c 1 m m = 0 := uA_zero_right c 1 m
          rw [hz1, hz2]; linarith
        · have hmblt : m < b := lt_of_le_of_ne hmb hmb_eq
          have hmb_c : uA m b c 1 =
              (m - (b - 1) / 2 - c) * (b - m) ^ 2 / 2 + (b - m) ^ 3 / 6 :=
            uA_ge_half_mm hm_half.le hmblt (by linarith) (by linarith) (by linarith)
          have hcm_b : uA c 1 m b =
              ((1 - (1 - b) / 2 - m) ^ 3 - (1 - (1 - b) / 2 - b) ^ 3) / 6 := by
            unfold uA intSqLinear; dsimp only
            rw [max_eq_right hc_half.le,
                ite_eq_right (by norm_num : ¬ (1 : ℝ) ≤ 1 / 2),
                min_eq_right (by linarith : (1 : ℝ) / 2 - (1 - b) / 2 ≤ b),
                ite_eq_left (by linarith : (1 : ℝ) / 2 - (1 - b) / 2 ≤ m),
                max_eq_left (by linarith : (1 : ℝ) / 2 - (1 - b) / 2 ≤ m),
                min_eq_left (by linarith : b ≤ 1 - (1 - b) / 2),
                ite_eq_right (by linarith : ¬ b ≤ m)]
            ring
          set Q5 : ℝ := 6 * (2 * m - b) + 3 * c * (3 * b - 5 * m) + (b - m) * (2 * b - 5 * m)
          have heq :
              (uA 0 b c 1 - uA 0 m c 1 - uA m b c 1) +
                (uA c 1 0 b - uA c 1 0 m - uA c 1 m b) =
              (b - m) * Q5 / 24 := by
            rw [h0b, h0m, hc0b, hc0m, hmb_c, hcm_b]
            simp only [Q5]; ring
          rw [heq]
          have hQ5_nn : 0 ≤ Q5 := by
            -- Q5 is affine in c ∈ [b, 1/2], so min is attained at c = b or c = 1/2.
            -- Writing t = m / b ∈ [1/2, 1]: both endpoints are affine in b ∈ [0, 1/2],
            -- nonnegative at b = 0, and equal to b * (5t^2 + 2t - 1) / 2 ≥ 5b/8 ≥ 0 at b = 1/2!
            set t : ℝ := m / b
            have ht_eq : m = t * b := (div_mul_cancel₀ m (ne_of_gt hbpos)).symm
            have ht0 : 1 / 2 ≤ t := (le_div_iff₀ hbpos).mpr (by linarith)
            have ht1 : t ≤ 1 := (div_le_one hbpos).mpr hmb
            have hhalf_val : 0 ≤ 5 * t ^ 2 + 2 * t - 1 := by nlinarith
            have hQb : 0 ≤ 6 * (2 * m - b) + 3 * b * (3 * b - 5 * m) + (b - m) * (2 * b - 5 * m) := by
              have hfac : 6 * (2 * m - b) + 3 * b * (3 * b - 5 * m) + (b - m) * (2 * b - 5 * m) =
                  b * ((1 - 2 * b) * (6 * (2 * t - 1)) + 2 * b * ((5 * t ^ 2 + 2 * t - 1) / 2)) := by
                rw [ht_eq]; ring
              rw [hfac]
              have h1 : 0 ≤ 1 - 2 * b := by linarith
              have h2 : 0 ≤ 6 * (2 * t - 1) := by linarith
              have h3 : 0 ≤ 2 * b * ((5 * t ^ 2 + 2 * t - 1) / 2) := by positivity
              exact mul_nonneg hbpos.le (add_nonneg (mul_nonneg h1 h2) h3)
            have hQh : 0 ≤ 6 * (2 * m - b) + 3 * (1 / 2) * (3 * b - 5 * m) + (b - m) * (2 * b - 5 * m) := by
              have hfac : 6 * (2 * m - b) + 3 * (1 / 2) * (3 * b - 5 * m) + (b - m) * (2 * b - 5 * m) =
                  b * ((1 - 2 * b) * (3 / 2 * (3 * t - 1)) + 2 * b * ((5 * t ^ 2 + 2 * t - 1) / 2)) := by
                rw [ht_eq]; ring
              rw [hfac]
              have h1 : 0 ≤ 1 - 2 * b := by linarith
              have h2 : 0 ≤ 3 / 2 * (3 * t - 1) := by linarith
              have h3 : 0 ≤ 2 * b * ((5 * t ^ 2 + 2 * t - 1) / 2) := by positivity
              exact mul_nonneg hbpos.le (add_nonneg (mul_nonneg h1 h2) h3)
            -- Linear interpolation between c = b and c = 1/2:
            by_cases hcb_eq : b = 1 / 2
            · have hc_eq : c = b := by linarith
              simp only [Q5, hc_eq]; exact hQb
            · have hden : 0 < 1 / 2 - b := by linarith
              set α : ℝ := (1 / 2 - c) / (1 / 2 - b)
              have hα0 : 0 ≤ α := div_nonneg (by linarith) hden.le
              have hα1 : 0 ≤ 1 - α := by
                have : α ≤ 1 := (div_le_one hden).mpr (by linarith)
                linarith
              have hc_lin : c = α * b + (1 - α) * (1 / 2) := by
                simp only [α]
                have h2 : 1 - 2 * b ≠ 0 := by linarith
                field_simp [ne_of_gt hden, h2]
                ring
              have hQ_lin : Q5 =
                  α * (6 * (2 * m - b) + 3 * b * (3 * b - 5 * m) + (b - m) * (2 * b - 5 * m)) +
                  (1 - α) * (6 * (2 * m - b) + 3 * (1 / 2) * (3 * b - 5 * m) + (b - m) * (2 * b - 5 * m)) := by
                simp only [Q5]; rw [hc_lin]; ring
              rw [hQ_lin]
              exact add_nonneg (mul_nonneg hα0 hQb) (mul_nonneg hα1 hQh)
          exact div_nonneg (mul_nonneg (by linarith) hQ5_nn) (by norm_num)

lemma crossRight_nonneg {m b c d : ℝ}
    (hm : 0 ≤ m) (hmb : m ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    0 ≤ crossRight m b c d := by
  by_cases hd0 : d = 0
  · subst hd0
    have hm0 : m = 0 := by linarith
    have hb0 : b = 0 := by linarith
    have hc0 : c = 0 := by linarith
    subst hm0; subst hb0; subst hc0
    unfold crossRight; rw [uA_zero_left]; ring_nf; linarith
  · have hdpos : 0 < d := lt_of_le_of_ne (le_trans hm (le_trans hmb (le_trans hbc hcd))) (Ne.symm hd0)
    have hscale : crossRight m b c d = d ^ 3 * crossRight (m / d) (b / d) (c / d) 1 := by
      unfold crossRight
      have hm_eq : d * (m / d) = m := mul_div_cancel₀ m (ne_of_gt hdpos)
      have hb_eq : d * (b / d) = b := mul_div_cancel₀ b (ne_of_gt hdpos)
      have hc_eq : d * (c / d) = c := mul_div_cancel₀ c (ne_of_gt hdpos)
      have h1_eq : d * (1 : ℝ) = d := mul_one d
      have h0_eq : d * (0 : ℝ) = 0 := mul_zero d
      have hs : ∀ a1 b1 c1 d1 : ℝ,
          d ^ 3 * uA a1 b1 c1 d1 = uA (d * a1) (d * b1) (d * c1) (d * d1) :=
        fun a1 b1 c1 d1 => (uA_scale hdpos a1 b1 c1 d1).symm
      rw [mul_add, mul_sub, mul_sub, mul_sub, mul_sub, hs, hs, hs, hs, hs, hs,
          hm_eq, hb_eq, hc_eq, h1_eq, h0_eq]
    rw [hscale]
    exact mul_nonneg (by positivity)
      (crossRight_unit_nonneg
        (div_nonneg hm hdpos.le)
        (div_le_div_of_nonneg_right hmb hdpos.le)
        (div_le_div_of_nonneg_right hbc hdpos.le)
        ((div_le_one hdpos).mpr hcd))

/-! ### Part 3: Full Theorem over ALL Finite Symmetric Interval Partitions -/

/-- Recursive sum over a list of cells. -/
def listSum (f : ℝ × ℝ → ℝ) : List (ℝ × ℝ) → ℝ
  | [] => 0
  | x :: xs => f x + listSum f xs

lemma listSum_add (f g : ℝ × ℝ → ℝ) (xs : List (ℝ × ℝ)) :
    listSum (fun x => f x + g x) xs = listSum f xs + listSum g xs := by
  induction xs with
  | nil => simp [listSum]
  | cons x xs ih => simp [listSum, ih]; ring

lemma listSum_sub (f g : ℝ × ℝ → ℝ) (xs : List (ℝ × ℝ)) :
    listSum (fun x => f x - g x) xs = listSum f xs - listSum g xs := by
  induction xs with
  | nil => simp [listSum]
  | cons x xs ih => simp [listSum, ih]; ring

lemma listSum_nonneg {f : ℝ × ℝ → ℝ} {xs : List (ℝ × ℝ)} (h : ∀ x ∈ xs, 0 ≤ f x) :
    0 ≤ listSum f xs := by
  induction xs with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp only [listSum]
    exact add_nonneg (h x (List.mem_cons.mpr (Or.inl rfl)))
      (ih (fun y hy => h y (List.mem_cons.mpr (Or.inr hy))))

/-- Total expected buyer welfare of a finite symmetric interval partition `cs`. -/
def welfare (cs : List (ℝ × ℝ)) : ℝ :=
  2 * listSum (fun I => listSum (fun J => uA I.1 I.2 J.1 J.2) cs) cs

/-- Exact algebraic decomposition of merging the leftmost two cells `(0, m)` and `(m, b)`. -/
lemma welfare_merge_diff (m b : ℝ) (rest : List (ℝ × ℝ)) :
    welfare ((0, b) :: rest) - welfare ((0, m) :: (m, b) :: rest) =
    2 * (selfTerm m b + listSum (fun K => crossRight m b K.1 K.2) rest) := by
  unfold welfare selfTerm crossRight
  have hrow_diff :
      ∀ (xs : List (ℝ × ℝ)),
      listSum (fun I => uA I.1 I.2 0 b + listSum (fun J => uA I.1 I.2 J.1 J.2) rest) xs -
      listSum (fun I => uA I.1 I.2 0 m + (uA I.1 I.2 m b + listSum (fun J => uA I.1 I.2 J.1 J.2) rest)) xs =
      listSum (fun I => uA I.1 I.2 0 b - uA I.1 I.2 0 m - uA I.1 I.2 m b) xs := by
    intro xs
    induction xs with
    | nil => simp [listSum]
    | cons x xs ih => simp only [listSum]; linarith
  have h1 := hrow_diff rest
  have hcross :
      listSum (fun K => uA 0 b K.1 K.2) rest -
        listSum (fun K => uA 0 m K.1 K.2) rest -
        listSum (fun K => uA m b K.1 K.2) rest +
      listSum (fun I => uA I.1 I.2 0 b - uA I.1 I.2 0 m - uA I.1 I.2 m b) rest =
      listSum (fun K =>
        (uA 0 b K.1 K.2 - uA 0 m K.1 K.2 - uA m b K.1 K.2) +
          (uA K.1 K.2 0 b - uA K.1 K.2 0 m - uA K.1 K.2 m b)) rest := by
    rw [listSum_add, listSum_sub, listSum_sub, listSum_sub, listSum_sub]
  simp only [listSum]
  linarith

/-- Validity predicate for a contiguous chain of intervals partitioning `[lo, hi]`. -/
inductive ValidChain : ℝ → ℝ → List (ℝ × ℝ) → Prop
  | nil (x : ℝ) : ValidChain x x []
  | cons {lo mid hi : ℝ} {rest : List (ℝ × ℝ)}
      (h : lo ≤ mid) (hrest : ValidChain mid hi rest) :
      ValidChain lo hi ((lo, mid) :: rest)

lemma ValidChain_mem_ge {lo hi : ℝ} {cs : List (ℝ × ℝ)} (hv : ValidChain lo hi cs) :
    ∀ K ∈ cs, lo ≤ K.1 ∧ K.1 ≤ K.2 := by
  induction hv with
  | nil _ => intro K hK; cases hK
  | cons h hrest ih =>
    intro K hK
    rcases List.mem_cons.mp hK with rfl | hmem
    · exact ⟨le_refl _, h⟩
    · have ⟨h1, h2⟩ := ih K hmem
      exact ⟨le_trans h h1, h2⟩

/-- Main induction: for any valid chain `rest` covering `[m, 1]` with `0 ≤ m`,
    `welfare ((0, m) :: rest) ≤ 1 / 6`. -/
lemma welfare_chain_le_one_sixth :
    ∀ (rest : List (ℝ × ℝ)) (m : ℝ), 0 ≤ m → ValidChain m 1 rest →
      welfare ((0, m) :: rest) ≤ 1 / 6 := by
  intro rest
  induction rest with
  | nil =>
    intro m hm hv
    cases hv
    unfold welfare
    simp only [listSum, add_zero]
    rw [uA_0_diag (by norm_num : (0 : ℝ) ≤ 1)]
    norm_num
  | cons _ rest' ih =>
    intro m hm hv
    cases hv with
    | @cons _ b _ _ hmb hrest =>
      have hmerge : welfare ((0, m) :: (m, b) :: rest') ≤ welfare ((0, b) :: rest') := by
        have hdiff := welfare_merge_diff m b rest'
        have hS : 0 ≤ selfTerm m b := selfTerm_nonneg hm hmb
        have hC : 0 ≤ listSum (fun K => crossRight m b K.1 K.2) rest' :=
          listSum_nonneg (fun K hK => by
            have ⟨h1, h2⟩ := ValidChain_mem_ge hrest K hK
            exact crossRight_nonneg hm hmb h1 h2)
        linarith
      exact le_trans hmerge (ih b (le_trans hm hmb) hrest)

/-- **Main Theorem (Conjecture 3.3 of Halpern, Kehne, and Tucker-Foltz, IJCAI 2022):**
    For ALL finite symmetric interval partitions `P` of `[0, 1]` (`ValidChain 0 1 P`),
    total expected buyer welfare is at most the nondisclosure welfare `1 / 6`. -/
theorem sym_interval_disclosure_le_one_sixth {P : List (ℝ × ℝ)}
    (hP : ValidChain 0 1 P) :
    welfare P ≤ 1 / 6 := by
  generalize hlo : (0 : ℝ) = lo at hP
  generalize hhi : (1 : ℝ) = hi at hP
  cases hP with
  | nil =>
    have : (0 : ℝ) = 1 := hlo.trans hhi.symm
    norm_num at this
  | cons h0m hrest =>
    subst hlo; subst hhi
    exact welfare_chain_le_one_sixth _ _ h0m hrest

/-! ### Part 4: ALL symmetric interval partitions, finite or infinite

The class below is every partition of `[0, 1]` into intervals (order-connected sets), with no
finiteness or countability assumption: countably many cells accumulating anywhere, and
single-point cells (even uncountably many, as off a Cantor set), are all allowed.
Symmetric means both buyers use the same partition. -/

open MeasureTheory Filter Set
open scoped Topology

/-- A partition of `[0, 1]` into intervals. -/
structure IntervalPartition where
  cells : Set (Set ℝ)
  nonempty : ∀ C ∈ cells, C.Nonempty
  ordConnected : ∀ C ∈ cells, C.OrdConnected
  disjoint : cells.PairwiseDisjoint id
  cover : ⋃₀ cells = Icc (0 : ℝ) 1

/-- Myerson payoff of a buyer with value `x` in a cell with endpoints `a, b`, facing a rival with
value `y` in a cell with upper endpoint `d`: the buyer wins iff
`x ≥ max {a, b/2, y + (b - d)/2}` and pays that threshold. -/
def payoff (a b d x y : ℝ) : ℝ := max 0 (x - max (max a (b / 2)) (y + (b - d) / 2))

namespace IntervalPartition

variable (P : IntervalPartition)

open Classical in
/-- The cell containing `x` (empty if `x ∉ [0, 1]`). -/
def cell (x : ℝ) : Set ℝ := if h : ∃ C ∈ P.cells, x ∈ C then h.choose else ∅

/-- Lower endpoint of the cell of `x`. -/
def lower (x : ℝ) : ℝ := sInf (P.cell x)

/-- Upper endpoint of the cell of `x`. -/
def upper (x : ℝ) : ℝ := sSup (P.cell x)

/-- Buyer A's ex-post payoff at the value pair `(x, y)`. -/
def pay (x y : ℝ) : ℝ := payoff (P.lower x) (P.upper x) (P.upper y) x y

/-- Expected total buyer welfare, `v_A, v_B` independent uniform on `[0, 1]`. -/
def welfare : ℝ :=
  ∫ z : ℝ × ℝ, (P.pay z.1 z.2 + P.pay z.2 z.1)
    ∂((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc (0 : ℝ) 1)))

variable {P} {x y z : ℝ}

lemma cell_spec (hx : x ∈ Icc (0 : ℝ) 1) : P.cell x ∈ P.cells ∧ x ∈ P.cell x := by
  have h : ∃ C ∈ P.cells, x ∈ C := by
    rw [← P.cover] at hx; exact mem_sUnion.mp hx
  unfold cell; rw [dite_eq_left h]; exact h.choose_spec

lemma cell_eq_of_mem {C : Set ℝ} (hC : C ∈ P.cells) (hx : x ∈ C) : P.cell x = C := by
  have hx1 : x ∈ Icc (0 : ℝ) 1 := by rw [← P.cover]; exact mem_sUnion.mpr ⟨C, hC, hx⟩
  obtain ⟨h1, h2⟩ := cell_spec (P := P) hx1
  exact P.disjoint.elim h1 hC (not_disjoint_iff.mpr ⟨x, h2, hx⟩)

lemma cell_subset (hx : x ∈ Icc (0 : ℝ) 1) : P.cell x ⊆ Icc (0 : ℝ) 1 := by
  intro u hu
  rw [← P.cover]; exact mem_sUnion.mpr ⟨_, (cell_spec hx).1, hu⟩

lemma bounds (hx : x ∈ Icc (0 : ℝ) 1) :
    0 ≤ P.lower x ∧ P.lower x ≤ x ∧ x ≤ P.upper x ∧ P.upper x ≤ 1 := by
  have hne : (P.cell x).Nonempty := ⟨x, (cell_spec hx).2⟩
  have hb : BddBelow (P.cell x) := bddBelow_Icc.mono (cell_subset hx)
  have ha : BddAbove (P.cell x) := bddAbove_Icc.mono (cell_subset hx)
  exact ⟨le_csInf hne fun u hu => (cell_subset hx hu).1, csInf_le hb (cell_spec hx).2,
    le_csSup ha (cell_spec hx).2, csSup_le hne fun u hu => (cell_subset hx hu).2⟩

lemma cell_eq_of_between (hx : x ∈ Icc (0 : ℝ) 1) (h1 : P.lower x < z) (h2 : z < P.upper x) :
    P.cell z = P.cell x := by
  have hne : (P.cell x).Nonempty := ⟨x, (cell_spec hx).2⟩
  obtain ⟨u, hu, huz⟩ := exists_lt_of_csInf_lt hne h1
  obtain ⟨v, hv, hzv⟩ := exists_lt_of_lt_csSup hne h2
  exact cell_eq_of_mem (cell_spec hx).1
    ((P.ordConnected _ (cell_spec hx).1).out hu hv ⟨huz.le, hzv.le⟩)

lemma upper_le_lower (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) (hxy : x < y)
    (hne : P.cell x ≠ P.cell y) : P.upper x ≤ P.lower y := by
  refine csSup_le ⟨x, (cell_spec hx).2⟩ fun u hu => le_csInf ⟨y, (cell_spec hy).2⟩ fun v hv => ?_
  by_contra hvu
  push Not at hvu
  apply hne
  by_cases hvx : v ≤ x
  · have : x ∈ P.cell y :=
      (P.ordConnected _ (cell_spec hy).1).out hv (cell_spec hy).2 ⟨hvx, hxy.le⟩
    exact cell_eq_of_mem (cell_spec hy).1 this
  · push Not at hvx
    have : v ∈ P.cell x :=
      (P.ordConnected _ (cell_spec hx).1).out (cell_spec hx).2 hu ⟨hvx.le, hvu.le⟩
    rw [← cell_eq_of_mem (cell_spec hx).1 this, cell_eq_of_mem (cell_spec hy).1 hv]

lemma monotoneOn_endpoints :
    MonotoneOn P.lower (Icc (0 : ℝ) 1) ∧ MonotoneOn P.upper (Icc (0 : ℝ) 1) := by
  have key : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, x ≤ y →
      P.lower x ≤ P.lower y ∧ P.upper x ≤ P.upper y := by
    intro x hx y hy hxy
    by_cases h : P.cell x = P.cell y
    · unfold lower upper; rw [h]; exact ⟨le_rfl, le_rfl⟩
    · have hlt : x < y := lt_of_le_of_ne hxy (fun e => h (by rw [e]))
      have := upper_le_lower hx hy hlt h
      have bx := bounds (P := P) hx
      have by' := bounds (P := P) hy
      constructor <;> linarith [bx.2.1, bx.2.2.1, by'.2.1, by'.2.2.1]
  exact ⟨fun x hx y hy h => (key x hx y hy h).1, fun x hx y hy h => (key x hx y hy h).2⟩

end IntervalPartition

/-! #### Integrability of the payoff for monotone endpoint functions -/

/-- Uniform law on `(0, 1]`. -/
abbrev unif : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)

instance : IsProbabilityMeasure unif := ⟨by simp [unif]⟩

lemma ae_mem_unif : ∀ᵐ x ∂unif, x ∈ Ioc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioc

lemma aemeasurable_unif_of_monotoneOn {f : ℝ → ℝ} (hf : MonotoneOn f (Icc (0 : ℝ) 1)) :
    AEMeasurable f unif :=
  aemeasurable_restrict_of_monotoneOn measurableSet_Ioc (hf.mono Ioc_subset_Icc_self)

/-- The payoff as a function of the value pair, for endpoint functions `L, H`. -/
def F (L H : ℝ → ℝ) (z : ℝ × ℝ) : ℝ := payoff (L z.1) (H z.1) (H z.2) z.1 z.2

lemma F_aesm {L H : ℝ → ℝ} (hL : AEMeasurable L unif) (hH : AEMeasurable H unif) :
    AEStronglyMeasurable (F L H) (unif.prod unif) := by
  have h1 : AEMeasurable (fun z : ℝ × ℝ => L z.1) (unif.prod unif) := hL.comp_fst
  have h2 : AEMeasurable (fun z : ℝ × ℝ => H z.1) (unif.prod unif) := hH.comp_fst
  have h3 : AEMeasurable (fun z : ℝ × ℝ => H z.2) (unif.prod unif) := hH.comp_snd
  apply AEMeasurable.aestronglyMeasurable
  unfold F payoff
  exact aemeasurable_const.max (measurable_fst.aemeasurable.sub
    ((h1.max (h2.div_const 2)).max (measurable_snd.aemeasurable.add ((h2.sub h3).div_const 2))))

lemma F_bound {L H : ℝ → ℝ} (hH : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ H x) :
    ∀ᵐ z ∂(unif.prod unif), ‖F L H z‖ ≤ 1 := by
  have h : ∀ᵐ z ∂(unif.prod unif), z.1 ∈ Ioc (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae ae_mem_unif
  filter_upwards [h] with z hz
  have hb := hH z.1 (Ioc_subset_Icc_self hz)
  unfold F payoff
  rw [Real.norm_of_nonneg (le_max_left _ _)]
  refine max_le zero_le_one ?_
  have h1 : H z.1 / 2 ≤ max (max (L z.1) (H z.1 / 2)) (z.2 + (H z.1 - H z.2) / 2) :=
    le_trans (le_max_right _ _) (le_max_left _ _)
  linarith [hz.2]

lemma F_integrable {L H : ℝ → ℝ} (hL : AEMeasurable L unif) (hH : AEMeasurable H unif)
    (h0 : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ H x) : Integrable (F L H) (unif.prod unif) :=
  Integrable.of_bound (F_aesm hL hH) 1 (F_bound h0)

/-! #### `uA` is the integral of the pointwise payoff -/

lemma integral_max_sub {a b T : ℝ} (haT : a ≤ T) (hab : a ≤ b) :
    ∫ x in a..b, max 0 (x - T) = max 0 (b - T) ^ 2 / 2 := by
  have hc : Continuous fun x : ℝ => max 0 (x - T) := by fun_prop
  by_cases h : b ≤ T
  · have : EqOn (fun x : ℝ => max 0 (x - T)) (fun _ => 0) (uIcc a b) := by
      intro x hx
      rw [uIcc_of_le hab] at hx
      exact max_eq_left (by linarith [hx.2])
    rw [intervalIntegral.integral_congr this, max_eq_left (by linarith : b - T ≤ 0)]
    simp
  · push Not at h
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := T)
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
    have h1 : EqOn (fun x : ℝ => max 0 (x - T)) (fun _ => 0) (uIcc a T) := by
      intro x hx
      rw [uIcc_of_le haT] at hx
      exact max_eq_left (by linarith [hx.2])
    have h2 : EqOn (fun x : ℝ => max 0 (x - T)) (fun x => x - T) (uIcc T b) := by
      intro x hx
      rw [uIcc_of_le h.le] at hx
      exact max_eq_right (by linarith [hx.1])
    rw [intervalIntegral.integral_congr h1, intervalIntegral.integral_congr h2,
      max_eq_right (by linarith : 0 ≤ b - T),
      intervalIntegral.integral_sub (by simp) (by simp)]
    simp only [intervalIntegral.integral_zero, integral_id, intervalIntegral.integral_const,
      smul_eq_mul]
    ring

lemma integral_sq_sub (p q m : ℝ) :
    ∫ v in p..q, (m - v) ^ 2 / 2 = ((m - p) ^ 3 - (m - q) ^ 3) / 6 := by
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_comp_sub_left (fun x => x ^ 2) m, integral_pow]
  norm_num; ring

lemma uA_eq_integral {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    uA a b c d = ∫ y in c..d, ∫ x in a..b, payoff a b d x y := by
  set L := max a (b / 2) with hLdef
  set s := (b - d) / 2 with hsdef
  have hinner : ∀ y : ℝ, (∫ x in a..b, payoff a b d x y) = max 0 (b - max L (y + s)) ^ 2 / 2 := by
    intro y
    exact integral_max_sub (le_trans (le_max_left _ _) (le_max_left _ _)) hab
  simp only [hinner]
  have hg : Continuous fun y : ℝ => max 0 (b - max L (y + s)) ^ 2 / 2 := by fun_prop
  unfold uA; dsimp only
  rw [← hLdef, ← hsdef]
  by_cases h : b ≤ L
  · rw [ite_eq_left h]
    have : ∀ y : ℝ, max 0 (b - max L (y + s)) ^ 2 / 2 = 0 := by
      intro y
      rw [max_eq_left (by linarith [le_max_left L (y + s)] : b - max L (y + s) ≤ 0)]
      simp
    simp only [this, intervalIntegral.integral_zero]
  · rw [ite_eq_right h]
    push Not at h
    set p := max c (min d (L - s)) with hp
    set q := max p (min d (b - s)) with hq
    have hcp : c ≤ p := le_max_left _ _
    have hpq : p ≤ q := le_max_left _ _
    have hpd : p ≤ d := max_le hcd (min_le_left _ _)
    have hqd : q ≤ d := max_le hpd (min_le_left _ _)
    rw [← intervalIntegral.integral_add_adjacent_intervals (a := c) (b := p) (c := d)
        (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
      ← intervalIntegral.integral_add_adjacent_intervals (a := p) (b := q) (c := d)
        (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
    have I1 : (∫ y in c..p, max 0 (b - max L (y + s)) ^ 2 / 2) =
        if min d (L - s) ≤ c then 0 else (min d (L - s) - c) * (b - L) ^ 2 / 2 := by
      split_ifs with h1
      · rw [show p = c from max_eq_left h1, intervalIntegral.integral_same]
      · push Not at h1
        have hp' : p = min d (L - s) := max_eq_right h1.le
        have : EqOn (fun y => max 0 (b - max L (y + s)) ^ 2 / 2)
            (fun _ => (b - L) ^ 2 / 2) (uIcc c p) := by
          intro y hy
          rw [uIcc_of_le hcp] at hy
          have : y + s ≤ L := by linarith [hy.2, min_le_right d (L - s)]
          simp only []
          rw [max_eq_left this, max_eq_right (by linarith : 0 ≤ b - L)]
        rw [intervalIntegral.integral_congr this, intervalIntegral.integral_const, hp']
        simp only [smul_eq_mul]; ring
    have I3 : (∫ y in q..d, max 0 (b - max L (y + s)) ^ 2 / 2) = 0 := by
      rcases eq_or_lt_of_le hqd with e | e
      · rw [e, intervalIntegral.integral_same]
      have h2 : b - s ≤ q := by
        have h3 : min d (b - s) ≤ q := le_max_right _ _
        rcases le_total d (b - s) with h4 | h4
        · rw [min_eq_left h4] at h3; linarith
        · rwa [min_eq_right h4] at h3
      have : EqOn (fun y => max 0 (b - max L (y + s)) ^ 2 / 2) (fun _ => 0) (uIcc q d) := by
        intro y hy
        rw [uIcc_of_le hqd] at hy
        have : b ≤ y + s := by linarith [hy.1]
        simp only []
        rw [max_eq_left (by linarith [le_max_right L (y + s)] : b - max L (y + s) ≤ 0)]
        simp
      rw [intervalIntegral.integral_congr this, intervalIntegral.integral_zero]
    have I2 : (∫ y in p..q, max 0 (b - max L (y + s)) ^ 2 / 2) =
        intSqLinear (max c (L - s)) (min d (b - s)) (b - s) := by
      unfold intSqLinear
      split_ifs with h1
      · have : q = p := by
          apply max_eq_left
          rcases le_total (L - s) d with h2 | h2
          · rw [hp, min_eq_right h2]; exact h1
          · rw [hp, min_eq_left h2]; exact le_trans (min_le_left _ _) (le_max_right _ _)
        rw [this, intervalIntegral.integral_same]
      · push Not at h1
        have h2 : c < min d (b - s) := lt_of_le_of_lt (le_max_left _ _) h1
        have h3 : L - s < min d (b - s) := lt_of_le_of_lt (le_max_right _ _) h1
        have hp' : p = max c (L - s) := by
          rw [hp, min_eq_right (le_trans h3.le (min_le_left _ _))]
        have hq' : q = min d (b - s) := by
          rw [hq, hp']; exact max_eq_right h1.le
        have : EqOn (fun y => max 0 (b - max L (y + s)) ^ 2 / 2)
            (fun y => ((b - s) - y) ^ 2 / 2) (uIcc p q) := by
          intro y hy
          rw [uIcc_of_le hpq] at hy
          have h4 : L ≤ y + s := by
            have : L - s ≤ y := le_trans (hp' ▸ le_max_right c (L - s)) hy.1
            linarith
          have h5 : y + s ≤ b := by
            have : y ≤ b - s := le_trans hy.2 (hq' ▸ min_le_right d (b - s))
            linarith
          simp only []
          rw [max_eq_right h4, max_eq_right (by linarith : 0 ≤ b - (y + s))]
          ring
        rw [intervalIntegral.integral_congr this, integral_sq_sub, hp', hq']
    rw [I1, I2, I3, add_zero]

/-! #### A finite chain has the same welfare in the integral sense -/

lemma chain_le {lo hi : ℝ} {cs : List (ℝ × ℝ)} (hv : ValidChain lo hi cs) : lo ≤ hi := by
  induction hv with
  | nil _ => exact le_rfl
  | cons h _ ih => exact le_trans h ih

lemma chain_mem_le {lo hi : ℝ} {cs : List (ℝ × ℝ)} (hv : ValidChain lo hi cs) :
    ∀ K ∈ cs, K.2 ≤ hi := by
  induction hv with
  | nil _ => intro K hK; cases hK
  | cons h hrest ih =>
    intro K hK
    rcases List.mem_cons.mp hK with rfl | hmem
    · exact chain_le hrest
    · exact ih K hmem

lemma chain_integral {g : ℝ → ℝ} (hg : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      IntervalIntegrable g volume a b)
    {lo hi : ℝ} {cs : List (ℝ × ℝ)} (hv : ValidChain lo hi cs) (h0 : 0 ≤ lo) (h1 : hi ≤ 1) :
    ∫ x in lo..hi, g x = listSum (fun I => ∫ x in I.1..I.2, g x) cs := by
  induction hv with
  | nil x => simp [listSum]
  | cons h hrest ih =>
    have hm := chain_le hrest
    simp only [listSum]
    rw [← ih (le_trans h0 h) h1, intervalIntegral.integral_add_adjacent_intervals
      (hg _ _ h0 h (le_trans hm h1)) (hg _ _ (le_trans h0 h) hm h1)]

lemma listSum_congr {f g : ℝ × ℝ → ℝ} {xs : List (ℝ × ℝ)} (h : ∀ x ∈ xs, f x = g x) :
    listSum f xs = listSum g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [listSum]
    rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

lemma listSum_comm (f : ℝ × ℝ → ℝ × ℝ → ℝ) (xs ys : List (ℝ × ℝ)) :
    listSum (fun x => listSum (fun y => f x y) ys) xs =
    listSum (fun y => listSum (fun x => f x y) xs) ys := by
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons y ys ih => simp only [listSum] at ih ⊢; linarith
  | cons x xs ih =>
    simp only [listSum]
    rw [ih, ← listSum_add]

lemma integral_listSum (f : ℝ × ℝ → ℝ → ℝ) (a b : ℝ) (xs : List (ℝ × ℝ))
    (h : ∀ I ∈ xs, IntervalIntegrable (f I) volume a b) :
    IntervalIntegrable (fun y => listSum (fun I => f I y) xs) volume a b ∧
    ∫ y in a..b, listSum (fun I => f I y) xs = listSum (fun I => ∫ y in a..b, f I y) xs := by
  induction xs with
  | nil => simp [listSum]
  | cons x xs ih =>
    obtain ⟨h1, h2⟩ := ih (fun I hI => h I (List.mem_cons_of_mem _ hI))
    have hx := h x (List.mem_cons_self ..)
    simp only [listSum]
    exact ⟨hx.add h1, by rw [intervalIntegral.integral_add hx h1, h2]⟩

/-- If `L, H` give the endpoints of the cells of a finite chain, the expected payoff computed as
an integral is the finite welfare of the chain (halved: one buyer). -/
lemma finite_integral {cs : List (ℝ × ℝ)} (hv : ValidChain 0 1 cs) {L H : ℝ → ℝ}
    (hL : Monotone L) (hH : Monotone H) (hH0 : ∀ x, 0 ≤ H x)
    (hcell : ∀ I ∈ cs, ∀ x ∈ Ioo I.1 I.2, L x = I.1 ∧ H x = I.2) :
    2 * ∫ z, F L H z ∂(unif.prod unif) = welfare cs := by
  have hLm : Measurable L := hL.measurable
  have hHm : Measurable H := hH.measurable
  have hint := F_integrable (L := L) (H := H) hLm.aemeasurable hHm.aemeasurable
    (fun x _ => hH0 x)
  -- boundedness of the integrands in each variable
  have hbd : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → ∀ (f : ℝ → ℝ), Measurable f →
      (∀ t ∈ Ioc a b, ‖f t‖ ≤ 1) → IntervalIntegrable f volume a b := by
    intro a b _ hab _ f hf hfb
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    refine Integrable.of_bound hf.aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using hfb t ht
  have hFm : Measurable (F L H) := by
    unfold F payoff
    exact measurable_const.max (measurable_fst.sub
      (((hLm.comp measurable_fst).max ((hHm.comp measurable_fst).div_const 2)).max
        (measurable_snd.add (((hHm.comp measurable_fst).sub
          (hHm.comp measurable_snd)).div_const 2))))
  have hFb : ∀ x y : ℝ, x ≤ 1 → ‖F L H (x, y)‖ ≤ 1 := by
    intro x y hx
    unfold F payoff
    rw [Real.norm_of_nonneg (le_max_left _ _)]
    refine max_le zero_le_one ?_
    have h1 : H x / 2 ≤ max (max (L x) (H x / 2)) (y + (H x - H y) / 2) :=
      le_trans (le_max_right _ _) (le_max_left _ _)
    show x - max (max (L x) (H x / 2)) (y + (H x - H y) / 2) ≤ 1
    linarith [hH0 x]
  have hix : ∀ y : ℝ, ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      IntervalIntegrable (fun x => F L H (x, y)) volume a b :=
    fun y a b h0 hab h1 => hbd a b h0 hab h1 _ (hFm.comp measurable_prodMk_right)
      (fun t ht => hFb t y (le_trans ht.2 h1))
  have hGm : StronglyMeasurable fun y => ∫ x, F L H (x, y) ∂unif :=
    hFm.stronglyMeasurable.integral_prod_left'
  have hGb : ∀ y, ‖∫ x, F L H (x, y) ∂unif‖ ≤ 1 := by
    intro y
    have := norm_integral_le_of_norm_le_const (μ := unif) (C := 1)
      (f := fun x => F L H (x, y))
      (by filter_upwards [ae_mem_unif] with x hx using hFb x y hx.2)
    simpa using this
  have hiy : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      IntervalIntegrable (fun y => ∫ x in (0:ℝ)..1, F L H (x, y)) volume a b := by
    intro a b h0 hab h1
    simp only [intervalIntegral.integral_of_le zero_le_one]
    exact hbd a b h0 hab h1 _ hGm.measurable (fun t _ => hGb t)
  have hstep : ∫ z, F L H z ∂(unif.prod unif) =
      ∫ y in (0:ℝ)..1, ∫ x in (0:ℝ)..1, F L H (x, y) := by
    rw [integral_prod_symm _ hint]
    simp only [intervalIntegral.integral_of_le zero_le_one]
  rw [hstep, chain_integral hiy hv le_rfl le_rfl]
  unfold welfare
  rw [listSum_comm]
  congr 1
  apply listSum_congr
  intro J hJ
  have hJ1 := ValidChain_mem_ge hv J hJ
  have hJ2 := chain_mem_le hv J hJ
  -- the rival's upper endpoint is `J.2` almost everywhere on `J`
  have hae : ∀ a b : ℝ, ∀ᵐ t ∂volume, t ∈ uIoc a b → a ≤ b → t ∈ Ioo a b := by
    intro a b
    filter_upwards [Measure.ae_ne volume b] with t htb ht hab
    rw [uIoc_of_le hab] at ht
    exact ⟨ht.1, lt_of_le_of_ne ht.2 htb⟩
  have hrow : ∀ y : ℝ, (∫ x in (0:ℝ)..1, F L H (x, y)) =
      listSum (fun I => ∫ x in I.1..I.2, F L H (x, y)) cs :=
    fun y => chain_integral (hix y) hv le_rfl le_rfl
  have hJJ : (∫ y in J.1..J.2, ∫ x in (0:ℝ)..1, F L H (x, y)) =
      ∫ y in J.1..J.2, listSum (fun I => ∫ x in I.1..I.2, payoff I.1 I.2 J.2 x y) cs := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hae J.1 J.2] with y hy hyJ
    have hyo := hy hyJ hJ1.2
    have hHy := (hcell J hJ y hyo).2
    rw [hrow]
    apply listSum_congr
    intro I hI
    have hI1 := ValidChain_mem_ge hv I hI
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hae I.1 I.2] with x hx hxI
    have hxo := hx hxI hI1.2
    obtain ⟨e1, e2⟩ := hcell I hI x hxo
    simp only [F, e1, e2, hHy]
  rw [hJJ]
  have hpc : ∀ I ∈ cs, IntervalIntegrable
      (fun y => ∫ x in I.1..I.2, payoff I.1 I.2 J.2 x y) volume J.1 J.2 := by
    intro I _
    apply Continuous.intervalIntegrable
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    unfold payoff Function.uncurry
    fun_prop
  rw [(integral_listSum (fun I y => ∫ x in I.1..I.2, payoff I.1 I.2 J.2 x y)
    J.1 J.2 cs hpc).2]
  apply listSum_congr
  intro I hI
  have hI1 := ValidChain_mem_ge hv I hI
  exact (uA_eq_integral hI1.2 hJ1.2).symm

/-! #### Finite approximations -/

/-- A finite set of cut points from `a` to `b` yields a chain with those consecutive cells. -/
lemma exists_chain (n : ℕ) : ∀ (T : Finset ℝ), T.card = n → ∀ a ∈ T, ∀ b ∈ T,
    (∀ t ∈ T, a ≤ t ∧ t ≤ b) →
    ∃ cs, ValidChain a b cs ∧ ∀ I ∈ cs, I.1 ∈ T ∧ I.2 ∈ T ∧ ∀ t ∈ T, t ≤ I.1 ∨ I.2 ≤ t := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro T hn a ha b hb hT
    by_cases hab : a = b
    · subst hab; exact ⟨[], ValidChain.nil a, by simp⟩
    have hlt : a < b := lt_of_le_of_ne (hT a ha).2 hab
    have hne : (T.filter (a < ·)).Nonempty := ⟨b, Finset.mem_filter.mpr ⟨hb, hlt⟩⟩
    set m := (T.filter (a < ·)).min' hne with hm
    obtain ⟨hmT, ham⟩ := Finset.mem_filter.mp ((T.filter (a < ·)).min'_mem hne)
    rw [← hm] at hmT ham
    set T' := T.filter (m ≤ ·) with hT'
    have hcard : T'.card < n := by
      rw [← hn]
      refine Finset.card_lt_card ⟨Finset.filter_subset _ _, fun h => ?_⟩
      have := (Finset.mem_filter.mp (h ha)).2
      linarith
    obtain ⟨cs, hv, hcs⟩ := ih _ hcard T' rfl m (Finset.mem_filter.mpr ⟨hmT, le_rfl⟩)
      b (Finset.mem_filter.mpr ⟨hb, (hT m hmT).2⟩)
      (fun t ht => ⟨(Finset.mem_filter.mp ht).2, (hT t (Finset.mem_filter.mp ht).1).2⟩)
    have hgap : ∀ t ∈ T, t ≤ a ∨ m ≤ t := by
      intro t ht
      by_cases h : a < t
      · exact Or.inr (Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨ht, h⟩))
      · exact Or.inl (not_lt.mp h)
    refine ⟨(a, m) :: cs, ValidChain.cons ham.le hv, fun I hI => ?_⟩
    rcases List.mem_cons.mp hI with rfl | hI
    · exact ⟨ha, hmT, hgap⟩
    obtain ⟨h1, h2, h3⟩ := hcs I hI
    refine ⟨(Finset.mem_filter.mp h1).1, (Finset.mem_filter.mp h2).1, fun t ht => ?_⟩
    by_cases h : m ≤ t
    · exact h3 t (Finset.mem_filter.mpr ⟨ht, h⟩)
    · exact Or.inl (le_trans (le_of_lt (not_le.mp h)) (Finset.mem_filter.mp h1).2)

/-- Largest cut point `≤ x`. -/
def stepL (T : Finset ℝ) (x : ℝ) : ℝ :=
  (insert 0 (T.filter (· ≤ x))).max' (Finset.insert_nonempty _ _)

/-- Smallest cut point `> x`. -/
def stepH (T : Finset ℝ) (x : ℝ) : ℝ :=
  (insert 1 (T.filter (x < ·))).min' (Finset.insert_nonempty _ _)

lemma stepL_mono (T : Finset ℝ) : Monotone (stepL T) := by
  intro x y h
  refine Finset.max'_subset _ (Finset.insert_subset_insert _ fun t ht => ?_)
  rw [Finset.mem_filter] at ht ⊢
  exact ⟨ht.1, le_trans ht.2 h⟩

lemma stepH_mono (T : Finset ℝ) : Monotone (stepH T) := by
  intro x y h
  refine Finset.min'_subset _ (Finset.insert_subset_insert _ fun t ht => ?_)
  rw [Finset.mem_filter] at ht ⊢
  exact ⟨ht.1, lt_of_le_of_lt h ht.2⟩

lemma le_stepL {T : Finset ℝ} {t x : ℝ} (ht : t ∈ T) (h : t ≤ x) : t ≤ stepL T x :=
  Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨ht, h⟩))

lemma stepH_le {T : Finset ℝ} {t x : ℝ} (ht : t ∈ T) (h : x < t) : stepH T x ≤ t :=
  Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨ht, h⟩))

lemma stepL_le {T : Finset ℝ} {c x : ℝ} (h0 : 0 ≤ c) (h : ∀ t ∈ T, t ≤ x → t ≤ c) :
    stepL T x ≤ c := by
  refine Finset.max'_le _ _ _ fun t ht => ?_
  rcases Finset.mem_insert.mp ht with rfl | ht
  · exact h0
  · exact h t (Finset.mem_filter.mp ht).1 (Finset.mem_filter.mp ht).2

lemma le_stepH {T : Finset ℝ} {c x : ℝ} (h1 : c ≤ 1) (h : ∀ t ∈ T, x < t → c ≤ t) :
    c ≤ stepH T x := by
  refine Finset.le_min' _ _ _ fun t ht => ?_
  rcases Finset.mem_insert.mp ht with rfl | ht
  · exact h1
  · exact h t (Finset.mem_filter.mp ht).1 (Finset.mem_filter.mp ht).2

/-- Dyadic points of level `n` in `[0, 1]`. -/
def dyadics (n : ℕ) : Finset ℝ := (Finset.range (2 ^ n + 1)).image fun k : ℕ => (k : ℝ) / 2 ^ n

lemma dyadics_mem {n : ℕ} {d : ℝ} (hd : d ∈ dyadics n) : d ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hd
  have hk' : (k : ℝ) ≤ 2 ^ n := by
    have : k ≤ 2 ^ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact_mod_cast this
  exact ⟨by positivity, (div_le_one (by positivity)).mpr hk'⟩

lemma eventually_dyadic {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    ∀ᶠ n in atTop, ∃ d ∈ dyadics n, u < d ∧ d < v := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 : ℝ) / 2 < 1)
  filter_upwards [h.eventually_lt_const (sub_pos.mpr huv)] with n hn
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  set k := ⌊u * 2 ^ n⌋₊ + 1 with hk
  have h3 : u * 2 ^ n < (k : ℝ) := by rw [hk]; push_cast; exact Nat.lt_floor_add_one _
  have h4 : (k : ℝ) ≤ u * 2 ^ n + 1 := by
    rw [hk]; push_cast
    linarith [Nat.floor_le (mul_nonneg hu h2.le)]
  have h5 : u < (k : ℝ) / 2 ^ n := (lt_div_iff₀ h2).mpr h3
  have h6 : (k : ℝ) / 2 ^ n < v := by
    rw [div_lt_iff₀ h2]
    rw [div_pow, one_pow, div_lt_iff₀ h2] at hn
    nlinarith
  refine ⟨(k : ℝ) / 2 ^ n, Finset.mem_image.mpr ⟨k, ?_, rfl⟩, h5, h6⟩
  rw [Finset.mem_range, Nat.lt_succ_iff]
  have : (k : ℝ) < 2 ^ n := by
    have := lt_of_lt_of_le h6 hv
    rwa [div_lt_one h2] at this
  exact_mod_cast this.le

namespace IntervalPartition

variable (P : IntervalPartition)

/-- Cut points: the endpoints of the cells hit by the level-`n` dyadics. -/
def cuts (n : ℕ) : Finset ℝ := (dyadics n).image P.lower ∪ (dyadics n).image P.upper

variable {P}

lemma cuts_mem {n : ℕ} {t : ℝ} (ht : t ∈ P.cuts n) : t ∈ Icc (0 : ℝ) 1 := by
  rcases Finset.mem_union.mp ht with h | h <;>
  · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp h
    have b := bounds (P := P) (dyadics_mem hd)
    exact ⟨by linarith [b.1, b.2.1, b.2.2.1], by linarith [b.2.1, b.2.2.1, b.2.2.2]⟩

lemma lower_mem_cuts {n : ℕ} {d : ℝ} (hd : d ∈ dyadics n) : P.lower d ∈ P.cuts n :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ hd)

lemma upper_mem_cuts {n : ℕ} {d : ℝ} (hd : d ∈ dyadics n) : P.upper d ∈ P.cuts n :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem _ hd)

lemma zero_one_mem_cuts (n : ℕ) : (0 : ℝ) ∈ P.cuts n ∧ (1 : ℝ) ∈ P.cuts n := by
  have h0 : (0 : ℝ) ∈ dyadics n :=
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos _), by simp⟩
  have h1 : (1 : ℝ) ∈ dyadics n :=
    Finset.mem_image.mpr ⟨2 ^ n, Finset.mem_range.mpr (Nat.lt_succ_self _), by push_cast; field_simp⟩
  have b0 := bounds (P := P) (x := 0) ⟨le_rfl, zero_le_one⟩
  have b1 := bounds (P := P) (x := 1) ⟨zero_le_one, le_rfl⟩
  have e0 : P.lower 0 = 0 := le_antisymm b0.2.1 b0.1
  have e1 : P.upper 1 = 1 := le_antisymm b1.2.2.2 b1.2.2.1
  exact ⟨by simpa only [e0] using lower_mem_cuts (P := P) h0,
    by simpa only [e1] using upper_mem_cuts (P := P) h1⟩

/-- Countably many points outside which the approximation converges. -/
def bad (P : IntervalPartition) : Set ℝ :=
  insert 1 ((range fun q : ℚ => P.lower q) ∪ range fun q : ℚ => P.upper q)

lemma bad_countable : P.bad.Countable :=
  ((countable_range _).union (countable_range _)).insert _

/-- No cut point lies strictly inside a cell. -/
lemma cuts_outside {n : ℕ} {t x : ℝ} (ht : t ∈ P.cuts n) (hx : x ∈ Icc (0 : ℝ) 1) :
    t ≤ P.lower x ∨ P.upper x ≤ t := by
  have key : ∀ d ∈ dyadics n, t = P.lower d ∨ t = P.upper d → t ≤ P.lower x ∨ P.upper x ≤ t := by
    intro d hd ht
    have hd' := dyadics_mem hd
    have bd := bounds (P := P) hd'
    have bx := bounds (P := P) hx
    by_cases h : P.cell d = P.cell x
    · have e1 : P.lower d = P.lower x := by unfold lower; rw [h]
      have e2 : P.upper d = P.upper x := by unfold upper; rw [h]
      rcases ht with rfl | rfl
      · exact Or.inl e1.le
      · exact Or.inr e2.ge
    · rcases lt_trichotomy d x with hdx | hdx | hdx
      · have := upper_le_lower hd' hx hdx h
        refine Or.inl ?_
        rcases ht with rfl | rfl <;> linarith [bd.2.1, bd.2.2.1]
      · exact absurd (by rw [hdx]) h
      · have := upper_le_lower hx hd' hdx (Ne.symm h)
        refine Or.inr ?_
        rcases ht with rfl | rfl <;> linarith [bd.2.1, bd.2.2.1]
  rcases Finset.mem_union.mp ht with h | h <;> obtain ⟨d, hd, he⟩ := Finset.mem_image.mp h
  · exact key d hd (Or.inl he.symm)
  · exact key d hd (Or.inr he.symm)

lemma tendsto_endpoints {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) (hbad : x ∉ P.bad) :
    Tendsto (fun n => stepL (P.cuts n) x) atTop (𝓝 (P.lower x)) ∧
    Tendsto (fun n => stepH (P.cuts n) x) atTop (𝓝 (P.upper x)) := by
  have hx' : x ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hx
  have b := bounds (P := P) hx'
  have hx1 : x < 1 := lt_of_le_of_ne hx.2 (fun e => hbad (by rw [e]; exact mem_insert _ _))
  -- `x` is not an endpoint of any cell of positive length
  have hnot : ∀ d ∈ Icc (0 : ℝ) 1, P.lower d < P.upper d → P.lower d ≠ x ∧ P.upper d ≠ x := by
    intro d hd hlt
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
    have hc := cell_eq_of_between hd hq1 hq2
    have e1 : P.lower q = P.lower d := by unfold lower; rw [hc]
    have e2 : P.upper q = P.upper d := by unfold upper; rw [hc]
    constructor
    · intro he
      exact hbad (mem_insert_of_mem _ (Or.inl ⟨q, e1.trans he⟩))
    · intro he
      exact hbad (mem_insert_of_mem _ (Or.inr ⟨q, e2.trans he⟩))
  by_cases hdeg : P.lower x < P.upper x
  · -- `x` is interior to a cell of positive length: the endpoints are eventually exact
    have h1 : P.lower x < x := lt_of_le_of_ne b.2.1 (hnot x hx' hdeg).1
    have h2 : x < P.upper x := lt_of_le_of_ne b.2.2.1 (Ne.symm (hnot x hx' hdeg).2)
    have key : ∀ᶠ n in atTop, stepL (P.cuts n) x = P.lower x ∧ stepH (P.cuts n) x = P.upper x := by
      filter_upwards [eventually_dyadic b.1 hdeg b.2.2.2] with n hn
      obtain ⟨d, hd, hd1, hd2⟩ := hn
      have hc := cell_eq_of_between hx' hd1 hd2
      have m1 : P.lower x ∈ P.cuts n := by
        have := lower_mem_cuts (P := P) hd
        unfold lower at this ⊢; rwa [hc] at this
      have m2 : P.upper x ∈ P.cuts n := by
        have := upper_mem_cuts (P := P) hd
        unfold upper at this ⊢; rwa [hc] at this
      constructor
      · refine le_antisymm (stepL_le b.1 fun t ht htx => ?_) (le_stepL m1 h1.le)
        rcases cuts_outside ht hx' with h | h
        · exact h
        · linarith
      · refine le_antisymm (stepH_le m2 h2) (le_stepH b.2.2.2 fun t ht hxt => ?_)
        rcases cuts_outside ht hx' with h | h
        · linarith
        · exact h
    exact ⟨Tendsto.congr' (key.mono fun n h => h.1.symm) tendsto_const_nhds,
      Tendsto.congr' (key.mono fun n h => h.2.symm) tendsto_const_nhds⟩
  · -- the cell of `x` is the single point `x`: cuts accumulate at `x` from both sides
    have e1 : P.lower x = x := le_antisymm b.2.1 (le_trans b.2.2.1 (not_lt.mp hdeg))
    have e2 : P.upper x = x := le_antisymm (le_trans (not_lt.mp hdeg) b.2.1) b.2.2.1
    rw [e1, e2]
    constructor
    · refine tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => Eventually.of_forall fun n =>
        lt_of_le_of_lt (stepL_le hx'.1 fun t _ h => h) ha⟩
      filter_upwards [eventually_dyadic (le_max_right a 0) (max_lt ha hx.1) hx.2] with n hn
      obtain ⟨d, hd, hd1, hd2⟩ := hn
      have hd' := dyadics_mem hd
      have bd := bounds (P := P) hd'
      have hne : P.cell d ≠ P.cell x := by
        intro h
        have : P.lower d = P.lower x := by unfold lower; rw [h]
        linarith [bd.2.1]
      have := upper_le_lower hd' hx' hd2 hne
      calc a ≤ max a 0 := le_max_left _ _
        _ < d := hd1
        _ ≤ P.upper d := bd.2.2.1
        _ ≤ stepL (P.cuts n) x := le_stepL (upper_mem_cuts hd) (by linarith)
    · refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun n =>
        lt_of_lt_of_le ha (le_stepH hx'.2 fun t _ h => h.le), fun a ha => ?_⟩
      filter_upwards [eventually_dyadic hx'.1 (lt_min ha hx1) (min_le_right a 1)] with n hn
      obtain ⟨d, hd, hd1, hd2⟩ := hn
      have hd' := dyadics_mem hd
      have bd := bounds (P := P) hd'
      have hne : P.cell x ≠ P.cell d := by
        intro h
        have : P.upper x = P.upper d := by unfold upper; rw [h]
        linarith [bd.2.2.1]
      have h3 := upper_le_lower hx' hd' hd1 hne
      have h4 : x < P.lower d := by
        refine lt_of_le_of_ne (by linarith) (fun e => ?_)
        by_cases hlt : P.lower d < P.upper d
        · exact (hnot d hd' hlt).1 e.symm
        · linarith [bd.2.1, bd.2.2.1, not_lt.mp hlt]
      calc stepH (P.cuts n) x ≤ P.lower d := stepH_le (lower_mem_cuts hd) h4
        _ ≤ d := bd.2.1
        _ < a := lt_of_lt_of_le hd2 (min_le_left _ _)

/-! #### The theorem for all symmetric interval partitions -/

/-- **Conjecture 3.3, for every symmetric interval partition of `[0, 1]`** (finite or infinite,
with any accumulation points and any set of single-point cells): welfare is at most `1/6`. -/
theorem welfare_le_one_sixth (P : IntervalPartition) : P.welfare ≤ 1 / 6 := by
  have hlm : AEMeasurable P.lower unif := aemeasurable_unif_of_monotoneOn monotoneOn_endpoints.1
  have hum : AEMeasurable P.upper unif := aemeasurable_unif_of_monotoneOn monotoneOn_endpoints.2
  have h0 : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ P.upper x := fun x hx => by
    have b := bounds (P := P) hx; linarith [b.1, b.2.1, b.2.2.1]
  have hint := F_integrable hlm hum h0
  have hW : P.welfare = 2 * ∫ z, F P.lower P.upper z ∂(unif.prod unif) := by
    have hs : Integrable (fun z : ℝ × ℝ => F P.lower P.upper z.swap) (unif.prod unif) :=
      hint.swap
    have : P.welfare = ∫ z, (F P.lower P.upper z + F P.lower P.upper z.swap) ∂(unif.prod unif) :=
      rfl
    rw [this, integral_add hint hs,
      integral_prod_swap (μ := unif) (ν := unif) (F P.lower P.upper)]
    ring
  -- finite approximations
  have happrox : ∀ n, 2 * ∫ z, F (stepL (P.cuts n)) (stepH (P.cuts n)) z ∂(unif.prod unif)
      ≤ 1 / 6 := by
    intro n
    obtain ⟨cs, hv, hcs⟩ := exists_chain _ (P.cuts n) rfl 0 (zero_one_mem_cuts n).1 1
      (zero_one_mem_cuts n).2 (fun t ht => cuts_mem ht)
    have hH0 : ∀ x, 0 ≤ stepH (P.cuts n) x := fun x =>
      le_stepH zero_le_one fun t ht _ => (cuts_mem ht).1
    have hcell : ∀ I ∈ cs, ∀ x ∈ Ioo I.1 I.2,
        stepL (P.cuts n) x = I.1 ∧ stepH (P.cuts n) x = I.2 := by
      intro I hI x hx
      obtain ⟨m1, m2, hgap⟩ := hcs I hI
      constructor
      · refine le_antisymm (stepL_le (cuts_mem m1).1 fun t ht htx => ?_) (le_stepL m1 hx.1.le)
        rcases hgap t ht with h | h
        · exact h
        · linarith [hx.2]
      · refine le_antisymm (stepH_le m2 hx.2) (le_stepH (cuts_mem m2).2 fun t ht hxt => ?_)
        rcases hgap t ht with h | h
        · linarith [hx.1]
        · exact h
    rw [finite_integral hv (stepL_mono _) (stepH_mono _) hH0 hcell]
    exact sym_interval_disclosure_le_one_sixth hv
  -- limit
  have hlim : Tendsto (fun n => ∫ z, F (stepL (P.cuts n)) (stepH (P.cuts n)) z ∂(unif.prod unif))
      atTop (𝓝 (∫ z, F P.lower P.upper z ∂(unif.prod unif))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => F_aesm (stepL_mono _).measurable.aemeasurable
        (stepH_mono _).measurable.aemeasurable)
      (integrable_const _)
      (fun n => F_bound fun x _ => le_stepH zero_le_one fun t ht _ => (cuts_mem ht).1) ?_
    have hgood : ∀ᵐ x ∂unif, x ∈ Ioc (0 : ℝ) 1 ∧ x ∉ P.bad := by
      have : ∀ᵐ x ∂unif, x ∉ P.bad :=
        ae_restrict_of_ae ((bad_countable (P := P)).ae_notMem volume)
      exact ae_mem_unif.and this
    have g1 : ∀ᵐ z ∂(unif.prod unif), z.1 ∈ Ioc (0 : ℝ) 1 ∧ z.1 ∉ P.bad :=
      Measure.quasiMeasurePreserving_fst.ae hgood
    have g2 : ∀ᵐ z ∂(unif.prod unif), z.2 ∈ Ioc (0 : ℝ) 1 ∧ z.2 ∉ P.bad :=
      Measure.quasiMeasurePreserving_snd.ae hgood
    filter_upwards [g1, g2] with z h1 h2
    obtain ⟨l1, u1⟩ := tendsto_endpoints h1.1 h1.2
    obtain ⟨_, u2⟩ := tendsto_endpoints h2.1 h2.2
    unfold F payoff
    exact tendsto_const_nhds.max (tendsto_const_nhds.sub
      ((l1.max (u1.div_const 2)).max (tendsto_const_nhds.add ((u1.sub u2).div_const 2))))
  have := le_of_tendsto' (hlim.const_mul 2) happrox
  rw [hW]; exact this

/-! #### Nondisclosure attains `1/6` -/

/-- Nondisclosure: the single cell `[0, 1]`. -/
def nondisclosure : IntervalPartition where
  cells := {Icc (0 : ℝ) 1}
  nonempty C hC := by rw [mem_singleton_iff.mp hC]; exact nonempty_Icc.mpr zero_le_one
  ordConnected C hC := by rw [mem_singleton_iff.mp hC]; exact ordConnected_Icc
  disjoint := pairwiseDisjoint_singleton _ _
  cover := sUnion_singleton _

theorem welfare_nondisclosure : nondisclosure.welfare = 1 / 6 := by
  have hc : ∀ x ∈ Icc (0 : ℝ) 1,
      nondisclosure.lower x = 0 ∧ nondisclosure.upper x = 1 := by
    intro x hx
    have : nondisclosure.cell x = Icc (0 : ℝ) 1 :=
      cell_eq_of_mem (P := nondisclosure) (mem_singleton _) hx
    unfold lower upper
    rw [this]
    exact ⟨csInf_Icc zero_le_one, csSup_Icc zero_le_one⟩
  have hv : ValidChain 0 1 [((0 : ℝ), (1 : ℝ))] := ValidChain.cons zero_le_one (ValidChain.nil 1)
  have h := finite_integral hv (L := fun _ => 0) (H := fun _ => 1) monotone_const monotone_const
    (fun _ => zero_le_one)
    (fun I hI x _ => by rw [List.mem_singleton.mp hI]; exact ⟨rfl, rfl⟩)
  have hw : DisclosureSymmetricNothingFull.welfare [((0 : ℝ), (1 : ℝ))] = 1 / 6 := by
    unfold DisclosureSymmetricNothingFull.welfare
    simp only [listSum, add_zero]
    rw [uA_0_diag (by norm_num : (0 : ℝ) ≤ 1)]
    norm_num
  rw [hw] at h
  rw [← h]
  have hae : ∀ᵐ z ∂(unif.prod unif), z.1 ∈ Ioc (0 : ℝ) 1 ∧ z.2 ∈ Ioc (0 : ℝ) 1 :=
    (Measure.quasiMeasurePreserving_fst.ae ae_mem_unif).and
      (Measure.quasiMeasurePreserving_snd.ae ae_mem_unif)
  have hF : F (fun _ => 0) (fun _ => 1) =ᵐ[unif.prod unif]
      fun z => nondisclosure.pay z.1 z.2 := by
    filter_upwards [hae] with z hz
    have h1 := hc z.1 (Ioc_subset_Icc_self hz.1)
    have h2 := hc z.2 (Ioc_subset_Icc_self hz.2)
    simp only [F, pay, h1.1, h1.2, h2.2]
  have hint : Integrable (F (fun _ => 0) (fun _ => 1)) (unif.prod unif) :=
    F_integrable aemeasurable_const aemeasurable_const (fun _ _ => zero_le_one)
  have hsw : (fun z : ℝ × ℝ => F (fun _ => 0) (fun _ => 1) z.swap) =ᵐ[unif.prod unif]
      fun z => nondisclosure.pay z.2 z.1 := by
    filter_upwards [hae] with z hz
    have h1 := hc z.1 (Ioc_subset_Icc_self hz.1)
    have h2 := hc z.2 (Ioc_subset_Icc_self hz.2)
    simp only [F, pay, Prod.fst_swap, Prod.snd_swap, h1.2, h2.1, h2.2]
  have hs : Integrable (fun z : ℝ × ℝ => F (fun _ => 0) (fun _ => 1) z.swap) (unif.prod unif) :=
    hint.swap
  have key : nondisclosure.welfare = ∫ z, (F (fun _ => 0) (fun _ => 1) z +
      F (fun _ => 0) (fun _ => 1) z.swap) ∂(unif.prod unif) :=
    integral_congr_ae ((hF.add hsw).symm)
  rw [key, integral_add hint hs,
    integral_prod_swap (μ := unif) (ν := unif) (F (fun _ => 0) (fun _ => 1))]
  ring

/-- `1/6` is the maximum of welfare over all symmetric interval partitions, attained by
nondisclosure. -/
theorem isGreatest_welfare : IsGreatest (range IntervalPartition.welfare) (1 / 6) :=
  ⟨⟨nondisclosure, welfare_nondisclosure⟩, by rintro _ ⟨P, rfl⟩; exact welfare_le_one_sixth P⟩

end IntervalPartition

#print axioms uA_scale
#print axioms selfTerm_nonneg
#print axioms crossRight_unit_nonneg
#print axioms crossRight_nonneg
#print axioms welfare_merge_diff
#print axioms sym_interval_disclosure_le_one_sixth
#print axioms uA_eq_integral
#print axioms finite_integral
#print axioms IntervalPartition.welfare_le_one_sixth
#print axioms IntervalPartition.welfare_nondisclosure
#print axioms IntervalPartition.isGreatest_welfare

end DisclosureSymmetricNothingFull
