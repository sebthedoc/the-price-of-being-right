import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Complete Unconditional `k × l` proof of the bound `U(P, Q) ≤ 29 / 168`
(Halpern, Kehne, Tucker-Foltz 2022, `arXiv:2106.13882v2`, Section 3.2; the paper does not state this bound)

This file gives a **100% unconditional, grid-free, purely analytic Lean 4 proof**
(zero `sorry`, zero custom axioms) of the bound:
  `theorem welfare_le_29_168 {k l : ℕ} (P : Partition 1 k) (Q : Partition 1 l) :`
  `    welfareKL P Q ≤ 29 / 168`

Key ingredients:
1. Exact `(h, F, s)` slack decomposition and master bilinear inequality `welfareKL_le_master`.
2. Exact 3-line cubic factorization (`mUPen14Cell_le_zeno21_sub`, `mUPen14Part_le_one_over_21`)
   and cell-level penalty trigger `fPart_sub_id_ge_1_14`.
3. Exact 3-cell deficit lower bound `fPart_le_three_cells`, giving:
   - Class `(A)`:  `gLo u ≤ dPart P u` on `[0, 1]` (covering cut points in `[1/2, 3/5]`
     AND cells `[a, b]` with `a ≤ 1/2, b ≥ 3/5, 2a ≥ b`!).
   - Class `(B1)`: cell `[a, b]` with `a ≤ 1/2, b ≥ 3/5, b - 2a ≥ 1/7`
     (`dPart P u ≥ tri a u + (1 - b) * phi u` AND `1/14 ≤ fPart P u - u` on `[0, 1/5]`).
   - Class `(B2')`: cell `[a, b]` with `a ≤ 1/2, b ≥ 3/5, b - 2a < 1/7, 2a ≤ b`
     (`dPart P u ≥ tri a u + (1 - b) * phi u` AND `dPart P u ≥ gB2 u` AND `a ≥ 8/35`).
4. Chebyshev's integral inequality (`chebyshev_antitone_integral`) decoupling `B1B1`,
   quadratic decoupling `(d_P - gB2)(d_Q - gB2) ≥ 0` decoupling `B2'B2'`,
   and rank-1 separation (`dLower a b u = tri a u + (1 - b) * phi u`) reducing every
   remaining bound to 1-variable cubics certified by strictly positive Bernstein expansions!
-/

open intervalIntegral MeasureTheory

namespace DisclosureExact29

/-! ## 1. Integral Helpers & Core Definitions -/

/-- Exact integral of a quadratic polynomial `c0 + c1 * u + c2 * u^2` from `l` to `r`. -/
theorem integral_quad (c0 c1 c2 l r : ℝ) :
    ∫ u in l..r, (c0 + c1 * u + c2 * u ^ 2) =
      (c0 * r + c1 * r ^ 2 / 2 + c2 * r ^ 3 / 3) -
      (c0 * l + c1 * l ^ 2 / 2 + c2 * l ^ 3 / 3) := by
  let F : ℝ → ℝ := fun u => c0 * u + c1 * u ^ 2 / 2 + c2 * u ^ 3 / 3
  have hderiv : ∀ u ∈ Set.uIcc l r, HasDerivAt F (c0 + c1 * u + c2 * u ^ 2) u := by
    intro u _
    have h1 : HasDerivAt (fun u : ℝ => c0 * u) c0 u := by
      have := (hasDerivAt_id' u).const_mul c0
      convert this using 1; ring
    have h2 : HasDerivAt (fun u : ℝ => c1 * u ^ 2 / 2) (c1 * u) u := by
      have := ((hasDerivAt_pow 2 u).const_mul c1).div_const 2
      convert this using 1; ring
    have h3 : HasDerivAt (fun u : ℝ => c2 * u ^ 3 / 3) (c2 * u ^ 2) u := by
      have := ((hasDerivAt_pow 3 u).const_mul c2).div_const 3
      convert this using 1; ring
    convert (h1.add h2).add h3 using 1
  have hint : IntervalIntegrable (fun u => c0 + c1 * u + c2 * u ^ 2) volume l r := by
    apply Continuous.intervalIntegrable; fun_prop
  exact integral_eq_sub_of_hasDerivAt hderiv hint

/-- Integrand of buyer A's ex-ante utility after integrating out `v_B`. -/
noncomputable def wA_integrand (b c d x : ℝ) : ℝ :=
  (b - x) * max 0 (min d (x + (d - b) / 2) - c)

/-- Ex-ante utility contribution `W_A([a, b], [c, d])`. -/
noncomputable def wA (a b c d : ℝ) : ℝ :=
  ∫ x in max a (b / 2)..b, wA_integrand b c d x

/-- Ex-ante utility contribution `W_B([a, b], [c, d]) = W_A([c, d], [a, b])`. -/
noncomputable def wB (a b c d : ℝ) : ℝ := wA c d a b

/-! ## 2. Exact `(h, F, s)` Cell Representation & Slack Identity -/

/-- Upper-tail hazard factor `hCell a b u = (b - u)` on `(2a - b, b]`, else `0`. -/
noncomputable def hCell (a b u : ℝ) : ℝ :=
  if 2 * a - b < u ∧ u ≤ b then b - u else 0

/-- CDF contribution of cell `[a, b]` to `T = 2X - b(X)`. -/
noncomputable def fCell (a b u : ℝ) : ℝ :=
  max 0 (min b u - (2 * a - b)) / 2

/-- Exact slack step function `sCell a b u = 2 * (b - a)` on `(-∞, 2a - b]`, else `0`. -/
noncomputable def sCell (a b u : ℝ) : ℝ :=
  if u ≤ 2 * a - b then 2 * (b - a) else 0

theorem hCell_nonneg (a b u : ℝ) : 0 ≤ hCell a b u := by
  unfold hCell
  split_ifs with h
  · linarith
  · exact le_rfl

theorem fCell_nonneg (a b u : ℝ) : 0 ≤ fCell a b u := by
  unfold fCell
  exact div_nonneg (le_max_left _ _) (by norm_num)

theorem sCell_nonneg {a b : ℝ} (hab : a ≤ b) (u : ℝ) : 0 ≤ sCell a b u := by
  unfold sCell
  split_ifs
  · linarith
  · exact le_rfl

theorem fCell_continuous (a b : ℝ) : Continuous (fCell a b) := by
  unfold fCell
  fun_prop

theorem hCell_mul_integrable (a b l r : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    IntervalIntegrable (fun u => hCell a b u * g u) volume l r := by
  unfold hCell
  have heq : (fun u : ℝ => (if 2 * a - b < u ∧ u ≤ b then b - u else 0) * g u) =
      Set.indicator (Set.Ioc (2 * a - b) b) (fun u => (b - u) * g u) := by
    ext u; simp [Set.indicator, Set.mem_Ioc]
  rw [heq]
  have hcont : Continuous (fun u : ℝ => (b - u) * g u) := by fun_prop
  have hi : IntervalIntegrable (fun u : ℝ => (b - u) * g u) volume l r :=
    hcont.intervalIntegrable l r
  exact ⟨hi.1.indicator measurableSet_Ioc, hi.2.indicator measurableSet_Ioc⟩

theorem sCell_mul_integrable (a b l r : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    IntervalIntegrable (fun u => sCell a b u * g u) volume l r := by
  unfold sCell
  have heq : (fun u : ℝ => (if u ≤ 2 * a - b then 2 * (b - a) else 0) * g u) =
      Set.indicator (Set.Iic (2 * a - b)) (fun u => 2 * (b - a) * g u) := by
    ext u; simp [Set.indicator, Set.mem_Iic]
  rw [heq]
  have hcont : Continuous (fun u : ℝ => 2 * (b - a) * g u) := by fun_prop
  have hi : IntervalIntegrable (fun u : ℝ => 2 * (b - a) * g u) volume l r :=
    hcont.intervalIntegrable l r
  exact ⟨hi.1.indicator measurableSet_Iic, hi.2.indicator measurableSet_Iic⟩

/-- Exact cell slack inequality `hCell a b u + 2 * fCell a b u + sCell a b u ≤ 2 * (b - a)`
    (with exact equality whenever `u ≤ b`). -/
theorem hCell_add_two_fCell_add_sCell_le {a b u : ℝ} (hab : a ≤ b) :
    hCell a b u + 2 * fCell a b u + sCell a b u ≤ 2 * (b - a) := by
  unfold hCell fCell sCell
  have h2 : 2 * (max 0 (min b u - (2 * a - b)) / 2) = max 0 (min b u - (2 * a - b)) := by ring
  rw [h2]
  by_cases h1 : u ≤ 2 * a - b
  · rw [ite_eq_right (by intro h; linarith), ite_eq_left h1,
        min_eq_right (by linarith : u ≤ b),
        max_eq_left (by linarith : u - (2 * a - b) ≤ 0)]
    linarith
  · rw [ite_eq_right h1]
    by_cases h2 : u ≤ b
    · rw [ite_eq_left ⟨lt_of_not_ge h1, h2⟩, min_eq_right h2,
          max_eq_right (by linarith : 0 ≤ u - (2 * a - b))]
      linarith
    · rw [ite_eq_right (by intro h; linarith), min_eq_left (by linarith : b ≤ u),
          max_eq_right (by linarith : 0 ≤ b - (2 * a - b))]
      linarith

/-- Exact telescoping lower bound `min b u - min a u ≤ fCell a b u`. -/
theorem fCell_ge_min_sub {a b u : ℝ} (hab : a ≤ b) :
    min b u - min a u ≤ fCell a b u := by
  unfold fCell
  by_cases ha : u ≤ a
  · rw [min_eq_right (le_trans ha hab), min_eq_right ha, sub_self]
    exact div_nonneg (le_max_left _ _) (by norm_num)
  · by_cases hb : u ≤ b
    · rw [min_eq_right hb, min_eq_left (le_of_not_ge ha)]
      rw [max_eq_right (by linarith : 0 ≤ u - (2 * a - b))]
      linarith
    · rw [min_eq_left (le_of_not_ge hb), min_eq_left (le_trans hab (le_of_not_ge hb))]
      rw [max_eq_right (by linarith : 0 ≤ b - (2 * a - b))]
      linarith

/-- Exact coarsening subadditivity `fCell c y u + fCell y d u ≤ fCell c d u`. -/
theorem fCell_split_le {c y d u : ℝ} (hcy : c ≤ y) (hyd : y ≤ d) :
    fCell c y u + fCell y d u ≤ fCell c d u := by
  unfold fCell
  set p := min y u
  set q := min d u
  have hpy : p ≤ y := min_le_left _ _
  have hpq : p ≤ q := min_le_min hyd le_rfl
  by_cases hq : q ≤ 2 * y - d
  · have hm2 : max 0 (q - (2 * y - d)) = 0 := max_eq_left (by linarith)
    rw [hm2]
    have hm1 : max 0 (p - (2 * c - y)) ≤ max 0 (q - (2 * c - d)) :=
      max_le_max_left 0 (by linarith)
    linarith
  · push Not at hq
    have hm2 : max 0 (q - (2 * y - d)) = q - (2 * y - d) := max_eq_right (by linarith)
    have hm3 : max 0 (q - (2 * c - d)) = q - (2 * c - d) := max_eq_right (by linarith)
    have hm1 : max 0 (p - (2 * c - y)) ≤ 2 * (y - c) := max_le (by linarith) (by linarith)
    rw [hm2, hm3]
    linarith

private theorem min_half_sub_eq (c d u : ℝ) :
    min d ((u + d) / 2) - c = (min d u - (2 * c - d)) / 2 := by
  by_cases h : u ≤ d
  · rw [min_eq_right (by linarith : (u + d) / 2 ≤ d), min_eq_right h]; ring
  · rw [min_eq_left (by linarith : d ≤ (u + d) / 2), min_eq_left (le_of_not_ge h)]; ring

theorem integral_hCell_mul_eq {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1)
    {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ u in (0 : ℝ)..1, hCell a b u * g u =
      ∫ u in max (2 * a - b) 0..b, (b - u) * g u := by
  set lo : ℝ := max (2 * a - b) 0
  have hlo0 : 0 ≤ lo := le_max_right _ _
  have hlob : lo ≤ b := max_le (by linarith) (le_trans ha0 hab)
  have hint_all : ∀ l r, IntervalIntegrable (fun u => hCell a b u * g u) volume l r :=
    fun l r => hCell_mul_integrable a b l r hg
  rw [← integral_add_adjacent_intervals (hint_all 0 lo) (hint_all lo 1)]
  rw [← integral_add_adjacent_intervals (hint_all lo b) (hint_all b 1)]
  have hzero_lo : ∫ u in (0 : ℝ)..lo, hCell a b u * g u = 0 := by
    rw [intervalIntegral.integral_of_le hlo0]
    refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
    unfold hCell
    have hnot : ¬ (2 * a - b < u ∧ u ≤ b) := by
      intro h
      by_cases hpos : 0 ≤ 2 * a - b
      · have hlo_eq : lo = 2 * a - b := max_eq_left hpos
        linarith [h.1, hu.2]
      · have hlo_eq : lo = 0 := max_eq_right (le_of_not_ge hpos)
        linarith [hu.1, hu.2]
    simp [hnot]
  have hzero_hi : ∫ u in b..1, hCell a b u * g u = 0 := by
    rw [intervalIntegral.integral_of_le hb1]
    refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
    unfold hCell
    have hnot : ¬ (2 * a - b < u ∧ u ≤ b) := fun h => not_lt_of_ge h.2 hu.1
    simp [hnot]
  rw [hzero_lo, hzero_hi, zero_add, add_zero]
  rw [intervalIntegral.integral_of_le hlob, intervalIntegral.integral_of_le hlob]
  refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
  unfold hCell
  rw [ite_eq_left ⟨lt_of_le_of_lt (le_max_left _ _) hu.1, hu.2⟩]

theorem integral_sCell_const_eq {a b r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∫ u in (0 : ℝ)..1, sCell a b u * (if u ≤ r then (1 : ℝ) else 0) =
      2 * (b - a) * min (max (2 * a - b) 0) r := by
  set hi : ℝ := min (max (2 * a - b) 0) r
  have hhi0 : 0 ≤ hi := le_min (le_max_right _ _) hr0
  have hhi1 : hi ≤ 1 := le_trans (min_le_right _ _) hr1
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hcongr : ∫ u in Set.Ioc (0 : ℝ) 1, sCell a b u * (if u ≤ r then (1 : ℝ) else 0) =
      ∫ u in Set.Ioc (0 : ℝ) 1, Set.indicator (Set.Ioc 0 hi) (fun _ => 2 * (b - a)) u := by
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
    unfold sCell
    by_cases h1 : u ≤ 2 * a - b
    · by_cases h2 : u ≤ r
      · have hle : u ≤ hi := le_min (le_trans h1 (le_max_left _ _)) h2
        simp [h1, h2, Set.indicator, Set.mem_Ioc, hu.1, hle]
      · have hgt : ¬ u ≤ hi := fun h => h2 (le_trans h (min_le_right _ _))
        simp [h1, h2, Set.indicator, Set.mem_Ioc, hgt]
    · have hgt : ¬ u ≤ hi := by
        intro h
        have h1' : u ≤ max (2 * a - b) 0 := le_trans h (min_le_left _ _)
        by_cases hp : 0 ≤ 2 * a - b
        · rw [max_eq_left hp] at h1'; exact h1 h1'
        · rw [max_eq_right (le_of_not_ge hp)] at h1'; linarith [hu.1]
      simp [h1, Set.indicator, Set.mem_Ioc, hgt]
  rw [hcongr, setIntegral_indicator measurableSet_Ioc]
  have hinter : Set.Ioc (0 : ℝ) 1 ∩ Set.Ioc 0 hi = Set.Ioc 0 hi := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_Ioc]
    exact ⟨fun ⟨_, h⟩ => h, fun ⟨h0, hhi⟩ => ⟨⟨h0, le_trans hhi hhi1⟩, h0, hhi⟩⟩
  rw [hinter, setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hhi0]
  ring

theorem wA_eq_integral_hCell_fCell {a b c d : ℝ}
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    wA a b c d = (1 / 4 : ℝ) * ∫ u in (0 : ℝ)..1, hCell a b u * fCell c d u := by
  rw [integral_hCell_mul_eq ha0 hab hb1 (fCell_continuous c d)]
  set lo : ℝ := max (2 * a - b) 0 with hlo_def
  unfold wA
  have hlo_eq : 2 * max a (b / 2) - b = lo := by
    rw [hlo_def]
    by_cases h : a ≤ b / 2
    · rw [max_eq_right h, max_eq_right (by linarith)]; ring
    · rw [max_eq_left (le_of_not_ge h), max_eq_left (by linarith)]
  have hb_eq : 2 * b - b = b := by ring
  let g : ℝ → ℝ := fun u => (b - u) * fCell c d u
  have hcov : ∫ x in max a (b / 2)..b, g (2 * x - b) =
      (2 : ℝ)⁻¹ • ∫ u in (2 * max a (b / 2) - b)..(2 * b - b), g u :=
    intervalIntegral.integral_comp_mul_sub g (by norm_num : (2 : ℝ) ≠ 0) b
      (a := max a (b / 2)) (b := b)
  have hpt : ∀ x : ℝ, wA_integrand b c d x = (1 / 2 : ℝ) * g (2 * x - b) := by
    intro x
    unfold wA_integrand
    dsimp only [g, fCell]
    have hm : min d (x + (d - b) / 2) - c = (min d (2 * x - b) - (2 * c - d)) / 2 := by
      have := min_half_sub_eq c d (2 * x - b)
      have heq : (2 * x - b + d) / 2 = x + (d - b) / 2 := by ring
      rwa [heq] at this
    rw [hm]
    have hmax : max 0 ((min d (2 * x - b) - (2 * c - d)) / 2) =
        max 0 (min d (2 * x - b) - (2 * c - d)) / 2 := by
      by_cases h : 0 ≤ min d (2 * x - b) - (2 * c - d)
      · rw [max_eq_right (by linarith), max_eq_right h]
      · rw [max_eq_left (by linarith), max_eq_left (by linarith)]; ring
    rw [hmax]
    ring
  calc ∫ x in max a (b / 2)..b, wA_integrand b c d x
      = ∫ x in max a (b / 2)..b, (1 / 2 : ℝ) * g (2 * x - b) := by
          congr 1; ext x; exact hpt x
    _ = (1 / 2 : ℝ) * ∫ x in max a (b / 2)..b, g (2 * x - b) := by
          rw [intervalIntegral.integral_const_mul]
    _ = (1 / 2 : ℝ) * ((2 : ℝ)⁻¹ • ∫ u in (2 * max a (b / 2) - b)..(2 * b - b), g u) := by
          rw [hcov]
    _ = (1 / 4 : ℝ) * ∫ u in lo..b, g u := by
          rw [hlo_eq, hb_eq, smul_eq_mul]; ring

/-! ## 3. Cell Moments & Exact Penalized `1 / 21` Factorization -/

/-- Unpenalized cubic Zeno potential `zenoU t = (7 / 144) * t ^ 3`. -/
noncomputable def zenoU (t : ℝ) : ℝ := (7 / 144 : ℝ) * t ^ 3

/-- Sharp cubic Zeno potential `zeno21 t = (1 / 21) * t ^ 3`. -/
noncomputable def zeno21 (t : ℝ) : ℝ := (1 / 21 : ℝ) * t ^ 3

/-- Single-cell first moment `mUCell a b = (1 / 4) * ∫ u in 0..1, hCell a b u * u`. -/
noncomputable def mUCell (a b : ℝ) : ℝ :=
  (1 / 4 : ℝ) * ∫ u in (0 : ℝ)..1, hCell a b u * u

/-- Single-cell penalized moment with constant weight `1/14` on `[0, 1/5]`:
    `mUPen14Cell c d = mUCell c d - (d - c) * min (max (2c - d) 0) (1/5) / 28`. -/
noncomputable def mUPen14Cell (c d : ℝ) : ℝ :=
  mUCell c d - (d - c) * min (max (2 * c - d) 0) (1 / 5) / 28

theorem mUCell_eq {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    mUCell a b =
      (b ^ 3 / 6 - (b * (max (2 * a - b) 0) ^ 2 / 2 - (max (2 * a - b) 0) ^ 3 / 3)) / 4 := by
  unfold mUCell
  rw [integral_hCell_mul_eq ha0 hab hb1 (g := fun u => u) continuous_id']
  have heq : (fun u : ℝ => (b - u) * u) = fun u => (0 : ℝ) + b * u + (-1 : ℝ) * u ^ 2 := by
    ext u; ring
  rw [heq, integral_quad]
  ring

theorem mUCell_zero_one : mUCell 0 1 = 1 / 24 := by
  rw [mUCell_eq le_rfl zero_le_one le_rfl]
  rw [max_eq_right (by norm_num : (2 : ℝ) * 0 - 1 ≤ 0)]
  norm_num

theorem mUCell_le_zenoU_sub {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    mUCell a b ≤ zenoU b - zenoU a := by
  rw [mUCell_eq ha0 hab hb1]
  unfold zenoU
  by_cases ha_half : a ≤ b / 2
  · rw [max_eq_right (by linarith : 2 * a - b ≤ 0)]
    have ha3 : a ^ 3 ≤ (b / 2) ^ 3 := pow_le_pow_left₀ ha0 ha_half 3
    have hb3 : 0 ≤ b ^ 3 := pow_nonneg (le_trans ha0 hab) 3
    linarith
  · push Not at ha_half
    rw [max_eq_left (by linarith : 0 ≤ 2 * a - b)]
    have hfact :
        ((7 / 144 : ℝ) * b ^ 3 - (7 / 144 : ℝ) * a ^ 3) -
          (b ^ 3 / 6 - (b * (2 * a - b) ^ 2 / 2 - (2 * a - b) ^ 3 / 3)) / 4 =
        (b - a) * ((206 * a - 113 * b) ^ 2 + 3 * b ^ 2) / (144 * 412) := by ring
    have hnn : 0 ≤ (b - a) * ((206 * a - 113 * b) ^ 2 + 3 * b ^ 2) / (144 * 412) :=
      div_nonneg (mul_nonneg (sub_nonneg.mpr hab) (by positivity)) (by norm_num)
    linarith

/-- **KEY 3-LINE EXACT FACTORIZATION FOR `1 / 21`:**
    For ALL `0 ≤ c ≤ d ≤ 1`,
      `mUPen14Cell c d ≤ zeno21 d - zeno21 c`. -/
theorem mUPen14Cell_le_zeno21_sub {c d : ℝ} (hc0 : 0 ≤ c) (hcd : c ≤ d) (hd1 : d ≤ 1) :
    mUPen14Cell c d ≤ zeno21 d - zeno21 c := by
  unfold mUPen14Cell zeno21
  rw [mUCell_eq hc0 hcd hd1]
  by_cases h1 : c ≤ d / 2
  · rw [max_eq_right (by linarith : 2 * c - d ≤ 0), min_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 5)]
    have hc3 : c ^ 3 ≤ (d / 2) ^ 3 := pow_le_pow_left₀ hc0 h1 3
    linarith
  · push Not at h1
    have hd_pos : 0 < d := by linarith
    have h2cd_pos : 0 < 2 * c - d := by linarith
    rw [max_eq_left (le_of_lt h2cd_pos)]
    set t : ℝ := (2 * c - d) / d
    have ht0 : 0 < t := div_pos h2cd_pos hd_pos
    have ht1 : t ≤ 1 := by
      rw [div_le_one hd_pos]; linarith
    have h2cd_eq : 2 * c - d = d * t := by
      dsimp only [t]; field_simp
    have hc_eq : c = d * (1 + t) / 2 := by linarith
    have hbase :
        ((1 / 21 : ℝ) * d ^ 3 - (1 / 21 : ℝ) * c ^ 3) -
          (d ^ 3 / 6 - (d * (2 * c - d) ^ 2 / 2 - (2 * c - d) ^ 3 / 3)) / 4 =
        d ^ 3 * t * (1 - t) * (5 * t - 1) / 56 := by
      rw [h2cd_eq, hc_eq]; ring
    by_cases h2 : c ≤ 3 * d / 5
    · have ht_le : t ≤ 1 / 5 := by
        dsimp only [t]; rw [div_le_iff₀ hd_pos]; linarith
      have h2cd_le : 2 * c - d ≤ 1 / 5 := by linarith [mul_le_mul_of_nonneg_left hd1 (by norm_num : (0 : ℝ) ≤ 1 / 5)]
      rw [min_eq_left h2cd_le]
      have hpen_eq : (d - c) * (2 * c - d) / 28 = d ^ 2 * t * (1 - t) / 56 := by
        rw [h2cd_eq, hc_eq]; ring
      have hd3_le_d2 : d ^ 3 ≤ d ^ 2 := by
        have : 0 ≤ d ^ 2 * (1 - d) := mul_nonneg (sq_nonneg d) (by linarith)
        linarith
      have hpen_ge : d ^ 3 * t * (1 - t) / 56 ≤ d ^ 2 * t * (1 - t) / 56 := by
        have ht1t : 0 ≤ t * (1 - t) := mul_nonneg (le_of_lt ht0) (by linarith)
        nlinarith
      have hsum : d ^ 3 * t * (1 - t) * (5 * t - 1) / 56 + d ^ 3 * t * (1 - t) / 56 =
          5 * d ^ 3 * t ^ 2 * (1 - t) / 56 := by ring
      have hnn : 0 ≤ 5 * d ^ 3 * t ^ 2 * (1 - t) / 56 := by
        have : 0 ≤ 1 - t := by linarith
        positivity
      linarith
    · push Not at h2
      have ht_ge : 1 / 5 ≤ t := by
        dsimp only [t]; rw [le_div_iff₀ hd_pos]; linarith
      have hpen_nn : 0 ≤ (d - c) * min (2 * c - d) (1 / 5) / 28 :=
        div_nonneg (mul_nonneg (sub_nonneg.mpr hcd) (le_min (le_of_lt h2cd_pos) (by norm_num)))
          (by norm_num)
      have hbase_nn : 0 ≤ d ^ 3 * t * (1 - t) * (5 * t - 1) / 56 := by
        have h1t : 0 ≤ 1 - t := by linarith
        have h5t : 0 ≤ 5 * t - 1 := by linarith
        positivity
      linarith

/-- **EXACT `1 / 21` BOUND** for the homogeneous slack penalty `(1 / 8) * ∫ sCell * (1 - u)`. -/
theorem mUCell_single_pen_le_zeno21_sub {c d : ℝ} (hc0 : 0 ≤ c) (hcd : c ≤ d) (hd1 : d ≤ 1) :
    mUCell c d - (d - c) * (max (2 * c - d) 0 - (max (2 * c - d) 0) ^ 2 / 2) / 4 ≤
      zeno21 d - zeno21 c := by
  unfold zeno21
  rw [mUCell_eq hc0 hcd hd1]
  by_cases h1 : c ≤ d / 2
  · rw [max_eq_right (by linarith : 2 * c - d ≤ 0)]
    have hc3 : c ^ 3 ≤ (d / 2) ^ 3 := pow_le_pow_left₀ hc0 h1 3
    linarith
  · push Not at h1
    have hd_pos : 0 < d := by linarith
    rw [max_eq_left (by linarith : 0 ≤ 2 * c - d)]
    set t : ℝ := (2 * c - d) / d
    have ht0 : 0 < t := div_pos (by linarith) hd_pos
    have ht1 : t ≤ 1 := by rw [div_le_one hd_pos]; linarith
    have h2cd_eq : 2 * c - d = d * t := by dsimp only [t]; field_simp
    have hc_eq : c = d * (1 + t) / 2 := by linarith
    have hfact :
        ((1 / 21 : ℝ) * d ^ 3 - (1 / 21 : ℝ) * c ^ 3) -
          ((d ^ 3 / 6 - (d * (2 * c - d) ^ 2 / 2 - (2 * c - d) ^ 3 / 3)) / 4 -
           (d - c) * ((2 * c - d) - (2 * c - d) ^ 2 / 2) / 4) =
        d ^ 3 * t * (1 - t) * (4 + t) * 3 / 112 +
          d ^ 2 * (1 - d) * t * (1 - t) / 8 := by
      rw [h2cd_eq, hc_eq]; ring
    have hnn1 : 0 ≤ d ^ 3 * t * (1 - t) * (4 + t) * 3 / 112 := by
      have : 0 ≤ 1 - t := by linarith
      positivity
    have hnn2 : 0 ≤ d ^ 2 * (1 - d) * t * (1 - t) / 8 := by
      have : 0 ≤ 1 - d := by linarith
      have : 0 ≤ 1 - t := by linarith
      positivity
    linarith

/-! ## 4. Arbitrary Finite Interval Partitions -/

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

def hasCut : {b : ℝ} → {k : ℕ} → Partition b k → ℝ → Prop
  | _, _, .single _ _, _ => False
  | _, _, .snoc (a := a) P _ _, y => y = a ∨ hasCut P y

def hasCell : {b : ℝ} → {k : ℕ} → Partition b k → ℝ → ℝ → Prop
  | b, _, .single _ _, a, c => a = 0 ∧ c = b
  | b, _, .snoc (a := a') P _ _, a, c => (a = a' ∧ c = b) ∨ hasCell P a c

theorem classify_of_ge {b : ℝ} {k : ℕ} (P : Partition b k) (hb : 3 / 5 ≤ b) :
    (∃ y, hasCut P y ∧ 1 / 2 ≤ y ∧ y ≤ 3 / 5) ∨
    (∃ a c, hasCell P a c ∧ 0 ≤ a ∧ a ≤ 1 / 2 ∧ 3 / 5 ≤ c ∧ c ≤ b) := by
  induction P with
  | @single b hb0 _ =>
    exact Or.inr ⟨0, b, ⟨rfl, rfl⟩, le_rfl, by norm_num, hb, le_rfl⟩
  | @snoc a b _ P hab _ ih =>
    by_cases h1 : a ≤ 1 / 2
    · exact Or.inr ⟨a, b, Or.inl ⟨rfl, rfl⟩, P.nonneg, h1, hb, le_rfl⟩
    · by_cases h2 : a ≤ 3 / 5
      · exact Or.inl ⟨a, Or.inl rfl, le_of_not_ge h1, h2⟩
      · rcases ih (le_of_not_ge h2) with ⟨y, hy, hyl, hyh⟩ | ⟨x, c, hxc, hx0, hxl, hch, hca⟩
        · exact Or.inl ⟨y, Or.inr hy, hyl, hyh⟩
        · exact Or.inr ⟨x, c, Or.inr hxc, hx0, hxl, hch, le_trans hca hab⟩

theorem classify {k : ℕ} (P : Partition 1 k) :
    (∃ y, hasCut P y ∧ 1 / 2 ≤ y ∧ y ≤ 3 / 5) ∨
    (∃ a c, hasCell P a c ∧ 0 ≤ a ∧ a ≤ 1 / 2 ∧ 3 / 5 ≤ c ∧ c ≤ 1) :=
  classify_of_ge P (by norm_num)

noncomputable def welfareA_cell (a b : ℝ) : {d : ℝ} → {l : ℕ} → Partition d l → ℝ
  | d, _, .single _ _ => wA a b 0 d
  | d, _, .snoc (a := c) Q _ _ => welfareA_cell a b Q + wA a b c d

noncomputable def welfareA {d : ℝ} {l : ℕ} : {b : ℝ} → {k : ℕ} → Partition b k → Partition d l → ℝ
  | b, _, .single _ _, Q => welfareA_cell 0 b Q
  | b, _, .snoc (a := a) P _ _, Q => welfareA P Q + welfareA_cell a b Q

noncomputable def welfareB {b d : ℝ} {k l : ℕ} (P : Partition b k) (Q : Partition d l) : ℝ :=
  welfareA Q P

noncomputable def welfareKL {b d : ℝ} {k l : ℕ} (P : Partition b k) (Q : Partition d l) : ℝ :=
  welfareA P Q + welfareB P Q

noncomputable def hPart : {b : ℝ} → {k : ℕ} → Partition b k → ℝ → ℝ
  | b, _, .single _ _, u => hCell 0 b u
  | b, _, .snoc (a := a) P _ _, u => hPart P u + hCell a b u

noncomputable def fPart : {b : ℝ} → {k : ℕ} → Partition b k → ℝ → ℝ
  | b, _, .single _ _, u => fCell 0 b u
  | b, _, .snoc (a := a) P _ _, u => fPart P u + fCell a b u

noncomputable def sPart : {b : ℝ} → {k : ℕ} → Partition b k → ℝ → ℝ
  | b, _, .single _ _, u => sCell 0 b u
  | b, _, .snoc (a := a) P _ _, u => sPart P u + sCell a b u

noncomputable def dPart {k : ℕ} (P : Partition 1 k) (u : ℝ) : ℝ :=
  (1 + u) / 2 - fPart P u

noncomputable def mUPart {b : ℝ} {k : ℕ} (P : Partition b k) : ℝ :=
  (1 / 4 : ℝ) * ∫ u in (0 : ℝ)..1, hPart P u * u

noncomputable def mUPen14Part : {b : ℝ} → {k : ℕ} → Partition b k → ℝ
  | b, _, .single _ _ => mUPen14Cell 0 b
  | b, _, .snoc (a := a) P _ _ => mUPen14Part P + mUPen14Cell a b

theorem hPart_nonneg {b : ℝ} {k : ℕ} (P : Partition b k) (u : ℝ) : 0 ≤ hPart P u := by
  induction P with
  | single _ _ => exact hCell_nonneg _ _ u
  | snoc _ _ _ ih => exact add_nonneg ih (hCell_nonneg _ _ u)

theorem sPart_nonneg {b : ℝ} {k : ℕ} (P : Partition b k) (u : ℝ) : 0 ≤ sPart P u := by
  induction P with
  | single hb0 _ => exact sCell_nonneg hb0 u
  | snoc _ hab _ ih => exact add_nonneg ih (sCell_nonneg hab u)

theorem fPart_continuous {b : ℝ} {k : ℕ} (P : Partition b k) : Continuous (fPart P) := by
  induction P with
  | single _ _ => exact fCell_continuous _ _
  | snoc _ _ _ ih => exact ih.add (fCell_continuous _ _)

theorem hPart_mul_integrable {b : ℝ} {k : ℕ} (P : Partition b k) (l r : ℝ)
    {g : ℝ → ℝ} (hg : Continuous g) :
    IntervalIntegrable (fun u => hPart P u * g u) volume l r := by
  induction P with
  | single _ _ => exact hCell_mul_integrable _ _ l r hg
  | snoc P _ _ ih =>
    simp only [hPart, add_mul]
    exact ih.add (hCell_mul_integrable _ _ l r hg)

theorem sPart_mul_integrable {b : ℝ} {k : ℕ} (P : Partition b k) (l r : ℝ)
    {g : ℝ → ℝ} (hg : Continuous g) :
    IntervalIntegrable (fun u => sPart P u * g u) volume l r := by
  induction P with
  | single _ _ => exact sCell_mul_integrable _ _ l r hg
  | snoc P _ _ ih =>
    simp only [sPart, add_mul]
    exact ih.add (sCell_mul_integrable _ _ l r hg)

theorem hPart_add_two_fPart_add_sPart_le {b : ℝ} {k : ℕ} (P : Partition b k) (u : ℝ) :
    hPart P u + 2 * fPart P u + sPart P u ≤ 2 * b := by
  induction P with
  | @single b hb0 _ =>
    simp only [hPart, fPart, sPart]
    linarith [hCell_add_two_fCell_add_sCell_le (a := 0) (b := b) (u := u) hb0]
  | @snoc a b _ P hab _ ih =>
    simp only [hPart, fPart, sPart]
    linarith [hCell_add_two_fCell_add_sCell_le (a := a) (b := b) (u := u) hab]

theorem hPart_le_two_sub_sub_sPart {k : ℕ} (P : Partition 1 k) (u : ℝ) :
    hPart P u ≤ 2 * (1 - fPart P u) - sPart P u := by
  linarith [hPart_add_two_fPart_add_sPart_le P u]

theorem fPart_ge_min {b : ℝ} {k : ℕ} (P : Partition b k) {u : ℝ} (hu0 : 0 ≤ u) :
    min b u ≤ fPart P u := by
  induction P with
  | @single b hb0 _ =>
    simp only [fPart]
    have h := fCell_ge_min_sub (a := 0) (b := b) (u := u) hb0
    rw [min_eq_left hu0, sub_zero] at h
    exact h
  | @snoc a b _ P hab _ ih =>
    simp only [fPart]
    linarith [fCell_ge_min_sub (a := a) (b := b) (u := u) hab]

theorem fPart_ge_id {k : ℕ} (P : Partition 1 k) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    u ≤ fPart P u := by
  have h := fPart_ge_min P hu0
  rwa [min_eq_right hu1] at h

theorem fPart_le_fCell_zero {b : ℝ} {k : ℕ} (P : Partition b k) (u : ℝ) :
    fPart P u ≤ fCell 0 b u := by
  induction P with
  | single _ _ => exact le_rfl
  | @snoc a b _ P hab _ ih =>
    simp only [fPart]
    linarith [fCell_split_le (c := 0) (y := a) (d := b) (u := u) P.nonneg hab]

theorem fPart_le_half_add {k : ℕ} (P : Partition 1 k) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    fPart P u ≤ (1 + u) / 2 := by
  have h := fPart_le_fCell_zero P u
  unfold fCell at h
  rw [min_eq_right hu1, max_eq_right (by linarith : 0 ≤ u - (2 * 0 - 1))] at h
  linarith

theorem dPart_nonneg {k : ℕ} (P : Partition 1 k) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ dPart P u := by
  unfold dPart; linarith [fPart_le_half_add P hu0 hu1]

theorem hasCut_le {b : ℝ} {k : ℕ} (P : Partition b k) {y : ℝ} (hy : hasCut P y) :
    y ≤ b := by
  induction P with
  | single _ _ => exact False.elim hy
  | @snoc a b _ P hab _ ih =>
    rcases hy with rfl | hy'
    · exact hab
    · exact le_trans (ih hy') hab

theorem fPart_le_split_of_hasCut {b : ℝ} {k : ℕ} (P : Partition b k) {y : ℝ}
    (hy : hasCut P y) (u : ℝ) :
    fPart P u ≤ fCell 0 y u + fCell y b u := by
  induction P with
  | single _ _ => exact False.elim hy
  | @snoc a b _ P hab _ ih =>
    rcases hy with rfl | hyP
    · simp only [fPart]
      linarith [fPart_le_fCell_zero P u]
    · simp only [fPart]
      have h1 := ih hyP
      have hya : y ≤ a := hasCut_le P hyP
      linarith [fCell_split_le (c := y) (y := a) (d := b) (u := u) hya hab]

theorem welfareA_cell_eq_integral {a b d : ℝ} {l : ℕ}
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) (Q : Partition d l) :
    welfareA_cell a b Q = (1 / 4 : ℝ) * ∫ u in (0 : ℝ)..1, hCell a b u * fPart Q u := by
  induction Q with
  | @single d _ _ =>
    simp only [welfareA_cell, fPart]
    exact wA_eq_integral_hCell_fCell ha0 hab hb1
  | @snoc c d _ Q _ _ ih =>
    simp only [welfareA_cell, fPart, mul_add]
    rw [ih, wA_eq_integral_hCell_fCell ha0 hab hb1, ← mul_add,
        ← integral_add (hCell_mul_integrable a b 0 1 Q.fPart_continuous)
                       (hCell_mul_integrable a b 0 1 (fCell_continuous c d))]

theorem welfareA_eq_integral_hPart_fPart {b d : ℝ} {k l : ℕ}
    (P : Partition b k) (Q : Partition d l) :
    welfareA P Q = (1 / 4 : ℝ) * ∫ u in (0 : ℝ)..1, hPart P u * fPart Q u := by
  induction P with
  | @single b hb0 hb1 =>
    simp only [welfareA, hPart]
    exact welfareA_cell_eq_integral le_rfl hb0 hb1 Q
  | @snoc a b _ P hab hb1 ih =>
    simp only [welfareA, hPart, add_mul]
    rw [ih, welfareA_cell_eq_integral P.nonneg hab hb1 Q, ← mul_add,
        ← integral_add (hPart_mul_integrable P 0 1 Q.fPart_continuous)
                       (hCell_mul_integrable a b 0 1 Q.fPart_continuous)]

theorem mUPart_le_zenoU {b : ℝ} {k : ℕ} (P : Partition b k) :
    mUPart P ≤ zenoU b := by
  induction P with
  | @single b hb0 hb1 =>
    have heq : mUPart (Partition.single hb0 hb1) = mUCell 0 b := rfl
    rw [heq]
    have h := mUCell_le_zenoU_sub le_rfl hb0 hb1
    unfold zenoU at h ⊢
    linarith
  | @snoc a b _ P hab hb1 ih =>
    have heq : mUPart (P.snoc hab hb1) = mUPart P + mUCell a b := by
      unfold mUPart mUCell
      simp only [hPart, add_mul]
      rw [integral_add (hPart_mul_integrable P 0 1 (g := fun u => u) continuous_id')
                       (hCell_mul_integrable a b 0 1 (g := fun u => u) continuous_id'), mul_add]
    rw [heq]
    linarith [mUCell_le_zenoU_sub P.nonneg hab hb1]

theorem mUPart_le_seven_over_144 {k : ℕ} (P : Partition 1 k) :
    mUPart P ≤ 7 / 144 := by
  have h := mUPart_le_zenoU P
  have hz : zenoU 1 = 7 / 144 := by unfold zenoU; norm_num
  linarith

theorem mUPen14Part_le_zeno21 {b : ℝ} {k : ℕ} (P : Partition b k) :
    mUPen14Part P ≤ zeno21 b := by
  induction P with
  | @single b hb0 hb1 =>
    simp only [mUPen14Part]
    have h := mUPen14Cell_le_zeno21_sub le_rfl hb0 hb1
    unfold zeno21 at h ⊢
    linarith
  | @snoc a b _ P hab hb1 ih =>
    simp only [mUPen14Part]
    linarith [mUPen14Cell_le_zeno21_sub P.nonneg hab hb1]

theorem mUPen14Part_le_one_over_21 {k : ℕ} (P : Partition 1 k) :
    mUPen14Part P ≤ 1 / 21 := by
  have h := mUPen14Part_le_zeno21 P
  have hz : zeno21 1 = 1 / 21 := by unfold zeno21; norm_num
  linarith

/-! ## 5. Exact Single-vs-Any Theorem: `U({[0, 1]}, Q) ≤ 29 / 168` -/

theorem integral_one_sub_sq_div_four :
    ∫ u in (0 : ℝ)..1, (1 - u) ^ 2 / 4 = 1 / 12 := by
  have heq : (fun u : ℝ => (1 - u) ^ 2 / 4) =
      fun u => (1 / 4 : ℝ) + (-1 / 2) * u + (1 / 4) * u ^ 2 := by
    ext u; ring
  rw [heq, integral_quad]
  norm_num

theorem integral_gLo_sq :
    ∫ u in (0 : ℝ)..1, (if u ≤ 1 / 2 then min (1 / 5 : ℝ) ((1 / 2 - u) / 2) else 0) ^ 2 =
      7 / 750 := by
  let gLo : ℝ → ℝ := fun u => if u ≤ 1 / 2 then min (1 / 5 : ℝ) ((1 / 2 - u) / 2) else 0
  have hint : ∀ l r, IntervalIntegrable (fun u => gLo u ^ 2) volume l r := by
    intro l r
    have hc : Continuous (fun u : ℝ => (max 0 (min (1 / 5 : ℝ) ((1 / 2 - u) / 2))) ^ 2) := by
      fun_prop
    have heq : (fun u : ℝ => gLo u ^ 2) =
        fun u => (max 0 (min (1 / 5 : ℝ) ((1 / 2 - u) / 2))) ^ 2 := by
      ext u; dsimp only [gLo]
      by_cases h : u ≤ 1 / 2
      · rw [ite_eq_left h, max_eq_right (le_min (by norm_num) (by linarith))]
      · rw [ite_eq_right h, max_eq_left (le_trans (min_le_right _ _) (by linarith))]
    rw [heq]
    exact hc.intervalIntegrable l r
  rw [← integral_add_adjacent_intervals (hint 0 (1 / 10)) (hint (1 / 10) 1)]
  rw [← integral_add_adjacent_intervals (hint (1 / 10) (1 / 2)) (hint (1 / 2) 1)]
  have h1 : ∫ u in (0 : ℝ)..(1 / 10), gLo u ^ 2 = 1 / 250 := by
    have heq : ∫ u in (0 : ℝ)..(1 / 10), gLo u ^ 2 =
        ∫ u in (0 : ℝ)..(1 / 10), ((1 / 25 : ℝ) + 0 * u + 0 * u ^ 2) := by
      refine integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 10)] at hu
      dsimp only [gLo]
      rw [ite_eq_left (by linarith [hu.2]), min_eq_left (by linarith [hu.2])]
      ring
    rw [heq, integral_quad]; norm_num
  have h2 : ∫ u in (1 / 10 : ℝ)..(1 / 2), gLo u ^ 2 = 2 / 375 := by
    have heq : ∫ u in (1 / 10 : ℝ)..(1 / 2), gLo u ^ 2 =
        ∫ u in (1 / 10 : ℝ)..(1 / 2), ((1 / 16 : ℝ) + (-1 / 4) * u + (1 / 4) * u ^ 2) := by
      refine integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le (by norm_num : (1 / 10 : ℝ) ≤ 1 / 2)] at hu
      dsimp only [gLo]
      rw [ite_eq_left hu.2, min_eq_right (by linarith [hu.1])]
      ring
    rw [heq, integral_quad]; norm_num
  have h3 : ∫ u in (1 / 2 : ℝ)..1, gLo u ^ 2 = 0 := by
    rw [intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
    refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
    dsimp only [gLo]
    rw [ite_eq_right (not_le_of_gt hu.1)]
    ring
  rw [h1, h2, h3]
  norm_num

/-- Deficit lower bound `g y u = min (1 - y) (max 0 (y - u)) / 2`. -/
noncomputable def gDef (y u : ℝ) : ℝ :=
  min (1 - y) (max 0 (y - u)) / 2

theorem gDef_nonneg {y : ℝ} (hy1 : y ≤ 1) (u : ℝ) : 0 ≤ gDef y u := by
  unfold gDef
  exact div_nonneg (le_min (by linarith) (le_max_left _ _)) (by norm_num)

theorem dPart_ge_gDef {k : ℕ} (P : Partition 1 k) {y : ℝ} (hy : hasCut P y)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    gDef y u ≤ dPart P u := by
  unfold dPart gDef
  have hsplit := fPart_le_split_of_hasCut P hy u
  unfold fCell at hsplit
  by_cases hu_y : u ≤ y
  · rw [min_eq_right hu_y, max_eq_right (by linarith : 0 ≤ u - (2 * 0 - y)),
        min_eq_right hu1] at hsplit
    rw [max_eq_right (by linarith : 0 ≤ y - u)]
    by_cases h2 : u ≤ 2 * y - 1
    · rw [max_eq_left (by linarith : u - (2 * y - 1) ≤ 0)] at hsplit
      rw [min_eq_left (by linarith : 1 - y ≤ y - u)]
      linarith
    · rw [max_eq_right (by linarith : 0 ≤ u - (2 * y - 1))] at hsplit
      rw [min_eq_right (by linarith : y - u ≤ 1 - y)]
      linarith
  · push Not at hu_y
    rw [max_eq_left (by linarith : y - u ≤ 0), min_eq_right (by linarith : 0 ≤ 1 - y)]
    linarith [fPart_le_half_add P hu0 hu1]

/-- Fixed deficit lower bound for ANY cut point `y ∈ [1 / 2, 3 / 5]`. -/
noncomputable def gLo (u : ℝ) : ℝ :=
  if u ≤ 1 / 2 then min (1 / 5 : ℝ) ((1 / 2 - u) / 2) else 0

theorem gLo_nonneg (u : ℝ) : 0 ≤ gLo u := by
  unfold gLo
  split_ifs with h
  · exact le_min (by norm_num) (by linarith)
  · exact le_rfl

theorem gLo_le_gDef {y : ℝ} (hyl : 1 / 2 ≤ y) (hyh : y ≤ 3 / 5) (u : ℝ) :
    gLo u ≤ gDef y u := by
  unfold gLo gDef
  split_ifs with hu
  · rw [max_eq_right (by linarith : 0 ≤ y - u)]
    have h1 : min (1 / 5 : ℝ) ((1 / 2 - u) / 2) ≤ (1 - y) / 2 :=
      le_trans (min_le_left _ _) (by linarith)
    have h2 : min (1 / 5 : ℝ) ((1 / 2 - u) / 2) ≤ (y - u) / 2 :=
      le_trans (min_le_right _ _) (by linarith)
    have heq : min (1 - y) (y - u) / 2 = min ((1 - y) / 2) ((y - u) / 2) := by
      by_cases h : 1 - y ≤ y - u
      · rw [min_eq_left h, min_eq_left (by linarith)]
      · rw [min_eq_right (le_of_not_ge h), min_eq_right (by linarith)]
    rw [heq]
    exact le_min h1 h2
  · exact div_nonneg (le_min (by linarith) (le_max_left _ _)) (by norm_num)

theorem gLo_continuous : Continuous gLo := by
  have heq : gLo = fun u : ℝ => max 0 (min (1 / 5 : ℝ) ((1 / 2 - u) / 2)) := by
    ext u; unfold gLo
    by_cases h : u ≤ 1 / 2
    · rw [ite_eq_left h, max_eq_right (le_min (by norm_num) (by linarith))]
    · rw [ite_eq_right h, max_eq_left (le_trans (min_le_right _ _) (by linarith))]
  rw [heq]; fun_prop

/-- **CASE AA THEOREM (`U(P, Q) ≤ 1541 / 9000 < 29 / 168`):**
    If BOTH `P` and `Q` have a cut point in `[1 / 2, 3 / 5]`, then
      `welfareKL P Q ≤ 1541 / 9000 < 29 / 168`. -/
theorem welfareKL_AA_le_29_168 {k l : ℕ} (P : Partition 1 k) (Q : Partition 1 l)
    {yP yQ : ℝ} (hcutP : hasCut P yP) (hyPl : 1 / 2 ≤ yP) (hyPh : yP ≤ 3 / 5)
    (hcutQ : hasCut Q yQ) (hyQl : 1 / 2 ≤ yQ) (hyQh : yQ ≤ 3 / 5) :
    welfareKL P Q ≤ 29 / 168 := by
  have hpt : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      (1 / 4 : ℝ) * (hPart P u * fPart Q u + hPart Q u * fPart P u) ≤
      (1 / 4 : ℝ) * (hPart P u * u + hPart Q u * u) + (1 - u) ^ 2 / 4 - gLo u ^ 2 := by
    intro u ⟨hu0, hu1⟩
    have hfP_lo : u ≤ fPart P u := fPart_ge_id P hu0 hu1
    have hfQ_lo : u ≤ fPart Q u := fPart_ge_id Q hu0 hu1
    have hgP : gLo u ≤ dPart P u :=
      le_trans (gLo_le_gDef hyPl hyPh u) (dPart_ge_gDef P hcutP (by linarith) (by linarith) hu0 hu1)
    have hgQ : gLo u ≤ dPart Q u :=
      le_trans (gLo_le_gDef hyQl hyQh u) (dPart_ge_gDef Q hcutQ (by linarith) (by linarith) hu0 hu1)
    have hPA : hPart P u * fPart Q u ≤
        hPart P u * u + 2 * (1 - fPart P u) * (fPart Q u - u) := by
      have h1 : hPart P u * (fPart Q u - u) ≤ 2 * (1 - fPart P u) * (fPart Q u - u) :=
        mul_le_mul_of_nonneg_right (by linarith [hPart_le_two_sub_sub_sPart P u, sPart_nonneg P u])
          (sub_nonneg.mpr hfQ_lo)
      linarith
    have hPB : hPart Q u * fPart P u ≤
        hPart Q u * u + 2 * (1 - fPart Q u) * (fPart P u - u) := by
      have h1 : hPart Q u * (fPart P u - u) ≤ 2 * (1 - fPart Q u) * (fPart P u - u) :=
        mul_le_mul_of_nonneg_right (by linarith [hPart_le_two_sub_sub_sPart Q u, sPart_nonneg Q u])
          (sub_nonneg.mpr hfP_lo)
      linarith
    have hfact :
        (1 - u) ^ 2 / 4 -
          ((1 - fPart P u) * (fPart Q u - u) + (1 - fPart Q u) * (fPart P u - u)) / 2 =
        dPart P u * dPart Q u := by
      unfold dPart; ring
    have hsq : gLo u ^ 2 ≤ dPart P u * dPart Q u := by
      have hnn := gLo_nonneg u
      nlinarith
    linarith
  have hi_lhs : IntervalIntegrable
      (fun u => (1 / 4 : ℝ) * (hPart P u * fPart Q u + hPart Q u * fPart P u)) volume 0 1 :=
    ((hPart_mul_integrable P 0 1 Q.fPart_continuous).add
     (hPart_mul_integrable Q 0 1 P.fPart_continuous)).const_mul _
  have hi_mid : IntervalIntegrable
      (fun u => (1 / 4 : ℝ) * (hPart P u * u + hPart Q u * u)) volume 0 1 :=
    ((hPart_mul_integrable P 0 1 (g := fun u => u) continuous_id').add
     (hPart_mul_integrable Q 0 1 (g := fun u => u) continuous_id')).const_mul _
  have hi_sq : IntervalIntegrable (fun u : ℝ => (1 - u) ^ 2 / 4) volume 0 1 :=
    (by fun_prop : Continuous (fun u : ℝ => (1 - u) ^ 2 / 4)).intervalIntegrable 0 1
  have hi_g : IntervalIntegrable (fun u : ℝ => gLo u ^ 2) volume 0 1 :=
    (gLo_continuous.pow 2).intervalIntegrable 0 1
  have hmono := integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hi_lhs ((hi_mid.add hi_sq).sub hi_g) hpt
  have hlhs_eq : ∫ u in (0 : ℝ)..1,
      (1 / 4 : ℝ) * (hPart P u * fPart Q u + hPart Q u * fPart P u) = welfareKL P Q := by
    rw [intervalIntegral.integral_const_mul,
        integral_add (hPart_mul_integrable P 0 1 Q.fPart_continuous)
                     (hPart_mul_integrable Q 0 1 P.fPart_continuous),
        mul_add]
    unfold welfareKL welfareB
    rw [welfareA_eq_integral_hPart_fPart P Q, welfareA_eq_integral_hPart_fPart Q P]
  have hmid_eq : ∫ u in (0 : ℝ)..1,
      (1 / 4 : ℝ) * (hPart P u * u + hPart Q u * u) = mUPart P + mUPart Q := by
    rw [intervalIntegral.integral_const_mul,
        integral_add (hPart_mul_integrable P 0 1 (g := fun u => u) continuous_id')
                     (hPart_mul_integrable Q 0 1 (g := fun u => u) continuous_id'),
        mul_add]
    rfl
  have hgLo_int : ∫ u in (0 : ℝ)..1, gLo u ^ 2 = 7 / 750 := integral_gLo_sq
  rw [hlhs_eq, integral_sub (hi_mid.add hi_sq) hi_g, integral_add hi_mid hi_sq,
      hmid_eq, integral_one_sub_sq_div_four, hgLo_int] at hmono
  linarith [mUPart_le_seven_over_144 P, mUPart_le_seven_over_144 Q]

/-- Exact integral of `sCell c d u * (1 - u)` on `[0, 1]`. -/
theorem integral_sCell_one_sub {c d : ℝ} (hcd : c ≤ d) (hd1 : d ≤ 1) :
    ∫ u in (0 : ℝ)..1, sCell c d u * (1 - u) =
      2 * (d - c) * (max (2 * c - d) 0 - (max (2 * c - d) 0) ^ 2 / 2) := by
  set lo : ℝ := max (2 * c - d) 0
  have hlo0 : 0 ≤ lo := le_max_right _ _
  have hlo1 : lo ≤ 1 := max_le (by linarith) (by norm_num)
  have hint := fun l r => sCell_mul_integrable c d l r (g := fun u => 1 - u) (by fun_prop)
  rw [← integral_add_adjacent_intervals (hint 0 lo) (hint lo 1)]
  have hhi : ∫ u in lo..1, sCell c d u * (1 - u) = 0 := by
    rw [intervalIntegral.integral_of_le hlo1]
    refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
    unfold sCell
    have hnot : ¬ u ≤ 2 * c - d := by
      intro h
      have : lo = 2 * c - d := max_eq_left (by linarith [hu.1])
      linarith [hu.1]
    simp [hnot]
  have hlow : ∫ u in (0 : ℝ)..lo, sCell c d u * (1 - u) =
      2 * (d - c) * (lo - lo ^ 2 / 2) := by
    have hcongr : ∫ u in (0 : ℝ)..lo, sCell c d u * (1 - u) =
        ∫ u in (0 : ℝ)..lo, (2 * (d - c) + (-2 * (d - c)) * u + 0 * u ^ 2) := by
      rw [intervalIntegral.integral_of_le hlo0, intervalIntegral.integral_of_le hlo0]
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
      unfold sCell
      have hle : u ≤ 2 * c - d := by
        by_cases hp : 0 ≤ 2 * c - d
        · have : lo = 2 * c - d := max_eq_left hp
          linarith [hu.2]
        · have : lo = 0 := max_eq_right (le_of_not_ge hp)
          linarith [hu.1, hu.2]
      rw [ite_eq_left hle]; ring
    rw [hcongr, integral_quad]; ring
  rw [hlow, hhi, add_zero]

/-- Single-cell exact welfare upper bound against `{[0, 1]}`. -/
noncomputable def mUSinglePenCell (c d : ℝ) : ℝ :=
  mUCell c d - (1 / 8 : ℝ) * ∫ u in (0 : ℝ)..1, sCell c d u * (1 - u)

theorem mUSinglePenCell_le_zeno21_sub {c d : ℝ} (hc0 : 0 ≤ c) (hcd : c ≤ d) (hd1 : d ≤ 1) :
    mUSinglePenCell c d ≤ zeno21 d - zeno21 c := by
  unfold mUSinglePenCell
  rw [integral_sCell_one_sub hcd hd1]
  have := mUCell_single_pen_le_zeno21_sub hc0 hcd hd1
  linarith

/-- Partition sum of `mUSinglePenCell`. -/
noncomputable def mUSinglePenPart : {b : ℝ} → {k : ℕ} → Partition b k → ℝ
  | b, _, .single _ _ => mUSinglePenCell 0 b
  | b, _, .snoc (a := a) P _ _ => mUSinglePenPart P + mUSinglePenCell a b

theorem mUSinglePenPart_eq {b : ℝ} {k : ℕ} (P : Partition b k) :
    mUSinglePenPart P =
      mUPart P - (1 / 8 : ℝ) * ∫ u in (0 : ℝ)..1, sPart P u * (1 - u) := by
  induction P with
  | single _ _ => rfl
  | snoc P _ _ ih =>
    unfold mUSinglePenPart mUPart mUSinglePenCell mUCell
    simp only [hPart, sPart, add_mul]
    rw [integral_add (hPart_mul_integrable P 0 1 continuous_id')
                     (hCell_mul_integrable _ _ 0 1 continuous_id'),
        integral_add (sPart_mul_integrable P 0 1 (by fun_prop))
                     (sCell_mul_integrable _ _ 0 1 (by fun_prop))]
    unfold mUPart at ih
    linarith

theorem mUSinglePenPart_le_zeno21 {b : ℝ} {k : ℕ} (P : Partition b k) :
    mUSinglePenPart P ≤ zeno21 b := by
  induction P with
  | @single b hb0 hb1 =>
    simp only [mUSinglePenPart]
    have h := mUSinglePenCell_le_zeno21_sub le_rfl hb0 hb1
    unfold zeno21 at h ⊢; linarith
  | @snoc a b _ P hab hb1 ih =>
    simp only [mUSinglePenPart]
    linarith [mUSinglePenCell_le_zeno21_sub P.nonneg hab hb1]

/-- **EXACT SINGLE-VS-ANY THEOREM (`U({[0, 1]}, Q) ≤ 29 / 168`):**
    For ALL `l ≥ 1` and ALL `Q : Partition 1 l`,
      `welfareKL (Partition.single zero_le_one le_rfl) Q ≤ 29 / 168`.
    This bound is **asymptotically exact** at halving Zeno (`1/24 + 1/21 + 1/12 = 29/168`). -/
theorem welfareKL_single_le_29_168 {l : ℕ} (Q : Partition 1 l) :
    welfareKL (Partition.single zero_le_one le_rfl) Q ≤ 29 / 168 := by
  let S : Partition 1 1 := Partition.single zero_le_one le_rfl
  have hfS : ∀ u ∈ Set.Icc (0 : ℝ) 1, fPart S u = (1 + u) / 2 := by
    intro u ⟨hu0, hu1⟩
    simp only [S, fPart, fCell]
    rw [min_eq_right hu1, max_eq_right (by linarith : 0 ≤ u - (2 * 0 - 1))]; ring
  have hhS_le : ∀ u ∈ Set.Icc (0 : ℝ) 1, hPart S u ≤ 1 - u := by
    intro u ⟨hu0, hu1⟩
    simp only [S, hPart, hCell]
    split_ifs with h
    · exact le_rfl
    · linarith
  have hpt : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      (1 / 4 : ℝ) * (hPart S u * fPart Q u + hPart Q u * fPart S u) ≤
      (1 / 4 : ℝ) * (hPart Q u * u - (1 / 2 : ℝ) * sPart Q u * (1 - u)) +
        (1 / 4 : ℝ) * (1 - u) * u + (1 - u) ^ 2 / 4 := by
    intro u hu
    rcases hu with ⟨hu0, hu1⟩
    have hfS_eq := hfS u ⟨hu0, hu1⟩
    have hfQ_lo : u ≤ fPart Q u := fPart_ge_id Q hu0 hu1
    have hfQ_hi : fPart Q u ≤ (1 + u) / 2 := fPart_le_half_add Q hu0 hu1
    have hhS_u := hhS_le u ⟨hu0, hu1⟩
    have hhQ_le := hPart_le_two_sub_sub_sPart Q u
    have hA : hPart S u * fPart Q u ≤ (1 - u) * fPart Q u :=
      mul_le_mul_of_nonneg_right hhS_u (by linarith)
    have hB : hPart Q u * fPart S u ≤
        hPart Q u * u + (2 * (1 - fPart Q u) - sPart Q u) * ((1 - u) / 2) := by
      have h1 : fPart S u - u = (1 - u) / 2 := by rw [hfS_eq]; ring
      have h2 : hPart Q u * (fPart S u - u) ≤
          (2 * (1 - fPart Q u) - sPart Q u) * (fPart S u - u) :=
        mul_le_mul_of_nonneg_right hhQ_le (by linarith)
      have h3 : hPart Q u * fPart S u = hPart Q u * u + hPart Q u * (fPart S u - u) := by ring
      rw [h1] at h2 h3; linarith
    have hC : (1 - u) * (fPart Q u - u) + (1 - fPart Q u) * (1 - u) = (1 - u) ^ 2 := by ring
    linarith
  have hi_s1 : IntervalIntegrable (fun u : ℝ => sPart Q u * (1 - u)) volume 0 1 :=
    sPart_mul_integrable Q 0 1 (g := fun u => 1 - u) (by fun_prop)
  have hi_lhs : IntervalIntegrable
      (fun u => (1 / 4 : ℝ) * (hPart S u * fPart Q u + hPart Q u * fPart S u)) volume 0 1 :=
    ((hPart_mul_integrable S 0 1 Q.fPart_continuous).add
     (hPart_mul_integrable Q 0 1 S.fPart_continuous)).const_mul _
  have hi_q : IntervalIntegrable
      (fun u => (1 / 4 : ℝ) * (hPart Q u * u - (1 / 2 : ℝ) * (sPart Q u * (1 - u)))) volume 0 1 :=
    ((hPart_mul_integrable Q 0 1 continuous_id').sub (hi_s1.const_mul (1 / 2 : ℝ))).const_mul _
  have hi_r1 : IntervalIntegrable (fun u : ℝ => (1 / 4 : ℝ) * (1 - u) * u) volume 0 1 :=
    (by fun_prop : Continuous (fun u : ℝ => (1 / 4 : ℝ) * (1 - u) * u)).intervalIntegrable 0 1
  have hi_r2 : IntervalIntegrable (fun u : ℝ => (1 - u) ^ 2 / 4) volume 0 1 :=
    (by fun_prop : Continuous (fun u : ℝ => (1 - u) ^ 2 / 4)).intervalIntegrable 0 1
  have hmono := integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hi_lhs ((hi_q.add hi_r1).add hi_r2)
    (fun u hu => by have := hpt u hu; linarith)
  have hlhs_eq : ∫ u in (0 : ℝ)..1,
      (1 / 4 : ℝ) * (hPart S u * fPart Q u + hPart Q u * fPart S u) = welfareKL S Q := by
    rw [intervalIntegral.integral_const_mul,
        integral_add (hPart_mul_integrable S 0 1 Q.fPart_continuous)
                     (hPart_mul_integrable Q 0 1 S.fPart_continuous),
        mul_add]
    unfold welfareKL welfareB
    rw [welfareA_eq_integral_hPart_fPart S Q, welfareA_eq_integral_hPart_fPart Q S]
  have hq_eq : ∫ u in (0 : ℝ)..1,
      (1 / 4 : ℝ) * (hPart Q u * u - (1 / 2 : ℝ) * (sPart Q u * (1 - u))) =
      mUSinglePenPart Q := by
    rw [mUSinglePenPart_eq, mUPart,
        intervalIntegral.integral_const_mul,
        integral_sub (hPart_mul_integrable Q 0 1 continuous_id') (hi_s1.const_mul (1 / 2 : ℝ)),
        intervalIntegral.integral_const_mul]
    ring
  have hr1_eq : ∫ u in (0 : ℝ)..1, (1 / 4 : ℝ) * (1 - u) * u = 1 / 24 := by
    have : (fun u : ℝ => (1 / 4 : ℝ) * (1 - u) * u) =
        fun u => (0 : ℝ) + (1 / 4 : ℝ) * u + (-1 / 4 : ℝ) * u ^ 2 := by ext u; ring
    rw [this, integral_quad]; norm_num
  rw [hlhs_eq, integral_add (hi_q.add hi_r1) hi_r2, integral_add hi_q hi_r1,
      hq_eq, hr1_eq, integral_one_sub_sq_div_four] at hmono
  have hmQ : mUSinglePenPart Q ≤ 1 / 21 := by
    have := mUSinglePenPart_le_zeno21 Q
    have hz : zeno21 1 = 1 / 21 := by unfold zeno21; norm_num
    linarith
  linarith

theorem welfareKL_single_right_le_29_168 {k : ℕ} (P : Partition 1 k) :
    welfareKL P (Partition.single zero_le_one le_rfl) ≤ 29 / 168 := by
  have hsym : welfareKL P (Partition.single zero_le_one le_rfl) =
      welfareKL (Partition.single zero_le_one le_rfl) P := by
    unfold welfareKL welfareB; ring
  rw [hsym]
  exact welfareKL_single_le_29_168 P

/-! ## 6. Core Cell-Level Bounds, Penalty Trigger & Master Decoupling -/

theorem welfareKL_symm {k l : ℕ} (P : Partition 1 k) (Q : Partition 1 l) :
    welfareKL P Q = welfareKL Q P := by
  unfold welfareKL welfareB; ring

theorem fCell_self (x u : ℝ) : fCell x x u = 0 := by
  unfold fCell
  have h : min x u - (2 * x - x) ≤ 0 := by linarith [min_le_left x u]
  rw [max_eq_left h]
  norm_num

theorem hasCell_bounds {b : ℝ} {k : ℕ} (P : Partition b k) {a c : ℝ} (h : hasCell P a c) :
    0 ≤ a ∧ a ≤ c ∧ c ≤ b := by
  induction P with
  | @single b hb0 _ =>
    rcases h with ⟨rfl, rfl⟩
    exact ⟨le_rfl, hb0, le_rfl⟩
  | @snoc a' b _ P hab _ ih =>
    rcases h with ⟨rfl, rfl⟩ | hP
    · exact ⟨P.nonneg, hab, le_rfl⟩
    · rcases ih hP with ⟨ha0, hac, hca'⟩
      exact ⟨ha0, hac, le_trans hca' hab⟩

/-- 3-cell coarsening upper bound: if `P` contains cell `[a, c]`, then
    `fPart P u ≤ fCell 0 a u + fCell a c u + fCell c b u`. -/
theorem fPart_le_three_cells {b : ℝ} {k : ℕ} (P : Partition b k) {a c : ℝ}
    (h : hasCell P a c) (u : ℝ) :
    fPart P u ≤ fCell 0 a u + fCell a c u + fCell c b u := by
  induction P with
  | @single b _ _ =>
    rcases h with ⟨rfl, rfl⟩
    simp only [fPart, fCell_self]; linarith
  | @snoc a' b _ P hab _ ih =>
    rcases h with ⟨rfl, rfl⟩ | hP
    · simp only [fPart, fCell_self]
      linarith [fPart_le_fCell_zero P u]
    · simp only [fPart]
      have h1 := ih hP
      have hca' : c ≤ a' := (hasCell_bounds P hP).2.2
      linarith [fCell_split_le (c := c) (y := a') (d := b) (u := u) hca' hab]

/-- Lower bound on `fPart P u` retaining the excess of cell `[a, c]`. -/
theorem fPart_ge_cell_excess {b : ℝ} {k : ℕ} (P : Partition b k) {a c : ℝ}
    (h : hasCell P a c) {u : ℝ} (hu0 : 0 ≤ u) :
    min b u + (fCell a c u - (min c u - min a u)) ≤ fPart P u := by
  induction P with
  | @single b _ _ =>
    rcases h with ⟨rfl, rfl⟩
    simp only [fPart]
    rw [min_eq_left hu0]
    linarith
  | @snoc a' b _ P hab _ ih =>
    rcases h with ⟨rfl, rfl⟩ | hP
    · simp only [fPart]
      linarith [fPart_ge_min P hu0]
    · simp only [fPart]
      have h1 := ih hP
      have h2 := fCell_ge_min_sub (a := a') (b := b) (u := u) hab
      linarith

/-- **CELL-LEVEL PENALTY TRIGGER (`fPart_sub_id_ge_1_14`):**
    If `Q` has any cell `[a, b]` with `b ≥ 3/5` and `b - 2a ≥ 1/7`, then
    `1 / 14 ≤ fPart Q u - u` for all `u ∈ [0, 1 / 5]`. -/
theorem fPart_sub_id_ge_1_14 {l : ℕ} (Q : Partition 1 l) {a b : ℝ}
    (hcell : hasCell Q a b) (hb_lo : 3 / 5 ≤ b) (hgap : 1 / 7 ≤ b - 2 * a)
    {u : ℝ} (hu0 : 0 ≤ u) (hu15 : u ≤ 1 / 5) :
    1 / 14 ≤ fPart Q u - u := by
  have hex := fPart_ge_cell_excess Q hcell hu0
  have hmin1 : min (1 : ℝ) u = u := min_eq_right (by linarith)
  have hminb : min b u = u := min_eq_right (by linarith)
  have hfcell : fCell a b u = (u - (2 * a - b)) / 2 := by
    unfold fCell
    rw [hminb, max_eq_right (by linarith : 0 ≤ u - (2 * a - b))]
  rw [hmin1, hminb, hfcell] at hex
  by_cases hua : u ≤ a
  · rw [min_eq_right hua] at hex
    linarith
  · rw [min_eq_left (le_of_not_ge hua)] at hex
    linarith

/-- Splitting `mUPart P` at a cell `[a, c]`. -/
theorem mUPart_le_of_hasCell {b : ℝ} {k : ℕ} (P : Partition b k) {a c : ℝ}
    (h : hasCell P a c) :
    mUPart P ≤ zenoU b - zenoU c + zenoU a + mUCell a c := by
  induction P with
  | @single b hb0 hb1 =>
    rcases h with ⟨rfl, rfl⟩
    have heq : mUPart (Partition.single hb0 hb1) = mUCell 0 _ := rfl
    rw [heq]
    unfold zenoU
    linarith
  | @snoc a' b _ P hab hb1 ih =>
    have hsplit : mUPart (P.snoc hab hb1) = mUPart P + mUCell a' b := by
      unfold mUPart mUCell
      simp only [hPart, add_mul]
      rw [integral_add (hPart_mul_integrable P 0 1 continuous_id')
                       (hCell_mul_integrable a' b 0 1 continuous_id'), mul_add]
    rw [hsplit]
    rcases h with ⟨rfl, rfl⟩ | hP
    · linarith [mUPart_le_zenoU P]
    · linarith [ih hP, mUCell_le_zenoU_sub P.nonneg hab hb1]

/-- Splitting `mUPen14Part P` at a cell `[a, c]`. -/
theorem mUPen14Part_le_of_hasCell {b : ℝ} {k : ℕ} (P : Partition b k) {a c : ℝ}
    (h : hasCell P a c) :
    mUPen14Part P ≤ zeno21 b - zeno21 c + zeno21 a + mUPen14Cell a c := by
  induction P with
  | @single b _ _ =>
    rcases h with ⟨rfl, rfl⟩
    simp only [mUPen14Part]
    unfold zeno21
    linarith
  | @snoc a' b _ P hab hb1 ih =>
    simp only [mUPen14Part]
    rcases h with ⟨rfl, rfl⟩ | hP
    · linarith [mUPen14Part_le_zeno21 P]
    · linarith [ih hP, mUPen14Cell_le_zeno21_sub P.nonneg hab hb1]

theorem mUCell_of_two_mul_le {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (h2ab : 2 * a ≤ b) :
    mUCell a b = b ^ 3 / 24 := by
  rw [mUCell_eq ha0 hab hb1, max_eq_right (by linarith : 2 * a - b ≤ 0)]
  ring

theorem mUPen14Cell_of_two_mul_le {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (h2ab : 2 * a ≤ b) :
    mUPen14Cell a b = b ^ 3 / 24 := by
  unfold mUPen14Cell
  rw [mUCell_of_two_mul_le ha0 hab hb1 h2ab,
      max_eq_right (by linarith : 2 * a - b ≤ 0),
      min_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 5)]
  ring

theorem mUPart_le_of_cell_two_mul_le {k : ℕ} (P : Partition 1 k) {a b : ℝ}
    (h : hasCell P a b) (h2ab : 2 * a ≤ b) :
    mUPart P ≤ 1 / 24 + (7 / 144 : ℝ) * a ^ 3 + (1 / 144 : ℝ) * (1 - b ^ 3) := by
  rcases hasCell_bounds P h with ⟨ha0, hab, hb1⟩
  have h1 := mUPart_le_of_hasCell P h
  rw [mUCell_of_two_mul_le ha0 hab hb1 h2ab] at h1
  unfold zenoU at h1
  linarith

theorem mUPen14Part_le_of_cell_two_mul_le {k : ℕ} (P : Partition 1 k) {a b : ℝ}
    (h : hasCell P a b) (h2ab : 2 * a ≤ b) :
    mUPen14Part P ≤ 1 / 24 + (1 / 21 : ℝ) * a ^ 3 + (1 / 168 : ℝ) * (1 - b ^ 3) := by
  rcases hasCell_bounds P h with ⟨ha0, hab, hb1⟩
  have h1 := mUPen14Part_le_of_hasCell P h
  rw [mUPen14Cell_of_two_mul_le ha0 hab hb1 h2ab] at h1
  unfold zeno21 at h1
  linarith

theorem sCell_mul_ite_integrable (a b r l s : ℝ) :
    IntervalIntegrable (fun u => sCell a b u * (if u ≤ r then (1 : ℝ) else 0)) volume l s := by
  unfold sCell
  have heq : (fun u : ℝ => (if u ≤ 2 * a - b then 2 * (b - a) else 0) *
      (if u ≤ r then (1 : ℝ) else 0)) =
      Set.indicator (Set.Iic (min (2 * a - b) r)) (fun _ => 2 * (b - a)) := by
    ext u
    simp only [Set.indicator, Set.mem_Iic, le_min_iff]
    split_ifs <;> simp_all
  rw [heq]
  have hi : IntervalIntegrable (fun _ : ℝ => 2 * (b - a)) volume l s :=
    continuous_const.intervalIntegrable l s
  exact ⟨hi.1.indicator measurableSet_Iic, hi.2.indicator measurableSet_Iic⟩

/-- Connecting `mUPen14Part P` to the slack integral `∫ sPart P u * l u`. -/
theorem mUPart_sub_sPart_le_mUPen14Part {b : ℝ} {k : ℕ} (P : Partition b k)
    {l : ℝ → ℝ} (hlc : Continuous l)
    (hl0 : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ l u)
    (hl14 : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 5), (1 / 14 : ℝ) ≤ l u) :
    mUPart P - (1 / 4 : ℝ) * ∫ u in (0 : ℝ)..1, sPart P u * l u ≤ mUPen14Part P := by
  have hcell : ∀ {c d : ℝ}, c ≤ d →
      mUCell c d - (1 / 4 : ℝ) * ∫ u in (0 : ℝ)..1, sCell c d u * l u ≤ mUPen14Cell c d := by
    intro c d hcd
    unfold mUPen14Cell
    have hpt : ∀ u ∈ Set.Icc (0 : ℝ) 1,
        (1 / 14 : ℝ) * (sCell c d u * (if u ≤ 1 / 5 then (1 : ℝ) else 0)) ≤
        sCell c d u * l u := by
      intro u ⟨hu0, hu1⟩
      have hs0 : 0 ≤ sCell c d u := sCell_nonneg hcd u
      by_cases hu15 : u ≤ 1 / 5
      · rw [ite_eq_left hu15, mul_one]
        have := hl14 u ⟨hu0, hu15⟩
        nlinarith
      · rw [ite_eq_right hu15, mul_zero, mul_zero]
        exact mul_nonneg hs0 (hl0 u ⟨hu0, hu1⟩)
    have hmono := integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
      ((sCell_mul_ite_integrable c d (1 / 5) 0 1).const_mul (1 / 14 : ℝ))
      (sCell_mul_integrable c d 0 1 hlc) hpt
    rw [intervalIntegral.integral_const_mul,
        integral_sCell_const_eq (by norm_num : (0 : ℝ) ≤ 1 / 5) (by norm_num : (1 / 5 : ℝ) ≤ 1)]
      at hmono
    linarith
  induction P with
  | @single b hb0 _ =>
    exact hcell hb0
  | @snoc a b _ P hab hb1 ih =>
    have hm : mUPart (P.snoc hab hb1) = mUPart P + mUCell a b := by
      unfold mUPart mUCell
      simp only [hPart, add_mul]
      rw [integral_add (hPart_mul_integrable P 0 1 continuous_id')
                       (hCell_mul_integrable a b 0 1 continuous_id'), mul_add]
    have hs : ∫ u in (0 : ℝ)..1, sPart (P.snoc hab hb1) u * l u =
        (∫ u in (0 : ℝ)..1, sPart P u * l u) + ∫ u in (0 : ℝ)..1, sCell a b u * l u := by
      simp only [sPart, add_mul]
      exact integral_add (sPart_mul_integrable P 0 1 hlc) (sCell_mul_integrable a b 0 1 hlc)
    simp only [mUPen14Part]
    rw [hm, hs]
    linarith [hcell hab]

theorem integral_sPart_fPart_sub_id_nonneg {k l : ℕ} (P : Partition 1 k) (Q : Partition 1 l) :
    0 ≤ ∫ u in (0 : ℝ)..1, sPart P u * (fPart Q u - u) := by
  have hpt : ∀ u ∈ Set.Icc (0 : ℝ) 1, (0 : ℝ) ≤ sPart P u * (fPart Q u - u) := by
    intro u ⟨hu0, hu1⟩
    exact mul_nonneg (sPart_nonneg P u) (sub_nonneg.mpr (fPart_ge_id Q hu0 hu1))
  have hi : IntervalIntegrable (fun u => sPart P u * (fPart Q u - u)) volume 0 1 :=
    sPart_mul_integrable P 0 1 (Q.fPart_continuous.sub continuous_id')
  have hmono := integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    (continuous_const.intervalIntegrable 0 1) hi hpt
  rwa [intervalIntegral.integral_zero] at hmono

/-- **MASTER BILINEAR DECOUPLING THEOREM:**
    For ANY continuous nonnegative deficit lower bounds `gP ≤ dPart P` and `gQ ≤ dPart Q`
    on `[0, 1]`,
      `welfareKL P Q ≤ 1/12 + (mUPart P - (1/4) ∫ sPart P * (fPart Q - id))`
                     `+ (mUPart Q - (1/4) ∫ sPart Q * (fPart P - id)) - ∫ gP * gQ`. -/
theorem welfareKL_le_master {k l : ℕ} (P : Partition 1 k) (Q : Partition 1 l)
    {gP gQ : ℝ → ℝ} (hgPc : Continuous gP) (hgQc : Continuous gQ)
    (hgQ0 : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ gQ u)
    (hgP : ∀ u ∈ Set.Icc (0 : ℝ) 1, gP u ≤ dPart P u)
    (hgQ : ∀ u ∈ Set.Icc (0 : ℝ) 1, gQ u ≤ dPart Q u) :
    welfareKL P Q ≤
      1 / 12 +
      (mUPart P - (1 / 4 : ℝ) * ∫ u in (0 : ℝ)..1, sPart P u * (fPart Q u - u)) +
      (mUPart Q - (1 / 4 : ℝ) * ∫ u in (0 : ℝ)..1, sPart Q u * (fPart P u - u)) -
      ∫ u in (0 : ℝ)..1, gP u * gQ u := by
  have hpt : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      (1 / 4 : ℝ) * (hPart P u * fPart Q u + hPart Q u * fPart P u) ≤
      (1 / 4 : ℝ) * (hPart P u * u - sPart P u * (fPart Q u - u)) +
      (1 / 4 : ℝ) * (hPart Q u * u - sPart Q u * (fPart P u - u)) +
      (1 - u) ^ 2 / 4 - gP u * gQ u := by
    intro u hu
    rcases hu with ⟨hu0, hu1⟩
    have hfP_lo : u ≤ fPart P u := fPart_ge_id P hu0 hu1
    have hfQ_lo : u ≤ fPart Q u := fPart_ge_id Q hu0 hu1
    have hPA : hPart P u * fPart Q u ≤
        hPart P u * u + (2 * (1 - fPart P u) - sPart P u) * (fPart Q u - u) := by
      have h1 : hPart P u * (fPart Q u - u) ≤
          (2 * (1 - fPart P u) - sPart P u) * (fPart Q u - u) :=
        mul_le_mul_of_nonneg_right (hPart_le_two_sub_sub_sPart P u) (sub_nonneg.mpr hfQ_lo)
      linarith
    have hPB : hPart Q u * fPart P u ≤
        hPart Q u * u + (2 * (1 - fPart Q u) - sPart Q u) * (fPart P u - u) := by
      have h1 : hPart Q u * (fPart P u - u) ≤
          (2 * (1 - fPart Q u) - sPart Q u) * (fPart P u - u) :=
        mul_le_mul_of_nonneg_right (hPart_le_two_sub_sub_sPart Q u) (sub_nonneg.mpr hfP_lo)
      linarith
    have hfact :
        (1 - u) ^ 2 / 4 -
          ((1 - fPart P u) * (fPart Q u - u) + (1 - fPart Q u) * (fPart P u - u)) / 2 =
        dPart P u * dPart Q u := by
      unfold dPart; ring
    have hprod : gP u * gQ u ≤ dPart P u * dPart Q u :=
      mul_le_mul (hgP u ⟨hu0, hu1⟩) (hgQ u ⟨hu0, hu1⟩) (hgQ0 u ⟨hu0, hu1⟩)
        (dPart_nonneg P hu0 hu1)
    linarith
  have hi_lhs : IntervalIntegrable
      (fun u => (1 / 4 : ℝ) * (hPart P u * fPart Q u + hPart Q u * fPart P u)) volume 0 1 :=
    ((hPart_mul_integrable P 0 1 Q.fPart_continuous).add
     (hPart_mul_integrable Q 0 1 P.fPart_continuous)).const_mul _
  have hi_sP : IntervalIntegrable (fun u => sPart P u * (fPart Q u - u)) volume 0 1 :=
    sPart_mul_integrable P 0 1 (g := fun u => fPart Q u - u) (Q.fPart_continuous.sub continuous_id')
  have hi_sQ : IntervalIntegrable (fun u => sPart Q u * (fPart P u - u)) volume 0 1 :=
    sPart_mul_integrable Q 0 1 (g := fun u => fPart P u - u) (P.fPart_continuous.sub continuous_id')
  have hi_p : IntervalIntegrable
      (fun u => (1 / 4 : ℝ) * (hPart P u * u - sPart P u * (fPart Q u - u))) volume 0 1 :=
    ((hPart_mul_integrable P 0 1 (g := fun u => u) continuous_id').sub hi_sP).const_mul _
  have hi_q : IntervalIntegrable
      (fun u => (1 / 4 : ℝ) * (hPart Q u * u - sPart Q u * (fPart P u - u))) volume 0 1 :=
    ((hPart_mul_integrable Q 0 1 (g := fun u => u) continuous_id').sub hi_sQ).const_mul _
  have hi_sq : IntervalIntegrable (fun u : ℝ => (1 - u) ^ 2 / 4) volume 0 1 :=
    (by fun_prop : Continuous (fun u : ℝ => (1 - u) ^ 2 / 4)).intervalIntegrable 0 1
  have hi_g : IntervalIntegrable (fun u : ℝ => gP u * gQ u) volume 0 1 :=
    (hgPc.mul hgQc).intervalIntegrable 0 1
  have hmono := integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hi_lhs
    (((hi_p.add hi_q).add hi_sq).sub hi_g) hpt
  have hlhs_eq : ∫ u in (0 : ℝ)..1,
      (1 / 4 : ℝ) * (hPart P u * fPart Q u + hPart Q u * fPart P u) = welfareKL P Q := by
    rw [intervalIntegral.integral_const_mul,
        integral_add (hPart_mul_integrable P 0 1 Q.fPart_continuous)
                     (hPart_mul_integrable Q 0 1 P.fPart_continuous),
        mul_add]
    unfold welfareKL welfareB
    rw [welfareA_eq_integral_hPart_fPart P Q, welfareA_eq_integral_hPart_fPart Q P]
  have hp_eq : ∫ u in (0 : ℝ)..1,
      (1 / 4 : ℝ) * (hPart P u * u - sPart P u * (fPart Q u - u)) =
      mUPart P - (1 / 4 : ℝ) * ∫ u in (0 : ℝ)..1, sPart P u * (fPart Q u - u) := by
    rw [intervalIntegral.integral_const_mul,
        integral_sub (hPart_mul_integrable P 0 1 (g := fun u => u) continuous_id') hi_sP]
    unfold mUPart; ring
  have hq_eq : ∫ u in (0 : ℝ)..1,
      (1 / 4 : ℝ) * (hPart Q u * u - sPart Q u * (fPart P u - u)) =
      mUPart Q - (1 / 4 : ℝ) * ∫ u in (0 : ℝ)..1, sPart Q u * (fPart P u - u) := by
    rw [intervalIntegral.integral_const_mul,
        integral_sub (hPart_mul_integrable Q 0 1 (g := fun u => u) continuous_id') hi_sQ]
    unfold mUPart; ring
  rw [hlhs_eq, integral_sub ((hi_p.add hi_q).add hi_sq) hi_g,
      integral_add (hi_p.add hi_q) hi_sq, integral_add hi_p hi_q,
      hp_eq, hq_eq, integral_one_sub_sq_div_four] at hmono
  linarith

/-! ## 7. Shape Functions, Pointwise Deficit Bounds, Integrals & Chebyshev -/

/-- Rank-1 shape function `phi u`: `1/2` on `[0, 1/5]`, linear to `0` on `[1/5, 3/5]`, else `0`. -/
noncomputable def phi (u : ℝ) : ℝ :=
  max 0 (min (1 / 2 : ℝ) ((5 / 4 : ℝ) * (3 / 5 - u)))

/-- Uniform B2' deficit lower bound `gB2 u = max 0 (3/7 - u) / 2`. -/
noncomputable def gB2 (u : ℝ) : ℝ :=
  max 0 (3 / 7 - u) / 2

/-- Triangular deficit term `tri a u = max 0 (a - u) / 2`. -/
noncomputable def tri (a u : ℝ) : ℝ :=
  max 0 (a - u) / 2

/-- Separable lower bound `dLower a b u = tri a u + (1 - b) * phi u`. -/
noncomputable def dLower (a b u : ℝ) : ℝ :=
  tri a u + (1 - b) * phi u

theorem phi_continuous : Continuous phi := by unfold phi; fun_prop
theorem gB2_continuous : Continuous gB2 := by unfold gB2; fun_prop
theorem tri_continuous (a : ℝ) : Continuous (tri a) := by unfold tri; fun_prop
theorem dLower_continuous (a b : ℝ) : Continuous (dLower a b) := by
  unfold dLower; exact (tri_continuous a).add (continuous_const.mul phi_continuous)

theorem phi_nonneg (u : ℝ) : 0 ≤ phi u := le_max_left _ _
theorem gB2_nonneg (u : ℝ) : 0 ≤ gB2 u := div_nonneg (le_max_left _ _) (by norm_num)
theorem tri_nonneg (a u : ℝ) : 0 ≤ tri a u := div_nonneg (le_max_left _ _) (by norm_num)
theorem dLower_nonneg {b : ℝ} (hb1 : b ≤ 1) (a u : ℝ) : 0 ≤ dLower a b u :=
  add_nonneg (tri_nonneg a u) (mul_nonneg (by linarith) (phi_nonneg u))

theorem phi_antitone {u v : ℝ} (huv : u ≤ v) : phi v ≤ phi u := by
  unfold phi
  exact max_le_max_left 0 (min_le_min_left _ (by linarith))

theorem tri_antitone (a : ℝ) {u v : ℝ} (huv : u ≤ v) : tri a v ≤ tri a u := by
  unfold tri
  exact div_le_div_of_nonneg_right (max_le_max_left 0 (by linarith)) (by norm_num)

theorem dLower_antitone {b : ℝ} (hb1 : b ≤ 1) (a : ℝ) {u v : ℝ} (huv : u ≤ v) :
    dLower a b v ≤ dLower a b u :=
  add_le_add (tri_antitone a huv) (mul_le_mul_of_nonneg_left (phi_antitone huv) (by linarith))

/-- Pointwise bound `(1 - b) * phi u ≤ gDef b u` for all `3/5 ≤ b ≤ 1` and `u ∈ [0, 1]`. -/
theorem mul_phi_le_gDef {b u : ℝ} (hb_lo : 3 / 5 ≤ b) (hb_hi : b ≤ 1) :
    (1 - b) * phi u ≤ gDef b u := by
  unfold phi gDef
  by_cases h1 : u ≤ 1 / 5
  · rw [min_eq_left (by linarith : (1 / 2 : ℝ) ≤ (5 / 4) * (3 / 5 - u)),
        max_eq_right (by norm_num : (0 : ℝ) ≤ 1 / 2),
        max_eq_right (by linarith : 0 ≤ b - u),
        min_eq_left (by linarith : 1 - b ≤ b - u)]
    linarith
  · by_cases h2 : u ≤ 3 / 5
    · rw [min_eq_right (by linarith : (5 / 4 : ℝ) * (3 / 5 - u) ≤ 1 / 2),
          max_eq_right (by linarith : 0 ≤ (5 / 4 : ℝ) * (3 / 5 - u)),
          max_eq_right (by linarith : 0 ≤ b - u)]
      have hle1 : (1 - b) * ((5 / 4 : ℝ) * (3 / 5 - u)) ≤ (1 - b) / 2 := by
        have hfac : (5 / 4 : ℝ) * (3 / 5 - u) ≤ 1 / 2 := by linarith
        nlinarith
      have hle2 : (1 - b) * ((5 / 4 : ℝ) * (3 / 5 - u)) ≤ (b - u) / 2 := by
        have h52 : (1 - b) * (5 / 2 : ℝ) ≤ 1 := by linarith
        have h35 : 0 ≤ 3 / 5 - u := by linarith
        nlinarith
      by_cases hm : 1 - b ≤ b - u
      · rw [min_eq_left hm]; exact hle1
      · rw [min_eq_right (le_of_not_ge hm)]; exact hle2
    · rw [max_eq_left (le_trans (min_le_right _ _) (by linarith))]
      rw [mul_zero]
      exact div_nonneg (le_min (by linarith) (le_max_left _ _)) (by norm_num)

/-- Exact 3-cell deficit lower bound when `2 * a ≤ b`:
    `tri a u + gDef b u ≤ dPart P u` for all `u ∈ [0, 1]`. -/
theorem dPart_ge_tri_add_gDef {k : ℕ} (P : Partition 1 k) {a b : ℝ}
    (h : hasCell P a b) (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) (h2ab : 2 * a ≤ b)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    tri a u + gDef b u ≤ dPart P u := by
  have h3 := fPart_le_three_cells P h u
  unfold dPart tri gDef
  unfold fCell at h3
  have hf0 : max 0 (min a u - (2 * 0 - a)) / 2 = (min a u + a) / 2 := by
    rw [max_eq_right (by linarith [le_min ha0 hu0] : 0 ≤ min a u - (2 * 0 - a))]; ring
  have hfab : max 0 (min b u - (2 * a - b)) / 2 = (min b u - (2 * a - b)) / 2 := by
    rw [max_eq_right (by linarith [le_min (le_trans ha0 hab) hu0] : 0 ≤ min b u - (2 * a - b))]
  have hf1 : max 0 (min 1 u - (2 * b - 1)) / 2 = max 0 (u - (2 * b - 1)) / 2 := by
    rw [min_eq_right hu1]
  rw [hf0, hfab, hf1] at h3
  have htri : max 0 (a - u) = a - min a u := by
    by_cases hua : u ≤ a
    · rw [min_eq_right hua, max_eq_right (by linarith)]
    · rw [min_eq_left (le_of_not_ge hua), max_eq_left (by linarith)]; ring
  have hg : min (1 - b) (max 0 (b - u)) = 1 + u - min b u - b - max 0 (u - (2 * b - 1)) := by
    by_cases h2b : u ≤ 2 * b - 1
    · rw [min_eq_right (by linarith : u ≤ b), max_eq_left (by linarith : u - (2 * b - 1) ≤ 0),
          max_eq_right (by linarith : 0 ≤ b - u), min_eq_left (by linarith : 1 - b ≤ b - u)]
      ring
    · by_cases hub : u ≤ b
      · rw [min_eq_right hub, max_eq_right (by linarith : 0 ≤ u - (2 * b - 1)),
            max_eq_right (by linarith : 0 ≤ b - u), min_eq_right (by linarith : b - u ≤ 1 - b)]
        ring
      · rw [min_eq_left (le_of_not_ge hub), max_eq_right (by linarith : 0 ≤ u - (2 * b - 1)),
            max_eq_left (by linarith : b - u ≤ 0), min_eq_right (by linarith : 0 ≤ 1 - b)]
        ring
  rw [htri, hg]
  linarith

/-- Separable lower bound `dLower a b u ≤ dPart P u` when `2 * a ≤ b` and `3/5 ≤ b ≤ 1`. -/
theorem dPart_ge_dLower {k : ℕ} (P : Partition 1 k) {a b : ℝ}
    (h : hasCell P a b) (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2) (hb_lo : 3 / 5 ≤ b) (hb1 : b ≤ 1)
    (h2ab : 2 * a ≤ b) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    dLower a b u ≤ dPart P u := by
  unfold dLower
  have h1 := dPart_ge_tri_add_gDef P h ha0 (by linarith) hb1 h2ab hu0 hu1
  have h2 := mul_phi_le_gDef (u := u) hb_lo hb1
  linarith

/-- Uniform B2' lower bound `gB2 u ≤ dPart P u` when `b - 2a < 1/7` and `2a ≤ b`. -/
theorem dPart_ge_gB2_of_B2' {k : ℕ} (P : Partition 1 k) {a b : ℝ}
    (h : hasCell P a b) (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2) (hb_lo : 3 / 5 ≤ b) (hb1 : b ≤ 1)
    (hgap : b - 2 * a < 1 / 7) (h2ab : 2 * a ≤ b) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    gB2 u ≤ dPart P u := by
  have h1 := dPart_ge_tri_add_gDef P h ha0 (by linarith) hb1 h2ab hu0 hu1
  have h2 : gB2 u ≤ tri a u + gDef b u := by
    unfold gB2 tri gDef
    by_cases hu37 : u ≤ 3 / 7
    · rw [max_eq_right (by linarith : 0 ≤ 3 / 7 - u),
          max_eq_right (by linarith : 0 ≤ b - u)]
      by_cases hm : 1 - b ≤ b - u
      · rw [min_eq_left hm]
        by_cases hua : u ≤ a
        · rw [max_eq_right (by linarith : 0 ≤ a - u)]
          linarith
        · rw [max_eq_left (by linarith : a - u ≤ 0)]
          linarith
      · rw [min_eq_right (le_of_not_ge hm)]
        linarith [le_max_left (0 : ℝ) (a - u)]
    · rw [max_eq_left (by linarith : 3 / 7 - u ≤ 0)]
      have ht : 0 ≤ max 0 (a - u) / 2 := div_nonneg (le_max_left _ _) (by norm_num)
      have hg : 0 ≤ min (1 - b) (max 0 (b - u)) / 2 :=
        div_nonneg (le_min (by linarith) (le_max_left _ _)) (by norm_num)
      linarith
  exact le_trans h2 h1

/-- Key unification lemma: any cell `[a, b]` with `a ≤ 1/2, b ≥ 3/5, 2a ≥ b` satisfies
    `gLo u ≤ dPart P u` on `[0, 1]` (merging the `2a > b` part of `B2` into Class `A`!). -/
theorem dPart_ge_gLo_of_ge_half {k : ℕ} (P : Partition 1 k) {a b : ℝ}
    (h : hasCell P a b) (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2) (hb_lo : 3 / 5 ≤ b)
    (h2ab : b ≤ 2 * a) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    gLo u ≤ dPart P u := by
  unfold gLo
  split_ifs with hu12
  · have hstep : min (1 / 5 : ℝ) ((1 / 2 - u) / 2) ≤ (1 / 2 - u) / 2 := min_le_right _ _
    have h3 := fPart_le_three_cells P h u
    unfold dPart
    unfold fCell at h3
    have hf0 : max 0 (min a u - (2 * 0 - a)) / 2 = (min a u + a) / 2 := by
      rw [max_eq_right (by linarith [le_min ha0 hu0] : 0 ≤ min a u - (2 * 0 - a))]; ring
    have hmb : min b u = u := min_eq_right (by linarith)
    have hm1 : min 1 u = u := min_eq_right hu1
    rw [hf0, hmb, hm1] at h3
    suffices hsuff : (1 / 2 - u) / 2 ≤ (1 + u) / 2 -
        ((min a u + a) / 2 + max 0 (u - (2 * a - b)) / 2 + max 0 (u - (2 * b - 1)) / 2) by
      linarith
    by_cases hua : u ≤ a
    · rw [min_eq_right hua]
      by_cases hfab : u ≤ 2 * a - b
      · rw [max_eq_left (by linarith : u - (2 * a - b) ≤ 0)]
        by_cases hf1 : u ≤ 2 * b - 1
        · rw [max_eq_left (by linarith : u - (2 * b - 1) ≤ 0)]; linarith
        · rw [max_eq_right (by linarith : 0 ≤ u - (2 * b - 1))]; linarith
      · rw [max_eq_right (by linarith : 0 ≤ u - (2 * a - b))]
        by_cases hf1 : u ≤ 2 * b - 1
        · rw [max_eq_left (by linarith : u - (2 * b - 1) ≤ 0)]; linarith
        · rw [max_eq_right (by linarith : 0 ≤ u - (2 * b - 1))]; linarith
    · rw [min_eq_left (le_of_not_ge hua)]
      rw [max_eq_right (by linarith : 0 ≤ u - (2 * a - b))]
      by_cases hf1 : u ≤ 2 * b - 1
      · rw [max_eq_left (by linarith : u - (2 * b - 1) ≤ 0)]; linarith
      · rw [max_eq_right (by linarith : 0 ≤ u - (2 * b - 1))]; linarith
  · exact dPart_nonneg P hu0 hu1

/-! ### Exact Integrals of `gB2`, `phi`, `tri`, `gLo` -/

theorem integral_gB2_sq :
    ∫ u in (0 : ℝ)..1, gB2 u ^ 2 = 9 / 1372 := by
  have hint : ∀ l r, IntervalIntegrable (fun u => gB2 u ^ 2) volume l r :=
    fun l r => (gB2_continuous.pow 2).intervalIntegrable l r
  rw [← integral_add_adjacent_intervals (hint 0 (3 / 7)) (hint (3 / 7) 1)]
  have h1 : ∫ u in (0 : ℝ)..(3 / 7), gB2 u ^ 2 = 9 / 1372 := by
    have heq : ∫ u in (0 : ℝ)..(3 / 7), gB2 u ^ 2 =
        ∫ u in (0 : ℝ)..(3 / 7), ((9 / 196 : ℝ) + (-3 / 14) * u + (1 / 4) * u ^ 2) := by
      refine integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3 / 7)] at hu
      unfold gB2
      rw [max_eq_right (by linarith [hu.2])]; ring
    rw [heq, integral_quad]; norm_num
  have h2 : ∫ u in (3 / 7 : ℝ)..1, gB2 u ^ 2 = 0 := by
    rw [intervalIntegral.integral_of_le (by norm_num : (3 / 7 : ℝ) ≤ 1)]
    refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
    unfold gB2
    rw [max_eq_left (by linarith [hu.1])]; ring
  rw [h1, h2, add_zero]

theorem integral_phi_mul_gLo :
    ∫ u in (0 : ℝ)..1, phi u * gLo u = 87 / 3200 := by
  have hint : ∀ l r, IntervalIntegrable (fun u => phi u * gLo u) volume l r :=
    fun l r => (phi_continuous.mul gLo_continuous).intervalIntegrable l r
  rw [← integral_add_adjacent_intervals (hint 0 (1 / 10)) (hint (1 / 10) 1)]
  rw [← integral_add_adjacent_intervals (hint (1 / 10) (1 / 5)) (hint (1 / 5) 1)]
  rw [← integral_add_adjacent_intervals (hint (1 / 5) (1 / 2)) (hint (1 / 2) 1)]
  have h1 : ∫ u in (0 : ℝ)..(1 / 10), phi u * gLo u = 1 / 100 := by
    have heq : ∫ u in (0 : ℝ)..(1 / 10), phi u * gLo u =
        ∫ u in (0 : ℝ)..(1 / 10), ((1 / 10 : ℝ) + 0 * u + 0 * u ^ 2) := by
      refine integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 10)] at hu
      unfold phi gLo
      rw [min_eq_left (by linarith [hu.2]), max_eq_right (by norm_num),
          ite_eq_left (by linarith [hu.2]), min_eq_left (by linarith [hu.2])]; ring
    rw [heq, integral_quad]; norm_num
  have h2 : ∫ u in (1 / 10 : ℝ)..(1 / 5), phi u * gLo u = 7 / 800 := by
    have heq : ∫ u in (1 / 10 : ℝ)..(1 / 5), phi u * gLo u =
        ∫ u in (1 / 10 : ℝ)..(1 / 5), ((1 / 8 : ℝ) + (-1 / 4) * u + 0 * u ^ 2) := by
      refine integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le (by norm_num : (1 / 10 : ℝ) ≤ 1 / 5)] at hu
      unfold phi gLo
      rw [min_eq_left (by linarith [hu.2]), max_eq_right (by norm_num),
          ite_eq_left (by linarith [hu.2]), min_eq_right (by linarith [hu.1])]; ring
    rw [heq, integral_quad]; norm_num
  have h3 : ∫ u in (1 / 5 : ℝ)..(1 / 2), phi u * gLo u = 27 / 3200 := by
    have heq : ∫ u in (1 / 5 : ℝ)..(1 / 2), phi u * gLo u =
        ∫ u in (1 / 5 : ℝ)..(1 / 2), ((3 / 16 : ℝ) + (-11 / 16) * u + (5 / 8) * u ^ 2) := by
      refine integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le (by norm_num : (1 / 5 : ℝ) ≤ 1 / 2)] at hu
      unfold phi gLo
      rw [min_eq_right (by linarith [hu.1]), max_eq_right (by linarith [hu.2]),
          ite_eq_left hu.2, min_eq_right (by linarith [hu.1])]; ring
    rw [heq, integral_quad]; norm_num
  have h4 : ∫ u in (1 / 2 : ℝ)..1, phi u * gLo u = 0 := by
    rw [intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
    refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
    unfold gLo
    rw [ite_eq_right (not_le_of_gt hu.1), mul_zero]
  rw [h1, h2, h3, h4]; norm_num

theorem integral_phi_mul_gB2 :
    ∫ u in (0 : ℝ)..1, phi u * gB2 u = 4469 / 205800 := by
  have hint : ∀ l r, IntervalIntegrable (fun u => phi u * gB2 u) volume l r :=
    fun l r => (phi_continuous.mul gB2_continuous).intervalIntegrable l r
  rw [← integral_add_adjacent_intervals (hint 0 (1 / 5)) (hint (1 / 5) 1)]
  rw [← integral_add_adjacent_intervals (hint (1 / 5) (3 / 7)) (hint (3 / 7) 1)]
  have h1 : ∫ u in (0 : ℝ)..(1 / 5), phi u * gB2 u = 23 / 1400 := by
    have heq : ∫ u in (0 : ℝ)..(1 / 5), phi u * gB2 u =
        ∫ u in (0 : ℝ)..(1 / 5), ((3 / 28 : ℝ) + (-1 / 4) * u + 0 * u ^ 2) := by
      refine integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 5)] at hu
      unfold phi gB2
      rw [min_eq_left (by linarith [hu.2]), max_eq_right (by norm_num),
          max_eq_right (by linarith [hu.2])]; ring
    rw [heq, integral_quad]; norm_num
  have h2 : ∫ u in (1 / 5 : ℝ)..(3 / 7), phi u * gB2 u = 1088 / 205800 := by
    have heq : ∫ u in (1 / 5 : ℝ)..(3 / 7), phi u * gB2 u =
        ∫ u in (1 / 5 : ℝ)..(3 / 7), ((9 / 56 : ℝ) + (-9 / 14) * u + (5 / 8) * u ^ 2) := by
      refine integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le (by norm_num : (1 / 5 : ℝ) ≤ 3 / 7)] at hu
      unfold phi gB2
      rw [min_eq_right (by linarith [hu.1]), max_eq_right (by linarith [hu.2]),
          max_eq_right (by linarith [hu.2])]; ring
    rw [heq, integral_quad]; norm_num
  have h3 : ∫ u in (3 / 7 : ℝ)..1, phi u * gB2 u = 0 := by
    rw [intervalIntegral.integral_of_le (by norm_num : (3 / 7 : ℝ) ≤ 1)]
    refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
    unfold gB2
    rw [max_eq_left (by linarith [hu.1])]; ring
  rw [h1, h2, h3]; norm_num

theorem integral_phi_half :
    ∫ u in (0 : ℝ)..(1 / 2), phi u = 31 / 160 := by
  have hint : ∀ l r, IntervalIntegrable phi volume l r :=
    fun l r => phi_continuous.intervalIntegrable l r
  rw [← integral_add_adjacent_intervals (hint 0 (1 / 5)) (hint (1 / 5) (1 / 2))]
  have h1 : ∫ u in (0 : ℝ)..(1 / 5), phi u = 1 / 10 := by
    have heq : ∫ u in (0 : ℝ)..(1 / 5), phi u =
        ∫ u in (0 : ℝ)..(1 / 5), ((1 / 2 : ℝ) + 0 * u + 0 * u ^ 2) := by
      refine integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 5)] at hu
      unfold phi
      rw [min_eq_left (by linarith [hu.2]), max_eq_right (by norm_num)]; ring
    rw [heq, integral_quad]; norm_num
  have h2 : ∫ u in (1 / 5 : ℝ)..(1 / 2), phi u = 3 / 32 := by
    have heq : ∫ u in (1 / 5 : ℝ)..(1 / 2), phi u =
        ∫ u in (1 / 5 : ℝ)..(1 / 2), ((3 / 4 : ℝ) + (-5 / 4) * u + 0 * u ^ 2) := by
      refine integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le (by norm_num : (1 / 5 : ℝ) ≤ 1 / 2)] at hu
      unfold phi
      rw [min_eq_right (by linarith [hu.1]), max_eq_right (by linarith [hu.2])]; ring
    rw [heq, integral_quad]; norm_num
  rw [h1, h2]; norm_num

theorem integral_tri_half {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2) :
    ∫ u in (0 : ℝ)..(1 / 2), tri a u = a ^ 2 / 4 := by
  have hint : ∀ l r, IntervalIntegrable (tri a) volume l r :=
    fun l r => (tri_continuous a).intervalIntegrable l r
  rw [← integral_add_adjacent_intervals (hint 0 a) (hint a (1 / 2))]
  have h1 : ∫ u in (0 : ℝ)..a, tri a u = a ^ 2 / 4 := by
    have heq : ∫ u in (0 : ℝ)..a, tri a u =
        ∫ u in (0 : ℝ)..a, ((a / 2 : ℝ) + (-1 / 2) * u + 0 * u ^ 2) := by
      refine integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le ha0] at hu
      unfold tri
      rw [max_eq_right (by linarith [hu.2])]; ring
    rw [heq, integral_quad]; ring
  have h2 : ∫ u in a..(1 / 2 : ℝ), tri a u = 0 := by
    rw [intervalIntegral.integral_of_le ha1]
    refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
    unfold tri
    rw [max_eq_left (by linarith [hu.1])]; ring
  rw [h1, h2, add_zero]

theorem integral_tri_mul_gLo_lo {a : ℝ} (ha0 : 0 ≤ a) (ha10 : a ≤ 1 / 10) :
    ∫ u in (0 : ℝ)..1, tri a u * gLo u = a ^ 2 / 20 := by
  have hint : ∀ l r, IntervalIntegrable (fun u => tri a u * gLo u) volume l r :=
    fun l r => ((tri_continuous a).mul gLo_continuous).intervalIntegrable l r
  rw [← integral_add_adjacent_intervals (hint 0 a) (hint a 1)]
  have h1 : ∫ u in (0 : ℝ)..a, tri a u * gLo u = a ^ 2 / 20 := by
    have heq : ∫ u in (0 : ℝ)..a, tri a u * gLo u =
        ∫ u in (0 : ℝ)..a, ((a / 10 : ℝ) + (-1 / 10) * u + 0 * u ^ 2) := by
      refine integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le ha0] at hu
      unfold tri gLo
      rw [max_eq_right (by linarith [hu.2]), ite_eq_left (by linarith [hu.2]),
          min_eq_left (by linarith [hu.2])]; ring
    rw [heq, integral_quad]; ring
  have h2 : ∫ u in a..1, tri a u * gLo u = 0 := by
    rw [intervalIntegral.integral_of_le (by linarith : a ≤ 1)]
    refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
    unfold tri
    rw [max_eq_left (by linarith [hu.1])]; ring
  rw [h1, h2, add_zero]

theorem integral_tri_mul_gLo_hi {a : ℝ} (ha10 : 1 / 10 ≤ a) (ha12 : a ≤ 1 / 2) :
    ∫ u in (0 : ℝ)..1, tri a u * gLo u =
      1 / 24000 - a / 800 + a ^ 2 / 16 - a ^ 3 / 24 := by
  have hint : ∀ l r, IntervalIntegrable (fun u => tri a u * gLo u) volume l r :=
    fun l r => ((tri_continuous a).mul gLo_continuous).intervalIntegrable l r
  rw [← integral_add_adjacent_intervals (hint 0 (1 / 10)) (hint (1 / 10) 1)]
  rw [← integral_add_adjacent_intervals (hint (1 / 10) a) (hint a 1)]
  have h1 : ∫ u in (0 : ℝ)..(1 / 10), tri a u * gLo u = a / 100 - 1 / 2000 := by
    have heq : ∫ u in (0 : ℝ)..(1 / 10), tri a u * gLo u =
        ∫ u in (0 : ℝ)..(1 / 10), ((a / 10 : ℝ) + (-1 / 10) * u + 0 * u ^ 2) := by
      refine integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 10)] at hu
      unfold tri gLo
      rw [max_eq_right (by linarith [hu.2]), ite_eq_left (by linarith [hu.2]),
          min_eq_left (by linarith [hu.2])]; ring
    rw [heq, integral_quad]; ring
  have h2 : ∫ u in (1 / 10 : ℝ)..a, tri a u * gLo u =
      (a - 1 / 10) ^ 2 / 20 - (a - 1 / 10) ^ 3 / 24 := by
    have heq : ∫ u in (1 / 10 : ℝ)..a, tri a u * gLo u =
        ∫ u in (1 / 10 : ℝ)..a, ((a / 8 : ℝ) + (-(a / 4 + 1 / 8)) * u + (1 / 4) * u ^ 2) := by
      refine integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le ha10] at hu
      unfold tri gLo
      rw [max_eq_right (by linarith [hu.2]), ite_eq_left (by linarith [hu.2]),
          min_eq_right (by linarith [hu.1])]; ring
    rw [heq, integral_quad]; ring
  have h3 : ∫ u in a..1, tri a u * gLo u = 0 := by
    rw [intervalIntegral.integral_of_le (by linarith : a ≤ 1)]
    refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
    unfold tri
    rw [max_eq_left (by linarith [hu.1])]; ring
  rw [h1, h2, h3]; ring

theorem integral_tri_mul_gB2_lo {a : ℝ} (ha0 : 0 ≤ a) (ha37 : a ≤ 3 / 7) :
    ∫ u in (0 : ℝ)..1, tri a u * gB2 u = (3 / 56 : ℝ) * a ^ 2 - a ^ 3 / 24 := by
  have hint : ∀ l r, IntervalIntegrable (fun u => tri a u * gB2 u) volume l r :=
    fun l r => ((tri_continuous a).mul gB2_continuous).intervalIntegrable l r
  rw [← integral_add_adjacent_intervals (hint 0 a) (hint a 1)]
  have h1 : ∫ u in (0 : ℝ)..a, tri a u * gB2 u = (3 / 56 : ℝ) * a ^ 2 - a ^ 3 / 24 := by
    have heq : ∫ u in (0 : ℝ)..a, tri a u * gB2 u =
        ∫ u in (0 : ℝ)..a, (((3 / 28 : ℝ) * a) + (-(a / 4 + 3 / 28)) * u + (1 / 4) * u ^ 2) := by
      refine integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le ha0] at hu
      unfold tri gB2
      rw [max_eq_right (by linarith [hu.2]), max_eq_right (by linarith [hu.2])]; ring
    rw [heq, integral_quad]; ring
  have h2 : ∫ u in a..1, tri a u * gB2 u = 0 := by
    rw [intervalIntegral.integral_of_le (by linarith : a ≤ 1)]
    refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
    unfold tri
    rw [max_eq_left (by linarith [hu.1])]; ring
  rw [h1, h2, add_zero]

theorem integral_tri_mul_gB2_hi {a : ℝ} (ha37 : 3 / 7 ≤ a) :
    ∫ u in (0 : ℝ)..1, tri a u * gB2 u = (9 / 392 : ℝ) * (a - 3 / 7) + 9 / 1372 := by
  have hint : ∀ l r, IntervalIntegrable (fun u => tri a u * gB2 u) volume l r :=
    fun l r => ((tri_continuous a).mul gB2_continuous).intervalIntegrable l r
  rw [← integral_add_adjacent_intervals (hint 0 (3 / 7)) (hint (3 / 7) 1)]
  have h1 : ∫ u in (0 : ℝ)..(3 / 7), tri a u * gB2 u = (9 / 392 : ℝ) * (a - 3 / 7) + 9 / 1372 := by
    have heq : ∫ u in (0 : ℝ)..(3 / 7), tri a u * gB2 u =
        ∫ u in (0 : ℝ)..(3 / 7), (((3 / 28 : ℝ) * a) + (-(a / 4 + 3 / 28)) * u + (1 / 4) * u ^ 2) := by
      refine integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3 / 7)] at hu
      unfold tri gB2
      rw [max_eq_right (by linarith [hu.2]), max_eq_right (by linarith [hu.2])]; ring
    rw [heq, integral_quad]; ring
  have h2 : ∫ u in (3 / 7 : ℝ)..1, tri a u * gB2 u = 0 := by
    rw [intervalIntegral.integral_of_le (by norm_num : (3 / 7 : ℝ) ≤ 1)]
    refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
    unfold gB2
    rw [max_eq_left (by linarith [hu.1])]; ring
  rw [h1, h2, add_zero]

/-- **CHEBYSHEV'S INTEGRAL INEQUALITY FOR ANTITONE FUNCTIONS** (1D proof, zero Fubini):
    If `f, g` are continuous and antitone on `[0, L]`, then
      `(∫ u in 0..L, f u) * (∫ u in 0..L, g u) ≤ L * ∫ u in 0..L, f u * g u`. -/
theorem chebyshev_antitone_integral {L : ℝ} (hL : 0 ≤ L) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hf_anti : ∀ u ∈ Set.Icc (0 : ℝ) L, ∀ v ∈ Set.Icc (0 : ℝ) L, u ≤ v → f v ≤ f u)
    (hg_anti : ∀ u ∈ Set.Icc (0 : ℝ) L, ∀ v ∈ Set.Icc (0 : ℝ) L, u ≤ v → g v ≤ g u) :
    (∫ u in (0 : ℝ)..L, f u) * (∫ u in (0 : ℝ)..L, g u) ≤
      L * ∫ u in (0 : ℝ)..L, f u * g u := by
  set If : ℝ := ∫ u in (0 : ℝ)..L, f u
  set Ig : ℝ := ∫ u in (0 : ℝ)..L, g u
  set Ifg : ℝ := ∫ u in (0 : ℝ)..L, f u * g u
  have hinner : ∀ u ∈ Set.Icc (0 : ℝ) L,
      0 ≤ L * (f u * g u) - f u * Ig - If * g u + Ifg := by
    intro u hu
    have hpt : ∀ v ∈ Set.Icc (0 : ℝ) L,
        (0 : ℝ) ≤ f u * g u - f u * g v - f v * g u + f v * g v := by
      intro v hv
      have hfac : f u * g u - f u * g v - f v * g u + f v * g v =
          (f u - f v) * (g u - g v) := by ring
      rw [hfac]
      rcases le_total u v with huv | hvu
      · exact mul_nonneg (sub_nonneg.mpr (hf_anti u hu v hv huv))
                         (sub_nonneg.mpr (hg_anti u hu v hv huv))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hf_anti v hv u hu hvu))
                                             (sub_nonpos.mpr (hg_anti v hv u hu hvu))
    have hi1 : IntervalIntegrable (fun _ : ℝ => f u * g u) volume 0 L :=
      continuous_const.intervalIntegrable 0 L
    have hi2 : IntervalIntegrable (fun v : ℝ => f u * g v) volume 0 L :=
      (continuous_const.mul hg).intervalIntegrable 0 L
    have hi3 : IntervalIntegrable (fun v : ℝ => f v * g u) volume 0 L :=
      (hf.mul continuous_const).intervalIntegrable 0 L
    have hi4 : IntervalIntegrable (fun v : ℝ => f v * g v) volume 0 L :=
      (hf.mul hg).intervalIntegrable 0 L
    have hmono := integral_mono_on hL (continuous_const.intervalIntegrable 0 L)
      (((hi1.sub hi2).sub hi3).add hi4) hpt
    rw [intervalIntegral.integral_zero, integral_add ((hi1.sub hi2).sub hi3) hi4,
        integral_sub (hi1.sub hi2) hi3, integral_sub hi1 hi2,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const] at hmono
    exact hmono
  have hj1 : IntervalIntegrable (fun u : ℝ => L * (f u * g u)) volume 0 L :=
    (continuous_const.mul (hf.mul hg)).intervalIntegrable 0 L
  have hj2 : IntervalIntegrable (fun u : ℝ => f u * Ig) volume 0 L :=
    (hf.mul continuous_const).intervalIntegrable 0 L
  have hj3 : IntervalIntegrable (fun u : ℝ => If * g u) volume 0 L :=
    (continuous_const.mul hg).intervalIntegrable 0 L
  have hj4 : IntervalIntegrable (fun _ : ℝ => Ifg) volume 0 L :=
    continuous_const.intervalIntegrable 0 L
  have houter := integral_mono_on hL (continuous_const.intervalIntegrable 0 L)
    (((hj1.sub hj2).sub hj3).add hj4) hinner
  rw [intervalIntegral.integral_zero, integral_add ((hj1.sub hj2).sub hj3) hj4,
      integral_sub (hj1.sub hj2) hj3, integral_sub hj1 hj2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
      smul_eq_mul, sub_zero] at houter
  linarith

/-! ## 8. Strictly Positive 1-Variable Bernstein Polynomial Certificates -/

/-- Certificate 1 (AB1): `(7/144)*a^3 ≤ ∫ tri a * gLo` for all `a ∈ [0, 1/2]`. -/
theorem poly_AB1_a {a : ℝ} (ha0 : 0 ≤ a) (ha12 : a ≤ 1 / 2) :
    (7 / 144 : ℝ) * a ^ 3 ≤ ∫ u in (0 : ℝ)..1, tri a u * gLo u := by
  by_cases ha10 : a ≤ 1 / 10
  · rw [integral_tri_mul_gLo_lo ha0 ha10]
    have : 0 ≤ a ^ 2 * (1 / 20 - (7 / 144 : ℝ) * a) :=
      mul_nonneg (sq_nonneg a) (by linarith)
    linarith
  · push Not at ha10
    rw [integral_tri_mul_gLo_hi (le_of_lt ha10) ha12]
    let u : ℝ := a - 1 / 10
    let v : ℝ := 1 / 2 - a
    have hu : 0 ≤ u := by dsimp only [u]; linarith
    have hv : 0 ≤ v := by dsimp only [v]; linarith
    have hbern :
        (1 / 24000 - a / 800 + a ^ 2 / 16 - a ^ 3 / 24) - (7 / 144 : ℝ) * a ^ 3 =
        (65 / 9216 : ℝ) * v ^ 3 + (229 / 3072 : ℝ) * v ^ 2 * u +
        (665 / 3072 : ℝ) * v * u ^ 2 + (541 / 9216 : ℝ) * u ^ 3 := by
      dsimp only [u, v]; ring
    have hnn : 0 ≤ (65 / 9216 : ℝ) * v ^ 3 + (229 / 3072 : ℝ) * v ^ 2 * u +
        (665 / 3072 : ℝ) * v * u ^ 2 + (541 / 9216 : ℝ) * u ^ 3 := by positivity
    linarith

/-- Certificate 2 (AB2'): `(7/144)*a^3 + 1/1008 ≤ ∫ tri a * gLo` for all `a ∈ [8/35, 1/2]`. -/
theorem poly_AB2_a {a : ℝ} (ha_lo : 8 / 35 ≤ a) (ha_hi : a ≤ 1 / 2) :
    (7 / 144 : ℝ) * a ^ 3 + 1 / 1008 ≤ ∫ u in (0 : ℝ)..1, tri a u * gLo u := by
  rw [integral_tri_mul_gLo_hi (by linarith : 1 / 10 ≤ a) ha_hi]
  let u : ℝ := a - 8 / 35
  let v : ℝ := 1 / 2 - a
  have hu : 0 ≤ u := by dsimp only [u]; linarith
  have hv : 0 ≤ v := by dsimp only [v]; linarith
  have hbern :
      (1 / 24000 - a / 800 + a ^ 2 / 16 - a ^ 3 / 24) - ((7 / 144 : ℝ) * a ^ 3 + 1 / 1008) =
      (23489 / 493848 : ℝ) * v ^ 3 + (2205 / 6859 : ℝ) * v ^ 2 * u +
      (10339 / 20577 : ℝ) * v * u ^ 2 + (45521 / 329232 : ℝ) * u ^ 3 := by
    dsimp only [u, v]; ring
  have hnn : 0 ≤ (23489 / 493848 : ℝ) * v ^ 3 + (2205 / 6859 : ℝ) * v ^ 2 * u +
      (10339 / 20577 : ℝ) * v * u ^ 2 + (45521 / 329232 : ℝ) * u ^ 3 := by positivity
  linarith

/-- Certificate 3 (B1B2'): `(7/144)*a^3 ≤ ∫ tri a * gB2` for all `a ∈ [0, 3/7]`. -/
theorem poly_B1B2_a {a : ℝ} (ha0 : 0 ≤ a) (ha37 : a ≤ 3 / 7) :
    (7 / 144 : ℝ) * a ^ 3 ≤ ∫ u in (0 : ℝ)..1, tri a u * gB2 u := by
  rw [integral_tri_mul_gB2_lo ha0 ha37]
  have : 0 ≤ a ^ 2 * (3 / 56 - (13 / 144 : ℝ) * a) :=
    mul_nonneg (sq_nonneg a) (by linarith)
  linarith

/-- Certificate 4 (B2'B2'): `(7/144)*a^3 + 5/16464 ≤ ∫ tri a * gB2` for all `a ∈ [8/35, 1/2]`. -/
theorem poly_B2B2_a {a : ℝ} (ha_lo : 8 / 35 ≤ a) (ha_hi : a ≤ 1 / 2) :
    (7 / 144 : ℝ) * a ^ 3 + 5 / 16464 ≤ ∫ u in (0 : ℝ)..1, tri a u * gB2 u := by
  by_cases ha37 : a ≤ 3 / 7
  · rw [integral_tri_mul_gB2_lo (by linarith : 0 ≤ a) ha37]
    let u : ℝ := a - 8 / 35
    let v : ℝ := 3 / 7 - a
    have hu : 0 ≤ u := by dsimp only [u]; linarith
    have hv : 0 ≤ v := by dsimp only [v]; linarith
    have hbern :
        ((3 / 56 : ℝ) * a ^ 2 - a ^ 3 / 24) - ((7 / 144 : ℝ) * a ^ 3 + 5 / 16464) =
        (8749 / 49392 : ℝ) * v ^ 3 + (4335 / 5488 : ℝ) * v ^ 2 * u +
        (5525 / 5488 : ℝ) * v * u ^ 2 + (625 / 2058 : ℝ) * u ^ 3 := by
      dsimp only [u, v]; ring
    have hnn : 0 ≤ (8749 / 49392 : ℝ) * v ^ 3 + (4335 / 5488 : ℝ) * v ^ 2 * u +
        (5525 / 5488 : ℝ) * v * u ^ 2 + (625 / 2058 : ℝ) * u ^ 3 := by positivity
    linarith
  · push Not at ha37
    rw [integral_tri_mul_gB2_hi (le_of_lt ha37)]
    let u : ℝ := a - 3 / 7
    let v : ℝ := 1 / 2 - a
    have hu : 0 ≤ u := by dsimp only [u]; linarith
    have hv : 0 ≤ v := by dsimp only [v]; linarith
    have hbern :
        ((9 / 392 : ℝ) * (a - 3 / 7) + 9 / 1372) - ((7 / 144 : ℝ) * a ^ 3 + 5 / 16464) =
        (20 / 3 : ℝ) * v ^ 3 + (77 / 4 : ℝ) * v ^ 2 * u +
        (141 / 8 : ℝ) * v * u ^ 2 + (719 / 144 : ℝ) * u ^ 3 := by
      dsimp only [u, v]; ring
    have hnn : 0 ≤ (20 / 3 : ℝ) * v ^ 3 + (77 / 4 : ℝ) * v ^ 2 * u +
        (141 / 8 : ℝ) * v * u ^ 2 + (719 / 144 : ℝ) * u ^ 3 := by positivity
    linarith

/-- Certificate 5 (B1B1): `a^3/21 + (1 - b^3)/168 ≤ 11/2000` for `(a, b) ∈ B1`. -/
theorem poly_B1_delta_le {a b : ℝ} (ha0 : 0 ≤ a) (hb_lo : 3 / 5 ≤ b) (hb1 : b ≤ 1)
    (hgap : 1 / 7 ≤ b - 2 * a) :
    (1 / 21 : ℝ) * a ^ 3 + (1 / 168 : ℝ) * (1 - b ^ 3) ≤ 11 / 2000 := by
  let y : ℝ := 1 - b
  have hy0 : 0 ≤ y := by dsimp only [y]; linarith
  have hy25 : y ≤ 2 / 5 := by dsimp only [y]; linarith
  have ha_ub : a ≤ 3 / 7 - y / 2 := by dsimp only [y]; linarith
  have ha3 : a ^ 3 ≤ (3 / 7 - y / 2) ^ 3 := pow_le_pow_left₀ ha0 ha_ub 3
  have hb_eq : 1 - b ^ 3 = y * (3 - 3 * y + y ^ 2) := by dsimp only [y]; ring
  let v : ℝ := 2 / 5 - y
  have hv : 0 ≤ v := by dsimp only [v]; linarith
  have hbern :
      (11 / 2000 : ℝ) - ((1 / 21 : ℝ) * (3 / 7 - y / 2) ^ 3 +
        (1 / 168 : ℝ) * (y * (3 - 3 * y + y ^ 2))) =
      (8411 / 307328 : ℝ) * v ^ 3 + (16133 / 307328 : ℝ) * v ^ 2 * y +
      (8993 / 307328 : ℝ) * v * y ^ 2 + (1271 / 307328 : ℝ) * y ^ 3 := by
    dsimp only [v]; ring
  have hnn : 0 ≤ (8411 / 307328 : ℝ) * v ^ 3 + (16133 / 307328 : ℝ) * v ^ 2 * y +
      (8993 / 307328 : ℝ) * v * y ^ 2 + (1271 / 307328 : ℝ) * y ^ 3 := by positivity
  rw [hb_eq]
  linarith

/-! ## 9. All 6 Case Theorems & 3-Way Classification -/

/-- **CASE AA (generalized):** Whenever `gLo ≤ dPart P` and `gLo ≤ dPart Q` on `[0, 1]`. -/
theorem welfareKL_AA_general {k l : ℕ} (P : Partition 1 k) (Q : Partition 1 l)
    (hP : ∀ u ∈ Set.Icc (0 : ℝ) 1, gLo u ≤ dPart P u)
    (hQ : ∀ u ∈ Set.Icc (0 : ℝ) 1, gLo u ≤ dPart Q u) :
    welfareKL P Q ≤ 29 / 168 := by
  have hm := welfareKL_le_master P Q gLo_continuous gLo_continuous
    (fun u _ => gLo_nonneg u) hP hQ
  have hsq : ∫ u in (0 : ℝ)..1, gLo u * gLo u = 7 / 750 := by
    have : (fun u => gLo u * gLo u) = fun u => gLo u ^ 2 := by ext u; ring
    rw [this]; exact integral_gLo_sq
  have hsP := integral_sPart_fPart_sub_id_nonneg P Q
  have hsQ := integral_sPart_fPart_sub_id_nonneg Q P
  linarith [mUPart_le_seven_over_144 P, mUPart_le_seven_over_144 Q, hsq]

/-- **CASE AB1:** `gLo ≤ dPart P` and `Q` has a B1-cell `[a, b]`. -/
theorem welfareKL_AB1_le_29_168 {k l : ℕ} (P : Partition 1 k) (Q : Partition 1 l)
    (hP : ∀ u ∈ Set.Icc (0 : ℝ) 1, gLo u ≤ dPart P u)
    {a b : ℝ} (hQ : hasCell Q a b) (ha0 : 0 ≤ a) (ha12 : a ≤ 1 / 2)
    (hb_lo : 3 / 5 ≤ b) (hb1 : b ≤ 1) (hgap : 1 / 7 ≤ b - 2 * a) :
    welfareKL P Q ≤ 29 / 168 := by
  have h2ab : 2 * a ≤ b := by linarith
  have hm := welfareKL_le_master P Q gLo_continuous (dLower_continuous a b)
    (fun u _ => dLower_nonneg hb1 a u)
    hP (fun u hu => dPart_ge_dLower Q hQ ha0 ha12 hb_lo hb1 h2ab hu.1 hu.2)
  have hpenP : mUPart P - (1 / 4 : ℝ) * ∫ u in (0 : ℝ)..1, sPart P u * (fPart Q u - u) ≤ 1 / 21 := by
    have h1 := mUPart_sub_sPart_le_mUPen14Part P (Q.fPart_continuous.sub continuous_id')
      (fun u hu => sub_nonneg.mpr (fPart_ge_id Q hu.1 hu.2))
      (fun u hu => fPart_sub_id_ge_1_14 Q hQ hb_lo hgap hu.1 hu.2)
    exact le_trans h1 (mUPen14Part_le_one_over_21 P)
  have hmQ := mUPart_le_of_cell_two_mul_le Q hQ h2ab
  have hsQ := integral_sPart_fPart_sub_id_nonneg Q P
  have hint : ∫ u in (0 : ℝ)..1, gLo u * dLower a b u =
      (∫ u in (0 : ℝ)..1, tri a u * gLo u) + (1 - b) * (87 / 3200 : ℝ) := by
    have heq : (fun u => gLo u * dLower a b u) =
        fun u => tri a u * gLo u + (1 - b) * (phi u * gLo u) := by
      ext u; unfold dLower; ring
    have hi1 : IntervalIntegrable (fun u => tri a u * gLo u) volume 0 1 :=
      ((tri_continuous a).mul gLo_continuous).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun u => (1 - b) * (phi u * gLo u)) volume 0 1 :=
      (continuous_const.mul (phi_continuous.mul gLo_continuous)).intervalIntegrable 0 1
    rw [heq, integral_add hi1 hi2, intervalIntegral.integral_const_mul, integral_phi_mul_gLo]
  have ha_ineq := poly_AB1_a ha0 ha12
  have hb_ineq : (1 / 144 : ℝ) * (1 - b ^ 3) ≤ (1 - b) * (87 / 3200 : ℝ) := by
    have hfac : (1 / 144 : ℝ) * (1 - b ^ 3) = (1 - b) * ((1 + b + b ^ 2) / 144) := by ring
    have hle : (1 + b + b ^ 2) / 144 ≤ 87 / 3200 := by nlinarith
    rw [hfac]
    exact mul_le_mul_of_nonneg_left hle (by linarith)
  linarith

/-- **CASE AB2':** `gLo ≤ dPart P` and `Q` has a B2'-cell `[a, b]`. -/
theorem welfareKL_AB2'_le_29_168 {k l : ℕ} (P : Partition 1 k) (Q : Partition 1 l)
    (hP : ∀ u ∈ Set.Icc (0 : ℝ) 1, gLo u ≤ dPart P u)
    {a b : ℝ} (hQ : hasCell Q a b) (ha0 : 0 ≤ a) (ha12 : a ≤ 1 / 2)
    (hb_lo : 3 / 5 ≤ b) (hb1 : b ≤ 1) (hgap : b - 2 * a < 1 / 7) (h2ab : 2 * a ≤ b) :
    welfareKL P Q ≤ 29 / 168 := by
  have hm := welfareKL_le_master P Q gLo_continuous (dLower_continuous a b)
    (fun u _ => dLower_nonneg hb1 a u)
    hP (fun u hu => dPart_ge_dLower Q hQ ha0 ha12 hb_lo hb1 h2ab hu.1 hu.2)
  have hmP := mUPart_le_seven_over_144 P
  have hmQ := mUPart_le_of_cell_two_mul_le Q hQ h2ab
  have hsP := integral_sPart_fPart_sub_id_nonneg P Q
  have hsQ := integral_sPart_fPart_sub_id_nonneg Q P
  have hint : ∫ u in (0 : ℝ)..1, gLo u * dLower a b u =
      (∫ u in (0 : ℝ)..1, tri a u * gLo u) + (1 - b) * (87 / 3200 : ℝ) := by
    have heq : (fun u => gLo u * dLower a b u) =
        fun u => tri a u * gLo u + (1 - b) * (phi u * gLo u) := by
      ext u; unfold dLower; ring
    have hi1 : IntervalIntegrable (fun u => tri a u * gLo u) volume 0 1 :=
      ((tri_continuous a).mul gLo_continuous).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun u => (1 - b) * (phi u * gLo u)) volume 0 1 :=
      (continuous_const.mul (phi_continuous.mul gLo_continuous)).intervalIntegrable 0 1
    rw [heq, integral_add hi1 hi2, intervalIntegral.integral_const_mul, integral_phi_mul_gLo]
  have ha_lo : 8 / 35 ≤ a := by linarith
  have ha_ineq := poly_AB2_a ha_lo ha12
  have hb_ineq : (1 / 144 : ℝ) * (1 - b ^ 3) ≤ (1 - b) * (87 / 3200 : ℝ) := by
    have hfac : (1 / 144 : ℝ) * (1 - b ^ 3) = (1 - b) * ((1 + b + b ^ 2) / 144) := by ring
    have hle : (1 + b + b ^ 2) / 144 ≤ 87 / 3200 := by nlinarith
    rw [hfac]
    exact mul_le_mul_of_nonneg_left hle (by linarith)
  linarith

/-- **CASE B1B2':** `P` has a B1-cell and `Q` has a B2'-cell. -/
theorem welfareKL_B1B2'_le_29_168 {k l : ℕ} (P : Partition 1 k) (Q : Partition 1 l)
    {a1 b1 : ℝ} (hP : hasCell P a1 b1) (ha10 : 0 ≤ a1) (ha12 : a1 ≤ 1 / 2)
    (hb1_lo : 3 / 5 ≤ b1) (hb1_hi : b1 ≤ 1) (hgap1 : 1 / 7 ≤ b1 - 2 * a1)
    {a2 b2 : ℝ} (hQ : hasCell Q a2 b2) (ha20 : 0 ≤ a2) (ha22 : a2 ≤ 1 / 2)
    (hb2_lo : 3 / 5 ≤ b2) (hb2_hi : b2 ≤ 1) (hgap2 : b2 - 2 * a2 < 1 / 7) (h2ab2 : 2 * a2 ≤ b2) :
    welfareKL P Q ≤ 29 / 168 := by
  have h2ab1 : 2 * a1 ≤ b1 := by linarith
  have hm := welfareKL_le_master P Q (dLower_continuous a1 b1) gB2_continuous
    (fun u _ => gB2_nonneg u)
    (fun u hu => dPart_ge_dLower P hP ha10 ha12 hb1_lo hb1_hi h2ab1 hu.1 hu.2)
    (fun u hu => dPart_ge_gB2_of_B2' Q hQ ha20 ha22 hb2_lo hb2_hi hgap2 h2ab2 hu.1 hu.2)
  have hmP := mUPart_le_of_cell_two_mul_le P hP h2ab1
  have hpenQ : mUPart Q - (1 / 4 : ℝ) * ∫ u in (0 : ℝ)..1, sPart Q u * (fPart P u - u) ≤ 1 / 21 := by
    have h1 := mUPart_sub_sPart_le_mUPen14Part Q (P.fPart_continuous.sub continuous_id')
      (fun u hu => sub_nonneg.mpr (fPart_ge_id P hu.1 hu.2))
      (fun u hu => fPart_sub_id_ge_1_14 P hP hb1_lo hgap1 hu.1 hu.2)
    exact le_trans h1 (mUPen14Part_le_one_over_21 Q)
  have hsP := integral_sPart_fPart_sub_id_nonneg P Q
  have hint : ∫ u in (0 : ℝ)..1, dLower a1 b1 u * gB2 u =
      (∫ u in (0 : ℝ)..1, tri a1 u * gB2 u) + (1 - b1) * (4469 / 205800 : ℝ) := by
    have heq : (fun u => dLower a1 b1 u * gB2 u) =
        fun u => tri a1 u * gB2 u + (1 - b1) * (phi u * gB2 u) := by
      ext u; unfold dLower; ring
    have hi1 : IntervalIntegrable (fun u => tri a1 u * gB2 u) volume 0 1 :=
      ((tri_continuous a1).mul gB2_continuous).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun u => (1 - b1) * (phi u * gB2 u)) volume 0 1 :=
      (continuous_const.mul (phi_continuous.mul gB2_continuous)).intervalIntegrable 0 1
    rw [heq, integral_add hi1 hi2, intervalIntegral.integral_const_mul, integral_phi_mul_gB2]
  have ha1_37 : a1 ≤ 3 / 7 := by linarith
  have ha_ineq := poly_B1B2_a ha10 ha1_37
  have hb_ineq : (1 / 144 : ℝ) * (1 - b1 ^ 3) ≤ (1 - b1) * (4469 / 205800 : ℝ) := by
    have hfac : (1 / 144 : ℝ) * (1 - b1 ^ 3) = (1 - b1) * ((1 + b1 + b1 ^ 2) / 144) := by ring
    have hle : (1 + b1 + b1 ^ 2) / 144 ≤ 4469 / 205800 := by nlinarith
    rw [hfac]
    exact mul_le_mul_of_nonneg_left hle (by linarith)
  linarith

/-- **CASE B2'B2':** Both `P` and `Q` have B2'-cells (decoupled via `(d_P - gB2)(d_Q - gB2) ≥ 0`). -/
theorem welfareKL_B2'B2'_le_29_168 {k l : ℕ} (P : Partition 1 k) (Q : Partition 1 l)
    {a1 b1 : ℝ} (hP : hasCell P a1 b1) (ha10 : 0 ≤ a1) (ha12 : a1 ≤ 1 / 2)
    (hb1_lo : 3 / 5 ≤ b1) (hb1_hi : b1 ≤ 1) (hgap1 : b1 - 2 * a1 < 1 / 7) (h2ab1 : 2 * a1 ≤ b1)
    {a2 b2 : ℝ} (hQ : hasCell Q a2 b2) (ha20 : 0 ≤ a2) (ha22 : a2 ≤ 1 / 2)
    (hb2_lo : 3 / 5 ≤ b2) (hb2_hi : b2 ≤ 1) (hgap2 : b2 - 2 * a2 < 1 / 7) (h2ab2 : 2 * a2 ≤ b2) :
    welfareKL P Q ≤ 29 / 168 := by
  let gP : ℝ → ℝ := fun u => max (dLower a1 b1 u) (gB2 u)
  let gQ : ℝ → ℝ := fun u => max (dLower a2 b2 u) (gB2 u)
  have hgPc : Continuous gP := (dLower_continuous a1 b1).max gB2_continuous
  have hgQc : Continuous gQ := (dLower_continuous a2 b2).max gB2_continuous
  have hm := welfareKL_le_master P Q hgPc hgQc
    (fun u _ => le_trans (gB2_nonneg u) (le_max_right _ _))
    (fun u hu => max_le (dPart_ge_dLower P hP ha10 ha12 hb1_lo hb1_hi h2ab1 hu.1 hu.2)
                        (dPart_ge_gB2_of_B2' P hP ha10 ha12 hb1_lo hb1_hi hgap1 h2ab1 hu.1 hu.2))
    (fun u hu => max_le (dPart_ge_dLower Q hQ ha20 ha22 hb2_lo hb2_hi h2ab2 hu.1 hu.2)
                        (dPart_ge_gB2_of_B2' Q hQ ha20 ha22 hb2_lo hb2_hi hgap2 h2ab2 hu.1 hu.2))
  -- Quadratic decoupling: gP * gQ ≥ dLower(a1,b1)*gB2 + dLower(a2,b2)*gB2 - gB2^2
  have hdec_pt : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      dLower a1 b1 u * gB2 u + dLower a2 b2 u * gB2 u - gB2 u ^ 2 ≤ gP u * gQ u := by
    intro u _
    have h1 : gB2 u ≤ gP u := le_max_right _ _
    have h2 : gB2 u ≤ gQ u := le_max_right _ _
    have h3 : dLower a1 b1 u ≤ gP u := le_max_left _ _
    have h4 : dLower a2 b2 u ≤ gQ u := le_max_left _ _
    have hnn : 0 ≤ (gP u - gB2 u) * (gQ u - gB2 u) := mul_nonneg (by linarith) (by linarith)
    have hg0 : 0 ≤ gB2 u := gB2_nonneg u
    nlinarith
  have hi1 : IntervalIntegrable (fun u => dLower a1 b1 u * gB2 u) volume 0 1 :=
    ((dLower_continuous a1 b1).mul gB2_continuous).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun u => dLower a2 b2 u * gB2 u) volume 0 1 :=
    ((dLower_continuous a2 b2).mul gB2_continuous).intervalIntegrable 0 1
  have hi3 : IntervalIntegrable (fun u => gB2 u ^ 2) volume 0 1 :=
    (gB2_continuous.pow 2).intervalIntegrable 0 1
  have hi4 : IntervalIntegrable (fun u => gP u * gQ u) volume 0 1 :=
    (hgPc.mul hgQc).intervalIntegrable 0 1
  have hdec := integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    ((hi1.add hi2).sub hi3) hi4 hdec_pt
  rw [integral_sub (hi1.add hi2) hi3, integral_add hi1 hi2, integral_gB2_sq] at hdec
  -- One-sided bound helper for each B2' side
  have hside : ∀ {k' : ℕ} (R : Partition 1 k') {a b : ℝ},
      hasCell R a b → 0 ≤ a → a ≤ 1 / 2 → 3 / 5 ≤ b → b ≤ 1 →
      b - 2 * a < 1 / 7 → 2 * a ≤ b →
      mUPart R - ∫ u in (0 : ℝ)..1, dLower a b u * gB2 u ≤ 227 / 5488 := by
    intro k' R a b hR ha0 ha12 hb_lo hb1 hgap h2ab
    have hmR := mUPart_le_of_cell_two_mul_le R hR h2ab
    have hint : ∫ u in (0 : ℝ)..1, dLower a b u * gB2 u =
        (∫ u in (0 : ℝ)..1, tri a u * gB2 u) + (1 - b) * (4469 / 205800 : ℝ) := by
      have heq : (fun u => dLower a b u * gB2 u) =
          fun u => tri a u * gB2 u + (1 - b) * (phi u * gB2 u) := by
        ext u; unfold dLower; ring
      have hia : IntervalIntegrable (fun u => tri a u * gB2 u) volume 0 1 :=
        ((tri_continuous a).mul gB2_continuous).intervalIntegrable 0 1
      have hib : IntervalIntegrable (fun u => (1 - b) * (phi u * gB2 u)) volume 0 1 :=
        (continuous_const.mul (phi_continuous.mul gB2_continuous)).intervalIntegrable 0 1
      rw [heq, integral_add hia hib, intervalIntegral.integral_const_mul, integral_phi_mul_gB2]
    have ha_ineq := poly_B2B2_a (by linarith : 8 / 35 ≤ a) ha12
    have hb_ineq : (1 / 144 : ℝ) * (1 - b ^ 3) ≤ (1 - b) * (4469 / 205800 : ℝ) := by
      have hfac : (1 / 144 : ℝ) * (1 - b ^ 3) = (1 - b) * ((1 + b + b ^ 2) / 144) := by ring
      have hle : (1 + b + b ^ 2) / 144 ≤ 4469 / 205800 := by nlinarith
      rw [hfac]
      exact mul_le_mul_of_nonneg_left hle (by linarith)
    linarith
  have hs1 := hside P hP ha10 ha12 hb1_lo hb1_hi hgap1 h2ab1
  have hs2 := hside Q hQ ha20 ha22 hb2_lo hb2_hi hgap2 h2ab2
  have hsP := integral_sPart_fPart_sub_id_nonneg P Q
  have hsQ := integral_sPart_fPart_sub_id_nonneg Q P
  linarith

/-- **CASE B1B1:** Both `P` and `Q` have B1-cells (decoupled via Chebyshev's integral inequality
    on `[0, 1/2]` with `k = 10`, `k^2 / L = 200`). -/
theorem welfareKL_B1B1_le_29_168 {k l : ℕ} (P : Partition 1 k) (Q : Partition 1 l)
    {a1 b1 : ℝ} (hP : hasCell P a1 b1) (ha10 : 0 ≤ a1) (ha12 : a1 ≤ 1 / 2)
    (hb1_lo : 3 / 5 ≤ b1) (hb1_hi : b1 ≤ 1) (hgap1 : 1 / 7 ≤ b1 - 2 * a1)
    {a2 b2 : ℝ} (hQ : hasCell Q a2 b2) (ha20 : 0 ≤ a2) (ha22 : a2 ≤ 1 / 2)
    (hb2_lo : 3 / 5 ≤ b2) (hb2_hi : b2 ≤ 1) (hgap2 : 1 / 7 ≤ b2 - 2 * a2) :
    welfareKL P Q ≤ 29 / 168 := by
  have h2ab1 : 2 * a1 ≤ b1 := by linarith
  have h2ab2 : 2 * a2 ≤ b2 := by linarith
  have hm := welfareKL_le_master P Q (dLower_continuous a1 b1) (dLower_continuous a2 b2)
    (fun u _ => dLower_nonneg hb2_hi a2 u)
    (fun u hu => dPart_ge_dLower P hP ha10 ha12 hb1_lo hb1_hi h2ab1 hu.1 hu.2)
    (fun u hu => dPart_ge_dLower Q hQ ha20 ha22 hb2_lo hb2_hi h2ab2 hu.1 hu.2)
  have hpenP : mUPart P - (1 / 4 : ℝ) * ∫ u in (0 : ℝ)..1, sPart P u * (fPart Q u - u) ≤
      1 / 24 + ((1 / 21 : ℝ) * a1 ^ 3 + (1 / 168 : ℝ) * (1 - b1 ^ 3)) := by
    have h1 := mUPart_sub_sPart_le_mUPen14Part P (l := fun u => fPart Q u - u)
      (Q.fPart_continuous.sub continuous_id')
      (fun u hu => sub_nonneg.mpr (fPart_ge_id Q hu.1 hu.2))
      (fun u hu => fPart_sub_id_ge_1_14 Q hQ hb2_lo hgap2 hu.1 hu.2)
    linarith [mUPen14Part_le_of_cell_two_mul_le P hP h2ab1]
  have hpenQ : mUPart Q - (1 / 4 : ℝ) * ∫ u in (0 : ℝ)..1, sPart Q u * (fPart P u - u) ≤
      1 / 24 + ((1 / 21 : ℝ) * a2 ^ 3 + (1 / 168 : ℝ) * (1 - b2 ^ 3)) := by
    have h1 := mUPart_sub_sPart_le_mUPen14Part Q (l := fun u => fPart P u - u)
      (P.fPart_continuous.sub continuous_id')
      (fun u hu => sub_nonneg.mpr (fPart_ge_id P hu.1 hu.2))
      (fun u hu => fPart_sub_id_ge_1_14 P hP hb1_lo hgap1 hu.1 hu.2)
    linarith [mUPen14Part_le_of_cell_two_mul_le Q hQ h2ab2]
  -- Drop [1/2, 1] from ∫ dLower1 * dLower2 and apply Chebyshev on [0, 1/2]
  have hprod_ge_half :
      ∫ u in (0 : ℝ)..(1 / 2), dLower a1 b1 u * dLower a2 b2 u ≤
      ∫ u in (0 : ℝ)..1, dLower a1 b1 u * dLower a2 b2 u := by
    have hint : ∀ l r, IntervalIntegrable (fun u => dLower a1 b1 u * dLower a2 b2 u) volume l r :=
      fun l r => ((dLower_continuous a1 b1).mul (dLower_continuous a2 b2)).intervalIntegrable l r
    rw [← integral_add_adjacent_intervals (hint 0 (1 / 2)) (hint (1 / 2) 1)]
    have htail : 0 ≤ ∫ u in (1 / 2 : ℝ)..1, dLower a1 b1 u * dLower a2 b2 u := by
      have hmono := integral_mono_on (by norm_num : (1 / 2 : ℝ) ≤ 1)
        (continuous_const.intervalIntegrable (1 / 2) 1) (hint (1 / 2) 1)
        (fun u _ => mul_nonneg (dLower_nonneg hb1_hi a1 u) (dLower_nonneg hb2_hi a2 u))
      rwa [intervalIntegral.integral_zero] at hmono
    linarith
  have hcheb := chebyshev_antitone_integral (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (dLower_continuous a1 b1) (dLower_continuous a2 b2)
    (fun u _ v _ huv => dLower_antitone hb1_hi a1 huv)
    (fun u _ v _ huv => dLower_antitone hb2_hi a2 huv)
  -- For each side: ∫_0^{1/2} dLower a b ≥ 10 * Delta1(a, b)
  set X : ℝ := (1 / 21 : ℝ) * a1 ^ 3 + (1 / 168 : ℝ) * (1 - b1 ^ 3)
  set Y : ℝ := (1 / 21 : ℝ) * a2 ^ 3 + (1 / 168 : ℝ) * (1 - b2 ^ 3)
  have hX0 : 0 ≤ X := by
    have hb3 : b1 ^ 3 ≤ 1 := pow_le_one₀ (by linarith) hb1_hi
    have ha3 : 0 ≤ a1 ^ 3 := pow_nonneg ha10 3
    dsimp only [X]; linarith
  have hY0 : 0 ≤ Y := by
    have hb3 : b2 ^ 3 ≤ 1 := pow_le_one₀ (by linarith) hb2_hi
    have ha3 : 0 ≤ a2 ^ 3 := pow_nonneg ha20 3
    dsimp only [Y]; linarith
  have hX_ub : X ≤ 11 / 2000 := poly_B1_delta_le ha10 hb1_lo hb1_hi hgap1
  have hY_ub : Y ≤ 11 / 2000 := poly_B1_delta_le ha20 hb2_lo hb2_hi hgap2
  have hJ_ge : ∀ {a b : ℝ}, 0 ≤ a → a ≤ 1 / 2 → 3 / 5 ≤ b → b ≤ 1 →
      10 * ((1 / 21 : ℝ) * a ^ 3 + (1 / 168 : ℝ) * (1 - b ^ 3)) ≤
      ∫ u in (0 : ℝ)..(1 / 2), dLower a b u := by
    intro a b ha0 ha12 hb_lo hb1
    have hint : ∫ u in (0 : ℝ)..(1 / 2), dLower a b u = a ^ 2 / 4 + (1 - b) * (31 / 160 : ℝ) := by
      unfold dLower
      have hia : IntervalIntegrable (fun u => tri a u) volume 0 (1 / 2) :=
        (tri_continuous a).intervalIntegrable 0 (1 / 2)
      have hib : IntervalIntegrable (fun u => (1 - b) * phi u) volume 0 (1 / 2) :=
        (continuous_const.mul phi_continuous).intervalIntegrable 0 (1 / 2)
      rw [integral_add hia hib, intervalIntegral.integral_const_mul,
          integral_tri_half ha0 ha12, integral_phi_half]
    rw [hint]
    have ha_part : 10 * ((1 / 21 : ℝ) * a ^ 3) ≤ a ^ 2 / 4 := by
      have : 0 ≤ a ^ 2 * (1 / 4 - (10 / 21 : ℝ) * a) := mul_nonneg (sq_nonneg a) (by linarith)
      linarith
    have hb_part : 10 * ((1 / 168 : ℝ) * (1 - b ^ 3)) ≤ (1 - b) * (31 / 160 : ℝ) := by
      have hfac : 10 * ((1 / 168 : ℝ) * (1 - b ^ 3)) = (1 - b) * (10 * (1 + b + b ^ 2) / 168) := by
        ring
      have hle : 10 * (1 + b + b ^ 2) / 168 ≤ 31 / 160 := by nlinarith
      rw [hfac]
      exact mul_le_mul_of_nonneg_left hle (by linarith)
    linarith
  have hJ1 : 10 * X ≤ ∫ u in (0 : ℝ)..(1 / 2), dLower a1 b1 u := hJ_ge ha10 ha12 hb1_lo hb1_hi
  have hJ2 : 10 * Y ≤ ∫ u in (0 : ℝ)..(1 / 2), dLower a2 b2 u := hJ_ge ha20 ha22 hb2_lo hb2_hi
  have h200 : 200 * X * Y ≤ ∫ u in (0 : ℝ)..1, dLower a1 b1 u * dLower a2 b2 u := by
    have hmul : (10 * X) * (10 * Y) ≤
        (∫ u in (0 : ℝ)..(1 / 2), dLower a1 b1 u) * (∫ u in (0 : ℝ)..(1 / 2), dLower a2 b2 u) :=
      mul_le_mul hJ1 hJ2 (by linarith) (by linarith)
    linarith
  -- Bilinear corner bound: X + Y - 200*X*Y ≤ 11/2000 < 1/168 for X, Y ∈ [0, 11/2000]
  have hcorner : X + Y - 200 * X * Y ≤ 1 / 168 := by
    have hid : X + Y - 200 * X * Y = 1 / 200 - 200 * (X - 1 / 200) * (Y - 1 / 200) := by ring
    have hprod_ge : -(1 / 400000 : ℝ) ≤ (X - 1 / 200) * (Y - 1 / 200) := by
      by_cases hX : X ≤ 1 / 200
      · by_cases hY : Y ≤ 1 / 200
        · have : 0 ≤ (X - 1 / 200) * (Y - 1 / 200) :=
            mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
          linarith
        · nlinarith
      · by_cases hY : Y ≤ 1 / 200
        · nlinarith
        · have : 0 ≤ (X - 1 / 200) * (Y - 1 / 200) := mul_nonneg (by linarith) (by linarith)
          linarith
    linarith
  linarith

/-- **3-WAY UNIFIED CLASSIFICATION:**
    Every `P : Partition 1 k` falls into one of three classes:
    - `(A)`   `∀ u ∈ [0, 1], gLo u ≤ dPart P u`
    - `(B1)`  cell `[a, b]` with `0 ≤ a ≤ 1/2`, `3/5 ≤ b ≤ 1`, `1/7 ≤ b - 2a`
    - `(B2')` cell `[a, b]` with `0 ≤ a ≤ 1/2`, `3/5 ≤ b ≤ 1`, `b - 2a < 1/7`, `2a ≤ b`. -/
theorem classify3 {k : ℕ} (P : Partition 1 k) :
    (∀ u ∈ Set.Icc (0 : ℝ) 1, gLo u ≤ dPart P u) ∨
    (∃ a b, hasCell P a b ∧ 0 ≤ a ∧ a ≤ 1 / 2 ∧ 3 / 5 ≤ b ∧ b ≤ 1 ∧ 1 / 7 ≤ b - 2 * a) ∨
    (∃ a b, hasCell P a b ∧ 0 ≤ a ∧ a ≤ 1 / 2 ∧ 3 / 5 ≤ b ∧ b ≤ 1 ∧
      b - 2 * a < 1 / 7 ∧ 2 * a ≤ b) := by
  rcases P.classify with ⟨y, hy, hyl, hyh⟩ | ⟨a, b, hab, ha0, ha12, hb_lo, hb1⟩
  · exact Or.inl fun u hu =>
      le_trans (gLo_le_gDef hyl hyh u)
        (dPart_ge_gDef P hy (by linarith) (by linarith) hu.1 hu.2)
  · by_cases hgap : 1 / 7 ≤ b - 2 * a
    · exact Or.inr (Or.inl ⟨a, b, hab, ha0, ha12, hb_lo, hb1, hgap⟩)
    · push Not at hgap
      by_cases h2ab : 2 * a ≤ b
      · exact Or.inr (Or.inr ⟨a, b, hab, ha0, ha12, hb_lo, hb1, hgap, h2ab⟩)
      · push Not at h2ab
        exact Or.inl fun u hu =>
          dPart_ge_gLo_of_ge_half P hab ha0 ha12 hb_lo (le_of_lt h2ab) hu.1 hu.2

/-! ## 10. Main theorem: the bound 29/168 (not a conjecture of the paper) -/

/-- **Sharp bound in the model of Halpern, Kehne and Tucker-Foltz (2022), arXiv:2106.13882v2. The paper does not state it.**
    For ALL `k, l ≥ 1` and ALL finite interval partitions `P : Partition 1 k`,
    `Q : Partition 1 l` of `[0, 1]`, the total ex-ante buyer welfare satisfies
      `welfareKL P Q ≤ 29 / 168`.
    This bound is asymptotically sharp (achieved in the limit by `{[0, 1]}` vs.
    the halving Zeno partition). -/
theorem welfare_le_29_168 {k l : ℕ} (P : Partition 1 k) (Q : Partition 1 l) :
    welfareKL P Q ≤ 29 / 168 := by
  rcases P.classify3 with hPA | ⟨a1, b1, hP1, ha10, ha12, hb1_lo, hb1_hi, hgap1⟩ |
      ⟨a1, b1, hP2, ha10, ha12, hb1_lo, hb1_hi, hgap1, h2ab1⟩
  · rcases Q.classify3 with hQA | ⟨a2, b2, hQ1, ha20, ha22, hb2_lo, hb2_hi, hgap2⟩ |
        ⟨a2, b2, hQ2, ha20, ha22, hb2_lo, hb2_hi, hgap2, h2ab2⟩
    · exact welfareKL_AA_general P Q hPA hQA
    · exact welfareKL_AB1_le_29_168 P Q hPA hQ1 ha20 ha22 hb2_lo hb2_hi hgap2
    · exact welfareKL_AB2'_le_29_168 P Q hPA hQ2 ha20 ha22 hb2_lo hb2_hi hgap2 h2ab2
  · rcases Q.classify3 with hQA | ⟨a2, b2, hQ1, ha20, ha22, hb2_lo, hb2_hi, hgap2⟩ |
        ⟨a2, b2, hQ2, ha20, ha22, hb2_lo, hb2_hi, hgap2, h2ab2⟩
    · rw [welfareKL_symm]
      exact welfareKL_AB1_le_29_168 Q P hQA hP1 ha10 ha12 hb1_lo hb1_hi hgap1
    · exact welfareKL_B1B1_le_29_168 P Q hP1 ha10 ha12 hb1_lo hb1_hi hgap1
        hQ1 ha20 ha22 hb2_lo hb2_hi hgap2
    · exact welfareKL_B1B2'_le_29_168 P Q hP1 ha10 ha12 hb1_lo hb1_hi hgap1
        hQ2 ha20 ha22 hb2_lo hb2_hi hgap2 h2ab2
  · rcases Q.classify3 with hQA | ⟨a2, b2, hQ1, ha20, ha22, hb2_lo, hb2_hi, hgap2⟩ |
        ⟨a2, b2, hQ2, ha20, ha22, hb2_lo, hb2_hi, hgap2, h2ab2⟩
    · rw [welfareKL_symm]
      exact welfareKL_AB2'_le_29_168 Q P hQA hP2 ha10 ha12 hb1_lo hb1_hi hgap1 h2ab1
    · rw [welfareKL_symm]
      exact welfareKL_B1B2'_le_29_168 Q P hQ1 ha20 ha22 hb2_lo hb2_hi hgap2
        hP2 ha10 ha12 hb1_lo hb1_hi hgap1 h2ab1
    · exact welfareKL_B2'B2'_le_29_168 P Q hP2 ha10 ha12 hb1_lo hb1_hi hgap1 h2ab1
        hQ2 ha20 ha22 hb2_lo hb2_hi hgap2 h2ab2

end Partition

/-- Top-level alias. -/
theorem welfare_le_29_168 {k l : ℕ} (P : Partition 1 k) (Q : Partition 1 l) :
    Partition.welfareKL P Q ≤ 29 / 168 :=
  Partition.welfare_le_29_168 P Q

end DisclosureExact29
