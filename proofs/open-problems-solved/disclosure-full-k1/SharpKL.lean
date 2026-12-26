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
# Sharp Unconditional `k × l` Bound (`533 / 2646 < 3 / 14`) and Symmetric-Partition Theorems
(Halpern, Kehne, Tucker-Foltz 2022, `arXiv:2106.13882v2`, Conjecture 3.2)

Main results proved with zero `sorry`:
1. **Exact `(h, F)` Integral Representation** for arbitrary finite interval partitions `P_A, P_B`
   of `[0, 1]`:
     `welfareA P Q = (1 / 4) * ∫ u in 0..1, hPart P u * fPart Q u`.
2. **Three Universal Pointwise Bounds** for any `P : Partition 1 k` and `u ∈ [0, 1]`:
   - `hPart_le_two_sub`: `hPart P u ≤ 2 * (1 - fPart P u)`.
   - `fPart_ge_id`: `u ≤ fPart P u`.
   - `fPart_le_half_add`: `fPart P u ≤ (1 + u) / 2` (via `fCell_split_le`).
3. **Strictly Tighter Unconditional `k × l` Upper Bound (`welfareKL_le_533_over_2646`):**
   Combining the `(h, F)` representation at `λ = 1 / 2` with the single-buyer bound
   `U_A(P_A, {[0, 1]}) ≤ 3 / 28`, for ALL `k, l ≥ 1` and ALL finite interval partitions `P, Q`
   of `[0, 1]`:
     `welfareKL P Q ≤ 533 / 2646` (`≈ 0.201436 < 3 / 14 ≈ 0.214286`).
   This closes `17 / 1323 ÷ (1 / 24) = 30.84%` of the gap between `3 / 14` and `29 / 168`.
4. **Exact Symmetric-Partition Theorems:**
   - `sym_u22_eq_of_le_half`: for ALL `0 ≤ x ≤ 1 / 2`, `U(P_2(x), P_2(x)) = 1 / 6`.
   - `sym_u22_eq_of_ge_half`: for ALL `1 / 2 ≤ x ≤ 1`,
       `U(P_2(x), P_2(x)) = 1 / 6 - x * (2 * x - 1) * (1 - x) / 2`.
   - `sym_u22_le_one_sixth`: for ALL `0 ≤ x ≤ 1`, `U(P_2(x), P_2(x)) ≤ 1 / 6`.
   - `sym_u33_halving_eq` / `sym_u33_halving_le`: for ALL `0 ≤ x ≤ y / 2`, `y ≤ 1 / 2`,
       `U(P_3(x, y), P_3(x, y)) = 1 / 6 - x ^ 2 * (3 * y - x) / 12 ≤ 1 / 6`.
-/

open intervalIntegral MeasureTheory

namespace DisclosureSharpKL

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
  have hint : IntervalIntegrable (fun x => (b - x) * (x + e)) volume l r := by
    apply Continuous.intervalIntegrable; fun_prop
  exact integral_eq_sub_of_hasDerivAt hderiv hint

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

/-- Single-buyer asymptotic Zeno telescoping potential `B_A(t) = t^2 / 12 + t^3 / 42`. -/
noncomputable def zenoA (t : ℝ) : ℝ := t ^ 2 / 12 + t ^ 3 / 42

private theorem wA_integrable (b c d l r : ℝ) :
    IntervalIntegrable (wA_integrand b c d) volume l r := by
  apply Continuous.intervalIntegrable
  unfold wA_integrand
  fun_prop

/-! ## 2. Universal Single-Buyer Envelope & Coarsening Monotonicity -/

theorem wA_integrand_split_le {b c y d x : ℝ}
    (hcy : c ≤ y) (hyd : y ≤ d) (hxb : x ≤ b) :
    wA_integrand b c y x + wA_integrand b y d x ≤ wA_integrand b c d x := by
  unfold wA_integrand
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hxb)
  set p := min y (x + (y - b) / 2)
  set q := min d (x + (d - b) / 2)
  have hpy : p ≤ y := min_le_left _ _
  have hpq : p ≤ q := min_le_min hyd (by linarith)
  by_cases hqy : q ≤ y
  · have h2 : max 0 (q - y) = 0 := max_eq_left (by linarith)
    rw [h2, add_zero]
    exact max_le_max_left 0 (by linarith)
  · push Not at hqy
    have h2 : max 0 (q - y) = q - y := max_eq_right (by linarith)
    have h3 : max 0 (q - c) = q - c := max_eq_right (by linarith)
    have h1 : max 0 (p - c) ≤ y - c := max_le (by linarith) (by linarith)
    rw [h2, h3]
    linarith

theorem wA_split_le {a b c y d : ℝ}
    (hab : a ≤ b) (hb0 : 0 ≤ b) (hcy : c ≤ y) (hyd : y ≤ d) :
    wA a b c y + wA a b y d ≤ wA a b c d := by
  unfold wA
  have hle : max a (b / 2) ≤ b := max_le hab (by linarith)
  rw [← integral_add (wA_integrable b c y _ _) (wA_integrable b y d _ _)]
  exact integral_mono_on hle
    ((wA_integrable b c y _ _).add (wA_integrable b y d _ _))
    (wA_integrable b c d _ _)
    (fun x hx => wA_integrand_split_le hcy hyd hx.2)

private theorem wA_integrand_zero_one_eq {b x : ℝ} (hb1 : b ≤ 1)
    (hx_lo : b / 2 ≤ x) (hx_hi : x ≤ b) :
    wA_integrand b 0 1 x = (b - x) * (x + (1 - b) / 2) := by
  unfold wA_integrand
  rw [min_eq_right (by linarith : x + (1 - b) / 2 ≤ 1), sub_zero,
      max_eq_right (by linarith : 0 ≤ x + (1 - b) / 2)]

theorem wA_zero_one_halving_eq {a b : ℝ} (hab : a ≤ b / 2) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    wA a b 0 1 = b ^ 2 / 16 + b ^ 3 / 48 := by
  unfold wA
  rw [max_eq_right hab]
  have hc : Set.EqOn (wA_integrand b 0 1) (fun x => (b - x) * (x + (1 - b) / 2))
      (Set.uIcc (b / 2) b) := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith : b / 2 ≤ b)] at hx
    exact wA_integrand_zero_one_eq hb1 hx.1 hx.2
  rw [integral_congr hc, integral_lin_mul]
  ring

theorem wA_zero_one_tail_eq {a b : ℝ} (ha_lo : b / 2 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    wA a b 0 1 =
      (-(b ^ 3) / 3 + (b - (1 - b) / 2) * b ^ 2 / 2 + b * ((1 - b) / 2) * b) -
      (-(a ^ 3) / 3 + (b - (1 - b) / 2) * a ^ 2 / 2 + b * ((1 - b) / 2) * a) := by
  unfold wA
  rw [max_eq_left ha_lo]
  have hc : Set.EqOn (wA_integrand b 0 1) (fun x => (b - x) * (x + (1 - b) / 2))
      (Set.uIcc a b) := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    exact wA_integrand_zero_one_eq hb1 (le_trans ha_lo hx.1) hx.2
  rw [integral_congr hc, integral_lin_mul]

theorem wA_le_zenoA_sub {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    wA a b 0 1 ≤ zenoA b - zenoA a := by
  have hb0 : 0 ≤ b := le_trans ha0 hab
  by_cases ha_half : a ≤ b / 2
  · rw [wA_zero_one_halving_eq ha_half hb0 hb1]
    have heq : zenoA b - zenoA a - (b ^ 2 / 16 + b ^ 3 / 48) =
        zenoA (b / 2) - zenoA a := by unfold zenoA; ring
    have hnn : 0 ≤ zenoA (b / 2) - zenoA a := by
      unfold zenoA
      have hsq : a ^ 2 ≤ (b / 2) ^ 2 := pow_le_pow_left₀ ha0 ha_half 2
      have hcu : a ^ 3 ≤ (b / 2) ^ 3 := pow_le_pow_left₀ ha0 ha_half 3
      linarith
    linarith
  · push Not at ha_half
    rw [wA_zero_one_tail_eq ha_half.le hab hb1]
    unfold zenoA
    have hfact :
        (b ^ 2 / 12 + b ^ 3 / 42 - (a ^ 2 / 12 + a ^ 3 / 42)) -
          ((-(b ^ 3) / 3 + (b - (1 - b) / 2) * b ^ 2 / 2 + b * ((1 - b) / 2) * b) -
            (-(a ^ 3) / 3 + (b - (1 - b) / 2) * a ^ 2 / 2 + b * ((1 - b) / 2) * a)) =
        (b - a) * (2 * a - b) * (14 + 15 * a - 9 * b) / 84 := by ring
    have hnn : 0 ≤ (b - a) * (2 * a - b) * (14 + 15 * a - 9 * b) / 84 :=
      div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hab) (by linarith)) (by linarith))
        (by norm_num)
    linarith

/-! ## 3. Exact `(h, F)` Cell Representation & Pointwise Bounds -/

/-- Upper-tail hazard factor `hCell a b u = (b - u)` on `(2a - b, b]`, else `0`. -/
noncomputable def hCell (a b u : ℝ) : ℝ :=
  if 2 * a - b < u ∧ u ≤ b then b - u else 0

/-- CDF contribution of cell `[a, b]` to `T = 2X - b(X)`. -/
noncomputable def fCell (a b u : ℝ) : ℝ :=
  max 0 (min b u - (2 * a - b)) / 2

theorem hCell_nonneg (a b u : ℝ) : 0 ≤ hCell a b u := by
  unfold hCell
  split_ifs with h
  · linarith
  · exact le_rfl

theorem fCell_nonneg (a b u : ℝ) : 0 ≤ fCell a b u := by
  unfold fCell
  exact div_nonneg (le_max_left _ _) (by norm_num)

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

theorem hCell_integrable (a b l r : ℝ) :
    IntervalIntegrable (hCell a b) volume l r := by
  simpa only [mul_one] using
    hCell_mul_integrable a b l r (continuous_const : Continuous fun _ : ℝ => (1 : ℝ))

/-- Exact algebraic bound `hCell a b u + 2 * fCell a b u ≤ 2 * (b - a)`. -/
theorem hCell_add_two_fCell_le {a b u : ℝ} (hab : a ≤ b) :
    hCell a b u + 2 * fCell a b u ≤ 2 * (b - a) := by
  unfold hCell fCell
  have h2 : 2 * (max 0 (min b u - (2 * a - b)) / 2) = max 0 (min b u - (2 * a - b)) := by ring
  rw [h2]
  by_cases h1 : u ≤ 2 * a - b
  · rw [ite_eq_right (by intro h; linarith), min_eq_right (by linarith : u ≤ b),
        max_eq_left (by linarith : u - (2 * a - b) ≤ 0)]
    linarith
  · by_cases h2 : u ≤ b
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
      have hge : 0 ≤ u - (2 * a - b) := by linarith
      rw [max_eq_right hge]
      linarith
    · rw [min_eq_left (le_of_not_ge hb), min_eq_left (le_trans hab (le_of_not_ge hb))]
      have hge : 0 ≤ b - (2 * a - b) := by linarith
      rw [max_eq_right hge]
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

/-- Pointwise identity `min d ((u + d) / 2) - c = (min d u - (2 * c - d)) / 2`. -/
private theorem min_half_sub_eq (c d u : ℝ) :
    min d ((u + d) / 2) - c = (min d u - (2 * c - d)) / 2 := by
  by_cases h : u ≤ d
  · rw [min_eq_right (by linarith : (u + d) / 2 ≤ d), min_eq_right h]; ring
  · rw [min_eq_left (by linarith : d ≤ (u + d) / 2), min_eq_left (le_of_not_ge h)]; ring

/-- Exact single-cell change of variables:
    `wA a b c d = (1 / 4) * ∫ u in 0..1, hCell a b u * fCell c d u`. -/
theorem wA_eq_integral_hCell_fCell {a b c d : ℝ}
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    wA a b c d = (1 / 4 : ℝ) * ∫ u in (0 : ℝ)..1, hCell a b u * fCell c d u := by
  set lo : ℝ := max (2 * a - b) 0 with hlo_def
  have hlo0 : 0 ≤ lo := le_max_right _ _
  have hlob : lo ≤ b := max_le (by linarith) (le_trans ha0 hab)
  have hint_all : ∀ l r, IntervalIntegrable (fun u => hCell a b u * fCell c d u) volume l r :=
    fun l r => hCell_mul_integrable a b l r (fCell_continuous c d)
  rw [← integral_add_adjacent_intervals (hint_all 0 lo) (hint_all lo 1)]
  rw [← integral_add_adjacent_intervals (hint_all lo b) (hint_all b 1)]
  have hzero_lo : ∫ u in (0 : ℝ)..lo, hCell a b u * fCell c d u = 0 := by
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
  have hzero_hi : ∫ u in b..1, hCell a b u * fCell c d u = 0 := by
    rw [intervalIntegral.integral_of_le hb1]
    refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
    unfold hCell
    have hnot : ¬ (2 * a - b < u ∧ u ≤ b) := fun h => not_lt_of_ge h.2 hu.1
    simp [hnot]
  rw [hzero_lo, hzero_hi, zero_add, add_zero]
  have hmid : ∫ u in lo..b, hCell a b u * fCell c d u =
      ∫ u in lo..b, (b - u) * fCell c d u := by
    rw [intervalIntegral.integral_of_le hlob, intervalIntegral.integral_of_le hlob]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
    unfold hCell
    rw [ite_eq_left ⟨lt_of_le_of_lt (le_max_left _ _) hu.1, hu.2⟩]
  rw [hmid]
  -- Change of variables: u = 2 * x - b maps [max a (b/2), b] onto [lo, b]
  unfold wA
  have hlo_eq : 2 * max a (b / 2) - b = lo := by
    rw [hlo_def]
    by_cases h : a ≤ b / 2
    · rw [max_eq_right h, max_eq_right (by linarith)]; ring
    · rw [max_eq_left (le_of_not_ge h), max_eq_left (by linarith)]
  have hb_eq : 2 * b - b = b := by ring
  let g : ℝ → ℝ := fun u => (b - u) * fCell c d u
  have hcov : ∫ x in max a (b / 2)..b, g (2 * x - b) =
      (2 : ℝ)⁻¹ • ∫ u in (2 * max a (b / 2) - b)..(2 * b - b), g u := by
    have h1 := intervalIntegral.integral_comp_mul_sub g (by norm_num : (2 : ℝ) ≠ 0) b
      (a := max a (b / 2)) (b := b)
    exact h1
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

/-! ## 4. Arbitrary Finite Interval Partitions & Exact `(h, F)` Lift -/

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

/-- Upper-tail hazard sum `hPart P u = ∑_{[a,b] ∈ P} hCell a b u`. -/
noncomputable def hPart : {b : ℝ} → {k : ℕ} → Partition b k → ℝ → ℝ
  | b, _, .single _ _, u => hCell 0 b u
  | b, _, .snoc (a := a) P _ _, u => hPart P u + hCell a b u

/-- Aggregate CDF `fPart P u = ∑_{[a,b] ∈ P} fCell a b u`. -/
noncomputable def fPart : {b : ℝ} → {k : ℕ} → Partition b k → ℝ → ℝ
  | b, _, .single _ _, u => fCell 0 b u
  | b, _, .snoc (a := a) P _ _, u => fPart P u + fCell a b u

theorem hPart_nonneg {b : ℝ} {k : ℕ} (P : Partition b k) (u : ℝ) : 0 ≤ hPart P u := by
  induction P with
  | single _ _ => exact hCell_nonneg _ _ u
  | snoc _ _ _ ih => exact add_nonneg ih (hCell_nonneg _ _ u)

theorem fPart_nonneg {b : ℝ} {k : ℕ} (P : Partition b k) (u : ℝ) : 0 ≤ fPart P u := by
  induction P with
  | single _ _ => exact fCell_nonneg _ _ u
  | snoc _ _ _ ih => exact add_nonneg ih (fCell_nonneg _ _ u)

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

theorem hPart_add_two_fPart_le {b : ℝ} {k : ℕ} (P : Partition b k) (u : ℝ) :
    hPart P u + 2 * fPart P u ≤ 2 * b := by
  induction P with
  | @single b hb0 _ =>
    simp only [hPart, fPart]
    linarith [hCell_add_two_fCell_le (a := 0) (b := b) (u := u) hb0]
  | @snoc a b _ P hab _ ih =>
    simp only [hPart, fPart]
    linarith [hCell_add_two_fCell_le (a := a) (b := b) (u := u) hab]

theorem hPart_le_two_sub {k : ℕ} (P : Partition 1 k) (u : ℝ) :
    hPart P u ≤ 2 * (1 - fPart P u) := by
  linarith [hPart_add_two_fPart_le P u]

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

theorem welfareA_cell_le_single {a b d : ℝ} {l : ℕ} (hab : a ≤ b) (hb0 : 0 ≤ b)
    (Q : Partition d l) :
    welfareA_cell a b Q ≤ wA a b 0 d := by
  induction Q with
  | single _ _ => exact le_rfl
  | @snoc c d _ Q hcd _ ih =>
    simp only [welfareA_cell]
    linarith [wA_split_le hab hb0 Q.nonneg hcd]

theorem welfareA_le_single {b d : ℝ} {k l : ℕ} (P : Partition b k) (Q : Partition d l) :
    welfareA P Q ≤ welfareA P (Partition.single Q.nonneg Q.le_one) := by
  induction P with
  | @single b hb0 _ =>
    simp only [welfareA, welfareA_cell]
    exact welfareA_cell_le_single hb0 hb0 Q
  | @snoc a b _ P hab _ ih =>
    simp only [welfareA, welfareA_cell]
    exact add_le_add ih (welfareA_cell_le_single hab (le_trans P.nonneg hab) Q)

theorem welfareA_single_le_zenoA {b : ℝ} {k : ℕ} (P : Partition b k) :
    welfareA P (Partition.single zero_le_one le_rfl) ≤ zenoA b := by
  induction P with
  | @single b hb0 hb1 =>
    simp only [welfareA, welfareA_cell]
    have h := wA_le_zenoA_sub le_rfl hb0 hb1
    unfold zenoA at h ⊢; linarith
  | @snoc a b _ P hab hb1 ih =>
    simp only [welfareA, welfareA_cell]
    linarith [wA_le_zenoA_sub P.nonneg hab hb1]

theorem welfareA_le_three_twenty_eighths {k l : ℕ} (P : Partition 1 k) (Q : Partition 1 l) :
    welfareA P Q ≤ 3 / 28 := by
  have h1 := welfareA_le_single P Q
  have h2 := welfareA_single_le_zenoA P
  have hz : zenoA 1 = 3 / 28 := by unfold zenoA; norm_num
  linarith

theorem welfareB_le_three_twenty_eighths {k l : ℕ} (P : Partition 1 k) (Q : Partition 1 l) :
    welfareB P Q ≤ 3 / 28 := by
  unfold welfareB
  exact welfareA_le_three_twenty_eighths Q P

theorem welfareKL_le_three_fourteenths {k l : ℕ} (P : Partition 1 k) (Q : Partition 1 l) :
    welfareKL P Q ≤ 3 / 14 := by
  unfold welfareKL
  linarith [welfareA_le_three_twenty_eighths P Q, welfareB_le_three_twenty_eighths P Q]

/-! ## 5. Main New Unconditional `k × l` Bound: `U(P_A, P_B) ≤ 533 / 2646 < 3 / 14` -/

/-- Piecewise quadratic upper envelope of
    `((1 - x) * max 0 (y - (1+u)/4) + (1 - y) * max 0 (x - (1+u)/4)) / 2`
    over `x, y ∈ [u, (1 + u) / 2]`. -/
noncomputable def phiHalfUpper (u : ℝ) : ℝ :=
  if u ≤ 1 / 3 then (1 - u ^ 2) / 8
  else if u ≤ 5 / 7 then (1 - u) * (5 * u + 1) / 16
  else (1 - u) * (3 * u - 1) / 4

/-- Pointwise bilinear corner bound for `λ = 1 / 2`. -/
theorem phiHalf_le_upper {u x y : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hx_lo : u ≤ x) (hx_hi : x ≤ (1 + u) / 2)
    (hy_lo : u ≤ y) (hy_hi : y ≤ (1 + u) / 2) :
    ((1 - x) * max 0 (y - (1 + u) / 4) + (1 - y) * max 0 (x - (1 + u) / 4)) / 2 ≤
      phiHalfUpper u := by
  unfold phiHalfUpper
  set L : ℝ := (1 + u) / 4
  set U : ℝ := (1 + u) / 2
  have hmx : max 0 (x - L) ≤ max 0 (U - L) := max_le_max_left 0 (by linarith)
  have hmy : max 0 (y - L) ≤ max 0 (U - L) := max_le_max_left 0 (by linarith)
  have hUL : 0 ≤ U - L := by dsimp [U, L]; linarith
  have h1x : 0 ≤ 1 - x := by dsimp [U] at hx_hi; linarith
  have h1y : 0 ≤ 1 - y := by dsimp [U] at hy_hi; linarith
  by_cases h1 : u ≤ 1 / 3
  · rw [ite_eq_left h1]
    by_cases hxL : x ≤ L
    · have h0x : max 0 (x - L) = 0 := max_eq_left (by linarith)
      rw [h0x, mul_zero, add_zero]
      have hy_b : max 0 (y - L) ≤ U - L := max_le hUL (by linarith)
      have : (1 - x) * max 0 (y - L) ≤ (1 - u) * (U - L) :=
        mul_le_mul (by linarith) hy_b (le_max_left _ _) (by linarith)
      have heq : (1 - u) * (U - L) / 2 = (1 - u ^ 2) / 8 := by dsimp [U, L]; ring
      linarith
    · push Not at hxL
      by_cases hyL : y ≤ L
      · have h0y : max 0 (y - L) = 0 := max_eq_left (by linarith)
        rw [h0y, mul_zero, zero_add]
        have hx_b : max 0 (x - L) ≤ U - L := max_le hUL (by linarith)
        have : (1 - y) * max 0 (x - L) ≤ (1 - u) * (U - L) :=
          mul_le_mul (by linarith) hx_b (le_max_left _ _) (by linarith)
        have heq : (1 - u) * (U - L) / 2 = (1 - u ^ 2) / 8 := by dsimp [U, L]; ring
        linarith
      · push Not at hyL
        rw [max_eq_right (by linarith : 0 ≤ y - L), max_eq_right (by linarith : 0 ≤ x - L)]
        -- Bilinear on [L, U]^2: corners give max = max((1-L)(U-L), 2(1-U)(U-L)) ≤ (1-u^2)/4
        have hcorner_LU : ∀ a b : ℝ, L ≤ a → a ≤ U → L ≤ b → b ≤ U →
            (1 - a) * (b - L) + (1 - b) * (a - L) ≤
              max ((1 - L) * (U - L)) (2 * (1 - U) * (U - L)) := by
          intro a b ha1 ha2 hb1 hb2
          set F := fun t : ℝ => (1 - t) * (b - L) + (1 - b) * (t - L)
          have hlin_a : F a ≤ max (F L) (F U) := by
            by_cases hs : 0 ≤ 1 + L - 2 * b
            · refine le_trans ?_ (le_max_right _ _)
              have : F U - F a = (U - a) * (1 + L - 2 * b) := by dsimp [F]; ring
              nlinarith
            · refine le_trans ?_ (le_max_left _ _)
              have : F L - F a = (a - L) * (2 * b - 1 - L) := by dsimp [F]; ring
              nlinarith
          have hb_L : F L ≤ max ((1 - L) * (U - L)) (2 * (1 - U) * (U - L)) := by
            refine le_trans ?_ (le_max_left _ _)
            have : F L = (1 - L) * (b - L) := by dsimp [F]; ring
            rw [this]
            exact mul_le_mul_of_nonneg_left (by linarith) (by dsimp [L]; linarith)
          have hb_U : F U ≤ max ((1 - L) * (U - L)) (2 * (1 - U) * (U - L)) := by
            by_cases hs : 0 ≤ 1 + L - 2 * U
            · refine le_trans ?_ (le_max_right _ _)
              have : 2 * (1 - U) * (U - L) - F U = (U - b) * (1 + L - 2 * U) := by dsimp [F]; ring
              nlinarith
            · refine le_trans ?_ (le_max_left _ _)
              have : (1 - L) * (U - L) - F U = (b - L) * (2 * U - 1 - L) := by dsimp [F]; ring
              nlinarith
          exact le_trans hlin_a (max_le hb_L hb_U)
        have hc := hcorner_LU x y hxL.le hx_hi hyL.le hy_hi
        have h1LU : (1 - L) * (U - L) ≤ (1 - u ^ 2) / 4 := by
          have hdiff : (1 - u ^ 2) / 4 - (1 - L) * (U - L) = (1 - 3 * u) * (1 + u) / 16 := by
            dsimp [U, L]; ring
          have hnn : 0 ≤ (1 - 3 * u) * (1 + u) / 16 :=
            div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
          linarith
        have h2LU : 2 * (1 - U) * (U - L) = (1 - u ^ 2) / 4 := by dsimp [U, L]; ring
        have hmax_le : max ((1 - L) * (U - L)) (2 * (1 - U) * (U - L)) ≤ (1 - u ^ 2) / 4 :=
          max_le h1LU h2LU.le
        linarith
  · push Not at h1
    rw [ite_eq_right (not_le_of_gt h1)]
    have hxL : 0 ≤ x - L := by dsimp [L]; linarith
    have hyL : 0 ≤ y - L := by dsimp [L]; linarith
    rw [max_eq_right hyL, max_eq_right hxL]
    -- On [1/3, 1], both x, y ∈ [u, U] with u ≥ L.
    -- Exact bilinear max over [u, U]^2 is attained at (u, U) on [1/3, 5/7] and (u, u) on [5/7, 1].
    have hcorner : ∀ a b : ℝ, u ≤ a → a ≤ U → u ≤ b → b ≤ U →
        (1 - a) * (b - L) + (1 - b) * (a - L) ≤
          max (2 * (1 - u) * (u - L)) ((1 - u) * (U - L) + (1 - U) * (u - L)) := by
      intro a b ha1 ha2 hb1 hb2
      -- Function of a is affine; evaluate at endpoints a = u and a = U
      set F := fun t : ℝ => (1 - t) * (b - L) + (1 - b) * (t - L)
      have hFu : F u = (1 - u) * (b - L) + (1 - b) * (u - L) := rfl
      have hFU : F U = (1 - U) * (b - L) + (1 - b) * (U - L) := rfl
      have hlin_a : F a ≤ max (F u) (F U) := by
        by_cases hs : 0 ≤ 1 + L - 2 * b
        · refine le_trans ?_ (le_max_right _ _)
          have : F U - F a = (U - a) * (1 + L - 2 * b) := by dsimp [F]; ring
          nlinarith
        · refine le_trans ?_ (le_max_left _ _)
          have : F u - F a = (a - u) * (2 * b - 1 - L) := by dsimp [F]; ring
          nlinarith
      have hb_u : F u ≤ max (2 * (1 - u) * (u - L))
          ((1 - u) * (U - L) + (1 - U) * (u - L)) := by
        by_cases hs : 0 ≤ 1 + L - 2 * u
        · refine le_trans ?_ (le_max_right _ _)
          have : ((1 - u) * (U - L) + (1 - U) * (u - L)) - F u = (U - b) * (1 + L - 2 * u) := by
            dsimp [F]; ring
          nlinarith
        · refine le_trans ?_ (le_max_left _ _)
          have : 2 * (1 - u) * (u - L) - F u = (b - u) * (2 * u - 1 - L) := by
            dsimp [F]; ring
          nlinarith
      have hb_U : F U ≤ max (2 * (1 - u) * (u - L))
          ((1 - u) * (U - L) + (1 - U) * (u - L)) := by
        have hUU : (1 - U) * (U - L) + (1 - U) * (U - L) ≤
            (1 - u) * (U - L) + (1 - U) * (u - L) := by
          have : ((1 - u) * (U - L) + (1 - U) * (u - L)) - 2 * (1 - U) * (U - L) =
              (U - u) * (2 * U - 1 - L) := by ring
          have hpos : 0 ≤ 2 * U - 1 - L := by dsimp [U, L]; linarith
          nlinarith
        by_cases hs : 0 ≤ 1 + L - 2 * U
        · refine le_trans ?_ (le_trans hUU (le_max_right _ _))
          have : 2 * (1 - U) * (U - L) - F U = (U - b) * (1 + L - 2 * U) := by dsimp [F]; ring
          nlinarith
        · refine le_trans ?_ (le_max_right _ _)
          have : ((1 - u) * (U - L) + (1 - U) * (u - L)) - F U = (b - u) * (2 * U - 1 - L) := by
            dsimp [F]; ring
          nlinarith
      exact le_trans hlin_a (max_le hb_u hb_U)
    have hc := hcorner x y hx_lo hx_hi hy_lo hy_hi
    by_cases h2 : u ≤ 5 / 7
    · rw [ite_eq_left h2]
      have hdiff : ((1 - u) * (U - L) + (1 - U) * (u - L)) - 2 * (1 - u) * (u - L) =
          (1 - u) * (5 - 7 * u) / 8 := by dsimp [U, L]; ring
      have hnn : 0 ≤ (1 - u) * (5 - 7 * u) / 8 :=
        div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
      have hmax_eq : max (2 * (1 - u) * (u - L)) ((1 - u) * (U - L) + (1 - U) * (u - L)) =
          (1 - u) * (U - L) + (1 - U) * (u - L) := max_eq_right (by linarith)
      rw [hmax_eq] at hc
      have heq : ((1 - u) * (U - L) + (1 - U) * (u - L)) / 2 =
          (1 - u) * (5 * u + 1) / 16 := by dsimp [U, L]; ring
      linarith
    · push Not at h2
      rw [ite_eq_right (not_le_of_gt h2)]
      have hdiff : 2 * (1 - u) * (u - L) - ((1 - u) * (U - L) + (1 - U) * (u - L)) =
          (1 - u) * (7 * u - 5) / 8 := by dsimp [U, L]; ring
      have hnn : 0 ≤ (1 - u) * (7 * u - 5) / 8 :=
        div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
      have hmax_eq : max (2 * (1 - u) * (u - L)) ((1 - u) * (U - L) + (1 - U) * (u - L)) =
          2 * (1 - u) * (u - L) := max_eq_left (by linarith)
      rw [hmax_eq] at hc
      have heq : 2 * (1 - u) * (u - L) / 2 = (1 - u) * (3 * u - 1) / 4 := by dsimp [U, L]; ring
      linarith

theorem phiHalfUpper_integrable (l r : ℝ) :
    IntervalIntegrable phiHalfUpper volume l r := by
  have heq : ∀ u : ℝ, phiHalfUpper u =
      Set.indicator (Set.Iic (1 / 3 : ℝ)) (fun t => (1 - t ^ 2) / 8) u +
      Set.indicator (Set.Ioc (1 / 3 : ℝ) (5 / 7 : ℝ)) (fun t => (1 - t) * (5 * t + 1) / 16) u +
      Set.indicator (Set.Ioi (5 / 7 : ℝ)) (fun t => (1 - t) * (3 * t - 1) / 4) u := by
    intro u
    unfold phiHalfUpper
    simp only [Set.indicator, Set.mem_Iic, Set.mem_Ioc, Set.mem_Ioi]
    by_cases h1 : u ≤ 1 / 3
    · have h2 : ¬ (1 / 3 < u ∧ u ≤ 5 / 7) := fun h => not_lt_of_ge h1 h.1
      have h3 : ¬ (5 / 7 < u) := by linarith
      rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right h2, ite_eq_right h3]; ring
    · by_cases h2 : u ≤ 5 / 7
      · have h3 : 1 / 3 < u ∧ u ≤ 5 / 7 := ⟨lt_of_not_ge h1, h2⟩
        have h4 : ¬ (5 / 7 < u) := by linarith
        rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left h3, ite_eq_right h4]; ring
      · have h3 : ¬ (1 / 3 < u ∧ u ≤ 5 / 7) := fun h => h2 h.2
        have h4 : 5 / 7 < u := lt_of_not_ge h2
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right h3, ite_eq_left h4]; ring
  have hfun : phiHalfUpper = fun u =>
      Set.indicator (Set.Iic (1 / 3 : ℝ)) (fun t => (1 - t ^ 2) / 8) u +
      Set.indicator (Set.Ioc (1 / 3 : ℝ) (5 / 7 : ℝ)) (fun t => (1 - t) * (5 * t + 1) / 16) u +
      Set.indicator (Set.Ioi (5 / 7 : ℝ)) (fun t => (1 - t) * (3 * t - 1) / 4) u :=
    funext heq
  rw [hfun]
  have hi1 : IntervalIntegrable (fun t : ℝ => (1 - t ^ 2) / 8) volume l r :=
    (by fun_prop : Continuous (fun t : ℝ => (1 - t ^ 2) / 8)).intervalIntegrable l r
  have i1 : IntervalIntegrable (Set.indicator (Set.Iic (1 / 3 : ℝ)) (fun t => (1 - t ^ 2) / 8)) volume l r :=
    ⟨hi1.1.indicator measurableSet_Iic, hi1.2.indicator measurableSet_Iic⟩
  have hi2 : IntervalIntegrable (fun t : ℝ => (1 - t) * (5 * t + 1) / 16) volume l r :=
    (by fun_prop : Continuous (fun t : ℝ => (1 - t) * (5 * t + 1) / 16)).intervalIntegrable l r
  have i2 : IntervalIntegrable (Set.indicator (Set.Ioc (1 / 3 : ℝ) (5 / 7 : ℝ)) (fun t => (1 - t) * (5 * t + 1) / 16)) volume l r :=
    ⟨hi2.1.indicator measurableSet_Ioc, hi2.2.indicator measurableSet_Ioc⟩
  have hi3 : IntervalIntegrable (fun t : ℝ => (1 - t) * (3 * t - 1) / 4) volume l r :=
    (by fun_prop : Continuous (fun t : ℝ => (1 - t) * (3 * t - 1) / 4)).intervalIntegrable l r
  have i3 : IntervalIntegrable (Set.indicator (Set.Ioi (5 / 7 : ℝ)) (fun t => (1 - t) * (3 * t - 1) / 4)) volume l r :=
    ⟨hi3.1.indicator measurableSet_Ioi, hi3.2.indicator measurableSet_Ioi⟩
  exact (i1.add i2).add i3

/-- Exact value `∫ u in 0..1, phiHalfUpper u = 13/324 + 1100/27783 + 5/343 = 533/2646 - 3/28`. -/
theorem integral_phiHalfUpper :
    ∫ u in (0 : ℝ)..1, phiHalfUpper u = 533 / 2646 - 3 / 28 := by
  rw [← integral_add_adjacent_intervals (phiHalfUpper_integrable 0 (1 / 3)) (phiHalfUpper_integrable (1 / 3) 1)]
  rw [← integral_add_adjacent_intervals (phiHalfUpper_integrable (1 / 3) (5 / 7)) (phiHalfUpper_integrable (5 / 7) 1)]
  have h1 : ∫ u in (0 : ℝ)..(1 / 3), phiHalfUpper u = 13 / 324 := by
    have hc : Set.EqOn phiHalfUpper (fun u => (1 / 8 : ℝ) + 0 * u + (-1 / 8) * u ^ 2)
        (Set.uIcc 0 (1 / 3)) := by
      intro u hu
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 3)] at hu
      unfold phiHalfUpper; rw [ite_eq_left hu.2]; ring
    rw [integral_congr hc, integral_quad]; norm_num
  have h2 : ∫ u in (1 / 3 : ℝ)..(5 / 7), phiHalfUpper u = 1100 / 27783 := by
    rw [intervalIntegral.integral_of_le (by norm_num : (1 / 3 : ℝ) ≤ 5 / 7)]
    have hc : Set.EqOn phiHalfUpper (fun u => (1 / 16 : ℝ) + (1 / 4) * u + (-5 / 16) * u ^ 2)
        (Set.Ioc (1 / 3 : ℝ) (5 / 7)) := by
      intro u hu
      unfold phiHalfUpper
      rw [ite_eq_right (not_le_of_gt hu.1), ite_eq_left hu.2]; ring
    rw [setIntegral_congr_fun measurableSet_Ioc hc,
        ← intervalIntegral.integral_of_le (by norm_num : (1 / 3 : ℝ) ≤ 5 / 7),
        integral_quad]; norm_num
  have h3 : ∫ u in (5 / 7 : ℝ)..1, phiHalfUpper u = 5 / 343 := by
    rw [intervalIntegral.integral_of_le (by norm_num : (5 / 7 : ℝ) ≤ 1)]
    have hc : Set.EqOn phiHalfUpper (fun u => (-1 / 4 : ℝ) + 1 * u + (-3 / 4) * u ^ 2)
        (Set.Ioc (5 / 7 : ℝ) 1) := by
      intro u hu
      unfold phiHalfUpper
      rw [ite_eq_right (by linarith [hu.1]), ite_eq_right (not_le_of_gt hu.1)]; ring
    rw [setIntegral_congr_fun measurableSet_Ioc hc,
        ← intervalIntegral.integral_of_le (by norm_num : (5 / 7 : ℝ) ≤ 1),
        integral_quad]; norm_num
  rw [h1, h2, h3]; norm_num

/-- **MAIN THEOREM (Strictly Tighter Unconditional `k × l` Upper Bound):**
    For ALL `k, l ≥ 1` and ALL finite interval partitions `P, Q` of `[0, 1]`,
      `U(P, Q) ≤ 533 / 2646` (`≈ 0.201436 < 3 / 14 ≈ 0.214286`). -/
theorem welfareKL_le_533_over_2646 {k l : ℕ} (P : Partition 1 k) (Q : Partition 1 l) :
    welfareKL P Q ≤ 533 / 2646 := by
  let S : Partition 1 1 := Partition.single zero_le_one le_rfl
  have hfS : ∀ u, 0 ≤ u → u ≤ 1 → fPart S u = (1 + u) / 2 := by
    intro u hu0 hu1
    simp only [S, fPart, fCell]
    rw [min_eq_right hu1, max_eq_right (by linarith : 0 ≤ u - (2 * 0 - 1))]; ring
  -- Pointwise decomposition on [0, 1] with λ = 1 / 2
  have hpt : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      (1 / 4 : ℝ) * (hPart P u * fPart Q u + hPart Q u * fPart P u) ≤
      (1 / 2 : ℝ) * ((1 / 4 : ℝ) * (hPart P u * fPart S u + hPart Q u * fPart S u)) +
      phiHalfUpper u := by
    intro u hu
    rcases hu with ⟨hu0, hu1⟩
    have hfSu := hfS u hu0 hu1
    have hPA : hPart P u * fPart Q u ≤
        (1 / 2 : ℝ) * hPart P u * ((1 + u) / 2) +
        2 * (1 - fPart P u) * max 0 (fPart Q u - (1 + u) / 4) := by
      have hfQ_split : fPart Q u ≤ (1 + u) / 4 + max 0 (fPart Q u - (1 + u) / 4) := by
        linarith [le_max_right (0 : ℝ) (fPart Q u - (1 + u) / 4)]
      have h1 : hPart P u * fPart Q u ≤
          hPart P u * ((1 + u) / 4 + max 0 (fPart Q u - (1 + u) / 4)) :=
        mul_le_mul_of_nonneg_left hfQ_split (hPart_nonneg P u)
      have h2 : hPart P u * max 0 (fPart Q u - (1 + u) / 4) ≤
          2 * (1 - fPart P u) * max 0 (fPart Q u - (1 + u) / 4) :=
        mul_le_mul_of_nonneg_right (hPart_le_two_sub P u) (le_max_left _ _)
      linarith
    have hPB : hPart Q u * fPart P u ≤
        (1 / 2 : ℝ) * hPart Q u * ((1 + u) / 2) +
        2 * (1 - fPart Q u) * max 0 (fPart P u - (1 + u) / 4) := by
      have hfP_split : fPart P u ≤ (1 + u) / 4 + max 0 (fPart P u - (1 + u) / 4) := by
        linarith [le_max_right (0 : ℝ) (fPart P u - (1 + u) / 4)]
      have h1 : hPart Q u * fPart P u ≤
          hPart Q u * ((1 + u) / 4 + max 0 (fPart P u - (1 + u) / 4)) :=
        mul_le_mul_of_nonneg_left hfP_split (hPart_nonneg Q u)
      have h2 : hPart Q u * max 0 (fPart P u - (1 + u) / 4) ≤
          2 * (1 - fPart Q u) * max 0 (fPart P u - (1 + u) / 4) :=
        mul_le_mul_of_nonneg_right (hPart_le_two_sub Q u) (le_max_left _ _)
      linarith
    have hphi := phiHalf_le_upper hu0 hu1
      (fPart_ge_id P hu0 hu1) (fPart_le_half_add P hu0 hu1)
      (fPart_ge_id Q hu0 hu1) (fPart_le_half_add Q hu0 hu1)
    rw [hfSu]
    linarith
  have hi_lhs : IntervalIntegrable
      (fun u => (1 / 4 : ℝ) * (hPart P u * fPart Q u + hPart Q u * fPart P u)) volume 0 1 :=
    ((hPart_mul_integrable P 0 1 Q.fPart_continuous).add
     (hPart_mul_integrable Q 0 1 P.fPart_continuous)).const_mul _
  have hi_mid : IntervalIntegrable
      (fun u => (1 / 2 : ℝ) * ((1 / 4 : ℝ) * (hPart P u * fPart S u + hPart Q u * fPart S u))) volume 0 1 :=
    (((hPart_mul_integrable P 0 1 S.fPart_continuous).add
      (hPart_mul_integrable Q 0 1 S.fPart_continuous)).const_mul _).const_mul _
  have hi_rhs : IntervalIntegrable
      (fun u => (1 / 2 : ℝ) * ((1 / 4 : ℝ) * (hPart P u * fPart S u + hPart Q u * fPart S u)) +
                phiHalfUpper u) volume 0 1 :=
    hi_mid.add (phiHalfUpper_integrable 0 1)
  have hmono := integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hi_lhs hi_rhs hpt
  have hlhs_eq : ∫ u in (0 : ℝ)..1,
      (1 / 4 : ℝ) * (hPart P u * fPart Q u + hPart Q u * fPart P u) = welfareKL P Q := by
    rw [intervalIntegral.integral_const_mul,
        integral_add (hPart_mul_integrable P 0 1 Q.fPart_continuous)
                     (hPart_mul_integrable Q 0 1 P.fPart_continuous),
        mul_add]
    unfold welfareKL welfareB
    rw [welfareA_eq_integral_hPart_fPart P Q, welfareA_eq_integral_hPart_fPart Q P]
  have hmid_eq : ∫ u in (0 : ℝ)..1,
      (1 / 2 : ℝ) * ((1 / 4 : ℝ) * (hPart P u * fPart S u + hPart Q u * fPart S u)) =
      (1 / 2 : ℝ) * (welfareA P S + welfareA Q S) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_add (hPart_mul_integrable P 0 1 S.fPart_continuous)
                     (hPart_mul_integrable Q 0 1 S.fPart_continuous),
        mul_add, welfareA_eq_integral_hPart_fPart P S, welfareA_eq_integral_hPart_fPart Q S]
  rw [hlhs_eq, integral_add hi_mid (phiHalfUpper_integrable 0 1), hmid_eq,
      integral_phiHalfUpper] at hmono
  have hA := welfareA_le_three_twenty_eighths P S
  have hB := welfareA_le_three_twenty_eighths Q S
  linarith

/-- Strict improvement over the previous unconditional `k × l` bound `3 / 14`. -/
theorem welfareKL_lt_three_fourteenths {k l : ℕ} (P : Partition 1 k) (Q : Partition 1 l) :
    welfareKL P Q < 3 / 14 := by
  have h := welfareKL_le_533_over_2646 P Q
  linarith

/-! ## 6. Exact Symmetric-Partition Theorems (`U(P, P) ≤ 1 / 6`) -/

/-- Exact 2-cell partition `{[0, x], [x, 1]}`. -/
def part2 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : Partition 1 2 :=
  (Partition.single hx0 hx1).snoc hx1 le_rfl

/-- Exact 3-cell partition `{[0, x], [x, y], [y, 1]}`. -/
def part3 {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y ≤ 1) : Partition 1 3 :=
  ((Partition.single hx0 (le_trans hxy hy1)).snoc hxy hy1).snoc hy1 le_rfl

/-- Helper: exact integral of `hPart P u * fPart P u` on a subinterval `(l, r]` where
    `hPart P u = a0 + a1 * u` and `fPart P u = b0 + b1 * u`. -/
private theorem int_hf_on {b : ℝ} {k : ℕ} (P : Partition b k) {l r a0 a1 b0 b1 : ℝ}
    (hlr : l ≤ r)
    (hh : ∀ u ∈ Set.Ioc l r, hPart P u = a0 + a1 * u)
    (hf : ∀ u ∈ Set.Ioc l r, fPart P u = b0 + b1 * u) :
    ∫ u in l..r, hPart P u * fPart P u =
      ((a0 * b0) * r + (a0 * b1 + a1 * b0) * r ^ 2 / 2 + (a1 * b1) * r ^ 3 / 3) -
      ((a0 * b0) * l + (a0 * b1 + a1 * b0) * l ^ 2 / 2 + (a1 * b1) * l ^ 3 / 3) := by
  rw [intervalIntegral.integral_of_le hlr]
  have hc : Set.EqOn (fun u => hPart P u * fPart P u)
      (fun u => a0 * b0 + (a0 * b1 + a1 * b0) * u + (a1 * b1) * u ^ 2) (Set.Ioc l r) := by
    intro u hu; dsimp only; rw [hh u hu, hf u hu]; ring
  rw [setIntegral_congr_fun measurableSet_Ioc hc, ← intervalIntegral.integral_of_le hlr,
      integral_quad]

/-- **Exact 2-Cell Symmetric-Partition Identity for `0 ≤ x ≤ 1 / 2`:**
    `U({[0, x], [x, 1]}, {[0, x], [x, 1]}) = 1 / 6` identically! -/
theorem sym_u22_eq_of_le_half {x : ℝ} (hx0 : 0 ≤ x) (hxh : x ≤ 1 / 2) :
    welfareKL (part2 hx0 (by linarith)) (part2 hx0 (by linarith)) = 1 / 6 := by
  let P := part2 hx0 (by linarith : x ≤ 1)
  have heq_kl : welfareKL P P = (1 / 2 : ℝ) * ∫ u in (0 : ℝ)..1, hPart P u * fPart P u := by
    unfold welfareKL welfareB
    rw [welfareA_eq_integral_hPart_fPart P P]; ring
  rw [heq_kl]
  have hint := fun l r => hPart_mul_integrable P l r P.fPart_continuous
  rw [← integral_add_adjacent_intervals (hint 0 x) (hint x 1)]
  have hi1 : ∫ u in (0 : ℝ)..x, hPart P u * fPart P u =
      ((1 + x) * ((1 - x) / 2) * x + ((1 + x) * 1 + (-2) * ((1 - x) / 2)) * x ^ 2 / 2 + ((-2) * 1) * x ^ 3 / 3) - 0 := by
    have := int_hf_on P (l := 0) (r := x) (a0 := 1 + x) (a1 := -2) (b0 := (1 - x) / 2) (b1 := 1) hx0
      (fun u hu => by
        simp only [P, part2, hPart, hCell]
        rw [ite_eq_left ⟨by linarith [hu.1], hu.2⟩, ite_eq_left ⟨by linarith [hu.1], by linarith [hu.2]⟩]; ring)
      (fun u hu => by
        simp only [P, part2, fPart, fCell]
        rw [min_eq_right hu.2, min_eq_right (by linarith [hu.2] : u ≤ 1),
            max_eq_right (by linarith [hu.1]), max_eq_right (by linarith [hu.1])]; ring)
    linarith
  have hi2 : ∫ u in x..1, hPart P u * fPart P u =
      ((1 * (1 / 2)) * 1 + (1 * (1 / 2) + (-1) * (1 / 2)) * 1 ^ 2 / 2 + ((-1) * (1 / 2)) * 1 ^ 3 / 3) -
      ((1 * (1 / 2)) * x + (1 * (1 / 2) + (-1) * (1 / 2)) * x ^ 2 / 2 + ((-1) * (1 / 2)) * x ^ 3 / 3) := by
    have := int_hf_on P (l := x) (r := 1) (a0 := 1) (a1 := -1) (b0 := 1 / 2) (b1 := 1 / 2) (by linarith)
      (fun u hu => by
        simp only [P, part2, hPart, hCell]
        rw [ite_eq_right (by intro h; linarith [hu.1, h.2]), ite_eq_left ⟨by linarith [hu.1], hu.2⟩]; ring)
      (fun u hu => by
        simp only [P, part2, fPart, fCell]
        rw [min_eq_left (le_of_lt hu.1), min_eq_right hu.2,
            max_eq_right (by linarith : 0 ≤ x - (2 * 0 - x)),
            max_eq_right (by linarith [hu.1])]; ring)
    linarith
  rw [hi1, hi2]; ring

/-- **Exact 2-Cell Symmetric-Partition Identity for `1 / 2 ≤ x ≤ 1`:**
    `U({[0, x], [x, 1]}, {[0, x], [x, 1]}) = 1 / 6 - x * (2 * x - 1) * (1 - x) / 2`. -/
theorem sym_u22_eq_of_ge_half {x : ℝ} (hxh : 1 / 2 ≤ x) (hx1 : x ≤ 1) :
    welfareKL (part2 (by linarith) hx1) (part2 (by linarith) hx1) =
      1 / 6 - x * (2 * x - 1) * (1 - x) / 2 := by
  let P := part2 (by linarith : 0 ≤ x) hx1
  have heq_kl : welfareKL P P = (1 / 2 : ℝ) * ∫ u in (0 : ℝ)..1, hPart P u * fPart P u := by
    unfold welfareKL welfareB
    rw [welfareA_eq_integral_hPart_fPart P P]; ring
  rw [heq_kl]
  have hint := fun l r => hPart_mul_integrable P l r P.fPart_continuous
  set k : ℝ := 2 * x - 1 with hk_def
  have hk0 : 0 ≤ k := by linarith
  have hkx : k ≤ x := by linarith
  rw [← integral_add_adjacent_intervals (hint 0 k) (hint k 1)]
  rw [← integral_add_adjacent_intervals (hint k x) (hint x 1)]
  have hi1 : ∫ u in (0 : ℝ)..k, hPart P u * fPart P u =
      ((x * (x / 2)) * k + (x * (1 / 2) + (-1) * (x / 2)) * k ^ 2 / 2 + ((-1) * (1 / 2)) * k ^ 3 / 3) - 0 := by
    have := int_hf_on P (l := 0) (r := k) (a0 := x) (a1 := -1) (b0 := x / 2) (b1 := 1 / 2) hk0
      (fun u hu => by
        simp only [P, part2, hPart, hCell]
        rw [ite_eq_left ⟨by linarith [hu.1], by linarith [hu.2]⟩, ite_eq_right (by intro h; linarith [hu.2, h.1])]; ring)
      (fun u hu => by
        simp only [P, part2, fPart, fCell]
        rw [min_eq_right (by linarith [hu.2] : u ≤ x), min_eq_right (by linarith [hu.2] : u ≤ 1),
            max_eq_right (by linarith [hu.1]), max_eq_left (by linarith [hu.2])]; ring)
    linarith
  have hi2 : ∫ u in k..x, hPart P u * fPart P u =
      (((1 + x) * ((1 - x) / 2)) * x + ((1 + x) * 1 + (-2) * ((1 - x) / 2)) * x ^ 2 / 2 + ((-2) * 1) * x ^ 3 / 3) -
      (((1 + x) * ((1 - x) / 2)) * k + ((1 + x) * 1 + (-2) * ((1 - x) / 2)) * k ^ 2 / 2 + ((-2) * 1) * k ^ 3 / 3) := by
    have := int_hf_on P (l := k) (r := x) (a0 := 1 + x) (a1 := -2) (b0 := (1 - x) / 2) (b1 := 1) hkx
      (fun u hu => by
        simp only [P, part2, hPart, hCell]
        rw [ite_eq_left ⟨by linarith [hu.1], hu.2⟩, ite_eq_left ⟨by linarith [hu.1], by linarith [hu.2]⟩]; ring)
      (fun u hu => by
        simp only [P, part2, fPart, fCell]
        rw [min_eq_right hu.2, min_eq_right (by linarith [hu.2] : u ≤ 1),
            max_eq_right (by linarith [hu.1]), max_eq_right (by linarith [hu.1])]; ring)
    linarith
  have hi3 : ∫ u in x..1, hPart P u * fPart P u =
      ((1 * (1 / 2)) * 1 + (1 * (1 / 2) + (-1) * (1 / 2)) * 1 ^ 2 / 2 + ((-1) * (1 / 2)) * 1 ^ 3 / 3) -
      ((1 * (1 / 2)) * x + (1 * (1 / 2) + (-1) * (1 / 2)) * x ^ 2 / 2 + ((-1) * (1 / 2)) * x ^ 3 / 3) := by
    have := int_hf_on P (l := x) (r := 1) (a0 := 1) (a1 := -1) (b0 := 1 / 2) (b1 := 1 / 2) hx1
      (fun u hu => by
        simp only [P, part2, hPart, hCell]
        rw [ite_eq_right (by intro h; linarith [hu.1, h.2]), ite_eq_left ⟨by linarith [hu.1], hu.2⟩]; ring)
      (fun u hu => by
        simp only [P, part2, fPart, fCell]
        rw [min_eq_left (le_of_lt hu.1), min_eq_right hu.2,
            max_eq_right (by linarith : 0 ≤ x - (2 * 0 - x)),
            max_eq_right (by linarith [hu.1])]; ring)
    linarith
  rw [hi1, hi2, hi3, hk_def]; ring

/-- **Complete 2-Cell Symmetric-Partition Theorem:**
    For ALL `x ∈ [0, 1]`, `U({[0, x], [x, 1]}, {[0, x], [x, 1]}) ≤ 1 / 6`. -/
theorem sym_u22_le_one_sixth {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    welfareKL (part2 hx0 hx1) (part2 hx0 hx1) ≤ 1 / 6 := by
  by_cases h : x ≤ 1 / 2
  · rw [sym_u22_eq_of_le_half hx0 h]
  · rw [sym_u22_eq_of_ge_half (le_of_not_ge h) hx1]
    have hnn : 0 ≤ x * (2 * x - 1) * (1 - x) / 2 :=
      div_nonneg (mul_nonneg (mul_nonneg hx0 (by linarith)) (by linarith)) (by norm_num)
    linarith

/-- **Exact 3-Cell Halving Symmetric-Partition Identity:**
    For ALL `0 ≤ x ≤ y / 2` and `y ≤ 1 / 2`,
      `U({[0, x], [x, y], [y, 1]}, {[0, x], [x, y], [y, 1]}) = 1 / 6 - x ^ 2 * (3 * y - x) / 12`. -/
theorem sym_u33_halving_eq {x y : ℝ} (hx0 : 0 ≤ x) (hxyh : x ≤ y / 2) (hyh : y ≤ 1 / 2) :
    welfareKL (part3 hx0 (by linarith) (by linarith))
              (part3 hx0 (by linarith) (by linarith)) =
      1 / 6 - x ^ 2 * (3 * y - x) / 12 := by
  let P := part3 hx0 (by linarith : x ≤ y) (by linarith : y ≤ 1)
  have heq_kl : welfareKL P P = (1 / 2 : ℝ) * ∫ u in (0 : ℝ)..1, hPart P u * fPart P u := by
    unfold welfareKL welfareB
    rw [welfareA_eq_integral_hPart_fPart P P]; ring
  rw [heq_kl]
  have hint := fun l r => hPart_mul_integrable P l r P.fPart_continuous
  rw [← integral_add_adjacent_intervals (hint 0 x) (hint x 1)]
  rw [← integral_add_adjacent_intervals (hint x y) (hint y 1)]
  have hi1 : ∫ u in (0 : ℝ)..x, hPart P u * fPart P u =
      (((1 + x + y) * ((1 - x - y) / 2)) * x +
       ((1 + x + y) * (3 / 2) + (-3) * ((1 - x - y) / 2)) * x ^ 2 / 2 +
       ((-3) * (3 / 2)) * x ^ 3 / 3) - 0 := by
    have := int_hf_on P (l := 0) (r := x) (a0 := 1 + x + y) (a1 := -3)
      (b0 := (1 - x - y) / 2) (b1 := 3 / 2) hx0
      (fun u hu => by
        simp only [P, part3, hPart, hCell]
        rw [ite_eq_left ⟨by linarith [hu.1], hu.2⟩,
            ite_eq_left ⟨by linarith [hu.1], by linarith [hu.2]⟩,
            ite_eq_left ⟨by linarith [hu.1], by linarith [hu.2]⟩]; ring)
      (fun u hu => by
        simp only [P, part3, fPart, fCell]
        rw [min_eq_right hu.2,
            min_eq_right (by linarith [hu.2] : u ≤ y),
            min_eq_right (by linarith [hu.2] : u ≤ 1),
            max_eq_right (by linarith [hu.1]),
            max_eq_right (by linarith [hu.1]),
            max_eq_right (by linarith [hu.1])]; ring)
    linarith
  have hi2 : ∫ u in x..y, hPart P u * fPart P u =
      (((1 + y) * ((1 - y) / 2)) * y +
       ((1 + y) * 1 + (-2) * ((1 - y) / 2)) * y ^ 2 / 2 +
       ((-2) * 1) * y ^ 3 / 3) -
      (((1 + y) * ((1 - y) / 2)) * x +
       ((1 + y) * 1 + (-2) * ((1 - y) / 2)) * x ^ 2 / 2 +
       ((-2) * 1) * x ^ 3 / 3) := by
    have := int_hf_on P (l := x) (r := y) (a0 := 1 + y) (a1 := -2)
      (b0 := (1 - y) / 2) (b1 := 1) (by linarith)
      (fun u hu => by
        simp only [P, part3, hPart, hCell]
        rw [ite_eq_right (by intro h; linarith [hu.1, h.2]),
            ite_eq_left ⟨by linarith [hu.1], hu.2⟩,
            ite_eq_left ⟨by linarith [hu.1], by linarith [hu.2]⟩]; ring)
      (fun u hu => by
        simp only [P, part3, fPart, fCell]
        rw [min_eq_left (le_of_lt hu.1),
            min_eq_right hu.2,
            min_eq_right (by linarith [hu.2] : u ≤ 1),
            max_eq_right (by linarith : 0 ≤ x - (2 * 0 - x)),
            max_eq_right (by linarith [hu.1]),
            max_eq_right (by linarith [hu.1])]; ring)
    linarith
  have hi3 : ∫ u in y..1, hPart P u * fPart P u =
      ((1 * (1 / 2)) * 1 + (1 * (1 / 2) + (-1) * (1 / 2)) * 1 ^ 2 / 2 + ((-1) * (1 / 2)) * 1 ^ 3 / 3) -
      ((1 * (1 / 2)) * y + (1 * (1 / 2) + (-1) * (1 / 2)) * y ^ 2 / 2 + ((-1) * (1 / 2)) * y ^ 3 / 3) := by
    have := int_hf_on P (l := y) (r := 1) (a0 := 1) (a1 := -1) (b0 := 1 / 2) (b1 := 1 / 2) (by linarith)
      (fun u hu => by
        simp only [P, part3, hPart, hCell]
        rw [ite_eq_right (by intro h; linarith [hu.1, h.2]),
            ite_eq_right (by intro h; linarith [hu.1, h.2]),
            ite_eq_left ⟨by linarith [hu.1], hu.2⟩]; ring)
      (fun u hu => by
        simp only [P, part3, fPart, fCell]
        rw [min_eq_left (by linarith [hu.1] : x ≤ u),
            min_eq_left (le_of_lt hu.1),
            min_eq_right hu.2,
            max_eq_right (by linarith : 0 ≤ x - (2 * 0 - x)),
            max_eq_right (by linarith : 0 ≤ y - (2 * x - y)),
            max_eq_right (by linarith [hu.1])]; ring)
    linarith
  rw [hi1, hi2, hi3]; ring

/-- **3-Cell Halving Symmetric-Partition Bound:**
    For ALL `0 ≤ x ≤ y / 2` and `y ≤ 1 / 2`, `U(P_3(x, y), P_3(x, y)) ≤ 1 / 6`. -/
theorem sym_u33_halving_le {x y : ℝ} (hx0 : 0 ≤ x) (hxyh : x ≤ y / 2) (hyh : y ≤ 1 / 2) :
    welfareKL (part3 hx0 (by linarith) (by linarith))
              (part3 hx0 (by linarith) (by linarith)) ≤ 1 / 6 := by
  rw [sym_u33_halving_eq hx0 hxyh hyh]
  have hnn : 0 ≤ x ^ 2 * (3 * y - x) / 12 :=
    div_nonneg (mul_nonneg (sq_nonneg x) (by linarith)) (by norm_num)
  linarith

end Partition

end DisclosureSharpKL