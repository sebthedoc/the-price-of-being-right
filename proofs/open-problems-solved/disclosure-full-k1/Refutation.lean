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
# Refutation of Conjecture 3.2 of Halpern, Kehne and Tucker-Foltz (arXiv:2106.13882v2)

In the IJCAI-22 version (p. 3 of Section 3) the same sentence is numbered Conjecture 3.1.

"For v_A, v_B ~ U[0,1] the partitional equilibrium given by P_A = {[0,1/2],[1/2,1]} and
P_B = {[0,1]} maximizes expected buyer welfare for the class of partitional equilibria."

The definitions and closed forms in sections 1 and 2 are copied verbatim from
`DisclosureFullK1` (proofs/open-problems-solved/disclosure-full-k1/Main.lean).
The equilibrium property of interval partitions is the paper's own argument (Section 3)
and is not formalised here; `wA` is the paper's equation (1) with the weights cancelled.
-/

open intervalIntegral

namespace HKTRefutation

/-! ## 1. Definitions and integral helpers (verbatim) -/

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


/-! ## 3. Partitions, welfare, and the conjecture -/

/-- A finite interval partition of `[0, 1]`, given by its breakpoints `0 = x_0 < ... < x_m = 1`. -/
def IsPartition (x : List ℝ) : Prop :=
  x.head? = some 0 ∧ x.getLast? = some 1 ∧ x.Pairwise (· < ·)

/-- The cells `[x_{i-1}, x_i]` of a breakpoint list. -/
def cells (x : List ℝ) : List (ℝ × ℝ) := x.zip x.tail

/-- Ex-ante expected utility of buyer A: sum of eq. (1) contributions over all pairs of cells. -/
noncomputable def utilA (P Q : List ℝ) : ℝ :=
  ((cells P).map fun I => ((cells Q).map fun J => wA I.1 I.2 J.1 J.2).sum).sum

/-- Ex-ante expected utility of buyer B. -/
noncomputable def utilB (P Q : List ℝ) : ℝ :=
  ((cells P).map fun I => ((cells Q).map fun J => wB I.1 I.2 J.1 J.2).sum).sum

/-- Expected buyer welfare: the sum of the two buyers' expected utilities. -/
noncomputable def welfare (P Q : List ℝ) : ℝ := utilA P Q + utilB P Q

/-- Conjecture 3.2, restricted to finite interval partitions (a subclass of all partitional
    equilibria, so its negation refutes the conjecture for the larger class too). -/
def Conjecture32 : Prop :=
  ∀ P Q : List ℝ, IsPartition P → IsPartition Q →
    welfare P Q ≤ welfare [0, 1 / 2, 1] [0, 1]

/-! ## 4. The refutation -/

/-- Check against the paper's numbers for the conjectured profile: `13/128`, `9/128`, `11/64`. -/
theorem halves_values :
    utilA [0, 1 / 2, 1] [0, 1] = 13 / 128 ∧ utilB [0, 1 / 2, 1] [0, 1] = 9 / 128 ∧
    welfare [0, 1 / 2, 1] [0, 1] = 11 / 64 := by
  have hA : utilA [0, 1 / 2, 1] [0, 1] = 13 / 128 := by
    simp only [utilA, cells, List.tail_cons, List.zip_cons_cons, List.zip_nil_right,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [wA_halving_eq (a := 0) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num),
      wA_halving_eq (a := 1 / 2) (b := 1) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hB : utilB [0, 1 / 2, 1] [0, 1] = 9 / 128 := by
    simp only [utilB, cells, List.tail_cons, List.zip_cons_cons, List.zip_nil_right,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [wB_halving_eq (a := 0) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num),
      wB_halving_eq (a := 1 / 2) (b := 1) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  refine ⟨hA, hB, ?_⟩
  unfold welfare
  rw [hA, hB]; norm_num

/-- The three-cell profile `{[0,1/4],[1/4,1/2],[1/2,1]}`, `{[0,1]}` has welfare `1855/10752`. -/
theorem three_cell_value : welfare [0, 1 / 4, 1 / 2, 1] [0, 1] = 1855 / 10752 := by
  simp only [welfare, utilA, utilB, cells, List.tail_cons, List.zip_cons_cons, List.zip_nil_right,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [wA_halving_eq (a := 0) (b := 1 / 4) (by norm_num) (by norm_num) (by norm_num),
    wA_halving_eq (a := 1 / 4) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num),
    wA_halving_eq (a := 1 / 2) (b := 1) (by norm_num) (by norm_num) (by norm_num),
    wB_halving_eq (a := 0) (b := 1 / 4) (by norm_num) (by norm_num) (by norm_num),
    wB_halving_eq (a := 1 / 4) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num),
    wB_halving_eq (a := 1 / 2) (b := 1) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- **Conjecture 3.2 is false.** -/
theorem conjecture32_false : ¬ Conjecture32 := by
  intro h
  have h3 : IsPartition [0, 1 / 4, 1 / 2, 1] := by
    refine ⟨rfl, rfl, ?_⟩
    norm_num [List.pairwise_cons]
  have h2 : IsPartition [0, 1] := by
    refine ⟨rfl, rfl, ?_⟩
    norm_num [List.pairwise_cons]
  have := h _ _ h3 h2
  rw [three_cell_value, halves_values.2.2] at this
  norm_num at this

end HKTRefutation

#print axioms HKTRefutation.halves_values
#print axioms HKTRefutation.three_cell_value
#print axioms HKTRefutation.conjecture32_false
