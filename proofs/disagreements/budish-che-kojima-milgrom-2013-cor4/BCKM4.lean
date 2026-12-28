import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.SimpRw
import Mathlib.Tactic.Set
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Push

/-!
Budish, Che, Kojima and Milgrom, "Designing random allocation mechanisms: theory and applications",
American Economic Review 103(2) (2013), 585-623.

Statement concerned: Corollary 4 (p.613). General definitions first (pp.589-592, 612-613), then
`CorollaryFour` (the printed statement) and its negation, the sharpness of the constant 2, the
step from Theorem 9 to the bound with the sum of the two differences, and an equilibrium of the
generalized pseudo-market mechanism (pp.606-607) where the printed bound fails.
Theorem 9 is NOT proved here; where used it is an explicit hypothesis.
-/

set_option linter.unusedSectionVars false

namespace BCKM4

open Finset

/-! ## General definitions -/

section General

variable {N O : Type} [Fintype N] [DecidableEq N] [Fintype O] [DecidableEq O]

/- The row {i} × O and the column N × {a} (p.590). -/
def row (i : N) : Finset (N × O) := univ.image fun a => (i, a)
def column (a : O) : Finset (N × O) := univ.image fun i => (i, a)

/- p.592: "A constraint structure H is a hierarchy if, for every pair of elements S and S' in H, we
have S ⊂ S' or S' ⊂ S or S ∩ S' = ∅." -/
def IsHierarchy {α : Type} [DecidableEq α] (H : Finset (Finset α)) : Prop :=
  ∀ S ∈ H, ∀ S' ∈ H, S ⊆ S' ∨ S' ⊆ S ∨ Disjoint S S'

/- A finite economy: the two families H1, H2 of constraint sets, the floor and ceiling quotas
(integers, p.589), the expected assignment X (a real matrix, pp.590-591) and the values v_ia of the
additive utilities (p.612). -/
structure Economy (N O : Type) where
  H1 : Finset (Finset (N × O))
  H2 : Finset (Finset (N × O))
  lo : Finset (N × O) → ℤ
  hi : Finset (N × O) → ℤ
  X : N → O → ℝ
  v : N → O → ℝ

/- The environment of Section V, p.612: "the constraint structure H = H1 ∪ H2 is such that H1 is a
hierarchy composed of all rows and H2 is a hierarchy that includes all columns, and that an expected
assignment X satisfies given quotas associated with the constraint structure. Assume without loss of
generality that the row sum is an integer for each i." With p.589 ("We require that a constraint
structure include all singleton sets") and Definition 3 (H1 ∩ H2 = ∅). -/
structure SectionV (E : Economy N O) : Prop where
  hier1 : IsHierarchy E.H1
  hier2 : IsHierarchy E.H2
  disj : Disjoint E.H1 E.H2
  H1_rows : E.H1 = univ.image (row (O := O))
  columns : ∀ a : O, column a ∈ E.H2
  singletons : ∀ p : N × O, {p} ∈ E.H1 ∪ E.H2
  quotas : ∀ S ∈ E.H1 ∪ E.H2,
    (E.lo S : ℝ) ≤ ∑ p ∈ S, E.X p.1 p.2 ∧ ∑ p ∈ S, E.X p.1 p.2 ≤ (E.hi S : ℝ)
  row_integer : ∀ i, ∃ z : ℤ, ∑ a, E.X i a = (z : ℝ)

/- p.589: a pure assignment is an integer matrix; it is feasible if it respects every quota. -/
def Feasible (E : Economy N O) (Y : N → O → ℤ) : Prop :=
  ∀ S ∈ E.H1 ∪ E.H2, E.lo S ≤ ∑ p ∈ S, Y p.1 p.2 ∧ ∑ p ∈ S, Y p.1 p.2 ≤ E.hi S

/- Definition 1, p.591: "positive numbers λ_k that sum up to one and (pure) assignments X_k, each of
which is feasible under q, such that X = Σ λ_k X_k." A lottery implementing X. -/
structure Lottery (E : Economy N O) where
  K : ℕ
  w : Fin K → ℝ
  Y : Fin K → N → O → ℤ
  pos : ∀ k, 0 < w k
  sum_one : ∑ k, w k = 1
  feasible : ∀ k, Feasible E (Y k)
  mean : ∀ i a, E.X i a = ∑ k, w k * (Y k i a : ℝ)

/- p.612, additive utility: the utility of the bundle x with values v (also used for expected
bundles). -/
def util (v x : O → ℝ) : ℝ := ∑ a, v a * x a

/- The utility, with agent i's values, of agent j's bundle in the pure assignment Y. -/
def pureUtil (E : Economy N O) (i : N) (Y : N → O → ℤ) (j : N) : ℝ :=
  util (E.v i) fun a => (Y j a : ℝ)

/- p.613: "X satisfies ex ante equal treatment of equals if, for any pair of agents i and j whose
utility functions are identical, i and j are indifferent between x_i and x_j." -/
def EqualTreatment (E : Economy N O) : Prop :=
  ∀ i j, E.v i = E.v j → util (E.v i) (E.X i) = util (E.v i) (E.X j)

/- p.612: "max{v_ia - v_ib | a, b ∈ O, x_ia, x_ib ∉ Z}", the maximum single-unit utility
difference for agent i at X. The value 0 when no entry of the row is fractional is a convention of
this file (the paper's maximum is then over the empty set). -/
def Fractional (x : ℝ) : Prop := ¬ ∃ z : ℤ, x = (z : ℝ)

open Classical in
noncomputable def fracDiffs (E : Economy N O) (i : N) : Finset ℝ :=
  ((univ.filter fun a => Fractional (E.X i a)) ×ˢ (univ.filter fun a => Fractional (E.X i a))).image
    fun p => E.v i p.1 - E.v i p.2

noncomputable def maxDiff (E : Economy N O) (i : N) : ℝ :=
  if h : (fracDiffs E i).Nonempty then (fracDiffs E i).max' h else 0

/- The conclusion of Corollary 4 for the pair (i, j), one-sided: i's utility under her own pure
assignment minus her utility under j's. It is implied by the reading with an absolute value. -/
def BoundHolds (E : Economy N O) (L : Lottery E) (i j : N) : Prop :=
  ∀ k, pureUtil E i (L.Y k) i - pureUtil E i (L.Y k) j ≤ maxDiff E i

end General

/- Corollary 4, p.613: "Suppose that i and j have identical utility functions and a given expected
assignment X satisfies ex ante equal treatment of equals. Then there exists a lottery implementing X
such that, for any pure assignment used in the lottery, the difference between i's utility under her
pure assignment and her utility under j's pure assignment is at most her maximum single-unit utility
difference at X." -/
def CorollaryFour : Prop :=
  ∀ (N O : Type) [Fintype N] [DecidableEq N] [Fintype O] [DecidableEq O] (E : Economy N O) (i j : N),
    SectionV E → E.v i = E.v j → EqualTreatment E → ∃ L : Lottery E, BoundHolds E L i j

/- Theorem 9, p.612, parts (i) and (ii), as a proposition. It is used below only as a hypothesis. -/
def Theorem9Conclusion {N O : Type} [Fintype N] [DecidableEq N] [Fintype O] [DecidableEq O]
    (E : Economy N O) (L : Lottery E) (i : N) : Prop :=
  (∀ k k', |pureUtil E i (L.Y k) i - pureUtil E i (L.Y k') i| ≤ maxDiff E i) ∧
  (∀ k, |pureUtil E i (L.Y k) i - util (E.v i) (E.X i)| ≤ maxDiff E i)

def Theorem9 : Prop :=
  ∀ (N O : Type) [Fintype N] [DecidableEq N] [Fintype O] [DecidableEq O] (E : Economy N O),
    SectionV E → ∃ L : Lottery E, ∀ i, Theorem9Conclusion E L i

/-! ## The repair: the step from Theorem 9 -/

section Repair

variable {N O : Type} [Fintype N] [DecidableEq N] [Fintype O] [DecidableEq O]

/- If a lottery satisfies the conclusion of Theorem 9 for i and for j, the utilities (with the common
values) of their pure bundles differ by at most the sum of their maximum differences. -/
theorem repair_step (E : Economy N O) (L : Lottery E) (i j : N) (hv : E.v i = E.v j)
    (het : EqualTreatment E) (h9i : Theorem9Conclusion E L i) (h9j : Theorem9Conclusion E L j) :
    ∀ k, |pureUtil E i (L.Y k) i - pureUtil E i (L.Y k) j| ≤ maxDiff E i + maxDiff E j := by
  intro k
  have h1 := h9i.2 k
  have h2 := h9j.2 k
  have hu : util (E.v j) (E.X j) = util (E.v i) (E.X i) := by
    rw [← hv]; exact (het i j hv).symm
  have hp : pureUtil E j (L.Y k) j = pureUtil E i (L.Y k) j := by
    unfold pureUtil; rw [hv]
  rw [hp, hu] at h2
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/- The repaired corollary, with Theorem 9 as an explicit hypothesis; one lottery serves all pairs. -/
theorem repaired_corollary_of_Theorem9 (h9 : Theorem9) (E : Economy N O) (hE : SectionV E)
    (het : EqualTreatment E) :
    ∃ L : Lottery E, ∀ i j, E.v i = E.v j →
      ∀ k, |pureUtil E i (L.Y k) i - pureUtil E i (L.Y k) j| ≤ maxDiff E i + maxDiff E j := by
  obtain ⟨L, hL⟩ := h9 N O E hE
  exact ⟨L, fun i j hv => repair_step E L i j hv het (hL i) (hL j)⟩

end Repair

/-! ## Tools for the examples -/

section Tools

variable {N O : Type} [Fintype N] [DecidableEq N] [Fintype O] [DecidableEq O]

lemma maxDiff_eq (E : Economy N O) (i : N) (d : ℝ)
    (hex : ∃ a b, Fractional (E.X i a) ∧ Fractional (E.X i b) ∧ E.v i a - E.v i b = d)
    (hle : ∀ a b, Fractional (E.X i a) → Fractional (E.X i b) → E.v i a - E.v i b ≤ d) :
    maxDiff E i = d := by
  classical
  have hmem : d ∈ fracDiffs E i := by
    obtain ⟨a, b, ha, hb, h⟩ := hex
    simp only [fracDiffs, mem_image, mem_product, mem_filter, mem_univ, true_and]
    exact ⟨(a, b), ⟨ha, hb⟩, h⟩
  have hne : (fracDiffs E i).Nonempty := ⟨d, hmem⟩
  unfold maxDiff
  rw [dite_eq_left hne]
  apply le_antisymm
  · apply max'_le
    intro y hy
    simp only [fracDiffs, mem_image, mem_product, mem_filter, mem_univ, true_and] at hy
    obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, h⟩ := hy
    rw [← h]; exact hle a b ha hb
  · exact le_max' _ _ hmem

lemma fractional_of_mem_Ioo {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : Fractional x := by
  rintro ⟨z, rfl⟩
  have a : (0 : ℤ) < z := by exact_mod_cast h0
  have b : z < (1 : ℤ) := by exact_mod_cast h1
  omega

lemma not_fractional_zero : ¬ Fractional 0 := fun h => h ⟨0, by simp⟩
lemma not_fractional_one : ¬ Fractional 1 := fun h => h ⟨1, by simp⟩

/- A ceiling that is met in expectation is met by every pure assignment used. -/
lemma tight_hi {E : Economy N O} (L : Lottery E) (S : Finset (N × O)) (hS : S ∈ E.H1 ∪ E.H2)
    (h : ∑ p ∈ S, E.X p.1 p.2 = (E.hi S : ℝ)) (k : Fin L.K) :
    ∑ p ∈ S, L.Y k p.1 p.2 = E.hi S := by
  have hsum : ∑ k, L.w k * ((E.hi S : ℝ) - ∑ p ∈ S, (L.Y k p.1 p.2 : ℝ)) = 0 := by
    have : ∑ p ∈ S, E.X p.1 p.2 = ∑ k, L.w k * ∑ p ∈ S, (L.Y k p.1 p.2 : ℝ) := by
      simp_rw [L.mean, mul_sum]; exact sum_comm
    simp_rw [mul_sub]
    rw [sum_sub_distrib, ← sum_mul, L.sum_one, ← this, h]; ring
  have hnn : ∀ k ∈ (univ : Finset (Fin L.K)),
      0 ≤ L.w k * ((E.hi S : ℝ) - ∑ p ∈ S, (L.Y k p.1 p.2 : ℝ)) := by
    intro k _
    apply mul_nonneg (L.pos k).le
    have := (L.feasible k S hS).2
    have : ∑ p ∈ S, (L.Y k p.1 p.2 : ℝ) ≤ (E.hi S : ℝ) := by exact_mod_cast this
    linarith
  have h0 := (sum_eq_zero_iff_of_nonneg hnn).1 hsum k (mem_univ _)
  rcases mul_eq_zero.1 h0 with hw | hd
  · exact absurd hw (L.pos k).ne'
  · have : ∑ p ∈ S, (L.Y k p.1 p.2 : ℝ) = (E.hi S : ℝ) := by linarith
    exact_mod_cast this

/- A zero entry is zero in every pure assignment used (entries of pure assignments are >= 0). -/
lemma zero_entry {E : Economy N O} (L : Lottery E) (i : N) (a : O) (h : E.X i a = 0)
    (hnn : ∀ k, 0 ≤ L.Y k i a) (k : Fin L.K) : L.Y k i a = 0 := by
  have hsum : ∑ k, L.w k * (L.Y k i a : ℝ) = 0 := by rw [← L.mean, h]
  have h0 := (sum_eq_zero_iff_of_nonneg (fun k _ =>
    mul_nonneg (L.pos k).le (by exact_mod_cast hnn k))).1 hsum k (mem_univ _)
  rcases mul_eq_zero.1 h0 with hw | hd
  · exact absurd hw (L.pos k).ne'
  · exact_mod_cast hd

/- If only the pure assignments Y1, Y2 can be used and they differ in the entry (i, a), the weight
of Y1 is X_ia. -/
lemma weight_of {E : Economy N O} (L : Lottery E) (Y1 Y2 : N → O → ℤ)
    (h : ∀ k, L.Y k = Y1 ∨ L.Y k = Y2) (i : N) (a : O) (h1 : Y1 i a = 1) (h2 : Y2 i a = 0) :
    ∑ k ∈ univ.filter (fun k => L.Y k = Y1), L.w k = E.X i a := by
  rw [L.mean, sum_filter]
  refine sum_congr rfl fun k _ => ?_
  split_ifs with hk
  · rw [hk, h1]; simp
  · rcases h k with h' | h'
    · exact absurd h' hk
    · rw [h', h2]; simp

lemma used_of {E : Economy N O} (L : Lottery E) (Y1 : N → O → ℤ) (t : ℝ) (ht : 0 < t)
    (h : ∑ k ∈ univ.filter (fun k => L.Y k = Y1), L.w k = t) : ∃ k, L.Y k = Y1 := by
  by_contra hc
  rw [filter_false_of_mem (fun k _ hk => hc ⟨k, hk⟩), sum_empty] at h
  linarith

/-! ### Economies with row capacities, unit columns and unit singletons, all floors 0 -/

def mkEconomy (cap : N → ℤ) (X v : N → O → ℝ) : Economy N O where
  H1 := univ.image (row (O := O))
  H2 := univ.image (column (N := N)) ∪ univ.image (fun p : N × O => ({p} : Finset (N × O)))
  lo := fun _ => 0
  hi := fun S =>
    if (univ.filter fun i : N => row (O := O) i = S).Nonempty then
      ∑ i ∈ univ.filter (fun i : N => row (O := O) i = S), cap i
    else 1
  X := X
  v := v

lemma card_row (i : N) : (row (O := O) i).card = Fintype.card O := by
  rw [row, card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2), card_univ]

lemma card_column (a : O) : (column (N := N) a).card = Fintype.card N := by
  rw [column, card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), card_univ]

lemma sum_row {M : Type*} [AddCommMonoid M] (f : N → O → M) (i : N) :
    ∑ p ∈ row i, f p.1 p.2 = ∑ a, f i a := by
  rw [row, sum_image (fun a _ b _ h => (Prod.mk.inj h).2)]

lemma sum_column {M : Type*} [AddCommMonoid M] (f : N → O → M) (a : O) :
    ∑ p ∈ column a, f p.1 p.2 = ∑ i, f i a := by
  rw [column, sum_image (fun a _ b _ h => (Prod.mk.inj h).1)]

variable [Nonempty O]

lemma row_injective : Function.Injective (row (N := N) (O := O)) := by
  intro i j h
  have : (i, Classical.arbitrary O) ∈ row (O := O) j := by
    rw [← h]; simp [row]
  simp only [row, mem_image, mem_univ, true_and, Prod.mk.injEq] at this
  obtain ⟨_, h, _⟩ := this
  exact h.symm

lemma hi_row (cap : N → ℤ) (X v : N → O → ℝ) (i : N) : (mkEconomy cap X v).hi (row i) = cap i := by
  have : univ.filter (fun j : N => row (O := O) j = row i) = {i} := by
    ext j; simp [row_injective.eq_iff]
  simp [mkEconomy, this]

lemma hi_not_row (cap : N → ℤ) (X v : N → O → ℝ) (S : Finset (N × O))
    (h : S.card ≠ Fintype.card O) : (mkEconomy cap X v).hi S = 1 := by
  have : univ.filter (fun j : N => row (O := O) j = S) = ∅ := by
    refine filter_false_of_mem fun j _ hj => h ?_
    rw [← hj, card_row]
  simp [mkEconomy, this]

/- Conditions under which `mkEconomy` is an economy of Section V. -/
lemma sectionV_mk (cap : N → ℤ) (X v : N → O → ℝ)
    (hO : Fintype.card O ≠ 1) (hNO : Fintype.card N ≠ Fintype.card O)
    (hX : ∀ i a, 0 ≤ X i a ∧ X i a ≤ 1)
    (hrow : ∀ i, ∑ a, X i a ≤ (cap i : ℝ)) (hcol : ∀ a, ∑ i, X i a ≤ 1)
    (hint : ∀ i, ∃ z : ℤ, ∑ a, X i a = (z : ℝ)) : SectionV (mkEconomy cap X v) := by
  have h1O : (1 : ℕ) ≠ Fintype.card O := Ne.symm hO
  refine ⟨?_, ?_, ?_, rfl, ?_, ?_, ?_, hint⟩
  · intro S hS S' hS'
    simp only [mkEconomy, mem_image, mem_univ, true_and] at hS hS'
    obtain ⟨i, rfl⟩ := hS
    obtain ⟨j, rfl⟩ := hS'
    by_cases h : i = j
    · exact Or.inl (h ▸ Finset.Subset.refl _)
    · refine Or.inr (Or.inr (disjoint_left.2 fun p hp hq => h ?_))
      simp only [row, mem_image, mem_univ, true_and] at hp hq
      obtain ⟨a, rfl⟩ := hp
      obtain ⟨b, hb⟩ := hq
      exact (Prod.mk.inj hb).1.symm
  · intro S hS S' hS'
    simp only [mkEconomy, mem_union, mem_image, mem_univ, true_and] at hS hS'
    rcases hS with ⟨a, rfl⟩ | ⟨p, rfl⟩
    · rcases hS' with ⟨b, rfl⟩ | ⟨q, rfl⟩
      · by_cases h : a = b
        · exact Or.inl (h ▸ Finset.Subset.refl _)
        · refine Or.inr (Or.inr (disjoint_left.2 fun p hp hq => h ?_))
          simp only [column, mem_image, mem_univ, true_and] at hp hq
          obtain ⟨i, rfl⟩ := hp
          obtain ⟨j, hj⟩ := hq
          exact (Prod.mk.inj hj).2.symm
      · by_cases h : q ∈ column (N := N) a
        · exact Or.inr (Or.inl (singleton_subset_iff.2 h))
        · exact Or.inr (Or.inr (disjoint_singleton_right.2 h))
    · rcases hS' with ⟨b, rfl⟩ | ⟨q, rfl⟩
      · by_cases h : p ∈ column (N := N) b
        · exact Or.inl (singleton_subset_iff.2 h)
        · exact Or.inr (Or.inr (disjoint_singleton_left.2 h))
      · by_cases h : p = q
        · exact Or.inl (h ▸ Finset.Subset.refl _)
        · exact Or.inr (Or.inr (disjoint_singleton.2 h))
  · refine disjoint_left.2 fun S hS hS' => ?_
    simp only [mkEconomy, mem_union, mem_image, mem_univ, true_and] at hS hS'
    obtain ⟨i, rfl⟩ := hS
    rcases hS' with ⟨a, h⟩ | ⟨p, h⟩
    · exact hNO (by rw [← card_column (N := N) a, h, card_row])
    · exact h1O (by rw [← card_singleton p, h, card_row])
  · intro a
    exact mem_union_left _ (mem_image_of_mem _ (mem_univ a))
  · intro p
    exact mem_union_right _ (mem_union_right _ (mem_image_of_mem _ (mem_univ p)))
  · intro S hS
    simp only [mkEconomy, mem_union, mem_image, mem_univ, true_and] at hS
    have hlo : ((mkEconomy cap X v).lo S : ℝ) = 0 := by simp [mkEconomy]
    have hXe : (mkEconomy cap X v).X = X := rfl
    rw [hlo, hXe]
    refine ⟨sum_nonneg fun p _ => (hX p.1 p.2).1, ?_⟩
    rcases hS with ⟨i, rfl⟩ | ⟨a, rfl⟩ | ⟨p, rfl⟩
    · rw [hi_row, sum_row]; exact hrow i
    · rw [hi_not_row cap X v _ (by rw [card_column]; exact hNO), sum_column]
      simpa using hcol a
    · rw [hi_not_row cap X v _ (by rw [card_singleton]; exact h1O), sum_singleton]
      simpa using (hX p.1 p.2).2

lemma feasible_mk (cap : N → ℤ) (X v : N → O → ℝ)
    (hO : Fintype.card O ≠ 1) (hNO : Fintype.card N ≠ Fintype.card O) (Y : N → O → ℤ)
    (hY : ∀ i a, 0 ≤ Y i a ∧ Y i a ≤ 1)
    (hrow : ∀ i, ∑ a, Y i a ≤ cap i) (hcol : ∀ a, ∑ i, Y i a ≤ 1) :
    Feasible (mkEconomy cap X v) Y := by
  intro S hS
  simp only [mkEconomy, mem_union, mem_image, mem_univ, true_and] at hS
  refine ⟨sum_nonneg fun p _ => (hY p.1 p.2).1, ?_⟩
  rcases hS with ⟨i, rfl⟩ | ⟨a, rfl⟩ | ⟨p, rfl⟩
  · rw [hi_row, sum_row]; exact hrow i
  · rw [hi_not_row cap X v _ (by rw [card_column]; exact hNO), sum_column]; exact hcol a
  · rw [hi_not_row cap X v _ (by rw [card_singleton]; exact Ne.symm hO), sum_singleton]
    exact (hY p.1 p.2).2

/- What every lottery implementing X must do in an economy `mkEconomy`. -/
lemma forced {cap : N → ℤ} {X v : N → O → ℝ}
    (hO : Fintype.card O ≠ 1) (hNO : Fintype.card N ≠ Fintype.card O)
    (L : Lottery (mkEconomy cap X v)) (k : Fin L.K) :
    (∀ i a, 0 ≤ L.Y k i a ∧ L.Y k i a ≤ 1) ∧
    (∀ i a, X i a = 0 → L.Y k i a = 0) ∧
    (∀ i a, X i a = 1 → L.Y k i a = 1) ∧
    (∀ i, ∑ a, X i a = (cap i : ℝ) → ∑ a, L.Y k i a = cap i) ∧
    (∀ a, ∑ i, X i a = 1 → ∑ i, L.Y k i a = 1) := by
  have hs : ∀ p : N × O, {p} ∈ (mkEconomy cap X v).H1 ∪ (mkEconomy cap X v).H2 := fun p =>
    mem_union_right _ (mem_union_right _ (mem_image_of_mem _ (mem_univ p)))
  have h1 : ∀ p : N × O, (mkEconomy cap X v).hi {p} = 1 := fun p =>
    hi_not_row cap X v _ (by rw [card_singleton]; exact Ne.symm hO)
  have hb : ∀ (k : Fin L.K) i a, 0 ≤ L.Y k i a ∧ L.Y k i a ≤ 1 := by
    intro k i a
    have := L.feasible k {(i, a)} (hs (i, a))
    rw [h1, sum_singleton] at this
    exact this
  refine ⟨hb k, fun i a h => zero_entry L i a h (fun k => (hb k i a).1) k, ?_, ?_, ?_⟩
  · intro i a h
    have := tight_hi L {(i, a)} (hs (i, a)) (by rw [h1, sum_singleton]; simpa [mkEconomy] using h) k
    rwa [h1, sum_singleton] at this
  · intro i h
    have := tight_hi L (row i)
      (mem_union_left _ (mem_image_of_mem _ (mem_univ i)))
      (by rw [hi_row, sum_row]; exact h) k
    rwa [hi_row, sum_row] at this
  · intro a h
    have hc : (mkEconomy cap X v).hi (column a) = 1 :=
      hi_not_row cap X v _ (by rw [card_column]; exact hNO)
    have := tight_hi L (column a)
      (mem_union_right _ (mem_union_left _ (mem_image_of_mem _ (mem_univ a))))
      (by rw [hc, sum_column]; simpa [mkEconomy] using h) k
    rwa [hc, sum_column] at this

end Tools

/-! ## The example, with the parameter e; the case of the summary is e = 1/10

Agents 0 = i, 1 = k, 2 = l, 3 = j. Objects 0 = a, 1 = c, 2 = d, 3 = f, 4 = g. -/

def exX (e : ℝ) : Fin 4 → Fin 5 → ℝ :=
  ![![e, 0, 1 - e, 0, 0],
    ![1 - e, 0, 0, e, 0],
    ![0, 0, 0, 1 - e, e],
    ![0, e, 0, 0, 1 - e]]

def exv (e : ℝ) : Fin 4 → Fin 5 → ℝ :=
  ![![2 - e, e, 1 - e, 0, 1 + e],
    ![0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0],
    ![2 - e, e, 1 - e, 0, 1 + e]]

def ex (e : ℝ) : Economy (Fin 4) (Fin 5) := mkEconomy (fun _ => 1) (exX e) (exv e)

/- i gets a, k gets f, l gets g, j gets c. -/
def Y1 : Fin 4 → Fin 5 → ℤ :=
  ![![1, 0, 0, 0, 0], ![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1], ![0, 1, 0, 0, 0]]
/- i gets d, k gets a, l gets f, j gets g. -/
def Y2 : Fin 4 → Fin 5 → ℤ :=
  ![![0, 0, 1, 0, 0], ![1, 0, 0, 0, 0], ![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1]]

section Ex

variable {e : ℝ}

lemma ex_X : (ex e).X = exX e := rfl
lemma ex_v : (ex e).v = exv e := rfl

lemma ex_sectionV (h0 : 0 < e) (h1 : e < 1) : SectionV (ex e) := by
  have hr : ∀ i : Fin 4, ∑ a, exX e i a = 1 := by
    intro i; fin_cases i <;> simp [exX, Fin.sum_univ_five]
  apply sectionV_mk
  · simp
  · simp
  · intro i a
    fin_cases i <;> fin_cases a <;> simp [exX] <;> constructor <;> linarith
  · intro i; rw [hr i]; simp
  · intro a
    fin_cases a <;> simp [exX, Fin.sum_univ_four] <;> linarith
  · intro i; exact ⟨1, by rw [hr i]; simp⟩

lemma ex_identical : (ex e).v 0 = (ex e).v 3 := rfl

lemma ex_util_i : util (exv e 0) (exX e 0) = 1 := by
  simp [util, exv, exX, Fin.sum_univ_five]; ring
lemma ex_util_j : util (exv e 0) (exX e 3) = 1 := by
  simp [util, exv, exX, Fin.sum_univ_five]; ring

lemma ex_equalTreatment : EqualTreatment (ex e) := by
  intro i j h
  rw [ex_v] at h ⊢
  rw [ex_X]
  have h' := congrFun h 1
  have h'' := congrFun h 4
  have key : ∀ m : Fin 4, util (exv e 0) (exX e 0) = 1 ∧ util (exv e 0) (exX e 3) = 1 :=
    fun _ => ⟨ex_util_i, ex_util_j⟩
  have hz : ∀ x : Fin 5 → ℝ, util (exv e 1) x = 0 := by
    intro x; simp [util, exv, Fin.sum_univ_five]
  have hz2 : ∀ x : Fin 5 → ℝ, util (exv e 2) x = 0 := by
    intro x; simp [util, exv, Fin.sum_univ_five]
  have h30 : exv e 3 = exv e 0 := rfl
  have nz : ∀ m n : Fin 4, (m = 0 ∨ m = 3) → (n = 1 ∨ n = 2) → exv e m ≠ exv e n := by
    intro m n hm hn hc
    have a1 := congrFun hc 1
    have a4 := congrFun hc 4
    rcases hm with rfl | rfl <;> rcases hn with rfl | rfl <;> simp [exv] at a1 a4 <;> linarith
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h ⊢
  all_goals
    first
      | (rw [hz, hz])
      | (rw [hz2, hz2])
      | (rw [h30, ex_util_i, ex_util_j])
      | (rw [ex_util_i, ex_util_j])
      | exact absurd h (nz _ _ (by decide) (by decide))

lemma ex_fractional (h0 : 0 < e) (h1 : e < 1) :
    (∀ a, Fractional (exX e 0 a) ↔ a = 0 ∨ a = 2) ∧
    (∀ a, Fractional (exX e 3 a) ↔ a = 1 ∨ a = 4) := by
  have fe : Fractional e := fractional_of_mem_Ioo h0 h1
  have fe' : Fractional (1 - e) := fractional_of_mem_Ioo (by linarith) (by linarith)
  constructor <;> intro a <;> fin_cases a <;> simp [exX, fe, fe', not_fractional_zero]

lemma ex_maxDiff_i (h0 : 0 < e) (h1 : e < 1) : maxDiff (ex e) 0 = 1 := by
  obtain ⟨f, _⟩ := ex_fractional h0 h1
  apply maxDiff_eq
  · refine ⟨0, 2, (f 0).2 (by simp), (f 2).2 (by simp), ?_⟩
    simp [ex_v, exv]; ring
  · intro a b ha hb
    rcases (f _).1 ha with rfl | rfl <;> rcases (f _).1 hb with rfl | rfl <;>
      simp [ex_v, exv] <;> linarith

lemma ex_maxDiff_j (h0 : 0 < e) (h1 : e < 1) : maxDiff (ex e) 3 = 1 := by
  obtain ⟨_, f⟩ := ex_fractional h0 h1
  apply maxDiff_eq
  · refine ⟨4, 1, (f 4).2 (by simp), (f 1).2 (by simp), ?_⟩
    simp [ex_v, exv]
  · intro a b ha hb
    rcases (f _).1 ha with rfl | rfl <;> rcases (f _).1 hb with rfl | rfl <;>
      simp [ex_v, exv] <;> linarith

/- Every pure assignment used in any lottery implementing X is Y1 or Y2. -/
lemma ex_forced (h0 : 0 < e) (h1 : e < 1) (L : Lottery (ex e)) (k : Fin L.K) :
    L.Y k = Y1 ∨ L.Y k = Y2 := by
  obtain ⟨hb, hz, _, hr, hc⟩ := forced (cap := fun _ => 1) (X := exX e) (v := exv e)
    (by simp) (by simp) L k
  have hr' : ∀ i : Fin 4, ∑ a, L.Y k i a = 1 := by
    intro i; apply hr; fin_cases i <;> simp [exX, Fin.sum_univ_five]
  have c0 := hc 0 (by simp [exX, Fin.sum_univ_four])
  have c3 := hc 3 (by simp [exX, Fin.sum_univ_four])
  have c4 := hc 4 (by simp [exX, Fin.sum_univ_four])
  have r0 := hr' 0
  have r1 := hr' 1
  have r2 := hr' 2
  have r3 := hr' 3
  have z01 : L.Y k 0 1 = 0 := hz _ _ (by simp [exX])
  have z03 : L.Y k 0 3 = 0 := hz _ _ (by simp [exX])
  have z04 : L.Y k 0 4 = 0 := hz _ _ (by simp [exX])
  have z11 : L.Y k 1 1 = 0 := hz _ _ (by simp [exX])
  have z12 : L.Y k 1 2 = 0 := hz _ _ (by simp [exX])
  have z14 : L.Y k 1 4 = 0 := hz _ _ (by simp [exX])
  have z20 : L.Y k 2 0 = 0 := hz _ _ (by simp [exX])
  have z21 : L.Y k 2 1 = 0 := hz _ _ (by simp [exX])
  have z22 : L.Y k 2 2 = 0 := hz _ _ (by simp [exX])
  have z30 : L.Y k 3 0 = 0 := hz _ _ (by simp [exX])
  have z32 : L.Y k 3 2 = 0 := hz _ _ (by simp [exX])
  have z33 : L.Y k 3 3 = 0 := hz _ _ (by simp [exX])
  simp only [Fin.sum_univ_five, Fin.sum_univ_four] at r0 r1 r2 r3 c0 c3 c4
  have b00 := hb 0 0
  rcases (show L.Y k 0 0 = 1 ∨ L.Y k 0 0 = 0 by omega) with h | h
  · left
    funext i a
    fin_cases i <;> fin_cases a <;> simp [Y1] <;> omega
  · right
    funext i a
    fin_cases i <;> fin_cases a <;> simp [Y2] <;> omega

/- The lottery exists (so nothing below is vacuous). -/
def exLottery (h0 : 0 < e) (h1 : e < 1) : Lottery (ex e) where
  K := 2
  w := ![e, 1 - e]
  Y := ![Y1, Y2]
  pos := by intro k; fin_cases k <;> simp <;> linarith
  sum_one := by simp [Fin.sum_univ_two]
  feasible := by
    intro k
    apply feasible_mk
    · simp
    · simp
    · fin_cases k <;> decide
    · fin_cases k <;> decide
    · fin_cases k <;> decide
  mean := by
    intro i a
    fin_cases i <;> fin_cases a <;> simp [ex_X, exX, Y1, Y2, Fin.sum_univ_two]

lemma ex_diff_Y1 : pureUtil (ex e) 0 Y1 0 - pureUtil (ex e) 0 Y1 3 = 2 - 2 * e := by
  simp [pureUtil, util, ex_v, exv, Y1, Fin.sum_univ_five]; ring

/- In every lottery implementing X the assignment Y1 has total weight e, and so is used. -/
theorem ex_every_lottery (h0 : 0 < e) (h1 : e < 1) (L : Lottery (ex e)) :
    (∀ k, L.Y k = Y1 ∨ L.Y k = Y2) ∧
    ∑ k ∈ univ.filter (fun k => L.Y k = Y1), L.w k = e ∧
    ∃ k, pureUtil (ex e) 0 (L.Y k) 0 - pureUtil (ex e) 0 (L.Y k) 3 = 2 - 2 * e := by
  have hf := ex_forced h0 h1 L
  have hw := weight_of L Y1 Y2 hf 0 0 (by decide) (by decide)
  have hx : (ex e).X 0 0 = e := by simp [ex_X, exX]
  rw [hx] at hw
  obtain ⟨k, hk⟩ := used_of L Y1 e h0 hw
  exact ⟨hf, hw, k, by rw [hk]; exact ex_diff_Y1⟩

end Ex

/-! ## Main results -/

/- The example: all assumptions hold, both maximum differences equal 1, a lottery exists, and
in every lottery implementing X some pure assignment used has difference 9/5. -/
theorem counterexample :
    SectionV (ex (1 / 10)) ∧ (ex (1 / 10)).v 0 = (ex (1 / 10)).v 3 ∧
    EqualTreatment (ex (1 / 10)) ∧ maxDiff (ex (1 / 10)) 0 = 1 ∧ maxDiff (ex (1 / 10)) 3 = 1 ∧
    Nonempty (Lottery (ex (1 / 10))) ∧
    ∀ L : Lottery (ex (1 / 10)),
      ∑ k ∈ univ.filter (fun k => L.Y k = Y1), L.w k = 1 / 10 ∧
      ∃ k, pureUtil (ex (1 / 10)) 0 (L.Y k) 0 - pureUtil (ex (1 / 10)) 0 (L.Y k) 3 = 9 / 5 := by
  have h0 : (0 : ℝ) < 1 / 10 := by norm_num
  have h1 : (1 / 10 : ℝ) < 1 := by norm_num
  refine ⟨ex_sectionV h0 h1, ex_identical, ex_equalTreatment, ex_maxDiff_i h0 h1,
    ex_maxDiff_j h0 h1, ⟨exLottery h0 h1⟩, fun L => ?_⟩
  obtain ⟨_, hw, k, hk⟩ := ex_every_lottery h0 h1 L
  exact ⟨hw, k, by rw [hk]; norm_num⟩

theorem corollaryFour_false : ¬ CorollaryFour := by
  intro h
  obtain ⟨hV, hv, het, hi, _, _, hall⟩ := counterexample
  obtain ⟨L, hL⟩ := h (Fin 4) (Fin 5) (ex (1 / 10)) 0 3 hV hv het
  obtain ⟨_, k, hk⟩ := hall L
  have := hL k
  rw [hk, hi] at this
  norm_num at this

/- Sharpness: no constant below 2 can replace 1, even though both maximum differences are equal. -/
theorem sharpness (c : ℝ) (hc : c < 2) :
    ∃ E : Economy (Fin 4) (Fin 5), SectionV E ∧ E.v 0 = E.v 3 ∧ EqualTreatment E ∧
      maxDiff E 0 = 1 ∧ maxDiff E 3 = 1 ∧ Nonempty (Lottery E) ∧
      ∀ L : Lottery E, ∃ k,
        pureUtil E 0 (L.Y k) 0 - pureUtil E 0 (L.Y k) 3 > c * maxDiff E 0 := by
  set e := min ((2 - c) / 4) (1 / 10) with he
  have h0 : 0 < e := lt_min (by linarith) (by norm_num)
  have h1 : e < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have h2 : e ≤ (2 - c) / 4 := min_le_left _ _
  refine ⟨ex e, ex_sectionV h0 h1, ex_identical, ex_equalTreatment, ex_maxDiff_i h0 h1,
    ex_maxDiff_j h0 h1, ⟨exLottery h0 h1⟩, fun L => ?_⟩
  obtain ⟨_, _, k, hk⟩ := ex_every_lottery h0 h1 L
  refine ⟨k, ?_⟩
  rw [hk, ex_maxDiff_i h0 h1]
  linarith

/- Consistency check of the hypothesis of the repair: in the example the lottery does satisfy the
conclusion of Theorem 9 for every agent. -/
theorem ex_theorem9_holds :
    ∀ i, Theorem9Conclusion (ex (1 / 10)) (exLottery (by norm_num) (by norm_num)) i := by
  intro i
  have h0 : (0 : ℝ) < 1 / 10 := by norm_num
  have h1 : (1 / 10 : ℝ) < 1 := by norm_num
  have zero : ∀ m : Fin 4, m = 1 ∨ m = 2 → maxDiff (ex (1 / 10)) m = 0 := by
    intro m hm
    have hv : ∀ a, (ex (1 / 10)).v m a = 0 := by
      intro a; rcases hm with rfl | rfl <;> fin_cases a <;> simp [ex_v, exv]
    have fe : Fractional (1 / 10 : ℝ) := fractional_of_mem_Ioo h0 h1
    apply maxDiff_eq
    · have : ∃ a, Fractional ((ex (1 / 10)).X m a) := by
        refine ⟨3, ?_⟩
        rcases hm with rfl | rfl <;> simp [ex_X, exX]
        · simpa using fe
        · exact fractional_of_mem_Ioo (by norm_num) (by norm_num)
      obtain ⟨a, ha⟩ := this
      exact ⟨a, a, ha, ha, by simp⟩
    · intro a b _ _
      rw [hv a, hv b, sub_zero]
  have z : ∀ (m : Fin 4) (Y : Fin 4 → Fin 5 → ℤ), m = 1 ∨ m = 2 →
      pureUtil (ex (1 / 10)) m Y m = 0 ∧
        util ((ex (1 / 10)).v m) ((ex (1 / 10)).X m) = 0 := by
    intro m Y hm
    rcases hm with rfl | rfl <;> simp [pureUtil, util, ex_v, exv, Fin.sum_univ_five]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  case «1» | «2» =>
    all_goals
      constructor
      · intro k k'
        rw [(z _ _ (by decide)).1, (z _ _ (by decide)).1, zero _ (by decide)]; simp
      · intro k
        rw [(z _ Y1 (by decide)).2, (z _ _ (by decide)).1, zero _ (by decide)]; simp
  · rw [Theorem9Conclusion, ex_maxDiff_i h0 h1, ex_v, ex_X, ex_util_i]
    constructor
    · intro k k'
      change Fin 2 at k k'
      fin_cases k <;> fin_cases k' <;>
        simp [exLottery, pureUtil, util, ex_v, exv, Y1, Y2, Fin.sum_univ_five] <;> norm_num [abs_le]
    · intro k
      change Fin 2 at k
      fin_cases k <;>
        simp [exLottery, pureUtil, util, ex_v, exv, Y1, Y2, Fin.sum_univ_five] <;> norm_num [abs_le]
  · have hj : util (exv (1 / 10) 3) (exX (1 / 10) 3) = 1 := ex_util_j
    rw [Theorem9Conclusion, ex_maxDiff_j h0 h1, ex_v, ex_X, hj]
    constructor
    · intro k k'
      change Fin 2 at k k'
      fin_cases k <;> fin_cases k' <;>
        simp [exLottery, pureUtil, util, ex_v, exv, Y1, Y2, Fin.sum_univ_five] <;> norm_num [abs_le]
    · intro k
      change Fin 2 at k
      fin_cases k <;>
        simp [exLottery, pureUtil, util, ex_v, exv, Y1, Y2, Fin.sum_univ_five] <;> norm_num [abs_le]

/-! ## The generalized pseudo-market mechanism (Section IV, pp.606-608) -/

section Market

variable {N O : Type} [Fintype N] [DecidableEq N] [Fintype O] [DecidableEq O]

/- p.606: capacities q_a of the objects; for each agent a hierarchy H i of subsets of the objects
(her row, subrows and singletons) with ceilings; all floors are zero; values v_ia; equal budget B
(p.607); prices p and expected assignment X. -/
structure Market (N O : Type) where
  cap : O → ℤ
  H : N → Finset (Finset O)
  ceil : N → Finset O → ℤ
  v : N → O → ℝ
  B : ℝ
  p : O → ℝ
  X : N → O → ℝ

structure MarketStructure (M : Market N O) : Prop where
  hier : ∀ i, IsHierarchy (M.H i)
  has_row : ∀ i, univ ∈ M.H i
  has_singletons : ∀ i a, {a} ∈ M.H i ∧ M.ceil i {a} = 1

/- The set of expected consumption bundles of agent i (p.607). -/
def Bundle (M : Market N O) (i : N) (x : O → ℝ) : Prop :=
  ∀ S ∈ M.H i, 0 ≤ ∑ a ∈ S, x a ∧ ∑ a ∈ S, x a ≤ (M.ceil i S : ℝ)

def PureBundle (M : Market N O) (i : N) (x : O → ℤ) : Prop :=
  ∀ S ∈ M.H i, 0 ≤ ∑ a ∈ S, x a ∧ ∑ a ∈ S, x a ≤ M.ceil i S

def cost (p x : O → ℝ) : ℝ := ∑ a, p a * x a

/- p.607, (ii): nonnegative prices, each agent maximises utility over her bundles subject to
p.x <= B, demand does not exceed capacity, and a price is positive only if capacity is exhausted. -/
structure IsEquilibrium (M : Market N O) : Prop where
  budget_pos : 0 < M.B
  price_nonneg : ∀ a, 0 ≤ M.p a
  feasible : ∀ i, Bundle M i (M.X i)
  affordable : ∀ i, cost M.p (M.X i) ≤ M.B
  optimal : ∀ i y, Bundle M i y → cost M.p y ≤ M.B → util (M.v i) y ≤ util (M.v i) (M.X i)
  supply : ∀ a, ∑ i, M.X i a ≤ (M.cap a : ℝ)
  slack : ∀ a, ∑ i, M.X i a < (M.cap a : ℝ) → M.p a = 0

/- p.608: "each agent's bliss point is unique": a unique pure bundle maximises utility. -/
def UniqueBliss (M : Market N O) : Prop :=
  ∀ i, ∃! x : O → ℤ, PureBundle M i x ∧
    ∀ y, PureBundle M i y → util (M.v i) (fun a => (y a : ℝ)) ≤ util (M.v i) (fun a => (x a : ℝ))

end Market

/-! ### The equilibrium of the example

Agents 0 = i, 1 = j, 2 = k, 3 = l, 4 = m, 5 = o. Objects 0 = a, 1 = c, 2 = d, 3 = f, 4 = g,
5 = h_l, 6 = h_m, 7 = h_o. -/

noncomputable def mX : Fin 6 → Fin 8 → ℝ :=
  ![![2/5, 0, 3/5, 0, 0, 0, 0, 0],
    ![0, 2/5, 0, 0, 3/5, 0, 0, 0],
    ![3/5, 0, 0, 2/5, 0, 0, 0, 0],
    ![0, 0, 0, 3/5, 2/5, 1, 0, 0],
    ![0, 0, 2/5, 0, 0, 0, 1, 0],
    ![0, 3/5, 0, 0, 0, 0, 0, 1]]

noncomputable def mv : Fin 6 → Fin 8 → ℝ :=
  ![![8/5, 2/5, 3/5, 0, 7/5, 0, 0, 0],
    ![8/5, 2/5, 3/5, 0, 7/5, 0, 0, 0],
    ![8/5, 0, 0, 1/10, 0, 0, 0, 0],
    ![0, 0, 0, 1/10, 7/5, 19/50, 0, 0],
    ![0, 0, 3/5, 0, 0, 0, 19/25, 0],
    ![0, 2/5, 0, 0, 0, 0, 0, 19/25]]

noncomputable def mp : Fin 8 → ℝ := ![8/5, 2/5, 3/5, 1/10, 7/5, 19/50, 19/25, 19/25]

def mcap : Fin 6 → ℤ := ![1, 1, 1, 2, 2, 2]

/- Each agent's constraints: the row and the singletons. -/
noncomputable def market : Market (Fin 6) (Fin 8) where
  cap := fun _ => 1
  H := fun _ => insert univ (univ.image fun a => {a})
  ceil := fun i S => if S = univ then mcap i else 1
  v := mv
  B := 1
  p := mp
  X := mX

lemma singleton_ne_univ (a : Fin 8) : ({a} : Finset (Fin 8)) ≠ univ := by
  intro h
  have := congrArg card h
  simp at this

lemma bundle_iff (i : Fin 6) (x : Fin 8 → ℝ) :
    Bundle market i x ↔ (∀ a, 0 ≤ x a ∧ x a ≤ 1) ∧ ∑ a, x a ≤ (mcap i : ℝ) := by
  constructor
  · intro h
    refine ⟨fun a => ?_, ?_⟩
    · have := h {a} (by simp [market])
      simpa [market, singleton_ne_univ] using this
    · have := (h univ (by simp [market])).2
      simpa [market] using this
  · rintro ⟨h1, h2⟩ S hS
    simp only [market, mem_insert, mem_image, mem_univ, true_and] at hS
    rcases hS with rfl | ⟨a, rfl⟩
    · exact ⟨sum_nonneg fun a _ => (h1 a).1, by simpa [market] using h2⟩
    · simpa [market, singleton_ne_univ] using h1 a

lemma pureBundle_iff (i : Fin 6) (x : Fin 8 → ℤ) :
    PureBundle market i x ↔ (∀ a, 0 ≤ x a ∧ x a ≤ 1) ∧ ∑ a, x a ≤ mcap i := by
  constructor
  · intro h
    refine ⟨fun a => ?_, ?_⟩
    · have := h {a} (by simp [market])
      simpa [market, singleton_ne_univ] using this
    · have := (h univ (by simp [market])).2
      simpa [market] using this
  · rintro ⟨h1, h2⟩ S hS
    simp only [market, mem_insert, mem_image, mem_univ, true_and] at hS
    rcases hS with rfl | ⟨a, rfl⟩
    · exact ⟨sum_nonneg fun a _ => (h1 a).1, by simpa [market] using h2⟩
    · simpa [market, singleton_ne_univ] using h1 a

lemma market_structure : MarketStructure market := by
  refine ⟨fun i => ?_, fun i => by simp [market], fun i a => by simp [market, singleton_ne_univ]⟩
  intro S hS S' hS'
  simp only [market, mem_insert, mem_image, mem_univ, true_and] at hS hS'
  rcases hS with rfl | ⟨a, rfl⟩
  · exact Or.inr (Or.inl (subset_univ _))
  · rcases hS' with rfl | ⟨b, rfl⟩
    · exact Or.inl (subset_univ _)
    · by_cases h : a = b
      · exact Or.inl (h ▸ Finset.Subset.refl _)
      · exact Or.inr (Or.inr (disjoint_singleton.2 h))

lemma mX_bounds (i : Fin 6) (a : Fin 8) : 0 ≤ mX i a ∧ mX i a ≤ 1 := by
  fin_cases i <;> fin_cases a <;> norm_num [mX]

lemma mv_le_mp (i : Fin 6) (a : Fin 8) : mv i a ≤ mp a := by
  fin_cases i <;> fin_cases a <;> norm_num [mv, mp]

lemma market_equilibrium : IsEquilibrium market := by
  have hu : ∀ i, util (mv i) (mX i) = 1 := by
    intro i; fin_cases i <;> norm_num [util, mv, mX, Fin.sum_univ_eight]
  have hc : ∀ i, cost mp (mX i) = 1 := by
    intro i; fin_cases i <;> norm_num [cost, mp, mX, Fin.sum_univ_eight]
  have hs : ∀ a, ∑ i, mX i a = 1 := by
    intro a; fin_cases a <;> norm_num [mX, Fin.sum_univ_six]
  refine ⟨by norm_num [market], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a; change 0 ≤ mp a; fin_cases a <;> norm_num [mp]
  · intro i
    change Bundle market i (mX i)
    rw [bundle_iff]
    refine ⟨mX_bounds i, ?_⟩
    fin_cases i <;> norm_num [mX, mcap, Fin.sum_univ_eight]
  · intro i; exact (hc i).le
  · intro i y hy hcost
    change util (mv i) y ≤ util (mv i) (mX i)
    rw [hu]
    refine le_trans ?_ hcost
    exact sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_right (mv_le_mp i a) ((bundle_iff i y).1 hy |>.1 a).1
  · intro a; change ∑ i, mX i a ≤ ((1 : ℤ) : ℝ); rw [hs]; simp
  · intro a h
    exfalso
    change ∑ i, mX i a < ((1 : ℤ) : ℝ) at h
    rw [hs] at h; simp at h

/- A sufficient condition for a unique bliss point: b fills the capacity and a threshold t > 0
separates the values of the chosen and the other objects. -/
lemma bliss_of_threshold (i : Fin 6) (b : Fin 8 → ℤ) (t : ℝ) (ht : 0 < t)
    (hb : ∀ a, b a = 1 ∧ t < mv i a ∨ b a = 0 ∧ mv i a < t) (hsum : ∑ a, b a = mcap i) :
    ∃! x : Fin 8 → ℤ, PureBundle market i x ∧
      ∀ y, PureBundle market i y →
        util (market.v i) (fun a => (y a : ℝ)) ≤ util (market.v i) (fun a => (x a : ℝ)) := by
  have hbf : PureBundle market i b := by
    rw [pureBundle_iff]
    refine ⟨fun a => ?_, hsum.le⟩
    rcases hb a with h | h <;> omega
  have key : ∀ y, PureBundle market i y →
      util (mv i) (fun a => (y a : ℝ)) ≤ util (mv i) (fun a => (b a : ℝ)) ∧
      (util (mv i) (fun a => (b a : ℝ)) ≤ util (mv i) (fun a => (y a : ℝ)) → y = b) := by
    intro y hy
    rw [pureBundle_iff] at hy
    have term : ∀ a, 0 ≤ (mv i a - t) * ((b a : ℝ) - y a) ∧
        ((mv i a - t) * ((b a : ℝ) - y a) = 0 → y a = b a) := by
      intro a
      have h01 := hy.1 a
      rcases (show y a = 0 ∨ y a = 1 by omega) with hya | hya <;>
        rcases hb a with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [hya, h1] <;> push_cast <;>
        refine ⟨by linarith, fun h => ?_⟩ <;> first | trivial | rfl | (exfalso; linarith)
    have hsumle : (∑ a, (y a : ℝ)) ≤ ∑ a, (b a : ℝ) := by
      have : ∑ a, y a ≤ ∑ a, b a := hsum ▸ hy.2
      exact_mod_cast this
    have decomp : util (mv i) (fun a => (b a : ℝ)) - util (mv i) (fun a => (y a : ℝ)) =
        ∑ a, (mv i a - t) * ((b a : ℝ) - y a) + t * (∑ a, (b a : ℝ) - ∑ a, (y a : ℝ)) := by
      unfold util
      rw [← sum_sub_distrib, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun a _ => by ring
    have h1 : 0 ≤ ∑ a, (mv i a - t) * ((b a : ℝ) - y a) := sum_nonneg fun a _ => (term a).1
    have h2 : 0 ≤ t * (∑ a, (b a : ℝ) - ∑ a, (y a : ℝ)) := mul_nonneg ht.le (by linarith)
    refine ⟨by linarith, fun hle => ?_⟩
    have h0 : ∑ a, (mv i a - t) * ((b a : ℝ) - y a) = 0 := by linarith
    funext a
    exact (term a).2 ((sum_eq_zero_iff_of_nonneg fun a _ => (term a).1).1 h0 a (mem_univ a))
  refine ⟨b, ⟨hbf, fun y hy => (key y hy).1⟩, ?_⟩
  rintro x ⟨hx, hmax⟩
  exact (key x hx).2 (hmax b hbf)

lemma market_uniqueBliss : UniqueBliss market := by
  intro i
  fin_cases i
  · refine bliss_of_threshold _ ![1, 0, 0, 0, 0, 0, 0, 0] (3/2) (by norm_num) ?_ (by decide)
    intro a; fin_cases a <;> norm_num [mv]
  · refine bliss_of_threshold _ ![1, 0, 0, 0, 0, 0, 0, 0] (3/2) (by norm_num) ?_ (by decide)
    intro a; fin_cases a <;> norm_num [mv]
  · refine bliss_of_threshold _ ![1, 0, 0, 0, 0, 0, 0, 0] 1 (by norm_num) ?_ (by decide)
    intro a; fin_cases a <;> norm_num [mv]
  · refine bliss_of_threshold _ ![0, 0, 0, 0, 1, 1, 0, 0] (1/5) (by norm_num) ?_ (by decide)
    intro a; fin_cases a <;> norm_num [mv]
  · refine bliss_of_threshold _ ![0, 0, 1, 0, 0, 0, 1, 0] (3/10) (by norm_num) ?_ (by decide)
    intro a; fin_cases a <;> norm_num [mv]
  · refine bliss_of_threshold _ ![0, 1, 0, 0, 0, 0, 0, 1] (1/5) (by norm_num) ?_ (by decide)
    intro a; fin_cases a <;> norm_num [mv]

/- The Section V economy of this assignment. `none` is the null object of footnote 40 (p.612), which
makes the row sums of m and o integers; everybody values it at 0. -/
noncomputable def nullShare : Fin 6 → ℝ := ![0, 0, 0, 0, 3/5, 2/5]

noncomputable def pmX (i : Fin 6) (o : Option (Fin 8)) : ℝ := o.elim (nullShare i) (market.X i)
noncomputable def pmv (i : Fin 6) (o : Option (Fin 8)) : ℝ := o.elim 0 (market.v i)

noncomputable def pm : Economy (Fin 6) (Option (Fin 8)) := mkEconomy mcap pmX pmv

lemma pm_rowsum (i : Fin 6) : ∑ o, pmX i o = (mcap i : ℝ) := by
  rw [Fintype.sum_option]
  fin_cases i <;> norm_num [pmX, nullShare, market, mX, mcap, Fin.sum_univ_eight]

lemma pm_colsum (o : Option (Fin 8)) : ∑ i, pmX i o = 1 := by
  cases o with
  | none => norm_num [pmX, nullShare, Fin.sum_univ_six]
  | some a => fin_cases a <;> norm_num [pmX, market, mX, Fin.sum_univ_six]

lemma pm_sectionV : SectionV pm := by
  apply sectionV_mk
  · simp
  · simp
  · intro i o
    cases o with
    | none => fin_cases i <;> norm_num [pmX, nullShare]
    | some a => exact mX_bounds i a
  · intro i; exact (pm_rowsum i).le
  · intro o; exact (pm_colsum o).le
  · intro i; exact ⟨mcap i, pm_rowsum i⟩

lemma pm_identical : pm.v 0 = pm.v 1 := rfl

lemma pm_util (i : Fin 6) : util (pmv i) (pmX i) = 1 := by
  unfold util
  rw [Fintype.sum_option]
  fin_cases i <;> norm_num [pmX, pmv, market, mX, mv, nullShare, Fin.sum_univ_eight]

lemma pm_cross : util (pmv 0) (pmX 1) = 1 ∧ util (pmv 1) (pmX 0) = 1 :=
  ⟨pm_util 1, pm_util 0⟩

/- Only i and j have identical values. -/
lemma pmv_inj (i j : Fin 6) (h : pmv i = pmv j) :
    i = j ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by
  have h0 := congrFun h (some 0)
  have h1 := congrFun h (some 1)
  have h2 := congrFun h (some 2)
  have h3 := congrFun h (some 3)
  have h4 := congrFun h (some 4)
  fin_cases i <;> fin_cases j <;>
    first
      | decide
      | (exfalso; revert h0 h1 h2 h3 h4; norm_num [pmv, market, mv])

lemma pm_equalTreatment : EqualTreatment pm := by
  intro i j h
  change pmv i = pmv j at h
  change util (pmv i) (pmX i) = util (pmv i) (pmX j)
  rcases pmv_inj i j h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · rw [pm_util, pm_cross.1]
  · rw [pm_util, pm_cross.2]

lemma pm_maxDiff : maxDiff pm 0 = 1 ∧ maxDiff pm 1 = 1 := by
  have f25 : Fractional (2/5 : ℝ) := fractional_of_mem_Ioo (by norm_num) (by norm_num)
  have f35 : Fractional (3/5 : ℝ) := fractional_of_mem_Ioo (by norm_num) (by norm_num)
  have f0 : ∀ o, Fractional (pm.X 0 o) ↔ o = some 0 ∨ o = some 2 := by
    intro o
    change Fractional (pmX 0 o) ↔ _
    cases o with
    | none => simp [pmX, nullShare, not_fractional_zero]
    | some a =>
      fin_cases a <;> simp [pmX, market, mX, f25, f35, not_fractional_zero] <;> decide
  have f1 : ∀ o, Fractional (pm.X 1 o) ↔ o = some 1 ∨ o = some 4 := by
    intro o
    change Fractional (pmX 1 o) ↔ _
    cases o with
    | none => simp [pmX, nullShare, not_fractional_zero]
    | some a =>
      fin_cases a <;> simp [pmX, market, mX, f25, f35, not_fractional_zero] <;> decide
  constructor
  · apply maxDiff_eq
    · refine ⟨some 0, some 2, (f0 _).2 (by simp), (f0 _).2 (by simp), ?_⟩
      change pmv 0 (some 0) - pmv 0 (some 2) = 1
      norm_num [pmv, market, mv]
    · intro a b ha hb
      change pmv 0 a - pmv 0 b ≤ 1
      rcases (f0 _).1 ha with rfl | rfl <;> rcases (f0 _).1 hb with rfl | rfl <;>
        norm_num [pmv, market, mv]
  · apply maxDiff_eq
    · refine ⟨some 4, some 1, (f1 _).2 (by simp), (f1 _).2 (by simp), ?_⟩
      change pmv 1 (some 4) - pmv 1 (some 1) = 1
      norm_num [pmv, market, mv]
    · intro a b ha hb
      change pmv 1 a - pmv 1 b ≤ 1
      rcases (f1 _).1 ha with rfl | rfl <;> rcases (f1 _).1 hb with rfl | rfl <;>
        norm_num [pmv, market, mv]

/- i gets a (and j gets c). Columns: none, a, c, d, f, g, h_l, h_m, h_o. -/
def Z1t : Fin 6 → Fin 9 → ℤ :=
  ![![0, 1,0,0,0,0,0,0,0],
    ![0, 0,1,0,0,0,0,0,0],
    ![0, 0,0,0,1,0,0,0,0],
    ![0, 0,0,0,0,1,1,0,0],
    ![0, 0,0,1,0,0,0,1,0],
    ![1, 0,0,0,0,0,0,0,1]]
/- i gets d (and j gets g). -/
def Z2t : Fin 6 → Fin 9 → ℤ :=
  ![![0, 0,0,1,0,0,0,0,0],
    ![0, 0,0,0,0,1,0,0,0],
    ![0, 1,0,0,0,0,0,0,0],
    ![0, 0,0,0,1,0,1,0,0],
    ![1, 0,0,0,0,0,0,1,0],
    ![0, 0,1,0,0,0,0,0,1]]

def toOpt (Z : Fin 6 → Fin 9 → ℤ) (i : Fin 6) (o : Option (Fin 8)) : ℤ :=
  o.elim (Z i 0) (fun a => Z i a.succ)

lemma pm_forced (L : Lottery pm) (k : Fin L.K) : L.Y k = toOpt Z1t ∨ L.Y k = toOpt Z2t := by
  obtain ⟨hb, hz, h1, hr, hc⟩ := forced (cap := mcap) (X := pmX) (v := pmv)
    (by simp) (by simp) L k
  have z : ∀ i (a : Fin 8), mX i a = 0 → L.Y k i (some a) = 0 := fun i a h => hz i (some a) h
  have o1 : ∀ i (a : Fin 8), mX i a = 1 → L.Y k i (some a) = 1 := fun i a h => h1 i (some a) h
  have zn : ∀ i, nullShare i = 0 → L.Y k i none = 0 := fun i h => hz i none h
  have r := fun i => hr i (pm_rowsum i)
  have c := fun o => hc o (pm_colsum o)
  have r0 := r 0
  have r1 := r 1
  have r2 := r 2
  have r3 := r 3
  have r4 := r 4
  have r5 := r 5
  have c0 := c (some 0)
  have c1 := c (some 1)
  have c2 := c (some 2)
  have c3 := c (some 3)
  have c4 := c (some 4)
  have cn := c none
  have e00 := zn 0 (by simp [nullShare])
  have e01 := z 0 1 (by simp [mX])
  have e03 := z 0 3 (by simp [mX])
  have e04 := z 0 4 (by simp [mX])
  have e05 := z 0 5 (by simp [mX])
  have e06 := z 0 6 (by simp [mX])
  have e07 := z 0 7 (by simp [mX])
  have e10 := zn 1 (by simp [nullShare])
  have e11 := z 1 0 (by simp [mX])
  have e12 := z 1 2 (by simp [mX])
  have e13 := z 1 3 (by simp [mX])
  have e15 := z 1 5 (by simp [mX])
  have e16 := z 1 6 (by simp [mX])
  have e17 := z 1 7 (by simp [mX])
  have e20 := zn 2 (by simp [nullShare])
  have e21 := z 2 1 (by simp [mX])
  have e22 := z 2 2 (by simp [mX])
  have e24 := z 2 4 (by simp [mX])
  have e25 := z 2 5 (by simp [mX])
  have e26 := z 2 6 (by simp [mX])
  have e27 := z 2 7 (by simp [mX])
  have e30 := zn 3 (by simp [nullShare])
  have e31 := z 3 0 (by simp [mX])
  have e32 := z 3 1 (by simp [mX])
  have e33 := z 3 2 (by simp [mX])
  have e35 := o1 3 5 (by simp [mX])
  have e36 := z 3 6 (by simp [mX])
  have e37 := z 3 7 (by simp [mX])
  have e41 := z 4 0 (by simp [mX])
  have e42 := z 4 1 (by simp [mX])
  have e44 := z 4 3 (by simp [mX])
  have e45 := z 4 4 (by simp [mX])
  have e46 := z 4 5 (by simp [mX])
  have e47 := o1 4 6 (by simp [mX])
  have e48 := z 4 7 (by simp [mX])
  have e51 := z 5 0 (by simp [mX])
  have e53 := z 5 2 (by simp [mX])
  have e54 := z 5 3 (by simp [mX])
  have e55 := z 5 4 (by simp [mX])
  have e56 := z 5 5 (by simp [mX])
  have e57 := z 5 6 (by simp [mX])
  have e58 := o1 5 7 (by simp [mX])
  have s0 : (Fin.succ (0 : Fin 7) : Fin 8) = 1 := rfl
  simp only [Fintype.sum_option, Fin.sum_univ_eight, Fin.sum_univ_six, mcap, e00, e01, e03, e04,
    e05, e06, e07, e10, e11, e12, e13, e15, e16, e17, e20, e21, e22, e24, e25, e26, e27, e30, e31,
    e32, e33, e35, e36, e37, e41, e42, e44, e45, e46, e47, e48, e51, e53, e54, e55, e56, e57, e58,
    Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero, zero_add]
    at r0 r1 r2 r3 r4 r5 c0 c1 c2 c3 c4 cn
  have b00 := hb 0 (some 0)
  have b42 := hb 4 (some 2)
  have b51 := hb 5 (some 1)
  have b4n := hb 4 none
  have b5n := hb 5 none
  rcases (show L.Y k 0 (some 0) = 1 ∨ L.Y k 0 (some 0) = 0 by omega) with h | h
  · left
    funext i o
    cases o with
    | none => fin_cases i <;> simp [toOpt, Z1t, e00, e10, e20, e30] <;> omega
    | some a =>
      fin_cases i <;> fin_cases a <;>
        simp [toOpt, Z1t, e00, e01, e03, e04, e05, e06, e07, e10, e11, e12, e13, e15, e16, e17,
          e20, e21, e22, e24, e25, e26, e27, e30, e31, e32, e33, e35, e36, e37, e41, e42, e44,
          e45, e46, e47, e48, e51, e53, e54, e55, e56, e57, e58] <;> omega
  · right
    funext i o
    cases o with
    | none => fin_cases i <;> simp [toOpt, Z2t, e00, e10, e20, e30] <;> omega
    | some a =>
      fin_cases i <;> fin_cases a <;>
        simp [toOpt, Z2t, e00, e01, e03, e04, e05, e06, e07, e10, e11, e12, e13, e15, e16, e17,
          e20, e21, e22, e24, e25, e26, e27, e30, e31, e32, e33, e35, e36, e37, e41, e42, e44,
          e45, e46, e47, e48, e51, e53, e54, e55, e56, e57, e58] <;> omega

noncomputable def pmLottery : Lottery pm where
  K := 2
  w := ![2/5, 3/5]
  Y := ![toOpt Z1t, toOpt Z2t]
  pos := by intro k; fin_cases k <;> norm_num
  sum_one := by norm_num [Fin.sum_univ_two]
  feasible := by
    intro k
    apply feasible_mk
    · simp
    · simp
    · fin_cases k <;> decide
    · fin_cases k <;> decide
    · fin_cases k <;> decide
  mean := by
    intro i o
    change pmX i o = _
    cases o with
    | none =>
      fin_cases i <;> norm_num [pmX, nullShare, toOpt, Z1t, Z2t, Fin.sum_univ_two]
    | some a =>
      fin_cases i <;> fin_cases a <;>
        norm_num [pmX, market, mX, toOpt, Z1t, Z2t, Fin.sum_univ_two]

lemma pm_diff : pureUtil pm 0 (toOpt Z1t) 0 - pureUtil pm 0 (toOpt Z1t) 1 = 6 / 5 := by
  change util (pmv 0) (fun o => (toOpt Z1t 0 o : ℝ)) -
    util (pmv 0) (fun o => (toOpt Z1t 1 o : ℝ)) = 6 / 5
  unfold util
  rw [Fintype.sum_option, Fintype.sum_option]
  have t0 : ∀ a : Fin 8, toOpt Z1t 0 (some a) = ![1,0,0,0,0,0,0,0] a := by decide
  have t1 : ∀ a : Fin 8, toOpt Z1t 1 (some a) = ![0,1,0,0,0,0,0,0] a := by decide
  simp only [t0, t1]
  norm_num [pmv, market, mv, Fin.sum_univ_eight]

/- The printed bound fails for an assignment produced by the pseudo-market mechanism: the market is
an equilibrium with unique bliss points, the Section V assumptions hold for its assignment, both
maximum differences are 1, and every lottery implementing it has a difference of 6/5. -/
theorem pseudoMarket_counterexample :
    MarketStructure market ∧ IsEquilibrium market ∧ UniqueBliss market ∧
    SectionV pm ∧ (∀ i a, pm.X i (some a) = market.X i a) ∧
    (∀ i a, pm.v i (some a) = market.v i a) ∧ pm.v 0 = pm.v 1 ∧ EqualTreatment pm ∧
    maxDiff pm 0 = 1 ∧ maxDiff pm 1 = 1 ∧ Nonempty (Lottery pm) ∧
    ∀ L : Lottery pm,
      ∑ k ∈ univ.filter (fun k => L.Y k = toOpt Z1t), L.w k = 2 / 5 ∧
      ∃ k, pureUtil pm 0 (L.Y k) 0 - pureUtil pm 0 (L.Y k) 1 = 6 / 5 := by
  refine ⟨market_structure, market_equilibrium, market_uniqueBliss, pm_sectionV,
    fun _ _ => rfl, fun _ _ => rfl, pm_identical, pm_equalTreatment, pm_maxDiff.1, pm_maxDiff.2,
    ⟨pmLottery⟩, fun L => ?_⟩
  have hw := weight_of L (toOpt Z1t) (toOpt Z2t) (pm_forced L) 0 (some 0) (by decide) (by decide)
  have hx : pm.X 0 (some 0) = 2 / 5 := by
    change mX 0 0 = 2 / 5
    simp [mX]
  rw [hx] at hw
  obtain ⟨k, hk⟩ := used_of L _ (2/5) (by norm_num) hw
  exact ⟨hw, k, by rw [hk]; exact pm_diff⟩

end BCKM4

#print axioms BCKM4.counterexample
#print axioms BCKM4.corollaryFour_false
#print axioms BCKM4.sharpness
#print axioms BCKM4.repair_step
#print axioms BCKM4.repaired_corollary_of_Theorem9
#print axioms BCKM4.ex_theorem9_holds
#print axioms BCKM4.pseudoMarket_counterexample
