import Theorem6

/-!
SMALL.md s. 22.1, the core-alone lemma: if the points `{c} × core w` dominate every imputation with an
underpaid player of `D` and `q ≤ y(T) ≤ q + c(U)`, then `{c} × W` is stable for every stable set `W` of `w`.
Here `D` is the complement of `T` and `w = Product.sub v T c`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Finset

namespace VNM.CoreAlone

open VNM.Product

variable {N : Type*} [Fintype N] [DecidableEq N] (v : Finset N → ℝ) (T : Finset N) (c : N → ℝ)

/-- The point `(c, x)`. -/
def point (x : T → ℝ) : N → ℝ := fun i => if h : i ∈ T then x ⟨i, h⟩ else c i

/-- The underpaid players of `D`. -/
noncomputable def under (y : N → ℝ) : Finset N := Tᶜ.filter (fun d => y d < c d)

/-- The lemma, with the assumption needed only for `q < y(T)`. -/
theorem core_alone_strict (h0 : ∀ i, v {i} = 0) (hT : T.Nonempty) (c0 : ∀ d ∉ T, 0 ≤ c d)
    (q0 : 0 ≤ q v T c) (hq : q v T c ≤ v T)
    (H : ∀ y ∈ imputations v, (under T c y).Nonempty → q v T c < ∑ i ∈ T, y i →
      ∑ i ∈ T, y i ≤ q v T c + ∑ d ∈ under T c y, c d →
      ∃ x ∈ core (sub v T c), Dominates v (point T c x) y)
    (W : Set (T → ℝ)) (hW : IsStable (sub v T c) W) : IsStable v (lifted T c W) := by
  set w := sub v T c with hw
  refine (criterion v T c h0 hT c0 q0 hq W hW.1).2 ⟨hW, ?_⟩
  intro U Une UD cU z z0 zq zle
  have cUpos : 0 < ∑ d ∈ U, c d := sum_pos cU Une
  set t := ((∑ i, z i) - q v T c) / ∑ d ∈ U, c d with ht
  have t0 : 0 < t := div_pos (by linarith) cUpos
  have t1 : t ≤ 1 := (div_le_one cUpos).2 (by linarith)
  have tc : t * ∑ d ∈ U, c d = (∑ i, z i) - q v T c := div_mul_cancel₀ _ cUpos.ne'
  set y : N → ℝ := fun i => if h : i ∈ T then z ⟨i, h⟩ else if i ∈ U then (1 - t) * c i else c i
    with hy
  have yT : ∀ i : T, y i.1 = z i := fun i => by simp only [hy, dif_pos i.2, Subtype.coe_eta]
  have sumT : ∑ i ∈ T, y i = ∑ i, z i := by
    rw [← sum_coe_sort T y]; exact sum_congr rfl fun i _ => yT i
  have yD : ∀ d ∉ T, y d = c d - if d ∈ U then t * c d else 0 := fun d hd => by
    simp only [hy, dif_neg hd]; split_ifs <;> ring
  have yimp : y ∈ imputations v := by
    refine ⟨?_, fun i => ?_⟩
    · rw [← sum_add_sum_compl T y, sumT, sum_congr rfl fun d hd => yD d (mem_compl.1 hd),
        sum_sub_distrib, sum_ite_mem, inter_eq_right.2 UD, ← mul_sum, tc]
      unfold q; ring
    · rw [h0]
      by_cases hi : i ∈ T
      · rw [show y i = z ⟨i, hi⟩ from yT ⟨i, hi⟩]; exact z0 _
      · simp only [hy, dif_neg hi]
        split_ifs
        · exact mul_nonneg (by linarith) (c0 i hi)
        · exact c0 i hi
  have yU : under T c y = U := by
    ext d
    unfold under
    rw [mem_filter, mem_compl]
    constructor
    · rintro ⟨hd, lt⟩
      by_contra h
      rw [yD d hd, if_neg h, sub_zero] at lt
      exact lt_irrefl _ lt
    · intro h
      have hd : d ∉ T := mem_compl.1 (UD h)
      refine ⟨hd, ?_⟩
      rw [yD d hd, if_pos h]
      linarith [mul_pos t0 (cU d h)]
  obtain ⟨x, hx, R, ne, hle, hlt⟩ := H y yimp (yU ▸ Une) (sumT ▸ zq) (by rw [yU, sumT]; exact zle)
  have xW : x ∈ W := core_subset_stable hW hx
  have pD : ∀ d ∉ T, point T c x d = c d := fun d hd => by simp only [point, dif_neg hd]
  have pT : ∀ i : T, point T c x i.1 = x i := fun i => by
    simp only [point, dif_pos i.2, Subtype.coe_eta]
  have RU : ∀ i ∈ R, i ∉ T → i ∈ U := fun i hi hiT => by
    by_contra h
    have := hlt i hi
    rw [yD i hiT, if_neg h, sub_zero, pD i hiT] at this
    exact lt_irrefl _ this
  set S := R.filter (fun i => i ∉ T) with hS
  set P : Finset T := R.subtype (fun i => i ∈ T) with hP
  have map : P.map (Function.Embedding.subtype _) = R.filter (fun i => i ∈ T) := by
    rw [hP, subtype_map]
  have un : S ∪ P.map (Function.Embedding.subtype _) = R := by
    rw [map, hS, union_comm, filter_union_filter_not_eq]
  have dis : Disjoint S (P.map (Function.Embedding.subtype _)) := by
    rw [map, hS]; exact (disjoint_filter_filter_not R R _).symm
  refine ⟨x, xW, S, fun i hi => ?_, P, ?_, ?_, fun i hi => ?_⟩
  · rw [hS, mem_filter] at hi
    exact RU i hi.1 hi.2
  · by_cases h : S.Nonempty
    · exact Or.inl h
    refine Or.inr ?_
    rw [← map_nonempty (f := Function.Embedding.subtype _)]
    rw [not_nonempty_iff_eq_empty] at h
    rw [h, empty_union] at un
    rw [un]; exact ne
  · have h1 : ∑ d ∈ S, c d = ∑ d ∈ S, point T c x d := sum_congr rfl fun d hd => by
      rw [hS, mem_filter] at hd
      exact (pD d hd.2).symm
    have h2 : ∑ i ∈ P, x i = ∑ i ∈ P.map (Function.Embedding.subtype _), point T c x i := by
      rw [sum_map]; exact sum_congr rfl fun i _ => (pT i).symm
    rw [h1, h2, ← sum_union dis, un]
    exact hle
  · have := hlt i.1 (mem_subtype.1 hi)
    rwa [yT, pT] at this

/-- **The core-alone lemma** as stated in SMALL.md s. 22.1. -/
theorem core_alone (h0 : ∀ i, v {i} = 0) (hT : T.Nonempty) (c0 : ∀ d ∉ T, 0 ≤ c d)
    (q0 : 0 ≤ q v T c) (hq : q v T c ≤ v T)
    (H : ∀ y ∈ imputations v, (under T c y).Nonempty → q v T c ≤ ∑ i ∈ T, y i →
      ∑ i ∈ T, y i ≤ q v T c + ∑ d ∈ under T c y, c d →
      ∃ x ∈ core (sub v T c), Dominates v (point T c x) y)
    (W : Set (T → ℝ)) (hW : IsStable (sub v T c) W) : IsStable v (lifted T c W) :=
  core_alone_strict v T c h0 hT c0 q0 hq (fun y hy u lt le => H y hy u lt.le le) W hW

/-- The corollary, as an implication: if `w` has a stable set, `v` has one. -/
theorem solvable_of_solvable (h0 : ∀ i, v {i} = 0) (hT : T.Nonempty) (c0 : ∀ d ∉ T, 0 ≤ c d)
    (q0 : 0 ≤ q v T c) (hq : q v T c ≤ v T)
    (H : ∀ y ∈ imputations v, (under T c y).Nonempty → q v T c ≤ ∑ i ∈ T, y i →
      ∑ i ∈ T, y i ≤ q v T c + ∑ d ∈ under T c y, c d →
      ∃ x ∈ core (sub v T c), Dominates v (point T c x) y)
    (hw : Solvable (sub v T c)) : Solvable v :=
  let ⟨W, hW⟩ := hw
  ⟨_, core_alone v T c h0 hT c0 q0 hq H W hW⟩

end VNM.CoreAlone

#print axioms VNM.CoreAlone.core_alone
#print axioms VNM.CoreAlone.solvable_of_solvable
