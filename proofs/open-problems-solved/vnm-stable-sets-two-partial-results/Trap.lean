import CoreAlone

/-!
The trap lemma, in the setting of the core-alone lemma: `D` is the complement of `T`, `w = sub v T c`.
`trap 0` is the core of `w`; `trap (k+1)` holds the imputations of `w` all of whose dominators are
dominated by a point of `trap k`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Finset

namespace VNM.Trap

open VNM.Product VNM.CoreAlone

section General

variable {α : Type*} [Fintype α] [DecidableEq α] (u : Finset α → ℝ)

/-- `C_k`. -/
def trap : ℕ → Set (α → ℝ)
  | 0 => core u
  | k + 1 => {x | x ∈ imputations u ∧ ∀ y ∈ imputations u, Dominates u y x →
      ∃ z ∈ trap k, Dominates u z y}

/-- `C*`. -/
def trapUnion : Set (α → ℝ) := ⋃ k, trap u k

/-- **Claim 1**: `C*` lies in every stable set. -/
theorem trapUnion_subset {W : Set (α → ℝ)} (hW : IsStable u W) : trapUnion u ⊆ W := by
  have key : ∀ k, trap u k ⊆ W := by
    intro k
    induction k with
    | zero => exact core_subset_stable hW
    | succ k ih =>
      intro x hx
      by_contra nx
      obtain ⟨y, yW, yx⟩ := hW.external hx.1 nx
      obtain ⟨z, zk, zy⟩ := hx.2 y (hW.1 yW) yx
      exact hW.internal (ih zk) yW zy
  exact Set.iUnion_subset key

end General

variable {N : Type*} [Fintype N] [DecidableEq N] (v : Finset N → ℝ) (T : Finset N) (c : N → ℝ)

/-- If points `(c, x)`, `x ∈ W`, dominate every imputation with an underpaid player of `D` and
`q < y(T) ≤ q + c(U)`, then `{c} × W` is stable. -/
theorem stable_of_dominating (h0 : ∀ i, v {i} = 0) (hT : T.Nonempty) (c0 : ∀ d ∉ T, 0 ≤ c d)
    (q0 : 0 ≤ q v T c) (hq : q v T c ≤ v T) (W : Set (T → ℝ)) (hW : IsStable (sub v T c) W)
    (H : ∀ y ∈ imputations v, (under T c y).Nonempty → q v T c < ∑ i ∈ T, y i →
      ∑ i ∈ T, y i ≤ q v T c + ∑ d ∈ under T c y, c d →
      ∃ x ∈ W, Dominates v (point T c x) y) : IsStable v (lifted T c W) := by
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
  have yT : ∀ i : T, y i.1 = z i := fun i => by simp only [hy, dite_eq_left i.2, Subtype.coe_eta]
  have sumT : ∑ i ∈ T, y i = ∑ i, z i := by
    rw [← sum_coe_sort T y]; exact sum_congr rfl fun i _ => yT i
  have yD : ∀ d ∉ T, y d = c d - if d ∈ U then t * c d else 0 := fun d hd => by
    simp only [hy, dite_eq_right hd]; split_ifs <;> ring
  have yimp : y ∈ imputations v := by
    refine ⟨?_, fun i => ?_⟩
    · rw [← sum_add_sum_compl T y, sumT, sum_congr rfl fun d hd => yD d (mem_compl.1 hd),
        sum_sub_distrib, sum_ite_mem, inter_eq_right.2 UD, ← mul_sum, tc]
      unfold q; ring
    · rw [h0]
      by_cases hi : i ∈ T
      · rw [show y i = z ⟨i, hi⟩ from yT ⟨i, hi⟩]; exact z0 _
      · simp only [hy, dite_eq_right hi]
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
      rw [yD d hd, ite_eq_right h, sub_zero] at lt
      exact lt_irrefl _ lt
    · intro h
      have hd : d ∉ T := mem_compl.1 (UD h)
      refine ⟨hd, ?_⟩
      rw [yD d hd, ite_eq_left h]
      linarith [mul_pos t0 (cU d h)]
  obtain ⟨x, xW, R, ne, hle, hlt⟩ := H y yimp (yU ▸ Une) (sumT ▸ zq) (by rw [yU, sumT]; exact zle)
  have pD : ∀ d ∉ T, point T c x d = c d := fun d hd => by simp only [point, dite_eq_right hd]
  have pT : ∀ i : T, point T c x i.1 = x i := fun i => by
    simp only [point, dite_eq_left i.2, Subtype.coe_eta]
  have RU : ∀ i ∈ R, i ∉ T → i ∈ U := fun i hi hiT => by
    by_contra h
    have := hlt i hi
    rw [yD i hiT, ite_eq_right h, sub_zero, pD i hiT] at this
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

/-- **Claim 2**, the trap lemma. -/
theorem trap_lemma (h0 : ∀ i, v {i} = 0) (hT : T.Nonempty) (c0 : ∀ d ∉ T, 0 ≤ c d)
    (q0 : 0 ≤ q v T c) (hq : q v T c ≤ v T)
    (H : ∀ y ∈ imputations v, (under T c y).Nonempty → q v T c < ∑ i ∈ T, y i →
      ∑ i ∈ T, y i ≤ q v T c + ∑ d ∈ under T c y, c d →
      ∃ x ∈ imputations (sub v T c), Dominates v (point T c x) y ∧
        ∀ x' ∈ imputations (sub v T c), Dominates (sub v T c) x' x →
          (¬ ∃ z ∈ trapUnion (sub v T c), Dominates (sub v T c) z x') →
          Dominates v (point T c x') y)
    (W : Set (T → ℝ)) (hW : IsStable (sub v T c) W) : IsStable v (lifted T c W) := by
  refine stable_of_dominating v T c h0 hT c0 q0 hq W hW fun y hy u lt le => ?_
  obtain ⟨x, xI, xy, next⟩ := H y hy u lt le
  by_cases xW : x ∈ W
  · exact ⟨x, xW, xy⟩
  obtain ⟨x', x'W, x'x⟩ := hW.external xI xW
  refine ⟨x', x'W, next x' (hW.1 x'W) x'x ?_⟩
  rintro ⟨z, zC, zx'⟩
  exact hW.internal (trapUnion_subset _ hW zC) x'W zx'

end VNM.Trap

#print axioms VNM.Trap.trapUnion_subset
#print axioms VNM.Trap.trap_lemma
