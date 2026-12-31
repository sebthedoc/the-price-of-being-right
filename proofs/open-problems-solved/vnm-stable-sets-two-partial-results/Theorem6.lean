import StableSets

/-!
EXISTENCE, Theorem 6 in its generalised form (`c(D) ≥ v(D)`): the exact criterion for sets
`{x_D = c} × W`. Here `D` is the complement of `T`. Prior work: Heijmans 1991, Theorem 2.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Finset

namespace VNM.Product

variable {N : Type*} [Fintype N] [DecidableEq N] (v : Finset N → ℝ) (T : Finset N) (c : N → ℝ)

/-- What is left for `T`. -/
def q : ℝ := v univ - ∑ i ∈ Tᶜ, c i

/-- `v` restricted to `T`, with total `q`. -/
noncomputable def sub : Finset T → ℝ := fun P => if P = univ then q v T c else restrict v T P

/-- `{x_D = c} × W`. -/
def lifted (W : Set (T → ℝ)) : Set (N → ℝ) :=
  {y | (∀ d ∉ T, y d = c d) ∧ (fun i : T => y i.1) ∈ W}

/-- The second condition of the theorem. -/
def Cond (W : Set (T → ℝ)) : Prop :=
  ∀ U : Finset N, U.Nonempty → U ⊆ Tᶜ → (∀ d ∈ U, 0 < c d) → ∀ z : T → ℝ, (∀ i, 0 ≤ z i) →
    q v T c < ∑ i, z i → ∑ i, z i ≤ q v T c + ∑ d ∈ U, c d →
    ∃ x ∈ W, ∃ S ⊆ U, ∃ P : Finset T, (S.Nonempty ∨ P.Nonempty) ∧
      (∑ d ∈ S, c d) + ∑ i ∈ P, x i ≤ v (S ∪ P.map (Function.Embedding.subtype _)) ∧
      ∀ i ∈ P, z i < x i

/-- **Theorem 6**, generalised. Only `q ≤ v T` links `c(D)` to the game. -/
theorem criterion (h0 : ∀ i, v {i} = 0) (hT : T.Nonempty) (c0 : ∀ d ∉ T, 0 ≤ c d)
    (q0 : 0 ≤ q v T c) (hq : q v T c ≤ v T) (W : Set (T → ℝ))
    (hW : W ⊆ imputations (sub v T c)) :
    IsStable v (lifted T c W) ↔ IsStable (sub v T c) W ∧ Cond v T c W := by
  set w := sub v T c with hw
  haveI : Nonempty T := hT.to_subtype
  have wT : w univ = q v T c := by rw [hw]; exact if_pos rfl
  have wS : ∀ P : Finset T, P ≠ univ → w P = v (P.map (Function.Embedding.subtype _)) :=
    fun P hP => by rw [hw]; exact if_neg hP
  have mapT : (univ : Finset T).map (Function.Embedding.subtype _) = T := by
    ext i; simp
  have wsingle : ∀ i : T, ({i} : Finset T) ≠ univ → w {i} = 0 := fun i e => by
    rw [wS _ e, map_singleton, h0]
  have qsum : ∀ i : T, ({i} : Finset T) = univ → ∀ z : T → ℝ, ∑ j, z j = z i := fun i e z => by
    rw [← e, sum_singleton]
  have wlow : ∀ z : T → ℝ, (∀ i, 0 ≤ z i) → (∑ i, z i = q v T c) → z ∈ imputations w := by
    intro z z0 zs
    refine ⟨zs.trans wT.symm, fun i => ?_⟩
    by_cases e : ({i} : Finset T) = univ
    · rw [e, wT, ← zs, qsum i e]
    · rw [wsingle i e]; exact z0 i
  have zsum : ∀ z ∈ imputations w, ∑ i, z i = q v T c := fun z hz => hz.1.trans wT
  have znn : ∀ z ∈ imputations w, ∀ i, 0 ≤ z i := by
    intro z hz i
    by_cases e : ({i} : Finset T) = univ
    · rw [← qsum i e z, zsum z hz]; exact q0
    · rw [← wsingle i e]; exact hz.2 i
  -- splitting a sum over players
  have split : ∀ y : N → ℝ, ∑ i, y i = (∑ i : T, y i.1) + ∑ i ∈ Tᶜ, y i := fun y => by
    rw [← sum_add_sum_compl T y, sum_coe_sort T y]
  have msum : ∀ (y : N → ℝ) (P : Finset T),
      ∑ i ∈ P.map (Function.Embedding.subtype _), y i = ∑ i ∈ P, y i.1 := fun y P => sum_map _ _ _
  set lift : (T → ℝ) → N → ℝ := fun z i => if h : i ∈ T then z ⟨i, h⟩ else c i with hlift
  have lo : ∀ z, ∀ d ∉ T, lift z d = c d := fun z d hd => by simp only [hlift, dif_neg hd]
  have ls : ∀ z (i : T), lift z i.1 = z i := fun z i => by
    simp only [hlift, dif_pos i.2, Subtype.coe_eta]
  have lres : ∀ z, (fun i : T => lift z i.1) = z := fun z => funext (ls z)
  have lmem : ∀ z ∈ W, lift z ∈ lifted T c W := fun z hz => ⟨lo z, by rw [lres]; exact hz⟩
  have csum : ∀ y : N → ℝ, (∀ d ∉ T, y d = c d) → ∑ i ∈ Tᶜ, y i = ∑ i ∈ Tᶜ, c i :=
    fun y hy => sum_congr rfl fun d hd => hy d (mem_compl.1 hd)
  have vsum : v univ = q v T c + ∑ i ∈ Tᶜ, c i := by unfold q; ring
  have imp : ∀ z ∈ imputations w, lift z ∈ imputations v := by
    intro z hz
    refine ⟨?_, fun i => ?_⟩
    · rw [split, lres, csum _ (lo z), zsum z hz, vsum]
    · rw [h0]
      by_cases hi : i ∈ T
      · rw [show lift z i = z ⟨i, hi⟩ from ls z ⟨i, hi⟩]; exact znn z hz _
      · rw [lo z i hi]; exact c0 i hi
  -- a dominance in `w` is a dominance in `v`
  have up : ∀ (x : T → ℝ) (y : N → ℝ) (P : Finset T), P.Nonempty → P ≠ univ → ∑ i ∈ P, x i ≤ w P →
      (∀ i ∈ P, y i.1 < x i) → Dominates v (lift x) y := by
    intro x y P ne nu le lt
    refine ⟨P.map (Function.Embedding.subtype _), ne.map, ?_, fun i hi => ?_⟩
    · rw [msum, ← wS P nu, sum_congr rfl fun i _ => ls x i]; exact le
    · obtain ⟨j, hj, rfl⟩ := mem_map.1 hi
      exact (lt j hj).trans_eq (ls x j).symm
  have proper : ∀ x z : T → ℝ, ∑ i, x i ≤ ∑ i, z i → ∀ P : Finset T, P.Nonempty →
      (∀ i ∈ P, z i < x i) → P ≠ univ := by
    intro x z le P ne lt e
    have := sum_lt_sum_of_nonempty ne lt
    rw [e] at this
    exact not_le.2 this le
  -- dominance between two points that agree off `T` is dominance in `w`
  have down : ∀ x y : N → ℝ, (∀ d ∉ T, x d = y d) → ∑ i : T, x i.1 ≤ ∑ i : T, y i.1 →
      Dominates v x y → Dominates w (fun i => x i.1) (fun i => y i.1) := by
    rintro x y eq le ⟨R, ne, hle, hlt⟩
    have RT : ∀ i ∈ R, i ∈ T := fun i hi => by
      by_contra h
      have := hlt i hi
      rw [eq i h] at this
      exact lt_irrefl _ this
    set P : Finset T := R.subtype (fun i => i ∈ T) with hP
    have map : P.map (Function.Embedding.subtype _) = R := by
      rw [hP, subtype_map, filter_true_of_mem RT]
    have ne' : P.Nonempty := by
      rw [← map_nonempty (f := Function.Embedding.subtype _), map]; exact ne
    have lt' : ∀ i ∈ P, y i.1 < x i.1 := fun i hi => hlt i.1 (mem_subtype.1 hi)
    have nu := proper _ _ le P ne' lt'
    exact ⟨P, ne', by rw [wS P nu, map, ← msum x, map]; exact hle, lt'⟩
  constructor
  · intro hst
    have mem : ∀ y ∈ lifted T c W, (∑ i : T, y i.1) = q v T c := fun y hy => zsum _ (hW hy.2)
    constructor
    · apply isStable_of hW
      · intro x hx y hy ⟨P, ne, hle, hlt⟩
        have nu : P ≠ univ := proper x y (by rw [zsum x (hW hx), zsum y (hW hy)]) P ne hlt
        exact hst.internal (lmem x hx) (lmem y hy)
          (up x (lift y) P ne nu hle fun i hi => (ls y i).trans_lt (hlt i hi))
      · intro z hz hzW
        have out : lift z ∉ lifted T c W := fun h => hzW (by rw [← lres z]; exact h.2)
        obtain ⟨x, hx, hdom⟩ := hst.external (imp z hz) out
        have := down x (lift z) (fun d hd => (hx.1 d hd).trans (lo z d hd).symm)
          (by rw [mem x hx, lres, zsum z hz]) hdom
        rw [lres] at this
        exact ⟨_, hx.2, this⟩
    · intro U Une UD cU z z0 zq zle
      have cUpos : 0 < ∑ d ∈ U, c d := sum_pos cU Une
      set t := ((∑ i, z i) - q v T c) / ∑ d ∈ U, c d with ht
      have t0 : 0 < t := div_pos (by linarith) cUpos
      have t1 : t ≤ 1 := (div_le_one cUpos).2 (by linarith)
      have tc : t * ∑ d ∈ U, c d = (∑ i, z i) - q v T c := div_mul_cancel₀ _ cUpos.ne'
      set y : N → ℝ := fun i => if h : i ∈ T then z ⟨i, h⟩ else if i ∈ U then (1 - t) * c i else c i
        with hy
      have yT : ∀ i : T, y i.1 = z i := fun i => by simp only [hy, dif_pos i.2, Subtype.coe_eta]
      have yres : (fun i : T => y i.1) = z := funext yT
      have yD : ∀ d ∉ T, y d = c d - if d ∈ U then t * c d else 0 := fun d hd => by
        simp only [hy, dif_neg hd]; split_ifs <;> ring
      have yimp : y ∈ imputations v := by
        refine ⟨?_, fun i => ?_⟩
        · rw [split, yres, sum_congr rfl fun d hd => yD d (mem_compl.1 hd), sum_sub_distrib,
            sum_ite_mem, inter_eq_right.2 UD, ← mul_sum, tc, vsum]
          ring
        · rw [h0]
          by_cases hi : i ∈ T
          · rw [show y i = z ⟨i, hi⟩ from yT ⟨i, hi⟩]; exact z0 _
          · simp only [hy, dif_neg hi]
            split_ifs
            · exact mul_nonneg (by linarith) (c0 i hi)
            · exact c0 i hi
      have yout : y ∉ lifted T c W := fun h => by
        have := mem y h
        rw [yres] at this
        linarith
      obtain ⟨x, hx, R, ne, hle, hlt⟩ := hst.external yimp yout
      have RU : ∀ i ∈ R, i ∉ T → i ∈ U := fun i hi hiT => by
        by_contra h
        have := hlt i hi
        rw [yD i hiT, if_neg h, sub_zero, hx.1 i hiT] at this
        exact lt_irrefl _ this
      set S := R.filter (fun i => i ∉ T) with hS
      set P : Finset T := R.subtype (fun i => i ∈ T) with hP
      have map : P.map (Function.Embedding.subtype _) = R.filter (fun i => i ∈ T) := by
        rw [hP, subtype_map]
      have un : S ∪ P.map (Function.Embedding.subtype _) = R := by
        rw [map, hS, union_comm, filter_union_filter_not_eq]
      have dis : Disjoint S (P.map (Function.Embedding.subtype _)) := by
        rw [map, hS]; exact (disjoint_filter_filter_not R R _).symm
      refine ⟨fun i => x i.1, hx.2, S, fun i hi => ?_, P, ?_, ?_, fun i hi => ?_⟩
      · rw [hS, mem_filter] at hi
        exact RU i hi.1 hi.2
      · by_cases h : S.Nonempty
        · exact Or.inl h
        refine Or.inr ?_
        rw [← map_nonempty (f := Function.Embedding.subtype _)]
        rw [not_nonempty_iff_eq_empty] at h
        rw [h, empty_union] at un
        rw [un]; exact ne
      · have h1 : ∑ d ∈ S, c d = ∑ d ∈ S, x d := sum_congr rfl fun d hd => by
          rw [hS, mem_filter] at hd
          exact (hx.1 d hd.2).symm
        rw [h1, ← msum x, ← sum_union dis, un]
        exact hle
      · have := hlt i.1 (mem_subtype.1 hi)
        rwa [yT] at this
  · rintro ⟨hst, hcond⟩
    apply isStable_of
    · rintro y ⟨yD, yW⟩
      have : y = lift (fun i => y i.1) := by
        funext i
        by_cases hi : i ∈ T
        · exact (ls (fun i => y i.1) ⟨i, hi⟩).symm
        · exact (yD i hi).trans (lo (fun i => y i.1) i hi).symm
      rw [this]; exact imp _ (hW yW)
    · intro x hx y hy hdom
      have := down x y (fun d hd => (hx.1 d hd).trans (hy.1 d hd).symm)
        (by rw [zsum _ (hW hx.2), zsum _ (hW hy.2)]) hdom
      exact hst.internal hx.2 hy.2 this
    · intro y hy hn
      have y0 : ∀ i, 0 ≤ y i := fun i => h0 i ▸ hy.2 i
      set yT : T → ℝ := fun i => y i.1 with hyT
      have tot : (∑ i, yT i) + ∑ i ∈ Tᶜ, y i = v univ := by rw [← hy.1, split]
      -- points strictly above `yT` with total at most `q` are dominated
      have done : ∀ x ∈ W, Dominates v (lift x) y → ∃ x' ∈ lifted T c W, Dominates v x' y :=
        fun x hx hdom => ⟨_, lmem x hx, hdom⟩
      have inner : ∀ z ∈ imputations w, z ∉ W → (∀ i, yT i ≤ z i) →
          ∃ x' ∈ lifted T c W, Dominates v x' y := by
        intro z zimp zW zy
        obtain ⟨x, xW, P, ne, hle, hlt⟩ := hst.external zimp zW
        have nu : P ≠ univ := proper x z (by rw [zsum x (hW xW), zsum z zimp]) P ne hlt
        exact done x xW (up x y P ne nu hle fun i hi => lt_of_le_of_lt (zy i) (hlt i hi))
      -- use of the condition
      have viaCond : (∃ d ∈ Tᶜ, y d < c d) → ∀ z : T → ℝ, (∀ i, yT i ≤ z i) → q v T c < ∑ i, z i →
          (∑ i, z i ≤ q v T c + ∑ d ∈ Tᶜ.filter (fun d => y d < c d), c d) →
          ∃ x' ∈ lifted T c W, Dominates v x' y := by
        rintro ⟨d0, hd0, lt0⟩ z zy zq zle
        set U := Tᶜ.filter (fun d => y d < c d) with hU
        obtain ⟨x, xW, S, SU, P, ne, hle, hlt⟩ := hcond U ⟨d0, mem_filter.2 ⟨hd0, lt0⟩⟩
          (filter_subset _ _) (fun d hd => lt_of_le_of_lt (y0 d) (mem_filter.1 hd).2)
          z (fun i => (y0 _).trans (zy i)) zq zle
        have SD : ∀ d ∈ S, d ∉ T := fun d hd => mem_compl.1 (mem_filter.1 (SU hd)).1
        have dis : Disjoint S (P.map (Function.Embedding.subtype _)) := by
          refine disjoint_left.2 fun d hd hd' => ?_
          obtain ⟨j, -, rfl⟩ := mem_map.1 hd'
          exact SD _ hd j.2
        refine done x xW ⟨S ∪ P.map (Function.Embedding.subtype _), ?_, ?_, fun i hi => ?_⟩
        · rcases ne with h | h
          · exact h.mono subset_union_left
          · exact h.map.mono subset_union_right
        · rw [sum_union dis, msum, sum_congr rfl fun d hd => lo x d (SD d hd),
            sum_congr rfl fun i _ => ls x i]
          exact hle
        · rcases mem_union.1 hi with h | h
          · rw [lo x i (SD i h)]; exact (mem_filter.1 (SU h)).2
          · obtain ⟨j, hj, rfl⟩ := mem_map.1 h
            exact (lt_of_le_of_lt (zy j) (hlt j hj)).trans_eq (ls x j).symm
      -- the underpaid players of `D` lose at most `c(U)`
      have bound : ∑ i, yT i ≤ q v T c + ∑ d ∈ Tᶜ.filter (fun d => y d < c d), c d := by
        have h1 := sum_filter_add_sum_filter_not Tᶜ (fun d => y d < c d) y
        have h2 := sum_filter_add_sum_filter_not Tᶜ (fun d => y d < c d) c
        have h3 : ∑ d ∈ Tᶜ.filter (fun d => ¬ y d < c d), c d
            ≤ ∑ d ∈ Tᶜ.filter (fun d => ¬ y d < c d), y d :=
          sum_le_sum fun d hd => not_lt.1 (mem_filter.1 hd).2
        have h4 : 0 ≤ ∑ d ∈ Tᶜ.filter (fun d => y d < c d), y d := sum_nonneg fun d _ => y0 d
        linarith
      have card0 : (0 : ℝ) < Fintype.card T := by exact_mod_cast Fintype.card_pos
      rcases lt_trichotomy (∑ i, yT i) (q v T c) with a | a | a
      · set g := (q v T c - ∑ i, yT i) / Fintype.card T with hg
        have gpos : 0 < g := div_pos (by linarith) card0
        set z : T → ℝ := fun i => yT i + g with hz
        have zs : ∑ i, z i = q v T c := by
          simp only [hz]
          rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, hg]
          field_simp; ring
        have zimp : z ∈ imputations w := wlow z (fun i => add_nonneg (y0 _) gpos.le) zs
        have zy : ∀ i : T, yT i < z i := fun i => by simp only [hz]; linarith
        by_cases zW : z ∈ W
        · refine done z zW ⟨T, hT, ?_, fun i hi => ?_⟩
          · rw [← mapT, msum, sum_congr rfl fun i _ => ls z i, zs, mapT]; exact hq
          · rw [show lift z i = z ⟨i, hi⟩ from ls z ⟨i, hi⟩]; exact zy ⟨i, hi⟩
        · exact inner z zimp zW fun i => (zy i).le
      · by_cases under : ∃ d ∈ Tᶜ, y d < c d
        swap
        · push Not at under
          have eqD : ∀ d ∈ Tᶜ, c d = y d :=
            (sum_eq_sum_iff_of_le under).1 (by linarith)
          have yimp : yT ∈ imputations w := wlow yT (fun i => y0 _) a
          have yW : yT ∉ W := fun h => hn ⟨fun d hd => (eqD d (mem_compl.2 hd)).symm, h⟩
          exact inner yT yimp yW fun i => le_rfl
        · obtain ⟨d0, hd0, lt0⟩ := under
          have cU : 0 < ∑ d ∈ Tᶜ.filter (fun d => y d < c d), c d :=
            sum_pos (fun d hd => lt_of_le_of_lt (y0 d) (mem_filter.1 hd).2)
              ⟨d0, mem_filter.2 ⟨hd0, lt0⟩⟩
          set g := (∑ d ∈ Tᶜ.filter (fun d => y d < c d), c d) / Fintype.card T with hg
          have gpos : 0 < g := div_pos cU card0
          have zs : ∑ i, (yT i + g) = q v T c + ∑ d ∈ Tᶜ.filter (fun d => y d < c d), c d := by
            rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, hg, a]
            field_simp
          exact viaCond ⟨d0, hd0, lt0⟩ (fun i => yT i + g) (fun i => by linarith)
            (by rw [zs]; linarith) zs.le
      · have under : ∃ d ∈ Tᶜ, y d < c d := by
          by_contra h
          push Not at h
          have := sum_le_sum h
          linarith
        exact viaCond under yT (fun i => le_rfl) a bound

end VNM.Product

#print axioms VNM.Product.criterion
