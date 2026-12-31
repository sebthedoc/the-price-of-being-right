import CoreAlone

/-!
EXISTENCE-v38, App. D s. 16.2, Lemma P: a free payment. `d` is paid any `c ≥ 0`, `e` nothing, the
others divide by a stable set of the reduced game at total `v N - c`, whose core is empty.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Finset

namespace VNM.FreePayment

open VNM.Product

variable {N : Type*} [Fintype N] [DecidableEq N] (v : Finset N → ℝ) (T : Finset N)

/-- **Lemma P**. `T = N - {d, e}`, `w = sub v T cc` has total `q = v N - c`. -/
theorem free_payment (h0 : ∀ i, v {i} = 0) (sa : Superadditive v) (vN : 0 ≤ v univ)
    (d e : N) (de : d ≠ e) (hTc : Tᶜ = {d, e}) (hM : v (univ.erase e) = v univ)
    (c : ℝ) (c0 : 0 ≤ c) (cc : N → ℝ) (hcc : cc = fun i => if i = d then c else 0)
    (hcore : core (sub v T cc) = ∅) (W : Set (T → ℝ)) (hW : IsStable (sub v T cc) W)
    (dom : ∀ z : T → ℝ, (∀ i, 0 ≤ z i) → v univ - c < ∑ i, z i → ∑ i, z i ≤ v univ →
      ∃ x ∈ W, ∃ P : Finset T, P.Nonempty ∧ (∀ i ∈ P, z i < x i) ∧
        ∑ i ∈ P, x i ≤ max (sub v T cc P)
          (v (insert d (P.map (Function.Embedding.subtype _))) - c)) :
    IsStable v (lifted T cc W) := by
  set w := sub v T cc with hw
  have outT : ∀ i, i ∉ T ↔ i = d ∨ i = e := fun i => by
    rw [← mem_compl, hTc, mem_insert, mem_singleton]
  have dT : d ∉ T := (outT d).2 (Or.inl rfl)
  have eT : e ∉ T := (outT e).2 (Or.inr rfl)
  have ccd : cc d = c := by rw [hcc]; exact ite_eq_left rfl
  have cce : cc e = 0 := by rw [hcc]; exact ite_eq_right de.symm
  have insT : insert d T = univ.erase e := by
    ext i
    rw [mem_insert, mem_erase]
    constructor
    · rintro (rfl | h)
      · exact ⟨de, mem_univ _⟩
      · exact ⟨fun k => eT (k ▸ h), mem_univ _⟩
    · rintro ⟨h, -⟩
      by_cases k : i ∈ T
      · exact Or.inr k
      · rcases (outT i).1 k with k | k
        · exact Or.inl k
        · exact absurd k h
  have qv : q v T cc = v univ - c := by
    unfold q; rw [hTc, sum_pair de, ccd, cce, add_zero]
  have wT : w univ = v univ - c := by rw [← qv, hw]; exact ite_eq_left rfl
  have wS : ∀ P : Finset T, P ≠ univ → w P = v (P.map (Function.Embedding.subtype _)) :=
    fun P hP => by rw [hw]; exact ite_eq_right hP
  have msum : ∀ (y : N → ℝ) (P : Finset T),
      ∑ i ∈ P.map (Function.Embedding.subtype _), y i = ∑ i ∈ P, y i.1 := fun y P => sum_map _ _ _
  set lift : (T → ℝ) → N → ℝ := fun z i => if h : i ∈ T then z ⟨i, h⟩ else cc i with hlift
  have ls : ∀ z (i : T), lift z i.1 = z i := fun z i => by
    simp only [hlift, dite_eq_left i.2, Subtype.coe_eta]
  have lo : ∀ z, ∀ i ∉ T, lift z i = cc i := fun z i h => by simp only [hlift, dite_eq_right h]
  have lres : ∀ z, (fun i : T => lift z i.1) = z := fun z => funext (ls z)
  have lmem : ∀ z ∈ W, lift z ∈ lifted T cc W := fun z hz => ⟨lo z, by rw [lres]; exact hz⟩
  have split : ∀ y : N → ℝ, ∑ i, y i = (∑ i : T, y i.1) + (y d + y e) := fun y => by
    rw [← sum_add_sum_compl T y, sum_coe_sort T y, hTc, sum_pair de]
  have wimp : ∀ z ∈ W, ∑ i, z i = v univ - c := fun z hz => (hW.1 hz).1.trans wT
  have single : ∀ i : T, ({i} : Finset T) ≠ univ → w {i} = 0 := fun i h => by
    rw [wS _ h, map_singleton, h0]
  -- the total left for `T` is not negative
  have q0 : 0 ≤ v univ - c := by
    by_contra h
    rw [not_le] at h
    obtain ⟨x, xW, P, ⟨j, jP⟩, lt, -⟩ := dom (fun _ => 0) (fun _ => le_rfl)
      (by rw [sum_const_zero]; exact h) (by rw [sum_const_zero]; exact vN)
    have nn : ∀ i : T, 0 ≤ x i := fun i => by
      by_cases k : ({i} : Finset T) = univ
      · have : j = i := mem_singleton.1 (k ▸ mem_univ j)
        exact this ▸ (lt j jP).le
      · rw [← single i k]; exact (hW.1 xW).2 i
    have := sum_nonneg (s := univ) (f := x) (fun i _ => nn i)
    linarith [wimp x xW]
  have xnn : ∀ x ∈ W, ∀ i : T, 0 ≤ x i := fun x xW i => by
    by_cases k : ({i} : Finset T) = univ
    · have e1 : w {i} = v univ - c := by rw [k, wT]
      have := (hW.1 xW).2 i
      linarith
    · rw [← single i k]; exact (hW.1 xW).2 i
  have Kimp : lifted T cc W ⊆ imputations v := by
    rintro y ⟨y1, y2⟩
    refine ⟨?_, fun i => ?_⟩
    · rw [split, wimp _ y2, y1 d dT, y1 e eT, ccd, cce]; ring
    · rw [h0]
      by_cases h : i ∈ T
      · exact xnn _ y2 ⟨i, h⟩
      · rw [y1 i h, hcc]; dsimp only; split_ifs
        exacts [c0, le_rfl]
  -- external stability for points that pay `e` nothing
  have ext0 : ∀ y ∈ imputations v, y e = 0 → y ∉ lifted T cc W →
      ∃ x ∈ lifted T cc W, Dominates v x y := by
    intro y hy ye out
    set z : T → ℝ := fun i => y i.1 with hz
    have z0 : ∀ i, 0 ≤ z i := fun i => by have := hy.2 i.1; rwa [h0] at this
    have zs : (∑ i, z i) + y d = v univ := by
      have := split y
      rw [hy.1, ye, add_zero] at this
      exact this.symm
    -- a domination inside `T`
    have inside : ∀ (x' : T → ℝ) (P : Finset T), x' ∈ W → P.Nonempty → P ≠ univ →
        ∑ i ∈ P, x' i ≤ w P → (∀ i ∈ P, z i < x' i) →
        ∃ x ∈ lifted T cc W, Dominates v x y := by
      intro x' P xW ne pr le lt
      refine ⟨lift x', lmem x' xW, P.map (Function.Embedding.subtype _), ne.map, ?_, fun i hi => ?_⟩
      · rw [msum, ← wS P pr, sum_congr rfl fun i _ => ls x' i]; exact le
      · obtain ⟨j, hj, rfl⟩ := mem_map.1 hi
        exact (lt j hj).trans_eq (ls x' j).symm
    rcases lt_trichotomy (y d) c with yd | yd | yd
    · obtain ⟨x', xW, P, ne, lt, le⟩ := dom z z0 (by linarith)
        (by have := hy.2 d; rw [h0] at this; linarith)
      by_cases k : ∑ i ∈ P, x' i ≤ v (insert d (P.map (Function.Embedding.subtype _))) - c
      · have dP : d ∉ P.map (Function.Embedding.subtype _) := fun h => by
          obtain ⟨j, -, e'⟩ := mem_map.1 h
          have e'' : (j : N) = d := e'
          exact dT (e'' ▸ j.2)
        refine ⟨lift x', lmem x' xW, insert d (P.map (Function.Embedding.subtype _)),
          insert_nonempty _ _, ?_, fun i hi => ?_⟩
        · rw [sum_insert dP, lo x' d dT, ccd, msum, sum_congr rfl fun i _ => ls x' i]; linarith
        · rcases mem_insert.1 hi with rfl | hi
          · rw [lo x' _ dT, ccd]; exact yd
          · obtain ⟨j, hj, rfl⟩ := mem_map.1 hi
            exact (lt j hj).trans_eq (ls x' j).symm
      · rw [not_le] at k
        have le' : ∑ i ∈ P, x' i ≤ w P := by
          rcases le_max_iff.1 le with h | h
          · exact h
          · exact absurd h (not_le.2 k)
        refine inside x' P xW ne (fun pr => ?_) le' lt
        rw [pr, wimp x' xW, show (univ : Finset T).map (Function.Embedding.subtype _) = T by
          ext i; simp, insT, hM] at k
        exact lt_irrefl _ k
    · have zq : ∑ i, z i = v univ - c := by linarith
      have zW : z ∉ W := fun h => out ⟨fun i hi => by
        rcases (outT i).1 hi with rfl | rfl
        · rw [ccd]; exact yd
        · rw [cce]; exact ye, h⟩
      have zI : z ∈ imputations w := by
        refine ⟨zq.trans wT.symm, fun i => ?_⟩
        by_cases k : ({i} : Finset T) = univ
        · rw [k, wT, ← zq, ← k, sum_singleton]
        · rw [single i k]; exact z0 i
      obtain ⟨x', xW, R, ne, le, lt⟩ := hW.external zI zW
      refine inside x' R xW ne (fun pr => ?_) le lt
      have := sum_lt_sum_of_nonempty ne lt
      rw [pr, wimp x' xW, zq] at this
      exact lt_irrefl _ this
    · have zq : ∑ i, z i < v univ - c := by linarith
      have : Nonempty T := by
        by_contra h
        rw [not_nonempty_iff] at h
        have Te : T = ∅ := eq_empty_of_forall_notMem fun i hi => h.elim ⟨i, hi⟩
        have e1 : v univ = 0 := by
          rw [← hM, ← insT, Te, insert_empty_eq, h0]
        have e2 : ∑ i, z i = 0 := by
          rw [univ_eq_empty, sum_empty]
        linarith
      have n0 : (0:ℝ) < Fintype.card T := by exact_mod_cast Fintype.card_pos
      set t := (v univ - c - ∑ i, z i) / Fintype.card T with ht
      have t0 : 0 < t := div_pos (by linarith) n0
      set z' : T → ℝ := fun i => z i + t with hz'
      have z's : ∑ i, z' i = v univ - c := by
        rw [hz', sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ht,
          mul_div_cancel₀ _ n0.ne']
        ring
      have z'I : z' ∈ imputations w := by
        refine ⟨z's.trans wT.symm, fun i => ?_⟩
        by_cases k : ({i} : Finset T) = univ
        · rw [k, wT, ← z's, ← k, sum_singleton]
        · rw [single i k]; linarith [z0 i, show z' i = z i + t from rfl]
      have gt : ∀ i, z i < z' i := fun i => lt_add_of_pos_right _ t0
      by_cases z'W : z' ∈ W
      · have : z' ∉ core w := by rw [hcore]; exact Set.notMem_empty _
        have : ∃ P : Finset T, ∑ i ∈ P, z' i < w P := by
          by_contra h
          push Not at h
          exact this ⟨z'I, h⟩
        obtain ⟨P, lt⟩ := this
        have ne : P.Nonempty := by
          rcases P.eq_empty_or_nonempty with rfl | h
          · rw [sum_empty] at lt
            by_cases k : (∅ : Finset T) = univ
            · exact absurd k.symm univ_nonempty.ne_empty
            · rw [wS _ k, map_empty] at lt
              have := sa ∅ ∅ (disjoint_empty_left _)
              rw [union_empty] at this; linarith
          · exact h
        refine inside z' P z'W ne (fun pr => ?_) lt.le fun i _ => gt i
        rw [pr, wT, z's] at lt
        exact lt_irrefl _ lt
      · obtain ⟨x', xW, R, ne, le, lt⟩ := hW.external z'I z'W
        refine inside x' R xW ne (fun pr => ?_) le fun i hi => (gt i).trans (lt i hi)
        have := sum_lt_sum_of_nonempty ne lt
        rw [pr, wimp x' xW, z's] at this
        exact lt_irrefl _ this
  refine isStable_of Kimp (fun x hx y hy => ?_) (fun y hy out => ?_)
  · rintro ⟨R, ne, le, lt⟩
    have RT : ∀ i ∈ R, i ∈ T := fun i hi => by
      by_contra h
      have := lt i hi
      rw [hx.1 i h, hy.1 i h] at this
      exact lt_irrefl _ this
    set P : Finset T := R.subtype (fun i => i ∈ T) with hP
    have map : P.map (Function.Embedding.subtype _) = R := by
      rw [hP, subtype_map, filter_true_of_mem RT]
    have ne' : P.Nonempty := by
      rw [← map_nonempty (f := Function.Embedding.subtype _), map]; exact ne
    have lt' : ∀ i ∈ P, y i.1 < x i.1 := fun i hi => lt i.1 (mem_subtype.1 hi)
    have pr : P ≠ univ := fun k => by
      have := sum_lt_sum_of_nonempty ne' lt'
      rw [k, wimp _ hy.2, wimp _ hx.2] at this
      exact lt_irrefl _ this
    exact hW.internal hx.2 hy.2 ⟨P, ne', by rw [wS P pr, map, ← msum x, map]; exact le, lt'⟩
  · by_cases ye : y e = 0
    · exact ext0 y hy ye out
    have yepos : 0 < y e := by
      have := hy.2 e; rw [h0] at this
      exact lt_of_le_of_ne this (Ne.symm ye)
    set M := univ.erase e with hMdef
    have Mne : M.Nonempty := ⟨d, mem_erase.2 ⟨de, mem_univ d⟩⟩
    have n0 : (0:ℝ) < M.card := by exact_mod_cast card_pos.2 Mne
    set t := y e / M.card with ht
    have t0 : 0 < t := div_pos yepos n0
    set y' : N → ℝ := fun i => if i = e then 0 else y i + t with hy'
    have y'e : y' e = 0 := ite_eq_left rfl
    have gt : ∀ i ∈ M, y i < y' i := fun i hi => by
      simp only [hy', ite_eq_right (mem_erase.1 hi).1]; linarith
    have sumM : ∑ i ∈ M, y' i = v univ := by
      have : ∀ i ∈ M, y' i = y i + t := fun i hi => by
        simp only [hy', ite_eq_right (mem_erase.1 hi).1]
      rw [sum_congr rfl this, sum_add_distrib, sum_const, nsmul_eq_mul, ht,
        mul_div_cancel₀ _ n0.ne', hMdef, sum_erase_add univ y (mem_univ e), hy.1]
    have y'I : y' ∈ imputations v := by
      refine ⟨?_, fun i => ?_⟩
      · rw [← sum_erase_add univ y' (mem_univ e), ← hMdef, sumM, y'e, add_zero]
      · rw [h0]
        by_cases k : i = e
        · rw [k, y'e]
        · have := hy.2 i; rw [h0] at this
          linarith [gt i (mem_erase.2 ⟨k, mem_univ i⟩)]
    by_cases y'K : y' ∈ lifted T cc W
    · exact ⟨y', y'K, M, Mne, by rw [sumM, hMdef, hM], gt⟩
    · obtain ⟨x, xK, R, ne, le, lt⟩ := ext0 y' y'I y'e y'K
      refine ⟨x, xK, R, ne, le, fun i hi => lt_trans (gt i ?_) (lt i hi)⟩
      refine mem_erase.2 ⟨fun k => ?_, mem_univ i⟩
      have := lt i hi
      rw [k, y'e, xK.1 e eT, cce] at this
      exact lt_irrefl _ this

#print axioms free_payment

end VNM.FreePayment
