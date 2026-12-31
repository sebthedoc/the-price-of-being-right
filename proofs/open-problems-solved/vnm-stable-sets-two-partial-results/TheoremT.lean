import FreePayment
import Trap

/-!
EXISTENCE-v41, Appendix E, Theorem T, short form. `d` is paid `c`, `e` nothing. If every `z` with
`z(T) = v N` has an imputation `x` of the reduced game with `x` and all its dominators inside `B(z)`,
then `{x_d = c, x_e = 0} × W` is stable for **every** stable set `W` of the reduced game.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Finset

namespace VNM.TheoremT

open VNM.Product

variable {N : Type*} [Fintype N] [DecidableEq N] (v : Finset N → ℝ) (T : Finset N)

/-- `x` beats `z` on a `P` it can afford, alone or with `d`. -/
def B (d : N) (c : ℝ) (cc : N → ℝ) (z x : T → ℝ) : Prop :=
  ∃ P : Finset T, P.Nonempty ∧ P ≠ univ ∧ (∀ i ∈ P, z i < x i) ∧
    ∑ i ∈ P, x i ≤ max (sub v T cc P)
      (v (insert d (P.map (Function.Embedding.subtype _))) - c)

/-- **Theorem T**. -/
theorem theoremT (h0 : ∀ i, v {i} = 0) (sa : Superadditive v) (vN : 0 ≤ v univ)
    (hT : T.Nonempty) (d e : N) (de : d ≠ e) (hTc : Tᶜ = {d, e}) (hM : v (univ.erase e) = v univ)
    (c : ℝ) (c0 : 0 ≤ c) (q0 : 0 ≤ v univ - c) (cc : N → ℝ)
    (hcc : cc = fun i => if i = d then c else 0)
    (hq : v univ - c ≤ v T ∨ core (sub v T cc) = ∅)
    (trap : ∀ z : T → ℝ, (∀ i, 0 ≤ z i) → ∑ i, z i = v univ →
      ∃ x ∈ imputations (sub v T cc), B v T d c cc z x ∧
        ∀ x' ∈ imputations (sub v T cc), Dominates (sub v T cc) x' x → B v T d c cc z x')
    (W : Set (T → ℝ)) (hW : IsStable (sub v T cc) W) : IsStable v (lifted T cc W) := by
  have : Nonempty T := hT.to_subtype
  have n0 : (0:ℝ) < Fintype.card T := by exact_mod_cast Fintype.card_pos
  -- `W` meets `B(z)` for every underpaid `z`
  have dom : ∀ z : T → ℝ, (∀ i, 0 ≤ z i) → ∑ i, z i ≤ v univ →
      ∃ x ∈ W, B v T d c cc z x := by
    intro z z0 zle
    set t := (v univ - ∑ i, z i) / Fintype.card T with ht
    have t0 : 0 ≤ t := div_nonneg (by linarith) n0.le
    set z' : T → ℝ := fun i => z i + t with hz'
    have z's : ∑ i, z' i = v univ := by
      rw [hz', sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ht,
        mul_div_cancel₀ _ n0.ne']
      ring
    obtain ⟨x, xI, xB, xD⟩ := trap z' (fun i => add_nonneg (z0 i) t0) z's
    have down : ∀ u : T → ℝ, B v T d c cc z' u → B v T d c cc z u := by
      rintro u ⟨P, ne, pr, lt, le⟩
      exact ⟨P, ne, pr, fun i hi => lt_of_le_of_lt (le_add_of_nonneg_right t0) (lt i hi), le⟩
    by_cases xW : x ∈ W
    · exact ⟨x, xW, down x xB⟩
    · obtain ⟨x', x'W, k⟩ := hW.external xI xW
      exact ⟨x', x'W, down x' (xD x' (hW.1 x'W) k)⟩
  rcases hq with hq | hcore
  swap
  · refine FreePayment.free_payment v T h0 sa vN d e de hTc hM c c0 cc hcc hcore W hW ?_
    intro z z0 _ zle
    obtain ⟨x, xW, P, ne, -, lt, le⟩ := dom z z0 zle
    exact ⟨x, xW, P, ne, lt, le⟩
  · have outT : ∀ i, i ∉ T ↔ i = d ∨ i = e := fun i => by
      rw [← mem_compl, hTc, mem_insert, mem_singleton]
    have dT : d ∉ T := (outT d).2 (Or.inl rfl)
    have eT : e ∉ T := (outT e).2 (Or.inr rfl)
    have ccd : cc d = c := by rw [hcc]; exact if_pos rfl
    have cce : cc e = 0 := by rw [hcc]; exact if_neg de.symm
    have qv : q v T cc = v univ - c := by
      unfold q; rw [hTc, sum_pair de, ccd, cce, add_zero]
    refine Trap.stable_of_dominating v T cc h0 hT (fun i _ => ?_) (by rw [qv]; exact q0)
      (by rw [qv]; exact hq) W hW ?_
    · rw [hcc]; dsimp only; split_ifs
      exacts [c0, le_rfl]
    intro y hy une zq _
    have y0 : ∀ i, 0 ≤ y i := fun i => by have := hy.2 i; rwa [h0] at this
    -- only `d` can be underpaid
    have yd : y d < c := by
      obtain ⟨i, hi⟩ := une
      rw [CoreAlone.under, mem_filter, hTc, mem_insert, mem_singleton] at hi
      obtain ⟨rfl | rfl, lt⟩ := hi
      · rwa [ccd] at lt
      · rw [cce] at lt
        exact absurd lt (not_lt.2 (y0 _))
    have tot : (∑ i : T, y i.1) + (y d + y e) = v univ := by
      rw [← hy.1, ← sum_add_sum_compl T y, sum_coe_sort T y, hTc, sum_pair de]
    obtain ⟨x, xW, P, ne, pr, lt, le⟩ := dom (fun i => y i.1) (fun i => y0 _)
      (by linarith [y0 d, y0 e])
    set X := CoreAlone.point T cc x with hX
    have XT : ∀ i : T, X i.1 = x i := fun i => by
      rw [hX]; unfold CoreAlone.point; simp only [dif_pos i.2, Subtype.coe_eta]
    have Xd : X d = c := by
      rw [hX]; unfold CoreAlone.point; rw [dif_neg dT, ccd]
    refine ⟨x, xW, ?_⟩
    have msum : ∑ i ∈ P.map (Function.Embedding.subtype _), X i = ∑ i ∈ P, x i := by
      rw [sum_map]; exact sum_congr rfl fun i _ => XT i
    have beats : ∀ i ∈ P.map (Function.Embedding.subtype _), y i < X i := fun i hi => by
      obtain ⟨j, hj, rfl⟩ := mem_map.1 hi
      exact (lt j hj).trans_eq (XT j).symm
    have wP : sub v T cc P = v (P.map (Function.Embedding.subtype _)) := if_neg pr
    rcases le_max_iff.1 le with k | k
    · exact ⟨P.map (Function.Embedding.subtype _), ne.map, by rw [msum, ← wP]; exact k, beats⟩
    · have dP : d ∉ P.map (Function.Embedding.subtype _) := fun h => by
        obtain ⟨j, -, e'⟩ := mem_map.1 h
        have e'' : (j : N) = d := e'
        exact dT (e'' ▸ j.2)
      refine ⟨insert d (P.map (Function.Embedding.subtype _)), insert_nonempty _ _, ?_,
        fun i hi => ?_⟩
      · rw [sum_insert dP]
        change X d + ∑ i ∈ P.map (Function.Embedding.subtype _), X i ≤ _
        rw [Xd, msum]; linarith
      · rcases mem_insert.1 hi with k | hi
        · rw [k]
          change y d < X d
          rw [Xd]; exact yd
        · exact beats i hi

end VNM.TheoremT

#print axioms VNM.TheoremT.theoremT
