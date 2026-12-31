import LemmaF
import Joint

/-!
Near-equal games in which some pair lies in four strong triples (Lemma F, EXISTENCE §16.3 corrected,
`LemmaF.lean`), and the joint statement that adds this class.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

open Finset
open scoped Classical

namespace VNM.Strip

open VNM.NearEqualAll VNM.LargeNear VNM.ZeroD

variable {v : Finset (Fin 6) → ℝ} {a b ε : ℝ}

/-- Some pair of players lies in four strong triples. -/
def HasFour (v : Finset (Fin 6) → ℝ) : Prop :=
  ∃ d e : Fin 6, d ≠ e ∧ ∀ t, t ≠ d → t ≠ e → St v {d, e, t}

/-- The same on a system `m` of the finite table. -/
def hasFour (m : ℕ) : Bool :=
  (List.finRange 6).any fun d => (List.finRange 6).any fun e => d != e && deg m d e == 4

set_option maxRecDepth 100000 in
/-- 596 systems have such a pair; 96 of them are among the 428 without four all-strong players; 332
systems have neither. -/
lemma counts : ((List.range 1024).filter hasFour).length = 596 ∧
    ((List.range 1024).filter fun m => !hasQ m && hasFour m).length = 96 ∧
    ((List.range 1024).filter fun m => !hasQ m && !hasFour m).length = 332 := by decide

/-- **Lemma F for near-equal games**: a pair in four strong triples, `2b + 3a + 5ε < 1`. -/
theorem four (h : Near v a b ε) (a0 : 0 < a) (a11 : a < 1 / 11) (ε10 : ε ≤ a / 10)
    (b1 : 2 * b + 3 * a + 5 * ε < 1) (hF : HasFour v) : Solvable v := by
  have ε0 : 0 ≤ ε := (abs_nonneg _).trans (h.pairs {0, 1} (by decide))
  have S : Setting v a b ε := ⟨h, a0, a11, by linarith, by linarith⟩
  obtain ⟨d, e, de, strong⟩ := hF
  set T : Finset (Fin 6) := univ \ {d, e} with hT
  have four' : T.card = 4 := by
    rw [hT, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair de]
  have hTc : Tᶜ = {d, e} := by
    rw [hT, compl_eq_univ_sdiff, _root_.sdiff_sdiff_eq_self (subset_univ _)]
  have out : ∀ t ∈ T, t ≠ d ∧ t ≠ e := fun t ht => by
    have := (mem_sdiff.1 ht).2
    simpa [not_or] using this
  have vc : ∀ R U : Finset (Fin 6), Rᶜ = U → v U = 1 - v R := fun R U c => by
    have := h.cs R
    rw [c, h.one] at this
    linarith
  have c3 : ∀ t ∈ T, ({d, e, t} : Finset (Fin 6)).card = 3 := fun t ht => by
    rw [card_insert_of_notMem (by simp [de, (out t ht).1.symm]), card_pair (out t ht).2.symm]
  set β := max ((a + ε) / 2) ((b + ε) / 3) with hβ
  have pde := S.pair d e de
  have βs : β < 1 / 4 - v {d, e} ∧ β < 1 / 3 - 2 * (a + ε) ∧ β < (1 / 3 - v {d, e}) / 2 ∧
      β < 1 / 3 - v {d, e} - (a + ε) := by
    refine ⟨max_lt ?_ ?_, max_lt ?_ ?_, max_lt ?_ ?_, max_lt ?_ ?_⟩ <;> linarith [pde.2]
  have H : VNM.LemmaF.Hyp v T d e (a + ε) (b + ε) (a + ε) β := by
    refine ⟨h.zero, ?_, h.sa, h.one, de, hTc, four', vc _ _ (by rw [← hTc, compl_compl]),
      fun t ht => ?_, fun i _ j _ ij => (S.pair i j ij).2, fun t ht => ?_,
      fun t ht => (S.pair e t (out t ht).2.symm).2, le_max_left _ _, le_max_right _ _,
      by linarith [pde.2], by linarith [βs.2.2.2], by linarith [βs.1], by linarith [βs.2.2.1],
      by linarith [pde.2], by linarith [pde.2], by linarith [pde.2]⟩
    · have := vc univ ∅ compl_univ
      rw [this, h.one, sub_self]
    · refine vc {e, t} _ ?_
      have et : e ≠ t := (out t ht).2.symm
      have dt : d ≠ t := (out t ht).1.symm
      ext i
      simp only [mem_compl, mem_insert, mem_singleton, mem_erase, hT, mem_sdiff, mem_univ,
        true_and, not_or]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases c : i = d
        · exact Or.inl c
        · exact Or.inr ⟨h2, c, h1⟩
      · rintro (rfl | ⟨h1, -, h3⟩)
        · exact ⟨de, dt⟩
        · exact ⟨h3, h1⟩
    · have c : ({d, e, t} : Finset (Fin 6))ᶜ = T.erase t := by
        ext i
        simp only [mem_compl, mem_insert, mem_singleton, mem_erase, hT, mem_sdiff, mem_univ,
          true_and, not_or]
        tauto
      have := vc _ _ c
      have := (S.strong _ (c3 t ht) (strong t (out t ht).1 (out t ht).2)).1
      linarith
  exact H.solvable

/-- **The joint statement**, `0 < a ≤ 1/15`, `ε ≤ a/25`, `b + ε ≤ 1/2`: every system with a pair in
four strong triples, every `b`; every system for `b < 3a/2` (with `13ε ≤ 3a/2 - b`) or
`2a + 5ε < b`; systems with four all-strong players for `a + 2ε ≤ b` (every `b` if `ε ≤ a/30`). -/
theorem joint (h : Near v a b ε) (a0 : 0 < a) (a15 : a ≤ 1 / 15) (ε25 : ε ≤ a / 25)
    (bε : b + ε ≤ 1 / 2)
    (range : HasFour v ∨ (HasQ v ∧ ε ≤ a / 30) ∨ (HasQ v ∧ a + 2 * ε ≤ b) ∨
      (b < 3 * a / 2 ∧ 13 * ε ≤ 3 * a / 2 - b) ∨ 2 * a + 5 * ε < b) : Solvable v := by
  have ε0 : 0 ≤ ε := (abs_nonneg _).trans (h.pairs {0, 1} (by decide))
  have a11 : a < 1 / 11 := by linarith
  by_cases c : 2 * a + 5 * ε < b
  · exact VNM.Joint.near_all h a0 a15 ε25 c bε
  have c' := not_lt.1 c
  rcases range with hF | ⟨hQ, e⟩ | ⟨hQ, e⟩ | ⟨b1, b2⟩ | e
  · exact four h a0 a11 (by linarith) (by linarith) hF
  · exact VNM.Joint.withQ h a0 a11 e bε hQ
  · exact VNM.Joint.near_joint h a0 a11 ε25 bε (Or.inr (Or.inl ⟨hQ, e, c'⟩))
  · exact VNM.Joint.near_joint h a0 a11 ε25 bε (Or.inl ⟨b1, b2⟩)
  · exact absurd e c

/-! ## A member in the strip -/

/-- Strong iff the triple contains player `5`; `a = 1/20`, `b = 9/100`. -/
def tw (S : Finset (Fin 6)) : ℕ :=
  if S.card ≤ 1 then 0
  else if S.card = 2 then 5
  else if S.card = 3 then (if 5 ∈ S then 91 else 9)
  else if S.card = 4 then 95
  else 100

noncomputable def member : Finset (Fin 6) → ℝ := fun S => (tw S : ℝ) / 100

set_option maxRecDepth 100000 in
lemma tw_add : ∀ S U : Finset (Fin 6), Disjoint S U → tw S + tw U ≤ tw (S ∪ U) := by decide

set_option maxRecDepth 100000 in
lemma tw_compl : ∀ S : Finset (Fin 6), tw S + tw Sᶜ = tw univ := by decide

lemma member_near : Near member (1 / 20) (9 / 100) 0 := by
  have val : ∀ (S : Finset (Fin 6)) (n : ℕ), tw S = n → member S = n / 100 :=
    fun S n h => by unfold member; rw [h]
  refine ⟨fun i => ?_, fun S U dis => ?_, fun S => ?_, ?_, fun S k => ?_, fun S k => ?_⟩
  · rw [val _ 0 (by unfold tw; rw [if_pos (by rw [card_singleton])])]; norm_num
  · unfold member
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast tw_add S U dis) (by norm_num)
  · unfold member
    rw [← add_div]
    congr 1
    exact_mod_cast tw_compl S
  · rw [val univ 100 (by decide)]; norm_num
  · rw [val S 5 (by unfold tw; rw [k]; rfl)]; norm_num
  · by_cases z : (5 : Fin 6) ∈ S
    · rw [val S 91 (by unfold tw; rw [k, if_pos z]; rfl)]
      right; norm_num
    · rw [val S 9 (by unfold tw; rw [k, if_neg z]; rfl)]
      left; norm_num

lemma member_hasFour : HasFour member := by
  refine ⟨0, 5, by decide, fun t t0 t5 => Or.inl ?_⟩
  have : ∀ t : Fin 6, t ≠ 0 → t ≠ 5 → tw {0, 5, t} = 91 := by decide
  unfold member
  rw [this t t0 t5]; norm_num

/-- `b = 9/100` lies between `3a/2 = .075` and `2a = .1`. -/
theorem member_solvable : Solvable member :=
  four member_near (by norm_num) (by norm_num) (by norm_num) (by norm_num) member_hasFour

end VNM.Strip

#print axioms VNM.Strip.four
#print axioms VNM.Strip.joint
#print axioms VNM.Strip.counts
#print axioms VNM.Strip.member_solvable
