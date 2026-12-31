import Large
import NearEqualAll

/-!
EXISTENCE-v41 section 18.1, near-equal form.  All pairs within `ε` of `a`, every triple within `ε`
of `b` or of `1 - b`, `0 < a < 1/11`, `5 ε < a`, `b + ε ≤ 1/2`.

* `near_large`: `4 a + 8 ε ≤ b`, `4 a < b` (automatic if `ε > 0`; at `ε = 0`, `b = 4 a` the text's
  condition `h > p + 2 β + max α β` reads `3 a > 3 a`), and the system of strong triples is not a design (`Design`: every
  pair of players lies in exactly two strong triples).
* `near_large_all`: every system, when `b > (1 + (a+ε)/2 + 2ε)/3 + a + 2ε` (the text's case (W)).

A finite table over the 1024 systems shows: a system is a design or some pair lies in at least three
strong triples; 12 systems are designs.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

open Finset
open scoped Classical

namespace VNM.LargeNear

open VNM.NearEqualAll

/-! ### The finite table -/

/-- Number of strong triples of the system `m` that contain `d` and `e`. -/
def deg (m : ℕ) (d e : Fin 6) : ℕ :=
  ((List.finRange 6).filter fun t =>
    t != d && t != e && bit m (2 ^ (d : ℕ) + 2 ^ (e : ℕ) + 2 ^ (t : ℕ))).length

/-- Every pair lies in exactly two strong triples. -/
def isDesign (m : ℕ) : Bool :=
  (List.finRange 6).all fun d => (List.finRange 6).all fun e => d == e || deg m d e == 2

def hasThree (m : ℕ) : Bool :=
  (List.finRange 6).any fun d => (List.finRange 6).any fun e => d != e && decide (3 ≤ deg m d e)

set_option maxRecDepth 100000 in
lemma table : ∀ m < 1024, (isDesign m || hasThree m) = true := by decide

set_option maxRecDepth 100000 in
/-- The exceptional class has 12 systems. -/
lemma designs : ((List.range 1024).filter isDesign).length = 12 := by decide

/-! ### The games -/

variable (v : Finset (Fin 6) → ℝ)

/-- A strong triple: worth above one half; if it is worth exactly one half (possible only when
`b + ε = 1/2`), the one of the two complementary triples that contains player `0`. -/
def St (S : Finset (Fin 6)) : Prop := 1 / 2 < v S ∨ (v S = 1 / 2 ∧ 0 ∈ S)

/-- Number of strong triples that contain `d` and `e`. -/
noncomputable def sdeg (d e : Fin 6) : ℕ :=
  (univ.filter fun t => t ≠ d ∧ t ≠ e ∧ St v {d, e, t}).card

/-- The exceptional class: every pair of players lies in exactly two strong triples. -/
def Design : Prop := ∀ d e : Fin 6, d ≠ e → sdeg v d e = 2

variable {v} {a b ε : ℝ}

/-- The hypotheses common to both theorems. -/
structure Setting (v : Finset (Fin 6) → ℝ) (a b ε : ℝ) : Prop extends Near v a b ε where
  a0 : 0 < a
  a11 : a < 1 / 11
  ε5 : 5 * ε < a
  b2 : b + ε ≤ 1 / 2

lemma Setting.ε0 (h : Setting v a b ε) : 0 ≤ ε :=
  (abs_nonneg _).trans (h.pairs {0, 1} (by decide))

lemma Setting.pair (h : Setting v a b ε) (i j : Fin 6) (ij : i ≠ j) :
    a - ε ≤ v {i, j} ∧ v {i, j} ≤ a + ε := by
  have := abs_le.1 (h.pairs {i, j} (card_pair ij))
  constructor <;> linarith [this.1, this.2]

lemma Setting.strong (h : Setting v a b ε) (S : Finset (Fin 6)) (k : S.card = 3)
    (s : St v S) : 1 - b - ε ≤ v S ∧ v S ≤ 1 - b + ε := by
  have b2 := h.b2
  have half : 1 / 2 ≤ v S := by
    rcases s with s | s
    exacts [s.le, s.1.ge]
  rcases h.triples S k with t | t <;> have := abs_le.1 t
  · constructor <;> linarith [this.1, this.2]
  · constructor <;> linarith [this.1, this.2]

lemma Setting.weak (h : Setting v a b ε) (S : Finset (Fin 6)) (k : S.card = 3)
    (s : ¬ St v S) : b - ε ≤ v S ∧ v S ≤ b + ε := by
  have b2 := h.b2
  have ε0 := h.ε0
  have half : v S ≤ 1 / 2 := not_lt.1 fun c => s (Or.inl c)
  rcases h.triples S k with t | t <;> have := abs_le.1 t
  · constructor <;> linarith [this.1, this.2]
  · constructor <;> linarith [this.1, this.2]

/-- Exactly one of two complementary triples is strong. -/
lemma Setting.compl (h : Setting v a b ε) (S : Finset (Fin 6)) : St v Sᶜ ↔ ¬ St v S := by
  have cs := h.cs S
  rw [h.one] at cs
  unfold St
  rw [mem_compl]
  by_cases z : (0 : Fin 6) ∈ S
  · simp only [z, not_true_eq_false, and_false, or_false, and_true]
    constructor
    · intro w c
      rcases c with c | c <;> linarith
    · intro c
      rw [not_or] at c
      exact lt_of_le_of_ne (by linarith [not_lt.1 c.1]) fun e => c.2 (by linarith)
  · simp only [z, not_false_eq_true, and_false, or_false, and_true]
    constructor
    · intro w c
      rcases w with w | w <;> linarith
    · intro c
      rcases lt_or_eq_of_le (show v Sᶜ ≥ 1 / 2 by linarith [not_lt.1 c]) with w | w
      exacts [Or.inl w, Or.inr w.symm]

/-- Section 18.1 for one paid pair `(d, e)`. -/
theorem of_pair (h : Setting v a b ε) (b4 : 4 * a + 8 * ε ≤ b) (b4' : 4 * a < b)
    (d e : Fin 6) (de : d ≠ e)
    (two : 2 ≤ sdeg v d e)
    (W : sdeg v d e = 2 → (1 + (a + ε) / 2 + 2 * ε) / 3 + a + 2 * ε < b) : Solvable v := by
  have ε0 := h.ε0
  have a0 := h.a0
  have a11 := h.a11
  have ε5 := h.ε5
  have b2 := h.b2
  set T : Finset (Fin 6) := univ \ {d, e} with hT
  have four : T.card = 4 := by
    rw [hT, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair de]
  have hTc : Tᶜ = {d, e} := by rw [hT, compl_eq_univ_sdiff, _root_.sdiff_sdiff_eq_self (subset_univ _)]
  have memT : ∀ t : T, t.1 ≠ d ∧ t.1 ≠ e := fun t => by
    have := (mem_sdiff.1 t.2).2
    simpa [not_or] using this
  have c3 : ∀ t : T, ({d, e, t.1} : Finset (Fin 6)).card = 3 := fun t => by
    rw [card_insert_of_notMem (by simp [de, (memT t).1.symm]), card_pair (memT t).2.symm]
  have co : ∀ t : T, v (T.erase t.1) = 1 - v {d, e, t.1} := fun t => by
    have c : ({d, e, t.1} : Finset (Fin 6))ᶜ = T.erase t.1 := by
      ext i
      simp only [hT, mem_compl, mem_insert, mem_singleton, mem_erase, mem_sdiff, mem_univ,
        true_and, not_or]
      tauto
    have := h.cs {d, e, t.1}
    rw [c, h.one] at this
    linarith
  set U : Finset T := univ.filter fun t => ¬ St v {d, e, t.1} with hU
  have memU : ∀ t : T, t ∈ U ↔ ¬ St v {d, e, t.1} := fun t => by
    rw [hU, mem_filter]; exact and_iff_right (mem_univ _)
  have Ucard : U.card ≤ 4 - sdeg v d e := by
    set S := univ.filter fun t => t ≠ d ∧ t ≠ e ∧ St v {d, e, t} with hS
    have sub : S ⊆ T := fun t ht => by
      have := (mem_filter.1 ht).2
      exact mem_sdiff.2 ⟨mem_univ _, by simp [this.1, this.2.1]⟩
    have le : (U.map (Function.Embedding.subtype _)) ⊆ T \ S := fun t ht => by
      obtain ⟨u, uU, rfl⟩ := mem_map.1 ht
      exact mem_sdiff.2 ⟨u.2, fun c => (memU u).1 uU (mem_filter.1 c).2.2.2⟩
    have := card_le_card le
    rw [card_map, card_sdiff_of_subset sub, four] at this
    exact this
  have pde := h.pair d e de
  have b5 : 4 * a + 5 * ε < b := by
    rcases ε0.lt_or_eq with c | c
    · linarith
    · rw [← c]; linarith
  refine VNM.Large.solvable (v := v) (T := T) (d := d) (e := e) (U := U) (b := b) (ε := ε)
    (α := a + ε) (β := (a + ε) / 2) (h := b - v {d, e} - ε) ?_
  have m : max (a + ε) ((a + ε) / 2) = a + ε := max_eq_left (by linarith)
  have capl : ∀ t : T, b - v {d, e} - ε ≤ VNM.Large.cap v T d e t := fun t => by
    unfold VNM.Large.cap
    rw [co]
    by_cases s : St v {d, e, t.1}
    · have := (h.strong _ (c3 t) s).1
      linarith
    · have := (h.weak _ (c3 t) s).1
      linarith
  refine ⟨h.zero, h.sa, h.cs, h.one, de, hTc, four, ε0, b2, by linarith, by linarith,
    fun s t st => ?_, fun t => ?_, fun t => ?_, fun t ht => ?_, fun t ht => ?_,
    fun j l jl => ?_, by omega, capl, by linarith, by rw [m]; linarith [pde.2],
    by rw [m]; linarith [pde.2], by rw [m]; linarith [pde.2], by linarith [pde.2], fun U2 => ?_⟩
  · have := (h.pair s.1 t.1 (fun c => st (Subtype.ext c))).2
    linarith
  · have := capl t
    linarith [pde.2]
  · exact (h.pair e t.1 (memT t).2.symm).2
  · have := (h.weak _ (c3 t) ((memU t).1 ht)).1
    rw [co]; linarith
  · have s : St v {d, e, t.1} := by
      by_contra c
      exact ht ((memU t).2 c)
    have := (h.strong _ (c3 t) s).1
    rw [co]; linarith
  · have k : ({d, j.1, l.1} : Finset (Fin 6)).card = 3 := by
      have ne : j.1 ≠ l.1 := fun c => jl (Subtype.ext c)
      rw [card_insert_of_notMem (by simp [(memT j).1.symm, (memT l).1.symm]), card_pair ne]
    by_cases s : St v {d, j.1, l.1}
    · have := (h.strong _ k s).1
      linarith
    · exact (h.weak _ k s).1
  · have : sdeg v d e = 2 := by omega
    have := W this
    exact Or.inr (by linarith [pde.2])

/-- The table, read on a game: the system is a design or some pair lies in three strong triples. -/
lemma dichotomy (h : Setting v a b ε) : Design v ∨ ∃ d e : Fin 6, d ≠ e ∧ 3 ≤ sdeg v d e := by
  have b2 := h.b2
  have ε0 := h.ε0
  set f : Fin 10 → Bool := fun k => decide (St v (trip k)) with hf
  set m := Nat.ofBits f with hm
  have mlt : m < 1024 := Nat.ofBits_lt_two_pow f
  have tb : ∀ k : Fin 10, m.testBit k = f k := fun k => by
    rw [hm, Nat.testBit_ofBits, dif_pos k.2]
  have strong : ∀ S : Finset (Fin 6), S.card = 3 → (bit m (mask S) = true ↔ St v S) := by
    intro S k
    have all : ∀ S : Finset (Fin 6), S.card = 3 → ∃ j : Fin 10, S = trip j ∨ S = (trip j)ᶜ := by
      decide
    have c3 : ∀ j, (trip j).card = 3 := by decide
    have low : ∀ (m : ℕ) (j : Fin 10), bit m (mask (trip j)) = m.testBit j := by
      intro m j
      fin_cases j <;> rfl
    have high : ∀ (m : ℕ) (j : Fin 10), bit m (mask (trip j)ᶜ) = !m.testBit j := by
      intro m j
      fin_cases j <;> rfl
    obtain ⟨j, rfl | rfl⟩ := all S k
    · rw [low, tb, hf]; exact decide_eq_true_iff
    · rw [high, tb, hf, h.compl]
      simp only [Bool.not_eq_true', decide_eq_false_iff_not]
  have key : ∀ d e : Fin 6, d ≠ e → sdeg v d e = deg m d e := by
    intro d e de
    unfold sdeg deg
    have nd : ((List.finRange 6).filter fun t =>
        t != d && t != e && bit m (2 ^ (d : ℕ) + 2 ^ (e : ℕ) + 2 ^ (t : ℕ))).Nodup :=
      (List.nodup_finRange 6).filter _
    rw [← List.toFinset_card_of_nodup nd]
    congr 1
    ext t
    simp only [mem_filter, mem_univ, true_and, List.mem_toFinset, List.mem_filter,
      List.mem_finRange, Bool.and_eq_true, bne_iff_ne]
    rw [and_assoc]
    refine and_congr_right fun td => and_congr_right fun te => ?_
    have card : ({d, e, t} : Finset (Fin 6)).card = 3 := by
      rw [card_insert_of_notMem (by simp [de, Ne.symm td]), card_pair (Ne.symm te)]
    have msk : mask {d, e, t} = 2 ^ (d : ℕ) + 2 ^ (e : ℕ) + 2 ^ (t : ℕ) := by
      unfold mask
      rw [sum_insert (by simp [de, Ne.symm td]), sum_pair (Ne.symm te), add_assoc]
    rw [← msk]
    exact (strong _ card).symm
  have := table m mlt
  rw [Bool.or_eq_true] at this
  rcases this with D | D
  · left
    intro d e de
    unfold isDesign at D
    rw [List.all_eq_true] at D
    have := D d (List.mem_finRange _)
    rw [List.all_eq_true] at this
    have := this e (List.mem_finRange _)
    rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at this
    rw [key d e de]
    exact this.resolve_left de
  · right
    unfold hasThree at D
    rw [List.any_eq_true] at D
    obtain ⟨d, -, D⟩ := D
    rw [List.any_eq_true] at D
    obtain ⟨e, -, D⟩ := D
    rw [Bool.and_eq_true, bne_iff_ne, decide_eq_true_iff] at D
    exact ⟨d, e, D.1, by rw [key d e D.1]; exact D.2⟩

/-- **Section 18.1, near-equal form**: every system except the designs, from `b ≥ 4a + 8ε`. -/
theorem near_large (h : Setting v a b ε) (b4 : 4 * a + 8 * ε ≤ b) (b4' : 4 * a < b)
    (nd : ¬ Design v) : Solvable v := by
  obtain ⟨d, e, de, three⟩ := (dichotomy h).resolve_left nd
  exact of_pair h b4 b4' d e de (by omega) (fun c => by omega)

/-- **All systems** (designs included), when `b` is above the bound of the text's case (W). -/
theorem near_large_all (h : Setting v a b ε) (b4 : 4 * a + 8 * ε ≤ b)
    (W : (1 + (a + ε) / 2 + 2 * ε) / 3 + a + 2 * ε < b) : Solvable v := by
  have b4' : 4 * a < b := by
    have := h.a0
    have := h.a11
    have := h.ε0
    linarith
  rcases dichotomy h with D | ⟨d, e, de, three⟩
  · exact of_pair h b4 b4' 0 1 (by decide) (D 0 1 (by decide)).ge (fun _ => W)
  · exact of_pair h b4 b4' d e de (by omega) (fun _ => W)

/-! ## Members -/

/-- A member that is not a design: `VNM.Large.member`, with `a = 1/20`, `b = 3/10`, `ε = 0`. -/
lemma member_setting : Setting VNM.Large.member (1 / 20) (3 / 10) 0 := by
  have val : ∀ (S : Finset (Fin 6)) (n : ℕ), VNM.Large.twentieths S = n →
      VNM.Large.member S = n / 20 := fun S n h => by unfold VNM.Large.member; rw [h]
  refine ⟨⟨fun i => ?_, fun S U dis => ?_, fun S => ?_, ?_, fun S k => ?_, fun S k => ?_⟩,
    by norm_num, by norm_num, by norm_num, by norm_num⟩
  · rw [val _ 0 (by unfold VNM.Large.twentieths; rw [if_pos (by rw [card_singleton])])]; norm_num
  · unfold VNM.Large.member
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast VNM.Large.tw_add S U dis) (by norm_num)
  · unfold VNM.Large.member
    rw [← add_div]
    congr 1
    exact_mod_cast VNM.Large.tw_compl S
  · rw [val univ 20 (by decide)]; norm_num
  · rw [val S 1 (by unfold VNM.Large.twentieths; rw [k]; rfl)]; norm_num
  · by_cases z : (0 : Fin 6) ∈ S
    · rw [val S 14 (by unfold VNM.Large.twentieths; rw [k, if_pos z]; rfl)]
      right; norm_num
    · rw [val S 6 (by unfold VNM.Large.twentieths; rw [k, if_neg z]; rfl)]
      left; norm_num

lemma member_not_design : ¬ Design VNM.Large.member := by
  intro D
  have h := D 0 1 (by decide)
  have sub : ({2, 3, 4} : Finset (Fin 6)) ⊆
      univ.filter fun t => t ≠ 0 ∧ t ≠ 1 ∧ St VNM.Large.member {0, 1, t} := by
    intro t ht
    have : ∀ t ∈ ({2, 3, 4} : Finset (Fin 6)),
        t ≠ 0 ∧ t ≠ 1 ∧ VNM.Large.twentieths {0, 1, t} = 14 := by decide
    obtain ⟨t0, t1, e⟩ := this t ht
    refine mem_filter.2 ⟨mem_univ _, t0, t1, Or.inl ?_⟩
    unfold VNM.Large.member
    rw [e]; norm_num
  have := card_le_card sub
  have c : ({2, 3, 4} : Finset (Fin 6)).card = 3 := by decide
  unfold sdeg at h
  omega

theorem member_solvable : Solvable VNM.Large.member :=
  near_large member_setting (by norm_num) (by norm_num) member_not_design

/-- The strong triples of the design member. -/
def blocks : List (Finset (Fin 6)) :=
  [{0, 1, 4}, {0, 1, 5}, {0, 2, 3}, {0, 2, 5}, {0, 3, 4}, {1, 2, 3}, {1, 2, 4}, {1, 3, 5},
    {2, 4, 5}, {3, 4, 5}]

/-- Worths in twentieths: pairs `1`, strong triples `11`, weak ones `9`. -/
def tw (S : Finset (Fin 6)) : ℕ :=
  if S.card ≤ 1 then 0
  else if S.card = 2 then 1
  else if S.card = 3 then (if S ∈ blocks then 11 else 9)
  else if S.card = 4 then 19
  else 20

noncomputable def design : Finset (Fin 6) → ℝ := fun S => (tw S : ℝ) / 20

set_option maxRecDepth 100000 in
lemma tw_add : ∀ S U : Finset (Fin 6), Disjoint S U → tw S + tw U ≤ tw (S ∪ U) := by decide

set_option maxRecDepth 100000 in
lemma tw_compl : ∀ S : Finset (Fin 6), tw S + tw Sᶜ = tw univ := by decide

lemma design_setting : Setting design (1 / 20) (9 / 20) 0 := by
  have val : ∀ (S : Finset (Fin 6)) (n : ℕ), tw S = n → design S = n / 20 :=
    fun S n h => by unfold design; rw [h]
  refine ⟨⟨fun i => ?_, fun S U dis => ?_, fun S => ?_, ?_, fun S k => ?_, fun S k => ?_⟩,
    by norm_num, by norm_num, by norm_num, by norm_num⟩
  · rw [val _ 0 (by unfold tw; rw [if_pos (by rw [card_singleton])])]; norm_num
  · unfold design
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast tw_add S U dis) (by norm_num)
  · unfold design
    rw [← add_div]
    congr 1
    exact_mod_cast tw_compl S
  · rw [val univ 20 (by decide)]; norm_num
  · rw [val S 1 (by unfold tw; rw [k]; rfl)]; norm_num
  · by_cases z : S ∈ blocks
    · rw [val S 11 (by unfold tw; rw [k, if_pos z]; rfl)]
      right; norm_num
    · rw [val S 9 (by unfold tw; rw [k, if_neg z]; rfl)]
      left; norm_num

/-- The design member is in the exceptional class. -/
lemma design_is_design : Design design := by
  intro d e de
  have s : ∀ S : Finset (Fin 6), S.card = 3 → (St design S ↔ S ∈ blocks) := fun S k => by
    have : tw S = if S ∈ blocks then 11 else 9 := by unfold tw; rw [k]; rfl
    unfold St design
    rw [this]
    split_ifs with c
    · exact iff_of_true (Or.inl (by norm_num)) c
    · refine iff_of_false (fun h => ?_) c
      rcases h with h | h
      · norm_num at h
      · norm_num at h
  have count : ∀ d e : Fin 6, d ≠ e →
      (univ.filter fun t => t ≠ d ∧ t ≠ e ∧ ({d, e, t} : Finset (Fin 6)) ∈ blocks).card = 2 := by
    decide
  unfold sdeg
  rw [← count d e de]
  congr 1
  refine filter_congr fun t _ => and_congr_right fun td => and_congr_right fun te => s _ ?_
  rw [card_insert_of_notMem (by simp [de, Ne.symm td]), card_pair (Ne.symm te)]

theorem design_solvable : Solvable design :=
  near_large_all design_setting (by norm_num) (by norm_num)

end VNM.LargeNear

#print axioms VNM.LargeNear.near_large
#print axioms VNM.LargeNear.near_large_all
#print axioms VNM.LargeNear.designs
#print axioms VNM.LargeNear.member_solvable
#print axioms VNM.LargeNear.design_solvable
