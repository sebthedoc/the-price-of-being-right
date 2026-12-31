import M5Any

/-!
A member game of `M5Any` in which player 0 has `f < 0` and the other four have `f > 0`:
pairs with player 0 are worth .2, other pairs .3; triples with player 0 .4, other triples .5;
four players .7; all five 1.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset

namespace VNM.M5Q

open VNM.M5 (w m f p W sum5 f3 four_more)

noncomputable def mixed : Finset (Fin 5) → ℝ := fun S =>
  match S.card with
  | 0 => 0
  | 1 => 0
  | 2 => 3 / 10 - (if (0 : Fin 5) ∈ S then 1 / 10 else 0)
  | 3 => 1 / 2 - (if (0 : Fin 5) ∈ S then 1 / 10 else 0)
  | 4 => 7 / 10
  | _ => 1

private def δ (i : Fin 5) : ℝ := if i = 0 then 1 else 0

private lemma δ0 (i : Fin 5) : 0 ≤ δ i ∧ δ i ≤ 1 := by
  unfold δ; split <;> norm_num

private lemma δsum {a b c d e : Fin 5} (n : [a, b, c, d, e].Nodup) :
    δ a + δ b + δ c + δ d + δ e = 1 := by
  rw [← sum5 n δ]; simp [δ]

private lemma mem0 (S : Finset (Fin 5)) :
    (if (0 : Fin 5) ∈ S then (1 : ℝ) / 10 else 0) = (∑ i ∈ S, δ i) / 10 := by
  unfold δ
  rw [sum_ite_eq']
  split <;> norm_num

private lemma mw {a b : Fin 5} (ab : a ≠ b) : w mixed a b = 3 / 10 - (δ a + δ b) / 10 := by
  unfold w mixed
  rw [card_pair ab]
  show 3 / 10 - _ = _
  rw [mem0, sum_pair ab]

private lemma mt {a b c : Fin 5} (n : [a, b, c].Nodup) :
    mixed {a, b, c} = 1 / 2 - (δ a + δ b + δ c) / 10 := by
  have h : ({a, b, c} : Finset (Fin 5)) = [a, b, c].toFinset := by simp
  have c3 : ({a, b, c} : Finset (Fin 5)).card = 3 := by
    rw [h, List.toFinset_card_of_nodup n]; rfl
  unfold mixed
  rw [c3]
  show 1 / 2 - _ = _
  rw [mem0, VNM.M5.sum3 n]

private lemma mm (i : Fin 5) : m mixed i = 3 / 10 := by
  unfold m mixed
  rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
  norm_num

private lemma mf (k : Fin 5) : f mixed k = 1 / 30 - δ k / 10 := by
  obtain ⟨a, b, c, d, n⟩ := four_more k
  have e := f3 (v := mixed) n
  have s := δsum n
  simp only [List.nodup_cons, List.mem_cons, not_or] at n
  obtain ⟨⟨ka, kb, kc, kd, -⟩, -⟩ := n
  rw [mw ka, mw kb, mw kc, mw kd] at e
  linarith

private lemma mp (k : Fin 5) : p mixed k = (1 - δ k) / 30 := by
  unfold p
  rw [mf]
  unfold δ
  split <;> norm_num

private lemma mapex (k : Fin 5) (k0 : k ≠ 0) : apex mixed k ∈ core mixed := by
  have dk : δ k = 0 := if_neg k0
  have ap : ∀ j, apex mixed k j = 4 / 15 - δ j / 10 - (if j = k then 7 / 30 else 0) := by
    intro j
    unfold apex
    split
    · rename_i h
      rw [mf, h, dk]; norm_num
    · rename_i h
      rw [mw (Ne.symm h), mf, dk]; ring
  have sm : ∀ S : Finset (Fin 5), ∑ j ∈ S, apex mixed k j
      = S.card * (4 / 15) - (if (0 : Fin 5) ∈ S then 1 / 10 else 0)
        - (if k ∈ S then 7 / 30 else 0) := by
    intro S
    rw [mem0]
    simp only [ap, sum_sub_distrib, sum_const, nsmul_eq_mul, sum_ite_eq', sum_div]
  have c5 : ∀ S : Finset (Fin 5), S.card ≤ 5 := fun S => by simpa using S.card_le_univ
  have full : ∀ S : Finset (Fin 5), S.card = 5 → ∀ j, j ∈ S := fun S h j => by
    rw [card_eq_iff_eq_univ S |>.1 (by simpa using h)]; exact mem_univ j
  refine ⟨⟨?_, fun j => ?_⟩, fun S => ?_⟩
  · rw [sm]
    simp [mixed]; norm_num
  · have e : mixed {j} = 0 := by simp [mixed]
    rw [e, ap]
    unfold δ
    by_cases h0 : j = 0 <;> by_cases h : j = k
    · exact absurd (h.symm.trans h0) k0
    all_goals norm_num [h0, h, k0, Ne.symm k0]
  · rw [sm]
    have h5 := c5 S
    have pos : ∀ j : Fin 5, j ∈ S → 1 ≤ S.card := fun j h => card_pos.2 ⟨j, h⟩
    have two : (0 : Fin 5) ∈ S → k ∈ S → 2 ≤ S.card := fun a b => by
      have := card_le_card (show ({0, k} : Finset (Fin 5)) ⊆ S from by
        intro x hx
        rcases mem_insert.1 hx with h | h
        · rw [h]; exact a
        · rw [mem_singleton.1 h]; exact b)
      rwa [card_pair (Ne.symm k0)] at this
    unfold mixed
    by_cases z : (0 : Fin 5) ∈ S <;> by_cases h : k ∈ S
    all_goals simp only [if_pos, if_neg, z, h, not_false_eq_true]
    · have := two z h
      interval_cases S.card <;> norm_num
    · have := pos 0 z
      have h4 : S.card ≠ 5 := fun e => h (full S e k)
      have : S.card ≤ 4 := by omega
      interval_cases S.card <;> norm_num
    · have := pos k h
      have h4 : S.card ≠ 5 := fun e => z (full S e 0)
      have : S.card ≤ 4 := by omega
      interval_cases S.card <;> norm_num
    · have h4 : S.card ≠ 5 := fun e => z (full S e 0)
      have : S.card ≤ 4 := by omega
      interval_cases S.card <;> norm_num

lemma mixed_hyp : Hyp mixed := by
  have c5 : ∀ S : Finset (Fin 5), S.card ≤ 5 := fun S => by simpa using S.card_le_univ
  have ite : ∀ S : Finset (Fin 5),
      0 ≤ (if (0 : Fin 5) ∈ S then (1 : ℝ) / 10 else 0) ∧
      (if (0 : Fin 5) ∈ S then (1 : ℝ) / 10 else 0) ≤ 1 / 10 := fun S => by
    split <;> norm_num
  refine ⟨?_, fun i => by simp [mixed], by simp [mixed], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro S T h
    have hc := card_union_of_disjoint h
    have hS := ite S
    have hT := ite T
    have hU := ite (S ∪ T)
    have mono0 : (if (0 : Fin 5) ∈ S ∪ T then (1 : ℝ) / 10 else 0)
        = (if (0 : Fin 5) ∈ S then 1 / 10 else 0) + (if (0 : Fin 5) ∈ T then 1 / 10 else 0) := by
      rw [mem0, mem0, mem0, sum_union h]; ring
    have := c5 (S ∪ T)
    unfold mixed
    rw [hc] at this ⊢
    have zS : ∀ A : Finset (Fin 5), A.card = 0 → (if (0 : Fin 5) ∈ A then (1 : ℝ) / 10 else 0) = 0 :=
      fun A h => by rw [card_eq_zero.1 h]; simp
    have zs := zS S
    have zt := zS T
    generalize (if (0 : Fin 5) ∈ S then (1 : ℝ) / 10 else 0) = α at *
    generalize (if (0 : Fin 5) ∈ T then (1 : ℝ) / 10 else 0) = β at *
    generalize (if (0 : Fin 5) ∈ S ∪ T then (1 : ℝ) / 10 else 0) = γ at *
    have h1 : S.card ≤ 5 := by omega
    have h2 : T.card ≤ 5 := by omega
    interval_cases S.card <;> interval_cases T.card <;> first
      | omega
      | (norm_num <;> linarith)
      | (rw [zs rfl] at mono0; norm_num; linarith)
      | (rw [zt rfl] at mono0; norm_num; linarith)
  · intro k hf
    refine mapex k (fun h => ?_)
    rw [mf, h] at hf
    norm_num [δ] at hf
  · intro a b c n
    have n' := n
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
      and_true, List.nodup_nil] at n'
    obtain ⟨⟨ab, ac⟩, bc⟩ := n'
    rw [mt n, mw ab, mw ac, mp]
    linarith [(δ0 a).1, (δ0 a).2, (δ0 b).1, (δ0 c).1]
  · intro a b ab
    rw [mw ab, mm, mp]
    linarith [(δ0 a).1, (δ0 b).1, (δ0 b).2]
  · intro a b i j k n
    simp only [List.nodup_cons, List.mem_cons, not_or] at n
    rw [mw n.1.1, mm, mm, mm]
    linarith [(δ0 a).2, (δ0 b).2, (δ0 a).1, (δ0 b).1]
  · intro a b i j k n
    have s := δsum n
    simp only [List.nodup_cons, List.mem_cons, not_or] at n
    obtain ⟨⟨ab, ai, -, -, -⟩, ⟨-, -, -, -⟩, ⟨-, -, -⟩, ⟨jk, -⟩, -⟩ := n
    rw [mw jk, mw ai, mw ab, mp]
    linarith [(δ0 a).1, (δ0 a).2, (δ0 b).1, (δ0 i).1, (δ0 j).1, (δ0 k).1]
  · intro a b ab
    rw [mw ab, mp]
    have : δ a + δ b ≤ 1 := by
      unfold δ
      by_cases h : a = 0
      · rw [if_pos h, if_neg (fun h' => ab (h.trans h'.symm))]; norm_num
      · rw [if_neg h]; split <;> norm_num
    linarith [(δ0 a).1]
  · intro a
    rw [mp, mm]
    linarith [(δ0 a).1]
  · intro a b c d e n
    have s := δsum n
    have n' : [c, d, e].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, not_or] at n ⊢; tauto
    rw [mm, mm, mt n']
    have := le_max_left (1 / 2 - (δ c + δ d + δ e) / 10) ((w mixed c d + w mixed c e + w mixed d e) / 2)
    linarith [(δ0 a).1, (δ0 b).1]
  · intro i j k d e n
    have s := δsum n
    have n' : [i, j, k].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, not_or] at n ⊢; tauto
    simp only [List.nodup_cons, List.mem_cons, not_or] at n
    obtain ⟨⟨ij, -, id, ie, -⟩, ⟨-, jd, je, -⟩, -⟩ := n
    rw [mt n', mw (Ne.symm id), mw (Ne.symm je), mw ij]
    linarith [(δ0 i).1, (δ0 j).1, (δ0 k).1, (δ0 d).1, (δ0 e).1]
  · intro i j k d e n
    have s := δsum n
    have n' : [i, j, k].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, not_or] at n ⊢; tauto
    simp only [List.nodup_cons, List.mem_cons, not_or] at n
    obtain ⟨⟨ij, -, id, ie, -⟩, -⟩ := n
    rw [mt n', mw (Ne.symm id), mw (Ne.symm ie), mp]
    linarith [(δ0 i).1, (δ0 i).2, (δ0 j).1, (δ0 k).1, (δ0 d).1, (δ0 e).1, (δ0 e).2]
  · intro i j k d e n
    have s := δsum n
    have n' : [i, j, k].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, not_or] at n ⊢; tauto
    simp only [List.nodup_cons, List.mem_cons, not_or] at n
    obtain ⟨⟨ij, -, id, ie, -⟩, ⟨-, jd, je, -⟩, -⟩ := n
    rw [mt n', mw (Ne.symm id), mw (Ne.symm ie), mw (Ne.symm jd), mw (Ne.symm je), mw ij]
    linarith [(δ0 i).1, (δ0 j).1, (δ0 k).1, (δ0 d).1, (δ0 e).1]
  · intro a b i j k n fa fb
    have z : ∀ c, f mixed c ≤ 0 → c = 0 := fun c h => by
      by_contra hc
      rw [mf, show δ c = 0 from if_neg hc] at h
      norm_num at h
    simp only [List.nodup_cons, List.mem_cons, not_or] at n
    exact absurd ((z a fa).trans (z b fb).symm) n.1.1

theorem mixed_solvable : Solvable mixed := by
  have h : ∀ k : Fin 5, k + 1 ≠ k := by decide
  exact ⟨_, stableM5' mixed_hyp (fun k => k + 1) h⟩

theorem mixed_signs : f mixed 0 < 0 ∧ 0 < f mixed 1 := by
  rw [mf, mf]; norm_num [δ]

#print axioms mixed_solvable
#print axioms mixed_signs

end VNM.M5Q
