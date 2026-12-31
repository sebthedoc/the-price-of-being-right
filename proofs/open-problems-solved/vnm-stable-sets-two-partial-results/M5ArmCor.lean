import M5Arm
import Joining

/-!
Six players with pairs in [.28, .35] and triples in [.45, .55]: of the hypotheses of s.49 only the
split good / bad at every player (H5' or K4) and H1 remain. H1 is automatic if pairs are at most .34.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset

namespace VNM.Arm

open VNM.M5 (w m f sum5 f3 two_more four_more sum3)

/-- the game on the five players other than `i` -/
def sub5 (v : Finset (Fin 6) → ℝ) (i : Fin 6) : Finset (Fin 5) → ℝ :=
  fun S => v (S.map (Fin.succAboveEmb i))

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 200000 in
lemma fifth : ∀ k a b j : Fin 5, [k, a, b].Nodup → j ≠ k → j ≠ a → j ≠ b →
    ∃ d : Fin 5, [k, a, b, j, d].Nodup := by decide

/-- the region, seen in the five-player game -/
structure Region (u : Finset (Fin 5) → ℝ) : Prop where
  sa : Superadditive u
  zero : ZeroNormalised u
  one : u univ = 1
  pair : ∀ a b : Fin 5, a ≠ b → 28 / 100 ≤ w u a b ∧ w u a b ≤ 35 / 100
  tri : ∀ a b c : Fin 5, [a, b, c].Nodup → 45 / 100 ≤ u {a, b, c} ∧ u {a, b, c} ≤ 55 / 100
  cap : ∀ j : Fin 5, 28 / 100 ≤ m u j ∧ m u j ≤ 35 / 100

lemma Region.f {u : Finset (Fin 5) → ℝ} (R : Region u) (k : Fin 5) :
    4 / 100 ≤ VNM.M5.f u k ∧ VNM.M5.f u k ≤ 2 / 15 := by
  obtain ⟨a, b, c, d, n⟩ := four_more k
  have e := f3 (v := u) n
  simp only [List.nodup_cons, List.mem_cons, not_or] at n
  obtain ⟨⟨ka, kb, kc, kd, -⟩, -⟩ := n
  have p1 := R.pair k a ka
  have p2 := R.pair k b kb
  have p3 := R.pair k c kc
  have p4 := R.pair k d kd
  constructor <;> linarith

/-- H1 is automatic when the pairs are at most .34 -/
lemma Region.h1_of_le {u : Finset (Fin 5) → ℝ} (R : Region u) (le : ∀ a b : Fin 5, a ≠ b → w u a b ≤ 34 / 100)
    (p q : Fin 5) (pq : p ≠ q) : w u p q ≤ m u p + VNM.M5.f u q := by
  have h3 : ∀ q p : Fin 5, p ≠ q → ∃ a b c : Fin 5, [q, p, a, b, c].Nodup := by decide
  obtain ⟨a, b, c, n⟩ := h3 q p pq
  have e := f3 (v := u) n
  simp only [List.nodup_cons, List.mem_cons, not_or] at n
  obtain ⟨⟨qp, qa, qb, qc, -⟩, -⟩ := n
  have p1 := R.pair q a qa
  have p2 := R.pair q b qb
  have p3 := R.pair q c qc
  have s : w u q p = w u p q := by unfold w; rw [pair_comm]
  have := le p q pq
  linarith [(R.cap p).1]

theorem region_hyp {u : Finset (Fin 5) → ℝ} (R : Region u) (A : Arms)
    (good : ∀ h, h ∉ A.B → ∀ a b, [h, a, b].Nodup →
      u {h, a, b} ≤ w u h a + w u h b - VNM.M5.f u h)
    (bad : ∀ k, k ∈ A.B → [k, A.a k, A.b k].Nodup ∧
      w u k (A.a k) + w u k (A.b k) - VNM.M5.f u k < u {k, A.a k, A.b k} ∧
      ∀ i j, [k, i, j].Nodup → ({k, i, j} : Finset (Fin 5)) ≠ {k, A.a k, A.b k} →
        u {k, i, j} ≤ w u k i + w u k j - s1 u A k)
    (H1 : ∀ p q : Fin 5, p ≠ q → w u p q ≤ m u p + VNM.M5.f u q) : Hyp u A := by
  have fr := R.f
  have ws : ∀ a b : Fin 5, w u a b = w u b a := fun a b => by unfold w; rw [pair_comm]
  have s1v : ∀ k c d, k ∈ A.B → [k, A.a k, A.b k, c, d].Nodup →
      2 * s1 u A k = w u k c + w u k d + u {k, A.a k, A.b k} - 1 := by
    intro k c d hk n
    have e := f3 (v := u) n
    unfold s1 s2
    linarith
  have s1r : ∀ k, k ∈ A.B → 0 ≤ s1 u A k ∧ s1 u A k ≤ 125 / 1000 := by
    intro k hk
    have nd := (bad k hk).1
    obtain ⟨c, d, n⟩ := two_more _ _ _ nd
    have e := s1v k c d hk n
    have t := R.tri _ _ _ nd
    simp only [List.nodup_cons, List.mem_cons, not_or] at n
    obtain ⟨⟨-, -, kc, kd, -⟩, -⟩ := n
    have p1 := R.pair k c kc
    have p2 := R.pair k d kd
    constructor <;> linarith
  refine ⟨R.sa, R.zero, R.one, fun k => by linarith [(fr k).1], fun h hg => ?_, fun k hk => ?_,
    ?_, ?_, H1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the apex of a good player is in the core
    have ap : ∀ j, apex u h j = if j = h then VNM.M5.f u h else w u h j - VNM.M5.f u h := fun j => rfl
    have pairs : ∀ a b : Fin 5, a ≠ b → w u a b ≤ apex u h a + apex u h b := by
      intro a b ab
      rw [ap, ap]
      by_cases ha : a = h
      · rw [if_pos ha, if_neg (fun e => ab (ha.trans e.symm)), ha]; linarith
      by_cases hb : b = h
      · rw [if_neg ha, if_pos hb, hb, ws a h]; linarith
      rw [if_neg ha, if_neg hb]
      have h5 : ∀ h a b : Fin 5, h ≠ a → h ≠ b → a ≠ b → ∃ c d : Fin 5, [h, a, b, c, d].Nodup := by
        decide
      obtain ⟨c, d, n⟩ := h5 h a b (Ne.symm ha) (Ne.symm hb) ab
      have e := f3 (v := u) n
      simp only [List.nodup_cons, List.mem_cons, not_or] at n
      obtain ⟨⟨-, -, hc, hd, -⟩, -, -, ⟨cd, -⟩, -⟩ := n
      have p1 := R.pair h a (Ne.symm ha)
      have p2 := R.pair h b (Ne.symm hb)
      have p3 := R.pair h c hc
      have p4 := R.pair h d hd
      have p5 := R.pair a b ab
      linarith
    have tri : ∀ a b c : Fin 5, [a, b, c].Nodup →
        u {a, b, c} ≤ apex u h a + apex u h b + apex u h c := by
      intro a b c n
      have with_h : ∀ p q : Fin 5, [h, p, q].Nodup →
          u {h, p, q} ≤ apex u h h + apex u h p + apex u h q := by
        intro p q n
        have g := good h hg p q n
        simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
          and_true, List.nodup_nil] at n
        rw [ap, ap, ap, if_pos rfl, if_neg (Ne.symm n.1.1), if_neg (Ne.symm n.1.2)]
        linarith
      have n' := n
      simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
        and_true, List.nodup_nil] at n'
      obtain ⟨⟨ab, ac⟩, bc⟩ := n'
      by_cases ha : h = a
      · subst ha; exact with_h b c n
      by_cases hb : h = b
      · subst hb
        have e : ({a, h, c} : Finset (Fin 5)) = {h, a, c} := by
          ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]
        rw [e]
        linarith [with_h a c (by simp [ha, Ne.symm ha, ac, bc])]
      by_cases hc : h = c
      · subst hc
        have e : ({a, b, h} : Finset (Fin 5)) = {h, a, b} := by
          ext; simp only [mem_insert, mem_singleton, or_comm, or_left_comm]
        rw [e]
        linarith [with_h a b (by simp [ha, hb, ab])]
      obtain ⟨d, n5⟩ : ∃ d : Fin 5, [a, b, c, h, d].Nodup := by
        refine fifth a b c h n ?_ ?_ ?_
        exacts [ha, hb, hc]
      have n6 : [h, a, b, c, d].Nodup := by
        have p : ([a, b, c, h, d]).Perm [h, a, b, c, d] :=
          (List.perm_middle (a := h) (l₁ := [a, b, c]) (l₂ := [d]))
        exact p.nodup_iff.1 n5
      have e := f3 (v := u) n6
      have hd' : Disjoint ({a, b, c} : Finset (Fin 5)) {h, d} := by
        rw [Finset.disjoint_left]
        intro t ht
        simp only [mem_insert, mem_singleton] at ht ⊢
        simp only [List.nodup_cons, List.mem_cons, not_or] at n5
        rcases ht with rfl | rfl | rfl <;> tauto
      have sup := R.sa _ _ hd'
      have mono : u ({a, b, c} ∪ {h, d}) = 1 := by
        have : ({a, b, c} ∪ {h, d} : Finset (Fin 5)) = univ := by
          apply eq_univ_of_card
          rw [card_union_of_disjoint hd']
          simp only [List.nodup_cons, List.mem_cons, not_or] at n5
          rw [card_eq_three.2 ⟨a, b, c, ab, ac, bc, rfl⟩, card_pair (by tauto)]
          rfl
        rw [this, R.one]
      have hdn : h ≠ d := by
        simp only [List.nodup_cons, List.mem_cons, not_or] at n6
        tauto
      have hw : u {h, d} = w u h d := rfl
      rw [ap, ap, ap, if_neg (Ne.symm ha), if_neg (Ne.symm hb), if_neg (Ne.symm hc)]
      linarith
    have nn : ∀ j, 0 ≤ apex u h j := by
      intro j
      rw [ap]
      split
      · linarith [(fr h).1]
      · rename_i hj
        linarith [(fr h).2, (R.pair h j (Ne.symm hj)).1]
    have cap : ∀ j, apex u h j ≤ m u j := by
      intro j
      rw [ap]
      split
      · rename_i hj
        rw [hj]; linarith [(fr h).2, (R.cap h).1]
      · rename_i hj
        have := H1 j h hj
        rw [ws] at this; linarith
    have sm : ∑ j, apex u h j = 1 := by
      obtain ⟨a, b, c, d, n⟩ := four_more h
      have e := f3 (v := u) n
      have s := sum5 n (apex u h)
      simp only [List.nodup_cons, List.mem_cons, not_or] at n
      obtain ⟨⟨ha, hb, hc, hd, -⟩, -⟩ := n
      rw [s, ap, ap, ap, ap, ap, if_pos rfl, if_neg (Ne.symm ha), if_neg (Ne.symm hb),
        if_neg (Ne.symm hc), if_neg (Ne.symm hd)]
      linarith
    have he : u ∅ ≤ 0 := by
      have := R.sa ∅ ∅ (disjoint_empty_left _)
      rw [empty_union] at this; linarith
    refine ⟨⟨by rw [R.one]; exact sm, fun j => by rw [R.zero]; exact nn j⟩, fun S => ?_⟩
    rcases VNM.M5.card_cases S with rfl | ⟨a, rfl⟩ | ⟨a, b, ab, rfl⟩ | ⟨a, b, c, n, rfl⟩ | ⟨r, rfl⟩ | rfl
    · simpa using he
    · rw [R.zero, sum_singleton]; exact nn a
    · rw [sum_pair ab]; exact pairs a b ab
    · rw [sum3 n]; exact tri a b c n
    · have h2 := Finset.sum_erase_add univ (apex u h) (mem_univ r)
      have := cap r
      unfold m at this; linarith
    · rw [sm, R.one]
  · obtain ⟨nd, isbad, k4⟩ := bad k hk
    have t := R.tri _ _ _ nd
    have nd' := nd
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
      and_true, List.nodup_nil] at nd'
    obtain ⟨⟨ka, kb⟩, ab⟩ := nd'
    have pa := R.pair k _ ka
    have pb := R.pair k _ kb
    have s := s1r k hk
    refine ⟨nd, isbad, by linarith, by linarith [(R.cap k).1], fun j jk => ?_, ?_, ?_, k4, ?_, ?_, ?_⟩
    · linarith [(R.pair k j (Ne.symm jk)).1]
    · obtain ⟨c, d, n⟩ := two_more _ _ _ nd
      have e := s1v k c d hk n
      simp only [List.nodup_cons, List.mem_cons, not_or] at n
      obtain ⟨⟨-, -, kc, kd, -⟩, -⟩ := n
      linarith [(R.pair k c kc).2, (R.pair k d kd).2, (R.pair _ _ ab).2]
    · intro j jk ja jb
      obtain ⟨d, n⟩ := fifth _ _ _ j nd jk ja jb
      have e := s1v k j d hk n
      simp only [List.nodup_cons, List.mem_cons, not_or] at n
      obtain ⟨⟨-, -, -, kd, -⟩, ⟨-, aj, -, -⟩, ⟨bj, -, -⟩, -⟩ := n
      have p3 := R.pair k d kd
      constructor
      · linarith [(R.pair _ j aj).2]
      · linarith [(R.pair _ j bj).2]
    · unfold s2
      have c1 := (R.cap (A.a k)).1
      have c2 := (R.cap (A.b k)).1
      constructor <;> linarith
    · intro c d n
      have e := s1v k c d hk n
      simp only [List.nodup_cons, List.mem_cons, not_or] at n
      obtain ⟨⟨-, -, kc, kd, -⟩, ⟨-, ac, ad, -⟩, ⟨bc, bd, -⟩, ⟨cd, -⟩, -⟩ := n
      have p3 := R.pair k c kc
      have p4 := R.pair k d kd
      have t1 := R.tri (A.a k) c d (by simp [ac, ad, cd])
      have t2 := R.tri (A.b k) c d (by simp [bc, bd, cd])
      constructor <;> linarith
    · intro p q r t n
      simp only [List.nodup_cons, List.mem_cons, not_or] at n
      obtain ⟨-, ⟨pq, -⟩, -, ⟨rt, -⟩, -⟩ := n
      linarith [(R.pair p q pq).2, (R.pair r t rt).2]
  · intro k k' hk hk' kk
    linarith [(s1r k hk).2, (s1r k' hk').2, (R.pair k k' kk).1]
  · intro k k' i j l hk hk' n
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
      and_true, List.nodup_nil] at n
    obtain ⟨⟨kk, -⟩, -, ⟨ij, il⟩, jl⟩ := n
    linarith [(R.pair i j ij).2, (R.pair i l il).2, (R.pair j l jl).2, (R.pair k k' kk).2]
  · intro a b i j k n
    simp only [List.nodup_cons, List.mem_cons, not_or] at n
    linarith [(R.pair a b n.1.1).1, (R.cap i).1, (R.cap j).1, (R.cap k).1]
  · intro a b i j k n
    have e := f3 (v := u) (k := a) (a := b) (b := i) (c := j) (d := k) n
    simp only [List.nodup_cons, List.mem_cons, not_or] at n
    obtain ⟨⟨ab, ai, aj, ak, -⟩, -, -, ⟨jk, -⟩, -⟩ := n
    linarith [(R.pair j k jk).2, (R.pair a i ai).2, (R.pair a b ab).2, (R.pair a j aj).1,
      (R.pair a k ak).1]
  · intro a b c d e n
    have n' : [c, d, e].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, not_or] at n ⊢; tauto
    have := (R.tri c d e n').1
    have := le_max_left (u {c, d, e}) ((w u c d + w u c e + w u d e) / 2)
    linarith [(R.cap a).1, (R.cap b).1]
  · intro i j k d e n
    have n' : [i, j, k].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, not_or] at n ⊢; tauto
    simp only [List.nodup_cons, List.mem_cons, not_or] at n
    obtain ⟨⟨ij, -, id, ie, -⟩, ⟨-, jd, je, -⟩, -⟩ := n
    linarith [(R.tri i j k n').2, (R.pair d i (Ne.symm id)).2, (R.pair e j (Ne.symm je)).2,
      (R.pair i j ij).1]
  · intro i j k d e n
    have n' : [i, j, k].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, not_or] at n ⊢; tauto
    have ne : [e, i, j, k, d].Nodup := by
      have := (List.perm_append_comm (l₁ := [i, j, k, d]) (l₂ := [e])).nodup_iff.1 n
      simpa using this
    have ee := f3 (v := u) ne
    simp only [List.nodup_cons, List.mem_cons, not_or] at n ne
    obtain ⟨⟨-, -, id, ie, -⟩, -⟩ := n
    obtain ⟨⟨ei, ej, ek, ed, -⟩, -⟩ := ne
    linarith [(R.tri i j k n').2, (R.pair d i (Ne.symm id)).2, (R.pair e i ei).1,
      (R.pair e j ej).2, (R.pair e k ek).2, (R.pair e d ed).2]
  · intro i j k d e n
    have n' : [i, j, k].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, not_or] at n ⊢; tauto
    simp only [List.nodup_cons, List.mem_cons, not_or] at n
    obtain ⟨⟨ij, -, id, ie, -⟩, ⟨-, jd, je, -⟩, -⟩ := n
    linarith [(R.tri i j k n').2, (R.pair d i (Ne.symm id)).2, (R.pair e i (Ne.symm ie)).2,
      (R.pair d j (Ne.symm jd)).2, (R.pair e j (Ne.symm je)).2, (R.pair i j ij).1]

theorem six_player_arm {v : Finset (Fin 6) → ℝ} (h0 : ∀ j, v {j} = 0) (sa : Superadditive v)
    (cs : ConstantSum v) (one : v univ = 1)
    (pairs : ∀ a b : Fin 6, a ≠ b → 28 / 100 ≤ v {a, b} ∧ v {a, b} ≤ 35 / 100)
    (tri : ∀ S : Finset (Fin 6), S.card = 3 → 45 / 100 ≤ v S ∧ v S ≤ 55 / 100)
    (i : Fin 6) (A : Arms)
    (good : ∀ h, h ∉ A.B → ∀ a b, [h, a, b].Nodup →
      sub5 v i {h, a, b} ≤ w (sub5 v i) h a + w (sub5 v i) h b - VNM.M5.f (sub5 v i) h)
    (bad : ∀ k, k ∈ A.B → [k, A.a k, A.b k].Nodup ∧
      w (sub5 v i) k (A.a k) + w (sub5 v i) k (A.b k) - VNM.M5.f (sub5 v i) k
        < sub5 v i {k, A.a k, A.b k} ∧
      ∀ p q, [k, p, q].Nodup → ({k, p, q} : Finset (Fin 5)) ≠ {k, A.a k, A.b k} →
        sub5 v i {k, p, q} ≤ w (sub5 v i) k p + w (sub5 v i) k q - s1 (sub5 v i) A k)
    (H1 : ∀ p q : Fin 5, p ≠ q →
      w (sub5 v i) p q ≤ m (sub5 v i) p + VNM.M5.f (sub5 v i) q) : Solvable v := by
  have v0 : v ∅ = 0 := by
    have := cs ∅
    rw [compl_empty] at this; linarith
  set u := sub5 v i with hu
  have R : Region u := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro S T h
      have := sa _ _ ((disjoint_map (Fin.succAboveEmb i)).2 h)
      rwa [← map_union] at this
    · intro j; simp [hu, sub5, h0]
    · have key : ∀ i : Fin 6, univ.map (Fin.succAboveEmb i) = ({i} : Finset (Fin 6))ᶜ := by decide
      have h := cs {i}
      rw [one, h0] at h
      rw [hu]; unfold sub5; rw [key]; linarith
    · intro a b ab
      have e : w u a b = v {i.succAbove a, i.succAbove b} := by
        simp [w, hu, sub5, map_insert]
      rw [e]
      exact pairs _ _ (fun h => ab (Fin.succAbove_right_injective h))
    · intro a b c n
      refine tri _ ?_
      rw [card_map]
      simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
        and_true, List.nodup_nil] at n
      obtain ⟨⟨ab, ac⟩, bc⟩ := n
      exact card_eq_three.2 ⟨a, b, c, ab, ac, bc, rfl⟩
    · have key : ∀ (i : Fin 6) (j : Fin 5),
          (univ.erase j).map (Fin.succAboveEmb i) = ({i, i.succAbove j} : Finset (Fin 6))ᶜ := by decide
      intro j
      have h := cs {i, i.succAbove j}
      rw [one] at h
      have e : m u j = v {i, i.succAbove j} := by
        unfold m
        rw [show u (univ.erase j) = v (({i, i.succAbove j} : Finset (Fin 6))ᶜ) by
          rw [hu]; unfold sub5; rw [key]]
        linarith
      rw [e]
      exact pairs _ _ (Fin.succAbove_ne i j).symm
  have s := solvableArm (region_hyp R A good bad H1)
  have key : ∀ x : Fin 6, x ≠ i ↔ x ∈ (univ.erase i : Finset (Fin 6)) := by simp
  let eq : Fin 5 ≃ ↥(univ.erase i : Finset (Fin 6)) :=
    (finSuccAboveEquiv i).trans (Equiv.subtypeEquivRight key)
  have r : VNM.Joining.relabel eq (restrict v (univ.erase i)) = u := by
    funext S
    unfold VNM.Joining.relabel restrict
    rw [hu, map_map]
    rfl
  obtain ⟨K, hK⟩ := VNM.Joining.solvable_relabel eq (restrict v (univ.erase i)) (r ▸ s)
  refine ⟨_, stable_extend (K := univ.erase i) v0 (fun j _ => h0 j) ?_ hK⟩
  have h := cs {i}
  rw [h0, compl_singleton] at h
  linarith

/-! ### a member game with three bad players (players 0, 1, 2 share the bad triple) -/

/-- coalitions of size 2..6 worth .3, .5, .7, 1, 1, except the triple {0,1,2} worth .55 and
its complement .45 -/
noncomputable def game6 : Finset (Fin 6) → ℝ := fun S =>
  match S.card with
  | 0 => 0
  | 1 => 0
  | 2 => 3 / 10
  | 3 => if S = {0, 1, 2} then 55 / 100 else if S = {3, 4, 5} then 45 / 100 else 1 / 2
  | 4 => 7 / 10
  | _ => 1

def arms : Arms := ⟨{0, 1, 2}, ![1, 0, 0, 0, 0], ![2, 2, 1, 0, 0]⟩

theorem game6_solvable : Solvable game6 := by
  have c6 : ∀ S : Finset (Fin 6), S.card ≤ 6 := fun S => by simpa using S.card_le_univ
  have t3 : ∀ S : Finset (Fin 6), S.card = 3 →
      game6 S = if S = {0, 1, 2} then 55 / 100 else if S = {3, 4, 5} then 45 / 100 else 1 / 2 :=
    fun S h => by simp only [game6, h]
  have rng : ∀ S : Finset (Fin 6), S.card = 3 → 45 / 100 ≤ game6 S ∧ game6 S ≤ 55 / 100 :=
    fun S h => by
      rw [t3 S h]
      split
      · norm_num
      split <;> norm_num
  have p2 : ∀ a b : Fin 6, a ≠ b → game6 {a, b} = 3 / 10 := fun a b ab => by
    simp only [game6, card_pair ab]
  have sub : ∀ S : Finset (Fin 5), sub5 game6 5 S = game6 (S.map (Fin.succAboveEmb 5)) := fun _ => rfl
  have w2 : ∀ a b : Fin 5, a ≠ b → w (sub5 game6 5) a b = 3 / 10 := fun a b ab => by
    unfold w
    rw [sub, map_insert, map_singleton]
    exact p2 _ _ (fun h => ab (Fin.succAbove_right_injective h))
  have fk : ∀ k : Fin 5, VNM.M5.f (sub5 game6 5) k = 1 / 15 := fun k => by
    obtain ⟨a, b, c, d, n⟩ := four_more k
    have e := f3 (v := sub5 game6 5) n
    simp only [List.nodup_cons, List.mem_cons, not_or] at n
    obtain ⟨⟨ka, kb, kc, kd, -⟩, -⟩ := n
    rw [w2 k a ka, w2 k b kb, w2 k c kc, w2 k d kd] at e
    linarith
  have mj : ∀ j : Fin 5, m (sub5 game6 5) j = 3 / 10 := fun j => by
    have c4 : (univ.erase j : Finset (Fin 5)).card = 4 := by
      rw [card_erase_of_mem (mem_univ j)]; rfl
    unfold m
    rw [sub]
    simp only [game6, card_map, c4]
    norm_num
  -- the triples of the five-player game
  have tv : ∀ a b c : Fin 5, [a, b, c].Nodup → sub5 game6 5 {a, b, c}
      = if ({a, b, c} : Finset (Fin 5)) = {0, 1, 2} then 55 / 100 else 1 / 2 := by
    intro a b c n
    have c3 : ({a, b, c} : Finset (Fin 5)).card = 3 := by
      simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
        and_true, List.nodup_nil] at n
      exact card_eq_three.2 ⟨a, b, c, n.1.1, n.1.2, n.2, rfl⟩
    have e1 : ∀ S : Finset (Fin 5), S.map (Fin.succAboveEmb 5) = ({0, 1, 2} : Finset (Fin 6))
        ↔ S = {0, 1, 2} := by decide
    have e2 : ∀ S : Finset (Fin 5), S.map (Fin.succAboveEmb 5) ≠ ({3, 4, 5} : Finset (Fin 6)) := by
      decide
    rw [sub, t3 _ (by rw [card_map]; exact c3)]
    simp only [e1, e2, if_false]
  have nbad : ∀ h a b : Fin 5, h ∉ arms.B → ({h, a, b} : Finset (Fin 5)) ≠ {0, 1, 2} := by
    intro h a b hg e
    exact hg (show h ∈ ({0, 1, 2} : Finset (Fin 5)) from e ▸ mem_insert_self _ _)
  have T : ∀ k, k ∈ arms.B → ({k, arms.a k, arms.b k} : Finset (Fin 5)) = {0, 1, 2} ∧
      [k, arms.a k, arms.b k].Nodup := by decide
  have s1k : ∀ k, k ∈ arms.B → s1 (sub5 game6 5) arms k = 3 / 40 := by
    intro k hk
    obtain ⟨e, nd⟩ := T k hk
    have n' := nd
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
      and_true, List.nodup_nil] at n'
    unfold s1 s2
    rw [fk, w2 _ _ n'.1.1, w2 _ _ n'.1.2, tv _ _ _ nd, if_pos e]
    norm_num
  refine six_player_arm (v := game6) (fun j => by simp [game6]) ?_ ?_ (by simp [game6])
    (fun a b ab => by rw [p2 a b ab]; norm_num) rng 5 arms ?_ ?_ ?_
  · intro S T' h
    have hc := card_union_of_disjoint h
    have h6 := c6 (S ∪ T')
    rw [hc] at h6
    have h1 : S.card ≤ 6 := by omega
    have h2 : T'.card ≤ 6 := by omega
    have r3 : ∀ U : Finset (Fin 6), U.card = 3 → 45 / 100 ≤ game6 U ∧ game6 U ≤ 55 / 100 := rng
    by_cases s0 : S.card = 0
    · rw [card_eq_zero.1 s0]; simp [game6]
    by_cases t0 : T'.card = 0
    · rw [card_eq_zero.1 t0]; simp [game6]
    have val : ∀ U : Finset (Fin 6), U.card ≠ 3 → game6 U =
        if U.card ≤ 1 then 0 else if U.card = 2 then 3 / 10 else if U.card = 4 then 7 / 10 else 1 := by
      intro U hU
      unfold game6
      have := c6 U
      interval_cases h : U.card <;> first | exact absurd rfl hU | norm_num
    by_cases s3 : S.card = 3
    · by_cases t3' : T'.card = 3
      · have both : (S = {0, 1, 2} → T' = {3, 4, 5}) ∧ (S = {3, 4, 5} → T' = {0, 1, 2}) := by
          have eq : T' = Sᶜ := by
            refine eq_of_subset_of_card_le (fun x hx => mem_compl.2 (fun hs =>
              disjoint_left.1 h hs hx)) ?_
            rw [card_compl, Fintype.card_fin]; omega
          constructor <;> intro e <;> rw [eq, e] <;> decide
        have back : (T' = {0, 1, 2} → S = {3, 4, 5}) ∧ (T' = {3, 4, 5} → S = {0, 1, 2}) := by
          have eq : S = T'ᶜ := by
            refine eq_of_subset_of_card_le (fun x hx => mem_compl.2 (fun ht =>
              disjoint_left.1 h hx ht)) ?_
            rw [card_compl, Fintype.card_fin]; omega
          constructor <;> intro e <;> rw [eq, e] <;> decide
        have u6 : game6 (S ∪ T') = 1 := by
          simp only [game6, hc, s3, t3']
        rw [u6, t3 S s3, t3 T' t3']
        have d1 : ({0, 1, 2} : Finset (Fin 6)) ≠ {3, 4, 5} := by decide
        by_cases a : S = {0, 1, 2}
        · rw [if_pos a, both.1 a, if_neg d1.symm, if_pos rfl]; norm_num
        by_cases b : S = {3, 4, 5}
        · rw [if_neg a, if_pos b, both.2 b, if_pos rfl]; norm_num
        rw [if_neg a, if_neg b, if_neg (fun e => b (back.1 e)), if_neg (fun e => a (back.2 e))]
        norm_num
      · have x := (r3 S s3).2
        rw [val T' t3']
        by_cases u : T'.card ≤ 1
        · have e : (S ∪ T').card = 4 := by omega
          have : game6 (S ∪ T') = 7 / 10 := by simp only [game6, e]
          rw [this, if_pos u]; linarith
        by_cases u2 : T'.card = 2
        · have e : (S ∪ T').card = 5 := by omega
          have : game6 (S ∪ T') = 1 := by simp only [game6, e]
          rw [this, if_neg u, if_pos u2]; linarith
        by_cases u4 : T'.card = 4
        · omega
        have e : (S ∪ T').card = 6 := by omega
        omega
    by_cases t3' : T'.card = 3
    · have x := (r3 T' t3').2
      rw [val S s3]
      by_cases u : S.card ≤ 1
      · have e : (S ∪ T').card = 4 := by omega
        have : game6 (S ∪ T') = 7 / 10 := by simp only [game6, e]
        rw [this, if_pos u]; linarith
      by_cases u2 : S.card = 2
      · have e : (S ∪ T').card = 5 := by omega
        have : game6 (S ∪ T') = 1 := by simp only [game6, e]
        rw [this, if_neg u, if_pos u2]; linarith
      omega
    rw [val S s3, val T' t3']
    by_cases u3 : (S ∪ T').card = 3
    · have a : S.card ≤ 1 ∨ T'.card ≤ 1 := by omega
      have := (r3 _ u3).1
      rcases a with a | a
      · have b : T'.card = 2 := by omega
        rw [if_pos a, if_neg (by omega), if_pos b]; linarith
      · have b : S.card = 2 := by omega
        rw [if_neg (by omega), if_pos b, if_pos a]; linarith
    rw [val _ u3, hc]
    interval_cases hS : S.card <;> interval_cases hT : T'.card <;> first
      | omega
      | norm_num
  · intro S
    have h1 := c6 S
    have hc : Sᶜ.card = 6 - S.card := by rw [card_compl, Fintype.card_fin]
    have u1 : game6 univ = 1 := by simp [game6]
    rw [u1]
    by_cases s3 : S.card = 3
    · have s3' : Sᶜ.card = 3 := by omega
      have k : ∀ S : Finset (Fin 6), (Sᶜ = {0, 1, 2} ↔ S = {3, 4, 5}) ∧
          (Sᶜ = {3, 4, 5} ↔ S = {0, 1, 2}) := by decide
      have d1 : ({0, 1, 2} : Finset (Fin 6)) ≠ {3, 4, 5} := by decide
      rw [t3 S s3, t3 _ s3']
      simp only [(k S).1, (k S).2]
      by_cases a : S = {0, 1, 2}
      · rw [a]; simp [d1]; norm_num
      by_cases b : S = {3, 4, 5}
      · rw [b]; simp [d1.symm]; norm_num
      simp [a, b]; norm_num
    unfold game6
    rw [hc]
    interval_cases hS : S.card <;> first | exact absurd rfl s3 | norm_num
  · intro h hg a b n
    have n' := n
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
      and_true, List.nodup_nil] at n'
    rw [tv _ _ _ n, if_neg (nbad h a b hg), w2 _ _ n'.1.1, w2 _ _ n'.1.2, fk]
    norm_num
  · intro k hk
    obtain ⟨e, nd⟩ := T k hk
    have n' := nd
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
      and_true, List.nodup_nil] at n'
    refine ⟨nd, ?_, fun p q n ne => ?_⟩
    · rw [tv _ _ _ nd, if_pos e, w2 _ _ n'.1.1, w2 _ _ n'.1.2, fk]; norm_num
    · have m' := n
      simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
        and_true, List.nodup_nil] at m'
      rw [e] at ne
      rw [tv _ _ _ n, if_neg ne, w2 _ _ m'.1.1, w2 _ _ m'.1.2, s1k k hk]
      norm_num
  · intro p q pq
    rw [w2 p q pq, mj, fk]; norm_num

#print axioms region_hyp
#print axioms six_player_arm
#print axioms game6_solvable

end VNM.Arm
