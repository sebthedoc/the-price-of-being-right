import NoH1ND5
import FourG5

/-!
# THEOREM-H5, external side, as one theorem (uncut pieces)

`IsPieces v h S`: `S` is the set of pieces of player `h` for its type.  In every five-player game of
the region with (H5), the core and the pieces of all players dominate every other imputation
(`h5_external`), and pieces exist for every player (`h5_external_exists`).  The upper pieces are
**not** cut at joint couples; `h5_external_cut` says what is missing for the cut set.
-/

open Finset

namespace VNM.Tops

variable {v : Finset (Fin 5) → ℝ}

/-- The pieces of the player `h`, by type. -/
inductive IsPieces (v : Finset (Fin 5) → ℝ) (h : Fin 5) : Set (Fin 5 → ℝ) → Prop
  | none (s : Fin 5) (hs : h ≠ s) (g : ∀ U ∈ tri h, Ex v h U ≤ 0) :
      IsPieces v h (Seg' v h s ∪ Zs v h)
  | one (a b c d : Fin 5) (T : TypeA v h a b c d) : IsPieces v h (ArmA v h a b c d ∪ Zs v h)
  | two (a b c d : Fin 5) (T : TwoBad v h a b c d) : IsPieces v h (K2 v h a b c d ∪ Zs v h)
  | k (a b c d : Fin 5) (T : TypeK v h a b c d) : IsPieces v h (KK v h a b c d)
  | m (a b c d : Fin 5) (T : TypeM v h a b c d) : IsPieces v h (MK v h a b c d)
  | d (a b c d : Fin 5) (T : ThreeBad v h a b c d) (hE : 0 ≤ W3.EE v h a b c) :
      IsPieces v h ((W3.W v h a b c d ∪ D3.Low v h a b c d) ∪ Zs v h)
  | n (a b c d : Fin 5) (T : ThreeBad v h a b c d) (hE : W3.EE v h a b c < 0) :
      IsPieces v h ((W3.W v h a b c d ∪ N3.Low v h a b c d) ∪ Zs v h)
  | p (a b c d : Fin 5) (T : P3.BadP v h a b c d) :
      IsPieces v h (P3.U v h a b c d ∪ P3.Low v h a b c d)
  | g (a b c d : Fin 5) (T : PG.BadG v h a b c d) :
      IsPieces v h (PG.Upp v h a b c d ∪ PG.Low v h a b c d)
  | tail (a b c d : Fin 5) (T : TL.TailT v h a b c d) :
      IsPieces v h (W3.W v h a b c d ∪ N3.Low v h a b c d ∪ ZK v h a b c d)
  | four (a b c d : Fin 5) (T : FL.FourT v h a b c d) :
      IsPieces v h (P3.U v h a b c d ∪ P3.Low v h a b c d ∪ ZK v h a b c d)
  | fourG (a b c d : Fin 5) (T : FG.FourG v h a b c d) :
      IsPieces v h (FG.Upp4 v h a b c d ∪ PG.Low v h a b c d ∪ ZK v h a b c d)

/-- A partner in a bad triple satisfies H1 ([20], first paragraph). -/
theorem arm_of_bad (H : Game v) {h p j : Fin 5} (n : [h, p, j].Nodup)
    (b : 0 < Ex v h {h, p, j}) : v {h, p} - (1 - v (Finset.univ.erase p)) ≤ lv v h := by
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨hp, hj⟩, pj⟩ := n0
  unfold Ex at b
  rw [X_triple h p j n] at b
  have t := (H.three {h, p, j} (Finset.card_eq_three.mpr ⟨h, p, j, hp, hj, pj, rfl⟩)).2
  have w := (H.two {h, j} (Finset.card_pair hj)).1
  have f := (H.four (Finset.univ.erase p) (by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  by_contra q
  linarith

theorem arm_of_bad' (H : Game v) {h p j : Fin 5} (n : [h, j, p].Nodup)
    (b : 0 < Ex v h {h, j, p}) : v {h, p} - (1 - v (Finset.univ.erase p)) ≤ lv v h := by
  have e : ({h, j, p} : Finset (Fin 5)) = {h, p, j} := by rw [Finset.pair_comm]
  have key : ∀ h j p : Fin 5, [h, j, p].Nodup → [h, p, j].Nodup := by decide +kernel
  exact arm_of_bad H (key _ _ _ n) (e ▸ b)

/-- H1 holds at `h` if every partner lies in a bad triple. -/
theorem arm_of_four {h a b c d : Fin 5} (n : [h, a, b, c, d].Nodup)
    (ha : v {h, a} - (1 - v (Finset.univ.erase a)) ≤ lv v h)
    (hb : v {h, b} - (1 - v (Finset.univ.erase b)) ≤ lv v h)
    (hc : v {h, c} - (1 - v (Finset.univ.erase c)) ≤ lv v h)
    (hd : v {h, d} - (1 - v (Finset.univ.erase d)) ≤ lv v h) : Arm v h (lv v h) := by
  intro u hu
  have q : u ∈ ({h, a, b, c, d} : Finset (Fin 5)) := univ5 n ▸ Finset.mem_univ u
  simp only [Finset.mem_insert, Finset.mem_singleton] at q
  rcases q with q | q | q | q | q
  · exact absurd q hu
  all_goals rw [q]; assumption

/-- The names of a labelling. -/
theorem names5 {h a b c d : Fin 5} (n : [h, a, b, c, d].Nodup) :
    [h, a, b].Nodup ∧ [h, a, c].Nodup ∧ [h, b, c].Nodup ∧ [h, b, d].Nodup ∧ [h, c, d].Nodup ∧
      [h, b, a, c, d].Nodup ∧ [h, b, a, d, c].Nodup := by
  have key : ∀ h a b c d : Fin 5, [h, a, b, c, d].Nodup →
      [h, a, b].Nodup ∧ [h, a, c].Nodup ∧ [h, b, c].Nodup ∧ [h, b, d].Nodup ∧ [h, c, d].Nodup ∧
        [h, b, a, c, d].Nodup ∧ [h, b, a, d, c].Nodup := by decide +kernel
  exact key h a b c d n

/-- Every type's pieces have the four properties. -/
theorem props_of_pieces (H : Game v) (h5 : H5 v) {h : Fin 5} {S : Set (Fin 5 → ℝ)}
    (P : IsPieces v h S) : Props v h S := by
  have pn : ∀ j, h ≠ j → Pn v h j ≤ v {h, j} := fun j q => h5 h j q
  have ne : ∀ {a b c d : Fin 5}, [h, a, b, c, d].Nodup → h ≠ a ∧ h ≠ b ∧ h ≠ c ∧ h ≠ d := by
    intro a b c d n
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true] at n
    exact n.1
  cases P with
  | none s hs g => exact propsH H (weakG H hs g)
  | one a b c d T => exact propsH H (weakA H T)
  | two a b c d T => exact propsH H (weakTwo H T)
  | k a b c d T =>
    obtain ⟨ab, -, -, -, cd, -, -⟩ := names5 T.nodup
    exact propsK H T (arm_of_four T.nodup (arm_of_bad H ab T.bab) (arm_of_bad' H ab T.bab)
      (arm_of_bad H cd T.bcd) (arm_of_bad' H cd T.bcd))
  | m a b c d T =>
    obtain ⟨ab, -, -, -, cd, -, -⟩ := names5 T.nodup
    have b := lt_of_lt_of_le T.bac T.le
    exact propsM H T (arm_of_four T.nodup (arm_of_bad H ab b) (arm_of_bad' H ab b)
      (arm_of_bad H cd T.bcd) (arm_of_bad' H cd T.bcd)) (pn a (ne T.nodup).1)
      (pn c (ne T.nodup).2.2.1)
  | d a b c d T hE => exact propsD0 H T hE
  | n a b c d T hE => exact propsN0 H T hE
  | p a b c d T =>
    obtain ⟨ab, ac, -, bd, -, -, -⟩ := names5 T.nodup
    exact P3.props_P H T (arm_of_four T.nodup (arm_of_bad H ab T.bab) (arm_of_bad' H ab T.bab)
      (arm_of_bad' H ac T.bac) (arm_of_bad' H bd T.bbd))
  | g a b c d T =>
    obtain ⟨ab, ac, -, bd, -, -, -⟩ := names5 T.nodup
    exact PG.props_G H T (arm_of_four T.nodup (arm_of_bad H ab T.bab) (arm_of_bad' H ab T.bab)
      (arm_of_bad' H ac T.bac) (arm_of_bad' H bd T.bbd))
  | tail a b c d T =>
    obtain ⟨ab, ac, -, -, cd, -, -⟩ := names5 T.nodup
    exact TL.props_tail H T (arm_of_four T.nodup (arm_of_bad H ab T.bab) (arm_of_bad' H ab T.bab)
      (arm_of_bad' H ac T.bac) (arm_of_bad' H cd T.bcd)) (pn a (ne T.nodup).1)
      (pn b (ne T.nodup).2.1) (pn c (ne T.nodup).2.2.1)
  | four a b c d T =>
    obtain ⟨ab, ac, -, bd, -, -, -⟩ := names5 T.nodup
    exact FL.props_four H T (arm_of_four T.nodup (arm_of_bad H ab T.bab) (arm_of_bad' H ab T.bab)
      (arm_of_bad' H ac T.bac) (arm_of_bad' H bd T.bbd)) (pn a (ne T.nodup).1)
      (pn b (ne T.nodup).2.1) (pn c (ne T.nodup).2.2.1)
  | fourG a b c d T =>
    obtain ⟨ab, ac, -, bd, -, -, -⟩ := names5 T.nodup
    exact FG.props_fourG H T (arm_of_four T.nodup (arm_of_bad H ab T.bab) (arm_of_bad' H ab T.bab)
      (arm_of_bad' H ac T.bac) (arm_of_bad' H bd T.bbd)) (pn a (ne T.nodup).1)
      (pn b (ne T.nodup).2.1) (pn c (ne T.nodup).2.2.1)

/-- Every player has a type, hence pieces. -/
theorem exists_pieces (h5 : H5 v) (h : Fin 5) : ∃ S, IsPieces v h S := by
  rcases classify h (fun q hq => h5 h q hq) with e | ⟨a, b, c, d, n, max, shapes⟩
  · have g : ∀ U ∈ tri h, Ex v h U ≤ 0 := fun U hU => not_lt.1 fun q => by
      have : U ∈ bads v h := Finset.mem_filter.2 ⟨hU, q⟩
      rw [e] at this; exact absurd this (Finset.notMem_empty _)
    have other : ∀ h : Fin 5, ∃ s : Fin 5, h ≠ s := by decide
    obtain ⟨s, hs⟩ := other h
    exact ⟨_, IsPieces.none s hs g⟩
  obtain ⟨ab, ac, bc, bd, cd, n1, n2⟩ := names5 n
  have sab : ({h, b, a} : Finset (Fin 5)) = {h, a, b} := by rw [Finset.pair_comm]
  have sdc : ({h, d, c} : Finset (Fin 5)) = {h, c, d} := by rw [Finset.pair_comm]
  -- positivity and exhaustiveness read off `bads`
  have pos : ∀ (F : Finset (Finset (Fin 5))), bads v h = F → ∀ U ∈ F, 0 < Ex v h U := by
    intro F e U m
    rw [← e] at m
    exact (Finset.mem_filter.1 m).2
  have only : ∀ (F : Finset (Finset (Fin 5))), bads v h = F →
      ∀ U ∈ tri h, 0 < Ex v h U → U ∈ F := by
    intro F e U hU q
    rw [← e]; exact Finset.mem_filter.2 ⟨hU, q⟩
  have mab := max _ (tri_mem h a b ab)
  have mac := max _ (tri_mem h a c ac)
  have mbc := max _ (tri_mem h b c bc)
  have mbd := max _ (tri_mem h b d bd)
  have mcd := max _ (tri_mem h c d cd)
  rcases shapes with e | e | e | e | e | e | e | e
  · refine ⟨_, IsPieces.one a b c d ⟨n, pos _ e _ (by simp), fun U hU q => ?_⟩⟩
    simpa using only _ e U hU q
  · refine ⟨_, IsPieces.two a b c d ⟨n, pos _ e _ (by simp), pos _ e _ (by simp), mac,
      fun U hU q => ?_⟩⟩
    simpa using only _ e U hU q
  · refine ⟨_, IsPieces.k a b c d ⟨n, pos _ e _ (by simp), pos _ e _ (by simp), mcd,
      fun U hU q => ?_⟩⟩
    simpa using only _ e U hU q
  · refine ⟨_, IsPieces.m a b c d ⟨n, pos _ e _ (by simp), pos _ e _ (by simp), mac, mcd,
      fun U hU q => ?_⟩⟩
    simpa using only _ e U hU q
  · -- N and D
    have main : ∃ a b c d : Fin 5, ThreeBad v h a b c d := by
      by_cases le : Ex v h {h, b, c} ≤ Ex v h {h, a, c}
      · refine ⟨a, b, c, d, n, pos _ e _ (by simp), pos _ e _ (by simp), pos _ e _ (by simp),
          mac, le, fun U hU q => ?_⟩
        simpa using only _ e U hU q
      · refine ⟨b, a, c, d, n1, sab.symm ▸ pos _ e _ (by simp), pos _ e _ (by simp),
          pos _ e _ (by simp), sab.symm ▸ mbc, (not_le.1 le).le, fun U hU q => ?_⟩
        have := only _ e U hU q
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with r | r | r
        · exact Or.inl (r.trans sab.symm)
        · exact Or.inr (Or.inr r)
        · exact Or.inr (Or.inl r)
    obtain ⟨a', b', c', d', T⟩ := main
    by_cases E : 0 ≤ W3.EE v h a' b' c'
    · exact ⟨_, IsPieces.d a' b' c' d' T E⟩
    · exact ⟨_, IsPieces.n a' b' c' d' T (not_le.1 E)⟩
  · -- P
    have main : ∃ a b c d : Fin 5, [h, a, b, c, d].Nodup ∧ 0 < Ex v h {h, a, b} ∧
        0 < Ex v h {h, a, c} ∧ 0 < Ex v h {h, b, d} ∧ Ex v h {h, a, c} ≤ Ex v h {h, a, b} ∧
        Ex v h {h, b, d} ≤ Ex v h {h, a, c} ∧ (∀ U ∈ tri h, 0 < Ex v h U →
          U = {h, a, b} ∨ U = {h, a, c} ∨ U = {h, b, d}) := by
      by_cases le : Ex v h {h, b, d} ≤ Ex v h {h, a, c}
      · refine ⟨a, b, c, d, n, pos _ e _ (by simp), pos _ e _ (by simp), pos _ e _ (by simp),
          mac, le, fun U hU q => ?_⟩
        simpa using only _ e U hU q
      · refine ⟨b, a, d, c, n2, sab.symm ▸ pos _ e _ (by simp), pos _ e _ (by simp),
          pos _ e _ (by simp), sab.symm ▸ mbd, (not_le.1 le).le, fun U hU q => ?_⟩
        have := only _ e U hU q
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with r | r | r
        · exact Or.inl (r.trans sab.symm)
        · exact Or.inr (Or.inr r)
        · exact Or.inr (Or.inl r)
    obtain ⟨a', b', c', d', m, p1, p2, p3, l1, l2, o⟩ := main
    by_cases s : Ex v h {h, a', c'} + Ex v h {h, b', d'} ≤ Ex v h {h, a', b'}
    · exact ⟨_, IsPieces.p a' b' c' d' ⟨m, p1, p2, p3, l1, l2, s, o⟩⟩
    · exact ⟨_, IsPieces.g a' b' c' d' ⟨m, p1, p2, p3, l1, l2, not_le.1 s, o⟩⟩
  · -- tail
    by_cases le : Ex v h {h, b, c} ≤ Ex v h {h, a, c}
    · refine ⟨_, IsPieces.tail a b c d ⟨n, pos _ e _ (by simp), pos _ e _ (by simp),
        pos _ e _ (by simp), pos _ e _ (by simp), mac, le, mcd, fun U hU q => ?_⟩⟩
      simpa using only _ e U hU q
    · refine ⟨_, IsPieces.tail b a c d ⟨n1, sab.symm ▸ pos _ e _ (by simp), pos _ e _ (by simp),
        pos _ e _ (by simp), pos _ e _ (by simp), sab.symm ▸ mbc, (not_le.1 le).le,
        sab.symm ▸ mcd, fun U hU q => ?_⟩⟩
      have := only _ e U hU q
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with r | r | r | r
      · exact Or.inl (r.trans sab.symm)
      · exact Or.inr (Or.inr (Or.inl r))
      · exact Or.inr (Or.inl r)
      · exact Or.inr (Or.inr (Or.inr r))
  · -- four-cycle
    have main : ∃ a b c d : Fin 5, [h, a, b, c, d].Nodup ∧ 0 < Ex v h {h, a, b} ∧
        0 < Ex v h {h, a, c} ∧ 0 < Ex v h {h, b, d} ∧ 0 < Ex v h {h, c, d} ∧
        Ex v h {h, a, c} ≤ Ex v h {h, a, b} ∧ Ex v h {h, b, d} ≤ Ex v h {h, a, c} ∧
        Ex v h {h, c, d} ≤ Ex v h {h, a, b} ∧ (∀ U ∈ tri h, 0 < Ex v h U →
          U = {h, a, b} ∨ U = {h, a, c} ∨ U = {h, b, d} ∨ U = {h, c, d}) := by
      by_cases le : Ex v h {h, b, d} ≤ Ex v h {h, a, c}
      · refine ⟨a, b, c, d, n, pos _ e _ (by simp), pos _ e _ (by simp), pos _ e _ (by simp),
          pos _ e _ (by simp), mac, le, mcd, fun U hU q => ?_⟩
        simpa using only _ e U hU q
      · refine ⟨b, a, d, c, n2, sab.symm ▸ pos _ e _ (by simp), pos _ e _ (by simp),
          pos _ e _ (by simp), sdc.symm ▸ pos _ e _ (by simp), sab.symm ▸ mbd, (not_le.1 le).le,
          by rw [sab, sdc]; exact mcd, fun U hU q => ?_⟩
        have := only _ e U hU q
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with r | r | r | r
        · exact Or.inl (r.trans sab.symm)
        · exact Or.inr (Or.inr (Or.inl r))
        · exact Or.inr (Or.inl r)
        · exact Or.inr (Or.inr (Or.inr (r.trans sdc.symm)))
    obtain ⟨a', b', c', d', m, p1, p2, p3, p4, l1, l2, l3, o⟩ := main
    by_cases s : Ex v h {h, a', c'} + Ex v h {h, b', d'} ≤ Ex v h {h, a', b'}
    · exact ⟨_, IsPieces.four a' b' c' d' ⟨m, p1, p2, p3, p4, l1, l2, s, l3, o⟩⟩
    · exact ⟨_, IsPieces.fourG a' b' c' d' ⟨m, p1, p2, p3, p4, l1, l2, not_le.1 s, l3, o⟩⟩

/-- **THEOREM-H5, external side, uncut pieces.** -/
theorem h5_external (H : Game v) (h5 : H5 v) (Kh : Fin 5 → Set (Fin 5 → ℝ))
    (P : ∀ h, IsPieces v h (Kh h)) :
    ∀ z ∈ VNM.imputations v, z ∉ VNM.core v ∪ ⋃ h, Kh h →
      ∃ x ∈ VNM.core v ∪ ⋃ h, Kh h, VNM.Dominates v x z :=
  external_of_props H h5 Kh fun h => props_of_pieces H h5 (P h)

theorem h5_external_exists (H : Game v) (h5 : H5 v) :
    ∃ Kh : Fin 5 → Set (Fin 5 → ℝ), (∀ h, IsPieces v h (Kh h)) ∧
      ∀ z ∈ VNM.imputations v, z ∉ VNM.core v ∪ ⋃ h, Kh h →
        ∃ x ∈ VNM.core v ∪ ⋃ h, Kh h, VNM.Dominates v x z := by
  choose Kh P using fun h => exists_pieces h5 h
  exact ⟨Kh, P, h5_external H h5 Kh P⟩

/-- What is not proved about the cut family `Kc`: a removed point, and an imputation that an uncut
point dominates, is still dominated from the cut set. -/
def CutsHarmless (v : Finset (Fin 5) → ℝ) (Kh Kc : Fin 5 → Set (Fin 5 → ℝ)) : Prop :=
  ∀ z ∈ VNM.imputations v, z ∉ VNM.core v ∪ ⋃ h, Kc h →
    (z ∈ ⋃ h, Kh h) ∨ (∃ x ∈ ⋃ h, Kh h, VNM.Dominates v x z) →
    ∃ x ∈ VNM.core v ∪ ⋃ h, Kc h, VNM.Dominates v x z

theorem h5_external_cut (H : Game v) (h5 : H5 v) (Kh Kc : Fin 5 → Set (Fin 5 → ℝ))
    (P : ∀ h, IsPieces v h (Kh h)) (cut : CutsHarmless v Kh Kc) :
    ∀ z ∈ VNM.imputations v, z ∉ VNM.core v ∪ ⋃ h, Kc h →
      ∃ x ∈ VNM.core v ∪ ⋃ h, Kc h, VNM.Dominates v x z := by
  intro z hz out
  by_cases m : z ∈ ⋃ h, Kh h
  · exact cut z hz out (Or.inl m)
  obtain ⟨x, xm, q⟩ := h5_external H h5 Kh P z hz
    (fun r => r.elim (fun c => out (Or.inl c)) m)
  rcases xm with xm | xm
  · exact ⟨x, Or.inl xm, q⟩
  · exact cut z hz out (Or.inr ⟨x, xm, q⟩)

/-- The hypotheses can hold. -/
theorem h5_external_nonempty : ∃ v : Finset (Fin 5) → ℝ, Game v ∧ H5 v :=
  ⟨jv, witnessJ.1.toGame, witnessJ.2.1⟩

end VNM.Tops

#print axioms VNM.Tops.h5_external
#print axioms VNM.Tops.h5_external_exists
#print axioms VNM.Tops.h5_external_cut
#print axioms VNM.Tops.h5_external_nonempty
