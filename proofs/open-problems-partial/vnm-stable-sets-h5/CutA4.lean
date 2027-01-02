import CutA3

/-!
**`CutsHarmless`** for every cut family of the type list, and the stability theorem with the four
internal statements as its only named hypotheses.
-/

set_option maxHeartbeats 8000000

namespace VNM.Tops

variable {v : Finset (Fin 5) → ℝ}

theorem inTri {h : Fin 5} {U : Finset (Fin 5)} (c : U.card = 3) (m : h ∈ U) : U ∈ tri h := by
  simp only [tri, Finset.mem_filter, Finset.mem_powersetCard]
  exact ⟨⟨Finset.subset_univ _, c⟩, m⟩

/-- At most one bad triple of `h` contains `j`. -/
theorem cond_one (H : Game v) {h j : Fin 5} (hj : h ≠ j) (t : ℝ) (V : Finset (Fin 5))
    (only : ∀ U ∈ tri h, 0 < Ex v h U → j ∈ U → U = V) : CondC v h j t :=
  cond_of H hj t (fun U U' cU mU cU' mU' bU bU' ne jU jU' =>
    (ne ((only U (inTri cU mU) bU jU).trans (only U' (inTri cU' mU') bU' jU').symm)).elim)

/-- Two bad triples of `h` contain `j`, and the threshold is above `l_h` plus the smaller excess. -/
theorem cond_two (H : Game v) {h j : Fin 5} (hj : h ≠ j) (t : ℝ) (V W T : Finset (Fin 5))
    (only : ∀ U ∈ tri h, 0 < Ex v h U → j ∈ U → U = V ∨ U = W) (hT : T ∈ tri h)
    (max : ∀ U ∈ tri h, Ex v h U ≤ Ex v h T) (bad : 0 < Ex v h T) (le : Ex v h V ≤ Ex v h T)
    (ht : lv v h + Ex v h W ≤ t) : CondC v h j t := by
  refine cond_of H hj t (fun U U' cU mU cU' mU' bU bU' ne jU jU' => ?_)
  have D := worst_excess h T hT max bad
  have S : ∑ u ∈ Finset.univ.erase h, v {h, u} - 1 = 3 * fv v h := by unfold fv; ring
  rw [S]
  have key : X v h V + X v h W + 3 * fv v h ≤ t := by
    unfold Ex at D le ht
    linarith
  rcases only U (inTri cU mU) bU jU with r | r <;>
    rcases only U' (inTri cU' mU') bU' jU' with s | s
  · exact absurd (r.trans s.symm) ne
  · rw [r, s]; exact key
  · rw [r, s, add_comm (X v h W)]; exact key
  · exact absurd (r.trans s.symm) ne

/-- A joint couple needs two bad triples through one partner. -/
theorem no_cut {h i j : Fin 5} (C : CutP v h i j)
    (no : ∀ b c : Fin 5, [h, i, b].Nodup → [h, i, c].Nodup → b ≠ c → 0 < Ex v h {h, i, b} →
      0 < Ex v h {h, i, c} → False) : False := by
  obtain ⟨b, c, n, bb, bc, -⟩ := C
  have key : ∀ h i u w j : Fin 5, [h, i, u, w, j].Nodup →
      [h, i, u].Nodup ∧ [h, i, w].Nodup ∧ u ≠ w := by decide +kernel
  obtain ⟨n1, n2, ne⟩ := key _ _ _ _ _ n
  exact no b c n1 n2 ne bb bc

theorem joint_all (H : Game v) (h5 : H5 v) (Kh Kc : Fin 5 → Set (Fin 5 → ℝ))
    (C : ∀ h, IsCut v h (Kh h) (Kc h)) (h : Fin 5) (joint : ∃ i j, CutP v h i j) :
    PropsT v h (VNM.core v ∪ ⋃ h, Kc h) (fun q t => Thr v h q t ∨ LowT v h q t) := by
  have S := serves_all H h5 Kh Kc C
  obtain ⟨i, j, Cj⟩ := joint
  have kh : ∀ x ∈ Kc h, x ∈ VNM.core v ∪ ⋃ h, Kc h := fun x hx =>
    Or.inr (Set.mem_iUnion.2 ⟨h, hx⟩)
  have same : ∀ b c : Fin 5, [h, i, b].Nodup → [h, i, c].Nodup → b ≠ c →
      ∀ U : Finset (Fin 5), ({h, i, b} : Finset (Fin 5)) = U →
      ({h, i, c} : Finset (Fin 5)) = U → False := by
    intro b c n1 n2 ne U e1 e2
    have m : b ∈ ({h, i, c} : Finset (Fin 5)) := by rw [e2, ← e1]; simp
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true] at n1
    obtain ⟨⟨-, hb⟩, ib⟩ := n1
    simp only [Finset.mem_insert, Finset.mem_singleton, Ne.symm hb, Ne.symm ib, ne,
      false_or] at m
  have cc := C h
  generalize Kh h = A at cc
  generalize hB : Kc h = B at cc
  rw [hB] at kh
  cases cc with
  | none s hs g =>
    exact (no_cut Cj (fun b c n1 _ _ bb _ => not_lt.2 (g _ (tri_mem h i b n1)) bb)).elim
  | one a b c d T =>
    exact (no_cut Cj (fun x y n1 n2 ne bx by' => same x y n1 n2 ne _
      (T.only _ (tri_mem h i x n1) bx) (T.only _ (tri_mem h i y n2) by'))).elim
  | k a b c d T =>
    refine (no_cut Cj (fun x y n1 n2 ne bx by' => ?_)).elim
    have m := T.nodup
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true] at m
    obtain ⟨-, ⟨-, ac, ad⟩, ⟨bc0, bd⟩, -⟩ := m
    have mm : ∀ z w p q : Fin 5, [h, i, z].Nodup → ({h, i, z} : Finset (Fin 5)) = {h, p, q} →
        i = p ∨ i = q := by
      intro z w p q n e
      simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
        not_false_eq_true, and_true] at n
      have m1 : i ∈ ({h, i, z} : Finset (Fin 5)) := by simp
      rw [e] at m1
      simpa only [Finset.mem_insert, Finset.mem_singleton, Ne.symm n.1.1, false_or] using m1
    have no : (i = a ∨ i = b) → (i = c ∨ i = d) → False := by
      rintro (r | r) (s | s)
      exacts [ac (r.symm.trans s), ad (r.symm.trans s), bc0 (r.symm.trans s),
        bd (r.symm.trans s)]
    rcases T.only _ (tri_mem h i x n1) bx with e1 | e1 <;>
      rcases T.only _ (tri_mem h i y n2) by' with e2 | e2
    exacts [same x y n1 n2 ne _ e1 e2, no (mm x x _ _ n1 e1) (mm y y _ _ n2 e2),
      no (mm y y _ _ n2 e2) (mm x x _ _ n1 e1), same x y n1 n2 ne _ e1 e2]
  | two a b c d T =>
    obtain ⟨e1, e2⟩ := cut_two T Cj
    rw [e1, e2] at Cj
    have J : 0 < 2 * v {h, a, b} + 2 * v {h, a, c} + v {h, d} + v {a, d} - 3 * v {h, a} - 2 :=
      cutP_Jc T.nodup Cj
    have s := demand S T.nodup Cj
    have n := T.nodup
    have m := n
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true] at m
    obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := m
    refine (two_cut_K H T J Kc hB s.1 s.2).weaken (fun q t r => r.imp id ?_)
    rintro ⟨rfl, arm⟩ l
    refine ⟨arm, cond_one H hd t ∅ (fun U hU bU dU => ?_), fun z e zd hlt =>
      lemmaPd_z H T z (e ▸ arm) (e ▸ l) zd hlt (h5 h q hd)⟩
    rcases T.only U hU bU with r | r <;> rw [r] at dU <;>
      simp [Ne.symm hd, Ne.symm ad, Ne.symm bd, Ne.symm cd] at dU
  | m a b c d T =>
    obtain ⟨e1, e2⟩ := cut_m H T Cj
    rw [e1, e2] at Cj
    have J : 0 < 2 * v {h, a, b} + 2 * v {h, a, c} + v {h, d} + v {a, d} - 3 * v {h, a} - 2 :=
      cutP_Jc T.nodup Cj
    have s := demand S T.nodup Cj
    have n := T.nodup
    have m := n
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true] at m
    obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := m
    obtain ⟨nab, -, -, -, ncd, -, -⟩ := names5 T.nodup
    have bb := lt_of_lt_of_le T.bac T.le
    have h1 : Arm v h (lv v h) := arm_of_four T.nodup (arm_of_bad H nab bb)
      (arm_of_bad' H nab bb) (arm_of_bad H ncd T.bcd) (arm_of_bad' H ncd T.bcd)
    refine (m_cut_K H T (h5 h a ha) (h5 h c hc) J Kc hB s.1 s.2).weaken
      (fun q t r => r.imp id ?_)
    rintro ⟨rfl, big⟩ l
    have arm : Arm v h t := h1.mono (lv_le h _ l)
    refine ⟨arm, cond_one H hd t {h, c, q} (fun U hU bU dU => ?_), fun z e zd hlt =>
      lemmaPm H T z (e ▸ arm) (e ▸ l) (e ▸ big) zd hlt (h5 h q hd)⟩
    rcases T.only U hU bU with r | r | r
    · rw [r] at dU; simp [Ne.symm hd, Ne.symm ad, Ne.symm bd] at dU
    · rw [r] at dU; simp [Ne.symm hd, Ne.symm ad, Ne.symm cd] at dU
    · exact r
  | d a b c d T hE =>
    have n := T.nodup
    have m := n
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true] at m
    obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := m
    obtain ⟨hp, pd, inj, -⟩ := W3.partners n
    have nod : ∀ i j l : Fin 3, i ≠ j → i ≠ l → j ≠ l →
        [h, W3.P a b c i, W3.P a b c j, W3.P a b c l, d].Nodup := fun i j l p q r => by
      simp [hp i, hp j, hp l, hd, pd, inj.ne p, inj.ne q, inj.ne r]
    refine (W3.nd_cut_D H T hE Kc hB
      (fun i j l p q r Ci => (demand S (nod i j l p q r) Ci).1)
      (fun i j l p q r Ci z hz P2 lz U more zK => ?_)).weaken (fun q t r => r.imp id ?_)
    · refine (demand S (nod i j l p q r) Ci).2 z hz P2 lz ?_ more zK
      have La : Lc v (W3.P a b c i) h (W3.P a b c j) (W3.P a b c l) d =
          Lc v h (W3.P a b c i) (W3.P a b c j) (W3.P a b c l) d - v {h, d} +
            v {W3.P a b c i, d} := by
        have c1 : ∀ x : Fin 5, ({W3.P a b c i, h, x} : Finset (Fin 5)) =
            {h, W3.P a b c i, x} := fun x => Finset.insert_comm _ h {x}
        unfold Lc; rw [c1, c1, Finset.pair_comm (W3.P a b c i) h]; ring
      rw [La, Finset.pair_comm (W3.P a b c i) h]; linarith
    rintro ⟨rfl, arm, low⟩ l
    refine ⟨arm, cond_one H hd t ∅ (fun U hU bU dU => ?_), fun z e zd hlt =>
      W3.pnd H T z (e ▸ arm) (e ▸ l) (e ▸ low) zd hlt (h5 h q hd)⟩
    rcases T.only U hU bU with r | r | r <;> rw [r] at dU <;>
      simp [Ne.symm hd, Ne.symm ad, Ne.symm bd, Ne.symm cd] at dU
  | n a b c d T hE =>
    have n := T.nodup
    have m := n
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true] at m
    obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := m
    obtain ⟨hp, pd, inj, -⟩ := W3.partners n
    have nod : ∀ i j l : Fin 3, i ≠ j → i ≠ l → j ≠ l →
        [h, W3.P a b c i, W3.P a b c j, W3.P a b c l, d].Nodup := fun i j l p q r => by
      simp [hp i, hp j, hp l, hd, pd, inj.ne p, inj.ne q, inj.ne r]
    refine (W3.nd_cut_N H T hE Kc hB
      (fun i j l p q r Ci => (demand S (nod i j l p q r) Ci).1)
      (fun i j l p q r Ci z hz P2 lz U more zK => ?_)).weaken (fun q t r => r.imp id ?_)
    · refine (demand S (nod i j l p q r) Ci).2 z hz P2 lz ?_ more zK
      have La : Lc v (W3.P a b c i) h (W3.P a b c j) (W3.P a b c l) d =
          Lc v h (W3.P a b c i) (W3.P a b c j) (W3.P a b c l) d - v {h, d} +
            v {W3.P a b c i, d} := by
        have c1 : ∀ x : Fin 5, ({W3.P a b c i, h, x} : Finset (Fin 5)) =
            {h, W3.P a b c i, x} := fun x => Finset.insert_comm _ h {x}
        unfold Lc; rw [c1, c1, Finset.pair_comm (W3.P a b c i) h]; ring
      rw [La, Finset.pair_comm (W3.P a b c i) h]; linarith
    rintro ⟨rfl, arm, low⟩ l
    refine ⟨arm, cond_one H hd t ∅ (fun U hU bU dU => ?_), fun z e zd hlt =>
      W3.pnd H T z (e ▸ arm) (e ▸ l) (e ▸ low) zd hlt (h5 h q hd)⟩
    rcases T.only U hU bU with r | r | r <;> rw [r] at dU <;>
      simp [Ne.symm hd, Ne.symm ad, Ne.symm bd, Ne.symm cd] at dU
  | p a b c d T =>
    have n := T.nodup
    have m := n
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true] at m
    obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := m
    have nb : [h, b, a, d, c].Nodup := by
      simp [hb, ha, hd, hc, Ne.symm ab, bd, bc, ad, ac, Ne.symm cd]
    have nab : [h, a, b].Nodup := by simp [ha, hb, ab]
    have nac : [h, a, c].Nodup := by simp [ha, hc, ac]
    have nbd : [h, b, d].Nodup := by simp [hb, hd, bd]
    have h1 : Arm v h (lv v h) := arm_of_four n (arm_of_bad H nab T.bab)
      (arm_of_bad' H nab T.bab) (arm_of_bad' H nac T.bac) (arm_of_bad' H nbd T.bbd)
    refine (P3.p0_cut H T _ (fun x hx => kh x (.inl hx)) (fun x hx => kh x (.inr hx))
      (fun Ci => (demand S n Ci).1) (fun Ci => (demand S nb Ci).1)
      (fun Ci => (demand S n Ci).2) (fun Ci => (demand S nb Ci).2)).weaken
      (fun q t r => r.imp id ?_)
    intro hw l
    have arm : Arm v h t := h1.mono (lv_le h _ l)
    have hq : h ≠ q := by rcases hw with r | r <;> rw [r]; exacts [hc, hd]
    refine ⟨arm, ?_, fun z e zd hlt => P3.p0_pd H T z (e ▸ l) q hw zd hlt (h5 h q hq)⟩
    rcases hw with rfl | rfl
    · refine cond_one H hq t {h, a, q} (fun U hU bU dU => ?_)
      rcases T.only U hU bU with r | r | r
      · rw [r] at dU; simp [Ne.symm hc, Ne.symm ac, Ne.symm bc] at dU
      · exact r
      · rw [r] at dU; simp [Ne.symm hc, Ne.symm bc, cd] at dU
    · refine cond_one H hq t {h, b, q} (fun U hU bU dU => ?_)
      rcases T.only U hU bU with r | r | r
      · rw [r] at dU; simp [Ne.symm hd, Ne.symm ad, Ne.symm bd] at dU
      · rw [r] at dU; simp [Ne.symm hd, Ne.symm ad, Ne.symm cd] at dU
      · exact r
  | g a b c d T =>
    have n := T.nodup
    have m := n
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true] at m
    obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := m
    have nb : [h, b, a, d, c].Nodup := by
      simp [hb, ha, hd, hc, Ne.symm ab, bd, bc, ad, ac, Ne.symm cd]
    have nab : [h, a, b].Nodup := by simp [ha, hb, ab]
    have nac : [h, a, c].Nodup := by simp [ha, hc, ac]
    have nbd : [h, b, d].Nodup := by simp [hb, hd, bd]
    have h1 : Arm v h (lv v h) := arm_of_four n (arm_of_bad H nab T.bab)
      (arm_of_bad' H nab T.bab) (arm_of_bad' H nac T.bac) (arm_of_bad' H nbd T.bbd)
    refine (PG.pg_cut H T _ (fun x hx => kh x (.inl hx)) (fun x hx => kh x (.inr hx))
      (fun Ci => (demand S n Ci).1) (fun Ci => (demand S nb Ci).1)
      (fun Ci => (demand S n Ci).2) (fun Ci => (demand S nb Ci).2)).weaken
      (fun q t r => r.imp id ?_)
    rintro ⟨hw, big⟩ l
    have arm : Arm v h t := h1.mono (lv_le h _ l)
    have hq : h ≠ q := by rcases hw with r | r <;> rw [r]; exacts [hc, hd]
    refine ⟨arm, ?_, fun z e zd hlt =>
      PG.pg_pd H T z (e ▸ l) (e ▸ big) q hw zd hlt (h5 h q hq)⟩
    rcases hw with rfl | rfl
    · refine cond_one H hq t {h, a, q} (fun U hU bU dU => ?_)
      rcases T.only U hU bU with r | r | r
      · rw [r] at dU; simp [Ne.symm hc, Ne.symm ac, Ne.symm bc] at dU
      · exact r
      · rw [r] at dU; simp [Ne.symm hc, Ne.symm bc, cd] at dU
    · refine cond_one H hq t {h, b, q} (fun U hU bU dU => ?_)
      rcases T.only U hU bU with r | r | r
      · rw [r] at dU; simp [Ne.symm hd, Ne.symm ad, Ne.symm bd] at dU
      · rw [r] at dU; simp [Ne.symm hd, Ne.symm ad, Ne.symm cd] at dU
      · exact r
  | tail a b c d T =>
    have n := T.nodup
    have m := n
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true] at m
    obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := m
    have nab : [h, a, b].Nodup := by simp [ha, hb, ab]
    have ncd : [h, c, d].Nodup := by simp [hc, hd, cd]
    have h1 : Arm v h (lv v h) := arm_of_four n (arm_of_bad H nab T.bab)
      (arm_of_bad' H nab T.bab) (arm_of_bad H ncd T.bcd) (arm_of_bad' H ncd T.bcd)
    obtain ⟨hp, pd, inj, -⟩ := W3.partners n
    have nod : ∀ i j l : Fin 3, i ≠ j → i ≠ l → j ≠ l →
        [h, W3.P a b c i, W3.P a b c j, W3.P a b c l, d].Nodup := fun i j l p q r => by
      simp [hp i, hp j, hp l, hd, pd, inj.ne p, inj.ne q, inj.ne r]
    refine (TL.tail_cut H T h1 (h5 h a ha) (h5 h b hb) (h5 h c hc) _
      (fun x hx => kh x (.inl (.inl hx))) (fun x hx => kh x (.inl (.inr hx)))
      (fun x hx => kh x (.inr hx))
      (fun i j l p q r Ci => (demand S (nod i j l p q r) Ci).1)
      (fun i j l p q r Ci => (demand S (nod i j l p q r) Ci).2)).weaken
      (fun q t r => r.imp id ?_)
    rintro ⟨rfl, big⟩ l
    have arm : Arm v h t := h1.mono (lv_le h _ l)
    refine ⟨arm, cond_one H hd t {h, c, q} (fun U hU bU dU => ?_), fun z e zd hlt =>
      TL.tail_pd H T h1 z (e ▸ l) (e ▸ big) (h5 h a ha) (h5 h b hb) (h5 h c hc) zd hlt
        (h5 h q hd)⟩
    rcases T.only U hU bU with r | r | r | r
    · rw [r] at dU; simp [Ne.symm hd, Ne.symm ad, Ne.symm bd] at dU
    · rw [r] at dU; simp [Ne.symm hd, Ne.symm ad, Ne.symm cd] at dU
    · rw [r] at dU; simp [Ne.symm hd, Ne.symm bd, Ne.symm cd] at dU
    · exact r
  | four a b c d T =>
    have n := T.nodup
    have m := n
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true] at m
    obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := m
    have nb : [h, b, a, d, c].Nodup := by
      simp [hb, ha, hd, hc, Ne.symm ab, bd, bc, ad, ac, Ne.symm cd]
    have nab : [h, a, b].Nodup := by simp [ha, hb, ab]
    have ncd : [h, c, d].Nodup := by simp [hc, hd, cd]
    have h1 : Arm v h (lv v h) := arm_of_four n (arm_of_bad H nab T.bab)
      (arm_of_bad' H nab T.bab) (arm_of_bad H ncd T.bcd) (arm_of_bad' H ncd T.bcd)
    refine (FL.four_cut H T h1 (h5 h a ha) (h5 h b hb) (h5 h c hc) _
      (fun x hx => kh x (.inl (.inl hx))) (fun x hx => kh x (.inl (.inr hx)))
      (fun x hx => kh x (.inr hx))
      (fun J => (demandJ S n J).1) (fun J => (demandJ S nb J).1)
      (fun J => (demandJ S n J).2) (fun J => (demandJ S nb J).2)).weaken
      (fun q t r => r.imp id ?_)
    rintro ⟨hw, big⟩ l
    have arm : Arm v h t := h1.mono (lv_le h _ l)
    have hq : h ≠ q := by rcases hw with r | r <;> rw [r]; exacts [hc, hd]
    have Tt : ({h, a, b} : Finset (Fin 5)) ∈ tri h := tri_mem h a b nab
    have mx : ∀ U ∈ tri h, Ex v h U ≤ Ex v h {h, a, b} := fun U hU => by
      by_cases p : 0 < Ex v h U
      · rcases T.only U hU p with r | r | r | r <;> rw [r]
        exacts [T.le1, T.le2.trans T.le1, T.lecd]
      · exact (not_lt.1 p).trans T.bab.le
    refine ⟨arm, ?_, fun z e zd hlt =>
      FL.four_pd H T h1 z (e ▸ l) (e ▸ big) q hw zd hlt (h5 h q hq)⟩
    rcases hw with rfl | rfl
    · refine cond_two H hq t {h, a, q} {h, q, d} {h, a, b} (fun U hU bU dU => ?_) Tt mx T.bab
        T.le1 big
      rcases T.only U hU bU with r | r | r | r
      · rw [r] at dU; simp [Ne.symm hc, Ne.symm ac, Ne.symm bc] at dU
      · exact Or.inl r
      · rw [r] at dU; simp [Ne.symm hc, Ne.symm bc, cd] at dU
      · exact Or.inr r
    · refine cond_two H hq t {h, b, q} {h, c, q} {h, a, b} (fun U hU bU dU => ?_) Tt mx T.bab
        (T.le2.trans T.le1) big
      rcases T.only U hU bU with r | r | r | r
      · rw [r] at dU; simp [Ne.symm hd, Ne.symm ad, Ne.symm bd] at dU
      · rw [r] at dU; simp [Ne.symm hd, Ne.symm ad, Ne.symm cd] at dU
      · exact Or.inl r
      · exact Or.inr r
  | fourG a b c d T =>
    have n := T.nodup
    have m := n
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true] at m
    obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := m
    have nb : [h, b, a, d, c].Nodup := by
      simp [hb, ha, hd, hc, Ne.symm ab, bd, bc, ad, ac, Ne.symm cd]
    have nab : [h, a, b].Nodup := by simp [ha, hb, ab]
    have ncd : [h, c, d].Nodup := by simp [hc, hd, cd]
    have h1 : Arm v h (lv v h) := arm_of_four n (arm_of_bad H nab T.bab)
      (arm_of_bad' H nab T.bab) (arm_of_bad H ncd T.bcd) (arm_of_bad' H ncd T.bcd)
    refine (FG.fourG_cut H T h1 (h5 h a ha) (h5 h b hb) (h5 h c hc) _
      (fun x hx => kh x (.inl (.inl hx))) (fun x hx => kh x (.inl (.inr hx)))
      (fun x hx => kh x (.inr hx))
      (fun J => (demandJ S n J).1) (fun J => (demandJ S nb J).1)
      (fun J => (demandJ S n J).2) (fun J => (demandJ S nb J).2)).weaken
      (fun q t r => r.imp id ?_)
    rintro ⟨hw, big, big2⟩ l
    have arm : Arm v h t := h1.mono (lv_le h _ l)
    have hq : h ≠ q := by rcases hw with r | r <;> rw [r]; exacts [hc, hd]
    have Tt : ({h, a, b} : Finset (Fin 5)) ∈ tri h := tri_mem h a b nab
    have mx : ∀ U ∈ tri h, Ex v h U ≤ Ex v h {h, a, b} := fun U hU => by
      by_cases p : 0 < Ex v h U
      · rcases T.only U hU p with r | r | r | r <;> rw [r]
        exacts [T.le1, T.le2.trans T.le1, T.lecd]
      · exact (not_lt.1 p).trans T.bab.le
    refine ⟨arm, ?_, fun z e zd hlt =>
      FG.fourG_pd H T h1 z (e ▸ l) (e ▸ big) (e ▸ big2) q hw zd hlt (h5 h q hq)⟩
    rcases hw with rfl | rfl
    · refine cond_two H hq t {h, a, q} {h, q, d} {h, a, b} (fun U hU bU dU => ?_) Tt mx T.bab
        T.le1 big
      rcases T.only U hU bU with r | r | r | r
      · rw [r] at dU; simp [Ne.symm hc, Ne.symm ac, Ne.symm bc] at dU
      · exact Or.inl r
      · rw [r] at dU; simp [Ne.symm hc, Ne.symm bc, cd] at dU
      · exact Or.inr r
    · refine cond_two H hq t {h, b, q} {h, c, q} {h, a, b} (fun U hU bU dU => ?_) Tt mx T.bab
        (T.le2.trans T.le1) big
      rcases T.only U hU bU with r | r | r | r
      · rw [r] at dU; simp [Ne.symm hd, Ne.symm ad, Ne.symm bd] at dU
      · rw [r] at dU; simp [Ne.symm hd, Ne.symm ad, Ne.symm cd] at dU
      · exact Or.inl r
      · exact Or.inr r

/-- **`CutsHarmless`.**  No named hypothesis: every game with (H5) and every cut family. -/
theorem cutsHarmless (H : Game v) (h5 : H5 v) (Kh Kc : Fin 5 → Set (Fin 5 → ℝ))
    (C : ∀ h, IsCut v h (Kh h) (Kc h)) : CutsHarmless v Kh Kc :=
  cutsHarmless_of H h5 Kh Kc (LowT v)
    (fun p q z pq lp lq tp tq hlt => core_pair H h5 p q z pq lp lq tp tq hlt)
    (joint_all H h5 Kh Kc C) (fun h _ => C h)

/-- External stability of the core plus the cut pieces. -/
theorem h5_external_stable (H : Game v) (h5 : H5 v) (Kh Kc : Fin 5 → Set (Fin 5 → ℝ))
    (C : ∀ h, IsCut v h (Kh h) (Kc h)) :
    ∀ z ∈ VNM.imputations v, z ∉ VNM.core v ∪ ⋃ h, Kc h →
      ∃ x ∈ VNM.core v ∪ ⋃ h, Kc h, VNM.Dominates v x z :=
  h5_external_cut H h5 Kh Kc (fun h => (C h).isPieces) (cutsHarmless H h5 Kh Kc C)

/-- Stability with the four internal statements as the only hypotheses. -/
theorem h5_stable_of_open4 (H : Game v) (h5 : H5 v) (O1 : OpenLH' v) (O2 : OpenHH' v)
    (R1 : OpenR1 v) (R2 : OpenR2 v) (Kh Kc : Fin 5 → Set (Fin 5 → ℝ))
    (C : ∀ h, IsCut v h (Kh h) (Kc h)) : VNM.IsStable v (VNM.core v ∪ ⋃ h, Kc h) :=
  stable_of_open H h5 O1 O2 R1 R2 Kh Kc C (cutsHarmless H h5 Kh Kc C)

#print axioms cutsHarmless
#print axioms h5_external_stable
#print axioms h5_stable_of_open4

end VNM.Tops
