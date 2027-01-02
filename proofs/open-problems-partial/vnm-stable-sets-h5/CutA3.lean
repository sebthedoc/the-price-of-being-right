import CutA2

/-!
**`CutsHarmless`** for every cut family of the type list, and the stability theorem with the four
internal statements as its only named hypotheses.
-/

set_option maxHeartbeats 8000000

namespace VNM.Tops

variable {v : Finset (Fin 5) → ℝ}

namespace FL

theorem cut_fp (H : Game v) {h a b c d : Fin 5} (T : FourT v h a b c d) {i j : Fin 5}
    (C : CutP v h i j) : (i = a ∧ j = d) ∨ (i = b ∧ j = c) := by
  obtain ⟨u, w, n, bu, bw, J⟩ := C
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨hi, hu, hw, hj⟩, ⟨iu, iw, ij⟩, ⟨uw, uj⟩, wj⟩ := n0
  have nt := T.nodup
  have nt0 := nt
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at nt0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := nt0
  have bad : ∀ x y : Fin 5, [h, x, y].Nodup → 0 < Ex v h {h, x, y} →
      (x = a ∧ (y = b ∨ y = c)) ∨ (x = b ∧ (y = a ∨ y = d)) ∨ (x = c ∧ (y = a ∨ y = d)) ∨
        (x = d ∧ (y = b ∨ y = c)) := by
    intro x y m q
    have m0 := m
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true] at m0
    obtain ⟨⟨hx, hy⟩, xy⟩ := m0
    have xm : x ∈ ({h, x, y} : Finset (Fin 5)) := by simp
    have ym : y ∈ ({h, x, y} : Finset (Fin 5)) := by simp
    rcases T.only _ (tri_mem h x y m) q with o | o | o | o <;> rw [o] at xm ym <;>
      simp only [Finset.mem_insert, Finset.mem_singleton, Ne.symm hx, Ne.symm hy, false_or]
        at xm ym <;>
      rcases xm with r | r <;> rcases ym with s | s
    all_goals first
      | exact absurd (r.trans s.symm) xy
      | exact Or.inl ⟨r, Or.inl s⟩
      | exact Or.inl ⟨r, Or.inr s⟩
      | exact Or.inr (Or.inl ⟨r, Or.inl s⟩)
      | exact Or.inr (Or.inl ⟨r, Or.inr s⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨r, Or.inl s⟩))
      | exact Or.inr (Or.inr (Or.inl ⟨r, Or.inr s⟩))
      | exact Or.inr (Or.inr (Or.inr ⟨r, Or.inl s⟩))
      | exact Or.inr (Or.inr (Or.inr ⟨r, Or.inr s⟩))
  have p1 := bad i u (by simp [hi, hu, iu]) bu
  have p2 := bad i w (by simp [hi, hw, iw]) bw
  have m : j ∈ ({h, a, b, c, d} : Finset (Fin 5)) := univ5 nt ▸ Finset.mem_univ j
  simp only [Finset.mem_insert, Finset.mem_singleton, Ne.symm hj, false_or] at m
  have pick : ∀ p q : Fin 5, (u = p ∨ u = q) → (w = p ∨ w = q) → (u = p ∧ w = q) ∨
      (u = q ∧ w = p) := by
    rintro p q (r | r) (s | s)
    · exact absurd (r.trans s.symm) uw
    · exact Or.inl ⟨r, s⟩
    · exact Or.inr ⟨r, s⟩
    · exact absurd (r.trans s.symm) uw
  have other : ∀ o p q : Fin 5, i = o → (j = a ∨ j = b ∨ j = c ∨ j = d) →
      (u = p ∨ u = q) → (w = p ∨ w = q) → j ≠ o ∧ j ≠ p ∧ j ≠ q := by
    intro o p q io _ pu pw
    refine ⟨fun e => ij (io.trans e.symm), fun e => ?_, fun e => ?_⟩
    · rcases pick p q pu pw with ⟨r, -⟩ | ⟨-, s⟩
      exacts [uj (r.trans e.symm), wj (s.trans e.symm)]
    · rcases pick p q pu pw with ⟨-, s⟩ | ⟨r, -⟩
      exacts [wj (s.trans e.symm), uj (r.trans e.symm)]
  have cases4 : (i = a ∧ (u = b ∨ u = c) ∧ (w = b ∨ w = c)) ∨
      (i = b ∧ (u = a ∨ u = d) ∧ (w = a ∨ w = d)) ∨
      (i = c ∧ (u = a ∨ u = d) ∧ (w = a ∨ w = d)) ∨
      (i = d ∧ (u = b ∨ u = c) ∧ (w = b ∨ w = c)) := by
    rcases p1 with ⟨r, s⟩ | ⟨r, s⟩ | ⟨r, s⟩ | ⟨r, s⟩ <;>
      rcases p2 with ⟨r', s'⟩ | ⟨r', s'⟩ | ⟨r', s'⟩ | ⟨r', s'⟩
    all_goals first
      | exact Or.inl ⟨r, s, s'⟩
      | exact Or.inr (Or.inl ⟨r, s, s'⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨r, s, s'⟩))
      | exact Or.inr (Or.inr (Or.inr ⟨r, s, s'⟩))
      | exact absurd (r.symm.trans r') ab
      | exact absurd (r'.symm.trans r) ab
      | exact absurd (r.symm.trans r') ac
      | exact absurd (r'.symm.trans r) ac
      | exact absurd (r.symm.trans r') ad
      | exact absurd (r'.symm.trans r) ad
      | exact absurd (r.symm.trans r') bc
      | exact absurd (r'.symm.trans r) bc
      | exact absurd (r.symm.trans r') bd
      | exact absurd (r'.symm.trans r) bd
      | exact absurd (r.symm.trans r') cd
      | exact absurd (r'.symm.trans r) cd
  have two : ∀ x y : Fin 5, x ≠ y → 7/25 ≤ v {x, y} ∧ v {x, y} ≤ 7/20 :=
    fun x y n' => H.two _ (Finset.card_pair n')
  have nab : [h, a, b].Nodup := by simp [ha, hb, ab]
  have nac : [h, a, c].Nodup := by simp [ha, hc, ac]
  have nbd : [h, b, d].Nodup := by simp [hb, hd, bd]
  have ncd : [h, c, d].Nodup := by simp [hc, hd, cd]
  have Eab : Ex v h {h, a, b} = v {h, a, b} - v {h, a} - v {h, b} + lv v h := by
    unfold Ex; rw [X_triple h a b nab]
  have Eac : Ex v h {h, a, c} = v {h, a, c} - v {h, a} - v {h, c} + lv v h := by
    unfold Ex; rw [X_triple h a c nac]
  have Ebd : Ex v h {h, b, d} = v {h, b, d} - v {h, b} - v {h, d} + lv v h := by
    unfold Ex; rw [X_triple h b d nbd]
  have Ecd : Ex v h {h, c, d} = v {h, c, d} - v {h, c} - v {h, d} + lv v h := by
    unfold Ex; rw [X_triple h c d ncd]
  have le1 := T.le1
  have le2 := T.le2
  have lecd := T.lecd
  have t1 := (H.three {h, a, b} (Finset.card_eq_three.mpr ⟨h, a, b, ha, hb, ab, rfl⟩)).2
  have t2 := (H.three {h, c, d} (Finset.card_eq_three.mpr ⟨h, c, d, hc, hd, cd, rfl⟩)).2
  have sw : ∀ p q : Fin 5, ({h, p, q} : Finset (Fin 5)) = {h, q, p} := fun p q => by
    rw [Finset.pair_comm]
  rcases cases4 with ⟨r, pu, pw⟩ | ⟨r, pu, pw⟩ | ⟨r, pu, pw⟩ | ⟨r, pu, pw⟩
  · obtain ⟨n1, n2, n3⟩ := other a b c r m pu pw
    refine Or.inl ⟨r, ?_⟩
    rcases m with q | q | q | q
    exacts [absurd q n1, absurd q n2, absurd q n3, q]
  · obtain ⟨n1, n2, n3⟩ := other b a d r m pu pw
    refine Or.inr ⟨r, ?_⟩
    rcases m with q | q | q | q
    exacts [absurd q n2, absurd q n1, q, absurd q n3]
  · obtain ⟨n1, n2, n3⟩ := other c a d r m pu pw
    have jb : j = b := by
      rcases m with q | q | q | q
      exacts [absurd q n2, q, absurd q n1, absurd q n3]
    exfalso
    rcases pick a d pu pw with ⟨s, t⟩ | ⟨s, t⟩ <;> rw [r, s, t, jb] at J <;>
      (try rw [sw c a] at J) <;>
      linarith [two h a ha, two h b hb, two h c hc, two h d hd, two c b (Ne.symm bc)]
  · obtain ⟨n1, n2, n3⟩ := other d b c r m pu pw
    have ja : j = a := by
      rcases m with q | q | q | q
      exacts [q, absurd q n2, absurd q n3, absurd q n1]
    exfalso
    rcases pick b c pu pw with ⟨s, t⟩ | ⟨s, t⟩ <;> rw [r, s, t, ja] at J <;>
      (try rw [sw d b] at J) <;> (try rw [sw d c] at J) <;>
      linarith [two h a ha, two h b hb, two h c hc, two h d hd, two d a (Ne.symm ad)]
theorem four_tb (H : Game v) {h a b c d : Fin 5} (T : FourT v h a b c d)
    (h1 : Arm v h (lv v h))
    (h5a : Pn v h a ≤ v {h, a}) (h5b : Pn v h b ≤ v {h, b}) (h5c : Pn v h c ≤ v {h, c})
   
    : (∀ x, TB v h a b c d x → x ∈ P3.U v h a b c d ∩ Cut v h) ∧
      (∀ x, TB v h b a d c x → x ∈ P3.U v h a b c d ∩ Cut v h) := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have Z := zdata H T h5a h5b h5c
  have D := Z.D
  have H' := cut_game H T
  have T' := cut_bad H T
  have lv' := cut_lv H T
  have imp' := cut_imp (v := v) T
  have lev' : ∀ t, Lev v h t → Lev (cut v h c d) h t := fun t l =>
    (lev_lv (v := cut v h c d) h).mono (lv'.symm ▸ lv_le h _ l)
  have N := zn H n
  have Eab := N.Eab
  have Eac := N.Eac
  have Ebd := N.Ebd
  have Ecd := N.Ecd
  have Ead := N.Ead
  have Ebc := N.Ebc
  have f := N.f
  have le1 := T.le1
  have le2 := T.le2
  have lecd := T.lecd
  have bac := T.bac
  have bbd := T.bbd
  have bcd := T.bcd
  have sg := T.sig
  have hba : ({h, b, a} : Finset (Fin 5)) = {h, a, b} := by rw [Finset.pair_comm]
  have kap : 2 * lv v h + v {a, d} ≤ v {h, a} + v {h, d} ∧
      2 * lv v h + v {b, c} ≤ v {h, b} + v {h, c} := by
    obtain ⟨x, y⟩ := P3.ljP H' T'
    rw [lv', cut_pair n ad, cut_pair n ha, cut_pair n hd] at x
    rw [lv', cut_pair n bc, cut_pair n hb, cut_pair n hc] at y
    exact ⟨x, y⟩
  obtain ⟨ka, kb⟩ := kap
  have La : Lc v h a b c d = lv v h + Ex v h {h, a, c} := by unfold Lc; linarith
  have Lb : Lc v h b a d c = lv v h + Ex v h {h, b, d} := by unfold Lc; rw [hba]; linarith
  have na : [h, a, b, c, d].Nodup := n
  have nb : [h, b, a, d, c].Nodup := by
    simp [hb, ha, hd, hc, Ne.symm ab, bd, bc, ad, ac, Ne.symm cd]
  have mkF : ∀ k al be : ℝ, 0 ≤ k → k ≤ Ex v h {h, a, c} → 0 ≤ al → 0 ≤ be →
      al + be ≤ Ex v h {h, a, b} + k →
      al + be + max 0 (be - (Ex v h {h, a, b} - Ex v h {h, a, c})) +
        max 0 (al - (Ex v h {h, a, b} - Ex v h {h, b, d})) = Ex v h {h, a, b} + 3 * k →
      ∃ x ∈ P3.U v h a b c d, x h = lv v h + k ∧ x a = v {h, a} - (lv v h + k) + al ∧
        x b = v {h, b} - (lv v h + k) + be ∧
        x c = v {h, c} - (lv v h + k) + max 0 (be - (Ex v h {h, a, b} - Ex v h {h, a, c})) ∧
        x d = v {h, d} - (lv v h + k) + max 0 (al - (Ex v h {h, a, b} - Ex v h {h, b, d})) := by
    intro k al be k0 ke al0 be0 top tot
    obtain ⟨e1, e2, e3⟩ := cut_exs H T
    have R := P3.mkU H' T' k al be _ _ k0 (e2.symm ▸ ke) al0 be0 (e1.symm ▸ top) rfl rfl
      (by rw [e1, e2, e3]; exact tot)
    rw [cut_U H T, e1, e2, e3, lv', cut_pair n ha, cut_pair n hb, cut_pair n hc,
      cut_pair n hd] at R
    exact R
  -- [J.3]: the two-bad points of both couples satisfy all cuts
  have tbA : ∀ x, TB v h a b c d x → x ∈ P3.U v h a b c d ∩ Cut v h := by
    intro x t
    have tot : x h + x a + x b + x c + x d = 1 := (sum5 x n).symm.trans (t.imp.1.trans H.univ)
    have k0 := t.k0
    have al0 := t.al0
    have mu0 := t.mu0
    have pw := t.pw
    have qw := t.qw
    have bce := t.bc
    rw [La] at mu0
    have t' : TB (cut v h c d) h a b c d x := by
      have m1 : a ∈ ({h, a, b} : Finset (Fin 5)) := by simp
      have m2 : a ∈ ({h, a, c} : Finset (Fin 5)) := by simp
      have c1 : cut v h c d {h, a, b} = v {h, a, b} := cut_tri n (Ne.symm ha) ac ad m1
      have c2 : cut v h c d {h, a, c} = v {h, a, c} := cut_tri n (Ne.symm ha) ac ad m2
      have cu : cut v h c d Finset.univ = v Finset.univ := cut_card n (by simp)
      have L' : Lc (cut v h c d) h a b c d = Lc v h a b c d := by
        unfold Lc; rw [c1, c2, cut_pair n hd, cut_pair n ha]
      refine ⟨imp'.symm ▸ t.imp, by rw [lv']; exact t.k0, by rw [cut_pair n ha]; exact t.al0,
        by rw [L', cut_pair n ha]; exact t.mu0, by rw [cut_pair n hd]; exact t.pw,
        by rw [cut_pair n ad]; exact t.qw, by rw [c1, c2]; exact t.bc⟩
    have m := (P3.tbPa H' T' t').1
    rw [cut_U H T] at m
    refine ⟨m, cutF H T (fun _ => qw) ?_⟩
    linarith
  have tbB : ∀ x, TB v h b a d c x → x ∈ P3.U v h a b c d ∩ Cut v h := by
    intro x t
    have tot : x h + x a + x b + x c + x d = 1 := (sum5 x n).symm.trans (t.imp.1.trans H.univ)
    have k0 := t.k0
    have al0 := t.al0
    have mu0 := t.mu0
    have pw := t.pw
    have qw := t.qw
    have bce := t.bc
    rw [Lb] at mu0
    have t' : TB (cut v h c d) h b a d c x := by
      have m1 : b ∈ ({h, b, a} : Finset (Fin 5)) := by simp
      have m2 : b ∈ ({h, b, d} : Finset (Fin 5)) := by simp
      have c1 : cut v h c d {h, b, a} = v {h, b, a} := cut_tri n (Ne.symm hb) bc bd m1
      have c2 : cut v h c d {h, b, d} = v {h, b, d} := cut_tri n (Ne.symm hb) bc bd m2
      have L' : Lc (cut v h c d) h b a d c = Lc v h b a d c := by
        unfold Lc; rw [c1, c2, cut_pair n hc, cut_pair n hb]
      refine ⟨imp'.symm ▸ t.imp, by rw [lv']; exact t.k0, by rw [cut_pair n hb]; exact t.al0,
        by rw [L', cut_pair n hb]; exact t.mu0, by rw [cut_pair n hc]; exact t.pw,
        by rw [cut_pair n bc]; exact t.qw, by rw [c1, c2]; exact t.bc⟩
    have m := (P3.tbPb H' T' t').1
    rw [cut_U H T] at m
    refine ⟨m, cutF H T (fun _ => ?_) qw⟩
    linarith
  exact ⟨tbA, tbB⟩
end FL

namespace FG

theorem cut_fg (H : Game v) {h a b c d : Fin 5} (T : FourG v h a b c d) {i j : Fin 5}
    (C : CutP v h i j) : (i = a ∧ j = d) ∨ (i = b ∧ j = c) := by
  obtain ⟨u, w, n, bu, bw, J⟩ := C
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨hi, hu, hw, hj⟩, ⟨iu, iw, ij⟩, ⟨uw, uj⟩, wj⟩ := n0
  have nt := T.nodup
  have nt0 := nt
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at nt0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := nt0
  have bad : ∀ x y : Fin 5, [h, x, y].Nodup → 0 < Ex v h {h, x, y} →
      (x = a ∧ (y = b ∨ y = c)) ∨ (x = b ∧ (y = a ∨ y = d)) ∨ (x = c ∧ (y = a ∨ y = d)) ∨
        (x = d ∧ (y = b ∨ y = c)) := by
    intro x y m q
    have m0 := m
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true] at m0
    obtain ⟨⟨hx, hy⟩, xy⟩ := m0
    have xm : x ∈ ({h, x, y} : Finset (Fin 5)) := by simp
    have ym : y ∈ ({h, x, y} : Finset (Fin 5)) := by simp
    rcases T.only _ (tri_mem h x y m) q with o | o | o | o <;> rw [o] at xm ym <;>
      simp only [Finset.mem_insert, Finset.mem_singleton, Ne.symm hx, Ne.symm hy, false_or]
        at xm ym <;>
      rcases xm with r | r <;> rcases ym with s | s
    all_goals first
      | exact absurd (r.trans s.symm) xy
      | exact Or.inl ⟨r, Or.inl s⟩
      | exact Or.inl ⟨r, Or.inr s⟩
      | exact Or.inr (Or.inl ⟨r, Or.inl s⟩)
      | exact Or.inr (Or.inl ⟨r, Or.inr s⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨r, Or.inl s⟩))
      | exact Or.inr (Or.inr (Or.inl ⟨r, Or.inr s⟩))
      | exact Or.inr (Or.inr (Or.inr ⟨r, Or.inl s⟩))
      | exact Or.inr (Or.inr (Or.inr ⟨r, Or.inr s⟩))
  have p1 := bad i u (by simp [hi, hu, iu]) bu
  have p2 := bad i w (by simp [hi, hw, iw]) bw
  have m : j ∈ ({h, a, b, c, d} : Finset (Fin 5)) := univ5 nt ▸ Finset.mem_univ j
  simp only [Finset.mem_insert, Finset.mem_singleton, Ne.symm hj, false_or] at m
  have pick : ∀ p q : Fin 5, (u = p ∨ u = q) → (w = p ∨ w = q) → (u = p ∧ w = q) ∨
      (u = q ∧ w = p) := by
    rintro p q (r | r) (s | s)
    · exact absurd (r.trans s.symm) uw
    · exact Or.inl ⟨r, s⟩
    · exact Or.inr ⟨r, s⟩
    · exact absurd (r.trans s.symm) uw
  have other : ∀ o p q : Fin 5, i = o → (j = a ∨ j = b ∨ j = c ∨ j = d) →
      (u = p ∨ u = q) → (w = p ∨ w = q) → j ≠ o ∧ j ≠ p ∧ j ≠ q := by
    intro o p q io _ pu pw
    refine ⟨fun e => ij (io.trans e.symm), fun e => ?_, fun e => ?_⟩
    · rcases pick p q pu pw with ⟨r, -⟩ | ⟨-, s⟩
      exacts [uj (r.trans e.symm), wj (s.trans e.symm)]
    · rcases pick p q pu pw with ⟨-, s⟩ | ⟨r, -⟩
      exacts [wj (s.trans e.symm), uj (r.trans e.symm)]
  have cases4 : (i = a ∧ (u = b ∨ u = c) ∧ (w = b ∨ w = c)) ∨
      (i = b ∧ (u = a ∨ u = d) ∧ (w = a ∨ w = d)) ∨
      (i = c ∧ (u = a ∨ u = d) ∧ (w = a ∨ w = d)) ∨
      (i = d ∧ (u = b ∨ u = c) ∧ (w = b ∨ w = c)) := by
    rcases p1 with ⟨r, s⟩ | ⟨r, s⟩ | ⟨r, s⟩ | ⟨r, s⟩ <;>
      rcases p2 with ⟨r', s'⟩ | ⟨r', s'⟩ | ⟨r', s'⟩ | ⟨r', s'⟩
    all_goals first
      | exact Or.inl ⟨r, s, s'⟩
      | exact Or.inr (Or.inl ⟨r, s, s'⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨r, s, s'⟩))
      | exact Or.inr (Or.inr (Or.inr ⟨r, s, s'⟩))
      | exact absurd (r.symm.trans r') ab
      | exact absurd (r'.symm.trans r) ab
      | exact absurd (r.symm.trans r') ac
      | exact absurd (r'.symm.trans r) ac
      | exact absurd (r.symm.trans r') ad
      | exact absurd (r'.symm.trans r) ad
      | exact absurd (r.symm.trans r') bc
      | exact absurd (r'.symm.trans r) bc
      | exact absurd (r.symm.trans r') bd
      | exact absurd (r'.symm.trans r) bd
      | exact absurd (r.symm.trans r') cd
      | exact absurd (r'.symm.trans r) cd
  have two : ∀ x y : Fin 5, x ≠ y → 7/25 ≤ v {x, y} ∧ v {x, y} ≤ 7/20 :=
    fun x y n' => H.two _ (Finset.card_pair n')
  have nab : [h, a, b].Nodup := by simp [ha, hb, ab]
  have nac : [h, a, c].Nodup := by simp [ha, hc, ac]
  have nbd : [h, b, d].Nodup := by simp [hb, hd, bd]
  have ncd : [h, c, d].Nodup := by simp [hc, hd, cd]
  have Eab : Ex v h {h, a, b} = v {h, a, b} - v {h, a} - v {h, b} + lv v h := by
    unfold Ex; rw [X_triple h a b nab]
  have Eac : Ex v h {h, a, c} = v {h, a, c} - v {h, a} - v {h, c} + lv v h := by
    unfold Ex; rw [X_triple h a c nac]
  have Ebd : Ex v h {h, b, d} = v {h, b, d} - v {h, b} - v {h, d} + lv v h := by
    unfold Ex; rw [X_triple h b d nbd]
  have Ecd : Ex v h {h, c, d} = v {h, c, d} - v {h, c} - v {h, d} + lv v h := by
    unfold Ex; rw [X_triple h c d ncd]
  have le1 := T.le1
  have le2 := T.le2
  have lecd := T.lecd
  have t1 := (H.three {h, a, b} (Finset.card_eq_three.mpr ⟨h, a, b, ha, hb, ab, rfl⟩)).2
  have t2 := (H.three {h, c, d} (Finset.card_eq_three.mpr ⟨h, c, d, hc, hd, cd, rfl⟩)).2
  have sw : ∀ p q : Fin 5, ({h, p, q} : Finset (Fin 5)) = {h, q, p} := fun p q => by
    rw [Finset.pair_comm]
  rcases cases4 with ⟨r, pu, pw⟩ | ⟨r, pu, pw⟩ | ⟨r, pu, pw⟩ | ⟨r, pu, pw⟩
  · obtain ⟨n1, n2, n3⟩ := other a b c r m pu pw
    refine Or.inl ⟨r, ?_⟩
    rcases m with q | q | q | q
    exacts [absurd q n1, absurd q n2, absurd q n3, q]
  · obtain ⟨n1, n2, n3⟩ := other b a d r m pu pw
    refine Or.inr ⟨r, ?_⟩
    rcases m with q | q | q | q
    exacts [absurd q n2, absurd q n1, q, absurd q n3]
  · obtain ⟨n1, n2, n3⟩ := other c a d r m pu pw
    have jb : j = b := by
      rcases m with q | q | q | q
      exacts [absurd q n2, q, absurd q n1, absurd q n3]
    exfalso
    rcases pick a d pu pw with ⟨s, t⟩ | ⟨s, t⟩ <;> rw [r, s, t, jb] at J <;>
      (try rw [sw c a] at J) <;>
      linarith [two h a ha, two h b hb, two h c hc, two h d hd, two c b (Ne.symm bc)]
  · obtain ⟨n1, n2, n3⟩ := other d b c r m pu pw
    have ja : j = a := by
      rcases m with q | q | q | q
      exacts [q, absurd q n2, absurd q n3, absurd q n1]
    exfalso
    rcases pick b c pu pw with ⟨s, t⟩ | ⟨s, t⟩ <;> rw [r, s, t, ja] at J <;>
      (try rw [sw d b] at J) <;> (try rw [sw d c] at J) <;>
      linarith [two h a ha, two h b hb, two h c hc, two h d hd, two d a (Ne.symm ad)]
end FG

namespace TL

theorem tail_tb (H : Game v) {h a b c d : Fin 5} (T : TailT v h a b c d)
    (h1 : Arm v h (lv v h))
    (h5a : Pn v h a ≤ v {h, a}) (h5b : Pn v h b ≤ v {h, b}) (h5c : Pn v h c ≤ v {h, c})
    (K : Set (Fin 5 → ℝ)) (s1 : W3.W v h a b c d ∩ Cut v h ⊆ K)
    (s2 : N3.Low v h a b c d ⊆ K) (s3 : ZK v h a b c d ⊆ K)
    : ∀ i j l : Fin 3, i ≠ j → i ≠ l → j ≠ l → ∀ x,
      TB v h (W3.P a b c i) (W3.P a b c j) (W3.P a b c l) d x → x ∈ K := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have Z := zdata H T h5a h5b h5c
  have D := Z.D
  have H' := cut_game H T
  have T' := cut_three H T
  have lv' := cut_lv H T
  have imp' := cut_imp (v := v) T
  have EE' : W3.EE (cut v h c d) h a b c = W3.EE v h a b c := by
    obtain ⟨e1, e2, e3⟩ := cut_exs H T
    unfold W3.EE; rw [e1, e2, e3]
  have EEneg : W3.EE v h a b c < 0 := by
    have E : W3.EE v h a b c = Ex v h {h, a, c} + Ex v h {h, b, c} - Ex v h {h, a, b} := rfl
    have := Z.sc
    have := Z.r0
    linarith
  have lev' : ∀ t, Lev v h t → Lev (cut v h c d) h t := fun t l =>
    (lev_lv (v := cut v h c d) h).mono (lv'.symm ▸ lv_le h _ l)
  obtain ⟨hp, pd, inj, -⟩ := W3.partners n
  have exv : W3.ex (cut v h c d) h a b c = W3.ex v h a b c := by
    obtain ⟨e1, e2, e3⟩ := cut_exs H T
    unfold W3.ex; rw [e1, e2, e3]
  have Dev : W3.De (cut v h c d) h a b = Ex v h {h, a, b} := (cut_exs H T).1
  have pp : ∀ i, cut v h c d {h, W3.P a b c i} = v {h, W3.P a b c i} := fun i =>
    cut_pair n (hp i)
  have C3 : ∀ x, x ∈ Cut (cut v h c d) h → x ∈ Cut v h := by
    intro x m i j C
    have := m i j (cutP_cut H T C)
    rwa [cut_pair n C.ne.2.2] at this
  have nodP : ∀ i j l : Fin 3, i ≠ j → i ≠ l → j ≠ l →
      [h, W3.P a b c i, W3.P a b c j, W3.P a b c l, d].Nodup := fun i j l p q r => by
    have hd' : h ≠ d := hd
    simp [hp i, hp j, hp l, hd', pd, inj.ne p, inj.ne q, inj.ne r]
  -- the couple value of the partner `i`
  have cvLe : ∀ i j l : Fin 3, i ≠ j → i ≠ l → j ≠ l →
      Lc v h (W3.P a b c i) (W3.P a b c j) (W3.P a b c l) d =
        lv v h + (W3.ex v h a b c j + W3.ex v h a b c l - Ex v h {h, a, b}) ∧
      Lc (cut v h c d) h (W3.P a b c i) (W3.P a b c j) (W3.P a b c l) d =
        Lc v h (W3.P a b c i) (W3.P a b c j) (W3.P a b c l) d ∧
      cut v h c d {h, W3.P a b c i, W3.P a b c j} = v {h, W3.P a b c i, W3.P a b c j} ∧
      cut v h c d {h, W3.P a b c i, W3.P a b c l} = v {h, W3.P a b c i, W3.P a b c l} := by
    intro i j1 j2 i1 i2 i12
    have F := W3.facts H' T'
    have nn := nodP i j1 j2 i1 i2 i12
    have nd : [h, W3.P a b c i, W3.P a b c j1].Nodup := by simp [hp i, hp j1, inj.ne i1]
    have nd' : [h, W3.P a b c i, W3.P a b c j2].Nodup := by simp [hp i, hp j2, inj.ne i2]
    have ndd : ∀ t, W3.P a b c t ≠ d := pd
    have c1 : ∀ t, t ≠ i → cut v h c d {h, W3.P a b c i, W3.P a b c t} =
        v {h, W3.P a b c i, W3.P a b c t} := by
      intro t ti
      refine cut_ne (fun e => ?_)
      have di : d ∈ ({h, W3.P a b c i, W3.P a b c t} : Finset (Fin 5)) := by rw [e]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at di
      rcases di with r | r | r
      exacts [hd r.symm, ndd i r.symm, ndd t r.symm]
    have e1 := c1 j1 i1.symm
    have e2 := c1 j2 i2.symm
    have L2 : Lc (cut v h c d) h (W3.P a b c i) (W3.P a b c j1) (W3.P a b c j2) d =
        Lc v h (W3.P a b c i) (W3.P a b c j1) (W3.P a b c j2) d := by
      unfold Lc
      rw [e1, e2, cut_pair n hd, cut_pair n (hp i)]
    refine ⟨?_, L2, e1, e2⟩
    rw [← L2, ← lv', ← exv, ← Dev]
    have Tj := W3.ex_tri (v := cut v h c d) (h := h) (a := a) (b := b) (c := c) (i := j2) (j := i)
      (k := j1) i2.symm i12.symm i1
    have Tl := W3.ex_tri (v := cut v h c d) (h := h) (a := a) (b := b) (c := c) (i := j1) (j := i)
      (k := j2) i1.symm i12 i2
    have Tj' := Tj
    have Tl' := Tl
    unfold Ex at Tj' Tl'
    rw [X_triple _ _ _ nd] at Tj'
    rw [X_triple _ _ _ nd'] at Tl'
    have sv3 : cut v h c d {h, W3.P a b c i} + cut v h c d {h, W3.P a b c j1} +
        cut v h c d {h, W3.P a b c j2} =
        cut v h c d {h, a} + cut v h c d {h, b} + cut v h c d {h, c} :=
      (W3.sum_three (f := fun i => cut v h c d {h, W3.P a b c i}) i1 i2 i12).symm.trans
        (show cut v h c d {h, W3.P a b c 0} + cut v h c d {h, W3.P a b c 1} +
          cut v h c d {h, W3.P a b c 2} =
          cut v h c d {h, a} + cut v h c d {h, b} + cut v h c d {h, c} from rfl)
    have f3 := F.f3
    have dD := F.dD
    have g2 := F.g2
    have dd : W3.De (cut v h c d) h a b = Ex (cut v h c d) h {h, a, b} := rfl
    unfold Lc
    linarith
  -- [J.3]: the two-bad points of the triangle satisfy all cuts
  have tbT : ∀ i j l : Fin 3, i ≠ j → i ≠ l → j ≠ l → ∀ x,
      TB v h (W3.P a b c i) (W3.P a b c j) (W3.P a b c l) d x →
      (x h + x (W3.P a b c i) = v {h, W3.P a b c i} ∨
        W3.EE v h a b c ≤ 3 * (x h - lv v h)) → x ∈ K := by
    intro i j l p q r x t side
    obtain ⟨-, L2, e1, e2⟩ := cvLe i j l p q r
    have t' : TB (cut v h c d) h (W3.P a b c i) (W3.P a b c j) (W3.P a b c l) d x := by
      refine ⟨imp'.symm ▸ t.imp, by rw [lv']; exact t.k0, by rw [pp]; exact t.al0,
        by rw [L2, pp]; exact t.mu0, by rw [cut_pair n hd]; exact t.pw,
        by rw [cut_pair n (pd i)]; exact t.qw, by rw [e1, e2]; exact t.bc⟩
    have m := W3.tbW H' T' p q r t' (by rw [pp, EE', lv']; exact side)
    rw [cut_W H T] at m
    exact s1 ⟨m.1, C3 x m.2⟩
  intro i j l ij il jl x t
  refine tbT i j l ij il jl x t (Or.inr ?_)
  have := t.k0
  linarith
end TL

theorem cut_of_Jc (H : Game v) {q p b c w : Fin 5} (n : [q, p, b, c, w].Nodup)
    (J : 0 < Jc v q p b c w) :
    CutP v q p w ∧ 0 < Ex v q {q, p, b} ∧ 0 < Ex v q {q, p, c} := by
  have key : ∀ q p b c w : Fin 5, [q, p, b, c, w].Nodup →
      [p, q, b, c, w].Nodup ∧ [p, q, c, b, w].Nodup := by decide +kernel
  obtain ⟨n1, n2⟩ := key q p b c w n
  have J1 : 0 < Jc v p q b c w := by rw [Jc_symm]; exact J
  have b1 := partner_bad H n1 J1
  have b2 := partner_bad H n2 (by rw [Jc_swap]; exact J1)
  exact ⟨⟨b, c, n, b1, b2, J⟩, b1, b2⟩

/-- The demand of `p` on `q` from the value of the cut. -/
theorem demandJ {K : Set (Fin 5 → ℝ)} (S : ∀ q, Serves v K q) {p q b c w : Fin 5}
    (n : [p, q, b, c, w].Nodup) (J : 0 < Jc v p q b c w) :
    PaP v p q b c w K ∧ SrvP v p q b c w K := by
  have key : ∀ p q b c w : Fin 5, [p, q, b, c, w].Nodup → [q, p, b, c, w].Nodup := by
    decide +kernel
  exact S q p b c w (key _ _ _ _ _ n) (by rw [Jc_symm]; exact J)

/-- The two other partners may be named in either order. -/
theorem serve_swap {K : Set (Fin 5 → ℝ)} {q p b0 c0 b c w : Fin 5}
    (n0 : [q, p, b0, c0, w].Nodup) (n : [q, p, b, c, w].Nodup)
    (s : PaP v p q b0 c0 w K ∧ SrvP v p q b0 c0 w K) :
    PaP v p q b c w K ∧ SrvP v p q b c w K := by
  rcases other_two n0 n with ⟨r, t⟩ | ⟨r, t⟩
  · rw [r, t]; exact s
  have e : Lc v q p b c w = Lc v q p b0 c0 w := by rw [r, t]; unfold Lc; ring
  unfold PaP SrvP at s ⊢
  rw [e]
  exact s

/-- N and D: the partner `P i` is served through `pqb`, `pqc`. -/
theorem serve_nd (H : Game v) {h a b c d : Fin 5} (T : ThreeBad v h a b c d)
    (K : Set (Fin 5 → ℝ)) (s1 : W3.W v h a b c d ∩ Cut v h ⊆ K) {i j l : Fin 3}
    (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l) (C : CutP v h (W3.P a b c i) d) :
    PaP v (W3.P a b c i) h (W3.P a b c j) (W3.P a b c l) d K ∧
      SrvP v (W3.P a b c i) h (W3.P a b c j) (W3.P a b c l) d K := by
  obtain ⟨hp, pd, inj, hd⟩ := W3.partners T.nodup
  have nod : [h, W3.P a b c i, W3.P a b c j, W3.P a b c l, d].Nodup := by
    simp [hp i, hp j, hp l, hd, pd, inj.ne ij, inj.ne il, inj.ne jl]
  refine ⟨fun y ly yL h2 _ => ?_, fun z hz P2 lz U more zK => ?_⟩
  · obtain ⟨x, t, e1, e2⟩ := tb_pt H nod y ly yL
      (by rw [Finset.pair_comm h (W3.P a b c i)]; linarith)
    refine ⟨x, s1 (W3.tbW H T ij il jl t (Or.inl (by rw [e1, e2]; ring))), e1, ?_⟩
    rw [e2, Finset.pair_comm h (W3.P a b c i)]
  · exact W3.nd_serve H T z hz P2 lz K s1 zK ij il jl C U more.le

theorem nd_partners {h a b c d p x y : Fin 5} (n : [h, a, b, c, d].Nodup) {i : Fin 3}
    (e : p = W3.P a b c i) (m : [h, p, x, y, d].Nodup) :
    ∃ j l : Fin 3, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧ [h, p, W3.P a b c j, W3.P a b c l, d].Nodup := by
  obtain ⟨hp, pd, inj, hd⟩ := W3.partners n
  have others : ∀ i : Fin 3, ∃ j l : Fin 3, i ≠ j ∧ i ≠ l ∧ j ≠ l := by decide
  obtain ⟨j, l, ij, il, jl⟩ := others i
  exact ⟨j, l, ij, il, jl, by
    rw [e]; simp [hp i, hp j, hp l, hd, pd, inj.ne ij, inj.ne il, inj.ne jl]⟩

/-- Every player serves every joint couple it takes part in. -/
theorem serves_all (H : Game v) (h5 : H5 v) (Kh Kc : Fin 5 → Set (Fin 5 → ℝ))
    (C : ∀ h, IsCut v h (Kh h) (Kc h)) (q : Fin 5) :
    Serves v (VNM.core v ∪ ⋃ h, Kc h) q := by
  intro p b c w n J
  obtain ⟨Cq, bb, bc'⟩ := cut_of_Jc H n J
  have kh : ∀ x ∈ Kc q, x ∈ VNM.core v ∪ ⋃ h, Kc h := fun x hx =>
    Or.inr (Set.mem_iUnion.2 ⟨q, hx⟩)
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨qp, qb, qc, qw⟩, ⟨pb, pc, pw⟩, ⟨bc, bw⟩, cw⟩ := n0
  have mb := tri_mem q p b (by simp [qp, qb, pb])
  have mc := tri_mem q p c (by simp [qp, qc, pc])
  have mem : ∀ x y z : Fin 5, ({q, p, x} : Finset (Fin 5)) = {q, y, z} → q ≠ x → p ≠ x →
      (p = y ∨ p = z) ∧ (x = y ∨ x = z) := by
    intro x y z e qx px
    have m1 : p ∈ ({q, p, x} : Finset (Fin 5)) := by simp
    have m2 : x ∈ ({q, p, x} : Finset (Fin 5)) := by simp
    rw [e] at m1 m2
    simp only [Finset.mem_insert, Finset.mem_singleton, Ne.symm qp, Ne.symm qx, false_or] at m1 m2
    exact ⟨m1, m2⟩
  have two : ∀ U : Finset (Fin 5), ({q, p, b} : Finset (Fin 5)) = U →
      ({q, p, c} : Finset (Fin 5)) = U → False := by
    intro U e1 e2
    have m : b ∈ ({q, p, c} : Finset (Fin 5)) := by rw [e2, ← e1]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton, Ne.symm qb, Ne.symm pb, bc,
      false_or] at m
  have cc := C q
  generalize Kh q = A at cc
  generalize hB : Kc q = B at cc
  cases cc with
  | none s hs g => exact absurd bb (not_lt.2 (g _ mb))
  | one a' b' c' d' T => exact (two _ (T.only _ mb bb) (T.only _ mc bc')).elim
  | k a' b' c' d' T =>
    refine False.elim ?_
    have m := T.nodup
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true] at m
    obtain ⟨-, ⟨-, ac, ad⟩, ⟨bc0, bd⟩, -⟩ := m
    have no : (p = a' ∨ p = b') → (p = c' ∨ p = d') → False := by
      rintro (r | r) (s | s)
      exacts [ac (r.symm.trans s), ad (r.symm.trans s), bc0 (r.symm.trans s),
        bd (r.symm.trans s)]
    rcases T.only _ mb bb with e1 | e1 <;> rcases T.only _ mc bc' with e2 | e2
    exacts [two _ e1 e2, no (mem b _ _ e1 qb pb).1 (mem c _ _ e2 qc pc).1,
      no (mem c _ _ e2 qc pc).1 (mem b _ _ e1 qb pb).1, two _ e1 e2]
  | two a' b' c' d' T =>
    obtain ⟨e1, e2⟩ := cut_two T Cq
    have n1 : [q, p, b', c', w].Nodup := by rw [e1, e2]; exact T.nodup
    refine serve_swap n1 n (serve_tb H n1 _ (fun x t => kh x ?_))
    rw [hB]
    rw [e1, e2] at t
    have N := nums H T
    obtain ⟨g2, -⟩ := N
    exact .inl (.inl (.inl (.inl (.inl (tb_mem H T.nodup (by linarith)
      (fun i j C => cut_two T C) t)))))
  | m a' b' c' d' T =>
    obtain ⟨e1, e2⟩ := cut_m H T Cq
    have n1 : [q, p, b', c', w].Nodup := by rw [e1, e2]; exact T.nodup
    refine serve_swap n1 n (serve_tb H n1 _ (fun x t => kh x ?_))
    rw [hB]
    rw [e1, e2] at t
    have g2 := (numsM H T.two).g2
    exact .inl (.inl (.inl (.inl (.inl (tb_mem H T.nodup (by linarith)
      (fun i j C => cut_m H T C) t)))))
  | d a' b' c' d' T hE =>
    obtain ⟨e1, i, e2⟩ := W3.cut_nd T Cq
    rw [e1] at n Cq ⊢
    obtain ⟨j, l, ij, il, jl, n1⟩ := nd_partners T.nodup e2 n
    have s1 : W3.W v q a' b' c' d' ∩ Cut v q ⊆ VNM.core v ∪ ⋃ h, Kc h := fun x hx =>
      kh x (by rw [hB]; exact .inl (.inl hx))
    have s := serve_nd H T _ s1 ij il jl (e2 ▸ Cq)
    rw [← e2] at s
    exact serve_swap n1 n s
  | n a' b' c' d' T hE =>
    obtain ⟨e1, i, e2⟩ := W3.cut_nd T Cq
    rw [e1] at n Cq ⊢
    obtain ⟨j, l, ij, il, jl, n1⟩ := nd_partners T.nodup e2 n
    have s1 : W3.W v q a' b' c' d' ∩ Cut v q ⊆ VNM.core v ∪ ⋃ h, Kc h := fun x hx =>
      kh x (by rw [hB]; exact .inl (.inl hx))
    have s := serve_nd H T _ s1 ij il jl (e2 ▸ Cq)
    rw [← e2] at s
    exact serve_swap n1 n s
  | p a' b' c' d' T =>
    rcases P3.cut_p T Cq with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · have n1 : [q, p, b', c', w].Nodup := by rw [e1, e2]; exact T.nodup
      refine serve_swap n1 n (serve_tb H n1 _ (fun x t => kh x ?_))
      rw [hB]
      rw [e1, e2] at t
      exact .inl (P3.tbPa H T t)
    · have n1 : [q, p, a', d', w].Nodup := by
        have key : ∀ q a b c d : Fin 5, [q, a, b, c, d].Nodup → [q, b, a, d, c].Nodup := by
          decide +kernel
        rw [e1, e2]; exact key _ _ _ _ _ T.nodup
      refine serve_swap n1 n (serve_tb H n1 _ (fun x t => kh x ?_))
      rw [hB]
      rw [e1, e2] at t
      exact .inl (P3.tbPb H T t)
  | g a' b' c' d' T =>
    have s1 : PG.Upp v q a' b' c' d' ∩ Cut v q ⊆ VNM.core v ∪ ⋃ h, Kc h := fun x hx =>
      kh x (by rw [hB]; exact .inl hx)
    have s2 : PG.Low v q a' b' c' d' ⊆ VNM.core v ∪ ⋃ h, Kc h := fun x hx =>
      kh x (by rw [hB]; exact .inr hx)
    rcases PG.cut_p T Cq with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · have n1 : [q, p, b', c', w].Nodup := by rw [e1, e2]; exact T.nodup
      refine serve_swap n1 n (serve_tb H n1 _ (fun x t => s1 ?_))
      rw [e1, e2] at t
      exact PG.tbPa H T t
    · have n1 : [q, p, a', d', w].Nodup := by
        have key : ∀ q a b c d : Fin 5, [q, a, b, c, d].Nodup → [q, b, a, d, c].Nodup := by
          decide +kernel
        rw [e1, e2]; exact key _ _ _ _ _ T.nodup
      have n2 := serve_swap (v := v) (K := VNM.core v ∪ ⋃ h, Kc h) (q := q) (p := p)
        (b0 := a') (c0 := d') (b := b) (c := c) (w := w) n1 n
      have J' : 0 < Jc v q p a' d' w := by
        rcases other_two n1 n with ⟨r, s⟩ | ⟨r, s⟩
        · rwa [r, s] at J
        · rwa [r, s, Jc_swap] at J
      refine n2 ?_
      rw [e1, e2] at J' ⊢
      exact ⟨PG.serve_pab H T _ s1, PG.serve_srb H T _ s1 s2 (fun x hx => Or.inl hx) J'⟩
  | tail a' b' c' d' T =>
    have C' := TL.cutP_cut H T Cq
    obtain ⟨e1, i, e2⟩ := W3.cut_nd (TL.cut_three H T) C'
    rw [e1] at n ⊢
    obtain ⟨j, l, ij, il, jl, n1⟩ := nd_partners T.nodup e2 n
    refine serve_swap n1 n (serve_tb H n1 _ (fun x t => ?_))
    rw [e2] at t
    have ab : [q, a', b'].Nodup ∧ [q, c', d'].Nodup := by
      have key : ∀ q a b c d : Fin 5, [q, a, b, c, d].Nodup →
          [q, a, b].Nodup ∧ [q, c, d].Nodup := by decide +kernel
      exact key _ _ _ _ _ T.nodup
    have h1 : Arm v q (lv v q) := arm_of_four T.nodup (arm_of_bad H ab.1 T.bab)
      (arm_of_bad' H ab.1 T.bab) (arm_of_bad H ab.2 T.bcd) (arm_of_bad' H ab.2 T.bcd)
    have nqa : [q, a', b', c', d'].Nodup := T.nodup
    have m0 := nqa
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true] at m0
    obtain ⟨⟨qa, qb', qc', -⟩, -⟩ := m0
    exact TL.tail_tb H T h1 (h5 q a' qa) (h5 q b' qb') (h5 q c' qc') _
      (fun x hx => kh x (by rw [hB]; exact .inl (.inl hx)))
      (fun x hx => kh x (by rw [hB]; exact .inl (.inr hx)))
      (fun x hx => kh x (by rw [hB]; exact .inr hx)) i j l ij il jl x t
  | four a' b' c' d' T =>
    have nt := T.nodup
    have key : ∀ q a b c d : Fin 5, [q, a, b, c, d].Nodup →
        [q, b, a, d, c].Nodup ∧ [q, a, b].Nodup ∧ [q, c, d].Nodup ∧ q ≠ a ∧ q ≠ b ∧ q ≠ c := by
      decide +kernel
    obtain ⟨nb, ab, cd, qa, qb', qc'⟩ := key _ _ _ _ _ nt
    have h1 : Arm v q (lv v q) := arm_of_four nt (arm_of_bad H ab T.bab)
      (arm_of_bad' H ab T.bab) (arm_of_bad H cd T.bcd) (arm_of_bad' H cd T.bcd)
    have tb := FL.four_tb H T h1 (h5 q a' qa) (h5 q b' qb') (h5 q c' qc')
    have cq := FL.cut_fp H T Cq
    rcases cq with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · have n1 : [q, p, b', c', w].Nodup := by rw [e1, e2]; exact nt
      refine serve_swap n1 n (serve_tb H n1 _ (fun x t => kh x ?_))
      rw [hB]
      rw [e1, e2] at t
      exact .inl (.inl (tb.1 x t))
    · have n1 : [q, p, a', d', w].Nodup := by rw [e1, e2]; exact nb
      refine serve_swap n1 n (serve_tb H n1 _ (fun x t => kh x ?_))
      rw [hB]
      rw [e1, e2] at t
      exact .inl (.inl (tb.2 x t))
  | fourG a' b' c' d' T =>
    have nt := T.nodup
    have key : ∀ q a b c d : Fin 5, [q, a, b, c, d].Nodup →
        [q, b, a, d, c].Nodup ∧ [q, a, b].Nodup ∧ [q, c, d].Nodup ∧ q ≠ a ∧ q ≠ b ∧ q ≠ c := by
      decide +kernel
    obtain ⟨nb, ab, cd, qa, qb', qc'⟩ := key _ _ _ _ _ nt
    have h1 : Arm v q (lv v q) := arm_of_four nt (arm_of_bad H ab T.bab)
      (arm_of_bad' H ab T.bab) (arm_of_bad H cd T.bcd) (arm_of_bad' H cd T.bcd)
    have s1 : FG.Upp4 v q a' b' c' d' ∩ Cut v q ⊆ VNM.core v ∪ ⋃ h, Kc h := fun x hx =>
      kh x (by rw [hB]; exact .inl (.inl hx))
    have s2 : PG.Low v q a' b' c' d' ⊆ VNM.core v ∪ ⋃ h, Kc h := fun x hx =>
      kh x (by rw [hB]; exact .inl (.inr hx))
    have s3 : ZK v q a' b' c' d' ⊆ VNM.core v ∪ ⋃ h, Kc h := fun x hx =>
      kh x (by rw [hB]; exact .inr hx)
    rcases FG.cut_fg H T Cq with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · have n1 : [q, p, b', c', w].Nodup := by rw [e1, e2]; exact nt
      refine serve_swap n1 n (serve_tb H n1 _ (fun x t => s1 ?_))
      rw [e1, e2] at t
      have m := FG.tbPa4 H T t
      exact ⟨m.1, FG.cutF4 H T (fun _ => m.2.1) m.2.2⟩
    · have n1 : [q, p, a', d', w].Nodup := by rw [e1, e2]; exact nb
      have n2 := serve_swap (v := v) (K := VNM.core v ∪ ⋃ h, Kc h) (q := q) (p := p)
        (b0 := a') (c0 := d') (b := b) (c := c) (w := w) n1 n
      have J' : 0 < Jc v q p a' d' w := by
        rcases other_two n1 n with ⟨r, s⟩ | ⟨r, s⟩
        · rwa [r, s] at J
        · rwa [r, s, Jc_swap] at J
      refine n2 ?_
      rw [e1, e2] at J' ⊢
      exact ⟨FG.serve_pab H T _ s1, FG.serve_srb H T _ s1 s2 s3 h1 (h5 q a' qa) (h5 q b' qb')
        (h5 q c' qc') J'⟩

#print axioms serves_all

end VNM.Tops
