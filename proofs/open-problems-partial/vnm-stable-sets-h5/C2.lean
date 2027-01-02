import CH
/-! Theorems 2 and low facts (H5-INTERNAL-BY-HAND-6): no four-set carries a domination between two pieces of `h`,
and Lemma N2. Case splits over the rows of the pieces. -/
namespace VNM.Tops

variable {v : Finset (Fin 5) → ℝ}

set_option maxHeartbeats 20000000
set_option linter.all false
theorem t2_m (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : TypeM v h a b c d) 
    {x : Fin 5 → ℝ} (hx : x ∈ MK v h a b c d) (hl : lv v h ≤ x h) :
    v {h, a} ≤ x h + x a ∧ v {h, b} ≤ x h + x b ∧ v {h, c} ≤ x h + x c ∧ v {h, d} ≤ x h + x d ∧ (Ex v h {h, a, b} ≤ 0 → v {h, a, b} ≤ x h + x a + x b) ∧ (Ex v h {h, a, c} ≤ 0 → v {h, a, c} ≤ x h + x a + x c) ∧ (Ex v h {h, a, d} ≤ 0 → v {h, a, d} ≤ x h + x a + x d) ∧ (Ex v h {h, b, c} ≤ 0 → v {h, b, c} ≤ x h + x b + x c) ∧ (Ex v h {h, b, d} ≤ 0 → v {h, b, d} ≤ x h + x b + x d) ∧ (Ex v h {h, c, d} ≤ 0 → v {h, c, d} ≤ x h + x c + x d) := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have R := reg H n
  obtain ⟨⟨wa1, wa2⟩, ⟨wb1, wb2⟩, ⟨wc1, wc2⟩, ⟨wd1, wd2⟩, ⟨ab1, ab2⟩, ⟨ac1, ac2⟩, ⟨ad1, ad2⟩,
    ⟨bc1, bc2⟩, ⟨bd1, bd2⟩, ⟨cd1, cd2⟩, Eab, Eac, Ead, Ebc, Ebd, Ecd, g1, f3, fg, sab, sac,
    sad, sbc, sbd, scd⟩ := R
  have g2 := lv_worst H T.nodup (lt_of_lt_of_le T.bac T.le) T.max
  have e0 := T.bac
  have le := T.le
  have lecd := T.lecd
  have f4a : v (Finset.univ.erase a) ≤ 18/25 :=
      (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  have f4b : v (Finset.univ.erase b) ≤ 18/25 :=
      (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  have f4c : v (Finset.univ.erase c) ≤ 18/25 :=
      (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  have f4d : v (Finset.univ.erase d) ≤ 18/25 :=
      (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  have nd : [h, a, b, c, d].Nodup ∧ [h, b, a, c, d].Nodup ∧ [h, c, a, b, d].Nodup ∧ [h, d, a, b, c].Nodup :=
    perm4 h a b c d n
  obtain ⟨-, nb, nc, nd⟩ := nd
  have na := n
  have h5a : (v {h, a, b} + v {h, a, c} + v {h, a, d} - 1) / 2 ≤ v {h, a} :=
    by have t := pn5 h5 na; exact t
  have h5b : (v {h, a, b} + v {h, b, c} + v {h, b, d} - 1) / 2 ≤ v {h, b} :=
    by have t := pn5 h5 nb; rw [Finset.pair_comm b a] at t; exact t
  have h5c : (v {h, a, c} + v {h, b, c} + v {h, c, d} - 1) / 2 ≤ v {h, c} :=
    by have t := pn5 h5 nc; rw [Finset.pair_comm c a, Finset.pair_comm c b] at t; exact t
  have h5d : (v {h, a, d} + v {h, b, d} + v {h, c, d} - 1) / 2 ≤ v {h, d} :=
    by have t := pn5 h5 nd; rw [Finset.pair_comm d a, Finset.pair_comm d b, Finset.pair_comm d c] at t; exact t
  all_goals
    rcases hx with ((((hx | hx) | hx) | hx) | hx) | hx
    · obtain ⟨xiX, kX, alX, p1X, p2X, p3X, p4X, p5X, p6X, p7X, p8X, p9X⟩ := hx
      have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
      all_goals (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try intro _) <;> linarith)
    · obtain ⟨xiX, p1X, p2X, p3X, p4X, p5X, p6X, p7X⟩ := hx
      have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
      have x0X := xiX.2 h
      rw [H.single] at x0X
      try unfold k1 lam at *
      all_goals (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try intro _) <;> linarith)
    · obtain ⟨xiX, p1X, p2X, p3X, p4X, p5X, p6X⟩ := hx
      have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
      try unfold k1 lam at *
      all_goals (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try intro _) <;> linarith)
    · obtain ⟨xiX, p1X, p2X, p3X, p4X, p5X, p6X⟩ := hx
      have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
      try unfold ks k1 lam at *
      all_goals (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try intro _) <;> linarith)
    · obtain ⟨xiX, p1X, p2X, p3X, p4X, p5X⟩ := hx
      have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
      try unfold ks k1 lam at *
      all_goals (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try intro _) <;> linarith)
    · obtain ⟨xiX, p1X, p2X, p3X, p4X, p5X, p6X, p7X, p8X, p9X, p10X, p11X⟩ := hx
      have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
      all_goals (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try intro _) <;> linarith)

theorem lw_m (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : TypeM v h a b c d) 
    {x : Fin 5 → ℝ} (hx : x ∈ PS v h a b c d ∪ PZ v h a b c d ∪ PM v h a b c d ∪ PL v h a b c d) (hl : x h ≤ lv v h) :
    v {h, a} - lv v h ≤ x a ∧ v {h, b} - lv v h ≤ x b ∧ v {h, c} - lv v h ≤ x c ∧ v {h, d} - lv v h ≤ x d := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have R := reg H n
  obtain ⟨⟨wa1, wa2⟩, ⟨wb1, wb2⟩, ⟨wc1, wc2⟩, ⟨wd1, wd2⟩, ⟨ab1, ab2⟩, ⟨ac1, ac2⟩, ⟨ad1, ad2⟩,
    ⟨bc1, bc2⟩, ⟨bd1, bd2⟩, ⟨cd1, cd2⟩, Eab, Eac, Ead, Ebc, Ebd, Ecd, g1, f3, fg, sab, sac,
    sad, sbc, sbd, scd⟩ := R
  have g2 := lv_worst H T.nodup (lt_of_lt_of_le T.bac T.le) T.max
  have e0 := T.bac
  have le := T.le
  have lecd := T.lecd
  have f4a : v (Finset.univ.erase a) ≤ 18/25 :=
      (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  have f4b : v (Finset.univ.erase b) ≤ 18/25 :=
      (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  have f4c : v (Finset.univ.erase c) ≤ 18/25 :=
      (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  have f4d : v (Finset.univ.erase d) ≤ 18/25 :=
      (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  have nd : [h, a, b, c, d].Nodup ∧ [h, b, a, c, d].Nodup ∧ [h, c, a, b, d].Nodup ∧ [h, d, a, b, c].Nodup :=
    perm4 h a b c d n
  obtain ⟨-, nb, nc, nd⟩ := nd
  have na := n
  have h5a : (v {h, a, b} + v {h, a, c} + v {h, a, d} - 1) / 2 ≤ v {h, a} :=
    by have t := pn5 h5 na; exact t
  have h5b : (v {h, a, b} + v {h, b, c} + v {h, b, d} - 1) / 2 ≤ v {h, b} :=
    by have t := pn5 h5 nb; rw [Finset.pair_comm b a] at t; exact t
  have h5c : (v {h, a, c} + v {h, b, c} + v {h, c, d} - 1) / 2 ≤ v {h, c} :=
    by have t := pn5 h5 nc; rw [Finset.pair_comm c a, Finset.pair_comm c b] at t; exact t
  have h5d : (v {h, a, d} + v {h, b, d} + v {h, c, d} - 1) / 2 ≤ v {h, d} :=
    by have t := pn5 h5 nd; rw [Finset.pair_comm d a, Finset.pair_comm d b, Finset.pair_comm d c] at t; exact t
  all_goals
    rcases hx with ((hx | hx) | hx) | hx
    · obtain ⟨xiX, p1X, p2X, p3X, p4X, p5X, p6X, p7X⟩ := hx
      have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
      have x0X := xiX.2 h
      rw [H.single] at x0X
      try unfold k1 lam at *
      all_goals (refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith)
    · obtain ⟨xiX, p1X, p2X, p3X, p4X, p5X, p6X⟩ := hx
      have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
      try unfold k1 lam at *
      all_goals (refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith)
    · obtain ⟨xiX, p1X, p2X, p3X, p4X, p5X, p6X⟩ := hx
      have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
      try unfold ks k1 lam at *
      all_goals (refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith)
    · obtain ⟨xiX, p1X, p2X, p3X, p4X, p5X⟩ := hx
      have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
      try unfold ks k1 lam at *
      all_goals (refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith)

theorem t2_dd (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : ThreeBad v h a b c d) (hE : 0 ≤ W3.EE v h a b c) 
    {x : Fin 5 → ℝ} (hx : x ∈ W3.W v h a b c d ∪ D3.Low v h a b c d ∪ Zs v h) (hl : lv v h ≤ x h) :
    v {h, a} ≤ x h + x a ∧ v {h, b} ≤ x h + x b ∧ v {h, c} ≤ x h + x c ∧ v {h, d} ≤ x h + x d ∧ (Ex v h {h, a, b} ≤ 0 → v {h, a, b} ≤ x h + x a + x b) ∧ (Ex v h {h, a, c} ≤ 0 → v {h, a, c} ≤ x h + x a + x c) ∧ (Ex v h {h, a, d} ≤ 0 → v {h, a, d} ≤ x h + x a + x d) ∧ (Ex v h {h, b, c} ≤ 0 → v {h, b, c} ≤ x h + x b + x c) ∧ (Ex v h {h, b, d} ≤ 0 → v {h, b, d} ≤ x h + x b + x d) ∧ (Ex v h {h, c, d} ≤ 0 → v {h, c, d} ≤ x h + x c + x d) := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have R := reg H n
  obtain ⟨⟨wa1, wa2⟩, ⟨wb1, wb2⟩, ⟨wc1, wc2⟩, ⟨wd1, wd2⟩, ⟨ab1, ab2⟩, ⟨ac1, ac2⟩, ⟨ad1, ad2⟩,
    ⟨bc1, bc2⟩, ⟨bd1, bd2⟩, ⟨cd1, cd2⟩, Eab, Eac, Ead, Ebc, Ebd, Ecd, g1, f3, fg, sab, sac,
    sad, sbc, sbd, scd⟩ := R
  have g2 := lv_worst H T.nodup T.bab (mx_of v h a b T.bab fun U hU q => by
    rcases T.only U hU q with rfl | rfl | rfl
    exacts [le_rfl, T.le1, T.le2.trans T.le1])
  have e0 := T.bbc
  have le1 := T.le1
  have le2 := T.le2
  have f4a : v (Finset.univ.erase a) ≤ 18/25 :=
      (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  have f4b : v (Finset.univ.erase b) ≤ 18/25 :=
      (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  have f4c : v (Finset.univ.erase c) ≤ 18/25 :=
      (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  have f4d : v (Finset.univ.erase d) ≤ 18/25 :=
      (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  have nd : [h, a, b, c, d].Nodup ∧ [h, b, a, c, d].Nodup ∧ [h, c, a, b, d].Nodup ∧ [h, d, a, b, c].Nodup :=
    perm4 h a b c d n
  obtain ⟨-, nb, nc, nd⟩ := nd
  have na := n
  have h5a : (v {h, a, b} + v {h, a, c} + v {h, a, d} - 1) / 2 ≤ v {h, a} :=
    by have t := pn5 h5 na; exact t
  have h5b : (v {h, a, b} + v {h, b, c} + v {h, b, d} - 1) / 2 ≤ v {h, b} :=
    by have t := pn5 h5 nb; rw [Finset.pair_comm b a] at t; exact t
  have h5c : (v {h, a, c} + v {h, b, c} + v {h, c, d} - 1) / 2 ≤ v {h, c} :=
    by have t := pn5 h5 nc; rw [Finset.pair_comm c a, Finset.pair_comm c b] at t; exact t
  have h5d : (v {h, a, d} + v {h, b, d} + v {h, c, d} - 1) / 2 ≤ v {h, d} :=
    by have t := pn5 h5 nd; rw [Finset.pair_comm d a, Finset.pair_comm d b, Finset.pair_comm d c] at t; exact t
  all_goals
    rcases hx with (hx | hx) | hx
    · obtain ⟨xiX, kX, sX, k0X, keX, ⟨tX, muX, smX, mu0X, stX⟩, ssumX, xhX, xdX, hhX⟩ := hx
      have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
      obtain ⟨q0X, r0X⟩ := hhX 0
      obtain ⟨q1X, r1X⟩ := hhX 1
      obtain ⟨q2X, r2X⟩ := hhX 2
      simp [W3.P, W3.ex, W3.De] at q0X r0X q1X r1X q2X r2X
      unfold W3.EE at ssumX
      rcases three_s sX tX muX smX stX with ⟨u0X, u1X, u2X⟩ | ⟨u0X, u1X, u2X⟩ | ⟨u0X, u1X, u2X⟩
      all_goals (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try intro _) <;> linarith)
    · obtain ⟨xiX, mX, spX, sqX, srX, mgX, ⟨m0X, IX⟩, p1X, p2X, p3X, p4X, p5X⟩ := hx
      have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
      try unfold W3.EE at *
      rcases IX with IX | IX | IX | IX | IX | IX | IX | IX | IX | IX | IX <;> (repeat' obtain ⟨_, IX⟩ := IX)
      all_goals (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try intro _) <;> linarith)
    · simp only [Zs, Set.mem_iUnion] at hx
      obtain ⟨oX, hoX, hx⟩ := hx
      obtain ⟨xiX, p1X, p2X, p3X, p4X, p5X⟩ := hx
      have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
      have foX : v (Finset.univ.erase oX) ≤ 18/25 :=
        (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
      have uaX := p4X a ha
      have ubX := p4X b hb
      have ucX := p4X c hc
      have udX := p4X d hd
      have ocX : oX = a ∨ oX = b ∨ oX = c ∨ oX = d := names n oX (Ne.symm hoX)
      rcases ocX with ocX | ocX | ocX | ocX <;> rw [ocX] at p2X p3X foX p5X
      on_goal 1 => have t0X := p5X b c (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
      on_goal 1 => have t1X := p5X b d (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
      on_goal 1 => have t2X := p5X c d (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
      on_goal 2 => have t0X := p5X a c (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
      on_goal 2 => have t1X := p5X a d (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
      on_goal 2 => have t2X := p5X c d (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
      on_goal 3 => have t0X := p5X a b (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
      on_goal 3 => have t1X := p5X a d (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
      on_goal 3 => have t2X := p5X b d (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
      on_goal 4 => have t0X := p5X a b (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
      on_goal 4 => have t1X := p5X a c (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
      on_goal 4 => have t2X := p5X b c (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
      all_goals (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try intro _) <;> linarith)

theorem lw_dd (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : ThreeBad v h a b c d) (hE : 0 ≤ W3.EE v h a b c) 
    {x : Fin 5 → ℝ} (hx : x ∈ D3.Low v h a b c d) (hl : x h ≤ lv v h) :
    v {h, a} - lv v h ≤ x a ∧ v {h, b} - lv v h ≤ x b ∧ v {h, c} - lv v h ≤ x c ∧ v {h, d} - lv v h ≤ x d := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have R := reg H n
  obtain ⟨⟨wa1, wa2⟩, ⟨wb1, wb2⟩, ⟨wc1, wc2⟩, ⟨wd1, wd2⟩, ⟨ab1, ab2⟩, ⟨ac1, ac2⟩, ⟨ad1, ad2⟩,
    ⟨bc1, bc2⟩, ⟨bd1, bd2⟩, ⟨cd1, cd2⟩, Eab, Eac, Ead, Ebc, Ebd, Ecd, g1, f3, fg, sab, sac,
    sad, sbc, sbd, scd⟩ := R
  have g2 := lv_worst H T.nodup T.bab (mx_of v h a b T.bab fun U hU q => by
    rcases T.only U hU q with rfl | rfl | rfl
    exacts [le_rfl, T.le1, T.le2.trans T.le1])
  have e0 := T.bbc
  have le1 := T.le1
  have le2 := T.le2
  have f4a : v (Finset.univ.erase a) ≤ 18/25 :=
      (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  have f4b : v (Finset.univ.erase b) ≤ 18/25 :=
      (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  have f4c : v (Finset.univ.erase c) ≤ 18/25 :=
      (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  have f4d : v (Finset.univ.erase d) ≤ 18/25 :=
      (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  have nd : [h, a, b, c, d].Nodup ∧ [h, b, a, c, d].Nodup ∧ [h, c, a, b, d].Nodup ∧ [h, d, a, b, c].Nodup :=
    perm4 h a b c d n
  obtain ⟨-, nb, nc, nd⟩ := nd
  have na := n
  have h5a : (v {h, a, b} + v {h, a, c} + v {h, a, d} - 1) / 2 ≤ v {h, a} :=
    by have t := pn5 h5 na; exact t
  have h5b : (v {h, a, b} + v {h, b, c} + v {h, b, d} - 1) / 2 ≤ v {h, b} :=
    by have t := pn5 h5 nb; rw [Finset.pair_comm b a] at t; exact t
  have h5c : (v {h, a, c} + v {h, b, c} + v {h, c, d} - 1) / 2 ≤ v {h, c} :=
    by have t := pn5 h5 nc; rw [Finset.pair_comm c a, Finset.pair_comm c b] at t; exact t
  have h5d : (v {h, a, d} + v {h, b, d} + v {h, c, d} - 1) / 2 ≤ v {h, d} :=
    by have t := pn5 h5 nd; rw [Finset.pair_comm d a, Finset.pair_comm d b, Finset.pair_comm d c] at t; exact t
  all_goals
    obtain ⟨xiX, mX, spX, sqX, srX, mgX, ⟨m0X, IX⟩, p1X, p2X, p3X, p4X, p5X⟩ := hx
    have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
    try unfold W3.EE at *
    rcases IX with IX | IX | IX | IX | IX | IX | IX | IX | IX | IX | IX <;> (repeat' obtain ⟨_, IX⟩ := IX)
    all_goals (refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith)

theorem t2_nn (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : ThreeBad v h a b c d) (hE : W3.EE v h a b c < 0) 
    {x : Fin 5 → ℝ} (hx : x ∈ W3.W v h a b c d ∪ N3.Low v h a b c d ∪ Zs v h) (hl : lv v h ≤ x h) :
    v {h, a} ≤ x h + x a ∧ v {h, b} ≤ x h + x b ∧ v {h, c} ≤ x h + x c ∧ v {h, d} ≤ x h + x d ∧ (Ex v h {h, a, b} ≤ 0 → v {h, a, b} ≤ x h + x a + x b) ∧ (Ex v h {h, a, c} ≤ 0 → v {h, a, c} ≤ x h + x a + x c) ∧ (Ex v h {h, a, d} ≤ 0 → v {h, a, d} ≤ x h + x a + x d) ∧ (Ex v h {h, b, c} ≤ 0 → v {h, b, c} ≤ x h + x b + x c) ∧ (Ex v h {h, b, d} ≤ 0 → v {h, b, d} ≤ x h + x b + x d) ∧ (Ex v h {h, c, d} ≤ 0 → v {h, c, d} ≤ x h + x c + x d) := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have R := reg H n
  obtain ⟨⟨wa1, wa2⟩, ⟨wb1, wb2⟩, ⟨wc1, wc2⟩, ⟨wd1, wd2⟩, ⟨ab1, ab2⟩, ⟨ac1, ac2⟩, ⟨ad1, ad2⟩,
    ⟨bc1, bc2⟩, ⟨bd1, bd2⟩, ⟨cd1, cd2⟩, Eab, Eac, Ead, Ebc, Ebd, Ecd, g1, f3, fg, sab, sac,
    sad, sbc, sbd, scd⟩ := R
  have g2 := lv_worst H T.nodup T.bab (mx_of v h a b T.bab fun U hU q => by
    rcases T.only U hU q with rfl | rfl | rfl
    exacts [le_rfl, T.le1, T.le2.trans T.le1])
  have e0 := T.bbc
  have le1 := T.le1
  have le2 := T.le2
  have f4a : v (Finset.univ.erase a) ≤ 18/25 :=
      (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  have f4b : v (Finset.univ.erase b) ≤ 18/25 :=
      (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  have f4c : v (Finset.univ.erase c) ≤ 18/25 :=
      (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  have f4d : v (Finset.univ.erase d) ≤ 18/25 :=
      (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  have nd : [h, a, b, c, d].Nodup ∧ [h, b, a, c, d].Nodup ∧ [h, c, a, b, d].Nodup ∧ [h, d, a, b, c].Nodup :=
    perm4 h a b c d n
  obtain ⟨-, nb, nc, nd⟩ := nd
  have na := n
  have h5a : (v {h, a, b} + v {h, a, c} + v {h, a, d} - 1) / 2 ≤ v {h, a} :=
    by have t := pn5 h5 na; exact t
  have h5b : (v {h, a, b} + v {h, b, c} + v {h, b, d} - 1) / 2 ≤ v {h, b} :=
    by have t := pn5 h5 nb; rw [Finset.pair_comm b a] at t; exact t
  have h5c : (v {h, a, c} + v {h, b, c} + v {h, c, d} - 1) / 2 ≤ v {h, c} :=
    by have t := pn5 h5 nc; rw [Finset.pair_comm c a, Finset.pair_comm c b] at t; exact t
  have h5d : (v {h, a, d} + v {h, b, d} + v {h, c, d} - 1) / 2 ≤ v {h, d} :=
    by have t := pn5 h5 nd; rw [Finset.pair_comm d a, Finset.pair_comm d b, Finset.pair_comm d c] at t; exact t
  all_goals
    rcases hx with (hx | hx) | hx
    · obtain ⟨xiX, kX, sX, k0X, keX, ⟨tX, muX, smX, mu0X, stX⟩, ssumX, xhX, xdX, hhX⟩ := hx
      have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
      obtain ⟨q0X, r0X⟩ := hhX 0
      obtain ⟨q1X, r1X⟩ := hhX 1
      obtain ⟨q2X, r2X⟩ := hhX 2
      simp [W3.P, W3.ex, W3.De] at q0X r0X q1X r1X q2X r2X
      unfold W3.EE at ssumX
      rcases three_s sX tX muX smX stX with ⟨u0X, u1X, u2X⟩ | ⟨u0X, u1X, u2X⟩ | ⟨u0X, u1X, u2X⟩
      all_goals (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try intro _) <;> linarith)
    · obtain ⟨xiX, mX, spX, sqX, srX, mgX, ⟨m0X, IX⟩, p1X, p2X, p3X, p4X, p5X⟩ := hx
      have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
      try unfold W3.EE at *
      rcases IX with IX | IX | IX | IX | IX <;> (repeat' obtain ⟨_, IX⟩ := IX)
      all_goals (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try intro _) <;> linarith)
    · simp only [Zs, Set.mem_iUnion] at hx
      obtain ⟨oX, hoX, hx⟩ := hx
      obtain ⟨xiX, p1X, p2X, p3X, p4X, p5X⟩ := hx
      have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
      have foX : v (Finset.univ.erase oX) ≤ 18/25 :=
        (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
      have uaX := p4X a ha
      have ubX := p4X b hb
      have ucX := p4X c hc
      have udX := p4X d hd
      have ocX : oX = a ∨ oX = b ∨ oX = c ∨ oX = d := names n oX (Ne.symm hoX)
      rcases ocX with ocX | ocX | ocX | ocX <;> rw [ocX] at p2X p3X foX p5X
      on_goal 1 => have t0X := p5X b c (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
      on_goal 1 => have t1X := p5X b d (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
      on_goal 1 => have t2X := p5X c d (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
      on_goal 2 => have t0X := p5X a c (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
      on_goal 2 => have t1X := p5X a d (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
      on_goal 2 => have t2X := p5X c d (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
      on_goal 3 => have t0X := p5X a b (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
      on_goal 3 => have t1X := p5X a d (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
      on_goal 3 => have t2X := p5X b d (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
      on_goal 4 => have t0X := p5X a b (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
      on_goal 4 => have t1X := p5X a c (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
      on_goal 4 => have t2X := p5X b c (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
      all_goals (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try intro _) <;> linarith)

theorem lw_nn (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : ThreeBad v h a b c d) (hE : W3.EE v h a b c < 0) 
    {x : Fin 5 → ℝ} (hx : x ∈ N3.Low v h a b c d) (hl : x h ≤ lv v h) :
    v {h, a} - lv v h ≤ x a ∧ v {h, b} - lv v h ≤ x b ∧ v {h, c} - lv v h ≤ x c ∧ v {h, d} - lv v h ≤ x d := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have R := reg H n
  obtain ⟨⟨wa1, wa2⟩, ⟨wb1, wb2⟩, ⟨wc1, wc2⟩, ⟨wd1, wd2⟩, ⟨ab1, ab2⟩, ⟨ac1, ac2⟩, ⟨ad1, ad2⟩,
    ⟨bc1, bc2⟩, ⟨bd1, bd2⟩, ⟨cd1, cd2⟩, Eab, Eac, Ead, Ebc, Ebd, Ecd, g1, f3, fg, sab, sac,
    sad, sbc, sbd, scd⟩ := R
  have g2 := lv_worst H T.nodup T.bab (mx_of v h a b T.bab fun U hU q => by
    rcases T.only U hU q with rfl | rfl | rfl
    exacts [le_rfl, T.le1, T.le2.trans T.le1])
  have e0 := T.bbc
  have le1 := T.le1
  have le2 := T.le2
  have f4a : v (Finset.univ.erase a) ≤ 18/25 :=
      (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  have f4b : v (Finset.univ.erase b) ≤ 18/25 :=
      (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  have f4c : v (Finset.univ.erase c) ≤ 18/25 :=
      (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  have f4d : v (Finset.univ.erase d) ≤ 18/25 :=
      (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  have nd : [h, a, b, c, d].Nodup ∧ [h, b, a, c, d].Nodup ∧ [h, c, a, b, d].Nodup ∧ [h, d, a, b, c].Nodup :=
    perm4 h a b c d n
  obtain ⟨-, nb, nc, nd⟩ := nd
  have na := n
  have h5a : (v {h, a, b} + v {h, a, c} + v {h, a, d} - 1) / 2 ≤ v {h, a} :=
    by have t := pn5 h5 na; exact t
  have h5b : (v {h, a, b} + v {h, b, c} + v {h, b, d} - 1) / 2 ≤ v {h, b} :=
    by have t := pn5 h5 nb; rw [Finset.pair_comm b a] at t; exact t
  have h5c : (v {h, a, c} + v {h, b, c} + v {h, c, d} - 1) / 2 ≤ v {h, c} :=
    by have t := pn5 h5 nc; rw [Finset.pair_comm c a, Finset.pair_comm c b] at t; exact t
  have h5d : (v {h, a, d} + v {h, b, d} + v {h, c, d} - 1) / 2 ≤ v {h, d} :=
    by have t := pn5 h5 nd; rw [Finset.pair_comm d a, Finset.pair_comm d b, Finset.pair_comm d c] at t; exact t
  all_goals
    obtain ⟨xiX, mX, spX, sqX, srX, mgX, ⟨m0X, IX⟩, p1X, p2X, p3X, p4X, p5X⟩ := hx
    have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
    try unfold W3.EE at *
    rcases IX with IX | IX | IX | IX | IX <;> (repeat' obtain ⟨_, IX⟩ := IX)
    all_goals (refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith)

theorem t2_tail (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : TL.TailT v h a b c d) 
    {x : Fin 5 → ℝ} (hx : x ∈ W3.W v h a b c d ∪ N3.Low v h a b c d ∪ ZK v h a b c d) (hl : lv v h ≤ x h) :
    v {h, a} ≤ x h + x a ∧ v {h, b} ≤ x h + x b ∧ v {h, c} ≤ x h + x c ∧ v {h, d} ≤ x h + x d ∧ (Ex v h {h, a, b} ≤ 0 → v {h, a, b} ≤ x h + x a + x b) ∧ (Ex v h {h, a, c} ≤ 0 → v {h, a, c} ≤ x h + x a + x c) ∧ (Ex v h {h, a, d} ≤ 0 → v {h, a, d} ≤ x h + x a + x d) ∧ (Ex v h {h, b, c} ≤ 0 → v {h, b, c} ≤ x h + x b + x c) ∧ (Ex v h {h, b, d} ≤ 0 → v {h, b, d} ≤ x h + x b + x d) ∧ (Ex v h {h, c, d} ≤ 0 → v {h, c, d} ≤ x h + x c + x d) := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have R := reg H n
  obtain ⟨⟨wa1, wa2⟩, ⟨wb1, wb2⟩, ⟨wc1, wc2⟩, ⟨wd1, wd2⟩, ⟨ab1, ab2⟩, ⟨ac1, ac2⟩, ⟨ad1, ad2⟩,
    ⟨bc1, bc2⟩, ⟨bd1, bd2⟩, ⟨cd1, cd2⟩, Eab, Eac, Ead, Ebc, Ebd, Ecd, g1, f3, fg, sab, sac,
    sad, sbc, sbd, scd⟩ := R
  have g2 := lv_worst H T.nodup T.bab (mx_of v h a b T.bab fun U hU q => by
    rcases T.only U hU q with rfl | rfl | rfl | rfl
    exacts [le_rfl, T.le1, T.le2.trans T.le1, T.lecd])
  have e0 := T.bbc
  have le1 := T.le1
  have le2 := T.le2
  have lecd := T.lecd
  have Z := TL.zdata H T (h5 h a ha) (h5 h b hb) (h5 h c hc)
  have hE : W3.EE v h a b c < 0 := by
    have E : W3.EE v h a b c = Ex v h {h, a, c} + Ex v h {h, b, c} - Ex v h {h, a, b} := rfl
    have := Z.sc
    have := Z.r0
    linarith
  have f4a : v (Finset.univ.erase a) ≤ 18/25 :=
      (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  have f4b : v (Finset.univ.erase b) ≤ 18/25 :=
      (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  have f4c : v (Finset.univ.erase c) ≤ 18/25 :=
      (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  have f4d : v (Finset.univ.erase d) ≤ 18/25 :=
      (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  have nd : [h, a, b, c, d].Nodup ∧ [h, b, a, c, d].Nodup ∧ [h, c, a, b, d].Nodup ∧ [h, d, a, b, c].Nodup :=
    perm4 h a b c d n
  obtain ⟨-, nb, nc, nd⟩ := nd
  have na := n
  have h5a : (v {h, a, b} + v {h, a, c} + v {h, a, d} - 1) / 2 ≤ v {h, a} :=
    by have t := pn5 h5 na; exact t
  have h5b : (v {h, a, b} + v {h, b, c} + v {h, b, d} - 1) / 2 ≤ v {h, b} :=
    by have t := pn5 h5 nb; rw [Finset.pair_comm b a] at t; exact t
  have h5c : (v {h, a, c} + v {h, b, c} + v {h, c, d} - 1) / 2 ≤ v {h, c} :=
    by have t := pn5 h5 nc; rw [Finset.pair_comm c a, Finset.pair_comm c b] at t; exact t
  have h5d : (v {h, a, d} + v {h, b, d} + v {h, c, d} - 1) / 2 ≤ v {h, d} :=
    by have t := pn5 h5 nd; rw [Finset.pair_comm d a, Finset.pair_comm d b, Finset.pair_comm d c] at t; exact t
  all_goals
    rcases hx with (hx | hx) | hx
    · obtain ⟨xiX, kX, sX, k0X, keX, ⟨tX, muX, smX, mu0X, stX⟩, ssumX, xhX, xdX, hhX⟩ := hx
      have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
      obtain ⟨q0X, r0X⟩ := hhX 0
      obtain ⟨q1X, r1X⟩ := hhX 1
      obtain ⟨q2X, r2X⟩ := hhX 2
      simp [W3.P, W3.ex, W3.De] at q0X r0X q1X r1X q2X r2X
      unfold W3.EE at ssumX
      rcases three_s sX tX muX smX stX with ⟨u0X, u1X, u2X⟩ | ⟨u0X, u1X, u2X⟩ | ⟨u0X, u1X, u2X⟩
      all_goals (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try intro _) <;> linarith)
    · obtain ⟨xiX, mX, spX, sqX, srX, mgX, ⟨m0X, IX⟩, p1X, p2X, p3X, p4X, p5X⟩ := hx
      have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
      try unfold W3.EE at *
      rcases IX with IX | IX | IX | IX | IX <;> (repeat' obtain ⟨_, IX⟩ := IX)
      all_goals (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try intro _) <;> linarith)
    · obtain ⟨xiX, p1X, p2X, p3X, p4X, p5X, p6X, p7X, p8X, p9X, p10X, p11X⟩ := hx
      have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
      all_goals (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try intro _) <;> linarith)

theorem lw_tail (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : TL.TailT v h a b c d) 
    {x : Fin 5 → ℝ} (hx : x ∈ N3.Low v h a b c d) (hl : x h ≤ lv v h) :
    v {h, a} - lv v h ≤ x a ∧ v {h, b} - lv v h ≤ x b ∧ v {h, c} - lv v h ≤ x c ∧ v {h, d} - lv v h ≤ x d := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have R := reg H n
  obtain ⟨⟨wa1, wa2⟩, ⟨wb1, wb2⟩, ⟨wc1, wc2⟩, ⟨wd1, wd2⟩, ⟨ab1, ab2⟩, ⟨ac1, ac2⟩, ⟨ad1, ad2⟩,
    ⟨bc1, bc2⟩, ⟨bd1, bd2⟩, ⟨cd1, cd2⟩, Eab, Eac, Ead, Ebc, Ebd, Ecd, g1, f3, fg, sab, sac,
    sad, sbc, sbd, scd⟩ := R
  have g2 := lv_worst H T.nodup T.bab (mx_of v h a b T.bab fun U hU q => by
    rcases T.only U hU q with rfl | rfl | rfl | rfl
    exacts [le_rfl, T.le1, T.le2.trans T.le1, T.lecd])
  have e0 := T.bbc
  have le1 := T.le1
  have le2 := T.le2
  have lecd := T.lecd
  have Z := TL.zdata H T (h5 h a ha) (h5 h b hb) (h5 h c hc)
  have hE : W3.EE v h a b c < 0 := by
    have E : W3.EE v h a b c = Ex v h {h, a, c} + Ex v h {h, b, c} - Ex v h {h, a, b} := rfl
    have := Z.sc
    have := Z.r0
    linarith
  have f4a : v (Finset.univ.erase a) ≤ 18/25 :=
      (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  have f4b : v (Finset.univ.erase b) ≤ 18/25 :=
      (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  have f4c : v (Finset.univ.erase c) ≤ 18/25 :=
      (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  have f4d : v (Finset.univ.erase d) ≤ 18/25 :=
      (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  have nd : [h, a, b, c, d].Nodup ∧ [h, b, a, c, d].Nodup ∧ [h, c, a, b, d].Nodup ∧ [h, d, a, b, c].Nodup :=
    perm4 h a b c d n
  obtain ⟨-, nb, nc, nd⟩ := nd
  have na := n
  have h5a : (v {h, a, b} + v {h, a, c} + v {h, a, d} - 1) / 2 ≤ v {h, a} :=
    by have t := pn5 h5 na; exact t
  have h5b : (v {h, a, b} + v {h, b, c} + v {h, b, d} - 1) / 2 ≤ v {h, b} :=
    by have t := pn5 h5 nb; rw [Finset.pair_comm b a] at t; exact t
  have h5c : (v {h, a, c} + v {h, b, c} + v {h, c, d} - 1) / 2 ≤ v {h, c} :=
    by have t := pn5 h5 nc; rw [Finset.pair_comm c a, Finset.pair_comm c b] at t; exact t
  have h5d : (v {h, a, d} + v {h, b, d} + v {h, c, d} - 1) / 2 ≤ v {h, d} :=
    by have t := pn5 h5 nd; rw [Finset.pair_comm d a, Finset.pair_comm d b, Finset.pair_comm d c] at t; exact t
  all_goals
    obtain ⟨xiX, mX, spX, sqX, srX, mgX, ⟨m0X, IX⟩, p1X, p2X, p3X, p4X, p5X⟩ := hx
    have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
    try unfold W3.EE at *
    rcases IX with IX | IX | IX | IX | IX <;> (repeat' obtain ⟨_, IX⟩ := IX)
    all_goals (refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith)

end VNM.Tops
