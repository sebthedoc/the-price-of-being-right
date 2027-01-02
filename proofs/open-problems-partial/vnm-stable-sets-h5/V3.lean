import G3X
/-! OpenR3 (H5-INTERNAL-BY-HAND-6): no four-set carries a domination between two pieces of `h`,
and Lemma N2. Case splits over the rows of the pieces. -/
namespace VNM.Tops

variable {v : Finset (Fin 5) → ℝ}

set_option maxHeartbeats 20000000
set_option linter.all false
theorem r_p_ab_00 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : P3.BadP v h a b c d) 
    (T' : PG.BadG v a c d h b) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v a {a, c, h} + Ex v a {a, d, b} - Ex v a {a, c, d}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v a {a, h, b}) (cdq : Ex v a {a, h, b} ≤ 0)
    (x0 : x a = lv v a + kq) (x1 : x c = v {a, c} - lv v a + Ex v a {a, c, h} - ga)
    (x2 : x d = v {a, d} - lv v a + Ex v a {a, c, d} - Ex v a {a, c, h} + kq - de)
    (x3 : x h = v {a, h} - lv v a - kq + ga) (x4 : x b = v {a, b} - lv v a - kq + de)
    (hy : y ∈ P3.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y a < x a) (g2' : y b < x b) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v a c d T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, ⟨m0Y, IY⟩, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_p_ab_01 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : P3.BadP v h a b c d) 
    (T' : PG.BadG v a c d b h) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v a {a, c, b} + Ex v a {a, d, h} - Ex v a {a, c, d}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v a {a, b, h}) (cdq : Ex v a {a, b, h} ≤ 0)
    (x0 : x a = lv v a + kq) (x1 : x c = v {a, c} - lv v a + Ex v a {a, c, b} - ga)
    (x2 : x d = v {a, d} - lv v a + Ex v a {a, c, d} - Ex v a {a, c, b} + kq - de)
    (x3 : x b = v {a, b} - lv v a - kq + ga) (x4 : x h = v {a, h} - lv v a - kq + de)
    (hy : y ∈ P3.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y a < x a) (g2' : y b < x b) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v a c d T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, ⟨m0Y, IY⟩, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_p_ab_10 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : P3.BadP v h a b c d) 
    (T' : PG.BadG v a d c h b) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v a {a, d, h} + Ex v a {a, c, b} - Ex v a {a, d, c}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v a {a, h, b}) (cdq : Ex v a {a, h, b} ≤ 0)
    (x0 : x a = lv v a + kq) (x1 : x d = v {a, d} - lv v a + Ex v a {a, d, h} - ga)
    (x2 : x c = v {a, c} - lv v a + Ex v a {a, d, c} - Ex v a {a, d, h} + kq - de)
    (x3 : x h = v {a, h} - lv v a - kq + ga) (x4 : x b = v {a, b} - lv v a - kq + de)
    (hy : y ∈ P3.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y a < x a) (g2' : y b < x b) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v a d c T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, ⟨m0Y, IY⟩, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_p_ab_11 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : P3.BadP v h a b c d) 
    (T' : PG.BadG v a d c b h) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v a {a, d, b} + Ex v a {a, c, h} - Ex v a {a, d, c}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v a {a, b, h}) (cdq : Ex v a {a, b, h} ≤ 0)
    (x0 : x a = lv v a + kq) (x1 : x d = v {a, d} - lv v a + Ex v a {a, d, b} - ga)
    (x2 : x c = v {a, c} - lv v a + Ex v a {a, d, c} - Ex v a {a, d, b} + kq - de)
    (x3 : x b = v {a, b} - lv v a - kq + ga) (x4 : x h = v {a, h} - lv v a - kq + de)
    (hy : y ∈ P3.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y a < x a) (g2' : y b < x b) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v a d c T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, ⟨m0Y, IY⟩, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_p_ba_00 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : P3.BadP v h a b c d) 
    (T' : PG.BadG v b c d h a) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v b {b, c, h} + Ex v b {b, d, a} - Ex v b {b, c, d}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v b {b, h, a}) (cdq : Ex v b {b, h, a} ≤ 0)
    (x0 : x b = lv v b + kq) (x1 : x c = v {b, c} - lv v b + Ex v b {b, c, h} - ga)
    (x2 : x d = v {b, d} - lv v b + Ex v b {b, c, d} - Ex v b {b, c, h} + kq - de)
    (x3 : x h = v {b, h} - lv v b - kq + ga) (x4 : x a = v {b, a} - lv v b - kq + de)
    (hy : y ∈ P3.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y b < x b) (g2' : y a < x a) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v b c d T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, ⟨m0Y, IY⟩, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_p_ba_01 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : P3.BadP v h a b c d) 
    (T' : PG.BadG v b c d a h) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v b {b, c, a} + Ex v b {b, d, h} - Ex v b {b, c, d}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v b {b, a, h}) (cdq : Ex v b {b, a, h} ≤ 0)
    (x0 : x b = lv v b + kq) (x1 : x c = v {b, c} - lv v b + Ex v b {b, c, a} - ga)
    (x2 : x d = v {b, d} - lv v b + Ex v b {b, c, d} - Ex v b {b, c, a} + kq - de)
    (x3 : x a = v {b, a} - lv v b - kq + ga) (x4 : x h = v {b, h} - lv v b - kq + de)
    (hy : y ∈ P3.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y b < x b) (g2' : y a < x a) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v b c d T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, ⟨m0Y, IY⟩, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_p_ba_10 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : P3.BadP v h a b c d) 
    (T' : PG.BadG v b d c h a) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v b {b, d, h} + Ex v b {b, c, a} - Ex v b {b, d, c}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v b {b, h, a}) (cdq : Ex v b {b, h, a} ≤ 0)
    (x0 : x b = lv v b + kq) (x1 : x d = v {b, d} - lv v b + Ex v b {b, d, h} - ga)
    (x2 : x c = v {b, c} - lv v b + Ex v b {b, d, c} - Ex v b {b, d, h} + kq - de)
    (x3 : x h = v {b, h} - lv v b - kq + ga) (x4 : x a = v {b, a} - lv v b - kq + de)
    (hy : y ∈ P3.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y b < x b) (g2' : y a < x a) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v b d c T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, ⟨m0Y, IY⟩, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_p_ba_11 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : P3.BadP v h a b c d) 
    (T' : PG.BadG v b d c a h) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v b {b, d, a} + Ex v b {b, c, h} - Ex v b {b, d, c}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v b {b, a, h}) (cdq : Ex v b {b, a, h} ≤ 0)
    (x0 : x b = lv v b + kq) (x1 : x d = v {b, d} - lv v b + Ex v b {b, d, a} - ga)
    (x2 : x c = v {b, c} - lv v b + Ex v b {b, d, c} - Ex v b {b, d, a} + kq - de)
    (x3 : x a = v {b, a} - lv v b - kq + ga) (x4 : x h = v {b, h} - lv v b - kq + de)
    (hy : y ∈ P3.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y b < x b) (g2' : y a < x a) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v b d c T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, ⟨m0Y, IY⟩, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_p_ac_00 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : P3.BadP v h a b c d) 
    (T' : PG.BadG v a b d h c) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v a {a, b, h} + Ex v a {a, d, c} - Ex v a {a, b, d}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v a {a, h, c}) (cdq : Ex v a {a, h, c} ≤ 0)
    (x0 : x a = lv v a + kq) (x1 : x b = v {a, b} - lv v a + Ex v a {a, b, h} - ga)
    (x2 : x d = v {a, d} - lv v a + Ex v a {a, b, d} - Ex v a {a, b, h} + kq - de)
    (x3 : x h = v {a, h} - lv v a - kq + ga) (x4 : x c = v {a, c} - lv v a - kq + de)
    (hy : y ∈ P3.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y a < x a) (g2' : y c < x c) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v a b d T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, ⟨m0Y, IY⟩, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_p_ac_01 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : P3.BadP v h a b c d) 
    (T' : PG.BadG v a b d c h) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v a {a, b, c} + Ex v a {a, d, h} - Ex v a {a, b, d}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v a {a, c, h}) (cdq : Ex v a {a, c, h} ≤ 0)
    (x0 : x a = lv v a + kq) (x1 : x b = v {a, b} - lv v a + Ex v a {a, b, c} - ga)
    (x2 : x d = v {a, d} - lv v a + Ex v a {a, b, d} - Ex v a {a, b, c} + kq - de)
    (x3 : x c = v {a, c} - lv v a - kq + ga) (x4 : x h = v {a, h} - lv v a - kq + de)
    (hy : y ∈ P3.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y a < x a) (g2' : y c < x c) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v a b d T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, ⟨m0Y, IY⟩, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_p_ac_10 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : P3.BadP v h a b c d) 
    (T' : PG.BadG v a d b h c) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v a {a, d, h} + Ex v a {a, b, c} - Ex v a {a, d, b}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v a {a, h, c}) (cdq : Ex v a {a, h, c} ≤ 0)
    (x0 : x a = lv v a + kq) (x1 : x d = v {a, d} - lv v a + Ex v a {a, d, h} - ga)
    (x2 : x b = v {a, b} - lv v a + Ex v a {a, d, b} - Ex v a {a, d, h} + kq - de)
    (x3 : x h = v {a, h} - lv v a - kq + ga) (x4 : x c = v {a, c} - lv v a - kq + de)
    (hy : y ∈ P3.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y a < x a) (g2' : y c < x c) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v a d b T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, ⟨m0Y, IY⟩, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_p_ac_11 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : P3.BadP v h a b c d) 
    (T' : PG.BadG v a d b c h) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v a {a, d, c} + Ex v a {a, b, h} - Ex v a {a, d, b}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v a {a, c, h}) (cdq : Ex v a {a, c, h} ≤ 0)
    (x0 : x a = lv v a + kq) (x1 : x d = v {a, d} - lv v a + Ex v a {a, d, c} - ga)
    (x2 : x b = v {a, b} - lv v a + Ex v a {a, d, b} - Ex v a {a, d, c} + kq - de)
    (x3 : x c = v {a, c} - lv v a - kq + ga) (x4 : x h = v {a, h} - lv v a - kq + de)
    (hy : y ∈ P3.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y a < x a) (g2' : y c < x c) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v a d b T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, ⟨m0Y, IY⟩, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_p_ca_00 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : P3.BadP v h a b c d) 
    (T' : PG.BadG v c b d h a) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v c {c, b, h} + Ex v c {c, d, a} - Ex v c {c, b, d}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v c {c, h, a}) (cdq : Ex v c {c, h, a} ≤ 0)
    (x0 : x c = lv v c + kq) (x1 : x b = v {c, b} - lv v c + Ex v c {c, b, h} - ga)
    (x2 : x d = v {c, d} - lv v c + Ex v c {c, b, d} - Ex v c {c, b, h} + kq - de)
    (x3 : x h = v {c, h} - lv v c - kq + ga) (x4 : x a = v {c, a} - lv v c - kq + de)
    (hy : y ∈ P3.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y c < x c) (g2' : y a < x a) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v c b d T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, ⟨m0Y, IY⟩, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_p_ca_01 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : P3.BadP v h a b c d) 
    (T' : PG.BadG v c b d a h) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v c {c, b, a} + Ex v c {c, d, h} - Ex v c {c, b, d}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v c {c, a, h}) (cdq : Ex v c {c, a, h} ≤ 0)
    (x0 : x c = lv v c + kq) (x1 : x b = v {c, b} - lv v c + Ex v c {c, b, a} - ga)
    (x2 : x d = v {c, d} - lv v c + Ex v c {c, b, d} - Ex v c {c, b, a} + kq - de)
    (x3 : x a = v {c, a} - lv v c - kq + ga) (x4 : x h = v {c, h} - lv v c - kq + de)
    (hy : y ∈ P3.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y c < x c) (g2' : y a < x a) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v c b d T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, ⟨m0Y, IY⟩, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_p_ca_10 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : P3.BadP v h a b c d) 
    (T' : PG.BadG v c d b h a) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v c {c, d, h} + Ex v c {c, b, a} - Ex v c {c, d, b}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v c {c, h, a}) (cdq : Ex v c {c, h, a} ≤ 0)
    (x0 : x c = lv v c + kq) (x1 : x d = v {c, d} - lv v c + Ex v c {c, d, h} - ga)
    (x2 : x b = v {c, b} - lv v c + Ex v c {c, d, b} - Ex v c {c, d, h} + kq - de)
    (x3 : x h = v {c, h} - lv v c - kq + ga) (x4 : x a = v {c, a} - lv v c - kq + de)
    (hy : y ∈ P3.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y c < x c) (g2' : y a < x a) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v c d b T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, ⟨m0Y, IY⟩, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_p_ca_11 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : P3.BadP v h a b c d) 
    (T' : PG.BadG v c d b a h) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v c {c, d, a} + Ex v c {c, b, h} - Ex v c {c, d, b}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v c {c, a, h}) (cdq : Ex v c {c, a, h} ≤ 0)
    (x0 : x c = lv v c + kq) (x1 : x d = v {c, d} - lv v c + Ex v c {c, d, a} - ga)
    (x2 : x b = v {c, b} - lv v c + Ex v c {c, d, b} - Ex v c {c, d, a} + kq - de)
    (x3 : x a = v {c, a} - lv v c - kq + ga) (x4 : x h = v {c, h} - lv v c - kq + de)
    (hy : y ∈ P3.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y c < x c) (g2' : y a < x a) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v c d b T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, ⟨m0Y, IY⟩, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_p_bd_00 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : P3.BadP v h a b c d) 
    (T' : PG.BadG v b a c h d) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v b {b, a, h} + Ex v b {b, c, d} - Ex v b {b, a, c}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v b {b, h, d}) (cdq : Ex v b {b, h, d} ≤ 0)
    (x0 : x b = lv v b + kq) (x1 : x a = v {b, a} - lv v b + Ex v b {b, a, h} - ga)
    (x2 : x c = v {b, c} - lv v b + Ex v b {b, a, c} - Ex v b {b, a, h} + kq - de)
    (x3 : x h = v {b, h} - lv v b - kq + ga) (x4 : x d = v {b, d} - lv v b - kq + de)
    (hy : y ∈ P3.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y b < x b) (g2' : y d < x d) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v b a c T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, ⟨m0Y, IY⟩, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_p_bd_01 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : P3.BadP v h a b c d) 
    (T' : PG.BadG v b a c d h) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v b {b, a, d} + Ex v b {b, c, h} - Ex v b {b, a, c}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v b {b, d, h}) (cdq : Ex v b {b, d, h} ≤ 0)
    (x0 : x b = lv v b + kq) (x1 : x a = v {b, a} - lv v b + Ex v b {b, a, d} - ga)
    (x2 : x c = v {b, c} - lv v b + Ex v b {b, a, c} - Ex v b {b, a, d} + kq - de)
    (x3 : x d = v {b, d} - lv v b - kq + ga) (x4 : x h = v {b, h} - lv v b - kq + de)
    (hy : y ∈ P3.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y b < x b) (g2' : y d < x d) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v b a c T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, ⟨m0Y, IY⟩, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_p_bd_10 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : P3.BadP v h a b c d) 
    (T' : PG.BadG v b c a h d) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v b {b, c, h} + Ex v b {b, a, d} - Ex v b {b, c, a}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v b {b, h, d}) (cdq : Ex v b {b, h, d} ≤ 0)
    (x0 : x b = lv v b + kq) (x1 : x c = v {b, c} - lv v b + Ex v b {b, c, h} - ga)
    (x2 : x a = v {b, a} - lv v b + Ex v b {b, c, a} - Ex v b {b, c, h} + kq - de)
    (x3 : x h = v {b, h} - lv v b - kq + ga) (x4 : x d = v {b, d} - lv v b - kq + de)
    (hy : y ∈ P3.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y b < x b) (g2' : y d < x d) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v b c a T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, ⟨m0Y, IY⟩, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_p_bd_11 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : P3.BadP v h a b c d) 
    (T' : PG.BadG v b c a d h) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v b {b, c, d} + Ex v b {b, a, h} - Ex v b {b, c, a}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v b {b, d, h}) (cdq : Ex v b {b, d, h} ≤ 0)
    (x0 : x b = lv v b + kq) (x1 : x c = v {b, c} - lv v b + Ex v b {b, c, d} - ga)
    (x2 : x a = v {b, a} - lv v b + Ex v b {b, c, a} - Ex v b {b, c, d} + kq - de)
    (x3 : x d = v {b, d} - lv v b - kq + ga) (x4 : x h = v {b, h} - lv v b - kq + de)
    (hy : y ∈ P3.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y b < x b) (g2' : y d < x d) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v b c a T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, ⟨m0Y, IY⟩, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_p_db_00 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : P3.BadP v h a b c d) 
    (T' : PG.BadG v d a c h b) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v d {d, a, h} + Ex v d {d, c, b} - Ex v d {d, a, c}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v d {d, h, b}) (cdq : Ex v d {d, h, b} ≤ 0)
    (x0 : x d = lv v d + kq) (x1 : x a = v {d, a} - lv v d + Ex v d {d, a, h} - ga)
    (x2 : x c = v {d, c} - lv v d + Ex v d {d, a, c} - Ex v d {d, a, h} + kq - de)
    (x3 : x h = v {d, h} - lv v d - kq + ga) (x4 : x b = v {d, b} - lv v d - kq + de)
    (hy : y ∈ P3.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y d < x d) (g2' : y b < x b) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v d a c T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, ⟨m0Y, IY⟩, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_p_db_01 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : P3.BadP v h a b c d) 
    (T' : PG.BadG v d a c b h) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v d {d, a, b} + Ex v d {d, c, h} - Ex v d {d, a, c}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v d {d, b, h}) (cdq : Ex v d {d, b, h} ≤ 0)
    (x0 : x d = lv v d + kq) (x1 : x a = v {d, a} - lv v d + Ex v d {d, a, b} - ga)
    (x2 : x c = v {d, c} - lv v d + Ex v d {d, a, c} - Ex v d {d, a, b} + kq - de)
    (x3 : x b = v {d, b} - lv v d - kq + ga) (x4 : x h = v {d, h} - lv v d - kq + de)
    (hy : y ∈ P3.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y d < x d) (g2' : y b < x b) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v d a c T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, ⟨m0Y, IY⟩, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_p_db_10 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : P3.BadP v h a b c d) 
    (T' : PG.BadG v d c a h b) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v d {d, c, h} + Ex v d {d, a, b} - Ex v d {d, c, a}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v d {d, h, b}) (cdq : Ex v d {d, h, b} ≤ 0)
    (x0 : x d = lv v d + kq) (x1 : x c = v {d, c} - lv v d + Ex v d {d, c, h} - ga)
    (x2 : x a = v {d, a} - lv v d + Ex v d {d, c, a} - Ex v d {d, c, h} + kq - de)
    (x3 : x h = v {d, h} - lv v d - kq + ga) (x4 : x b = v {d, b} - lv v d - kq + de)
    (hy : y ∈ P3.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y d < x d) (g2' : y b < x b) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v d c a T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, ⟨m0Y, IY⟩, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_p_db_11 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : P3.BadP v h a b c d) 
    (T' : PG.BadG v d c a b h) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v d {d, c, b} + Ex v d {d, a, h} - Ex v d {d, c, a}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v d {d, b, h}) (cdq : Ex v d {d, b, h} ≤ 0)
    (x0 : x d = lv v d + kq) (x1 : x c = v {d, c} - lv v d + Ex v d {d, c, b} - ga)
    (x2 : x a = v {d, a} - lv v d + Ex v d {d, c, a} - Ex v d {d, c, b} + kq - de)
    (x3 : x b = v {d, b} - lv v d - kq + ga) (x4 : x h = v {d, h} - lv v d - kq + de)
    (hy : y ∈ P3.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y d < x d) (g2' : y b < x b) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v d c a T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, ⟨m0Y, IY⟩, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_g_ab_00 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : PG.BadG v h a b c d) 
    (T' : PG.BadG v a c d h b) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v a {a, c, h} + Ex v a {a, d, b} - Ex v a {a, c, d}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v a {a, h, b}) (cdq : Ex v a {a, h, b} ≤ 0)
    (x0 : x a = lv v a + kq) (x1 : x c = v {a, c} - lv v a + Ex v a {a, c, h} - ga)
    (x2 : x d = v {a, d} - lv v a + Ex v a {a, c, d} - Ex v a {a, c, h} + kq - de)
    (x3 : x h = v {a, h} - lv v a - kq + ga) (x4 : x b = v {a, b} - lv v a - kq + de)
    (hy : y ∈ PG.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y a < x a) (g2' : y b < x b) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v a c d T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, IY, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_g_ab_01 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : PG.BadG v h a b c d) 
    (T' : PG.BadG v a c d b h) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v a {a, c, b} + Ex v a {a, d, h} - Ex v a {a, c, d}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v a {a, b, h}) (cdq : Ex v a {a, b, h} ≤ 0)
    (x0 : x a = lv v a + kq) (x1 : x c = v {a, c} - lv v a + Ex v a {a, c, b} - ga)
    (x2 : x d = v {a, d} - lv v a + Ex v a {a, c, d} - Ex v a {a, c, b} + kq - de)
    (x3 : x b = v {a, b} - lv v a - kq + ga) (x4 : x h = v {a, h} - lv v a - kq + de)
    (hy : y ∈ PG.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y a < x a) (g2' : y b < x b) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v a c d T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, IY, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_g_ab_10 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : PG.BadG v h a b c d) 
    (T' : PG.BadG v a d c h b) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v a {a, d, h} + Ex v a {a, c, b} - Ex v a {a, d, c}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v a {a, h, b}) (cdq : Ex v a {a, h, b} ≤ 0)
    (x0 : x a = lv v a + kq) (x1 : x d = v {a, d} - lv v a + Ex v a {a, d, h} - ga)
    (x2 : x c = v {a, c} - lv v a + Ex v a {a, d, c} - Ex v a {a, d, h} + kq - de)
    (x3 : x h = v {a, h} - lv v a - kq + ga) (x4 : x b = v {a, b} - lv v a - kq + de)
    (hy : y ∈ PG.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y a < x a) (g2' : y b < x b) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v a d c T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, IY, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_g_ab_11 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : PG.BadG v h a b c d) 
    (T' : PG.BadG v a d c b h) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v a {a, d, b} + Ex v a {a, c, h} - Ex v a {a, d, c}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v a {a, b, h}) (cdq : Ex v a {a, b, h} ≤ 0)
    (x0 : x a = lv v a + kq) (x1 : x d = v {a, d} - lv v a + Ex v a {a, d, b} - ga)
    (x2 : x c = v {a, c} - lv v a + Ex v a {a, d, c} - Ex v a {a, d, b} + kq - de)
    (x3 : x b = v {a, b} - lv v a - kq + ga) (x4 : x h = v {a, h} - lv v a - kq + de)
    (hy : y ∈ PG.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y a < x a) (g2' : y b < x b) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v a d c T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, IY, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_g_ba_00 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : PG.BadG v h a b c d) 
    (T' : PG.BadG v b c d h a) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v b {b, c, h} + Ex v b {b, d, a} - Ex v b {b, c, d}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v b {b, h, a}) (cdq : Ex v b {b, h, a} ≤ 0)
    (x0 : x b = lv v b + kq) (x1 : x c = v {b, c} - lv v b + Ex v b {b, c, h} - ga)
    (x2 : x d = v {b, d} - lv v b + Ex v b {b, c, d} - Ex v b {b, c, h} + kq - de)
    (x3 : x h = v {b, h} - lv v b - kq + ga) (x4 : x a = v {b, a} - lv v b - kq + de)
    (hy : y ∈ PG.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y b < x b) (g2' : y a < x a) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v b c d T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, IY, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_g_ba_01 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : PG.BadG v h a b c d) 
    (T' : PG.BadG v b c d a h) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v b {b, c, a} + Ex v b {b, d, h} - Ex v b {b, c, d}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v b {b, a, h}) (cdq : Ex v b {b, a, h} ≤ 0)
    (x0 : x b = lv v b + kq) (x1 : x c = v {b, c} - lv v b + Ex v b {b, c, a} - ga)
    (x2 : x d = v {b, d} - lv v b + Ex v b {b, c, d} - Ex v b {b, c, a} + kq - de)
    (x3 : x a = v {b, a} - lv v b - kq + ga) (x4 : x h = v {b, h} - lv v b - kq + de)
    (hy : y ∈ PG.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y b < x b) (g2' : y a < x a) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v b c d T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, IY, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_g_ba_10 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : PG.BadG v h a b c d) 
    (T' : PG.BadG v b d c h a) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v b {b, d, h} + Ex v b {b, c, a} - Ex v b {b, d, c}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v b {b, h, a}) (cdq : Ex v b {b, h, a} ≤ 0)
    (x0 : x b = lv v b + kq) (x1 : x d = v {b, d} - lv v b + Ex v b {b, d, h} - ga)
    (x2 : x c = v {b, c} - lv v b + Ex v b {b, d, c} - Ex v b {b, d, h} + kq - de)
    (x3 : x h = v {b, h} - lv v b - kq + ga) (x4 : x a = v {b, a} - lv v b - kq + de)
    (hy : y ∈ PG.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y b < x b) (g2' : y a < x a) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v b d c T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, IY, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_g_ba_11 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : PG.BadG v h a b c d) 
    (T' : PG.BadG v b d c a h) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v b {b, d, a} + Ex v b {b, c, h} - Ex v b {b, d, c}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v b {b, a, h}) (cdq : Ex v b {b, a, h} ≤ 0)
    (x0 : x b = lv v b + kq) (x1 : x d = v {b, d} - lv v b + Ex v b {b, d, a} - ga)
    (x2 : x c = v {b, c} - lv v b + Ex v b {b, d, c} - Ex v b {b, d, a} + kq - de)
    (x3 : x a = v {b, a} - lv v b - kq + ga) (x4 : x h = v {b, h} - lv v b - kq + de)
    (hy : y ∈ PG.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y b < x b) (g2' : y a < x a) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v b d c T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, IY, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_g_ac_00 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : PG.BadG v h a b c d) 
    (T' : PG.BadG v a b d h c) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v a {a, b, h} + Ex v a {a, d, c} - Ex v a {a, b, d}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v a {a, h, c}) (cdq : Ex v a {a, h, c} ≤ 0)
    (x0 : x a = lv v a + kq) (x1 : x b = v {a, b} - lv v a + Ex v a {a, b, h} - ga)
    (x2 : x d = v {a, d} - lv v a + Ex v a {a, b, d} - Ex v a {a, b, h} + kq - de)
    (x3 : x h = v {a, h} - lv v a - kq + ga) (x4 : x c = v {a, c} - lv v a - kq + de)
    (hy : y ∈ PG.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y a < x a) (g2' : y c < x c) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v a b d T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, IY, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_g_ac_01 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : PG.BadG v h a b c d) 
    (T' : PG.BadG v a b d c h) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v a {a, b, c} + Ex v a {a, d, h} - Ex v a {a, b, d}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v a {a, c, h}) (cdq : Ex v a {a, c, h} ≤ 0)
    (x0 : x a = lv v a + kq) (x1 : x b = v {a, b} - lv v a + Ex v a {a, b, c} - ga)
    (x2 : x d = v {a, d} - lv v a + Ex v a {a, b, d} - Ex v a {a, b, c} + kq - de)
    (x3 : x c = v {a, c} - lv v a - kq + ga) (x4 : x h = v {a, h} - lv v a - kq + de)
    (hy : y ∈ PG.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y a < x a) (g2' : y c < x c) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v a b d T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, IY, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_g_ac_10 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : PG.BadG v h a b c d) 
    (T' : PG.BadG v a d b h c) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v a {a, d, h} + Ex v a {a, b, c} - Ex v a {a, d, b}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v a {a, h, c}) (cdq : Ex v a {a, h, c} ≤ 0)
    (x0 : x a = lv v a + kq) (x1 : x d = v {a, d} - lv v a + Ex v a {a, d, h} - ga)
    (x2 : x b = v {a, b} - lv v a + Ex v a {a, d, b} - Ex v a {a, d, h} + kq - de)
    (x3 : x h = v {a, h} - lv v a - kq + ga) (x4 : x c = v {a, c} - lv v a - kq + de)
    (hy : y ∈ PG.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y a < x a) (g2' : y c < x c) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v a d b T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, IY, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_g_ac_11 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : PG.BadG v h a b c d) 
    (T' : PG.BadG v a d b c h) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v a {a, d, c} + Ex v a {a, b, h} - Ex v a {a, d, b}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v a {a, c, h}) (cdq : Ex v a {a, c, h} ≤ 0)
    (x0 : x a = lv v a + kq) (x1 : x d = v {a, d} - lv v a + Ex v a {a, d, c} - ga)
    (x2 : x b = v {a, b} - lv v a + Ex v a {a, d, b} - Ex v a {a, d, c} + kq - de)
    (x3 : x c = v {a, c} - lv v a - kq + ga) (x4 : x h = v {a, h} - lv v a - kq + de)
    (hy : y ∈ PG.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y a < x a) (g2' : y c < x c) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v a d b T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, IY, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_g_ca_00 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : PG.BadG v h a b c d) 
    (T' : PG.BadG v c b d h a) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v c {c, b, h} + Ex v c {c, d, a} - Ex v c {c, b, d}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v c {c, h, a}) (cdq : Ex v c {c, h, a} ≤ 0)
    (x0 : x c = lv v c + kq) (x1 : x b = v {c, b} - lv v c + Ex v c {c, b, h} - ga)
    (x2 : x d = v {c, d} - lv v c + Ex v c {c, b, d} - Ex v c {c, b, h} + kq - de)
    (x3 : x h = v {c, h} - lv v c - kq + ga) (x4 : x a = v {c, a} - lv v c - kq + de)
    (hy : y ∈ PG.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y c < x c) (g2' : y a < x a) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v c b d T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, IY, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_g_ca_01 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : PG.BadG v h a b c d) 
    (T' : PG.BadG v c b d a h) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v c {c, b, a} + Ex v c {c, d, h} - Ex v c {c, b, d}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v c {c, a, h}) (cdq : Ex v c {c, a, h} ≤ 0)
    (x0 : x c = lv v c + kq) (x1 : x b = v {c, b} - lv v c + Ex v c {c, b, a} - ga)
    (x2 : x d = v {c, d} - lv v c + Ex v c {c, b, d} - Ex v c {c, b, a} + kq - de)
    (x3 : x a = v {c, a} - lv v c - kq + ga) (x4 : x h = v {c, h} - lv v c - kq + de)
    (hy : y ∈ PG.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y c < x c) (g2' : y a < x a) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v c b d T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, IY, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_g_ca_10 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : PG.BadG v h a b c d) 
    (T' : PG.BadG v c d b h a) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v c {c, d, h} + Ex v c {c, b, a} - Ex v c {c, d, b}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v c {c, h, a}) (cdq : Ex v c {c, h, a} ≤ 0)
    (x0 : x c = lv v c + kq) (x1 : x d = v {c, d} - lv v c + Ex v c {c, d, h} - ga)
    (x2 : x b = v {c, b} - lv v c + Ex v c {c, d, b} - Ex v c {c, d, h} + kq - de)
    (x3 : x h = v {c, h} - lv v c - kq + ga) (x4 : x a = v {c, a} - lv v c - kq + de)
    (hy : y ∈ PG.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y c < x c) (g2' : y a < x a) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v c d b T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, IY, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_g_ca_11 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : PG.BadG v h a b c d) 
    (T' : PG.BadG v c d b a h) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v c {c, d, a} + Ex v c {c, b, h} - Ex v c {c, d, b}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v c {c, a, h}) (cdq : Ex v c {c, a, h} ≤ 0)
    (x0 : x c = lv v c + kq) (x1 : x d = v {c, d} - lv v c + Ex v c {c, d, a} - ga)
    (x2 : x b = v {c, b} - lv v c + Ex v c {c, d, b} - Ex v c {c, d, a} + kq - de)
    (x3 : x a = v {c, a} - lv v c - kq + ga) (x4 : x h = v {c, h} - lv v c - kq + de)
    (hy : y ∈ PG.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y c < x c) (g2' : y a < x a) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v c d b T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, IY, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_g_bd_00 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : PG.BadG v h a b c d) 
    (T' : PG.BadG v b a c h d) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v b {b, a, h} + Ex v b {b, c, d} - Ex v b {b, a, c}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v b {b, h, d}) (cdq : Ex v b {b, h, d} ≤ 0)
    (x0 : x b = lv v b + kq) (x1 : x a = v {b, a} - lv v b + Ex v b {b, a, h} - ga)
    (x2 : x c = v {b, c} - lv v b + Ex v b {b, a, c} - Ex v b {b, a, h} + kq - de)
    (x3 : x h = v {b, h} - lv v b - kq + ga) (x4 : x d = v {b, d} - lv v b - kq + de)
    (hy : y ∈ PG.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y b < x b) (g2' : y d < x d) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v b a c T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, IY, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_g_bd_01 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : PG.BadG v h a b c d) 
    (T' : PG.BadG v b a c d h) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v b {b, a, d} + Ex v b {b, c, h} - Ex v b {b, a, c}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v b {b, d, h}) (cdq : Ex v b {b, d, h} ≤ 0)
    (x0 : x b = lv v b + kq) (x1 : x a = v {b, a} - lv v b + Ex v b {b, a, d} - ga)
    (x2 : x c = v {b, c} - lv v b + Ex v b {b, a, c} - Ex v b {b, a, d} + kq - de)
    (x3 : x d = v {b, d} - lv v b - kq + ga) (x4 : x h = v {b, h} - lv v b - kq + de)
    (hy : y ∈ PG.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y b < x b) (g2' : y d < x d) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v b a c T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, IY, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_g_bd_10 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : PG.BadG v h a b c d) 
    (T' : PG.BadG v b c a h d) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v b {b, c, h} + Ex v b {b, a, d} - Ex v b {b, c, a}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v b {b, h, d}) (cdq : Ex v b {b, h, d} ≤ 0)
    (x0 : x b = lv v b + kq) (x1 : x c = v {b, c} - lv v b + Ex v b {b, c, h} - ga)
    (x2 : x a = v {b, a} - lv v b + Ex v b {b, c, a} - Ex v b {b, c, h} + kq - de)
    (x3 : x h = v {b, h} - lv v b - kq + ga) (x4 : x d = v {b, d} - lv v b - kq + de)
    (hy : y ∈ PG.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y b < x b) (g2' : y d < x d) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v b c a T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, IY, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_g_bd_11 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : PG.BadG v h a b c d) 
    (T' : PG.BadG v b c a d h) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v b {b, c, d} + Ex v b {b, a, h} - Ex v b {b, c, a}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v b {b, d, h}) (cdq : Ex v b {b, d, h} ≤ 0)
    (x0 : x b = lv v b + kq) (x1 : x c = v {b, c} - lv v b + Ex v b {b, c, d} - ga)
    (x2 : x a = v {b, a} - lv v b + Ex v b {b, c, a} - Ex v b {b, c, d} + kq - de)
    (x3 : x d = v {b, d} - lv v b - kq + ga) (x4 : x h = v {b, h} - lv v b - kq + de)
    (hy : y ∈ PG.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y b < x b) (g2' : y d < x d) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v b c a T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, IY, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_g_db_00 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : PG.BadG v h a b c d) 
    (T' : PG.BadG v d a c h b) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v d {d, a, h} + Ex v d {d, c, b} - Ex v d {d, a, c}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v d {d, h, b}) (cdq : Ex v d {d, h, b} ≤ 0)
    (x0 : x d = lv v d + kq) (x1 : x a = v {d, a} - lv v d + Ex v d {d, a, h} - ga)
    (x2 : x c = v {d, c} - lv v d + Ex v d {d, a, c} - Ex v d {d, a, h} + kq - de)
    (x3 : x h = v {d, h} - lv v d - kq + ga) (x4 : x b = v {d, b} - lv v d - kq + de)
    (hy : y ∈ PG.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y d < x d) (g2' : y b < x b) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v d a c T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, IY, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_g_db_01 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : PG.BadG v h a b c d) 
    (T' : PG.BadG v d a c b h) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v d {d, a, b} + Ex v d {d, c, h} - Ex v d {d, a, c}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v d {d, b, h}) (cdq : Ex v d {d, b, h} ≤ 0)
    (x0 : x d = lv v d + kq) (x1 : x a = v {d, a} - lv v d + Ex v d {d, a, b} - ga)
    (x2 : x c = v {d, c} - lv v d + Ex v d {d, a, c} - Ex v d {d, a, b} + kq - de)
    (x3 : x b = v {d, b} - lv v d - kq + ga) (x4 : x h = v {d, h} - lv v d - kq + de)
    (hy : y ∈ PG.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y d < x d) (g2' : y b < x b) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v d a c T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, IY, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_g_db_10 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : PG.BadG v h a b c d) 
    (T' : PG.BadG v d c a h b) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v d {d, c, h} + Ex v d {d, a, b} - Ex v d {d, c, a}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v d {d, h, b}) (cdq : Ex v d {d, h, b} ≤ 0)
    (x0 : x d = lv v d + kq) (x1 : x c = v {d, c} - lv v d + Ex v d {d, c, h} - ga)
    (x2 : x a = v {d, a} - lv v d + Ex v d {d, c, a} - Ex v d {d, c, h} + kq - de)
    (x3 : x h = v {d, h} - lv v d - kq + ga) (x4 : x b = v {d, b} - lv v d - kq + de)
    (hy : y ∈ PG.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y d < x d) (g2' : y b < x b) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v d c a T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, IY, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_g_db_11 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : PG.BadG v h a b c d) 
    (T' : PG.BadG v d c a b h) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v d {d, c, b} + Ex v d {d, a, h} - Ex v d {d, c, a}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v d {d, b, h}) (cdq : Ex v d {d, b, h} ≤ 0)
    (x0 : x d = lv v d + kq) (x1 : x c = v {d, c} - lv v d + Ex v d {d, c, b} - ga)
    (x2 : x a = v {d, a} - lv v d + Ex v d {d, c, a} - Ex v d {d, c, b} + kq - de)
    (x3 : x b = v {d, b} - lv v d - kq + ga) (x4 : x h = v {d, h} - lv v d - kq + de)
    (hy : y ∈ PG.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y d < x d) (g2' : y b < x b) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v d c a T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, IY, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_four_ab_00 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : FL.FourT v h a b c d) 
    (T' : PG.BadG v a c d h b) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v a {a, c, h} + Ex v a {a, d, b} - Ex v a {a, c, d}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v a {a, h, b}) (cdq : Ex v a {a, h, b} ≤ 0)
    (x0 : x a = lv v a + kq) (x1 : x c = v {a, c} - lv v a + Ex v a {a, c, h} - ga)
    (x2 : x d = v {a, d} - lv v a + Ex v a {a, c, d} - Ex v a {a, c, h} + kq - de)
    (x3 : x h = v {a, h} - lv v a - kq + ga) (x4 : x b = v {a, b} - lv v a - kq + de)
    (hy : y ∈ P3.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y a < x a) (g2' : y b < x b) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v a c d T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, ⟨m0Y, IY⟩, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_four_ab_01 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : FL.FourT v h a b c d) 
    (T' : PG.BadG v a c d b h) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v a {a, c, b} + Ex v a {a, d, h} - Ex v a {a, c, d}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v a {a, b, h}) (cdq : Ex v a {a, b, h} ≤ 0)
    (x0 : x a = lv v a + kq) (x1 : x c = v {a, c} - lv v a + Ex v a {a, c, b} - ga)
    (x2 : x d = v {a, d} - lv v a + Ex v a {a, c, d} - Ex v a {a, c, b} + kq - de)
    (x3 : x b = v {a, b} - lv v a - kq + ga) (x4 : x h = v {a, h} - lv v a - kq + de)
    (hy : y ∈ P3.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y a < x a) (g2' : y b < x b) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v a c d T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, ⟨m0Y, IY⟩, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_four_ab_10 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : FL.FourT v h a b c d) 
    (T' : PG.BadG v a d c h b) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v a {a, d, h} + Ex v a {a, c, b} - Ex v a {a, d, c}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v a {a, h, b}) (cdq : Ex v a {a, h, b} ≤ 0)
    (x0 : x a = lv v a + kq) (x1 : x d = v {a, d} - lv v a + Ex v a {a, d, h} - ga)
    (x2 : x c = v {a, c} - lv v a + Ex v a {a, d, c} - Ex v a {a, d, h} + kq - de)
    (x3 : x h = v {a, h} - lv v a - kq + ga) (x4 : x b = v {a, b} - lv v a - kq + de)
    (hy : y ∈ P3.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y a < x a) (g2' : y b < x b) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v a d c T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, ⟨m0Y, IY⟩, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_four_ab_11 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : FL.FourT v h a b c d) 
    (T' : PG.BadG v a d c b h) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v a {a, d, b} + Ex v a {a, c, h} - Ex v a {a, d, c}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v a {a, b, h}) (cdq : Ex v a {a, b, h} ≤ 0)
    (x0 : x a = lv v a + kq) (x1 : x d = v {a, d} - lv v a + Ex v a {a, d, b} - ga)
    (x2 : x c = v {a, c} - lv v a + Ex v a {a, d, c} - Ex v a {a, d, b} + kq - de)
    (x3 : x b = v {a, b} - lv v a - kq + ga) (x4 : x h = v {a, h} - lv v a - kq + de)
    (hy : y ∈ P3.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y a < x a) (g2' : y b < x b) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v a d c T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, ⟨m0Y, IY⟩, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_four_ba_00 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : FL.FourT v h a b c d) 
    (T' : PG.BadG v b c d h a) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v b {b, c, h} + Ex v b {b, d, a} - Ex v b {b, c, d}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v b {b, h, a}) (cdq : Ex v b {b, h, a} ≤ 0)
    (x0 : x b = lv v b + kq) (x1 : x c = v {b, c} - lv v b + Ex v b {b, c, h} - ga)
    (x2 : x d = v {b, d} - lv v b + Ex v b {b, c, d} - Ex v b {b, c, h} + kq - de)
    (x3 : x h = v {b, h} - lv v b - kq + ga) (x4 : x a = v {b, a} - lv v b - kq + de)
    (hy : y ∈ P3.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y b < x b) (g2' : y a < x a) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v b c d T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, ⟨m0Y, IY⟩, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_four_ba_01 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : FL.FourT v h a b c d) 
    (T' : PG.BadG v b c d a h) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v b {b, c, a} + Ex v b {b, d, h} - Ex v b {b, c, d}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v b {b, a, h}) (cdq : Ex v b {b, a, h} ≤ 0)
    (x0 : x b = lv v b + kq) (x1 : x c = v {b, c} - lv v b + Ex v b {b, c, a} - ga)
    (x2 : x d = v {b, d} - lv v b + Ex v b {b, c, d} - Ex v b {b, c, a} + kq - de)
    (x3 : x a = v {b, a} - lv v b - kq + ga) (x4 : x h = v {b, h} - lv v b - kq + de)
    (hy : y ∈ P3.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y b < x b) (g2' : y a < x a) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v b c d T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, ⟨m0Y, IY⟩, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_four_ba_10 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : FL.FourT v h a b c d) 
    (T' : PG.BadG v b d c h a) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v b {b, d, h} + Ex v b {b, c, a} - Ex v b {b, d, c}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v b {b, h, a}) (cdq : Ex v b {b, h, a} ≤ 0)
    (x0 : x b = lv v b + kq) (x1 : x d = v {b, d} - lv v b + Ex v b {b, d, h} - ga)
    (x2 : x c = v {b, c} - lv v b + Ex v b {b, d, c} - Ex v b {b, d, h} + kq - de)
    (x3 : x h = v {b, h} - lv v b - kq + ga) (x4 : x a = v {b, a} - lv v b - kq + de)
    (hy : y ∈ P3.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y b < x b) (g2' : y a < x a) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v b d c T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, ⟨m0Y, IY⟩, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_four_ba_11 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : FL.FourT v h a b c d) 
    (T' : PG.BadG v b d c a h) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v b {b, d, a} + Ex v b {b, c, h} - Ex v b {b, d, c}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v b {b, a, h}) (cdq : Ex v b {b, a, h} ≤ 0)
    (x0 : x b = lv v b + kq) (x1 : x d = v {b, d} - lv v b + Ex v b {b, d, a} - ga)
    (x2 : x c = v {b, c} - lv v b + Ex v b {b, d, c} - Ex v b {b, d, a} + kq - de)
    (x3 : x a = v {b, a} - lv v b - kq + ga) (x4 : x h = v {b, h} - lv v b - kq + de)
    (hy : y ∈ P3.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y b < x b) (g2' : y a < x a) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v b d c T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, ⟨m0Y, IY⟩, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_four_ac_00 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : FL.FourT v h a b c d) 
    (T' : PG.BadG v a b d h c) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v a {a, b, h} + Ex v a {a, d, c} - Ex v a {a, b, d}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v a {a, h, c}) (cdq : Ex v a {a, h, c} ≤ 0)
    (x0 : x a = lv v a + kq) (x1 : x b = v {a, b} - lv v a + Ex v a {a, b, h} - ga)
    (x2 : x d = v {a, d} - lv v a + Ex v a {a, b, d} - Ex v a {a, b, h} + kq - de)
    (x3 : x h = v {a, h} - lv v a - kq + ga) (x4 : x c = v {a, c} - lv v a - kq + de)
    (hy : y ∈ P3.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y a < x a) (g2' : y c < x c) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v a b d T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, ⟨m0Y, IY⟩, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_four_ac_01 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : FL.FourT v h a b c d) 
    (T' : PG.BadG v a b d c h) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v a {a, b, c} + Ex v a {a, d, h} - Ex v a {a, b, d}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v a {a, c, h}) (cdq : Ex v a {a, c, h} ≤ 0)
    (x0 : x a = lv v a + kq) (x1 : x b = v {a, b} - lv v a + Ex v a {a, b, c} - ga)
    (x2 : x d = v {a, d} - lv v a + Ex v a {a, b, d} - Ex v a {a, b, c} + kq - de)
    (x3 : x c = v {a, c} - lv v a - kq + ga) (x4 : x h = v {a, h} - lv v a - kq + de)
    (hy : y ∈ P3.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y a < x a) (g2' : y c < x c) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v a b d T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, ⟨m0Y, IY⟩, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_four_ac_10 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : FL.FourT v h a b c d) 
    (T' : PG.BadG v a d b h c) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v a {a, d, h} + Ex v a {a, b, c} - Ex v a {a, d, b}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v a {a, h, c}) (cdq : Ex v a {a, h, c} ≤ 0)
    (x0 : x a = lv v a + kq) (x1 : x d = v {a, d} - lv v a + Ex v a {a, d, h} - ga)
    (x2 : x b = v {a, b} - lv v a + Ex v a {a, d, b} - Ex v a {a, d, h} + kq - de)
    (x3 : x h = v {a, h} - lv v a - kq + ga) (x4 : x c = v {a, c} - lv v a - kq + de)
    (hy : y ∈ P3.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y a < x a) (g2' : y c < x c) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v a d b T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, ⟨m0Y, IY⟩, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_four_ac_11 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : FL.FourT v h a b c d) 
    (T' : PG.BadG v a d b c h) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v a {a, d, c} + Ex v a {a, b, h} - Ex v a {a, d, b}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v a {a, c, h}) (cdq : Ex v a {a, c, h} ≤ 0)
    (x0 : x a = lv v a + kq) (x1 : x d = v {a, d} - lv v a + Ex v a {a, d, c} - ga)
    (x2 : x b = v {a, b} - lv v a + Ex v a {a, d, b} - Ex v a {a, d, c} + kq - de)
    (x3 : x c = v {a, c} - lv v a - kq + ga) (x4 : x h = v {a, h} - lv v a - kq + de)
    (hy : y ∈ P3.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y a < x a) (g2' : y c < x c) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v a d b T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, ⟨m0Y, IY⟩, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_four_ca_00 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : FL.FourT v h a b c d) 
    (T' : PG.BadG v c b d h a) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v c {c, b, h} + Ex v c {c, d, a} - Ex v c {c, b, d}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v c {c, h, a}) (cdq : Ex v c {c, h, a} ≤ 0)
    (x0 : x c = lv v c + kq) (x1 : x b = v {c, b} - lv v c + Ex v c {c, b, h} - ga)
    (x2 : x d = v {c, d} - lv v c + Ex v c {c, b, d} - Ex v c {c, b, h} + kq - de)
    (x3 : x h = v {c, h} - lv v c - kq + ga) (x4 : x a = v {c, a} - lv v c - kq + de)
    (hy : y ∈ P3.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y c < x c) (g2' : y a < x a) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v c b d T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, ⟨m0Y, IY⟩, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_four_ca_01 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : FL.FourT v h a b c d) 
    (T' : PG.BadG v c b d a h) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v c {c, b, a} + Ex v c {c, d, h} - Ex v c {c, b, d}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v c {c, a, h}) (cdq : Ex v c {c, a, h} ≤ 0)
    (x0 : x c = lv v c + kq) (x1 : x b = v {c, b} - lv v c + Ex v c {c, b, a} - ga)
    (x2 : x d = v {c, d} - lv v c + Ex v c {c, b, d} - Ex v c {c, b, a} + kq - de)
    (x3 : x a = v {c, a} - lv v c - kq + ga) (x4 : x h = v {c, h} - lv v c - kq + de)
    (hy : y ∈ P3.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y c < x c) (g2' : y a < x a) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v c b d T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, ⟨m0Y, IY⟩, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_four_ca_10 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : FL.FourT v h a b c d) 
    (T' : PG.BadG v c d b h a) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v c {c, d, h} + Ex v c {c, b, a} - Ex v c {c, d, b}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v c {c, h, a}) (cdq : Ex v c {c, h, a} ≤ 0)
    (x0 : x c = lv v c + kq) (x1 : x d = v {c, d} - lv v c + Ex v c {c, d, h} - ga)
    (x2 : x b = v {c, b} - lv v c + Ex v c {c, d, b} - Ex v c {c, d, h} + kq - de)
    (x3 : x h = v {c, h} - lv v c - kq + ga) (x4 : x a = v {c, a} - lv v c - kq + de)
    (hy : y ∈ P3.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y c < x c) (g2' : y a < x a) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v c d b T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, ⟨m0Y, IY⟩, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_four_ca_11 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : FL.FourT v h a b c d) 
    (T' : PG.BadG v c d b a h) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v c {c, d, a} + Ex v c {c, b, h} - Ex v c {c, d, b}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v c {c, a, h}) (cdq : Ex v c {c, a, h} ≤ 0)
    (x0 : x c = lv v c + kq) (x1 : x d = v {c, d} - lv v c + Ex v c {c, d, a} - ga)
    (x2 : x b = v {c, b} - lv v c + Ex v c {c, d, b} - Ex v c {c, d, a} + kq - de)
    (x3 : x a = v {c, a} - lv v c - kq + ga) (x4 : x h = v {c, h} - lv v c - kq + de)
    (hy : y ∈ P3.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y c < x c) (g2' : y a < x a) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v c d b T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, ⟨m0Y, IY⟩, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_four_bd_00 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : FL.FourT v h a b c d) 
    (T' : PG.BadG v b a c h d) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v b {b, a, h} + Ex v b {b, c, d} - Ex v b {b, a, c}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v b {b, h, d}) (cdq : Ex v b {b, h, d} ≤ 0)
    (x0 : x b = lv v b + kq) (x1 : x a = v {b, a} - lv v b + Ex v b {b, a, h} - ga)
    (x2 : x c = v {b, c} - lv v b + Ex v b {b, a, c} - Ex v b {b, a, h} + kq - de)
    (x3 : x h = v {b, h} - lv v b - kq + ga) (x4 : x d = v {b, d} - lv v b - kq + de)
    (hy : y ∈ P3.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y b < x b) (g2' : y d < x d) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v b a c T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, ⟨m0Y, IY⟩, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_four_bd_01 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : FL.FourT v h a b c d) 
    (T' : PG.BadG v b a c d h) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v b {b, a, d} + Ex v b {b, c, h} - Ex v b {b, a, c}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v b {b, d, h}) (cdq : Ex v b {b, d, h} ≤ 0)
    (x0 : x b = lv v b + kq) (x1 : x a = v {b, a} - lv v b + Ex v b {b, a, d} - ga)
    (x2 : x c = v {b, c} - lv v b + Ex v b {b, a, c} - Ex v b {b, a, d} + kq - de)
    (x3 : x d = v {b, d} - lv v b - kq + ga) (x4 : x h = v {b, h} - lv v b - kq + de)
    (hy : y ∈ P3.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y b < x b) (g2' : y d < x d) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v b a c T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, ⟨m0Y, IY⟩, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_four_bd_10 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : FL.FourT v h a b c d) 
    (T' : PG.BadG v b c a h d) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v b {b, c, h} + Ex v b {b, a, d} - Ex v b {b, c, a}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v b {b, h, d}) (cdq : Ex v b {b, h, d} ≤ 0)
    (x0 : x b = lv v b + kq) (x1 : x c = v {b, c} - lv v b + Ex v b {b, c, h} - ga)
    (x2 : x a = v {b, a} - lv v b + Ex v b {b, c, a} - Ex v b {b, c, h} + kq - de)
    (x3 : x h = v {b, h} - lv v b - kq + ga) (x4 : x d = v {b, d} - lv v b - kq + de)
    (hy : y ∈ P3.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y b < x b) (g2' : y d < x d) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v b c a T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, ⟨m0Y, IY⟩, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_four_bd_11 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : FL.FourT v h a b c d) 
    (T' : PG.BadG v b c a d h) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v b {b, c, d} + Ex v b {b, a, h} - Ex v b {b, c, a}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v b {b, d, h}) (cdq : Ex v b {b, d, h} ≤ 0)
    (x0 : x b = lv v b + kq) (x1 : x c = v {b, c} - lv v b + Ex v b {b, c, d} - ga)
    (x2 : x a = v {b, a} - lv v b + Ex v b {b, c, a} - Ex v b {b, c, d} + kq - de)
    (x3 : x d = v {b, d} - lv v b - kq + ga) (x4 : x h = v {b, h} - lv v b - kq + de)
    (hy : y ∈ P3.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y b < x b) (g2' : y d < x d) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v b c a T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, ⟨m0Y, IY⟩, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_four_db_00 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : FL.FourT v h a b c d) 
    (T' : PG.BadG v d a c h b) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v d {d, a, h} + Ex v d {d, c, b} - Ex v d {d, a, c}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v d {d, h, b}) (cdq : Ex v d {d, h, b} ≤ 0)
    (x0 : x d = lv v d + kq) (x1 : x a = v {d, a} - lv v d + Ex v d {d, a, h} - ga)
    (x2 : x c = v {d, c} - lv v d + Ex v d {d, a, c} - Ex v d {d, a, h} + kq - de)
    (x3 : x h = v {d, h} - lv v d - kq + ga) (x4 : x b = v {d, b} - lv v d - kq + de)
    (hy : y ∈ P3.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y d < x d) (g2' : y b < x b) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v d a c T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, ⟨m0Y, IY⟩, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_four_db_01 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : FL.FourT v h a b c d) 
    (T' : PG.BadG v d a c b h) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v d {d, a, b} + Ex v d {d, c, h} - Ex v d {d, a, c}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v d {d, b, h}) (cdq : Ex v d {d, b, h} ≤ 0)
    (x0 : x d = lv v d + kq) (x1 : x a = v {d, a} - lv v d + Ex v d {d, a, b} - ga)
    (x2 : x c = v {d, c} - lv v d + Ex v d {d, a, c} - Ex v d {d, a, b} + kq - de)
    (x3 : x b = v {d, b} - lv v d - kq + ga) (x4 : x h = v {d, h} - lv v d - kq + de)
    (hy : y ∈ P3.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y d < x d) (g2' : y b < x b) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v d a c T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, ⟨m0Y, IY⟩, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_four_db_10 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : FL.FourT v h a b c d) 
    (T' : PG.BadG v d c a h b) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v d {d, c, h} + Ex v d {d, a, b} - Ex v d {d, c, a}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v d {d, h, b}) (cdq : Ex v d {d, h, b} ≤ 0)
    (x0 : x d = lv v d + kq) (x1 : x c = v {d, c} - lv v d + Ex v d {d, c, h} - ga)
    (x2 : x a = v {d, a} - lv v d + Ex v d {d, c, a} - Ex v d {d, c, h} + kq - de)
    (x3 : x h = v {d, h} - lv v d - kq + ga) (x4 : x b = v {d, b} - lv v d - kq + de)
    (hy : y ∈ P3.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y d < x d) (g2' : y b < x b) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v d c a T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, ⟨m0Y, IY⟩, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_four_db_11 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : FL.FourT v h a b c d) 
    (T' : PG.BadG v d c a b h) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v d {d, c, b} + Ex v d {d, a, h} - Ex v d {d, c, a}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v d {d, b, h}) (cdq : Ex v d {d, b, h} ≤ 0)
    (x0 : x d = lv v d + kq) (x1 : x c = v {d, c} - lv v d + Ex v d {d, c, b} - ga)
    (x2 : x a = v {d, a} - lv v d + Ex v d {d, c, a} - Ex v d {d, c, b} + kq - de)
    (x3 : x b = v {d, b} - lv v d - kq + ga) (x4 : x h = v {d, h} - lv v d - kq + de)
    (hy : y ∈ P3.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y d < x d) (g2' : y b < x b) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v d c a T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, ⟨m0Y, IY⟩, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_four_cd_00 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : FL.FourT v h a b c d) 
    (T' : PG.BadG v c a b h d) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v c {c, a, h} + Ex v c {c, b, d} - Ex v c {c, a, b}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v c {c, h, d}) (cdq : Ex v c {c, h, d} ≤ 0)
    (x0 : x c = lv v c + kq) (x1 : x a = v {c, a} - lv v c + Ex v c {c, a, h} - ga)
    (x2 : x b = v {c, b} - lv v c + Ex v c {c, a, b} - Ex v c {c, a, h} + kq - de)
    (x3 : x h = v {c, h} - lv v c - kq + ga) (x4 : x d = v {c, d} - lv v c - kq + de)
    (hy : y ∈ P3.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y c < x c) (g2' : y d < x d) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v c a b T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, ⟨m0Y, IY⟩, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_four_cd_01 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : FL.FourT v h a b c d) 
    (T' : PG.BadG v c a b d h) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v c {c, a, d} + Ex v c {c, b, h} - Ex v c {c, a, b}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v c {c, d, h}) (cdq : Ex v c {c, d, h} ≤ 0)
    (x0 : x c = lv v c + kq) (x1 : x a = v {c, a} - lv v c + Ex v c {c, a, d} - ga)
    (x2 : x b = v {c, b} - lv v c + Ex v c {c, a, b} - Ex v c {c, a, d} + kq - de)
    (x3 : x d = v {c, d} - lv v c - kq + ga) (x4 : x h = v {c, h} - lv v c - kq + de)
    (hy : y ∈ P3.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y c < x c) (g2' : y d < x d) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v c a b T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, ⟨m0Y, IY⟩, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_four_cd_10 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : FL.FourT v h a b c d) 
    (T' : PG.BadG v c b a h d) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v c {c, b, h} + Ex v c {c, a, d} - Ex v c {c, b, a}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v c {c, h, d}) (cdq : Ex v c {c, h, d} ≤ 0)
    (x0 : x c = lv v c + kq) (x1 : x b = v {c, b} - lv v c + Ex v c {c, b, h} - ga)
    (x2 : x a = v {c, a} - lv v c + Ex v c {c, b, a} - Ex v c {c, b, h} + kq - de)
    (x3 : x h = v {c, h} - lv v c - kq + ga) (x4 : x d = v {c, d} - lv v c - kq + de)
    (hy : y ∈ P3.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y c < x c) (g2' : y d < x d) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v c b a T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, ⟨m0Y, IY⟩, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_four_cd_11 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : FL.FourT v h a b c d) 
    (T' : PG.BadG v c b a d h) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v c {c, b, d} + Ex v c {c, a, h} - Ex v c {c, b, a}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v c {c, d, h}) (cdq : Ex v c {c, d, h} ≤ 0)
    (x0 : x c = lv v c + kq) (x1 : x b = v {c, b} - lv v c + Ex v c {c, b, d} - ga)
    (x2 : x a = v {c, a} - lv v c + Ex v c {c, b, a} - Ex v c {c, b, d} + kq - de)
    (x3 : x d = v {c, d} - lv v c - kq + ga) (x4 : x h = v {c, h} - lv v c - kq + de)
    (hy : y ∈ P3.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y c < x c) (g2' : y d < x d) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v c b a T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, ⟨m0Y, IY⟩, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_four_dc_00 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : FL.FourT v h a b c d) 
    (T' : PG.BadG v d a b h c) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v d {d, a, h} + Ex v d {d, b, c} - Ex v d {d, a, b}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v d {d, h, c}) (cdq : Ex v d {d, h, c} ≤ 0)
    (x0 : x d = lv v d + kq) (x1 : x a = v {d, a} - lv v d + Ex v d {d, a, h} - ga)
    (x2 : x b = v {d, b} - lv v d + Ex v d {d, a, b} - Ex v d {d, a, h} + kq - de)
    (x3 : x h = v {d, h} - lv v d - kq + ga) (x4 : x c = v {d, c} - lv v d - kq + de)
    (hy : y ∈ P3.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y d < x d) (g2' : y c < x c) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v d a b T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, ⟨m0Y, IY⟩, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_four_dc_01 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : FL.FourT v h a b c d) 
    (T' : PG.BadG v d a b c h) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v d {d, a, c} + Ex v d {d, b, h} - Ex v d {d, a, b}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v d {d, c, h}) (cdq : Ex v d {d, c, h} ≤ 0)
    (x0 : x d = lv v d + kq) (x1 : x a = v {d, a} - lv v d + Ex v d {d, a, c} - ga)
    (x2 : x b = v {d, b} - lv v d + Ex v d {d, a, b} - Ex v d {d, a, c} + kq - de)
    (x3 : x c = v {d, c} - lv v d - kq + ga) (x4 : x h = v {d, h} - lv v d - kq + de)
    (hy : y ∈ P3.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y d < x d) (g2' : y c < x c) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v d a b T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, ⟨m0Y, IY⟩, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_four_dc_10 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : FL.FourT v h a b c d) 
    (T' : PG.BadG v d b a h c) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v d {d, b, h} + Ex v d {d, a, c} - Ex v d {d, b, a}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v d {d, h, c}) (cdq : Ex v d {d, h, c} ≤ 0)
    (x0 : x d = lv v d + kq) (x1 : x b = v {d, b} - lv v d + Ex v d {d, b, h} - ga)
    (x2 : x a = v {d, a} - lv v d + Ex v d {d, b, a} - Ex v d {d, b, h} + kq - de)
    (x3 : x h = v {d, h} - lv v d - kq + ga) (x4 : x c = v {d, c} - lv v d - kq + de)
    (hy : y ∈ P3.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y d < x d) (g2' : y c < x c) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v d b a T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, ⟨m0Y, IY⟩, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_four_dc_11 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : FL.FourT v h a b c d) 
    (T' : PG.BadG v d b a c h) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v d {d, b, c} + Ex v d {d, a, h} - Ex v d {d, b, a}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v d {d, c, h}) (cdq : Ex v d {d, c, h} ≤ 0)
    (x0 : x d = lv v d + kq) (x1 : x b = v {d, b} - lv v d + Ex v d {d, b, c} - ga)
    (x2 : x a = v {d, a} - lv v d + Ex v d {d, b, a} - Ex v d {d, b, c} + kq - de)
    (x3 : x c = v {d, c} - lv v d - kq + ga) (x4 : x h = v {d, h} - lv v d - kq + de)
    (hy : y ∈ P3.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y d < x d) (g2' : y c < x c) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v d b a T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, ⟨m0Y, IY⟩, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_fourG_ab_00 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : FG.FourG v h a b c d) 
    (T' : PG.BadG v a c d h b) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v a {a, c, h} + Ex v a {a, d, b} - Ex v a {a, c, d}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v a {a, h, b}) (cdq : Ex v a {a, h, b} ≤ 0)
    (x0 : x a = lv v a + kq) (x1 : x c = v {a, c} - lv v a + Ex v a {a, c, h} - ga)
    (x2 : x d = v {a, d} - lv v a + Ex v a {a, c, d} - Ex v a {a, c, h} + kq - de)
    (x3 : x h = v {a, h} - lv v a - kq + ga) (x4 : x b = v {a, b} - lv v a - kq + de)
    (hy : y ∈ PG.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y a < x a) (g2' : y b < x b) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
  have lecd := T.lecd
  have e1 := T.bcd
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v a c d T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, IY, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_fourG_ab_01 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : FG.FourG v h a b c d) 
    (T' : PG.BadG v a c d b h) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v a {a, c, b} + Ex v a {a, d, h} - Ex v a {a, c, d}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v a {a, b, h}) (cdq : Ex v a {a, b, h} ≤ 0)
    (x0 : x a = lv v a + kq) (x1 : x c = v {a, c} - lv v a + Ex v a {a, c, b} - ga)
    (x2 : x d = v {a, d} - lv v a + Ex v a {a, c, d} - Ex v a {a, c, b} + kq - de)
    (x3 : x b = v {a, b} - lv v a - kq + ga) (x4 : x h = v {a, h} - lv v a - kq + de)
    (hy : y ∈ PG.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y a < x a) (g2' : y b < x b) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
  have lecd := T.lecd
  have e1 := T.bcd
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v a c d T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, IY, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_fourG_ab_10 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : FG.FourG v h a b c d) 
    (T' : PG.BadG v a d c h b) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v a {a, d, h} + Ex v a {a, c, b} - Ex v a {a, d, c}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v a {a, h, b}) (cdq : Ex v a {a, h, b} ≤ 0)
    (x0 : x a = lv v a + kq) (x1 : x d = v {a, d} - lv v a + Ex v a {a, d, h} - ga)
    (x2 : x c = v {a, c} - lv v a + Ex v a {a, d, c} - Ex v a {a, d, h} + kq - de)
    (x3 : x h = v {a, h} - lv v a - kq + ga) (x4 : x b = v {a, b} - lv v a - kq + de)
    (hy : y ∈ PG.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y a < x a) (g2' : y b < x b) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
  have lecd := T.lecd
  have e1 := T.bcd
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v a d c T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, IY, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_fourG_ab_11 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : FG.FourG v h a b c d) 
    (T' : PG.BadG v a d c b h) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v a {a, d, b} + Ex v a {a, c, h} - Ex v a {a, d, c}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v a {a, b, h}) (cdq : Ex v a {a, b, h} ≤ 0)
    (x0 : x a = lv v a + kq) (x1 : x d = v {a, d} - lv v a + Ex v a {a, d, b} - ga)
    (x2 : x c = v {a, c} - lv v a + Ex v a {a, d, c} - Ex v a {a, d, b} + kq - de)
    (x3 : x b = v {a, b} - lv v a - kq + ga) (x4 : x h = v {a, h} - lv v a - kq + de)
    (hy : y ∈ PG.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y a < x a) (g2' : y b < x b) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
  have lecd := T.lecd
  have e1 := T.bcd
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v a d c T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, IY, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_fourG_ba_00 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : FG.FourG v h a b c d) 
    (T' : PG.BadG v b c d h a) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v b {b, c, h} + Ex v b {b, d, a} - Ex v b {b, c, d}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v b {b, h, a}) (cdq : Ex v b {b, h, a} ≤ 0)
    (x0 : x b = lv v b + kq) (x1 : x c = v {b, c} - lv v b + Ex v b {b, c, h} - ga)
    (x2 : x d = v {b, d} - lv v b + Ex v b {b, c, d} - Ex v b {b, c, h} + kq - de)
    (x3 : x h = v {b, h} - lv v b - kq + ga) (x4 : x a = v {b, a} - lv v b - kq + de)
    (hy : y ∈ PG.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y b < x b) (g2' : y a < x a) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
  have lecd := T.lecd
  have e1 := T.bcd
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v b c d T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, IY, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_fourG_ba_01 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : FG.FourG v h a b c d) 
    (T' : PG.BadG v b c d a h) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v b {b, c, a} + Ex v b {b, d, h} - Ex v b {b, c, d}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v b {b, a, h}) (cdq : Ex v b {b, a, h} ≤ 0)
    (x0 : x b = lv v b + kq) (x1 : x c = v {b, c} - lv v b + Ex v b {b, c, a} - ga)
    (x2 : x d = v {b, d} - lv v b + Ex v b {b, c, d} - Ex v b {b, c, a} + kq - de)
    (x3 : x a = v {b, a} - lv v b - kq + ga) (x4 : x h = v {b, h} - lv v b - kq + de)
    (hy : y ∈ PG.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y b < x b) (g2' : y a < x a) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
  have lecd := T.lecd
  have e1 := T.bcd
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v b c d T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, IY, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_fourG_ba_10 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : FG.FourG v h a b c d) 
    (T' : PG.BadG v b d c h a) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v b {b, d, h} + Ex v b {b, c, a} - Ex v b {b, d, c}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v b {b, h, a}) (cdq : Ex v b {b, h, a} ≤ 0)
    (x0 : x b = lv v b + kq) (x1 : x d = v {b, d} - lv v b + Ex v b {b, d, h} - ga)
    (x2 : x c = v {b, c} - lv v b + Ex v b {b, d, c} - Ex v b {b, d, h} + kq - de)
    (x3 : x h = v {b, h} - lv v b - kq + ga) (x4 : x a = v {b, a} - lv v b - kq + de)
    (hy : y ∈ PG.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y b < x b) (g2' : y a < x a) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
  have lecd := T.lecd
  have e1 := T.bcd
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v b d c T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, IY, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_fourG_ba_11 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : FG.FourG v h a b c d) 
    (T' : PG.BadG v b d c a h) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v b {b, d, a} + Ex v b {b, c, h} - Ex v b {b, d, c}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v b {b, a, h}) (cdq : Ex v b {b, a, h} ≤ 0)
    (x0 : x b = lv v b + kq) (x1 : x d = v {b, d} - lv v b + Ex v b {b, d, a} - ga)
    (x2 : x c = v {b, c} - lv v b + Ex v b {b, d, c} - Ex v b {b, d, a} + kq - de)
    (x3 : x a = v {b, a} - lv v b - kq + ga) (x4 : x h = v {b, h} - lv v b - kq + de)
    (hy : y ∈ PG.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y b < x b) (g2' : y a < x a) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
  have lecd := T.lecd
  have e1 := T.bcd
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v b d c T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, IY, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_fourG_ac_00 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : FG.FourG v h a b c d) 
    (T' : PG.BadG v a b d h c) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v a {a, b, h} + Ex v a {a, d, c} - Ex v a {a, b, d}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v a {a, h, c}) (cdq : Ex v a {a, h, c} ≤ 0)
    (x0 : x a = lv v a + kq) (x1 : x b = v {a, b} - lv v a + Ex v a {a, b, h} - ga)
    (x2 : x d = v {a, d} - lv v a + Ex v a {a, b, d} - Ex v a {a, b, h} + kq - de)
    (x3 : x h = v {a, h} - lv v a - kq + ga) (x4 : x c = v {a, c} - lv v a - kq + de)
    (hy : y ∈ PG.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y a < x a) (g2' : y c < x c) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
  have lecd := T.lecd
  have e1 := T.bcd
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v a b d T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, IY, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_fourG_ac_01 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : FG.FourG v h a b c d) 
    (T' : PG.BadG v a b d c h) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v a {a, b, c} + Ex v a {a, d, h} - Ex v a {a, b, d}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v a {a, c, h}) (cdq : Ex v a {a, c, h} ≤ 0)
    (x0 : x a = lv v a + kq) (x1 : x b = v {a, b} - lv v a + Ex v a {a, b, c} - ga)
    (x2 : x d = v {a, d} - lv v a + Ex v a {a, b, d} - Ex v a {a, b, c} + kq - de)
    (x3 : x c = v {a, c} - lv v a - kq + ga) (x4 : x h = v {a, h} - lv v a - kq + de)
    (hy : y ∈ PG.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y a < x a) (g2' : y c < x c) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
  have lecd := T.lecd
  have e1 := T.bcd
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v a b d T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, IY, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_fourG_ac_10 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : FG.FourG v h a b c d) 
    (T' : PG.BadG v a d b h c) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v a {a, d, h} + Ex v a {a, b, c} - Ex v a {a, d, b}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v a {a, h, c}) (cdq : Ex v a {a, h, c} ≤ 0)
    (x0 : x a = lv v a + kq) (x1 : x d = v {a, d} - lv v a + Ex v a {a, d, h} - ga)
    (x2 : x b = v {a, b} - lv v a + Ex v a {a, d, b} - Ex v a {a, d, h} + kq - de)
    (x3 : x h = v {a, h} - lv v a - kq + ga) (x4 : x c = v {a, c} - lv v a - kq + de)
    (hy : y ∈ PG.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y a < x a) (g2' : y c < x c) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
  have lecd := T.lecd
  have e1 := T.bcd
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v a d b T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, IY, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_fourG_ac_11 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : FG.FourG v h a b c d) 
    (T' : PG.BadG v a d b c h) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v a {a, d, c} + Ex v a {a, b, h} - Ex v a {a, d, b}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v a {a, c, h}) (cdq : Ex v a {a, c, h} ≤ 0)
    (x0 : x a = lv v a + kq) (x1 : x d = v {a, d} - lv v a + Ex v a {a, d, c} - ga)
    (x2 : x b = v {a, b} - lv v a + Ex v a {a, d, b} - Ex v a {a, d, c} + kq - de)
    (x3 : x c = v {a, c} - lv v a - kq + ga) (x4 : x h = v {a, h} - lv v a - kq + de)
    (hy : y ∈ PG.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y a < x a) (g2' : y c < x c) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
  have lecd := T.lecd
  have e1 := T.bcd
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v a d b T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, IY, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_fourG_ca_00 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : FG.FourG v h a b c d) 
    (T' : PG.BadG v c b d h a) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v c {c, b, h} + Ex v c {c, d, a} - Ex v c {c, b, d}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v c {c, h, a}) (cdq : Ex v c {c, h, a} ≤ 0)
    (x0 : x c = lv v c + kq) (x1 : x b = v {c, b} - lv v c + Ex v c {c, b, h} - ga)
    (x2 : x d = v {c, d} - lv v c + Ex v c {c, b, d} - Ex v c {c, b, h} + kq - de)
    (x3 : x h = v {c, h} - lv v c - kq + ga) (x4 : x a = v {c, a} - lv v c - kq + de)
    (hy : y ∈ PG.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y c < x c) (g2' : y a < x a) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
  have lecd := T.lecd
  have e1 := T.bcd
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v c b d T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, IY, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_fourG_ca_01 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : FG.FourG v h a b c d) 
    (T' : PG.BadG v c b d a h) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v c {c, b, a} + Ex v c {c, d, h} - Ex v c {c, b, d}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v c {c, a, h}) (cdq : Ex v c {c, a, h} ≤ 0)
    (x0 : x c = lv v c + kq) (x1 : x b = v {c, b} - lv v c + Ex v c {c, b, a} - ga)
    (x2 : x d = v {c, d} - lv v c + Ex v c {c, b, d} - Ex v c {c, b, a} + kq - de)
    (x3 : x a = v {c, a} - lv v c - kq + ga) (x4 : x h = v {c, h} - lv v c - kq + de)
    (hy : y ∈ PG.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y c < x c) (g2' : y a < x a) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
  have lecd := T.lecd
  have e1 := T.bcd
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v c b d T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, IY, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_fourG_ca_10 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : FG.FourG v h a b c d) 
    (T' : PG.BadG v c d b h a) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v c {c, d, h} + Ex v c {c, b, a} - Ex v c {c, d, b}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v c {c, h, a}) (cdq : Ex v c {c, h, a} ≤ 0)
    (x0 : x c = lv v c + kq) (x1 : x d = v {c, d} - lv v c + Ex v c {c, d, h} - ga)
    (x2 : x b = v {c, b} - lv v c + Ex v c {c, d, b} - Ex v c {c, d, h} + kq - de)
    (x3 : x h = v {c, h} - lv v c - kq + ga) (x4 : x a = v {c, a} - lv v c - kq + de)
    (hy : y ∈ PG.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y c < x c) (g2' : y a < x a) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
  have lecd := T.lecd
  have e1 := T.bcd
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v c d b T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, IY, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_fourG_ca_11 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : FG.FourG v h a b c d) 
    (T' : PG.BadG v c d b a h) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v c {c, d, a} + Ex v c {c, b, h} - Ex v c {c, d, b}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v c {c, a, h}) (cdq : Ex v c {c, a, h} ≤ 0)
    (x0 : x c = lv v c + kq) (x1 : x d = v {c, d} - lv v c + Ex v c {c, d, a} - ga)
    (x2 : x b = v {c, b} - lv v c + Ex v c {c, d, b} - Ex v c {c, d, a} + kq - de)
    (x3 : x a = v {c, a} - lv v c - kq + ga) (x4 : x h = v {c, h} - lv v c - kq + de)
    (hy : y ∈ PG.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y c < x c) (g2' : y a < x a) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
  have lecd := T.lecd
  have e1 := T.bcd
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v c d b T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, IY, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_fourG_bd_00 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : FG.FourG v h a b c d) 
    (T' : PG.BadG v b a c h d) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v b {b, a, h} + Ex v b {b, c, d} - Ex v b {b, a, c}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v b {b, h, d}) (cdq : Ex v b {b, h, d} ≤ 0)
    (x0 : x b = lv v b + kq) (x1 : x a = v {b, a} - lv v b + Ex v b {b, a, h} - ga)
    (x2 : x c = v {b, c} - lv v b + Ex v b {b, a, c} - Ex v b {b, a, h} + kq - de)
    (x3 : x h = v {b, h} - lv v b - kq + ga) (x4 : x d = v {b, d} - lv v b - kq + de)
    (hy : y ∈ PG.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y b < x b) (g2' : y d < x d) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
  have lecd := T.lecd
  have e1 := T.bcd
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v b a c T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, IY, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_fourG_bd_01 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : FG.FourG v h a b c d) 
    (T' : PG.BadG v b a c d h) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v b {b, a, d} + Ex v b {b, c, h} - Ex v b {b, a, c}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v b {b, d, h}) (cdq : Ex v b {b, d, h} ≤ 0)
    (x0 : x b = lv v b + kq) (x1 : x a = v {b, a} - lv v b + Ex v b {b, a, d} - ga)
    (x2 : x c = v {b, c} - lv v b + Ex v b {b, a, c} - Ex v b {b, a, d} + kq - de)
    (x3 : x d = v {b, d} - lv v b - kq + ga) (x4 : x h = v {b, h} - lv v b - kq + de)
    (hy : y ∈ PG.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y b < x b) (g2' : y d < x d) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
  have lecd := T.lecd
  have e1 := T.bcd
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v b a c T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, IY, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_fourG_bd_10 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : FG.FourG v h a b c d) 
    (T' : PG.BadG v b c a h d) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v b {b, c, h} + Ex v b {b, a, d} - Ex v b {b, c, a}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v b {b, h, d}) (cdq : Ex v b {b, h, d} ≤ 0)
    (x0 : x b = lv v b + kq) (x1 : x c = v {b, c} - lv v b + Ex v b {b, c, h} - ga)
    (x2 : x a = v {b, a} - lv v b + Ex v b {b, c, a} - Ex v b {b, c, h} + kq - de)
    (x3 : x h = v {b, h} - lv v b - kq + ga) (x4 : x d = v {b, d} - lv v b - kq + de)
    (hy : y ∈ PG.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y b < x b) (g2' : y d < x d) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
  have lecd := T.lecd
  have e1 := T.bcd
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v b c a T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, IY, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_fourG_bd_11 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : FG.FourG v h a b c d) 
    (T' : PG.BadG v b c a d h) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v b {b, c, d} + Ex v b {b, a, h} - Ex v b {b, c, a}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v b {b, d, h}) (cdq : Ex v b {b, d, h} ≤ 0)
    (x0 : x b = lv v b + kq) (x1 : x c = v {b, c} - lv v b + Ex v b {b, c, d} - ga)
    (x2 : x a = v {b, a} - lv v b + Ex v b {b, c, a} - Ex v b {b, c, d} + kq - de)
    (x3 : x d = v {b, d} - lv v b - kq + ga) (x4 : x h = v {b, h} - lv v b - kq + de)
    (hy : y ∈ PG.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y b < x b) (g2' : y d < x d) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
  have lecd := T.lecd
  have e1 := T.bcd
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v b c a T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, IY, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_fourG_db_00 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : FG.FourG v h a b c d) 
    (T' : PG.BadG v d a c h b) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v d {d, a, h} + Ex v d {d, c, b} - Ex v d {d, a, c}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v d {d, h, b}) (cdq : Ex v d {d, h, b} ≤ 0)
    (x0 : x d = lv v d + kq) (x1 : x a = v {d, a} - lv v d + Ex v d {d, a, h} - ga)
    (x2 : x c = v {d, c} - lv v d + Ex v d {d, a, c} - Ex v d {d, a, h} + kq - de)
    (x3 : x h = v {d, h} - lv v d - kq + ga) (x4 : x b = v {d, b} - lv v d - kq + de)
    (hy : y ∈ PG.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y d < x d) (g2' : y b < x b) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
  have lecd := T.lecd
  have e1 := T.bcd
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v d a c T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, IY, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_fourG_db_01 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : FG.FourG v h a b c d) 
    (T' : PG.BadG v d a c b h) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v d {d, a, b} + Ex v d {d, c, h} - Ex v d {d, a, c}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v d {d, b, h}) (cdq : Ex v d {d, b, h} ≤ 0)
    (x0 : x d = lv v d + kq) (x1 : x a = v {d, a} - lv v d + Ex v d {d, a, b} - ga)
    (x2 : x c = v {d, c} - lv v d + Ex v d {d, a, c} - Ex v d {d, a, b} + kq - de)
    (x3 : x b = v {d, b} - lv v d - kq + ga) (x4 : x h = v {d, h} - lv v d - kq + de)
    (hy : y ∈ PG.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y d < x d) (g2' : y b < x b) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
  have lecd := T.lecd
  have e1 := T.bcd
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v d a c T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, IY, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_fourG_db_10 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : FG.FourG v h a b c d) 
    (T' : PG.BadG v d c a h b) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v d {d, c, h} + Ex v d {d, a, b} - Ex v d {d, c, a}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v d {d, h, b}) (cdq : Ex v d {d, h, b} ≤ 0)
    (x0 : x d = lv v d + kq) (x1 : x c = v {d, c} - lv v d + Ex v d {d, c, h} - ga)
    (x2 : x a = v {d, a} - lv v d + Ex v d {d, c, a} - Ex v d {d, c, h} + kq - de)
    (x3 : x h = v {d, h} - lv v d - kq + ga) (x4 : x b = v {d, b} - lv v d - kq + de)
    (hy : y ∈ PG.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y d < x d) (g2' : y b < x b) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
  have lecd := T.lecd
  have e1 := T.bcd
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v d c a T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, IY, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_fourG_db_11 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : FG.FourG v h a b c d) 
    (T' : PG.BadG v d c a b h) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v d {d, c, b} + Ex v d {d, a, h} - Ex v d {d, c, a}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v d {d, b, h}) (cdq : Ex v d {d, b, h} ≤ 0)
    (x0 : x d = lv v d + kq) (x1 : x c = v {d, c} - lv v d + Ex v d {d, c, b} - ga)
    (x2 : x a = v {d, a} - lv v d + Ex v d {d, c, a} - Ex v d {d, c, b} + kq - de)
    (x3 : x b = v {d, b} - lv v d - kq + ga) (x4 : x h = v {d, h} - lv v d - kq + de)
    (hy : y ∈ PG.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y d < x d) (g2' : y b < x b) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
  have lecd := T.lecd
  have e1 := T.bcd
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v d c a T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, IY, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_fourG_cd_00 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : FG.FourG v h a b c d) 
    (T' : PG.BadG v c a b h d) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v c {c, a, h} + Ex v c {c, b, d} - Ex v c {c, a, b}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v c {c, h, d}) (cdq : Ex v c {c, h, d} ≤ 0)
    (x0 : x c = lv v c + kq) (x1 : x a = v {c, a} - lv v c + Ex v c {c, a, h} - ga)
    (x2 : x b = v {c, b} - lv v c + Ex v c {c, a, b} - Ex v c {c, a, h} + kq - de)
    (x3 : x h = v {c, h} - lv v c - kq + ga) (x4 : x d = v {c, d} - lv v c - kq + de)
    (hy : y ∈ PG.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y c < x c) (g2' : y d < x d) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
  have lecd := T.lecd
  have e1 := T.bcd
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v c a b T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, IY, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_fourG_cd_01 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : FG.FourG v h a b c d) 
    (T' : PG.BadG v c a b d h) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v c {c, a, d} + Ex v c {c, b, h} - Ex v c {c, a, b}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v c {c, d, h}) (cdq : Ex v c {c, d, h} ≤ 0)
    (x0 : x c = lv v c + kq) (x1 : x a = v {c, a} - lv v c + Ex v c {c, a, d} - ga)
    (x2 : x b = v {c, b} - lv v c + Ex v c {c, a, b} - Ex v c {c, a, d} + kq - de)
    (x3 : x d = v {c, d} - lv v c - kq + ga) (x4 : x h = v {c, h} - lv v c - kq + de)
    (hy : y ∈ PG.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y c < x c) (g2' : y d < x d) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
  have lecd := T.lecd
  have e1 := T.bcd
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v c a b T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, IY, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_fourG_cd_10 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : FG.FourG v h a b c d) 
    (T' : PG.BadG v c b a h d) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v c {c, b, h} + Ex v c {c, a, d} - Ex v c {c, b, a}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v c {c, h, d}) (cdq : Ex v c {c, h, d} ≤ 0)
    (x0 : x c = lv v c + kq) (x1 : x b = v {c, b} - lv v c + Ex v c {c, b, h} - ga)
    (x2 : x a = v {c, a} - lv v c + Ex v c {c, b, a} - Ex v c {c, b, h} + kq - de)
    (x3 : x h = v {c, h} - lv v c - kq + ga) (x4 : x d = v {c, d} - lv v c - kq + de)
    (hy : y ∈ PG.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y c < x c) (g2' : y d < x d) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
  have lecd := T.lecd
  have e1 := T.bcd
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v c b a T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, IY, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_fourG_cd_11 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : FG.FourG v h a b c d) 
    (T' : PG.BadG v c b a d h) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v c {c, b, d} + Ex v c {c, a, h} - Ex v c {c, b, a}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v c {c, d, h}) (cdq : Ex v c {c, d, h} ≤ 0)
    (x0 : x c = lv v c + kq) (x1 : x b = v {c, b} - lv v c + Ex v c {c, b, d} - ga)
    (x2 : x a = v {c, a} - lv v c + Ex v c {c, b, a} - Ex v c {c, b, d} + kq - de)
    (x3 : x d = v {c, d} - lv v c - kq + ga) (x4 : x h = v {c, h} - lv v c - kq + de)
    (hy : y ∈ PG.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y c < x c) (g2' : y d < x d) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
  have lecd := T.lecd
  have e1 := T.bcd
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v c b a T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, IY, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_fourG_dc_00 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : FG.FourG v h a b c d) 
    (T' : PG.BadG v d a b h c) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v d {d, a, h} + Ex v d {d, b, c} - Ex v d {d, a, b}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v d {d, h, c}) (cdq : Ex v d {d, h, c} ≤ 0)
    (x0 : x d = lv v d + kq) (x1 : x a = v {d, a} - lv v d + Ex v d {d, a, h} - ga)
    (x2 : x b = v {d, b} - lv v d + Ex v d {d, a, b} - Ex v d {d, a, h} + kq - de)
    (x3 : x h = v {d, h} - lv v d - kq + ga) (x4 : x c = v {d, c} - lv v d - kq + de)
    (hy : y ∈ PG.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y d < x d) (g2' : y c < x c) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
  have lecd := T.lecd
  have e1 := T.bcd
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v d a b T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, IY, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_fourG_dc_01 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : FG.FourG v h a b c d) 
    (T' : PG.BadG v d a b c h) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v d {d, a, c} + Ex v d {d, b, h} - Ex v d {d, a, b}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v d {d, c, h}) (cdq : Ex v d {d, c, h} ≤ 0)
    (x0 : x d = lv v d + kq) (x1 : x a = v {d, a} - lv v d + Ex v d {d, a, c} - ga)
    (x2 : x b = v {d, b} - lv v d + Ex v d {d, a, b} - Ex v d {d, a, c} + kq - de)
    (x3 : x c = v {d, c} - lv v d - kq + ga) (x4 : x h = v {d, h} - lv v d - kq + de)
    (hy : y ∈ PG.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y d < x d) (g2' : y c < x c) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
  have lecd := T.lecd
  have e1 := T.bcd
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v d a b T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, IY, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_fourG_dc_10 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : FG.FourG v h a b c d) 
    (T' : PG.BadG v d b a h c) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v d {d, b, h} + Ex v d {d, a, c} - Ex v d {d, b, a}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v d {d, h, c}) (cdq : Ex v d {d, h, c} ≤ 0)
    (x0 : x d = lv v d + kq) (x1 : x b = v {d, b} - lv v d + Ex v d {d, b, h} - ga)
    (x2 : x a = v {d, a} - lv v d + Ex v d {d, b, a} - Ex v d {d, b, h} + kq - de)
    (x3 : x h = v {d, h} - lv v d - kq + ga) (x4 : x c = v {d, c} - lv v d - kq + de)
    (hy : y ∈ PG.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y d < x d) (g2' : y c < x c) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
  have lecd := T.lecd
  have e1 := T.bcd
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v d b a T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, IY, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

theorem r_fourG_dc_11 (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : FG.FourG v h a b c d) 
    (T' : PG.BadG v d b a c h) {x y : Fin 5 → ℝ} {kq ga de : ℝ}
    (k0q : 0 ≤ kq) (kkq : kq ≤ Ex v d {d, b, c} + Ex v d {d, a, h} - Ex v d {d, b, a}) (gaq : 0 < ga) (deq : 0 < de)
    (sq : ga + de = kq + Ex v d {d, c, h}) (cdq : Ex v d {d, c, h} ≤ 0)
    (x0 : x d = lv v d + kq) (x1 : x b = v {d, b} - lv v d + Ex v d {d, b, c} - ga)
    (x2 : x a = v {d, a} - lv v d + Ex v d {d, b, a} - Ex v d {d, b, c} + kq - de)
    (x3 : x c = v {d, c} - lv v d - kq + ga) (x4 : x h = v {d, h} - lv v d - kq + de)
    (hy : y ∈ PG.Low v h a b c d) (yl : y h < lv v h) (g0 : y h < x h) (g1 : y d < x d) (g2' : y c < x c) : False := by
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
  have e0 := T.bbd
  have le1 := T.le1
  have le2 := T.le2
  have sig := T.sig
  have lecd := T.lecd
  have e1 := T.bcd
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
  obtain ⟨⟨qwa1, qwa2⟩, ⟨qwb1, qwb2⟩, ⟨qwc1, qwc2⟩, ⟨qwd1, qwd2⟩, ⟨qab1, qab2⟩, ⟨qac1, qac2⟩, ⟨qad1, qad2⟩,
    ⟨qbc1, qbc2⟩, ⟨qbd1, qbd2⟩, ⟨qcd1, qcd2⟩, qEab, qEac, qEad, qEbc, qEbd, qEcd, qg1, qf3, qfg, qsab, qsac,
    qsad, qsbc, qsbd, qscd⟩ := reg H T'.nodup
  have qg2 := lv_worst H T'.nodup T'.bab (mx_of v d b a T'.bab fun U hU r => by
    rcases T'.only U hU r with rfl | rfl | rfl
    exacts [le_rfl, T'.le1, T'.le2.trans T'.le1])
  have qle1 := T'.le1
  have qle2 := T'.le2
  have qsig := T'.sig
  have qf4 : ∀ r : Fin 5, v (Finset.univ.erase r) ≤ 18/25 := fun r =>
    (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
  obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, IY, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
  have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
  rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
  all_goals linarith

end VNM.Tops
