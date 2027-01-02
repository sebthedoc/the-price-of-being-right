import OH
/-! One player, all coalitions (H5-INTERNAL-BY-HAND-6): no four-set carries a domination between two pieces of `h`,
and Lemma N2. Case splits over the rows of the pieces. -/
namespace VNM.Tops

variable {v : Finset (Fin 5) → ℝ}

set_option maxHeartbeats 20000000
set_option linter.all false
theorem tc_p (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : P3.BadP v h a b c d) 
    {x y : Fin 5 → ℝ} (hx : x ∈ VNM.core v) (hy : y ∈ P3.U v h a b c d ∪ P3.Low v h a b c d) (gh : y h < x h)
    (o : (1 - v (Finset.univ.erase a) ≤ x a ∧ y b < x b ∧ y c < x c ∧ y d < x d) ∨ (1 - v (Finset.univ.erase b) ≤ x b ∧ y a < x a ∧ y c < x c ∧ y d < x d) ∨ (1 - v (Finset.univ.erase c) ≤ x c ∧ y a < x a ∧ y b < x b ∧ y d < x d) ∨ (1 - v (Finset.univ.erase d) ≤ x d ∧ y a < x a ∧ y b < x b ∧ y c < x c)) : False := by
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
  have totX := (sum5 _ n).symm.trans (hx.1.1.trans H.univ)
  obtain ⟨c0X, c1X, c2X, c3X, c4X, c5X, c6X, c7X, c8X, c9X, c10X, c11X, c12X, c13X, c14X, c15X, c16X, c17X, c18X, c19X, c20X, c21X, c22X, c23X, c24X⟩ := core_rows H n hx
  rcases o with ⟨oa, g1a, g2a, g3a⟩ | ⟨ob, g1b, g2b, g3b⟩ | ⟨oc, g1c, g2c, g3c⟩ | ⟨od, g1d, g2d, g3d⟩
  all_goals
    rcases hy with hy | hy
    · obtain ⟨xiY, kY, alY, beY, p1Y, p2Y, p3Y, p4Y, p5Y, p6Y, p7Y, p8Y, p9Y, p10Y, p11Y⟩ := hy
      have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
      rcases max_cases 0 (beY - (Ex v h {h, a, b} - Ex v h {h, a, c})) with ⟨uY, _⟩ | ⟨uY, _⟩ <;>
        rcases max_cases 0 (alY - (Ex v h {h, a, b} - Ex v h {h, b, d})) with ⟨wY, _⟩ | ⟨wY, _⟩ <;>
        rw [uY, wY] at p6Y <;> rw [uY] at p10Y <;> rw [wY] at p11Y
      all_goals linarith
    · obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, ⟨m0Y, IY⟩, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
      have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
      rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
      all_goals linarith

theorem g4_p (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : P3.BadP v h a b c d) 
    {x y : Fin 5 → ℝ} (hx : x ∈ VNM.core v ∨ x ∈ P3.U v h a b c d ∪ P3.Low v h a b c d) (hy : y ∈ P3.U v h a b c d ∪ P3.Low v h a b c d) (yl : y h < lv v h) (gh : y h < x h)
    (o : (Ex v h {h, a, b} ≤ 0 ∧ x h + x a + x b ≤ v {h, a, b} ∧ y a < x a ∧ y b < x b) ∨ (Ex v h {h, a, c} ≤ 0 ∧ x h + x a + x c ≤ v {h, a, c} ∧ y a < x a ∧ y c < x c) ∨ (Ex v h {h, a, d} ≤ 0 ∧ x h + x a + x d ≤ v {h, a, d} ∧ y a < x a ∧ y d < x d) ∨ (Ex v h {h, b, c} ≤ 0 ∧ x h + x b + x c ≤ v {h, b, c} ∧ y b < x b ∧ y c < x c) ∨ (Ex v h {h, b, d} ≤ 0 ∧ x h + x b + x d ≤ v {h, b, d} ∧ y b < x b ∧ y d < x d) ∨ (Ex v h {h, c, d} ≤ 0 ∧ x h + x c + x d ≤ v {h, c, d} ∧ y c < x c ∧ y d < x d)) : False := by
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
  rcases hy with hy | hy
  · obtain ⟨xiY, kY, alY, beY, p1Y, p2Y, p3Y, p4Y, p5Y, p6Y, p7Y, p8Y, p9Y, p10Y, p11Y⟩ := hy
    have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
    rcases max_cases 0 (beY - (Ex v h {h, a, b} - Ex v h {h, a, c})) with ⟨uY, _⟩ | ⟨uY, _⟩ <;>
      rcases max_cases 0 (alY - (Ex v h {h, a, b} - Ex v h {h, b, d})) with ⟨wY, _⟩ | ⟨wY, _⟩ <;>
      rw [uY, wY] at p6Y <;> rw [uY] at p10Y <;> rw [wY] at p11Y
    all_goals (try (exfalso; linarith))
    all_goals
      rcases hx with hx | hx
      · have totX := (sum5 _ n).symm.trans (hx.1.1.trans H.univ)
        obtain ⟨c0X, c1X, c2X, c3X, c4X, c5X, c6X, c7X, c8X, c9X, c10X, c11X, c12X, c13X, c14X, c15X, c16X, c17X, c18X, c19X, c20X, c21X, c22X, c23X, c24X⟩ := core_rows H n hx
        rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
        all_goals linarith
      · rcases hx with hx | hx
        · obtain ⟨xiX, kX, alX, beX, p1X, p2X, p3X, p4X, p5X, p6X, p7X, p8X, p9X, p10X, p11X⟩ := hx
          have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
          rcases max_cases 0 (beX - (Ex v h {h, a, b} - Ex v h {h, a, c})) with ⟨uX, _⟩ | ⟨uX, _⟩ <;>
            rcases max_cases 0 (alX - (Ex v h {h, a, b} - Ex v h {h, b, d})) with ⟨wX, _⟩ | ⟨wX, _⟩ <;>
            rw [uX, wX] at p6X <;> rw [uX] at p10X <;> rw [wX] at p11X
          all_goals
            rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
            all_goals linarith
        · obtain ⟨xiX, mX, jaX, jbX, jcX, jdX, mgX, ⟨m0X, IX⟩, p1X, p2X, p3X, p4X, p5X⟩ := hx
          have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
          rcases IX with IX | IX | IX | IX | IX | IX <;> (repeat' obtain ⟨_, IX⟩ := IX)
          all_goals
            rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
            all_goals linarith
  · obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, ⟨m0Y, IY⟩, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
    have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
    rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
    all_goals (try (exfalso; linarith))
    all_goals
      rcases hx with hx | hx
      · have totX := (sum5 _ n).symm.trans (hx.1.1.trans H.univ)
        obtain ⟨c0X, c1X, c2X, c3X, c4X, c5X, c6X, c7X, c8X, c9X, c10X, c11X, c12X, c13X, c14X, c15X, c16X, c17X, c18X, c19X, c20X, c21X, c22X, c23X, c24X⟩ := core_rows H n hx
        rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
        all_goals linarith
      · rcases hx with hx | hx
        · obtain ⟨xiX, kX, alX, beX, p1X, p2X, p3X, p4X, p5X, p6X, p7X, p8X, p9X, p10X, p11X⟩ := hx
          have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
          rcases max_cases 0 (beX - (Ex v h {h, a, b} - Ex v h {h, a, c})) with ⟨uX, _⟩ | ⟨uX, _⟩ <;>
            rcases max_cases 0 (alX - (Ex v h {h, a, b} - Ex v h {h, b, d})) with ⟨wX, _⟩ | ⟨wX, _⟩ <;>
            rw [uX, wX] at p6X <;> rw [uX] at p10X <;> rw [wX] at p11X
          all_goals
            rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
            all_goals linarith
        · obtain ⟨xiX, mX, jaX, jbX, jcX, jdX, mgX, ⟨m0X, IX⟩, p1X, p2X, p3X, p4X, p5X⟩ := hx
          have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
          rcases IX with IX | IX | IX | IX | IX | IX <;> (repeat' obtain ⟨_, IX⟩ := IX)
          all_goals
            rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
            all_goals linarith

theorem tc_g (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : PG.BadG v h a b c d) 
    {x y : Fin 5 → ℝ} (hx : x ∈ VNM.core v) (hy : y ∈ PG.Upp v h a b c d ∪ PG.Low v h a b c d) (gh : y h < x h)
    (o : (1 - v (Finset.univ.erase a) ≤ x a ∧ y b < x b ∧ y c < x c ∧ y d < x d) ∨ (1 - v (Finset.univ.erase b) ≤ x b ∧ y a < x a ∧ y c < x c ∧ y d < x d) ∨ (1 - v (Finset.univ.erase c) ≤ x c ∧ y a < x a ∧ y b < x b ∧ y d < x d) ∨ (1 - v (Finset.univ.erase d) ≤ x d ∧ y a < x a ∧ y b < x b ∧ y c < x c)) : False := by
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
  have totX := (sum5 _ n).symm.trans (hx.1.1.trans H.univ)
  obtain ⟨c0X, c1X, c2X, c3X, c4X, c5X, c6X, c7X, c8X, c9X, c10X, c11X, c12X, c13X, c14X, c15X, c16X, c17X, c18X, c19X, c20X, c21X, c22X, c23X, c24X⟩ := core_rows H n hx
  rcases o with ⟨oa, g1a, g2a, g3a⟩ | ⟨ob, g1b, g2b, g3b⟩ | ⟨oc, g1c, g2c, g3c⟩ | ⟨od, g1d, g2d, g3d⟩
  all_goals
    rcases hy with hy | hy
    · obtain ⟨xiY, kY, alY, beY, gaY, deY, ⟨k0Y, a0Y, b0Y, c0Y, d0Y, sY, IY⟩, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
      have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
      rcases IY with ⟨i1Y, i2Y, i3Y, i4Y, i5Y⟩ | ⟨ksY, IY | IY | IY | IY⟩
      on_goal 1 =>
        rcases max_cases 0 (beY - (Ex v h {h, a, b} - Ex v h {h, a, c})) with ⟨uY, _⟩ | ⟨uY, _⟩ <;>
          rcases max_cases 0 (alY - (Ex v h {h, a, b} - Ex v h {h, b, d})) with ⟨wY, _⟩ | ⟨wY, _⟩ <;>
          rw [uY] at i4Y <;> rw [wY] at i5Y
      all_goals (try (repeat' obtain ⟨_, IY⟩ := IY))
      all_goals linarith
    · obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, IY, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
      have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
      rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
      all_goals linarith

theorem g4_g (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : PG.BadG v h a b c d) 
    {x y : Fin 5 → ℝ} (hx : x ∈ VNM.core v ∨ x ∈ PG.Upp v h a b c d ∪ PG.Low v h a b c d) (hy : y ∈ PG.Upp v h a b c d ∪ PG.Low v h a b c d) (yl : y h < lv v h) (gh : y h < x h)
    (o : (Ex v h {h, a, b} ≤ 0 ∧ x h + x a + x b ≤ v {h, a, b} ∧ y a < x a ∧ y b < x b) ∨ (Ex v h {h, a, c} ≤ 0 ∧ x h + x a + x c ≤ v {h, a, c} ∧ y a < x a ∧ y c < x c) ∨ (Ex v h {h, a, d} ≤ 0 ∧ x h + x a + x d ≤ v {h, a, d} ∧ y a < x a ∧ y d < x d) ∨ (Ex v h {h, b, c} ≤ 0 ∧ x h + x b + x c ≤ v {h, b, c} ∧ y b < x b ∧ y c < x c) ∨ (Ex v h {h, b, d} ≤ 0 ∧ x h + x b + x d ≤ v {h, b, d} ∧ y b < x b ∧ y d < x d) ∨ (Ex v h {h, c, d} ≤ 0 ∧ x h + x c + x d ≤ v {h, c, d} ∧ y c < x c ∧ y d < x d)) : False := by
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
  rcases hy with hy | hy
  · obtain ⟨xiY, kY, alY, beY, gaY, deY, ⟨k0Y, a0Y, b0Y, c0Y, d0Y, sY, IY⟩, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
    have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
    rcases IY with ⟨i1Y, i2Y, i3Y, i4Y, i5Y⟩ | ⟨ksY, IY | IY | IY | IY⟩
    on_goal 1 =>
      rcases max_cases 0 (beY - (Ex v h {h, a, b} - Ex v h {h, a, c})) with ⟨uY, _⟩ | ⟨uY, _⟩ <;>
        rcases max_cases 0 (alY - (Ex v h {h, a, b} - Ex v h {h, b, d})) with ⟨wY, _⟩ | ⟨wY, _⟩ <;>
        rw [uY] at i4Y <;> rw [wY] at i5Y
    all_goals (try (repeat' obtain ⟨_, IY⟩ := IY))
    all_goals (try (exfalso; linarith))
    all_goals
      rcases hx with hx | hx
      · have totX := (sum5 _ n).symm.trans (hx.1.1.trans H.univ)
        obtain ⟨c0X, c1X, c2X, c3X, c4X, c5X, c6X, c7X, c8X, c9X, c10X, c11X, c12X, c13X, c14X, c15X, c16X, c17X, c18X, c19X, c20X, c21X, c22X, c23X, c24X⟩ := core_rows H n hx
        rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
        all_goals linarith
      · rcases hx with hx | hx
        · obtain ⟨xiX, kX, alX, beX, gaX, deX, ⟨k0X, a0X, b0X, c0X, d0X, sX, IX⟩, p1X, p2X, p3X, p4X, p5X⟩ := hx
          have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
          rcases IX with ⟨i1X, i2X, i3X, i4X, i5X⟩ | ⟨ksX, IX | IX | IX | IX⟩
          on_goal 1 =>
            rcases max_cases 0 (beX - (Ex v h {h, a, b} - Ex v h {h, a, c})) with ⟨uX, _⟩ | ⟨uX, _⟩ <;>
              rcases max_cases 0 (alX - (Ex v h {h, a, b} - Ex v h {h, b, d})) with ⟨wX, _⟩ | ⟨wX, _⟩ <;>
              rw [uX] at i4X <;> rw [wX] at i5X
          all_goals (try (repeat' obtain ⟨_, IX⟩ := IX))
          all_goals
            rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
            all_goals linarith
        · obtain ⟨xiX, mX, jaX, jbX, jcX, jdX, mgX, IX, p1X, p2X, p3X, p4X, p5X⟩ := hx
          have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
          rcases IX with IX | IX | IX | IX | IX | IX <;> (repeat' obtain ⟨_, IX⟩ := IX)
          all_goals
            rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
            all_goals linarith
  · obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, IY, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
    have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
    rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
    all_goals (try (exfalso; linarith))
    all_goals
      rcases hx with hx | hx
      · have totX := (sum5 _ n).symm.trans (hx.1.1.trans H.univ)
        obtain ⟨c0X, c1X, c2X, c3X, c4X, c5X, c6X, c7X, c8X, c9X, c10X, c11X, c12X, c13X, c14X, c15X, c16X, c17X, c18X, c19X, c20X, c21X, c22X, c23X, c24X⟩ := core_rows H n hx
        rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
        all_goals linarith
      · rcases hx with hx | hx
        · obtain ⟨xiX, kX, alX, beX, gaX, deX, ⟨k0X, a0X, b0X, c0X, d0X, sX, IX⟩, p1X, p2X, p3X, p4X, p5X⟩ := hx
          have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
          rcases IX with ⟨i1X, i2X, i3X, i4X, i5X⟩ | ⟨ksX, IX | IX | IX | IX⟩
          on_goal 1 =>
            rcases max_cases 0 (beX - (Ex v h {h, a, b} - Ex v h {h, a, c})) with ⟨uX, _⟩ | ⟨uX, _⟩ <;>
              rcases max_cases 0 (alX - (Ex v h {h, a, b} - Ex v h {h, b, d})) with ⟨wX, _⟩ | ⟨wX, _⟩ <;>
              rw [uX] at i4X <;> rw [wX] at i5X
          all_goals (try (repeat' obtain ⟨_, IX⟩ := IX))
          all_goals
            rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
            all_goals linarith
        · obtain ⟨xiX, mX, jaX, jbX, jcX, jdX, mgX, IX, p1X, p2X, p3X, p4X, p5X⟩ := hx
          have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
          rcases IX with IX | IX | IX | IX | IX | IX <;> (repeat' obtain ⟨_, IX⟩ := IX)
          all_goals
            rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
            all_goals linarith

theorem tc_four (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : FL.FourT v h a b c d) 
    {x y : Fin 5 → ℝ} (hx : x ∈ VNM.core v) (hy : y ∈ P3.U v h a b c d ∪ P3.Low v h a b c d ∪ ZK v h a b c d) (gh : y h < x h)
    (o : (1 - v (Finset.univ.erase a) ≤ x a ∧ y b < x b ∧ y c < x c ∧ y d < x d) ∨ (1 - v (Finset.univ.erase b) ≤ x b ∧ y a < x a ∧ y c < x c ∧ y d < x d) ∨ (1 - v (Finset.univ.erase c) ≤ x c ∧ y a < x a ∧ y b < x b ∧ y d < x d) ∨ (1 - v (Finset.univ.erase d) ≤ x d ∧ y a < x a ∧ y b < x b ∧ y c < x c)) : False := by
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
  have totX := (sum5 _ n).symm.trans (hx.1.1.trans H.univ)
  obtain ⟨c0X, c1X, c2X, c3X, c4X, c5X, c6X, c7X, c8X, c9X, c10X, c11X, c12X, c13X, c14X, c15X, c16X, c17X, c18X, c19X, c20X, c21X, c22X, c23X, c24X⟩ := core_rows H n hx
  rcases o with ⟨oa, g1a, g2a, g3a⟩ | ⟨ob, g1b, g2b, g3b⟩ | ⟨oc, g1c, g2c, g3c⟩ | ⟨od, g1d, g2d, g3d⟩
  all_goals
    rcases hy with (hy | hy) | hy
    · obtain ⟨xiY, kY, alY, beY, p1Y, p2Y, p3Y, p4Y, p5Y, p6Y, p7Y, p8Y, p9Y, p10Y, p11Y⟩ := hy
      have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
      rcases max_cases 0 (beY - (Ex v h {h, a, b} - Ex v h {h, a, c})) with ⟨uY, _⟩ | ⟨uY, _⟩ <;>
        rcases max_cases 0 (alY - (Ex v h {h, a, b} - Ex v h {h, b, d})) with ⟨wY, _⟩ | ⟨wY, _⟩ <;>
        rw [uY, wY] at p6Y <;> rw [uY] at p10Y <;> rw [wY] at p11Y
      all_goals linarith
    · obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, ⟨m0Y, IY⟩, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
      have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
      rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
      all_goals linarith
    · obtain ⟨xiY, p1Y, p2Y, p3Y, p4Y, p5Y, p6Y, p7Y, p8Y, p9Y, p10Y, p11Y⟩ := hy
      have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
      all_goals linarith

theorem g4_four (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : FL.FourT v h a b c d) 
    {x y : Fin 5 → ℝ} (hx : x ∈ VNM.core v ∨ x ∈ P3.U v h a b c d ∪ P3.Low v h a b c d ∪ ZK v h a b c d) (hy : y ∈ P3.U v h a b c d ∪ P3.Low v h a b c d ∪ ZK v h a b c d) (yl : y h < lv v h) (gh : y h < x h)
    (o : (Ex v h {h, a, b} ≤ 0 ∧ x h + x a + x b ≤ v {h, a, b} ∧ y a < x a ∧ y b < x b) ∨ (Ex v h {h, a, c} ≤ 0 ∧ x h + x a + x c ≤ v {h, a, c} ∧ y a < x a ∧ y c < x c) ∨ (Ex v h {h, a, d} ≤ 0 ∧ x h + x a + x d ≤ v {h, a, d} ∧ y a < x a ∧ y d < x d) ∨ (Ex v h {h, b, c} ≤ 0 ∧ x h + x b + x c ≤ v {h, b, c} ∧ y b < x b ∧ y c < x c) ∨ (Ex v h {h, b, d} ≤ 0 ∧ x h + x b + x d ≤ v {h, b, d} ∧ y b < x b ∧ y d < x d) ∨ (Ex v h {h, c, d} ≤ 0 ∧ x h + x c + x d ≤ v {h, c, d} ∧ y c < x c ∧ y d < x d)) : False := by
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
  rcases hy with (hy | hy) | hy
  · obtain ⟨xiY, kY, alY, beY, p1Y, p2Y, p3Y, p4Y, p5Y, p6Y, p7Y, p8Y, p9Y, p10Y, p11Y⟩ := hy
    have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
    rcases max_cases 0 (beY - (Ex v h {h, a, b} - Ex v h {h, a, c})) with ⟨uY, _⟩ | ⟨uY, _⟩ <;>
      rcases max_cases 0 (alY - (Ex v h {h, a, b} - Ex v h {h, b, d})) with ⟨wY, _⟩ | ⟨wY, _⟩ <;>
      rw [uY, wY] at p6Y <;> rw [uY] at p10Y <;> rw [wY] at p11Y
    all_goals (try (exfalso; linarith))
    all_goals
      rcases hx with hx | hx
      · have totX := (sum5 _ n).symm.trans (hx.1.1.trans H.univ)
        obtain ⟨c0X, c1X, c2X, c3X, c4X, c5X, c6X, c7X, c8X, c9X, c10X, c11X, c12X, c13X, c14X, c15X, c16X, c17X, c18X, c19X, c20X, c21X, c22X, c23X, c24X⟩ := core_rows H n hx
        rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
        all_goals linarith
      · rcases hx with (hx | hx) | hx
        · obtain ⟨xiX, kX, alX, beX, p1X, p2X, p3X, p4X, p5X, p6X, p7X, p8X, p9X, p10X, p11X⟩ := hx
          have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
          rcases max_cases 0 (beX - (Ex v h {h, a, b} - Ex v h {h, a, c})) with ⟨uX, _⟩ | ⟨uX, _⟩ <;>
            rcases max_cases 0 (alX - (Ex v h {h, a, b} - Ex v h {h, b, d})) with ⟨wX, _⟩ | ⟨wX, _⟩ <;>
            rw [uX, wX] at p6X <;> rw [uX] at p10X <;> rw [wX] at p11X
          all_goals
            rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
            all_goals linarith
        · obtain ⟨xiX, mX, jaX, jbX, jcX, jdX, mgX, ⟨m0X, IX⟩, p1X, p2X, p3X, p4X, p5X⟩ := hx
          have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
          rcases IX with IX | IX | IX | IX | IX | IX <;> (repeat' obtain ⟨_, IX⟩ := IX)
          all_goals
            rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
            all_goals linarith
        · obtain ⟨xiX, p1X, p2X, p3X, p4X, p5X, p6X, p7X, p8X, p9X, p10X, p11X⟩ := hx
          have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
          all_goals
            rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
            all_goals linarith
  · obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, ⟨m0Y, IY⟩, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
    have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
    rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
    all_goals (try (exfalso; linarith))
    all_goals
      rcases hx with hx | hx
      · have totX := (sum5 _ n).symm.trans (hx.1.1.trans H.univ)
        obtain ⟨c0X, c1X, c2X, c3X, c4X, c5X, c6X, c7X, c8X, c9X, c10X, c11X, c12X, c13X, c14X, c15X, c16X, c17X, c18X, c19X, c20X, c21X, c22X, c23X, c24X⟩ := core_rows H n hx
        rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
        all_goals linarith
      · rcases hx with (hx | hx) | hx
        · obtain ⟨xiX, kX, alX, beX, p1X, p2X, p3X, p4X, p5X, p6X, p7X, p8X, p9X, p10X, p11X⟩ := hx
          have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
          rcases max_cases 0 (beX - (Ex v h {h, a, b} - Ex v h {h, a, c})) with ⟨uX, _⟩ | ⟨uX, _⟩ <;>
            rcases max_cases 0 (alX - (Ex v h {h, a, b} - Ex v h {h, b, d})) with ⟨wX, _⟩ | ⟨wX, _⟩ <;>
            rw [uX, wX] at p6X <;> rw [uX] at p10X <;> rw [wX] at p11X
          all_goals
            rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
            all_goals linarith
        · obtain ⟨xiX, mX, jaX, jbX, jcX, jdX, mgX, ⟨m0X, IX⟩, p1X, p2X, p3X, p4X, p5X⟩ := hx
          have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
          rcases IX with IX | IX | IX | IX | IX | IX <;> (repeat' obtain ⟨_, IX⟩ := IX)
          all_goals
            rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
            all_goals linarith
        · obtain ⟨xiX, p1X, p2X, p3X, p4X, p5X, p6X, p7X, p8X, p9X, p10X, p11X⟩ := hx
          have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
          all_goals
            rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
            all_goals linarith
  · obtain ⟨xiY, p1Y, p2Y, p3Y, p4Y, p5Y, p6Y, p7Y, p8Y, p9Y, p10Y, p11Y⟩ := hy
    have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
    all_goals (try (exfalso; linarith))
    all_goals
      rcases hx with hx | hx
      · have totX := (sum5 _ n).symm.trans (hx.1.1.trans H.univ)
        obtain ⟨c0X, c1X, c2X, c3X, c4X, c5X, c6X, c7X, c8X, c9X, c10X, c11X, c12X, c13X, c14X, c15X, c16X, c17X, c18X, c19X, c20X, c21X, c22X, c23X, c24X⟩ := core_rows H n hx
        rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
        all_goals linarith
      · rcases hx with (hx | hx) | hx
        · obtain ⟨xiX, kX, alX, beX, p1X, p2X, p3X, p4X, p5X, p6X, p7X, p8X, p9X, p10X, p11X⟩ := hx
          have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
          rcases max_cases 0 (beX - (Ex v h {h, a, b} - Ex v h {h, a, c})) with ⟨uX, _⟩ | ⟨uX, _⟩ <;>
            rcases max_cases 0 (alX - (Ex v h {h, a, b} - Ex v h {h, b, d})) with ⟨wX, _⟩ | ⟨wX, _⟩ <;>
            rw [uX, wX] at p6X <;> rw [uX] at p10X <;> rw [wX] at p11X
          all_goals
            rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
            all_goals linarith
        · obtain ⟨xiX, mX, jaX, jbX, jcX, jdX, mgX, ⟨m0X, IX⟩, p1X, p2X, p3X, p4X, p5X⟩ := hx
          have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
          rcases IX with IX | IX | IX | IX | IX | IX <;> (repeat' obtain ⟨_, IX⟩ := IX)
          all_goals
            rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
            all_goals linarith
        · obtain ⟨xiX, p1X, p2X, p3X, p4X, p5X, p6X, p7X, p8X, p9X, p10X, p11X⟩ := hx
          have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
          all_goals
            rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
            all_goals linarith

theorem tc_fourG (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : FG.FourG v h a b c d) 
    {x y : Fin 5 → ℝ} (hx : x ∈ VNM.core v) (hy : y ∈ FG.Upp4 v h a b c d ∪ PG.Low v h a b c d ∪ ZK v h a b c d) (gh : y h < x h)
    (o : (1 - v (Finset.univ.erase a) ≤ x a ∧ y b < x b ∧ y c < x c ∧ y d < x d) ∨ (1 - v (Finset.univ.erase b) ≤ x b ∧ y a < x a ∧ y c < x c ∧ y d < x d) ∨ (1 - v (Finset.univ.erase c) ≤ x c ∧ y a < x a ∧ y b < x b ∧ y d < x d) ∨ (1 - v (Finset.univ.erase d) ≤ x d ∧ y a < x a ∧ y b < x b ∧ y c < x c)) : False := by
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
  have totX := (sum5 _ n).symm.trans (hx.1.1.trans H.univ)
  obtain ⟨c0X, c1X, c2X, c3X, c4X, c5X, c6X, c7X, c8X, c9X, c10X, c11X, c12X, c13X, c14X, c15X, c16X, c17X, c18X, c19X, c20X, c21X, c22X, c23X, c24X⟩ := core_rows H n hx
  rcases o with ⟨oa, g1a, g2a, g3a⟩ | ⟨ob, g1b, g2b, g3b⟩ | ⟨oc, g1c, g2c, g3c⟩ | ⟨od, g1d, g2d, g3d⟩
  all_goals
    rcases hy with (hy | hy) | hy
    · obtain ⟨xiY, kY, alY, beY, gaY, deY, IY, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
      have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
      rcases IY with IY | FY
      on_goal 2 => repeat' obtain ⟨_, FY⟩ := FY
      on_goal 1 =>
        obtain ⟨k0Y, a0Y, b0Y, c0Y, d0Y, sY, IY⟩ := IY
        rcases IY with ⟨i1Y, i2Y, i3Y, i4Y, i5Y⟩ | ⟨ksY, IY | IY | IY | IY⟩
        on_goal 1 =>
          rcases max_cases 0 (beY - (Ex v h {h, a, b} - Ex v h {h, a, c})) with ⟨uY, _⟩ | ⟨uY, _⟩ <;>
            rcases max_cases 0 (alY - (Ex v h {h, a, b} - Ex v h {h, b, d})) with ⟨wY, _⟩ | ⟨wY, _⟩ <;>
            rw [uY] at i4Y <;> rw [wY] at i5Y
        all_goals (try (repeat' obtain ⟨_, IY⟩ := IY))
      all_goals linarith
    · obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, IY, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
      have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
      rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
      all_goals linarith
    · obtain ⟨xiY, p1Y, p2Y, p3Y, p4Y, p5Y, p6Y, p7Y, p8Y, p9Y, p10Y, p11Y⟩ := hy
      have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
      all_goals linarith

theorem g4_fourG (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : FG.FourG v h a b c d) 
    {x y : Fin 5 → ℝ} (hx : x ∈ VNM.core v ∨ x ∈ FG.Upp4 v h a b c d ∪ PG.Low v h a b c d ∪ ZK v h a b c d) (hy : y ∈ FG.Upp4 v h a b c d ∪ PG.Low v h a b c d ∪ ZK v h a b c d) (yl : y h < lv v h) (gh : y h < x h)
    (o : (Ex v h {h, a, b} ≤ 0 ∧ x h + x a + x b ≤ v {h, a, b} ∧ y a < x a ∧ y b < x b) ∨ (Ex v h {h, a, c} ≤ 0 ∧ x h + x a + x c ≤ v {h, a, c} ∧ y a < x a ∧ y c < x c) ∨ (Ex v h {h, a, d} ≤ 0 ∧ x h + x a + x d ≤ v {h, a, d} ∧ y a < x a ∧ y d < x d) ∨ (Ex v h {h, b, c} ≤ 0 ∧ x h + x b + x c ≤ v {h, b, c} ∧ y b < x b ∧ y c < x c) ∨ (Ex v h {h, b, d} ≤ 0 ∧ x h + x b + x d ≤ v {h, b, d} ∧ y b < x b ∧ y d < x d) ∨ (Ex v h {h, c, d} ≤ 0 ∧ x h + x c + x d ≤ v {h, c, d} ∧ y c < x c ∧ y d < x d)) : False := by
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
  rcases hy with (hy | hy) | hy
  · obtain ⟨xiY, kY, alY, beY, gaY, deY, IY, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
    have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
    rcases IY with IY | FY
    on_goal 2 => repeat' obtain ⟨_, FY⟩ := FY
    on_goal 1 =>
      obtain ⟨k0Y, a0Y, b0Y, c0Y, d0Y, sY, IY⟩ := IY
      rcases IY with ⟨i1Y, i2Y, i3Y, i4Y, i5Y⟩ | ⟨ksY, IY | IY | IY | IY⟩
      on_goal 1 =>
        rcases max_cases 0 (beY - (Ex v h {h, a, b} - Ex v h {h, a, c})) with ⟨uY, _⟩ | ⟨uY, _⟩ <;>
          rcases max_cases 0 (alY - (Ex v h {h, a, b} - Ex v h {h, b, d})) with ⟨wY, _⟩ | ⟨wY, _⟩ <;>
          rw [uY] at i4Y <;> rw [wY] at i5Y
      all_goals (try (repeat' obtain ⟨_, IY⟩ := IY))
    all_goals (try (exfalso; linarith))
    all_goals
      rcases hx with hx | hx
      · have totX := (sum5 _ n).symm.trans (hx.1.1.trans H.univ)
        obtain ⟨c0X, c1X, c2X, c3X, c4X, c5X, c6X, c7X, c8X, c9X, c10X, c11X, c12X, c13X, c14X, c15X, c16X, c17X, c18X, c19X, c20X, c21X, c22X, c23X, c24X⟩ := core_rows H n hx
        rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
        all_goals linarith
      · rcases hx with (hx | hx) | hx
        · obtain ⟨xiX, kX, alX, beX, gaX, deX, IX, p1X, p2X, p3X, p4X, p5X⟩ := hx
          have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
          rcases IX with IX | FX
          on_goal 2 => repeat' obtain ⟨_, FX⟩ := FX
          on_goal 1 =>
            obtain ⟨k0X, a0X, b0X, c0X, d0X, sX, IX⟩ := IX
            rcases IX with ⟨i1X, i2X, i3X, i4X, i5X⟩ | ⟨ksX, IX | IX | IX | IX⟩
            on_goal 1 =>
              rcases max_cases 0 (beX - (Ex v h {h, a, b} - Ex v h {h, a, c})) with ⟨uX, _⟩ | ⟨uX, _⟩ <;>
                rcases max_cases 0 (alX - (Ex v h {h, a, b} - Ex v h {h, b, d})) with ⟨wX, _⟩ | ⟨wX, _⟩ <;>
                rw [uX] at i4X <;> rw [wX] at i5X
            all_goals (try (repeat' obtain ⟨_, IX⟩ := IX))
          all_goals
            rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
            all_goals linarith
        · obtain ⟨xiX, mX, jaX, jbX, jcX, jdX, mgX, IX, p1X, p2X, p3X, p4X, p5X⟩ := hx
          have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
          rcases IX with IX | IX | IX | IX | IX | IX <;> (repeat' obtain ⟨_, IX⟩ := IX)
          all_goals
            rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
            all_goals linarith
        · obtain ⟨xiX, p1X, p2X, p3X, p4X, p5X, p6X, p7X, p8X, p9X, p10X, p11X⟩ := hx
          have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
          all_goals
            rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
            all_goals linarith
  · obtain ⟨xiY, mY, jaY, jbY, jcY, jdY, mgY, IY, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
    have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
    rcases IY with IY | IY | IY | IY | IY | IY <;> (repeat' obtain ⟨_, IY⟩ := IY)
    all_goals (try (exfalso; linarith))
    all_goals
      rcases hx with hx | hx
      · have totX := (sum5 _ n).symm.trans (hx.1.1.trans H.univ)
        obtain ⟨c0X, c1X, c2X, c3X, c4X, c5X, c6X, c7X, c8X, c9X, c10X, c11X, c12X, c13X, c14X, c15X, c16X, c17X, c18X, c19X, c20X, c21X, c22X, c23X, c24X⟩ := core_rows H n hx
        rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
        all_goals linarith
      · rcases hx with (hx | hx) | hx
        · obtain ⟨xiX, kX, alX, beX, gaX, deX, IX, p1X, p2X, p3X, p4X, p5X⟩ := hx
          have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
          rcases IX with IX | FX
          on_goal 2 => repeat' obtain ⟨_, FX⟩ := FX
          on_goal 1 =>
            obtain ⟨k0X, a0X, b0X, c0X, d0X, sX, IX⟩ := IX
            rcases IX with ⟨i1X, i2X, i3X, i4X, i5X⟩ | ⟨ksX, IX | IX | IX | IX⟩
            on_goal 1 =>
              rcases max_cases 0 (beX - (Ex v h {h, a, b} - Ex v h {h, a, c})) with ⟨uX, _⟩ | ⟨uX, _⟩ <;>
                rcases max_cases 0 (alX - (Ex v h {h, a, b} - Ex v h {h, b, d})) with ⟨wX, _⟩ | ⟨wX, _⟩ <;>
                rw [uX] at i4X <;> rw [wX] at i5X
            all_goals (try (repeat' obtain ⟨_, IX⟩ := IX))
          all_goals
            rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
            all_goals linarith
        · obtain ⟨xiX, mX, jaX, jbX, jcX, jdX, mgX, IX, p1X, p2X, p3X, p4X, p5X⟩ := hx
          have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
          rcases IX with IX | IX | IX | IX | IX | IX <;> (repeat' obtain ⟨_, IX⟩ := IX)
          all_goals
            rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
            all_goals linarith
        · obtain ⟨xiX, p1X, p2X, p3X, p4X, p5X, p6X, p7X, p8X, p9X, p10X, p11X⟩ := hx
          have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
          all_goals
            rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
            all_goals linarith
  · obtain ⟨xiY, p1Y, p2Y, p3Y, p4Y, p5Y, p6Y, p7Y, p8Y, p9Y, p10Y, p11Y⟩ := hy
    have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
    all_goals (try (exfalso; linarith))
    all_goals
      rcases hx with hx | hx
      · have totX := (sum5 _ n).symm.trans (hx.1.1.trans H.univ)
        obtain ⟨c0X, c1X, c2X, c3X, c4X, c5X, c6X, c7X, c8X, c9X, c10X, c11X, c12X, c13X, c14X, c15X, c16X, c17X, c18X, c19X, c20X, c21X, c22X, c23X, c24X⟩ := core_rows H n hx
        rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
        all_goals linarith
      · rcases hx with (hx | hx) | hx
        · obtain ⟨xiX, kX, alX, beX, gaX, deX, IX, p1X, p2X, p3X, p4X, p5X⟩ := hx
          have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
          rcases IX with IX | FX
          on_goal 2 => repeat' obtain ⟨_, FX⟩ := FX
          on_goal 1 =>
            obtain ⟨k0X, a0X, b0X, c0X, d0X, sX, IX⟩ := IX
            rcases IX with ⟨i1X, i2X, i3X, i4X, i5X⟩ | ⟨ksX, IX | IX | IX | IX⟩
            on_goal 1 =>
              rcases max_cases 0 (beX - (Ex v h {h, a, b} - Ex v h {h, a, c})) with ⟨uX, _⟩ | ⟨uX, _⟩ <;>
                rcases max_cases 0 (alX - (Ex v h {h, a, b} - Ex v h {h, b, d})) with ⟨wX, _⟩ | ⟨wX, _⟩ <;>
                rw [uX] at i4X <;> rw [wX] at i5X
            all_goals (try (repeat' obtain ⟨_, IX⟩ := IX))
          all_goals
            rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
            all_goals linarith
        · obtain ⟨xiX, mX, jaX, jbX, jcX, jdX, mgX, IX, p1X, p2X, p3X, p4X, p5X⟩ := hx
          have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
          rcases IX with IX | IX | IX | IX | IX | IX <;> (repeat' obtain ⟨_, IX⟩ := IX)
          all_goals
            rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
            all_goals linarith
        · obtain ⟨xiX, p1X, p2X, p3X, p4X, p5X, p6X, p7X, p8X, p9X, p10X, p11X⟩ := hx
          have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
          all_goals
            rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
            all_goals linarith

end VNM.Tops
