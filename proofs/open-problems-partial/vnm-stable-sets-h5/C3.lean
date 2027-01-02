import CH
/-! Theorems 2 and low facts (H5-INTERNAL-BY-HAND-6): no four-set carries a domination between two pieces of `h`,
and Lemma N2. Case splits over the rows of the pieces. -/
namespace VNM.Tops

variable {v : Finset (Fin 5) → ℝ}

set_option maxHeartbeats 20000000
set_option linter.all false
theorem t2_p (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : P3.BadP v h a b c d) 
    {x : Fin 5 → ℝ} (hx : x ∈ P3.U v h a b c d ∪ P3.Low v h a b c d) (hl : lv v h ≤ x h) :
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
  all_goals
    rcases hx with hx | hx
    · obtain ⟨xiX, kX, alX, beX, p1X, p2X, p3X, p4X, p5X, p6X, p7X, p8X, p9X, p10X, p11X⟩ := hx
      have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
      rcases max_cases 0 (beX - (Ex v h {h, a, b} - Ex v h {h, a, c})) with ⟨uX, _⟩ | ⟨uX, _⟩ <;>
        rcases max_cases 0 (alX - (Ex v h {h, a, b} - Ex v h {h, b, d})) with ⟨wX, _⟩ | ⟨wX, _⟩ <;>
        rw [uX, wX] at p6X <;> rw [uX] at p10X <;> rw [wX] at p11X
      all_goals (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try intro _) <;> linarith)
    · obtain ⟨xiX, mX, jaX, jbX, jcX, jdX, mgX, ⟨m0X, IX⟩, p1X, p2X, p3X, p4X, p5X⟩ := hx
      have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
      rcases IX with IX | IX | IX | IX | IX | IX <;> (repeat' obtain ⟨_, IX⟩ := IX)
      all_goals (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try intro _) <;> linarith)

theorem lw_p (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : P3.BadP v h a b c d) 
    {x : Fin 5 → ℝ} (hx : x ∈ P3.Low v h a b c d) (hl : x h ≤ lv v h) :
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
  all_goals
    obtain ⟨xiX, mX, jaX, jbX, jcX, jdX, mgX, ⟨m0X, IX⟩, p1X, p2X, p3X, p4X, p5X⟩ := hx
    have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
    rcases IX with IX | IX | IX | IX | IX | IX <;> (repeat' obtain ⟨_, IX⟩ := IX)
    all_goals (refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith)

theorem t2_g (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : PG.BadG v h a b c d) 
    {x : Fin 5 → ℝ} (hx : x ∈ PG.Upp v h a b c d ∪ PG.Low v h a b c d) (hl : lv v h ≤ x h) :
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
  all_goals
    rcases hx with hx | hx
    · obtain ⟨xiX, kX, alX, beX, gaX, deX, ⟨k0X, a0X, b0X, c0X, d0X, sX, IX⟩, p1X, p2X, p3X, p4X, p5X⟩ := hx
      have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
      rcases IX with ⟨i1X, i2X, i3X, i4X, i5X⟩ | ⟨ksX, IX | IX | IX | IX⟩
      on_goal 1 =>
        rcases max_cases 0 (beX - (Ex v h {h, a, b} - Ex v h {h, a, c})) with ⟨uX, _⟩ | ⟨uX, _⟩ <;>
          rcases max_cases 0 (alX - (Ex v h {h, a, b} - Ex v h {h, b, d})) with ⟨wX, _⟩ | ⟨wX, _⟩ <;>
          rw [uX] at i4X <;> rw [wX] at i5X
      all_goals (try (repeat' obtain ⟨_, IX⟩ := IX))
      all_goals (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try intro _) <;> linarith)
    · obtain ⟨xiX, mX, jaX, jbX, jcX, jdX, mgX, IX, p1X, p2X, p3X, p4X, p5X⟩ := hx
      have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
      rcases IX with IX | IX | IX | IX | IX | IX <;> (repeat' obtain ⟨_, IX⟩ := IX)
      all_goals (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try intro _) <;> linarith)

theorem lw_g (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : PG.BadG v h a b c d) 
    {x : Fin 5 → ℝ} (hx : x ∈ PG.Low v h a b c d) (hl : x h ≤ lv v h) :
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
  all_goals
    obtain ⟨xiX, mX, jaX, jbX, jcX, jdX, mgX, IX, p1X, p2X, p3X, p4X, p5X⟩ := hx
    have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
    rcases IX with IX | IX | IX | IX | IX | IX <;> (repeat' obtain ⟨_, IX⟩ := IX)
    all_goals (refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith)

theorem t2_four (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : FL.FourT v h a b c d) 
    {x : Fin 5 → ℝ} (hx : x ∈ P3.U v h a b c d ∪ P3.Low v h a b c d ∪ ZK v h a b c d) (hl : lv v h ≤ x h) :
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
  all_goals
    rcases hx with (hx | hx) | hx
    · obtain ⟨xiX, kX, alX, beX, p1X, p2X, p3X, p4X, p5X, p6X, p7X, p8X, p9X, p10X, p11X⟩ := hx
      have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
      rcases max_cases 0 (beX - (Ex v h {h, a, b} - Ex v h {h, a, c})) with ⟨uX, _⟩ | ⟨uX, _⟩ <;>
        rcases max_cases 0 (alX - (Ex v h {h, a, b} - Ex v h {h, b, d})) with ⟨wX, _⟩ | ⟨wX, _⟩ <;>
        rw [uX, wX] at p6X <;> rw [uX] at p10X <;> rw [wX] at p11X
      all_goals (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try intro _) <;> linarith)
    · obtain ⟨xiX, mX, jaX, jbX, jcX, jdX, mgX, ⟨m0X, IX⟩, p1X, p2X, p3X, p4X, p5X⟩ := hx
      have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
      rcases IX with IX | IX | IX | IX | IX | IX <;> (repeat' obtain ⟨_, IX⟩ := IX)
      all_goals (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try intro _) <;> linarith)
    · obtain ⟨xiX, p1X, p2X, p3X, p4X, p5X, p6X, p7X, p8X, p9X, p10X, p11X⟩ := hx
      have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
      all_goals (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try intro _) <;> linarith)

theorem lw_four (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : FL.FourT v h a b c d) 
    {x : Fin 5 → ℝ} (hx : x ∈ P3.Low v h a b c d) (hl : x h ≤ lv v h) :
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
  all_goals
    obtain ⟨xiX, mX, jaX, jbX, jcX, jdX, mgX, ⟨m0X, IX⟩, p1X, p2X, p3X, p4X, p5X⟩ := hx
    have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
    rcases IX with IX | IX | IX | IX | IX | IX <;> (repeat' obtain ⟨_, IX⟩ := IX)
    all_goals (refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith)

theorem t2_fourG (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : FG.FourG v h a b c d) 
    {x : Fin 5 → ℝ} (hx : x ∈ FG.Upp4 v h a b c d ∪ PG.Low v h a b c d ∪ ZK v h a b c d) (hl : lv v h ≤ x h) :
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
  all_goals
    rcases hx with (hx | hx) | hx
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
      all_goals (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try intro _) <;> linarith)
    · obtain ⟨xiX, mX, jaX, jbX, jcX, jdX, mgX, IX, p1X, p2X, p3X, p4X, p5X⟩ := hx
      have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
      rcases IX with IX | IX | IX | IX | IX | IX <;> (repeat' obtain ⟨_, IX⟩ := IX)
      all_goals (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try intro _) <;> linarith)
    · obtain ⟨xiX, p1X, p2X, p3X, p4X, p5X, p6X, p7X, p8X, p9X, p10X, p11X⟩ := hx
      have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
      all_goals (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try intro _) <;> linarith)

theorem lw_fourG (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : FG.FourG v h a b c d) 
    {x : Fin 5 → ℝ} (hx : x ∈ PG.Low v h a b c d) (hl : x h ≤ lv v h) :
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
  all_goals
    obtain ⟨xiX, mX, jaX, jbX, jcX, jdX, mgX, IX, p1X, p2X, p3X, p4X, p5X⟩ := hx
    have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
    rcases IX with IX | IX | IX | IX | IX | IX <;> (repeat' obtain ⟨_, IX⟩ := IX)
    all_goals (refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith)

end VNM.Tops
