import TwoK
import CH
/-! Theorem U table (H5-INTERNAL-BY-HAND-6): no four-set carries a domination between two pieces of `h`,
and Lemma N2. Case splits over the rows of the pieces. -/
namespace VNM.Tops

variable {v : Finset (Fin 5) → ℝ}

set_option maxHeartbeats 20000000
set_option linter.all false
theorem tu_none (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (n : [h, a, b, c, d].Nodup)
    (g : ∀ U ∈ tri h, Ex v h U ≤ 0)
    {x : Fin 5 → ℝ} (hx : x ∈ Seg' v h a) (hl : lv v h ≤ x h) :
    (Ex v h {h, a, b} ≤ 0 → x h + x a + x b ≤ v {h, a, b} → x h + x a ≤ v {h, a} ∧ x h + x b ≤ v {h, b}) ∧ (Ex v h {h, a, c} ≤ 0 → x h + x a + x c ≤ v {h, a, c} → x h + x a ≤ v {h, a} ∧ x h + x c ≤ v {h, c}) ∧ (Ex v h {h, a, d} ≤ 0 → x h + x a + x d ≤ v {h, a, d} → x h + x a ≤ v {h, a} ∧ x h + x d ≤ v {h, d}) ∧ (Ex v h {h, b, c} ≤ 0 → x h + x b + x c ≤ v {h, b, c} → x h + x b ≤ v {h, b} ∧ x h + x c ≤ v {h, c}) ∧ (Ex v h {h, b, d} ≤ 0 → x h + x b + x d ≤ v {h, b, d} → x h + x b ≤ v {h, b} ∧ x h + x d ≤ v {h, d}) ∧ (Ex v h {h, c, d} ≤ 0 → x h + x c + x d ≤ v {h, c, d} → x h + x c ≤ v {h, c} ∧ x h + x d ≤ v {h, d}) := by
  have l := lv_of_good g
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have R := reg H n
  obtain ⟨⟨wa1, wa2⟩, ⟨wb1, wb2⟩, ⟨wc1, wc2⟩, ⟨wd1, wd2⟩, ⟨ab1, ab2⟩, ⟨ac1, ac2⟩, ⟨ad1, ad2⟩,
    ⟨bc1, bc2⟩, ⟨bd1, bd2⟩, ⟨cd1, cd2⟩, Eab, Eac, Ead, Ebc, Ebd, Ecd, g1, f3, fg, sab, sac,
    sad, sbc, sbd, scd⟩ := R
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
    obtain ⟨xiX, p1X, p2X⟩ := hx
    have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
    have z0X := xiX.2 h
    rw [H.single] at z0X
    have ubX := p2X b (Ne.symm hb) (Ne.symm ab)
    have ucX := p2X c (Ne.symm hc) (Ne.symm ac)
    have udX := p2X d (Ne.symm hd) (Ne.symm ad)
    all_goals (refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro _ _) <;> refine ⟨?_, ?_⟩ <;> linarith)

theorem tu_one (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : TypeA v h a b c d) 
    {x : Fin 5 → ℝ} (hx : x ∈ ArmA v h a b c d) (hl : lv v h ≤ x h) :
    (Ex v h {h, a, b} ≤ 0 → x h + x a + x b ≤ v {h, a, b} → x h + x a ≤ v {h, a} ∧ x h + x b ≤ v {h, b}) ∧ (Ex v h {h, a, c} ≤ 0 → x h + x a + x c ≤ v {h, a, c} → x h + x a ≤ v {h, a} ∧ x h + x c ≤ v {h, c}) ∧ (Ex v h {h, a, d} ≤ 0 → x h + x a + x d ≤ v {h, a, d} → x h + x a ≤ v {h, a} ∧ x h + x d ≤ v {h, d}) ∧ (Ex v h {h, b, c} ≤ 0 → x h + x b + x c ≤ v {h, b, c} → x h + x b ≤ v {h, b} ∧ x h + x c ≤ v {h, c}) ∧ (Ex v h {h, b, d} ≤ 0 → x h + x b + x d ≤ v {h, b, d} → x h + x b ≤ v {h, b} ∧ x h + x d ≤ v {h, d}) ∧ (Ex v h {h, c, d} ≤ 0 → x h + x c + x d ≤ v {h, c, d} → x h + x c ≤ v {h, c} ∧ x h + x d ≤ v {h, d}) := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have R := reg H n
  obtain ⟨⟨wa1, wa2⟩, ⟨wb1, wb2⟩, ⟨wc1, wc2⟩, ⟨wd1, wd2⟩, ⟨ab1, ab2⟩, ⟨ac1, ac2⟩, ⟨ad1, ad2⟩,
    ⟨bc1, bc2⟩, ⟨bd1, bd2⟩, ⟨cd1, cd2⟩, Eab, Eac, Ead, Ebc, Ebd, Ecd, g1, f3, fg, sab, sac,
    sad, sbc, sbd, scd⟩ := R
  have g2 := lv_worst H T.nodup T.bad (mx_of v h a b T.bad fun U hU q => by
    rw [T.only U hU q])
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
    obtain ⟨xiX, e1X, e2X, e3X, hcX⟩ := hx
    have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
    rcases hcX with ⟨pX, qX, rX, sX⟩ | ⟨pX, qX, rX⟩
    all_goals (refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro _ _) <;> refine ⟨?_, ?_⟩ <;> linarith)

theorem tu_two (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : TwoBad v h a b c d) 
    {x : Fin 5 → ℝ} (hx : x ∈ PW v h a b c d ∪ PS v h a b c d ∪ PZ v h a b c d ∪ PM v h a b c d ∪ PL v h a b c d) (hl : lv v h ≤ x h) :
    (Ex v h {h, a, b} ≤ 0 → x h + x a + x b ≤ v {h, a, b} → x h + x a ≤ v {h, a} ∧ x h + x b ≤ v {h, b}) ∧ (Ex v h {h, a, c} ≤ 0 → x h + x a + x c ≤ v {h, a, c} → x h + x a ≤ v {h, a} ∧ x h + x c ≤ v {h, c}) ∧ (Ex v h {h, a, d} ≤ 0 → x h + x a + x d ≤ v {h, a, d} → x h + x a ≤ v {h, a} ∧ x h + x d ≤ v {h, d}) ∧ (Ex v h {h, b, c} ≤ 0 → x h + x b + x c ≤ v {h, b, c} → x h + x b ≤ v {h, b} ∧ x h + x c ≤ v {h, c}) ∧ (Ex v h {h, b, d} ≤ 0 → x h + x b + x d ≤ v {h, b, d} → x h + x b ≤ v {h, b} ∧ x h + x d ≤ v {h, d}) ∧ (Ex v h {h, c, d} ≤ 0 → x h + x c + x d ≤ v {h, c, d} → x h + x c ≤ v {h, c} ∧ x h + x d ≤ v {h, d}) := by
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
    rcases T.only U hU q with rfl | rfl
    exacts [le_rfl, T.le])
  have e0 := T.bac
  have le := T.le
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
    rcases hx with (((hx | hx) | hx) | hx) | hx
    · obtain ⟨xiX, kX, alX, p1X, p2X, p3X, p4X, p5X, p6X, p7X, p8X, p9X⟩ := hx
      have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
      all_goals (refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro _ _) <;> refine ⟨?_, ?_⟩ <;> linarith)
    · obtain ⟨xiX, p1X, p2X, p3X, p4X, p5X, p6X, p7X⟩ := hx
      have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
      have x0X := xiX.2 h
      rw [H.single] at x0X
      try unfold k1 lam at *
      all_goals (refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro _ _) <;> refine ⟨?_, ?_⟩ <;> linarith)
    · obtain ⟨xiX, p1X, p2X, p3X, p4X, p5X, p6X⟩ := hx
      have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
      try unfold k1 lam at *
      all_goals (refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro _ _) <;> refine ⟨?_, ?_⟩ <;> linarith)
    · obtain ⟨xiX, p1X, p2X, p3X, p4X, p5X, p6X⟩ := hx
      have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
      try unfold ks k1 lam at *
      all_goals (refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro _ _) <;> refine ⟨?_, ?_⟩ <;> linarith)
    · obtain ⟨xiX, p1X, p2X, p3X, p4X, p5X⟩ := hx
      have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
      try unfold ks k1 lam at *
      all_goals (refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro _ _) <;> refine ⟨?_, ?_⟩ <;> linarith)

theorem tu_k (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : TypeK v h a b c d) 
    {x : Fin 5 → ℝ} (hx : x ∈ ArmA v h a b c d) (hl : lv v h ≤ x h) :
    (Ex v h {h, a, b} ≤ 0 → x h + x a + x b ≤ v {h, a, b} → x h + x a ≤ v {h, a} ∧ x h + x b ≤ v {h, b}) ∧ (Ex v h {h, a, c} ≤ 0 → x h + x a + x c ≤ v {h, a, c} → x h + x a ≤ v {h, a} ∧ x h + x c ≤ v {h, c}) ∧ (Ex v h {h, a, d} ≤ 0 → x h + x a + x d ≤ v {h, a, d} → x h + x a ≤ v {h, a} ∧ x h + x d ≤ v {h, d}) ∧ (Ex v h {h, b, c} ≤ 0 → x h + x b + x c ≤ v {h, b, c} → x h + x b ≤ v {h, b} ∧ x h + x c ≤ v {h, c}) ∧ (Ex v h {h, b, d} ≤ 0 → x h + x b + x d ≤ v {h, b, d} → x h + x b ≤ v {h, b} ∧ x h + x d ≤ v {h, d}) ∧ (Ex v h {h, c, d} ≤ 0 → x h + x c + x d ≤ v {h, c, d} → x h + x c ≤ v {h, c} ∧ x h + x d ≤ v {h, d}) := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have R := reg H n
  obtain ⟨⟨wa1, wa2⟩, ⟨wb1, wb2⟩, ⟨wc1, wc2⟩, ⟨wd1, wd2⟩, ⟨ab1, ab2⟩, ⟨ac1, ac2⟩, ⟨ad1, ad2⟩,
    ⟨bc1, bc2⟩, ⟨bd1, bd2⟩, ⟨cd1, cd2⟩, Eab, Eac, Ead, Ebc, Ebd, Ecd, g1, f3, fg, sab, sac,
    sad, sbc, sbd, scd⟩ := R
  have g2 := lv_worst H T.nodup T.bab T.worst.max
  have le := T.le
  have e0 := T.bcd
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
    obtain ⟨xiX, e1X, e2X, e3X, hcX⟩ := hx
    have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
    rcases hcX with ⟨pX, qX, rX, sX⟩ | ⟨pX, qX, rX⟩
    all_goals (refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro _ _) <;> refine ⟨?_, ?_⟩ <;> linarith)

theorem tu_m (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : TypeM v h a b c d) 
    {x : Fin 5 → ℝ} (hx : x ∈ PW v h a b c d ∪ PS v h a b c d ∪ PZ v h a b c d ∪ PM v h a b c d ∪ PL v h a b c d) (hl : lv v h ≤ x h) :
    (Ex v h {h, a, b} ≤ 0 → x h + x a + x b ≤ v {h, a, b} → x h + x a ≤ v {h, a} ∧ x h + x b ≤ v {h, b}) ∧ (Ex v h {h, a, c} ≤ 0 → x h + x a + x c ≤ v {h, a, c} → x h + x a ≤ v {h, a} ∧ x h + x c ≤ v {h, c}) ∧ (Ex v h {h, a, d} ≤ 0 → x h + x a + x d ≤ v {h, a, d} → x h + x a ≤ v {h, a} ∧ x h + x d ≤ v {h, d}) ∧ (Ex v h {h, b, c} ≤ 0 → x h + x b + x c ≤ v {h, b, c} → x h + x b ≤ v {h, b} ∧ x h + x c ≤ v {h, c}) ∧ (Ex v h {h, b, d} ≤ 0 → x h + x b + x d ≤ v {h, b, d} → x h + x b ≤ v {h, b} ∧ x h + x d ≤ v {h, d}) ∧ (Ex v h {h, c, d} ≤ 0 → x h + x c + x d ≤ v {h, c, d} → x h + x c ≤ v {h, c} ∧ x h + x d ≤ v {h, d}) := by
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
    rcases hx with (((hx | hx) | hx) | hx) | hx
    · obtain ⟨xiX, kX, alX, p1X, p2X, p3X, p4X, p5X, p6X, p7X, p8X, p9X⟩ := hx
      have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
      all_goals (refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro _ _) <;> refine ⟨?_, ?_⟩ <;> linarith)
    · obtain ⟨xiX, p1X, p2X, p3X, p4X, p5X, p6X, p7X⟩ := hx
      have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
      have x0X := xiX.2 h
      rw [H.single] at x0X
      try unfold k1 lam at *
      all_goals (refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro _ _) <;> refine ⟨?_, ?_⟩ <;> linarith)
    · obtain ⟨xiX, p1X, p2X, p3X, p4X, p5X, p6X⟩ := hx
      have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
      try unfold k1 lam at *
      all_goals (refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro _ _) <;> refine ⟨?_, ?_⟩ <;> linarith)
    · obtain ⟨xiX, p1X, p2X, p3X, p4X, p5X, p6X⟩ := hx
      have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
      try unfold ks k1 lam at *
      all_goals (refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro _ _) <;> refine ⟨?_, ?_⟩ <;> linarith)
    · obtain ⟨xiX, p1X, p2X, p3X, p4X, p5X⟩ := hx
      have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
      try unfold ks k1 lam at *
      all_goals (refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro _ _) <;> refine ⟨?_, ?_⟩ <;> linarith)

theorem tu_dd (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : ThreeBad v h a b c d) (hE : 0 ≤ W3.EE v h a b c) 
    {x : Fin 5 → ℝ} (hx : x ∈ W3.W v h a b c d ∪ D3.Low v h a b c d) (hl : lv v h ≤ x h) :
    (Ex v h {h, a, b} ≤ 0 → x h + x a + x b ≤ v {h, a, b} → x h + x a ≤ v {h, a} ∧ x h + x b ≤ v {h, b}) ∧ (Ex v h {h, a, c} ≤ 0 → x h + x a + x c ≤ v {h, a, c} → x h + x a ≤ v {h, a} ∧ x h + x c ≤ v {h, c}) ∧ (Ex v h {h, a, d} ≤ 0 → x h + x a + x d ≤ v {h, a, d} → x h + x a ≤ v {h, a} ∧ x h + x d ≤ v {h, d}) ∧ (Ex v h {h, b, c} ≤ 0 → x h + x b + x c ≤ v {h, b, c} → x h + x b ≤ v {h, b} ∧ x h + x c ≤ v {h, c}) ∧ (Ex v h {h, b, d} ≤ 0 → x h + x b + x d ≤ v {h, b, d} → x h + x b ≤ v {h, b} ∧ x h + x d ≤ v {h, d}) ∧ (Ex v h {h, c, d} ≤ 0 → x h + x c + x d ≤ v {h, c, d} → x h + x c ≤ v {h, c} ∧ x h + x d ≤ v {h, d}) := by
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
    rcases hx with hx | hx
    · obtain ⟨xiX, kX, sX, k0X, keX, ⟨tX, muX, smX, mu0X, stX⟩, ssumX, xhX, xdX, hhX⟩ := hx
      have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
      obtain ⟨q0X, r0X⟩ := hhX 0
      obtain ⟨q1X, r1X⟩ := hhX 1
      obtain ⟨q2X, r2X⟩ := hhX 2
      simp [W3.P, W3.ex, W3.De] at q0X r0X q1X r1X q2X r2X
      unfold W3.EE at ssumX
      rcases three_s sX tX muX smX stX with ⟨u0X, u1X, u2X⟩ | ⟨u0X, u1X, u2X⟩ | ⟨u0X, u1X, u2X⟩
      all_goals (refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro _ _) <;> refine ⟨?_, ?_⟩ <;> linarith)
    · obtain ⟨xiX, mX, spX, sqX, srX, mgX, ⟨m0X, IX⟩, p1X, p2X, p3X, p4X, p5X⟩ := hx
      have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
      try unfold W3.EE at *
      rcases IX with IX | IX | IX | IX | IX | IX | IX | IX | IX | IX | IX <;> (repeat' obtain ⟨_, IX⟩ := IX)
      all_goals (refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro _ _) <;> refine ⟨?_, ?_⟩ <;> linarith)

theorem tu_nn (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : ThreeBad v h a b c d) (hE : W3.EE v h a b c < 0) 
    {x : Fin 5 → ℝ} (hx : x ∈ W3.W v h a b c d ∪ N3.Low v h a b c d) (hl : lv v h ≤ x h) :
    (Ex v h {h, a, b} ≤ 0 → x h + x a + x b ≤ v {h, a, b} → x h + x a ≤ v {h, a} ∧ x h + x b ≤ v {h, b}) ∧ (Ex v h {h, a, c} ≤ 0 → x h + x a + x c ≤ v {h, a, c} → x h + x a ≤ v {h, a} ∧ x h + x c ≤ v {h, c}) ∧ (Ex v h {h, a, d} ≤ 0 → x h + x a + x d ≤ v {h, a, d} → x h + x a ≤ v {h, a} ∧ x h + x d ≤ v {h, d}) ∧ (Ex v h {h, b, c} ≤ 0 → x h + x b + x c ≤ v {h, b, c} → x h + x b ≤ v {h, b} ∧ x h + x c ≤ v {h, c}) ∧ (Ex v h {h, b, d} ≤ 0 → x h + x b + x d ≤ v {h, b, d} → x h + x b ≤ v {h, b} ∧ x h + x d ≤ v {h, d}) ∧ (Ex v h {h, c, d} ≤ 0 → x h + x c + x d ≤ v {h, c, d} → x h + x c ≤ v {h, c} ∧ x h + x d ≤ v {h, d}) := by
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
    rcases hx with hx | hx
    · obtain ⟨xiX, kX, sX, k0X, keX, ⟨tX, muX, smX, mu0X, stX⟩, ssumX, xhX, xdX, hhX⟩ := hx
      have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
      obtain ⟨q0X, r0X⟩ := hhX 0
      obtain ⟨q1X, r1X⟩ := hhX 1
      obtain ⟨q2X, r2X⟩ := hhX 2
      simp [W3.P, W3.ex, W3.De] at q0X r0X q1X r1X q2X r2X
      unfold W3.EE at ssumX
      rcases three_s sX tX muX smX stX with ⟨u0X, u1X, u2X⟩ | ⟨u0X, u1X, u2X⟩ | ⟨u0X, u1X, u2X⟩
      all_goals (refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro _ _) <;> refine ⟨?_, ?_⟩ <;> linarith)
    · obtain ⟨xiX, mX, spX, sqX, srX, mgX, ⟨m0X, IX⟩, p1X, p2X, p3X, p4X, p5X⟩ := hx
      have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
      try unfold W3.EE at *
      rcases IX with IX | IX | IX | IX | IX <;> (repeat' obtain ⟨_, IX⟩ := IX)
      all_goals (refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro _ _) <;> refine ⟨?_, ?_⟩ <;> linarith)

theorem tu_p (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : P3.BadP v h a b c d) 
    {x : Fin 5 → ℝ} (hx : x ∈ P3.U v h a b c d ∪ P3.Low v h a b c d) (hl : lv v h ≤ x h) :
    (Ex v h {h, a, b} ≤ 0 → x h + x a + x b ≤ v {h, a, b} → x h + x a ≤ v {h, a} ∧ x h + x b ≤ v {h, b}) ∧ (Ex v h {h, a, c} ≤ 0 → x h + x a + x c ≤ v {h, a, c} → x h + x a ≤ v {h, a} ∧ x h + x c ≤ v {h, c}) ∧ (Ex v h {h, a, d} ≤ 0 → x h + x a + x d ≤ v {h, a, d} → x h + x a ≤ v {h, a} ∧ x h + x d ≤ v {h, d}) ∧ (Ex v h {h, b, c} ≤ 0 → x h + x b + x c ≤ v {h, b, c} → x h + x b ≤ v {h, b} ∧ x h + x c ≤ v {h, c}) ∧ (Ex v h {h, b, d} ≤ 0 → x h + x b + x d ≤ v {h, b, d} → x h + x b ≤ v {h, b} ∧ x h + x d ≤ v {h, d}) ∧ (Ex v h {h, c, d} ≤ 0 → x h + x c + x d ≤ v {h, c, d} → x h + x c ≤ v {h, c} ∧ x h + x d ≤ v {h, d}) := by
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
      all_goals (refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro _ _) <;> refine ⟨?_, ?_⟩ <;> linarith)
    · obtain ⟨xiX, mX, jaX, jbX, jcX, jdX, mgX, ⟨m0X, IX⟩, p1X, p2X, p3X, p4X, p5X⟩ := hx
      have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
      rcases IX with IX | IX | IX | IX | IX | IX <;> (repeat' obtain ⟨_, IX⟩ := IX)
      all_goals (refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro _ _) <;> refine ⟨?_, ?_⟩ <;> linarith)

theorem tu_g (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : PG.BadG v h a b c d) 
    {x : Fin 5 → ℝ} (hx : x ∈ PG.Upp v h a b c d ∪ PG.Low v h a b c d) (hl : lv v h ≤ x h) :
    (Ex v h {h, a, b} ≤ 0 → x h + x a + x b ≤ v {h, a, b} → x h + x a ≤ v {h, a} ∧ x h + x b ≤ v {h, b}) ∧ (Ex v h {h, a, c} ≤ 0 → x h + x a + x c ≤ v {h, a, c} → x h + x a ≤ v {h, a} ∧ x h + x c ≤ v {h, c}) ∧ (Ex v h {h, a, d} ≤ 0 → x h + x a + x d ≤ v {h, a, d} → x h + x a ≤ v {h, a} ∧ x h + x d ≤ v {h, d}) ∧ (Ex v h {h, b, c} ≤ 0 → x h + x b + x c ≤ v {h, b, c} → x h + x b ≤ v {h, b} ∧ x h + x c ≤ v {h, c}) ∧ (Ex v h {h, b, d} ≤ 0 → x h + x b + x d ≤ v {h, b, d} → x h + x b ≤ v {h, b} ∧ x h + x d ≤ v {h, d}) := by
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
      all_goals (refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (intro _ _) <;> refine ⟨?_, ?_⟩ <;> linarith)
    · obtain ⟨xiX, mX, jaX, jbX, jcX, jdX, mgX, IX, p1X, p2X, p3X, p4X, p5X⟩ := hx
      have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
      rcases IX with IX | IX | IX | IX | IX | IX <;> (repeat' obtain ⟨_, IX⟩ := IX)
      all_goals (refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (intro _ _) <;> refine ⟨?_, ?_⟩ <;> linarith)

theorem tu_tail (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : TL.TailT v h a b c d) 
    {x : Fin 5 → ℝ} (hx : x ∈ W3.W v h a b c d ∪ N3.Low v h a b c d) (hl : lv v h ≤ x h) :
    (Ex v h {h, a, b} ≤ 0 → x h + x a + x b ≤ v {h, a, b} → x h + x a ≤ v {h, a} ∧ x h + x b ≤ v {h, b}) ∧ (Ex v h {h, a, c} ≤ 0 → x h + x a + x c ≤ v {h, a, c} → x h + x a ≤ v {h, a} ∧ x h + x c ≤ v {h, c}) ∧ (Ex v h {h, a, d} ≤ 0 → x h + x a + x d ≤ v {h, a, d} → x h + x a ≤ v {h, a} ∧ x h + x d ≤ v {h, d}) ∧ (Ex v h {h, b, c} ≤ 0 → x h + x b + x c ≤ v {h, b, c} → x h + x b ≤ v {h, b} ∧ x h + x c ≤ v {h, c}) ∧ (Ex v h {h, b, d} ≤ 0 → x h + x b + x d ≤ v {h, b, d} → x h + x b ≤ v {h, b} ∧ x h + x d ≤ v {h, d}) ∧ (Ex v h {h, c, d} ≤ 0 → x h + x c + x d ≤ v {h, c, d} → x h + x c ≤ v {h, c} ∧ x h + x d ≤ v {h, d}) := by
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
    rcases hx with hx | hx
    · obtain ⟨xiX, kX, sX, k0X, keX, ⟨tX, muX, smX, mu0X, stX⟩, ssumX, xhX, xdX, hhX⟩ := hx
      have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
      obtain ⟨q0X, r0X⟩ := hhX 0
      obtain ⟨q1X, r1X⟩ := hhX 1
      obtain ⟨q2X, r2X⟩ := hhX 2
      simp [W3.P, W3.ex, W3.De] at q0X r0X q1X r1X q2X r2X
      unfold W3.EE at ssumX
      rcases three_s sX tX muX smX stX with ⟨u0X, u1X, u2X⟩ | ⟨u0X, u1X, u2X⟩ | ⟨u0X, u1X, u2X⟩
      all_goals (refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro _ _) <;> refine ⟨?_, ?_⟩ <;> linarith)
    · obtain ⟨xiX, mX, spX, sqX, srX, mgX, ⟨m0X, IX⟩, p1X, p2X, p3X, p4X, p5X⟩ := hx
      have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
      try unfold W3.EE at *
      rcases IX with IX | IX | IX | IX | IX <;> (repeat' obtain ⟨_, IX⟩ := IX)
      all_goals (refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro _ _) <;> refine ⟨?_, ?_⟩ <;> linarith)

theorem tu_four (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : FL.FourT v h a b c d) 
    {x : Fin 5 → ℝ} (hx : x ∈ P3.U v h a b c d ∪ P3.Low v h a b c d) (hl : lv v h ≤ x h) :
    (Ex v h {h, a, b} ≤ 0 → x h + x a + x b ≤ v {h, a, b} → x h + x a ≤ v {h, a} ∧ x h + x b ≤ v {h, b}) ∧ (Ex v h {h, a, c} ≤ 0 → x h + x a + x c ≤ v {h, a, c} → x h + x a ≤ v {h, a} ∧ x h + x c ≤ v {h, c}) ∧ (Ex v h {h, a, d} ≤ 0 → x h + x a + x d ≤ v {h, a, d} → x h + x a ≤ v {h, a} ∧ x h + x d ≤ v {h, d}) ∧ (Ex v h {h, b, c} ≤ 0 → x h + x b + x c ≤ v {h, b, c} → x h + x b ≤ v {h, b} ∧ x h + x c ≤ v {h, c}) ∧ (Ex v h {h, b, d} ≤ 0 → x h + x b + x d ≤ v {h, b, d} → x h + x b ≤ v {h, b} ∧ x h + x d ≤ v {h, d}) ∧ (Ex v h {h, c, d} ≤ 0 → x h + x c + x d ≤ v {h, c, d} → x h + x c ≤ v {h, c} ∧ x h + x d ≤ v {h, d}) := by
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
    rcases hx with hx | hx
    · obtain ⟨xiX, kX, alX, beX, p1X, p2X, p3X, p4X, p5X, p6X, p7X, p8X, p9X, p10X, p11X⟩ := hx
      have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
      rcases max_cases 0 (beX - (Ex v h {h, a, b} - Ex v h {h, a, c})) with ⟨uX, _⟩ | ⟨uX, _⟩ <;>
        rcases max_cases 0 (alX - (Ex v h {h, a, b} - Ex v h {h, b, d})) with ⟨wX, _⟩ | ⟨wX, _⟩ <;>
        rw [uX, wX] at p6X <;> rw [uX] at p10X <;> rw [wX] at p11X
      all_goals (refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro _ _) <;> refine ⟨?_, ?_⟩ <;> linarith)
    · obtain ⟨xiX, mX, jaX, jbX, jcX, jdX, mgX, ⟨m0X, IX⟩, p1X, p2X, p3X, p4X, p5X⟩ := hx
      have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
      rcases IX with IX | IX | IX | IX | IX | IX <;> (repeat' obtain ⟨_, IX⟩ := IX)
      all_goals (refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro _ _) <;> refine ⟨?_, ?_⟩ <;> linarith)

theorem tu_fourG (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : FG.FourG v h a b c d) 
    {x : Fin 5 → ℝ} (hx : x ∈ FG.Upp4 v h a b c d ∪ PG.Low v h a b c d) (hl : lv v h ≤ x h) :
    (Ex v h {h, a, b} ≤ 0 → x h + x a + x b ≤ v {h, a, b} → x h + x a ≤ v {h, a} ∧ x h + x b ≤ v {h, b}) ∧ (Ex v h {h, a, c} ≤ 0 → x h + x a + x c ≤ v {h, a, c} → x h + x a ≤ v {h, a} ∧ x h + x c ≤ v {h, c}) ∧ (Ex v h {h, a, d} ≤ 0 → x h + x a + x d ≤ v {h, a, d} → x h + x a ≤ v {h, a} ∧ x h + x d ≤ v {h, d}) ∧ (Ex v h {h, b, c} ≤ 0 → x h + x b + x c ≤ v {h, b, c} → x h + x b ≤ v {h, b} ∧ x h + x c ≤ v {h, c}) ∧ (Ex v h {h, b, d} ≤ 0 → x h + x b + x d ≤ v {h, b, d} → x h + x b ≤ v {h, b} ∧ x h + x d ≤ v {h, d}) ∧ (Ex v h {h, c, d} ≤ 0 → x h + x c + x d ≤ v {h, c, d} → x h + x c ≤ v {h, c} ∧ x h + x d ≤ v {h, d}) := by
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
  all_goals
    rcases hx with hx | hx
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
      all_goals (refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro _ _) <;> refine ⟨?_, ?_⟩ <;> linarith)
    · obtain ⟨xiX, mX, jaX, jbX, jcX, jdX, mgX, IX, p1X, p2X, p3X, p4X, p5X⟩ := hx
      have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
      rcases IX with IX | IX | IX | IX | IX | IX <;> (repeat' obtain ⟨_, IX⟩ := IX)
      all_goals (refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro _ _) <;> refine ⟨?_, ?_⟩ <;> linarith)

end VNM.Tops
