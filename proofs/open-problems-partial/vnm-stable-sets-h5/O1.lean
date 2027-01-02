import OH
/-! One player, all coalitions (H5-INTERNAL-BY-HAND-6): no four-set carries a domination between two pieces of `h`,
and Lemma N2. Case splits over the rows of the pieces. -/
namespace VNM.Tops

variable {v : Finset (Fin 5) → ℝ}

set_option maxHeartbeats 20000000
set_option linter.all false
theorem tc_none (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (n : [h, a, b, c, d].Nodup)
    (g : ∀ U ∈ tri h, Ex v h U ≤ 0)
    {x y : Fin 5 → ℝ} (hx : x ∈ VNM.core v) (hy : y ∈ Seg' v h a ∪ Zs v h) (gh : y h < x h)
    (o : (1 - v (Finset.univ.erase a) ≤ x a ∧ y b < x b ∧ y c < x c ∧ y d < x d) ∨ (1 - v (Finset.univ.erase b) ≤ x b ∧ y a < x a ∧ y c < x c ∧ y d < x d) ∨ (1 - v (Finset.univ.erase c) ≤ x c ∧ y a < x a ∧ y b < x b ∧ y d < x d) ∨ (1 - v (Finset.univ.erase d) ≤ x d ∧ y a < x a ∧ y b < x b ∧ y c < x c)) : False := by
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
  have totX := (sum5 _ n).symm.trans (hx.1.1.trans H.univ)
  obtain ⟨c0X, c1X, c2X, c3X, c4X, c5X, c6X, c7X, c8X, c9X, c10X, c11X, c12X, c13X, c14X, c15X, c16X, c17X, c18X, c19X, c20X, c21X, c22X, c23X, c24X⟩ := core_rows H n hx
  rcases o with ⟨oa, g1a, g2a, g3a⟩ | ⟨ob, g1b, g2b, g3b⟩ | ⟨oc, g1c, g2c, g3c⟩ | ⟨od, g1d, g2d, g3d⟩
  all_goals
    rcases hy with hy | hy
    · obtain ⟨xiY, p1Y, p2Y⟩ := hy
      have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
      have z0Y := xiY.2 h
      rw [H.single] at z0Y
      have ubY := p2Y b (Ne.symm hb) (Ne.symm ab)
      have ucY := p2Y c (Ne.symm hc) (Ne.symm ac)
      have udY := p2Y d (Ne.symm hd) (Ne.symm ad)
      all_goals linarith
    · simp only [Zs, Set.mem_iUnion] at hy
      obtain ⟨oY, hoY, hy⟩ := hy
      obtain ⟨xiY, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
      have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
      have foY : v (Finset.univ.erase oY) ≤ 18/25 :=
        (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
      have uaY := p4Y a ha
      have ubY := p4Y b hb
      have ucY := p4Y c hc
      have udY := p4Y d hd
      have ocY : oY = a ∨ oY = b ∨ oY = c ∨ oY = d := names n oY (Ne.symm hoY)
      rcases ocY with ocY | ocY | ocY | ocY <;> rw [ocY] at p2Y p3Y foY p5Y
      on_goal 1 => have t0Y := p5Y b c (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
      on_goal 1 => have t1Y := p5Y b d (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
      on_goal 1 => have t2Y := p5Y c d (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
      on_goal 2 => have t0Y := p5Y a c (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
      on_goal 2 => have t1Y := p5Y a d (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
      on_goal 2 => have t2Y := p5Y c d (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
      on_goal 3 => have t0Y := p5Y a b (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
      on_goal 3 => have t1Y := p5Y a d (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
      on_goal 3 => have t2Y := p5Y b d (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
      on_goal 4 => have t0Y := p5Y a b (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
      on_goal 4 => have t1Y := p5Y a c (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
      on_goal 4 => have t2Y := p5Y b c (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
      all_goals linarith

theorem g4_none (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (n : [h, a, b, c, d].Nodup)
    (g : ∀ U ∈ tri h, Ex v h U ≤ 0)
    {x y : Fin 5 → ℝ} (hx : x ∈ VNM.core v ∨ x ∈ Seg' v h a ∪ Zs v h) (hy : y ∈ Seg' v h a ∪ Zs v h) (yl : y h < lv v h) (gh : y h < x h)
    (o : (Ex v h {h, a, b} ≤ 0 ∧ x h + x a + x b ≤ v {h, a, b} ∧ y a < x a ∧ y b < x b) ∨ (Ex v h {h, a, c} ≤ 0 ∧ x h + x a + x c ≤ v {h, a, c} ∧ y a < x a ∧ y c < x c) ∨ (Ex v h {h, a, d} ≤ 0 ∧ x h + x a + x d ≤ v {h, a, d} ∧ y a < x a ∧ y d < x d) ∨ (Ex v h {h, b, c} ≤ 0 ∧ x h + x b + x c ≤ v {h, b, c} ∧ y b < x b ∧ y c < x c) ∨ (Ex v h {h, b, d} ≤ 0 ∧ x h + x b + x d ≤ v {h, b, d} ∧ y b < x b ∧ y d < x d) ∨ (Ex v h {h, c, d} ≤ 0 ∧ x h + x c + x d ≤ v {h, c, d} ∧ y c < x c ∧ y d < x d)) : False := by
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
  rcases hy with hy | hy
  · obtain ⟨xiY, p1Y, p2Y⟩ := hy
    have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
    have z0Y := xiY.2 h
    rw [H.single] at z0Y
    have ubY := p2Y b (Ne.symm hb) (Ne.symm ab)
    have ucY := p2Y c (Ne.symm hc) (Ne.symm ac)
    have udY := p2Y d (Ne.symm hd) (Ne.symm ad)
    all_goals (try (exfalso; linarith))
    all_goals
      rcases hx with hx | hx
      · have totX := (sum5 _ n).symm.trans (hx.1.1.trans H.univ)
        obtain ⟨c0X, c1X, c2X, c3X, c4X, c5X, c6X, c7X, c8X, c9X, c10X, c11X, c12X, c13X, c14X, c15X, c16X, c17X, c18X, c19X, c20X, c21X, c22X, c23X, c24X⟩ := core_rows H n hx
        rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
        all_goals linarith
      · rcases hx with hx | hx
        · obtain ⟨xiX, p1X, p2X⟩ := hx
          have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
          have z0X := xiX.2 h
          rw [H.single] at z0X
          have ubX := p2X b (Ne.symm hb) (Ne.symm ab)
          have ucX := p2X c (Ne.symm hc) (Ne.symm ac)
          have udX := p2X d (Ne.symm hd) (Ne.symm ad)
          all_goals
            rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
            all_goals linarith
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
          all_goals
            rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
            all_goals linarith
  · simp only [Zs, Set.mem_iUnion] at hy
    obtain ⟨oY, hoY, hy⟩ := hy
    obtain ⟨xiY, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
    have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
    have foY : v (Finset.univ.erase oY) ≤ 18/25 :=
      (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
    have uaY := p4Y a ha
    have ubY := p4Y b hb
    have ucY := p4Y c hc
    have udY := p4Y d hd
    have ocY : oY = a ∨ oY = b ∨ oY = c ∨ oY = d := names n oY (Ne.symm hoY)
    rcases ocY with ocY | ocY | ocY | ocY <;> rw [ocY] at p2Y p3Y foY p5Y
    on_goal 1 => have t0Y := p5Y b c (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
    on_goal 1 => have t1Y := p5Y b d (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
    on_goal 1 => have t2Y := p5Y c d (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
    on_goal 2 => have t0Y := p5Y a c (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
    on_goal 2 => have t1Y := p5Y a d (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
    on_goal 2 => have t2Y := p5Y c d (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
    on_goal 3 => have t0Y := p5Y a b (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
    on_goal 3 => have t1Y := p5Y a d (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
    on_goal 3 => have t2Y := p5Y b d (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
    on_goal 4 => have t0Y := p5Y a b (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
    on_goal 4 => have t1Y := p5Y a c (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
    on_goal 4 => have t2Y := p5Y b c (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
    all_goals (try (exfalso; linarith))
    all_goals
      rcases hx with hx | hx
      · have totX := (sum5 _ n).symm.trans (hx.1.1.trans H.univ)
        obtain ⟨c0X, c1X, c2X, c3X, c4X, c5X, c6X, c7X, c8X, c9X, c10X, c11X, c12X, c13X, c14X, c15X, c16X, c17X, c18X, c19X, c20X, c21X, c22X, c23X, c24X⟩ := core_rows H n hx
        rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
        all_goals linarith
      · rcases hx with hx | hx
        · obtain ⟨xiX, p1X, p2X⟩ := hx
          have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
          have z0X := xiX.2 h
          rw [H.single] at z0X
          have ubX := p2X b (Ne.symm hb) (Ne.symm ab)
          have ucX := p2X c (Ne.symm hc) (Ne.symm ac)
          have udX := p2X d (Ne.symm hd) (Ne.symm ad)
          all_goals
            rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
            all_goals linarith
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
          all_goals
            rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
            all_goals linarith

theorem tc_one (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : TypeA v h a b c d) 
    {x y : Fin 5 → ℝ} (hx : x ∈ VNM.core v) (hy : y ∈ ArmA v h a b c d ∪ Zs v h) (gh : y h < x h)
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
  have totX := (sum5 _ n).symm.trans (hx.1.1.trans H.univ)
  obtain ⟨c0X, c1X, c2X, c3X, c4X, c5X, c6X, c7X, c8X, c9X, c10X, c11X, c12X, c13X, c14X, c15X, c16X, c17X, c18X, c19X, c20X, c21X, c22X, c23X, c24X⟩ := core_rows H n hx
  rcases o with ⟨oa, g1a, g2a, g3a⟩ | ⟨ob, g1b, g2b, g3b⟩ | ⟨oc, g1c, g2c, g3c⟩ | ⟨od, g1d, g2d, g3d⟩
  all_goals
    rcases hy with hy | hy
    · obtain ⟨xiY, e1Y, e2Y, e3Y, hcY⟩ := hy
      have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
      rcases hcY with ⟨pY, qY, rY, sY⟩ | ⟨pY, qY, rY⟩
      all_goals linarith
    · simp only [Zs, Set.mem_iUnion] at hy
      obtain ⟨oY, hoY, hy⟩ := hy
      obtain ⟨xiY, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
      have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
      have foY : v (Finset.univ.erase oY) ≤ 18/25 :=
        (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
      have uaY := p4Y a ha
      have ubY := p4Y b hb
      have ucY := p4Y c hc
      have udY := p4Y d hd
      have ocY : oY = a ∨ oY = b ∨ oY = c ∨ oY = d := names n oY (Ne.symm hoY)
      rcases ocY with ocY | ocY | ocY | ocY <;> rw [ocY] at p2Y p3Y foY p5Y
      on_goal 1 => have t0Y := p5Y b c (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
      on_goal 1 => have t1Y := p5Y b d (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
      on_goal 1 => have t2Y := p5Y c d (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
      on_goal 2 => have t0Y := p5Y a c (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
      on_goal 2 => have t1Y := p5Y a d (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
      on_goal 2 => have t2Y := p5Y c d (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
      on_goal 3 => have t0Y := p5Y a b (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
      on_goal 3 => have t1Y := p5Y a d (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
      on_goal 3 => have t2Y := p5Y b d (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
      on_goal 4 => have t0Y := p5Y a b (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
      on_goal 4 => have t1Y := p5Y a c (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
      on_goal 4 => have t2Y := p5Y b c (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
      all_goals linarith

theorem g4_one (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : TypeA v h a b c d) 
    {x y : Fin 5 → ℝ} (hx : x ∈ VNM.core v ∨ x ∈ ArmA v h a b c d ∪ Zs v h) (hy : y ∈ ArmA v h a b c d ∪ Zs v h) (yl : y h < lv v h) (gh : y h < x h)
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
  rcases hy with hy | hy
  · obtain ⟨xiY, e1Y, e2Y, e3Y, hcY⟩ := hy
    have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
    rcases hcY with ⟨pY, qY, rY, sY⟩ | ⟨pY, qY, rY⟩
    all_goals (try (exfalso; linarith))
    all_goals
      rcases hx with hx | hx
      · have totX := (sum5 _ n).symm.trans (hx.1.1.trans H.univ)
        obtain ⟨c0X, c1X, c2X, c3X, c4X, c5X, c6X, c7X, c8X, c9X, c10X, c11X, c12X, c13X, c14X, c15X, c16X, c17X, c18X, c19X, c20X, c21X, c22X, c23X, c24X⟩ := core_rows H n hx
        rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
        all_goals linarith
      · rcases hx with hx | hx
        · obtain ⟨xiX, e1X, e2X, e3X, hcX⟩ := hx
          have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
          rcases hcX with ⟨pX, qX, rX, sX⟩ | ⟨pX, qX, rX⟩
          all_goals
            rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
            all_goals linarith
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
          all_goals
            rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
            all_goals linarith
  · simp only [Zs, Set.mem_iUnion] at hy
    obtain ⟨oY, hoY, hy⟩ := hy
    obtain ⟨xiY, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
    have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
    have foY : v (Finset.univ.erase oY) ≤ 18/25 :=
      (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
    have uaY := p4Y a ha
    have ubY := p4Y b hb
    have ucY := p4Y c hc
    have udY := p4Y d hd
    have ocY : oY = a ∨ oY = b ∨ oY = c ∨ oY = d := names n oY (Ne.symm hoY)
    rcases ocY with ocY | ocY | ocY | ocY <;> rw [ocY] at p2Y p3Y foY p5Y
    on_goal 1 => have t0Y := p5Y b c (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
    on_goal 1 => have t1Y := p5Y b d (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
    on_goal 1 => have t2Y := p5Y c d (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
    on_goal 2 => have t0Y := p5Y a c (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
    on_goal 2 => have t1Y := p5Y a d (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
    on_goal 2 => have t2Y := p5Y c d (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
    on_goal 3 => have t0Y := p5Y a b (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
    on_goal 3 => have t1Y := p5Y a d (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
    on_goal 3 => have t2Y := p5Y b d (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
    on_goal 4 => have t0Y := p5Y a b (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
    on_goal 4 => have t1Y := p5Y a c (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
    on_goal 4 => have t2Y := p5Y b c (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
    all_goals (try (exfalso; linarith))
    all_goals
      rcases hx with hx | hx
      · have totX := (sum5 _ n).symm.trans (hx.1.1.trans H.univ)
        obtain ⟨c0X, c1X, c2X, c3X, c4X, c5X, c6X, c7X, c8X, c9X, c10X, c11X, c12X, c13X, c14X, c15X, c16X, c17X, c18X, c19X, c20X, c21X, c22X, c23X, c24X⟩ := core_rows H n hx
        rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
        all_goals linarith
      · rcases hx with hx | hx
        · obtain ⟨xiX, e1X, e2X, e3X, hcX⟩ := hx
          have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
          rcases hcX with ⟨pX, qX, rX, sX⟩ | ⟨pX, qX, rX⟩
          all_goals
            rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
            all_goals linarith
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
          all_goals
            rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
            all_goals linarith

theorem tc_two (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : TwoBad v h a b c d) 
    {x y : Fin 5 → ℝ} (hx : x ∈ VNM.core v) (hy : y ∈ K2 v h a b c d ∪ Zs v h) (gh : y h < x h)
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
  have totX := (sum5 _ n).symm.trans (hx.1.1.trans H.univ)
  obtain ⟨c0X, c1X, c2X, c3X, c4X, c5X, c6X, c7X, c8X, c9X, c10X, c11X, c12X, c13X, c14X, c15X, c16X, c17X, c18X, c19X, c20X, c21X, c22X, c23X, c24X⟩ := core_rows H n hx
  rcases o with ⟨oa, g1a, g2a, g3a⟩ | ⟨ob, g1b, g2b, g3b⟩ | ⟨oc, g1c, g2c, g3c⟩ | ⟨od, g1d, g2d, g3d⟩
  all_goals
    rcases hy with ((((hy | hy) | hy) | hy) | hy) | hy
    · obtain ⟨xiY, kY, alY, p1Y, p2Y, p3Y, p4Y, p5Y, p6Y, p7Y, p8Y, p9Y⟩ := hy
      have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
      all_goals linarith
    · obtain ⟨xiY, p1Y, p2Y, p3Y, p4Y, p5Y, p6Y, p7Y⟩ := hy
      have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
      have x0Y := xiY.2 h
      rw [H.single] at x0Y
      try unfold k1 lam at *
      all_goals linarith
    · obtain ⟨xiY, p1Y, p2Y, p3Y, p4Y, p5Y, p6Y⟩ := hy
      have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
      try unfold k1 lam at *
      all_goals linarith
    · obtain ⟨xiY, p1Y, p2Y, p3Y, p4Y, p5Y, p6Y⟩ := hy
      have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
      try unfold ks k1 lam at *
      all_goals linarith
    · obtain ⟨xiY, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
      have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
      try unfold ks k1 lam at *
      all_goals linarith
    · simp only [Zs, Set.mem_iUnion] at hy
      obtain ⟨oY, hoY, hy⟩ := hy
      obtain ⟨xiY, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
      have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
      have foY : v (Finset.univ.erase oY) ≤ 18/25 :=
        (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
      have uaY := p4Y a ha
      have ubY := p4Y b hb
      have ucY := p4Y c hc
      have udY := p4Y d hd
      have ocY : oY = a ∨ oY = b ∨ oY = c ∨ oY = d := names n oY (Ne.symm hoY)
      rcases ocY with ocY | ocY | ocY | ocY <;> rw [ocY] at p2Y p3Y foY p5Y
      on_goal 1 => have t0Y := p5Y b c (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
      on_goal 1 => have t1Y := p5Y b d (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
      on_goal 1 => have t2Y := p5Y c d (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
      on_goal 2 => have t0Y := p5Y a c (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
      on_goal 2 => have t1Y := p5Y a d (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
      on_goal 2 => have t2Y := p5Y c d (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
      on_goal 3 => have t0Y := p5Y a b (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
      on_goal 3 => have t1Y := p5Y a d (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
      on_goal 3 => have t2Y := p5Y b d (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
      on_goal 4 => have t0Y := p5Y a b (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
      on_goal 4 => have t1Y := p5Y a c (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
      on_goal 4 => have t2Y := p5Y b c (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
      all_goals linarith

theorem g4_two (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : TwoBad v h a b c d) 
    {x y : Fin 5 → ℝ} (hx : x ∈ VNM.core v ∨ x ∈ K2 v h a b c d ∪ Zs v h) (hy : y ∈ K2 v h a b c d ∪ Zs v h) (yl : y h < lv v h) (gh : y h < x h)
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
  rcases hy with ((((hy | hy) | hy) | hy) | hy) | hy
  · obtain ⟨xiY, kY, alY, p1Y, p2Y, p3Y, p4Y, p5Y, p6Y, p7Y, p8Y, p9Y⟩ := hy
    have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
    all_goals (try (exfalso; linarith))
    all_goals
      rcases hx with hx | hx
      · have totX := (sum5 _ n).symm.trans (hx.1.1.trans H.univ)
        obtain ⟨c0X, c1X, c2X, c3X, c4X, c5X, c6X, c7X, c8X, c9X, c10X, c11X, c12X, c13X, c14X, c15X, c16X, c17X, c18X, c19X, c20X, c21X, c22X, c23X, c24X⟩ := core_rows H n hx
        rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
        all_goals linarith
      · rcases hx with ((((hx | hx) | hx) | hx) | hx) | hx
        · obtain ⟨xiX, kX, alX, p1X, p2X, p3X, p4X, p5X, p6X, p7X, p8X, p9X⟩ := hx
          have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
          all_goals
            rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
            all_goals linarith
        · obtain ⟨xiX, p1X, p2X, p3X, p4X, p5X, p6X, p7X⟩ := hx
          have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
          have x0X := xiX.2 h
          rw [H.single] at x0X
          try unfold k1 lam at *
          all_goals
            rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
            all_goals linarith
        · obtain ⟨xiX, p1X, p2X, p3X, p4X, p5X, p6X⟩ := hx
          have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
          try unfold k1 lam at *
          all_goals
            rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
            all_goals linarith
        · obtain ⟨xiX, p1X, p2X, p3X, p4X, p5X, p6X⟩ := hx
          have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
          try unfold ks k1 lam at *
          all_goals
            rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
            all_goals linarith
        · obtain ⟨xiX, p1X, p2X, p3X, p4X, p5X⟩ := hx
          have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
          try unfold ks k1 lam at *
          all_goals
            rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
            all_goals linarith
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
          all_goals
            rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
            all_goals linarith
  · obtain ⟨xiY, p1Y, p2Y, p3Y, p4Y, p5Y, p6Y, p7Y⟩ := hy
    have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
    have x0Y := xiY.2 h
    rw [H.single] at x0Y
    try unfold k1 lam at *
    all_goals (try (exfalso; linarith))
    all_goals
      rcases hx with hx | hx
      · have totX := (sum5 _ n).symm.trans (hx.1.1.trans H.univ)
        obtain ⟨c0X, c1X, c2X, c3X, c4X, c5X, c6X, c7X, c8X, c9X, c10X, c11X, c12X, c13X, c14X, c15X, c16X, c17X, c18X, c19X, c20X, c21X, c22X, c23X, c24X⟩ := core_rows H n hx
        rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
        all_goals linarith
      · rcases hx with ((((hx | hx) | hx) | hx) | hx) | hx
        · obtain ⟨xiX, kX, alX, p1X, p2X, p3X, p4X, p5X, p6X, p7X, p8X, p9X⟩ := hx
          have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
          all_goals
            rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
            all_goals linarith
        · obtain ⟨xiX, p1X, p2X, p3X, p4X, p5X, p6X, p7X⟩ := hx
          have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
          have x0X := xiX.2 h
          rw [H.single] at x0X
          try unfold k1 lam at *
          all_goals
            rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
            all_goals linarith
        · obtain ⟨xiX, p1X, p2X, p3X, p4X, p5X, p6X⟩ := hx
          have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
          try unfold k1 lam at *
          all_goals
            rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
            all_goals linarith
        · obtain ⟨xiX, p1X, p2X, p3X, p4X, p5X, p6X⟩ := hx
          have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
          try unfold ks k1 lam at *
          all_goals
            rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
            all_goals linarith
        · obtain ⟨xiX, p1X, p2X, p3X, p4X, p5X⟩ := hx
          have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
          try unfold ks k1 lam at *
          all_goals
            rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
            all_goals linarith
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
          all_goals
            rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
            all_goals linarith
  · obtain ⟨xiY, p1Y, p2Y, p3Y, p4Y, p5Y, p6Y⟩ := hy
    have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
    try unfold k1 lam at *
    all_goals (try (exfalso; linarith))
    all_goals
      rcases hx with hx | hx
      · have totX := (sum5 _ n).symm.trans (hx.1.1.trans H.univ)
        obtain ⟨c0X, c1X, c2X, c3X, c4X, c5X, c6X, c7X, c8X, c9X, c10X, c11X, c12X, c13X, c14X, c15X, c16X, c17X, c18X, c19X, c20X, c21X, c22X, c23X, c24X⟩ := core_rows H n hx
        rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
        all_goals linarith
      · rcases hx with ((((hx | hx) | hx) | hx) | hx) | hx
        · obtain ⟨xiX, kX, alX, p1X, p2X, p3X, p4X, p5X, p6X, p7X, p8X, p9X⟩ := hx
          have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
          all_goals
            rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
            all_goals linarith
        · obtain ⟨xiX, p1X, p2X, p3X, p4X, p5X, p6X, p7X⟩ := hx
          have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
          have x0X := xiX.2 h
          rw [H.single] at x0X
          try unfold k1 lam at *
          all_goals
            rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
            all_goals linarith
        · obtain ⟨xiX, p1X, p2X, p3X, p4X, p5X, p6X⟩ := hx
          have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
          try unfold k1 lam at *
          all_goals
            rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
            all_goals linarith
        · obtain ⟨xiX, p1X, p2X, p3X, p4X, p5X, p6X⟩ := hx
          have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
          try unfold ks k1 lam at *
          all_goals
            rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
            all_goals linarith
        · obtain ⟨xiX, p1X, p2X, p3X, p4X, p5X⟩ := hx
          have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
          try unfold ks k1 lam at *
          all_goals
            rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
            all_goals linarith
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
          all_goals
            rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
            all_goals linarith
  · obtain ⟨xiY, p1Y, p2Y, p3Y, p4Y, p5Y, p6Y⟩ := hy
    have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
    try unfold ks k1 lam at *
    all_goals (try (exfalso; linarith))
    all_goals
      rcases hx with hx | hx
      · have totX := (sum5 _ n).symm.trans (hx.1.1.trans H.univ)
        obtain ⟨c0X, c1X, c2X, c3X, c4X, c5X, c6X, c7X, c8X, c9X, c10X, c11X, c12X, c13X, c14X, c15X, c16X, c17X, c18X, c19X, c20X, c21X, c22X, c23X, c24X⟩ := core_rows H n hx
        rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
        all_goals linarith
      · rcases hx with ((((hx | hx) | hx) | hx) | hx) | hx
        · obtain ⟨xiX, kX, alX, p1X, p2X, p3X, p4X, p5X, p6X, p7X, p8X, p9X⟩ := hx
          have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
          all_goals
            rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
            all_goals linarith
        · obtain ⟨xiX, p1X, p2X, p3X, p4X, p5X, p6X, p7X⟩ := hx
          have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
          have x0X := xiX.2 h
          rw [H.single] at x0X
          try unfold k1 lam at *
          all_goals
            rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
            all_goals linarith
        · obtain ⟨xiX, p1X, p2X, p3X, p4X, p5X, p6X⟩ := hx
          have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
          try unfold k1 lam at *
          all_goals
            rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
            all_goals linarith
        · obtain ⟨xiX, p1X, p2X, p3X, p4X, p5X, p6X⟩ := hx
          have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
          try unfold ks k1 lam at *
          all_goals
            rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
            all_goals linarith
        · obtain ⟨xiX, p1X, p2X, p3X, p4X, p5X⟩ := hx
          have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
          try unfold ks k1 lam at *
          all_goals
            rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
            all_goals linarith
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
          all_goals
            rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
            all_goals linarith
  · obtain ⟨xiY, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
    have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
    try unfold ks k1 lam at *
    all_goals (try (exfalso; linarith))
    all_goals
      rcases hx with hx | hx
      · have totX := (sum5 _ n).symm.trans (hx.1.1.trans H.univ)
        obtain ⟨c0X, c1X, c2X, c3X, c4X, c5X, c6X, c7X, c8X, c9X, c10X, c11X, c12X, c13X, c14X, c15X, c16X, c17X, c18X, c19X, c20X, c21X, c22X, c23X, c24X⟩ := core_rows H n hx
        rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
        all_goals linarith
      · rcases hx with ((((hx | hx) | hx) | hx) | hx) | hx
        · obtain ⟨xiX, kX, alX, p1X, p2X, p3X, p4X, p5X, p6X, p7X, p8X, p9X⟩ := hx
          have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
          all_goals
            rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
            all_goals linarith
        · obtain ⟨xiX, p1X, p2X, p3X, p4X, p5X, p6X, p7X⟩ := hx
          have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
          have x0X := xiX.2 h
          rw [H.single] at x0X
          try unfold k1 lam at *
          all_goals
            rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
            all_goals linarith
        · obtain ⟨xiX, p1X, p2X, p3X, p4X, p5X, p6X⟩ := hx
          have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
          try unfold k1 lam at *
          all_goals
            rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
            all_goals linarith
        · obtain ⟨xiX, p1X, p2X, p3X, p4X, p5X, p6X⟩ := hx
          have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
          try unfold ks k1 lam at *
          all_goals
            rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
            all_goals linarith
        · obtain ⟨xiX, p1X, p2X, p3X, p4X, p5X⟩ := hx
          have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
          try unfold ks k1 lam at *
          all_goals
            rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
            all_goals linarith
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
          all_goals
            rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
            all_goals linarith
  · simp only [Zs, Set.mem_iUnion] at hy
    obtain ⟨oY, hoY, hy⟩ := hy
    obtain ⟨xiY, p1Y, p2Y, p3Y, p4Y, p5Y⟩ := hy
    have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
    have foY : v (Finset.univ.erase oY) ≤ 18/25 :=
      (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
    have uaY := p4Y a ha
    have ubY := p4Y b hb
    have ucY := p4Y c hc
    have udY := p4Y d hd
    have ocY : oY = a ∨ oY = b ∨ oY = c ∨ oY = d := names n oY (Ne.symm hoY)
    rcases ocY with ocY | ocY | ocY | ocY <;> rw [ocY] at p2Y p3Y foY p5Y
    on_goal 1 => have t0Y := p5Y b c (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
    on_goal 1 => have t1Y := p5Y b d (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
    on_goal 1 => have t2Y := p5Y c d (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
    on_goal 2 => have t0Y := p5Y a c (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
    on_goal 2 => have t1Y := p5Y a d (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
    on_goal 2 => have t2Y := p5Y c d (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
    on_goal 3 => have t0Y := p5Y a b (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
    on_goal 3 => have t1Y := p5Y a d (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
    on_goal 3 => have t2Y := p5Y b d (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
    on_goal 4 => have t0Y := p5Y a b (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
    on_goal 4 => have t1Y := p5Y a c (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
    on_goal 4 => have t2Y := p5Y b c (by simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, cd, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd])
    all_goals (try (exfalso; linarith))
    all_goals
      rcases hx with hx | hx
      · have totX := (sum5 _ n).symm.trans (hx.1.1.trans H.univ)
        obtain ⟨c0X, c1X, c2X, c3X, c4X, c5X, c6X, c7X, c8X, c9X, c10X, c11X, c12X, c13X, c14X, c15X, c16X, c17X, c18X, c19X, c20X, c21X, c22X, c23X, c24X⟩ := core_rows H n hx
        rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
        all_goals linarith
      · rcases hx with ((((hx | hx) | hx) | hx) | hx) | hx
        · obtain ⟨xiX, kX, alX, p1X, p2X, p3X, p4X, p5X, p6X, p7X, p8X, p9X⟩ := hx
          have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
          all_goals
            rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
            all_goals linarith
        · obtain ⟨xiX, p1X, p2X, p3X, p4X, p5X, p6X, p7X⟩ := hx
          have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
          have x0X := xiX.2 h
          rw [H.single] at x0X
          try unfold k1 lam at *
          all_goals
            rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
            all_goals linarith
        · obtain ⟨xiX, p1X, p2X, p3X, p4X, p5X, p6X⟩ := hx
          have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
          try unfold k1 lam at *
          all_goals
            rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
            all_goals linarith
        · obtain ⟨xiX, p1X, p2X, p3X, p4X, p5X, p6X⟩ := hx
          have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
          try unfold ks k1 lam at *
          all_goals
            rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
            all_goals linarith
        · obtain ⟨xiX, p1X, p2X, p3X, p4X, p5X⟩ := hx
          have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
          try unfold ks k1 lam at *
          all_goals
            rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
            all_goals linarith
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
          all_goals
            rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
            all_goals linarith

theorem tc_k (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : TypeK v h a b c d) 
    {x y : Fin 5 → ℝ} (hx : x ∈ VNM.core v) (hy : y ∈ KK v h a b c d) (gh : y h < x h)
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
  have totX := (sum5 _ n).symm.trans (hx.1.1.trans H.univ)
  obtain ⟨c0X, c1X, c2X, c3X, c4X, c5X, c6X, c7X, c8X, c9X, c10X, c11X, c12X, c13X, c14X, c15X, c16X, c17X, c18X, c19X, c20X, c21X, c22X, c23X, c24X⟩ := core_rows H n hx
  rcases o with ⟨oa, g1a, g2a, g3a⟩ | ⟨ob, g1b, g2b, g3b⟩ | ⟨oc, g1c, g2c, g3c⟩ | ⟨od, g1d, g2d, g3d⟩
  all_goals
    rcases hy with hy | hy
    · obtain ⟨xiY, e1Y, e2Y, e3Y, hcY⟩ := hy
      have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
      rcases hcY with ⟨pY, qY, rY, sY⟩ | ⟨pY, qY, rY⟩
      all_goals linarith
    · obtain ⟨xiY, p1Y, p2Y, p3Y, p4Y, p5Y, p6Y, p7Y, p8Y, p9Y, p10Y, p11Y⟩ := hy
      have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
      all_goals linarith

theorem g4_k (H : Game v) (h5 : H5 v) {h a b c d : Fin 5} (T : TypeK v h a b c d) 
    {x y : Fin 5 → ℝ} (hx : x ∈ VNM.core v ∨ x ∈ KK v h a b c d) (hy : y ∈ KK v h a b c d) (yl : y h < lv v h) (gh : y h < x h)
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
  rcases hy with hy | hy
  · obtain ⟨xiY, e1Y, e2Y, e3Y, hcY⟩ := hy
    have totY := (sum5 _ n).symm.trans (xiY.1.trans H.univ)
    rcases hcY with ⟨pY, qY, rY, sY⟩ | ⟨pY, qY, rY⟩
    all_goals (try (exfalso; linarith))
    all_goals
      rcases hx with hx | hx
      · have totX := (sum5 _ n).symm.trans (hx.1.1.trans H.univ)
        obtain ⟨c0X, c1X, c2X, c3X, c4X, c5X, c6X, c7X, c8X, c9X, c10X, c11X, c12X, c13X, c14X, c15X, c16X, c17X, c18X, c19X, c20X, c21X, c22X, c23X, c24X⟩ := core_rows H n hx
        rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
        all_goals linarith
      · rcases hx with hx | hx
        · obtain ⟨xiX, e1X, e2X, e3X, hcX⟩ := hx
          have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
          rcases hcX with ⟨pX, qX, rX, sX⟩ | ⟨pX, qX, rX⟩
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
      · rcases hx with hx | hx
        · obtain ⟨xiX, e1X, e2X, e3X, hcX⟩ := hx
          have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
          rcases hcX with ⟨pX, qX, rX, sX⟩ | ⟨pX, qX, rX⟩
          all_goals
            rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
            all_goals linarith
        · obtain ⟨xiX, p1X, p2X, p3X, p4X, p5X, p6X, p7X, p8X, p9X, p10X, p11X⟩ := hx
          have totX := (sum5 _ n).symm.trans (xiX.1.trans H.univ)
          all_goals
            rcases o with ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩ | ⟨oe, ol, og1, og2⟩
            all_goals linarith

end VNM.Tops
