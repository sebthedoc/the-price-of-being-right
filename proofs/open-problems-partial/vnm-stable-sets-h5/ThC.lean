import C1
import C2
import C3
import ThN
/-! Theorem C of H5-INTERNAL-BY-HAND-6: a low point beats a high point of another player only through a
triple that is bad for both. -/
namespace VNM.Tops

variable {v : Finset (Fin 5) → ℝ}

set_option linter.all false

/-- What a high point of `p` holds: every pair with `p` and every good triple through `p`. -/
structure Held2 (v : Finset (Fin 5) → ℝ) (p : Fin 5) (y : Fin 5 → ℝ) : Prop where
  two : ∀ j, j ≠ p → v {p, j} ≤ y p + y j
  three : ∀ i j, [p, i, j].Nodup → Ex v p {p, i, j} ≤ 0 → v {p, i, j} ≤ y p + y i + y j

theorem held2_mk {p a b c d : Fin 5} (n : [p, a, b, c, d].Nodup) {y : Fin 5 → ℝ}
    (q : v {p, a} ≤ y p + y a ∧ v {p, b} ≤ y p + y b ∧ v {p, c} ≤ y p + y c ∧ v {p, d} ≤ y p + y d ∧
      (Ex v p {p, a, b} ≤ 0 → v {p, a, b} ≤ y p + y a + y b) ∧
      (Ex v p {p, a, c} ≤ 0 → v {p, a, c} ≤ y p + y a + y c) ∧
      (Ex v p {p, a, d} ≤ 0 → v {p, a, d} ≤ y p + y a + y d) ∧
      (Ex v p {p, b, c} ≤ 0 → v {p, b, c} ≤ y p + y b + y c) ∧
      (Ex v p {p, b, d} ≤ 0 → v {p, b, d} ≤ y p + y b + y d) ∧
      (Ex v p {p, c, d} ≤ 0 → v {p, c, d} ≤ y p + y c + y d)) : Held2 v p y := by
  obtain ⟨w1, w2, w3, w4, t1, t2, t3, t4, t5, t6⟩ := q
  constructor
  · intro j hj
    rcases names n j hj with rfl | rfl | rfl | rfl <;> assumption
  · intro i j m
    have m0 := m
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true] at m0
    obtain ⟨⟨hi, hj⟩, ij⟩ := m0
    refine all_pairs n (fun i j => Ex v p {p, i, j} ≤ 0 → v {p, i, j} ≤ y p + y i + y j)
      (fun i j r => ?_) t1 t2 t3 t4 t5 t6 i j (Ne.symm hi) (Ne.symm hj) ij
    rw [Finset.pair_comm j i]
    intro e
    linarith [r e]

/-- Theorem 2 on all piece types: a piece point of `p` at or above the level. -/
theorem held2_of_pieces (H : Game v) (h5 : H5 v) {p : Fin 5} {Kp : Set (Fin 5 → ℝ)}
    (P : IsPieces v p Kp) {y : Fin 5 → ℝ} (hy : y ∈ Kp) (hl : lv v p ≤ y p) : Held2 v p y := by
  cases P with
  | none s hs g =>
    have key : ∀ h s : Fin 5, h ≠ s → ∃ b c d : Fin 5, [h, s, b, c, d].Nodup := by decide +kernel
    obtain ⟨b, c, d, n⟩ := key p s hs
    exact held2_mk n (t2_none H h5 n g hy hl)
  | one a b c d T => exact held2_mk T.nodup (t2_one H h5 T hy hl)
  | two a b c d T => exact held2_mk T.nodup (t2_two H h5 T hy hl)
  | k a b c d T => exact held2_mk T.nodup (t2_k H h5 T hy hl)
  | m a b c d T => exact held2_mk T.nodup (t2_m H h5 T hy hl)
  | d a b c d T hE => exact held2_mk T.nodup (t2_dd H h5 T hE hy hl)
  | n a b c d T hE => exact held2_mk T.nodup (t2_nn H h5 T hE hy hl)
  | p a b c d T => exact held2_mk T.nodup (t2_p H h5 T hy hl)
  | g a b c d T => exact held2_mk T.nodup (t2_g H h5 T hy hl)
  | tail a b c d T => exact held2_mk T.nodup (t2_tail H h5 T hy hl)
  | four a b c d T => exact held2_mk T.nodup (t2_four H h5 T hy hl)
  | fourG a b c d T => exact held2_mk T.nodup (t2_fourG H h5 T hy hl)

/-- A low point of `q`: on the segment, the arm or a lower table, at or below the level. -/
inductive IsLow (v : Finset (Fin 5) → ℝ) (q : Fin 5) (x : Fin 5 → ℝ) : Prop
  | none (s b c d : Fin 5) (n : [q, s, b, c, d].Nodup) (g : ∀ U ∈ tri q, Ex v q U ≤ 0)
      (hx : x ∈ Seg' v q s) : IsLow v q x
  | one (a b c d : Fin 5) (T : TypeA v q a b c d) (hx : x ∈ ArmA v q a b c d) : IsLow v q x
  | two (a b c d : Fin 5) (T : TwoBad v q a b c d)
      (hx : x ∈ PS v q a b c d ∪ PZ v q a b c d ∪ PM v q a b c d ∪ PL v q a b c d) : IsLow v q x
  | k (a b c d : Fin 5) (T : TypeK v q a b c d) (hx : x ∈ ArmA v q a b c d) : IsLow v q x
  | m (a b c d : Fin 5) (T : TypeM v q a b c d)
      (hx : x ∈ PS v q a b c d ∪ PZ v q a b c d ∪ PM v q a b c d ∪ PL v q a b c d) : IsLow v q x
  | d (a b c d : Fin 5) (T : ThreeBad v q a b c d) (hE : 0 ≤ W3.EE v q a b c)
      (hx : x ∈ D3.Low v q a b c d) : IsLow v q x
  | n (a b c d : Fin 5) (T : ThreeBad v q a b c d) (hE : W3.EE v q a b c < 0)
      (hx : x ∈ N3.Low v q a b c d) : IsLow v q x
  | p (a b c d : Fin 5) (T : P3.BadP v q a b c d) (hx : x ∈ P3.Low v q a b c d) : IsLow v q x
  | g (a b c d : Fin 5) (T : PG.BadG v q a b c d) (hx : x ∈ PG.Low v q a b c d) : IsLow v q x
  | tail (a b c d : Fin 5) (T : TL.TailT v q a b c d) (hx : x ∈ N3.Low v q a b c d) : IsLow v q x
  | four (a b c d : Fin 5) (T : FL.FourT v q a b c d) (hx : x ∈ P3.Low v q a b c d) : IsLow v q x
  | fourG (a b c d : Fin 5) (T : FG.FourG v q a b c d) (hx : x ∈ PG.Low v q a b c d) : IsLow v q x

/-- The three facts on a low point: it is a piece point, it holds every pair of partners strictly, and
`y_j >= 0` at every partner. -/
structure LowF (v : Finset (Fin 5) → ℝ) (q : Fin 5) (x : Fin 5 → ℝ) : Prop where
  piece : ∃ Kq, IsPieces v q Kq ∧ x ∈ Kq
  strict : HeldS v q x
  pos : ∀ j, j ≠ q → v {q, j} - lv v q ≤ x j

theorem pos4 {q a b c d : Fin 5} (n : [q, a, b, c, d].Nodup) {x : Fin 5 → ℝ}
    (r : v {q, a} - lv v q ≤ x a ∧ v {q, b} - lv v q ≤ x b ∧ v {q, c} - lv v q ≤ x c ∧
      v {q, d} - lv v q ≤ x d) : ∀ j, j ≠ q → v {q, j} - lv v q ≤ x j := by
  intro j hj
  obtain ⟨r1, r2, r3, r4⟩ := r
  rcases names n j hj with rfl | rfl | rfl | rfl <;> assumption

theorem lowf (H : Game v) (h5 : H5 v) {q : Fin 5} {x : Fin 5 → ℝ} (L : IsLow v q x)
    (hl : x q ≤ lv v q) : LowF v q x := by
  have mx : ∀ (a b : Fin 5), 0 < Ex v q {q, a, b} →
      (∀ U ∈ tri q, 0 < Ex v q U → Ex v q U ≤ Ex v q {q, a, b}) →
      ∀ U ∈ tri q, Ex v q U ≤ Ex v q {q, a, b} := fun a b bad o => mx_of v q a b bad o
  have m3 : ∀ {a b c d : Fin 5} (T : ThreeBad v q a b c d),
      2 * lv v q = v {q, a, b} + v {q, c} + v {q, d} - 1 := fun T =>
    lv_worst H T.nodup T.bab (mx _ _ T.bab fun U hU r => by
      rcases T.only U hU r with rfl | rfl | rfl
      exacts [le_rfl, T.le1, T.le2.trans T.le1])
  cases L with
  | none s b c d n g hx =>
    have hs : q ≠ s := by
      simp only [List.nodup_cons, List.mem_cons, not_or] at n
      exact n.1.1
    exact ⟨⟨_, .none s hs g, .inl hx⟩, seg_held H hs hx, pos4 n (lw_none H h5 n g hx hl)⟩
  | one a b c d T hx =>
    have g2 := lv_worst H T.nodup T.bad (mx _ _ T.bad fun U hU r => by rw [T.only U hU r])
    exact ⟨⟨_, .one a b c d T, .inl hx⟩, heldS T.nodup (pl_arm H T.nodup g2 hx),
      pos4 T.nodup (lw_one H h5 T hx hl)⟩
  | two a b c d T hx =>
    have g2 := lv_worst H T.nodup T.bab (mx _ _ T.bab fun U hU r => by
      rcases T.only U hU r with rfl | rfl
      exacts [le_rfl, T.le])
    refine ⟨⟨_, .two a b c d T, .inl ?_⟩, ?_, pos4 T.nodup (lw_two H h5 T hx hl)⟩
    · rcases hx with ((hx | hx) | hx) | hx
      exacts [.inl (.inl (.inl (.inr hx))), .inl (.inl (.inr hx)), .inl (.inr hx), .inr hx]
    · rcases hx with ((hx | hx) | hx) | hx
      exacts [heldS T.nodup (pl_ps H T.nodup g2 T.bac T.le hx),
        heldS T.nodup (pl_pz H T.nodup g2 T.bac T.le hx),
        heldS T.nodup (pl_pm H T.nodup g2 T.bac T.le hx),
        heldS T.nodup (pl_pl H T.nodup g2 T.bac T.le hx)]
  | k a b c d T hx =>
    have g2 := lv_worst H T.nodup T.bab T.worst.max
    exact ⟨⟨_, .k a b c d T, .inl hx⟩, heldS T.nodup (pl_arm H T.nodup g2 hx),
      pos4 T.nodup (lw_k H h5 T (x := x) hx hl)⟩
  | m a b c d T hx =>
    have g2 := lv_worst H T.nodup (lt_of_lt_of_le T.bac T.le) T.max
    refine ⟨⟨_, .m a b c d T, .inl ?_⟩, ?_, pos4 T.nodup (lw_m H h5 T hx hl)⟩
    · rcases hx with ((hx | hx) | hx) | hx
      exacts [.inl (.inl (.inl (.inr hx))), .inl (.inl (.inr hx)), .inl (.inr hx), .inr hx]
    · rcases hx with ((hx | hx) | hx) | hx
      exacts [heldS T.nodup (pl_ps H T.nodup g2 T.bac T.le hx),
        heldS T.nodup (pl_pz H T.nodup g2 T.bac T.le hx),
        heldS T.nodup (pl_pm H T.nodup g2 T.bac T.le hx),
        heldS T.nodup (pl_pl H T.nodup g2 T.bac T.le hx)]
  | d a b c d T hE hx =>
    exact ⟨⟨_, .d a b c d T hE, .inl (.inr hx)⟩,
      heldS T.nodup (pl_dlow H T.nodup (m3 T) T.bbc T.le1 T.le2 hE hx),
      pos4 T.nodup (lw_dd H h5 T hE hx hl)⟩
  | n a b c d T hE hx =>
    exact ⟨⟨_, .n a b c d T hE, .inl (.inr hx)⟩,
      heldS T.nodup (pl_nlow H T.nodup (m3 T) T.bbc T.le1 T.le2 hE hx),
      pos4 T.nodup (lw_nn H h5 T hE hx hl)⟩
  | p a b c d T hx =>
    have g2 := lv_worst H T.nodup T.bab (mx _ _ T.bab fun U hU r => by
      rcases T.only U hU r with rfl | rfl | rfl
      exacts [le_rfl, T.le1, T.le2.trans T.le1])
    exact ⟨⟨_, .p a b c d T, .inr hx⟩,
      heldS T.nodup (pl_plow H T.nodup g2 T.bbd T.le1 T.le2 T.sig hx),
      pos4 T.nodup (lw_p H h5 T hx hl)⟩
  | g a b c d T hx =>
    have g2 := lv_worst H T.nodup T.bab (mx _ _ T.bab fun U hU r => by
      rcases T.only U hU r with rfl | rfl | rfl
      exacts [le_rfl, T.le1, T.le2.trans T.le1])
    exact ⟨⟨_, .g a b c d T, .inr hx⟩,
      heldS T.nodup ((pl_glow H T.nodup g2 T.bbd T.le1 T.le2 T.sig hx).2 hl),
      pos4 T.nodup (lw_g H h5 T hx hl)⟩
  | tail a b c d T hx =>
    have g2 := lv_worst H T.nodup T.bab (mx _ _ T.bab fun U hU r => by
      rcases T.only U hU r with rfl | rfl | rfl | rfl
      exacts [le_rfl, T.le1, T.le2.trans T.le1, T.lecd])
    have n0 := T.nodup
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true] at n0
    obtain ⟨⟨ha, hb, hc, -⟩, -⟩ := n0
    have Z := TL.zdata H T (h5 q a ha) (h5 q b hb) (h5 q c hc)
    have hE : W3.EE v q a b c < 0 := by
      have E : W3.EE v q a b c = Ex v q {q, a, c} + Ex v q {q, b, c} - Ex v q {q, a, b} := rfl
      have := Z.sc
      have := Z.r0
      linarith
    exact ⟨⟨_, .tail a b c d T, .inl (.inr hx)⟩,
      heldS T.nodup (pl_nlow H T.nodup g2 T.bbc T.le1 T.le2 hE hx),
      pos4 T.nodup (lw_tail H h5 T hx hl)⟩
  | four a b c d T hx =>
    have g2 := lv_worst H T.nodup T.bab (mx _ _ T.bab fun U hU r => by
      rcases T.only U hU r with rfl | rfl | rfl | rfl
      exacts [le_rfl, T.le1, T.le2.trans T.le1, T.lecd])
    exact ⟨⟨_, .four a b c d T, .inl (.inr hx)⟩,
      heldS T.nodup (pl_plow H T.nodup g2 T.bbd T.le1 T.le2 T.sig hx),
      pos4 T.nodup (lw_four H h5 T hx hl)⟩
  | fourG a b c d T hx =>
    have g2 := lv_worst H T.nodup T.bab (mx _ _ T.bab fun U hU r => by
      rcases T.only U hU r with rfl | rfl | rfl | rfl
      exacts [le_rfl, T.le1, T.le2.trans T.le1, T.lecd])
    exact ⟨⟨_, .fourG a b c d T, .inl (.inr hx)⟩,
      heldS T.nodup ((pl_glow H T.nodup g2 T.bbd T.le1 T.le2 T.sig hx).2 hl),
      pos4 T.nodup (lw_fourG H h5 T hx hl)⟩

/-- **Theorem C.** If a low point `x` of `q` dominates, through `S`, a piece point `y` of another player
`p` at or above `p`'s level, then `S` is a triple `{p, q, j}` bad for both; the only other case is a cut
pair of `p` that contains `q` (the pieces here are uncut). -/
theorem theorem_C (H : Game v) (h5 : H5 v) {p q : Fin 5} (pq : p ≠ q) {x : Fin 5 → ℝ}
    (L : IsLow v q x) (xl : x q ≤ lv v q) {Kp : Set (Fin 5 → ℝ)} (P : IsPieces v p Kp)
    {y : Fin 5 → ℝ} (hy : y ∈ Kp) (yh : lv v p ≤ y p) {S : Finset (Fin 5)} (ne : S.Nonempty)
    (le : ∑ i ∈ S, x i ≤ v S) (gt : ∀ i ∈ S, y i < x i) :
    (∃ j, j ≠ p ∧ j ≠ q ∧ S = {p, q, j} ∧ 0 < Ex v p S ∧ 0 < Ex v q S) ∨
      (q ∈ S ∧ ∃ i j, S = {i, j} ∧ CutP v p i j) := by
  have F := lowf H h5 L xl
  obtain ⟨Kq, Q, hx⟩ := F.piece
  have xi := imp_of_pieces Q x hx
  have yi := imp_of_pieces P y hy
  have lt : ∑ i ∈ S, y i < ∑ i ∈ S, x i := Finset.sum_lt_sum_of_nonempty ne gt
  rcases theorem_1 H h5 P hy ne le gt with hp | ⟨i, j, e, c⟩
  swap
  · refine .inr ⟨?_, i, j, e, c⟩
    by_contra hq
    obtain ⟨u, w, n, -⟩ := c
    have ij : i ≠ j := by
      simp only [List.nodup_cons, List.mem_cons, not_or] at n
      exact n.2.1.2.2.1
    have hi : i ≠ q := fun r => hq (by rw [e, r]; simp)
    have hj : j ≠ q := fun r => hq (by rw [e, r]; simp)
    have := F.strict i j hi hj ij
    rw [e, Finset.sum_pair ij] at le
    linarith
  refine .inl ?_
  have G := held2_of_pieces H h5 P hy yh
  have c0 : 0 < S.card := Finset.card_pos.2 ne
  have c5 : S.card ≤ 5 := by simpa using Finset.card_le_univ S
  have five : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 ∨ S.card = 4 ∨ S.card = 5 := by omega
  rcases five with c | c | c | c | c
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 c
    obtain rfl : p = i := by simpa using hp
    rw [Finset.sum_singleton, H.single] at le
    have := yi.2 p
    rw [H.single] at this
    have := gt p (by simp)
    linarith
  · obtain ⟨j, hj, e⟩ : ∃ j, j ≠ p ∧ S = {p, j} := by
      obtain ⟨i, k, ik, rfl⟩ := Finset.card_eq_two.1 c
      rcases Finset.mem_insert.1 hp with r | r
      · exact ⟨k, by rw [r]; exact ik.symm, by rw [r]⟩
      · rw [Finset.mem_singleton] at r
        exact ⟨i, by rw [r]; exact ik, by rw [r, Finset.pair_comm]⟩
    rw [e, Finset.sum_pair hj.symm] at le lt
    rw [Finset.sum_pair hj.symm] at lt
    linarith [G.two j hj]
  · have hq : q ∈ S := by
      by_contra hq
      have := (lemma_T H h5 Q hx c hq).1
      linarith [(H.three S c).2]
    obtain ⟨j, jp, jq, e⟩ : ∃ j, j ≠ p ∧ j ≠ q ∧ S = {p, q, j} := by
      have mq : q ∈ S.erase p := Finset.mem_erase.2 ⟨pq.symm, hq⟩
      have c1 : ((S.erase p).erase q).card = 1 := by
        rw [Finset.card_erase_of_mem mq, Finset.card_erase_of_mem hp, c]
      obtain ⟨j, ej⟩ := Finset.card_eq_one.1 c1
      have mj : j ∈ (S.erase p).erase q := by rw [ej]; simp
      rw [Finset.mem_erase, Finset.mem_erase] at mj
      refine ⟨j, mj.2.1, mj.1, ?_⟩
      rw [← ej, Finset.insert_erase mq, Finset.insert_erase hp]
    have npj : [p, q, j].Nodup := by simp [pq, jp.symm, jq.symm]
    have nqj : [q, p, j].Nodup := by simp [pq.symm, jp.symm, jq.symm]
    have se : ∑ i ∈ S, x i = x p + x q + x j := by rw [e]; exact sum3 x p q j npj
    have sy : ∑ i ∈ S, y i = y p + y q + y j := by rw [e]; exact sum3 y p q j npj
    refine ⟨j, jp, jq, e, ?_, ?_⟩
    · by_contra bad
      have := G.three q j npj (by rw [← e]; exact not_lt.1 bad)
      rw [← e] at this
      linarith
    · by_contra bad
      have E : Ex v q {q, p, j} = v {q, p, j} - v {q, p} - v {q, j} + lv v q := by
        unfold Ex; rw [X_triple q p j nqj]
      have es : ({q, p, j} : Finset (Fin 5)) = S := by rw [e, Finset.insert_comm]
      rw [es] at E
      have h1 := G.two q pq.symm
      have h2 := F.pos j jq
      have h3 := gt p hp
      have h4 := gt q hq
      rw [Finset.pair_comm q p] at E
      linarith [not_lt.1 bad]
  · refine absurd gt (theorem_N2 H h5 Q hx yi ?_ c le)
    exact (lemma_O H h5 P hy).2 q pq.symm
  · have e : S = Finset.univ := Finset.eq_univ_of_card S (by simp [c])
    rw [e, xi.1, yi.1] at lt
    exact absurd lt (lt_irrefl _)

#print axioms theorem_C
#print axioms held2_of_pieces

end VNM.Tops
