import CutK

/-!
Two players with cut pieces.  Everything is reduced to four named cases `OpenLH`, `OpenHH`,
`OpenTight`, `OpenHL`; internal stability of the core plus all cut pieces follows from them.
-/

set_option maxHeartbeats 1000000

namespace VNM.Tops

variable {v : Finset (Fin 5) → ℝ}

/-- A point of a cut list is a `Z`/`Z_p` point, a point of the segment, arm or a lower table, or a
point at or above the level. -/
theorem classify_pt (H : Game v) {h : Fin 5} {Kh Kc : Set (Fin 5 → ℝ)} (C : IsCut v h Kh Kc)
    {x : Fin 5 → ℝ} (hx : x ∈ Kc) : IsZ v h x ∨ IsLow v h x ∨ lv v h ≤ x h := by
  have zs : x ∈ Zs v h → IsZ v h x := by
    intro q
    simp only [Zs, Set.mem_iUnion] at q
    obtain ⟨p, hp, q⟩ := q
    exact .zp p hp q
  have hi : ∀ k : ℝ, 0 ≤ k → x h = lv v h + k → lv v h ≤ x h := fun k k0 e => by linarith
  have pw : ∀ a b c d, x ∈ PW v h a b c d → lv v h ≤ x h := by
    rintro a b c d ⟨-, k, al, k0, -, -, -, e, -⟩
    exact hi k k0 e
  have w3 : ∀ a b c d, x ∈ W3.W v h a b c d → lv v h ≤ x h := by
    rintro a b c d ⟨-, k, s, k0, -, -, -, e, -⟩
    exact hi k k0 e
  have pu : ∀ a b c d, x ∈ P3.U v h a b c d → lv v h ≤ x h := by
    rintro a b c d ⟨-, k, al, be, k0, -, -, -, -, -, e, -⟩
    exact hi k k0 e
  have gu : ∀ a b c d, x ∈ PG.Upp v h a b c d → lv v h ≤ x h := by
    rintro a b c d ⟨-, k, al, be, ga, de, q, e, -⟩
    exact hi k q.1 e
  have gf : ∀ a b c d, x ∈ FG.Upp4 v h a b c d → lv v h ≤ x h := by
    rintro a b c d ⟨-, k, al, be, ga, de, q, e, -⟩
    rcases q with q | q
    exacts [hi k q.1 e, hi k q.1 e]
  cases C with
  | none s hs g =>
    rcases hx with hx | hx
    · have key : ∀ h s : Fin 5, h ≠ s → ∃ b c d : Fin 5, [h, s, b, c, d].Nodup := by
        decide +kernel
      obtain ⟨b, c, d, n⟩ := key h s hs
      exact .inr (.inl (.none s b c d n g hx))
    · exact .inl (zs hx)
  | one a b c d T =>
    rcases hx with hx | hx
    exacts [.inr (.inl (.one a b c d T hx)), .inl (zs hx)]
  | k a b c d T =>
    rcases hx with hx | hx
    exacts [.inr (.inl (.k a b c d T hx)), .inl (.k a b c d T hx)]
  | two a b c d T =>
    rcases hx with ((((hx | hx) | hx) | hx) | hx) | hx
    exacts [.inr (.inr (pw _ _ _ _ hx.1)),
      .inr (.inl (.two a b c d T (.inl (.inl (.inl hx))))),
      .inr (.inl (.two a b c d T (.inl (.inl (.inr hx))))),
      .inr (.inl (.two a b c d T (.inl (.inr hx)))),
      .inr (.inl (.two a b c d T (.inr hx))), .inl (zs hx)]
  | m a b c d T =>
    rcases hx with ((((hx | hx) | hx) | hx) | hx) | hx
    exacts [.inr (.inr (pw _ _ _ _ hx.1)),
      .inr (.inl (.m a b c d T (.inl (.inl (.inl hx))))),
      .inr (.inl (.m a b c d T (.inl (.inl (.inr hx))))),
      .inr (.inl (.m a b c d T (.inl (.inr hx)))),
      .inr (.inl (.m a b c d T (.inr hx))), .inl (.m a b c d T hx)]
  | d a b c d T hE =>
    rcases hx with (hx | hx) | hx
    exacts [.inr (.inr (w3 _ _ _ _ hx.1)), .inr (.inl (.d a b c d T hE hx)), .inl (zs hx)]
  | n a b c d T hE =>
    rcases hx with (hx | hx) | hx
    exacts [.inr (.inr (w3 _ _ _ _ hx.1)), .inr (.inl (.n a b c d T hE hx)), .inl (zs hx)]
  | p a b c d T =>
    rcases hx with hx | hx
    exacts [.inr (.inr (pu _ _ _ _ hx.1)), .inr (.inl (.p a b c d T hx))]
  | g a b c d T =>
    rcases hx with hx | hx
    exacts [.inr (.inr (gu _ _ _ _ hx.1)), .inr (.inl (.g a b c d T hx))]
  | tail a b c d T =>
    rcases hx with (hx | hx) | hx
    exacts [.inr (.inr (w3 _ _ _ _ hx.1)), .inr (.inl (.tail a b c d T hx)),
      .inl (.tail a b c d T hx)]
  | four a b c d T =>
    rcases hx with (hx | hx) | hx
    exacts [.inr (.inr (pu _ _ _ _ hx.1)), .inr (.inl (.four a b c d T hx)),
      .inl (.four a b c d T hx)]
  | fourG a b c d T =>
    rcases hx with (hx | hx) | hx
    exacts [.inr (.inr (gf _ _ _ _ hx.1)), .inr (.inl (.fourG a b c d T hx)),
      .inl (.fourG a b c d T hx)]

/-- The setting of the open cases: `x` a point of `q`, `y` a point of `p`. -/
structure Pair (v : Finset (Fin 5) → ℝ) (p q : Fin 5) (x y : Fin 5 → ℝ) : Prop where
  ne : p ≠ q
  xm : ∃ Kq Cq, IsCut v q Kq Cq ∧ x ∈ Cq
  ym : ∃ Kp Cp, IsCut v p Kp Cp ∧ y ∈ Cp
  xz : ¬ IsZ v q x
  yz : ¬ IsZ v p y

/-- O1: a low point over a point at or above the level, through a triple bad for both. -/
def OpenLH (v : Finset (Fin 5) → ℝ) : Prop :=
  ∀ p q j x y, Pair v p q x y → [p, q, j].Nodup →
    IsLow v q x → x q < lv v q → lv v p ≤ y p →
    0 < Ex v p {p, q, j} → 0 < Ex v q {p, q, j} →
    x p + x q + x j ≤ v {p, q, j} → y p < x p → y q < x q → y j < x j → False

/-- O2: both at or above the level, through a triple bad for both. -/
def OpenHH (v : Finset (Fin 5) → ℝ) : Prop :=
  ∀ p q j x y, Pair v p q x y → [p, q, j].Nodup →
    lv v q ≤ x q → lv v p ≤ y p →
    0 < Ex v p {p, q, j} → 0 < Ex v q {p, q, j} →
    x p + x q + x j ≤ v {p, q, j} → y p < x p → y q < x q → y j < x j → False

/-- O3: both at or above the level, through a triple bad for `p`, not bad for `q`, at which `x` is
tight. -/
def OpenTight (v : Finset (Fin 5) → ℝ) : Prop :=
  ∀ p q j x y, Pair v p q x y → [p, q, j].Nodup →
    lv v q ≤ x q → lv v p ≤ y p →
    0 < Ex v p {p, q, j} → Ex v q {p, q, j} ≤ 0 →
    x p + x q + x j = v {p, q, j} → y p < x p → y q < x q → y j < x j → False

/-- O4: a point at or above the level over a low point, through `pq`, a pair `pj` at which `x` is
tight, or a triple `pqj`. -/
def OpenHL (v : Finset (Fin 5) → ℝ) : Prop :=
  ∀ p q x y, Pair v p q x y → lv v q ≤ x q → IsLow v p y → y p < lv v p →
    (x p + x q ≤ v {p, q} → y p < x p → y q < x q → False) ∧
    (∀ j, [p, q, j].Nodup → x p + x j = v {p, j} → y p < x p → y j < x j → False) ∧
    (∀ j, [p, q, j].Nodup → x p + x q + x j ≤ v {p, q, j} → y p < x p → y q < x q →
      y j < x j → False)

/-- **Two players**: a point of `q` does not dominate a point of `p`, given the four open cases. -/
theorem two_player (H : Game v) (h5 : H5 v) (O1 : OpenLH v) (O2 : OpenHH v) (O3 : OpenTight v)
    (O4 : OpenHL v) {p q : Fin 5} (pq : p ≠ q) {Kp Cp Kq Cq : Set (Fin 5 → ℝ)}
    (Dp : IsCut v p Kp Cp) (Dq : IsCut v q Kq Cq) {x y : Fin 5 → ℝ} (hx : x ∈ Cq) (hy : y ∈ Cp) :
    ¬ VNM.Dominates v x y := by
  intro dom
  have hxK := Dq.subset hx
  have hyK := Dp.subset hy
  have Px := Dq.isPieces
  have Py := Dp.isPieces
  by_cases xz : IsZ v q x
  · exact (theorem_A H h5 pq.symm Py xz hyK).1 dom
  by_cases yz : IsZ v p y
  · exact (theorem_A H h5 pq Px yz hxK).2 dom
  have P : Pair v p q x y := ⟨pq, ⟨_, _, Dq, hx⟩, ⟨_, _, Dp, hy⟩, xz, yz⟩
  obtain ⟨S, ne, le, gt⟩ := dom
  have xi : x ∈ VNM.imputations v := imp_of_pieces Px x hxK
  have yi : y ∈ VNM.imputations v := imp_of_pieces Py y hyK
  have lt : ∑ i ∈ S, y i < ∑ i ∈ S, x i := Finset.sum_lt_sum_of_nonempty ne gt
  have fx := full_of_cutpieces H h5 Dq x hx
  have fy := full_of_cutpieces H h5 Dp y hy
  have yq : 11 / 100 ≤ y q := (lemma_O H h5 Py hyK).2 q pq.symm
  have pS : p ∈ S := by
    by_contra np
    rcases theorem_1 H h5 Py hyK ne le gt with r | ⟨i, j, e, c⟩
    · exact np r
    obtain ⟨hi, hj, ij⟩ := c.ne
    have := fy i j hi hj ij
    rw [e, Finset.sum_pair ij] at le
    rw [e, Finset.sum_pair ij, Finset.sum_pair ij] at lt
    linarith
  have c0 : 0 < S.card := Finset.card_pos.2 ne
  have c5 : S.card ≤ 5 := by simpa using Finset.card_le_univ S
  have five : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 ∨ S.card = 4 ∨ S.card = 5 := by omega
  have yl' : y p < lv v p → IsLow v p y := fun h => by
    rcases classify_pt H Dp hy with r | r | r
    · exact absurd r yz
    · exact r
    · linarith
  have xl' : x q < lv v q → IsLow v q x := fun h => by
    rcases classify_pt H Dq hx with r | r | r
    · exact absurd r xz
    · exact r
    · linarith
  rcases five with c | c | c | c | c
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 c
    rw [Finset.sum_singleton] at le
    rw [H.single] at le
    have a := gt i (Finset.mem_singleton_self i)
    have := yi.2 i
    rw [H.single] at this
    linarith
  · obtain ⟨j, hj, e⟩ : ∃ j, j ≠ p ∧ S = {p, j} := by
      obtain ⟨i, k, ik, rfl⟩ := Finset.card_eq_two.1 c
      rcases Finset.mem_insert.1 pS with r | r
      · exact ⟨k, by rw [r]; exact ik.symm, by rw [r]⟩
      · rw [Finset.mem_singleton] at r
        exact ⟨i, by rw [r]; exact ik, by rw [r, Finset.pair_comm]⟩
    have pj : p ≠ j := hj.symm
    have gp := gt p pS
    have gj := gt j (by rw [e]; simp)
    rw [e, Finset.sum_pair pj] at le
    by_cases yl : y p < lv v p
    swap
    · have G := held2_of_pieces H h5 Py hyK (not_lt.1 yl)
      linarith [G.two j hj]
    by_cases xl : x q < lv v q
    · exact theorem_LL H h5 pq (xl' xl) xl.le (yl' yl) yl.le
        ⟨S, ne, by rw [e, Finset.sum_pair pj]; exact le, gt⟩
    obtain ⟨o1, o2, -⟩ := O4 p q x y P (not_lt.1 xl) (yl' yl) yl
    by_cases jq : j = q
    · subst jq
      exact o1 le gp gj
    have n3 : [p, q, j].Nodup := by simp [pq, pj, Ne.symm jq]
    have tight : x p + x j = v {p, j} := le_antisymm le (fx p j pq (jq) pj)
    exact o2 j n3 tight gp gj
  · have c1 : (S.erase p).card = 2 := by rw [Finset.card_erase_of_mem pS, c]
    have qS : q ∈ S := by
      by_contra nq
      have a := (lemma_T H h5 Px hxK c nq).1
      have b := (H.three S c).2
      linarith
    obtain ⟨j, jp, jq, e⟩ : ∃ j, j ≠ p ∧ j ≠ q ∧ S = {p, q, j} := by
      have mq : q ∈ S.erase p := Finset.mem_erase.2 ⟨pq.symm, qS⟩
      have c2 : ((S.erase p).erase q).card = 1 := by rw [Finset.card_erase_of_mem mq, c1]
      obtain ⟨j, ej⟩ := Finset.card_eq_one.1 c2
      have mj : j ∈ (S.erase p).erase q := by rw [ej]; simp
      have m1 := Finset.mem_erase.1 mj
      have m2 := Finset.mem_erase.1 m1.2
      refine ⟨j, m2.1, m1.1, ?_⟩
      rw [← ej, Finset.insert_erase mq, Finset.insert_erase pS]
    have n3 : [p, q, j].Nodup := by simp [pq, Ne.symm jp, Ne.symm jq]
    have sx : ∑ k ∈ S, x k = x p + x q + x j := by rw [e]; exact sum3 x p q j n3
    have sy : ∑ k ∈ S, y k = y p + y q + y j := by rw [e]; exact sum3 y p q j n3
    have gp := gt p pS
    have gq := gt q qS
    have gj := gt j (by rw [e]; simp)
    have X : x p + x q + x j ≤ v {p, q, j} := by rw [← sx, ← e]; exact le
    by_cases yl : y p < lv v p
    · by_cases xl : x q < lv v q
      · exact theorem_LL H h5 pq (xl' xl) xl.le (yl' yl) yl.le ⟨S, ne, le, gt⟩
      obtain ⟨-, -, o3⟩ := O4 p q x y P (not_lt.1 xl) (yl' yl) yl
      exact o3 j n3 X gp gq gj
    have yh := not_lt.1 yl
    have bp : 0 < Ex v p {p, q, j} := by
      by_contra good
      have G := held2_of_pieces H h5 Py hyK yh
      have := G.three q j n3 (not_lt.1 good)
      rw [← e] at this
      linarith
    by_cases xl : x q < lv v q
    · rcases theorem_C H h5 pq (xl' xl) xl.le Py hyK yh ne le gt with
        ⟨k, -, -, e', -, bq⟩ | ⟨-, i, k, e', cut⟩
      · rw [e] at bq
        exact O1 p q j x y P n3 (xl' xl) xl yh bp bq X gp gq gj
      · rw [e'] at c
        rw [Finset.card_pair cut.ne.2.2] at c
        exact absurd c (by decide)
    have xh := not_lt.1 xl
    by_cases bq : 0 < Ex v q {p, q, j}
    · exact O2 p q j x y P n3 xh yh bp bq X gp gq gj
    have G := held2_of_pieces H h5 Px hxK xh
    have e2 : ({q, p, j} : Finset (Fin 5)) = {p, q, j} := Finset.insert_comm q p {j}
    have n3' : [q, p, j].Nodup := by simp [pq.symm, Ne.symm jp, Ne.symm jq]
    have := G.three p j n3' (by rw [e2]; exact not_lt.1 bq)
    rw [e2] at this
    exact O3 p q j x y P n3 xh yh bp (not_lt.1 bq) (le_antisymm X (by linarith)) gp gq gj
  · exact theorem_N2 H h5 Px hxK yi yq c le gt
  · have e : S = Finset.univ := Finset.eq_univ_of_card S (by simp [c])
    rw [e, xi.1, yi.1] at lt
    exact absurd lt (lt_irrefl _)

/-- **Internal stability** of the core plus all cut pieces, given the four open cases. -/
theorem internal_of_open (H : Game v) (h5 : H5 v) (O1 : OpenLH v) (O2 : OpenHH v)
    (O3 : OpenTight v) (O4 : OpenHL v) (Kh Kc : Fin 5 → Set (Fin 5 → ℝ))
    (C : ∀ h, IsCut v h (Kh h) (Kc h)) :
    ∀ x ∈ VNM.core v ∪ ⋃ h, Kc h, ∀ y ∈ VNM.core v ∪ ⋃ h, Kc h, ¬ VNM.Dominates v x y := by
  intro x hx y hy dom
  rcases hy with hy | hy
  · obtain ⟨S, ne, le, gt⟩ := dom
    have lt : ∑ i ∈ S, y i < ∑ i ∈ S, x i := Finset.sum_lt_sum_of_nonempty ne gt
    have := hy.2 S
    linarith
  obtain ⟨p, hy⟩ := Set.mem_iUnion.1 hy
  rcases hx with hx | hx
  · exact one_player_cut H h5 (C p) (.inl hx) hy dom
  obtain ⟨q, hx⟩ := Set.mem_iUnion.1 hx
  by_cases pq : p = q
  · subst pq
    exact one_player_cut H h5 (C p) (.inr hx) hy dom
  exact two_player H h5 O1 O2 O3 O4 pq (C p) (C q) hx hy dom

#print axioms two_player
#print axioms internal_of_open

end VNM.Tops
