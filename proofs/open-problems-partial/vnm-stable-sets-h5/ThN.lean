import N4a
import N4b
import N4c
import TwoP
/-! Theorem N of H5-INTERNAL-BY-HAND-6: no four-set carries a domination between two pieces. -/
namespace VNM.Tops

variable {v : Finset (Fin 5) → ℝ}

set_option linter.all false

/-- Theorem N for a partner `r` of `h`, and Lemma N2, over all piece types. -/
theorem n_core (H : Game v) (h5 : H5 v) {h : Fin 5} {Kh : Set (Fin 5 → ℝ)} (P : IsPieces v h Kh) :
    ∃ a b c d : Fin 5, [h, a, b, c, d].Nodup ∧
      (∀ x ∈ Kh, ∀ y ∈ Kh, y h < x h →
        ((1 - v (Finset.univ.erase a) ≤ x a ∧ y b < x b ∧ y c < x c ∧ y d < x d) ∨
         (1 - v (Finset.univ.erase b) ≤ x b ∧ y a < x a ∧ y c < x c ∧ y d < x d) ∨
         (1 - v (Finset.univ.erase c) ≤ x c ∧ y a < x a ∧ y b < x b ∧ y d < x d) ∨
         (1 - v (Finset.univ.erase d) ≤ x d ∧ y a < x a ∧ y b < x b ∧ y c < x c)) → False) ∧
      (∀ x ∈ Kh, (1 - v (Finset.univ.erase a) ≤ x a ∨ 1 - v (Finset.univ.erase b) ≤ x b ∨
        1 - v (Finset.univ.erase c) ≤ x c ∨ 1 - v (Finset.univ.erase d) ≤ x d) → x h ≤ 7/100) := by
  cases P with
  | none s hs g =>
    have key : ∀ h s : Fin 5, h ≠ s → ∃ b c d : Fin 5, [h, s, b, c, d].Nodup := by decide +kernel
    obtain ⟨b, c, d, n⟩ := key h s hs
    exact ⟨s, b, c, d, n, fun x hx y hy gh o => tn_none H h5 n g hx hy gh o,
      fun x hx o => n2_none H h5 n g hx o⟩
  | one a b c d T =>
    exact ⟨a, b, c, d, T.nodup, fun x hx y hy gh o => tn_one H h5 T hx hy gh o,
      fun x hx o => n2_one H h5 T hx o⟩
  | two a b c d T =>
    exact ⟨a, b, c, d, T.nodup, fun x hx y hy gh o => tn_two H h5 T hx hy gh o,
      fun x hx o => n2_two H h5 T hx o⟩
  | k a b c d T =>
    exact ⟨a, b, c, d, T.nodup, fun x hx y hy gh o => tn_k H h5 T hx hy gh o,
      fun x hx o => n2_k H h5 T hx o⟩
  | m a b c d T =>
    exact ⟨a, b, c, d, T.nodup, fun x hx y hy gh o => tn_m H h5 T hx hy gh o,
      fun x hx o => n2_m H h5 T hx o⟩
  | d a b c d T hE =>
    exact ⟨a, b, c, d, T.nodup, fun x hx y hy gh o => tn_dd H h5 T hE hx hy gh o,
      fun x hx o => n2_dd H h5 T hE hx o⟩
  | n a b c d T hE =>
    exact ⟨a, b, c, d, T.nodup, fun x hx y hy gh o => tn_nn H h5 T hE hx hy gh o,
      fun x hx o => n2_nn H h5 T hE hx o⟩
  | p a b c d T =>
    exact ⟨a, b, c, d, T.nodup, fun x hx y hy gh o => tn_p H h5 T hx hy gh o,
      fun x hx o => n2_p H h5 T hx o⟩
  | g a b c d T =>
    exact ⟨a, b, c, d, T.nodup, fun x hx y hy gh o => tn_g H h5 T hx hy gh o,
      fun x hx o => n2_g H h5 T hx o⟩
  | tail a b c d T =>
    exact ⟨a, b, c, d, T.nodup, fun x hx y hy gh o => tn_tail H h5 T hx hy gh o,
      fun x hx o => n2_tail H h5 T hx o⟩
  | four a b c d T =>
    exact ⟨a, b, c, d, T.nodup, fun x hx y hy gh o => tn_four H h5 T hx hy gh o,
      fun x hx o => n2_four H h5 T hx o⟩
  | fourG a b c d T =>
    exact ⟨a, b, c, d, T.nodup, fun x hx y hy gh o => tn_fourG H h5 T hx hy gh o,
      fun x hx o => n2_fourG H h5 T hx o⟩

/-- **Lemma N2.** A piece point `x` of `h` with `x_r >= m_r` at a partner `r` has `x_h <= .07`. -/
theorem lemma_N2 (H : Game v) (h5 : H5 v) {h r : Fin 5} {Kh : Set (Fin 5 → ℝ)}
    (P : IsPieces v h Kh) (hr : r ≠ h) {x : Fin 5 → ℝ} (hx : x ∈ Kh)
    (o : 1 - v (Finset.univ.erase r) ≤ x r) : x h ≤ 7/100 := by
  obtain ⟨a, b, c, d, n, -, q⟩ := n_core H h5 P
  refine q x hx ?_
  rcases names n r hr with rfl | rfl | rfl | rfl
  exacts [.inl o, .inr (.inl o), .inr (.inr (.inl o)), .inr (.inr (.inr o))]

/-- **Theorem N, one player.** No piece point of `h` dominates a piece point of `h` on a four-set. -/
theorem theorem_N1 (H : Game v) (h5 : H5 v) {h : Fin 5} {Kh : Set (Fin 5 → ℝ)}
    (P : IsPieces v h Kh) {x y : Fin 5 → ℝ} (hx : x ∈ Kh) (hy : y ∈ Kh) {S : Finset (Fin 5)}
    (c4 : S.card = 4) (le : ∑ i ∈ S, x i ≤ v S) : ¬ ∀ i ∈ S, y i < x i := by
  intro gt
  have hS : h ∈ S := by
    rcases theorem_1 H h5 P hy (Finset.card_pos.1 (by omega)) le gt with r | ⟨i, j, e, q⟩
    · exact r
    · obtain ⟨u, w, n, -⟩ := q
      have := Finset.card_le_two (a := i) (b := j)
      rw [← e] at this
      omega
  have key : ∀ S : Finset (Fin 5), S.card = 4 → ∃ r, S = Finset.univ.erase r := by decide +kernel
  obtain ⟨r, rfl⟩ := key S c4
  have hr : r ≠ h := (Finset.mem_erase.1 hS).1.symm
  have s := Finset.sum_erase_add Finset.univ x (Finset.mem_univ r)
  rw [(imp_of_pieces P x hx).1, H.univ] at s
  have xr : 1 - v (Finset.univ.erase r) ≤ x r := by linarith
  have g : ∀ j, j ≠ r → y j < x j := fun j hj => gt j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩)
  obtain ⟨a, b, c, d, n, q, -⟩ := n_core H h5 P
  refine q x hx y hy (g h hr.symm) ?_
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨-, -, -, -⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  rcases names n r hr with rfl | rfl | rfl | rfl
  · exact .inl ⟨xr, g b (Ne.symm ab), g c (Ne.symm ac), g d (Ne.symm ad)⟩
  · exact .inr (.inl ⟨xr, g a ab, g c (Ne.symm bc), g d (Ne.symm bd)⟩)
  · exact .inr (.inr (.inl ⟨xr, g a ac, g b bc, g d (Ne.symm cd)⟩))
  · exact .inr (.inr (.inr ⟨xr, g a ad, g b bd, g c cd⟩))

/-- **Theorem N, two players.** A piece point `x` of `q` dominates no `y` with `y_q >= .11` on a
four-set; every piece point of another player has this (Lemma O). -/
theorem theorem_N2 (H : Game v) (h5 : H5 v) {q : Fin 5} {Kq : Set (Fin 5 → ℝ)}
    (Q : IsPieces v q Kq) {x y : Fin 5 → ℝ} (hx : x ∈ Kq) (yi : y ∈ VNM.imputations v)
    (yq : 11/100 ≤ y q) {S : Finset (Fin 5)} (c4 : S.card = 4) (le : ∑ i ∈ S, x i ≤ v S) :
    ¬ ∀ i ∈ S, y i < x i := by
  intro gt
  have key : ∀ S : Finset (Fin 5), S.card = 4 → ∃ r, S = Finset.univ.erase r := by decide +kernel
  obtain ⟨r, rfl⟩ := key S c4
  have s := Finset.sum_erase_add Finset.univ x (Finset.mem_univ r)
  rw [(imp_of_pieces Q x hx).1, H.univ] at s
  have xr : 1 - v (Finset.univ.erase r) ≤ x r := by linarith
  have f := (H.four _ c4).2
  by_cases e : r = q
  · subst e
    have := (lemma_O H h5 Q hx).1
    linarith
  · have low := lemma_N2 H h5 Q e hx xr
    have := gt q (Finset.mem_erase.2 ⟨Ne.symm e, Finset.mem_univ _⟩)
    linarith

#print axioms theorem_N1
#print axioms theorem_N2

end VNM.Tops
