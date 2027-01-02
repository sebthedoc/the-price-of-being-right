import OwnTF5
import O1
import O2
import O3
import ThLL
/-! Internal stability of one player's pieces through every coalition. -/
namespace VNM.Tops

variable {v : Finset (Fin 5) → ℝ}

set_option linter.all false

/-- All the own-stability theorems, over every piece type. -/
theorem own_of_pieces (H : Game v) (h5 : H5 v) {h : Fin 5} {Kh : Set (Fin 5 → ℝ)}
    (P : IsPieces v h Kh) : OwnStable v h Kh := by
  cases P with
  | none s hs g => exact ownH H (ownG_hi H hs g)
  | one a b c d T => exact ownH H (ownA_hi H T)
  | two a b c d T => exact ownH H (ownTwo_hi H T)
  | k a b c d T => exact ownK H T
  | m a b c d T => exact ownM H T
  | d a b c d T hE => exact ownD0 H T hE
  | n a b c d T hE => exact ownN0 H T hE
  | p a b c d T => exact ownP H T
  | g a b c d T => exact ownPG H T
  | tail a b c d T =>
    have n0 := T.nodup
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true] at n0
    obtain ⟨⟨ha, hb, hc, -⟩, -⟩ := n0
    exact TL.ownTail H T (h5 h a ha) (h5 h b hb) (h5 h c hc)
  | four a b c d T => exact FL.ownFourP H T
  | fourG a b c d T => exact FG.ownFourG H T

/-- Good triples against a point below the level, and core points against pieces on four-sets. -/
theorem o_core (H : Game v) (h5 : H5 v) {h : Fin 5} {Kh : Set (Fin 5 → ℝ)} (P : IsPieces v h Kh) :
    ∃ a b c d : Fin 5, [h, a, b, c, d].Nodup ∧
      (∀ x ∈ VNM.core v, ∀ y ∈ Kh, y h < x h →
        ((1 - v (Finset.univ.erase a) ≤ x a ∧ y b < x b ∧ y c < x c ∧ y d < x d) ∨
         (1 - v (Finset.univ.erase b) ≤ x b ∧ y a < x a ∧ y c < x c ∧ y d < x d) ∨
         (1 - v (Finset.univ.erase c) ≤ x c ∧ y a < x a ∧ y b < x b ∧ y d < x d) ∨
         (1 - v (Finset.univ.erase d) ≤ x d ∧ y a < x a ∧ y b < x b ∧ y c < x c)) → False) ∧
      (∀ x, (x ∈ VNM.core v ∨ x ∈ Kh) → ∀ y ∈ Kh, y h < lv v h → y h < x h →
        ((Ex v h {h, a, b} ≤ 0 ∧ x h + x a + x b ≤ v {h, a, b} ∧ y a < x a ∧ y b < x b) ∨
         (Ex v h {h, a, c} ≤ 0 ∧ x h + x a + x c ≤ v {h, a, c} ∧ y a < x a ∧ y c < x c) ∨
         (Ex v h {h, a, d} ≤ 0 ∧ x h + x a + x d ≤ v {h, a, d} ∧ y a < x a ∧ y d < x d) ∨
         (Ex v h {h, b, c} ≤ 0 ∧ x h + x b + x c ≤ v {h, b, c} ∧ y b < x b ∧ y c < x c) ∨
         (Ex v h {h, b, d} ≤ 0 ∧ x h + x b + x d ≤ v {h, b, d} ∧ y b < x b ∧ y d < x d) ∨
         (Ex v h {h, c, d} ≤ 0 ∧ x h + x c + x d ≤ v {h, c, d} ∧ y c < x c ∧ y d < x d)) → False) := by
  cases P with
  | none s hs g =>
    have key : ∀ h s : Fin 5, h ≠ s → ∃ b c d : Fin 5, [h, s, b, c, d].Nodup := by decide +kernel
    obtain ⟨b, c, d, n⟩ := key h s hs
    exact ⟨s, b, c, d, n, fun x hx y hy gh o => tc_none H h5 n g hx hy gh o,
      fun x hx y hy yl gh o => g4_none H h5 n g hx hy yl gh o⟩
  | one a b c d T =>
    exact ⟨a, b, c, d, T.nodup, fun x hx y hy gh o => tc_one H h5 T hx hy gh o,
      fun x hx y hy yl gh o => g4_one H h5 T hx hy yl gh o⟩
  | two a b c d T =>
    exact ⟨a, b, c, d, T.nodup, fun x hx y hy gh o => tc_two H h5 T hx hy gh o,
      fun x hx y hy yl gh o => g4_two H h5 T hx hy yl gh o⟩
  | k a b c d T =>
    exact ⟨a, b, c, d, T.nodup, fun x hx y hy gh o => tc_k H h5 T hx hy gh o,
      fun x hx y hy yl gh o => g4_k H h5 T hx hy yl gh o⟩
  | m a b c d T =>
    exact ⟨a, b, c, d, T.nodup, fun x hx y hy gh o => tc_m H h5 T hx hy gh o,
      fun x hx y hy yl gh o => g4_m H h5 T hx hy yl gh o⟩
  | d a b c d T hE =>
    exact ⟨a, b, c, d, T.nodup, fun x hx y hy gh o => tc_dd H h5 T hE hx hy gh o,
      fun x hx y hy yl gh o => g4_dd H h5 T hE hx hy yl gh o⟩
  | n a b c d T hE =>
    exact ⟨a, b, c, d, T.nodup, fun x hx y hy gh o => tc_nn H h5 T hE hx hy gh o,
      fun x hx y hy yl gh o => g4_nn H h5 T hE hx hy yl gh o⟩
  | p a b c d T =>
    exact ⟨a, b, c, d, T.nodup, fun x hx y hy gh o => tc_p H h5 T hx hy gh o,
      fun x hx y hy yl gh o => g4_p H h5 T hx hy yl gh o⟩
  | g a b c d T =>
    exact ⟨a, b, c, d, T.nodup, fun x hx y hy gh o => tc_g H h5 T hx hy gh o,
      fun x hx y hy yl gh o => g4_g H h5 T hx hy yl gh o⟩
  | tail a b c d T =>
    exact ⟨a, b, c, d, T.nodup, fun x hx y hy gh o => tc_tail H h5 T hx hy gh o,
      fun x hx y hy yl gh o => g4_tail H h5 T hx hy yl gh o⟩
  | four a b c d T =>
    exact ⟨a, b, c, d, T.nodup, fun x hx y hy gh o => tc_four H h5 T hx hy gh o,
      fun x hx y hy yl gh o => g4_four H h5 T hx hy yl gh o⟩
  | fourG a b c d T =>
    exact ⟨a, b, c, d, T.nodup, fun x hx y hy gh o => tc_fourG H h5 T hx hy gh o,
      fun x hx y hy yl gh o => g4_fourG H h5 T hx hy yl gh o⟩

/-- **One player.** No core point and no point of `h`'s pieces dominates a point of `h`'s pieces,
through any coalition, except possibly a cut pair of `h` (the pieces here are uncut). -/
theorem one_player (H : Game v) (h5 : H5 v) {h : Fin 5} {Kh : Set (Fin 5 → ℝ)} (P : IsPieces v h Kh)
    {x : Fin 5 → ℝ} (hx : x ∈ VNM.core v ∪ Kh) {y : Fin 5 → ℝ} (hy : y ∈ Kh) {S : Finset (Fin 5)}
    (ne : S.Nonempty) (le : ∑ i ∈ S, x i ≤ v S) (gt : ∀ i ∈ S, y i < x i) :
    ∃ i j, S = {i, j} ∧ CutP v h i j := by
  by_contra nc
  have yi := imp_of_pieces P y hy
  have xi : x ∈ VNM.imputations v := by
    rcases hx with q | q
    exacts [q.1, imp_of_pieces P x q]
  have lt : ∑ i ∈ S, y i < ∑ i ∈ S, x i := Finset.sum_lt_sum_of_nonempty ne gt
  have short : ∑ i ∈ S, y i < v S := lt_of_lt_of_le lt le
  have own := own_of_pieces H h5 P x hx y hy S
  have c0 : 0 < S.card := Finset.card_pos.2 ne
  have c5 : S.card ≤ 5 := by simpa using Finset.card_le_univ S
  have five : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 ∨ S.card = 4 ∨ S.card = 5 := by omega
  rcases five with c | c | c | c | c
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 c
    rw [Finset.sum_singleton, H.single] at short
    have := yi.2 i
    rw [H.single] at this
    linarith
  · by_cases hS : h ∈ S
    · obtain ⟨j, hj, e⟩ : ∃ j, j ≠ h ∧ S = {h, j} := by
        obtain ⟨i, k, ik, rfl⟩ := Finset.card_eq_two.1 c
        rcases Finset.mem_insert.1 hS with r | r
        · exact ⟨k, by rw [r]; exact ik.symm, by rw [r]⟩
        · rw [Finset.mem_singleton] at r
          exact ⟨i, by rw [r]; exact ik, by rw [r, Finset.pair_comm]⟩
      by_cases yl : y h < lv v h
      · exact own (.inr ⟨yl, j, hj, e⟩) le gt
      · have G := held2_of_pieces H h5 P hy (not_lt.1 yl)
        rw [e, Finset.sum_pair hj.symm] at short
        linarith [G.two j hj]
    · obtain ⟨i, j, ij, e⟩ := Finset.card_eq_two.1 c
      have hi : i ≠ h := fun r => hS (by rw [e, r]; simp)
      have hj : j ≠ h := fun r => hS (by rw [e, r]; simp)
      rw [e, Finset.sum_pair ij] at short
      rcases heldC_of_pieces H h5 P y hy i j hi hj ij with r | r | r
      · linarith
      · exact nc ⟨i, j, e, r⟩
      · exact nc ⟨j, i, e.trans (Finset.pair_comm i j), r⟩
  · by_cases hS : h ∈ S
    swap
    · have := (lemma_T H h5 P hy c hS).2
      linarith
    have c1 : (S.erase h).card = 2 := by rw [Finset.card_erase_of_mem hS, c]
    obtain ⟨i, j, ij, ej⟩ := Finset.card_eq_two.1 c1
    have mi : i ∈ S.erase h := by rw [ej]; simp
    have mj : j ∈ S.erase h := by rw [ej]; simp
    have hi := Finset.ne_of_mem_erase mi
    have hj := Finset.ne_of_mem_erase mj
    have e : S = {h, i, j} := by rw [← ej, Finset.insert_erase hS]
    have n3 : [h, i, j].Nodup := by simp [hi.symm, hj.symm, ij]
    have sx : ∑ k ∈ S, x k = x h + x i + x j := by rw [e]; exact sum3 x h i j n3
    have sy : ∑ k ∈ S, y k = y h + y i + y j := by rw [e]; exact sum3 y h i j n3
    by_cases bad : 0 < Ex v h S
    · refine own (.inl ?_) le gt
      exact Finset.mem_filter.2 ⟨by rw [e]; exact tri_mem h i j n3, bad⟩
    by_cases yl : y h < lv v h
    swap
    · have G := held2_of_pieces H h5 P hy (not_lt.1 yl)
      have := G.three i j n3 (by rw [← e]; exact not_lt.1 bad)
      rw [← e] at this
      linarith
    obtain ⟨a, b, cc, d, n, -, q⟩ := o_core H h5 P
    have gh := gt h hS
    have gi := gt i (Finset.mem_of_mem_erase mi)
    have gj := gt j (Finset.mem_of_mem_erase mj)
    have E : Ex v h {h, i, j} ≤ 0 := by rw [← e]; exact not_lt.1 bad
    have X : x h + x i + x j ≤ v {h, i, j} := by rw [← sx, ← e]; exact le
    refine q x hx y hy yl gh ?_
    by_contra no
    simp only [not_or] at no
    obtain ⟨o1, o2, o3, o4, o5, o6⟩ := no
    have key := all_pairs n (fun i j => ¬ (Ex v h {h, i, j} ≤ 0 ∧ x h + x i + x j ≤ v {h, i, j} ∧
        y i < x i ∧ y j < x j)) (fun i j r s => by
      obtain ⟨s1, s2, s3, s4⟩ := s
      rw [Finset.pair_comm j i] at s1 s2
      exact r ⟨s1, by linarith, s4, s3⟩) o1 o2 o3 o4 o5 o6 i j hi hj ij
    exact key ⟨E, X, gi, gj⟩
  · have key : ∀ S : Finset (Fin 5), S.card = 4 → ∃ r, S = Finset.univ.erase r := by
      decide +kernel
    rcases hx with hx | hx
    swap
    · exact theorem_N1 H h5 P hx hy c le gt
    obtain ⟨r, e⟩ := key S c
    have s := Finset.sum_erase_add Finset.univ x (Finset.mem_univ r)
    rw [← e, xi.1, H.univ] at s
    have xr : 1 - v (Finset.univ.erase r) ≤ x r := by rw [← e]; linarith
    have g : ∀ j, j ≠ r → y j < x j := fun j hj =>
      gt j (by rw [e]; exact Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩)
    by_cases rh : r = h
    · subst rh
      have sy := Finset.sum_erase_add Finset.univ y (Finset.mem_univ r)
      rw [← e, yi.1, H.univ] at sy
      have := (lemma_O H h5 P hy).1
      have := (H.four S c).2
      linarith
    obtain ⟨a, b, cc, d, n, q, -⟩ := o_core H h5 P
    refine q x hx y hy (g h (Ne.symm rh)) ?_
    have n0 := n
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true] at n0
    obtain ⟨⟨-, -, -, -⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
    rcases names n r rh with rfl | rfl | rfl | rfl
    · exact .inl ⟨xr, g b (Ne.symm ab), g cc (Ne.symm ac), g d (Ne.symm ad)⟩
    · exact .inr (.inl ⟨xr, g a ab, g cc (Ne.symm bc), g d (Ne.symm bd)⟩)
    · exact .inr (.inr (.inl ⟨xr, g a ac, g b bc, g d (Ne.symm cd)⟩))
    · exact .inr (.inr (.inr ⟨xr, g a ad, g b bd, g cc cd⟩))
  · have e : S = Finset.univ := Finset.eq_univ_of_card S (by simp [c])
    rw [e, xi.1, yi.1] at lt
    exact absurd lt (lt_irrefl _)

#print axioms one_player

end VNM.Tops
