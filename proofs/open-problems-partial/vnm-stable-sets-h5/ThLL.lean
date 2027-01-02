import ThC
/-! Theorem LL of H5-INTERNAL-BY-HAND: a low point dominates no low point of another player. -/
namespace VNM.Tops

variable {v : Finset (Fin 5) → ℝ}

set_option linter.all false

/-- **Theorem LL.** No low point of `q` dominates a low point of another player `p`. -/
theorem theorem_LL (H : Game v) (h5 : H5 v) {p q : Fin 5} (pq : p ≠ q) {x y : Fin 5 → ℝ}
    (L : IsLow v q x) (xl : x q ≤ lv v q) (M : IsLow v p y) (yl : y p ≤ lv v p) :
    ¬ VNM.Dominates v x y := by
  rintro ⟨S, ne, le, gt⟩
  have F := lowf H h5 L xl
  have G := lowf H h5 M yl
  obtain ⟨Kq, Q, hx⟩ := F.piece
  obtain ⟨Kp, P, hy⟩ := G.piece
  have xi := imp_of_pieces Q x hx
  have yi := imp_of_pieces P y hy
  have lt : ∑ i ∈ S, y i < ∑ i ∈ S, x i := Finset.sum_lt_sum_of_nonempty ne gt
  by_cases hq : q ∈ S
  · have h1 := gt q hq
    have h2 := G.pos q pq.symm
    have w := (H.two {p, q} (Finset.card_pair pq)).1
    have g1 := lv_small H p
    have g2 := lv_small H q
    linarith
  have c5 : S.card ≤ 4 := by
    have := Finset.card_le_card (show S ⊆ Finset.univ.erase q from fun i hi =>
      Finset.mem_erase.2 ⟨fun e => hq (e ▸ hi), Finset.mem_univ _⟩)
    simpa using this
  have c0 : 0 < S.card := Finset.card_pos.2 ne
  have four : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 ∨ S.card = 4 := by omega
  rcases four with c | c | c | c
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 c
    rw [Finset.sum_singleton, H.single] at le
    have := yi.2 i
    rw [H.single] at this
    have := gt i (by simp)
    linarith
  · obtain ⟨i, j, ij, rfl⟩ := Finset.card_eq_two.1 c
    have hi : i ≠ q := fun e => hq (by simp [e])
    have hj : j ≠ q := fun e => hq (by simp [e])
    have := F.strict i j hi hj ij
    rw [Finset.sum_pair ij] at le
    linarith
  · have := (lemma_T H h5 Q hx c hq).1
    linarith [(H.three S c).2]
  · have e : S = Finset.univ.erase q := by
      refine Finset.eq_of_subset_of_card_le (fun i hi => ?_) (by simp [c])
      exact Finset.mem_erase.2 ⟨fun e => hq (e ▸ hi), Finset.mem_univ _⟩
    have s := Finset.sum_erase_add Finset.univ x (Finset.mem_univ q)
    rw [← e, xi.1, H.univ] at s
    linarith [(H.four S c).2, (lemma_O H h5 Q hx).1]

#print axioms theorem_LL

end VNM.Tops
