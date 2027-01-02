import PairL
/-! Theorem 1, Theorem A and Theorem LL of H5-INTERNAL-BY-HAND (sections 5 and A), uncut pieces. -/
namespace VNM.Tops

variable {v : Finset (Fin 5) → ℝ}

set_option maxHeartbeats 4000000

/-- A coalition without `q` does not dominate a piece point `y` of `q` if `y` holds it when it is a pair. -/
theorem no_dom_without (H : Game v) {q : Fin 5} {y x : Fin 5 → ℝ} {S : Finset (Fin 5)}
    (yi : y ∈ VNM.imputations v)
    (pairs : ∀ i j, i ≠ q → j ≠ q → i ≠ j → S = {i, j} → v {i, j} ≤ y i + y j)
    (tri3 : ∀ T : Finset (Fin 5), T.card = 3 → q ∉ T → v T ≤ ∑ i ∈ T, y i)
    (yq : y q ≤ 17/100) (hq : q ∉ S) (ne : S.Nonempty) (le : ∑ i ∈ S, x i ≤ v S)
    (gt : ∀ i ∈ S, y i < x i) : False := by
  have lt : ∑ i ∈ S, y i < ∑ i ∈ S, x i := Finset.sum_lt_sum_of_nonempty ne gt
  have short : ∑ i ∈ S, y i < v S := lt_of_lt_of_le lt le
  have c5 : S.card ≤ 4 := by
    have := Finset.card_le_card (show S ⊆ Finset.univ.erase q from fun i hi =>
      Finset.mem_erase.2 ⟨fun e => hq (e ▸ hi), Finset.mem_univ _⟩)
    simpa using this
  have c0 : 0 < S.card := Finset.card_pos.2 ne
  have four : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 ∨ S.card = 4 := by omega
  rcases four with c | c | c | c
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 c
    rw [Finset.sum_singleton, H.single] at short
    have := yi.2 i
    rw [H.single] at this
    linarith
  · obtain ⟨i, j, ij, rfl⟩ := Finset.card_eq_two.1 c
    have hi : i ≠ q := fun e => hq (by simp [e])
    have hj : j ≠ q := fun e => hq (by simp [e])
    have := pairs i j hi hj ij rfl
    rw [Finset.sum_pair ij] at short
    linarith
  · exact absurd (tri3 S c hq) (not_le.2 short)
  · have e : S = Finset.univ.erase q := by
      refine Finset.eq_of_subset_of_card_le (fun i hi => ?_) (by simp [c])
      exact Finset.mem_erase.2 ⟨fun e => hq (e ▸ hi), Finset.mem_univ _⟩
    have s := Finset.sum_erase_add Finset.univ y (Finset.mem_univ q)
    rw [← e, yi.1, H.univ] at s
    have := (H.four S c).2
    linarith

/-- **Theorem 1.** A domination of a piece point of `q`, by any vector, goes through a coalition
that contains `q`, unless the coalition is a cut pair of `q` with `J0 > 0`. -/
theorem theorem_1 (H : Game v) (h5 : H5 v) {q : Fin 5} {Kq : Set (Fin 5 → ℝ)} (Q : IsPieces v q Kq)
    {y : Fin 5 → ℝ} (hy : y ∈ Kq) {x : Fin 5 → ℝ} {S : Finset (Fin 5)} (ne : S.Nonempty)
    (le : ∑ i ∈ S, x i ≤ v S) (gt : ∀ i ∈ S, y i < x i) :
    q ∈ S ∨ ∃ i j, S = {i, j} ∧ CutP v q i j := by
  by_cases hq : q ∈ S
  · exact .inl hq
  refine .inr (by_contra fun nc => ?_)
  refine no_dom_without H (imp_of_pieces Q y hy) (fun i j hi hj ij e => ?_)
    (fun T c hT => (lemma_T H h5 Q hy c hT).2) (lemma_O H h5 Q hy).1 hq ne le gt
  rcases heldC_of_pieces H h5 Q y hy i j hi hj ij with r | r | r
  · exact r
  · exact absurd ⟨i, j, e, r⟩ nc
  · exact absurd ⟨j, i, e.trans (Finset.pair_comm i j), r⟩ nc

/-- A `Z` or `Z_p` point of the player `p`. -/
inductive IsZ (v : Finset (Fin 5) → ℝ) (p : Fin 5) (z : Fin 5 → ℝ) : Prop
  | zp (s : Fin 5) (hs : p ≠ s) (hz : z ∈ Zp v p s) : IsZ v p z
  | k (a b c d : Fin 5) (T : TypeK v p a b c d) (hz : z ∈ ZK v p a b c d) : IsZ v p z
  | m (a b c d : Fin 5) (T : TypeM v p a b c d) (hz : z ∈ ZK v p a b c d) : IsZ v p z
  | tail (a b c d : Fin 5) (T : TL.TailT v p a b c d) (hz : z ∈ ZK v p a b c d) : IsZ v p z
  | four (a b c d : Fin 5) (T : FL.FourT v p a b c d) (hz : z ∈ ZK v p a b c d) : IsZ v p z
  | fourG (a b c d : Fin 5) (T : FG.FourG v p a b c d) (hz : z ∈ ZK v p a b c d) : IsZ v p z

/-- What Theorem A uses of a `Z` or `Z_p` point. -/
structure ZF (v : Finset (Fin 5) → ℝ) (p : Fin 5) (z : Fin 5 → ℝ) : Prop where
  imp : z ∈ VNM.imputations v
  low : z p ≤ 1/10
  other : ∀ j, j ≠ p → 9/50 ≤ z j
  two : ∀ j, j ≠ p → v {p, j} ≤ z p + z j
  four : ∀ j, j ≠ p → z p + z j ≤ 11/25

theorem zf_zk (H : Game v) {p a b c d : Fin 5} {z : Fin 5 → ℝ} (n : [p, a, b, c, d].Nodup)
    (bad : 0 < Ex v p {p, a, b}) (mx : ∀ U ∈ tri p, Ex v p U ≤ Ex v p {p, a, b})
    (le : Ex v p {p, c, d} ≤ Ex v p {p, a, b}) (hz : z ∈ ZK v p a b c d) : ZF v p z := by
  have g2 := lv_worst H n bad mx
  have G := (ot_z H n g2 le hz).u n
  obtain ⟨xi, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11⟩ := hz
  setup H n xi
  have low : z p ≤ 1/10 := by linarith
  have two : ∀ j, j ≠ p → v {p, j} ≤ z p + z j := by
    intro j hj
    have : j ∈ ({p, a, b, c, d} : Finset (Fin 5)) := univ5 n ▸ Finset.mem_univ j
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hj
    all_goals assumption
  have w : ∀ j, j ≠ p → 7/25 ≤ v {p, j} := fun j hj => (H.two _ (Finset.card_pair hj.symm)).1
  exact ⟨xi, low, fun j hj => by linarith [two j hj, w j hj], two, fun j hj => (G.2 j hj).2⟩

theorem zf (H : Game v) {p : Fin 5} {z : Fin 5 → ℝ} (Z : IsZ v p z) : ZF v p z := by
  have mx : ∀ (a b : Fin 5), 0 < Ex v p {p, a, b} →
      (∀ U ∈ tri p, 0 < Ex v p U → Ex v p U ≤ Ex v p {p, a, b}) →
      ∀ U ∈ tri p, Ex v p U ≤ Ex v p {p, a, b} := by
    intro a b bad o U hU
    by_cases q : 0 < Ex v p U
    · exact o U hU q
    · exact le_trans (not_lt.1 q) bad.le
  cases Z with
  | zp s hs hz =>
    have key : ∀ h p : Fin 5, h ≠ p → ∃ i j k : Fin 5, [h, p, i, j, k].Nodup := by decide +kernel
    obtain ⟨i, j, k, n⟩ := key p s hs
    have G := ot_zp H n hz
    obtain ⟨xi, p1, p2, p3, p4, p5⟩ := hz
    have f : v (Finset.univ.erase s) ≤ 18/25 :=
      (H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)).2
    have ws := H.two {p, s} (Finset.card_pair hs)
    have low : z p ≤ 7/100 := by linarith [ws.2]
    have w : ∀ j, j ≠ p → 7/25 ≤ v {p, j} := fun j hj => (H.two _ (Finset.card_pair hj.symm)).1
    have two : ∀ j, j ≠ p → v {p, j} ≤ z p + z j := fun j hj => p4 j hj.symm
    exact ⟨xi, by linarith, fun j hj => by linarith [two j hj, w j hj], two,
      fun j hj => (G.2 j hj).2⟩
  | k a b c d T hz => exact zf_zk H T.nodup T.bab T.worst.max T.le hz
  | m a b c d T hz => exact zf_zk H T.nodup (lt_of_lt_of_le T.bac T.le) T.max T.lecd hz
  | tail a b c d T hz =>
    exact zf_zk H T.nodup T.bab (mx _ _ T.bab fun U hU q => by
      rcases T.only U hU q with rfl | rfl | rfl | rfl
      exacts [le_rfl, T.le1, T.le2.trans T.le1, T.lecd]) T.lecd hz
  | four a b c d T hz =>
    exact zf_zk H T.nodup T.bab (mx _ _ T.bab fun U hU q => by
      rcases T.only U hU q with rfl | rfl | rfl | rfl
      exacts [le_rfl, T.le1, T.le2.trans T.le1, T.lecd]) T.lecd hz
  | fourG a b c d T hz =>
    exact zf_zk H T.nodup T.bab (mx _ _ T.bab fun U hU q => by
      rcases T.only U hU q with rfl | rfl | rfl | rfl
      exacts [le_rfl, T.le1, T.le2.trans T.le1, T.lecd]) T.lecd hz

/-- A `Z` point strictly holds every coalition without its owner. -/
theorem z_holds (H : Game v) {p : Fin 5} {z : Fin 5 → ℝ} (F : ZF v p z) {S : Finset (Fin 5)}
    (hp : p ∉ S) (ne : S.Nonempty) : v S < ∑ i ∈ S, z i := by
  have c5 : S.card ≤ 4 := by
    have := Finset.card_le_card (show S ⊆ Finset.univ.erase p from fun i hi =>
      Finset.mem_erase.2 ⟨fun e => hp (e ▸ hi), Finset.mem_univ _⟩)
    simpa using this
  have c0 : 0 < S.card := Finset.card_pos.2 ne
  have mem : ∀ i ∈ S, i ≠ p := fun i hi e => hp (e ▸ hi)
  have four : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 ∨ S.card = 4 := by omega
  rcases four with c | c | c | c
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 c
    rw [Finset.sum_singleton, H.single]
    linarith [F.other i (mem i (by simp))]
  · have := (H.two S c).2
    obtain ⟨i, j, ij, rfl⟩ := Finset.card_eq_two.1 c
    rw [Finset.sum_pair ij]
    linarith [F.other i (mem i (by simp)), F.other j (mem j (by simp))]
  · have key : ∀ (h : Fin 5) (T : Finset (Fin 5)), T.card = 3 → h ∉ T →
        ∃ d, d ≠ h ∧ T = Finset.univ \ {h, d} := by decide +kernel
    obtain ⟨d, hd, e⟩ := key p S c hp
    have s := Finset.sum_sdiff (f := z) (Finset.subset_univ ({p, d} : Finset (Fin 5)))
    rw [← e, Finset.sum_pair hd.symm, F.imp.1, H.univ] at s
    linarith [F.four d hd, (H.three S c).2]
  · have e : S = Finset.univ.erase p := by
      refine Finset.eq_of_subset_of_card_le (fun i hi => ?_) (by simp [c])
      exact Finset.mem_erase.2 ⟨mem i hi, Finset.mem_univ _⟩
    have s := Finset.sum_erase_add Finset.univ z (Finset.mem_univ p)
    rw [← e, F.imp.1, H.univ] at s
    linarith [F.low, (H.four S c).2]

/-- **Theorem A.** `Z` and `Z_p` points take no part in any domination between two players. -/
theorem theorem_A (H : Game v) (h5 : H5 v) {p q : Fin 5} (pq : p ≠ q) {Kq : Set (Fin 5 → ℝ)}
    (Q : IsPieces v q Kq) {z u : Fin 5 → ℝ} (Z : IsZ v p z) (hu : u ∈ Kq) :
    ¬ VNM.Dominates v z u ∧ ¬ VNM.Dominates v u z := by
  have F := zf H Z
  have O := lemma_O H h5 Q hu
  constructor
  · rintro ⟨S, ne, le, gt⟩
    have hp : p ∉ S := fun m => by
      have := gt p m
      linarith [F.low, O.2 p pq]
    exact absurd le (not_le.2 (z_holds H F hp ne))
  · rintro ⟨S, ne, le, gt⟩
    have lt : ∑ i ∈ S, z i < ∑ i ∈ S, u i := Finset.sum_lt_sum_of_nonempty ne gt
    have hp : p ∈ S := by
      by_contra hp
      linarith [z_holds H F hp ne]
    have hq : q ∈ S := by
      by_contra hq
      have c5 : S.card ≤ 4 := by
        have := Finset.card_le_card (show S ⊆ Finset.univ.erase q from fun i hi =>
          Finset.mem_erase.2 ⟨fun e => hq (e ▸ hi), Finset.mem_univ _⟩)
        simpa using this
      have c0 : 0 < S.card := Finset.card_pos.2 ne
      have four : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 ∨ S.card = 4 := by omega
      have ui := imp_of_pieces Q u hu
      rcases four with c | c | c | c
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 c
        obtain rfl : p = i := by simpa using hp
        rw [Finset.sum_singleton, H.single] at le
        have z0 := F.imp.2 p
        rw [H.single] at z0
        rw [Finset.sum_singleton, Finset.sum_singleton] at lt
        linarith
      · obtain ⟨i, j, ij, rfl⟩ := Finset.card_eq_two.1 c
        rw [Finset.sum_pair ij] at le
        rw [Finset.sum_pair ij, Finset.sum_pair ij] at lt
        rcases Finset.mem_insert.1 hp with e | e
        · subst e
          linarith [F.two j ij.symm]
        · obtain rfl := Finset.mem_singleton.1 e
          have := F.two i ij
          rw [Finset.pair_comm] at this
          linarith
      · have := (lemma_T H h5 Q hu c hq).1
        linarith [(H.three S c).2]
      · have e : S = Finset.univ.erase q := by
          refine Finset.eq_of_subset_of_card_le (fun i hi => ?_) (by simp [c])
          exact Finset.mem_erase.2 ⟨fun e => hq (e ▸ hi), Finset.mem_univ _⟩
        have s := Finset.sum_erase_add Finset.univ u (Finset.mem_univ q)
        rw [← e, ui.1, H.univ] at s
        linarith [(H.four S c).2, O.1]
    have := gt q hq
    linarith [F.other q pq.symm, O.1]

#print axioms theorem_1
#print axioms theorem_A

end VNM.Tops
