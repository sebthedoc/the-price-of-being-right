import TwoT

/-! `OpenHL` by hand (H5-OPEN-CASE-O4, d283d636): everything closes except three named cases
`OpenR1`, `OpenR2`, `OpenR3`. -/

set_option maxHeartbeats 2000000

namespace VNM.Tops

variable {v : Finset (Fin 5) → ℝ}

/-- R1: `x_p` below the level of `p`; then `x` is short on a worst triple `pqr` of `p` that is bad
for `q` too, by at least `2 (g_p - x_p)`. -/
def OpenR1 (v : Finset (Fin 5) → ℝ) : Prop :=
  ∀ p q r x y, Pair v p q x y → lv v q ≤ x q → IsLow v p y → y p < lv v p → x p < lv v p →
    [p, q, r].Nodup → Ex v p {p, q, r} = 3 * (lv v p - fv v p) → 0 < Ex v p {p, q, r} →
    0 < Ex v q {p, q, r} → 2 * (lv v p - x p) ≤ v {p, q, r} - (x p + x q + x r) → y p < x p →
    (x p + x q ≤ v {p, q} → y q < x q → False) ∧
    (∀ j, [p, q, j].Nodup → x p + x j = v {p, j} → y j < x j → False) ∧
    (∀ j, [p, q, j].Nodup → ¬(0 < Ex v p {p, q, j} ∧ 0 < Ex v q {p, q, j}) →
      x p + x q + x j ≤ v {p, q, j} → y q < x q → y j < x j → False)

/-- R2: through a triple `pqj` bad for both. -/
def OpenR2 (v : Finset (Fin 5) → ℝ) : Prop :=
  ∀ p q j x y, Pair v p q x y → lv v q ≤ x q → IsLow v p y → y p < lv v p → [p, q, j].Nodup →
    0 < Ex v p {p, q, j} → 0 < Ex v q {p, q, j} → x p + x q + x j ≤ v {p, q, j} →
    y p < x p → y q < x q → y j < x j → False

/-- R3: `q` of type G, `x` tight at its `qcd` with the pair `qp` loose, `{p, j} = {c, d}`,
`pqj` bad for `p`. -/
def OpenR3 (v : Finset (Fin 5) → ℝ) : Prop :=
  ∀ p q j a b c d x y, Pair v p q x y → [p, q, j].Nodup → PG.BadG v q a b c d →
    ({p, j} : Finset (Fin 5)) = {c, d} → x ∈ PG.Upp v q a b c d ∪ PG.Low v q a b c d →
    lv v q ≤ x q → IsLow v p y → y p < lv v p → 0 < Ex v p {p, q, j} → Ex v q {p, q, j} ≤ 0 →
    x p + x q + x j = v {p, q, j} → v {q, p} < x q + x p →
    y p < x p → y q < x q → y j < x j → False

/-- Lemma A and Proposition B: an `x` holding all pairs through `p` has `x_p >= g_p`, or it is short
by `2 (g_p - x_p)` on a worst triple of `p`. -/
theorem lemma_A {p : Fin 5} {x : Fin 5 → ℝ} (H : Game v) (xi : x ∈ VNM.imputations v)
    (hold : ∀ j, j ≠ p → v {p, j} ≤ x p + x j) (lt : x p < lv v p) :
    ∃ r s, [p, r, s].Nodup ∧ Ex v p {p, r, s} = 3 * (lv v p - fv v p) ∧ 0 < Ex v p {p, r, s} ∧
      2 * (lv v p - x p) ≤ v {p, r, s} - (x p + x r + x s) := by
  have key : ∀ p : Fin 5, ∃ a b c d : Fin 5, [p, a, b, c, d].Nodup := by decide +kernel
  obtain ⟨a, b, c, d, n⟩ := key p
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have f3 : 3 * fv v p = v {p, a} + v {p, b} + v {p, c} + v {p, d} - 1 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, g, f3, -⟩ := reg H n
    exact f3
  have tot : x p + x a + x b + x c + x d = 1 := (sum5 x n).symm.trans (xi.1.trans H.univ)
  have flv : fv v p ≤ lv v p := le_max_left _ _
  have strict : fv v p < lv v p := by
    refine lt_of_le_of_ne flv fun e => ?_
    have h1 := hold a (Ne.symm ha)
    have h2 := hold b (Ne.symm hb)
    have h3 := hold c (Ne.symm hc)
    have h4 := hold d (Ne.symm hd)
    linarith
  have sup : lv v p = ((Finset.univ.erase p).powersetCard 2).sup' (pairs_ne p)
      (fun A => (∑ a ∈ A, v {p, a} + v (Finset.univ \ A) - 1) / 2) := by
    rcases max_cases (fv v p) (((Finset.univ.erase p).powersetCard 2).sup' (pairs_ne p)
      (fun A => (∑ a ∈ A, v {p, a} + v (Finset.univ \ A) - 1) / 2)) with ⟨e, -⟩ | ⟨e, -⟩
    · have : lv v p = fv v p := e
      linarith
    · exact e
  obtain ⟨A, hA, e⟩ := Finset.exists_mem_eq_sup' (pairs_ne p)
    (fun A => (∑ a ∈ A, v {p, a} + v (Finset.univ \ A) - 1) / 2)
  rw [← sup] at e
  obtain ⟨sub, card⟩ := Finset.mem_powersetCard.1 hA
  obtain ⟨m, k, mk, rfl⟩ := Finset.card_eq_two.1 card
  have pm : m ≠ p := Finset.ne_of_mem_erase (sub (by simp))
  have pk : k ≠ p := Finset.ne_of_mem_erase (sub (by simp))
  have comp : ∀ p m k : Fin 5, m ≠ p → k ≠ p → m ≠ k → ∃ r s, [p, m, k, r, s].Nodup ∧
      Finset.univ \ {m, k} = {p, r, s} := by decide +kernel
  obtain ⟨r, s, n5, eT⟩ := comp p m k pm pk mk
  have n5' := n5
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n5'
  obtain ⟨⟨-, -, pr, ps⟩, ⟨-, mr, ms⟩, ⟨kr, ks⟩, rs⟩ := n5'
  rw [eT, Finset.sum_pair mk] at e
  have n3 : [p, r, s].Nodup := by simp [pr, ps, rs]
  have f3' : 3 * fv v p = v {p, m} + v {p, k} + v {p, r} + v {p, s} - 1 :=
    by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, g, f3, -⟩ := reg H n5
    exact f3
  have tot' : x p + x m + x k + x r + x s = 1 := (sum5 x n5).symm.trans (xi.1.trans H.univ)
  have E : Ex v p {p, r, s} = v {p, r, s} - v {p, r} - v {p, s} + lv v p := by
    unfold Ex
    rw [X_triple p r s n3]
  have h1 := hold m pm
  have h2 := hold k pk
  exact ⟨r, s, n3, by linarith, by linarith, by linarith⟩

/-- `OpenHL` follows from R1, R2 and R3. -/
theorem openHL_of_R (H : Game v) (h5 : H5 v) (R1 : OpenR1 v) (R2 : OpenR2 v) (R3 : OpenR3 v) :
    OpenHL v := by
  intro p q x y P xh L yl
  obtain ⟨Kq, Cq, Dq, hx⟩ := P.xm
  obtain ⟨Kp, Cp, Dp, hy⟩ := P.ym
  have pq : p ≠ q := P.ne
  have qp : q ≠ p := Ne.symm pq
  have Px := Dq.isPieces
  have hxK := Dq.subset hx
  have xi : x ∈ VNM.imputations v := imp_of_pieces Px x hxK
  have F := lowf H h5 L yl.le
  have G := held2_of_pieces H h5 Px hxK xh
  have full := full_of_cutpieces H h5 Dq x hx
  have hold : ∀ j, j ≠ p → v {p, j} ≤ x p + x j := by
    intro j hj
    by_cases jq : j = q
    · subst jq
      have := G.two p pq
      rw [Finset.pair_comm] at this
      linarith
    exact full p j pq jq (Ne.symm hj)
  have yj : ∀ j, j ≠ p → v {p, j} - lv v p ≤ y j := F.pos
  -- from `x_p < g_p`: the data of R1
  have data : x p < lv v p → ∃ r, [p, q, r].Nodup ∧
      Ex v p {p, q, r} = 3 * (lv v p - fv v p) ∧ 0 < Ex v p {p, q, r} ∧ 0 < Ex v q {p, q, r} ∧
      2 * (lv v p - x p) ≤ v {p, q, r} - (x p + x q + x r) := by
    intro lt
    obtain ⟨r, s, n3, E, bad, short⟩ := lemma_A H xi hold lt
    have n0 := n3
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true] at n0
    obtain ⟨⟨pr, ps⟩, rs⟩ := n0
    have sh : x p + x r + x s < v {p, r, s} := by linarith
    have qT : q ∈ ({p, r, s} : Finset (Fin 5)) := by
      by_contra nq
      have c : ({p, r, s} : Finset (Fin 5)).card = 3 :=
        Finset.card_eq_three.mpr ⟨p, r, s, pr, ps, rs, rfl⟩
      have a := (lemma_T H h5 Px hxK c nq).2
      rw [sum3 x p r s n3] at a
      linarith
    have main : ∀ t, [p, q, t].Nodup → ({p, r, s} : Finset (Fin 5)) = {p, q, t} →
        x p + x r + x s = x p + x q + x t → ∃ r, [p, q, r].Nodup ∧
        Ex v p {p, q, r} = 3 * (lv v p - fv v p) ∧ 0 < Ex v p {p, q, r} ∧ 0 < Ex v q {p, q, r} ∧
        2 * (lv v p - x p) ≤ v {p, q, r} - (x p + x q + x r) := by
      intro t nt e es
      rw [e] at E bad short sh
      have nt0 := nt
      simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
        not_false_eq_true, and_true] at nt0
      obtain ⟨⟨-, pt⟩, qt⟩ := nt0
      refine ⟨t, nt, E, bad, ?_, by linarith⟩
      by_contra good
      have e2 : ({q, p, t} : Finset (Fin 5)) = {p, q, t} := Finset.insert_comm q p {t}
      have nt' : [q, p, t].Nodup := by simp [qp, qt, pt]
      have := G.three p t nt' (by rw [e2]; exact not_lt.1 good)
      rw [e2] at this
      linarith
    have qrs : q = r ∨ q = s := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at qT
      rcases qT with h | h | h
      exacts [absurd h qp, .inl h, .inr h]
    rcases qrs with h | h
    · refine main s (by rw [h]; exact n3) (by rw [h]) (by rw [h])
    · refine main r (by rw [h]; simp [pr, ps, Ne.symm rs])
        (by rw [h, Finset.pair_comm r s]) (by rw [h]; ring)
  have viaR1 : x p < lv v p → y p < x p →
      (x p + x q ≤ v {p, q} → y q < x q → False) ∧
      (∀ j, [p, q, j].Nodup → x p + x j = v {p, j} → y j < x j → False) ∧
      (∀ j, [p, q, j].Nodup → ¬(0 < Ex v p {p, q, j} ∧ 0 < Ex v q {p, q, j}) →
        x p + x q + x j ≤ v {p, q, j} → y q < x q → y j < x j → False) := by
    intro lt gp
    obtain ⟨r, n3, E, bp, bq, short⟩ := data lt
    exact R1 p q r x y P xh L yl lt n3 E bp bq short gp
  refine ⟨?_, ?_, ?_⟩
  · intro le gp gq
    have := yj q qp
    have lt : x p < lv v p := by linarith
    exact (viaR1 lt gp).1 le gq
  · intro j n3 tight gp gj
    have jp : j ≠ p := by
      intro h
      rw [h] at n3
      simp at n3
    have := yj j jp
    have lt : x p < lv v p := by linarith
    exact (viaR1 lt gp).2.1 j n3 tight gj
  · intro j n3 le gp gq gj
    have n0 := n3
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true] at n0
    obtain ⟨⟨-, pj⟩, qj⟩ := n0
    have jp : j ≠ p := Ne.symm pj
    have yq := yj q qp
    have yjj := yj j jp
    have E : Ex v p {p, q, j} = v {p, q, j} - v {p, q} - v {p, j} + lv v p := by
      unfold Ex
      rw [X_triple p q j n3]
    by_cases bp : 0 < Ex v p {p, q, j}
    swap
    · have := not_lt.1 bp
      have lt : x p < lv v p := by linarith
      exact (viaR1 lt gp).2.2 j n3 (fun h => bp h.1) le gq gj
    by_cases bq : 0 < Ex v q {p, q, j}
    · exact R2 p q j x y P xh L yl n3 bp bq le gp gq gj
    have e2 : ({q, p, j} : Finset (Fin 5)) = {p, q, j} := Finset.insert_comm q p {j}
    have nq : [q, p, j].Nodup := by simp [qp, qj, pj]
    have ge := G.three p j nq (by rw [e2]; exact not_lt.1 bq)
    rw [e2] at ge
    have tight : x p + x q + x j = v {p, q, j} := le_antisymm le (by linarith)
    have done : x q + x p ≤ v {q, p} → False := fun h => by
      rw [Finset.pair_comm q p] at h
      have lt : x p < lv v p := by linarith
      exact (viaR1 lt gp).2.2 j n3 (fun h => bq h.2) le gq gj
    rcases tight_cut H h5 Dq hx P.xz xh (i := p) (j := j) pq (Ne.symm qj) pj with r | r
    · exact done (r (by rw [e2]; exact not_lt.1 bq) (by rw [e2]; linarith)).1
    obtain ⟨a, b, c, d, T, ecd, m⟩ := r
    by_cases l1 : x q + x p ≤ v {q, p}
    · exact done l1
    exact R3 p q j a b c d x y P n3 T ecd m xh L yl bp (not_lt.1 bq) tight (not_le.1 l1) gp gq gj

#print axioms lemma_A
#print axioms openHL_of_R

end VNM.Tops
