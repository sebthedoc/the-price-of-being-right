import CutG

/-!
Demands on the partner of a joint couple, in point form, and the two tools that use them.
-/

set_option maxHeartbeats 4000000

namespace VNM.Tops

variable {v : Finset (Fin 5) → ℝ}

/-- The partner `q` of the couple of `p` has a point of `K` on the pair `pq` at every level `y`
of its window. -/
def PaP (v : Finset (Fin 5) → ℝ) (p q b c w : Fin 5) (K : Set (Fin 5 → ℝ)) : Prop :=
  ∀ y : ℝ, lv v q ≤ y → y ≤ Lc v q p b c w → 2 * y ≤ v {p, q} + v {q, w} - v {p, w} →
    y < v {p, q} - lv v p → ∃ x ∈ K, x q = y ∧ x p = v {p, q} - y

/-- The partner `q` serves the couple of `p` when `q` is the more unsafe of the two. -/
def SrvP (v : Finset (Fin 5) → ℝ) (p q b c w : Fin 5) (K : Set (Fin 5 → ℝ)) : Prop :=
  ∀ z ∈ VNM.imputations v, (∀ i j : Fin 5, i ≠ j → v {i, j} ≤ z i + z j) → lv v q ≤ z q →
    0 < Lc v q p b c w - z q - (z q + z p - v {q, p}) →
    v {p, w} - z p < v {q, w} - z q → z ∉ K → ∃ x ∈ K, VNM.Dominates v x z

/-- The pair of a joint couple below its couple value, by points of the two players. -/
theorem pair_pts (H : Game v) {h q b c d : Fin 5} (n : [h, q, b, c, d].Nodup)
    (J : 0 < 2 * v {h, q, b} + 2 * v {h, q, c} + v {h, d} + v {q, d} - 3 * v {h, q} - 2)
    (z : Fin 5 → ℝ) (lh : lv v h ≤ z h) (lq : lv v q ≤ z q) (ze : z h < Lc v h q b c d)
    (zj : z h + z q < v {h, q}) (K : Set (Fin 5 → ℝ))
    (own : ∀ y, lv v h ≤ y → y ≤ Lc v h q b c d → 2 * y ≤ v {h, q} + v {h, d} - v {q, d} →
      y < v {h, q} - lv v q → ∃ x ∈ K, x h = y ∧ x q = v {h, q} - y)
    (par : PaP v h q b c d K) :
    ∃ x ∈ K, VNM.Dominates v x z := by
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨hq, hb, hc, hd⟩, ⟨qb, qc, qd⟩, ⟨bc, bd⟩, cd⟩ := n0
  have c1 : ∀ x : Fin 5, ({q, h, x} : Finset (Fin 5)) = {h, q, x} := fun x =>
    Finset.insert_comm q h {x}
  have qp : ({q, h} : Finset (Fin 5)) = {h, q} := Finset.pair_comm q h
  have La : Lc v q h b c d = Lc v h q b c d - v {h, d} + v {q, d} := by
    unfold Lc
    rw [c1, c1, qp]
    ring
  have J' : v {h, q} < Lc v h q b c d + Lc v q h b c d := by
    rw [La]; unfold Lc; linarith
  have hh : v {h, q} + v {h, d} - v {q, d} ≤ 2 * Lc v h q b c d := by unfold Lc; linarith
  have use_h : ∀ y : ℝ, z h < y → y < v {h, q} - z q → y ≤ Lc v h q b c d →
      2 * y ≤ v {h, q} + v {h, d} - v {q, d} → ∃ x ∈ K, VNM.Dominates v x z := by
    intro y y1 y2 y3 y4
    obtain ⟨x, m, e1, e2⟩ := own y (by linarith) y3 y4 (by linarith)
    exact ⟨x, m, dom_pair hq (by rw [e1, e2]; linarith) (by rw [e1]; linarith)
      (by rw [e2]; linarith)⟩
  have use_q : ∀ y : ℝ, z q < y → y < v {h, q} - z h → y ≤ Lc v q h b c d →
      2 * y ≤ v {h, q} + v {q, d} - v {h, d} → ∃ x ∈ K, VNM.Dominates v x z := by
    intro y y1 y2 y3 y4
    obtain ⟨x, m, e1, e2⟩ := par y (by linarith) y3 y4 (by linarith)
    exact ⟨x, m, dom_pair (Ne.symm hq) (by rw [qp, e1, e2]; linarith)
      (by rw [e1]; linarith) (by rw [e2]; linarith)⟩
  by_cases zq : z q < Lc v q h b c d
  · obtain ⟨y, y1, y2⟩ := exists_between
      (show max (z h) (v {h, q} - Lc v q h b c d) < min (v {h, q} - z q) (Lc v h q b c d) from
        max_lt (lt_min (by linarith) ze) (lt_min (by linarith) (by linarith)))
    have b1 := (le_max_left _ _).trans_lt y1
    have b2 := (le_max_right _ _).trans_lt y1
    have a1 := y2.trans_le (min_le_left _ _)
    have a2 := y2.trans_le (min_le_right _ _)
    by_cases cc : 2 * y ≤ v {h, q} + v {h, d} - v {q, d}
    · exact use_h y b1 a1 a2.le cc
    · exact use_q (v {h, q} - y) (by linarith) (by linarith) (by linarith) (by linarith)
  · have zq' := not_lt.1 zq
    obtain ⟨y, y1, y2⟩ := exists_between (show z h < v {h, q} - z q by linarith)
    have : 2 * (v {h, q} - Lc v q h b c d) ≤ v {h, q} + v {h, d} - v {q, d} := by
      rw [La]; unfold Lc; linarith
    exact use_h y y1 y2 (by linarith) (by linarith)

/-- `joint_case`, asking only for the two-bad points just above `z`. -/
theorem joint_case_del (H : Game v) {p q b c w : Fin 5} (n : [p, q, b, c, w].Nodup)
    (z : Fin 5 → ℝ) (hz : z ∈ VNM.imputations v)
    (pairs : ∀ i j : Fin 5, i ≠ j → v {i, j} ≤ z i + z j)
    (lp : lv v p ≤ z p)
    (unsafe_ : 0 < Lc v p q b c w - z p - (z p + z q - v {p, q}))
    (more : v {q, w} - z q ≤ v {p, w} - z p)
    (K : Set (Fin 5 → ℝ)) (del : ℝ) (del0 : 0 < del)
    (mem : ∀ x, TB v p q b c w x → z p ≤ x p → x q - z q = x p - z p → x p - z p ≤ del → x ∈ K) (zK : z ∉ K) :
    ∃ x ∈ K, VNM.Dominates v x z := by
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨pq, pb, pc, pw⟩, ⟨qb, qc, qw⟩, ⟨bc, bw⟩, cw⟩ := n0
  have two : ∀ i j : Fin 5, i ≠ j → 7/25 ≤ v {i, j} ∧ v {i, j} ≤ 7/20 :=
    fun i j h => H.two _ (Finset.card_pair h)
  have three : ∀ i j k : Fin 5, i ≠ j → i ≠ k → j ≠ k → 9/20 ≤ v {i, j, k} ∧ v {i, j, k} ≤ 11/20 :=
    fun i j k a b c => H.three _ (Finset.card_eq_three.mpr ⟨i, j, k, a, b, c, rfl⟩)
  have zn : ∀ i, 0 ≤ z i := fun i => by
    have := hz.2 i
    rwa [H.single] at this
  have tot : z p + z q + z b + z c + z w = 1 :=
    (sum5 z n).symm.trans (hz.1.trans H.univ)
  obtain ⟨U, hU⟩ : ∃ U, U = Lc v p q b c w - z p - (z p + z q - v {p, q}) := ⟨_, rfl⟩
  rw [← hU] at unsafe_
  obtain ⟨M, hM⟩ : ∃ M, M = v {p, w} - z p := ⟨_, rfl⟩
  rw [← hM] at more
  have Ld : Lc v p q b c w = v {p, q, b} + v {p, q, c} + v {p, w} - v {p, q} - 1 := rfl
  have t1 := three p q b pq pb qb
  have t2 := three p q c pq pc qc
  have d1 := two p w pw
  have d2 := two p q pq
  have d3 := two p b pb
  have d4 := two p c pc
  have d5 := two q w qw
  have zpq := pairs p q pq
  have zpw := pairs p w pw
  have zw : M ≤ z w := by linarith
  -- the point at depth `e`
  let X : ℝ → Fin 5 → ℝ := fun e i =>
    if i = p then z p + e else if i = q then z q + e else if i = w then M - e
    else if i = b then (1 - z p - z q - M - e + v {p, q, b} - v {p, q, c}) / 2
    else (1 - z p - z q - M - e - v {p, q, b} + v {p, q, c}) / 2
  have Xp : ∀ e, X e p = z p + e := fun e => by simp [X]
  have Xq : ∀ e, X e q = z q + e := fun e => by simp [X, Ne.symm pq]
  have Xw : ∀ e, X e w = M - e := fun e => by simp [X, Ne.symm pw, Ne.symm qw]
  have Xb : ∀ e, X e b = (1 - z p - z q - M - e + v {p, q, b} - v {p, q, c}) / 2 := fun e => by
    simp [X, Ne.symm pb, Ne.symm qb, bw]
  have Xc : ∀ e, X e c = (1 - z p - z q - M - e - v {p, q, b} + v {p, q, c}) / 2 := fun e => by
    simp [X, Ne.symm pc, Ne.symm qc, cw, Ne.symm bc]
  have Xsum : ∀ e, X e p + X e q + X e b + X e c + X e w = 1 := fun e => by
    rw [Xp, Xq, Xb, Xc, Xw]
    ring
  have tb : ∀ e, 0 ≤ e → 3 * e ≤ U → TB v p q b c w (X e) := by
    intro e e0 eU
    have Mlo : 0 ≤ M - e := by linarith [zn q]
    refine ⟨⟨?_, fun i => ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [H.univ]
      exact (sum5 (X e) n).trans (Xsum e)
    · rw [H.single]
      have key : ∀ p q b c w i : Fin 5, [p, q, b, c, w].Nodup →
          i = p ∨ i = q ∨ i = b ∨ i = c ∨ i = w := by decide +kernel
      have zq := zn q
      have zp := zn p
      rcases key p q b c w i n with r | r | r | r | r <;> rw [r]
      · rw [Xp]; linarith
      · rw [Xq]; linarith
      · rw [Xb]; linarith
      · rw [Xc]; linarith
      · rw [Xw]; exact Mlo
    · rw [Xp]; linarith
    · rw [Xp, Xq]; linarith
    · rw [Xp, Xq]; linarith
    · rw [Xp, Xw]; linarith
    · rw [Xq, Xw]; linarith
    · rw [Xb, Xc]; ring
  -- a strict gain at `b` or `c` at depth zero, or `z` is the point
  have gain : z b < X 0 b ∨ z c < X 0 c := by
    by_contra no
    rw [not_or, not_lt, not_lt] at no
    obtain ⟨gb, gc⟩ := no
    have s := Xsum 0
    rw [Xp, Xq, Xw] at s
    have eb : X 0 b = z b := by linarith
    have ec : X 0 c = z c := by linarith
    have ew : z w = M := by linarith
    apply zK
    have : z = X 0 := by
      funext i
      have key : ∀ p q b c w i : Fin 5, [p, q, b, c, w].Nodup →
          i = p ∨ i = q ∨ i = b ∨ i = c ∨ i = w := by decide +kernel
      rcases key p q b c w i n with r | r | r | r | r <;> rw [r]
      · rw [Xp, add_zero]
      · rw [Xq, add_zero]
      · rw [eb]
      · rw [ec]
      · rw [Xw, sub_zero, ew]
    rw [this]
    exact mem _ (tb 0 le_rfl (by linarith)) (by rw [Xp]; linarith) (by rw [Xp, Xq]; ring)
      (by rw [Xp]; linarith)
  have dom : ∀ d : Fin 5, (d = b ∨ d = c) → z d < X 0 d → ∃ x ∈ K, VNM.Dominates v x z := by
    intro d hd g
    obtain ⟨e, e0, e1, e2, ed⟩ : ∃ e, 0 < e ∧ 3 * e ≤ U ∧ e < 2 * (X 0 d - z d) ∧ e ≤ del := by
      have g' : 0 < X 0 d - z d := by linarith
      refine ⟨min (min (U / 3) (X 0 d - z d)) del, lt_min (lt_min (by linarith) g') del0,
        ?_, ?_, min_le_right _ _⟩
      · have := (min_le_left (min (U / 3) (X 0 d - z d)) del).trans (min_le_left _ _)
        linarith
      · have := (min_le_left (min (U / 3) (X 0 d - z d)) del).trans (min_le_right _ _)
        linarith
    have T := tb e e0.le e1
    have gd : z d < X e d := by
      rcases hd with r | r <;> rw [r] at e2 ⊢
      · rw [Xb] at e2 ⊢; linarith
      · rw [Xc] at e2 ⊢; linarith
    have nd : [p, q, d].Nodup := by
      rcases hd with r | r <;> rw [r]
      · simp [pq, pb, qb]
      · simp [pq, pc, qc]
    refine ⟨X e, mem _ T (by rw [Xp]; linarith) (by rw [Xp, Xq]; ring) (by rw [Xp]; linarith), {p, q, d}, by simp, ?_, ?_⟩
    · rw [sum3 (X e) p q d nd, Xp, Xq]
      rcases hd with r | r <;> rw [r]
      · rw [Xb]; linarith
      · rw [Xc]; linarith
    · intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with r | r | r <;> rw [r]
      · rw [Xp]; linarith
      · rw [Xq]; linarith
      · exact gd
  rcases gain with g | g
  exacts [dom b (.inl rfl) g, dom c (.inr rfl) g]

#print axioms pair_pts
#print axioms joint_case_del

end VNM.Tops
