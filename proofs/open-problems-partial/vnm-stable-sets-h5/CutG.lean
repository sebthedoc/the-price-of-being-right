import CutJ

/-!
[J.6] case 1, globally: a joint couple through which the more unsafe of the two players is unsafe
gives a domination by a two-bad point of that player.  Only the couple is used, no type.
-/

set_option maxHeartbeats 2000000

namespace VNM.Tops

variable {v : Finset (Fin 5) → ℝ}

/-- The couple value `L_p` of [J.1]: `p` with shared partner `q`, worths `v(pqb)`, `v(pqc)`,
fifth `w`. -/
def Lc (v : Finset (Fin 5) → ℝ) (p q b c w : Fin 5) : ℝ :=
  v {p, q, b} + v {p, q, c} + v {p, w} - v {p, q} - 1

/-- A two-bad point of `p` for the couple ([J.3]): `x(pw) = v(pw)`, `x_b - x_c = t - u`,
`al = x(pq) - v(pq) >= 0`, `k = x_p - l_p >= 0`, `al <= L_p - x_p`, and the partner's cut
`x(qw) >= v(qw)`. -/
structure TB (v : Finset (Fin 5) → ℝ) (p q b c w : Fin 5) (x : Fin 5 → ℝ) : Prop where
  imp : x ∈ VNM.imputations v
  k0 : lv v p ≤ x p
  al0 : v {p, q} ≤ x p + x q
  mu0 : x p + (x p + x q - v {p, q}) ≤ Lc v p q b c w
  pw : x p + x w = v {p, w}
  qw : v {q, w} ≤ x q + x w
  bc : x b - x c = v {p, q, b} - v {p, q, c}

/-- **[J.6] case 1.**  `z` holds all pairs, `p` and `q` are at or above their levels, `p` is unsafe
through the couple (`u_p = L_p - z_p - (z(pq) - v(pq)) > 0`) and at least as unsafe as `q`.  Then a
two-bad point of `p` dominates `z` through `pqb` or `pqc`, unless `z` is such a point. -/
theorem joint_case (H : Game v) {p q b c w : Fin 5} (n : [p, q, b, c, w].Nodup)
    (z : Fin 5 → ℝ) (hz : z ∈ VNM.imputations v)
    (pairs : ∀ i j : Fin 5, i ≠ j → v {i, j} ≤ z i + z j)
    (lp : lv v p ≤ z p)
    (unsafe_ : 0 < Lc v p q b c w - z p - (z p + z q - v {p, q}))
    (more : v {q, w} - z q ≤ v {p, w} - z p)
    (K : Set (Fin 5 → ℝ)) (mem : ∀ x, TB v p q b c w x → x ∈ K) (zK : z ∉ K) :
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
    exact mem _ (tb 0 le_rfl (by linarith))
  have dom : ∀ d : Fin 5, (d = b ∨ d = c) → z d < X 0 d → ∃ x ∈ K, VNM.Dominates v x z := by
    intro d hd g
    obtain ⟨e, e0, e1, e2⟩ : ∃ e, 0 < e ∧ 3 * e ≤ U ∧ e < 2 * (X 0 d - z d) := by
      have g' : 0 < X 0 d - z d := by linarith
      refine ⟨min (U / 3) (X 0 d - z d), lt_min (by linarith) g', ?_, ?_⟩
      · have := min_le_left (U / 3) (X 0 d - z d)
        linarith
      · have := min_le_right (U / 3) (X 0 d - z d)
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
    refine ⟨X e, mem _ T, {p, q, d}, by simp, ?_, ?_⟩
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

/-- [J.3], two-bad and M: a two-bad point lies on the cut piece `W`. -/
theorem tb_mem (H : Game v) {h a b c d : Fin 5} (n : [h, a, b, c, d].Nodup)
    (g2 : 2 * lv v h = v {h, a, b} + v {h, c} + v {h, d} - 1)
    (only : ∀ i j, CutP v h i j → i = a ∧ j = d)
    {x : Fin 5 → ℝ} (T : TB v h a b c d x) : x ∈ PW v h a b c d ∩ Cut v h := by
  have R := reg H n
  obtain ⟨-, -, -, -, -, -, -, -, -, -, Eab, Eac, -, -, -, -, -, f3, -⟩ := R
  have tot : x h + x a + x b + x c + x d = 1 := (sum5 x n).symm.trans (T.imp.1.trans H.univ)
  have L : Lc v h a b c d = lv v h + Ex v h {h, a, c} := by
    unfold Lc
    rw [Eac]
    linarith
  have k0 := T.k0
  have al0 := T.al0
  have mu0 := T.mu0
  have pw := T.pw
  have qw := T.qw
  have bc := T.bc
  refine ⟨⟨T.imp, x h - lv v h, x h + x a - v {h, a}, by linarith, by linarith, by linarith,
    by linarith, by ring, by linarith, by ring, ?_, ?_⟩, fun i j C => ?_⟩
  · linarith
  · linarith
  · obtain ⟨r, s⟩ := only i j C
    rw [r, s]
    exact qw

#print axioms joint_case
#print axioms tb_mem

end VNM.Tops
