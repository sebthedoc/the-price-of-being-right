import CutM
import CorePj
import NoH1ND5
import TypeD5
import TypeN5

/-!
[J.3], [J.5], [J.6] and [J.7] for a player of type N or D (three bad triples on three partners)
under the cuts.
-/

set_option maxHeartbeats 4000000

namespace VNM.Tops

variable {v : Finset (Fin 5) → ℝ}

/-- `joint_case`, asking only for the two-bad points that lie above `z` at `p`. -/
theorem joint_case_ge (H : Game v) {p q b c w : Fin 5} (n : [p, q, b, c, w].Nodup)
    (z : Fin 5 → ℝ) (hz : z ∈ VNM.imputations v)
    (pairs : ∀ i j : Fin 5, i ≠ j → v {i, j} ≤ z i + z j)
    (lp : lv v p ≤ z p)
    (unsafe_ : 0 < Lc v p q b c w - z p - (z p + z q - v {p, q}))
    (more : v {q, w} - z q ≤ v {p, w} - z p)
    (K : Set (Fin 5 → ℝ)) (mem : ∀ x, TB v p q b c w x → z p ≤ x p → x ∈ K) (zK : z ∉ K) :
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
    exact mem _ (tb 0 le_rfl (by linarith)) (by rw [Xp]; linarith)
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
    refine ⟨X e, mem _ T (by rw [Xp]; linarith), {p, q, d}, by simp, ?_, ?_⟩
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

namespace W3

theorem thr_cpl (H : Game v) {h a b c d : Fin 5} (T : ThreeBad v h a b c d)
    (t : ℝ) (j : Fin 5) (lt : Lev v h t)
    (ta : j = a ∨ j = d → lv v h + Ex v h {h, a, c} ≤ t)
    (tb : j = b → lv v h + Ex v h {h, b, c} ≤ t)
    (tc : j = c → lv v h + EE v h a b c ≤ t)
    (jm : j = a ∨ j = b ∨ j = c ∨ j = d) : Cpl v h j t := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have F := facts H T
  have L := lv_le h _ lt
  intro U U' cU mU cU' mU' cp
  have mem : ∀ W : Finset (Fin 5), W.card = 3 → h ∈ W → W ∈ tri h := fun W x y => by
    simp only [tri, Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨⟨Finset.subset_univ _, x⟩, y⟩
  by_cases bU : 0 < Ex v h U
  swap
  · exact Or.inl (lev_of_good (not_lt.1 bU))
  by_cases bU' : 0 < Ex v h U'
  swap
  · exact Or.inr (Or.inl (lev_of_good (not_lt.1 bU')))
  refine Or.inr (Or.inr ?_)
  have S : ∑ u ∈ Finset.univ.erase h, v {h, u} - 1 = 3 * fv v h := by unfold fv; ring
  rw [S]
  have XE : ∀ W, X v h W = Ex v h W - lv v h := fun W => by unfold Ex; ring
  have symm : Couple h j U U' → Couple h j U' U := by
    rintro ⟨ne, c' | ⟨m1, m2⟩ | ⟨m1, m2⟩⟩
    · exact ⟨ne.symm, Or.inl c'.symm⟩
    · exact ⟨ne.symm, Or.inr (Or.inl ⟨m2, m1⟩)⟩
    · exact ⟨ne.symm, Or.inr (Or.inr ⟨m2, m1⟩)⟩
  -- which partners can make each couple
  have share : ∀ x y z : Fin 5, h ≠ x → h ≠ y → h ≠ z → x ≠ y → x ≠ z → y ≠ z →
      Couple h j {h, x, y} {h, x, z} → j ≠ h → j ≠ y ∧ j ≠ z := by
    rintro x y z hx hy hz xy xz yz ⟨-, c' | ⟨m1, m2⟩ | ⟨m1, m2⟩⟩ jh
    · have a1 : x ∈ ({h, x, y} : Finset (Fin 5)).erase h := by simp [Ne.symm hx]
      have a2 : x ∈ ({h, x, z} : Finset (Fin 5)).erase h := by simp [Ne.symm hx]
      exact absurd a2 (Finset.disjoint_left.1 c' a1)
    · refine ⟨fun e => ?_, fun e => ?_⟩
      · rw [e] at m2; simp [Ne.symm hy, Ne.symm xy, yz] at m2
      · rw [e] at m1; simp [Ne.symm hz, Ne.symm xz, Ne.symm yz] at m1
    · refine ⟨fun e => ?_, fun e => ?_⟩
      · exact m1 (by rw [e]; simp)
      · exact m2 (by rw [e]; simp)
  have jh : j ≠ h := by
    rcases jm with r | r | r | r <;> rw [r]
    exacts [Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd]
  have sw : ∀ x y : Fin 5, ({h, x, y} : Finset (Fin 5)) = {h, y, x} := fun x y => by
    rw [Finset.pair_comm]
  have e2 := T.le1
  have e3 := T.le2
  have dD := F.dD
  have C1 : Couple h j {h, a, b} {h, a, c} →
      X v h {h, a, b} + X v h {h, a, c} + 3 * fv v h ≤ t := by
    intro c1
    have q := share a b c ha hb hc ab ac bc c1 jh
    have : j = a ∨ j = d := by
      rcases jm with r | r | r | r
      exacts [Or.inl r, absurd r q.1, absurd r q.2, Or.inr r]
    have := ta this
    rw [XE, XE]; linarith
  have C2 : Couple h j {h, a, b} {h, b, c} →
      X v h {h, a, b} + X v h {h, b, c} + 3 * fv v h ≤ t := by
    intro c1
    rw [sw a b] at c1
    have q := share b a c hb ha hc (Ne.symm ab) bc ac c1 jh
    rcases jm with r | r | r | r
    · exact absurd r q.1
    · have := tb r; rw [XE, XE]; linarith
    · exact absurd r q.2
    · have := ta (Or.inr r); rw [XE, XE]; linarith
  have C3 : Couple h j {h, a, c} {h, b, c} →
      X v h {h, a, c} + X v h {h, b, c} + 3 * fv v h ≤ t := by
    intro c1
    rw [sw a c, sw b c] at c1
    have q := share c a b hc ha hb (Ne.symm ac) (Ne.symm bc) ab c1 jh
    have E : EE v h a b c = Ex v h {h, a, c} + Ex v h {h, b, c} - Ex v h {h, a, b} := rfl
    rcases jm with r | r | r | r
    · exact absurd r q.1
    · exact absurd r q.2
    · have := tc r; rw [XE, XE]; linarith
    · have := ta (Or.inr r); rw [XE, XE]; linarith
  rcases T.only U (mem U cU mU) bU with r | r | r <;>
    rcases T.only U' (mem U' cU' mU') bU' with r' | r' | r' <;> rw [r, r'] at cp symm ⊢
  · exact absurd rfl cp.1
  · exact C1 cp
  · exact C2 cp
  · rw [add_comm (X v h {h, a, c})]; exact C1 (symm cp)
  · exact absurd rfl cp.1
  · exact C3 cp
  · rw [add_comm (X v h {h, b, c})]; exact C2 (symm cp)
  · rw [add_comm (X v h {h, b, c})]; exact C3 (symm cp)
  · exact absurd rfl cp.1

/-- A bad triple of `h` has two of `a`, `b`, `c` as partners. -/
theorem badin {h a b c d : Fin 5} (T : ThreeBad v h a b c d) {x y : Fin 5}
    (n : [h, x, y].Nodup) (q : 0 < Ex v h {h, x, y}) :
    x ∈ ({a, b, c} : Finset (Fin 5)) ∧ y ∈ ({a, b, c} : Finset (Fin 5)) := by
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨hx, hy⟩, -⟩ := n0
  have o := T.only _ (tri_mem h x y n) q
  have key : ∀ w : Fin 5, w ∈ ({h, x, y} : Finset (Fin 5)) → h ≠ w →
      w ∈ ({a, b, c} : Finset (Fin 5)) := by
    intro w mw hw
    rcases o with o | o | o <;> rw [o] at mw <;>
      simp only [Finset.mem_insert, Finset.mem_singleton, Ne.symm hw, false_or] at mw ⊢
    · exact mw.elim Or.inl (fun e => Or.inr (Or.inl e))
    · exact mw.elim Or.inl (fun e => Or.inr (Or.inr e))
    · exact Or.inr mw
  exact ⟨key x (by simp) hx, key y (by simp) hy⟩

theorem idx {a b c x : Fin 5} (m : x ∈ ({a, b, c} : Finset (Fin 5))) : ∃ t : Fin 3, x = P a b c t := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at m
  rcases m with r | r | r
  exacts [⟨0, r⟩, ⟨1, r⟩, ⟨2, r⟩]

/-- The joint couples of an N or D player have the fifth player `d`. -/
theorem cut_nd {h a b c d : Fin 5} (T : ThreeBad v h a b c d) {i j : Fin 5} (C : CutP v h i j) :
    j = d ∧ ∃ t : Fin 3, i = P a b c t := by
  obtain ⟨u, w, n, bu, bw, -⟩ := C
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨hi, hu, hw, hj⟩, ⟨iu, iw, ij⟩, ⟨uw, uj⟩, wj⟩ := n0
  have p1 := badin T (x := i) (y := u) (by simp [hi, hu, iu]) bu
  have p2 := badin T (x := i) (y := w) (by simp [hi, hw, iw]) bw
  refine ⟨?_, idx p1.1⟩
  have sub : ({i, u, w} : Finset (Fin 5)) ⊆ {a, b, c} := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with r | r | r <;> rw [r]
    exacts [p1.1, p1.2, p2.2]
  have c3 : ({i, u, w} : Finset (Fin 5)).card = 3 :=
    Finset.card_eq_three.mpr ⟨i, u, w, iu, iw, uw, rfl⟩
  have eq : ({i, u, w} : Finset (Fin 5)) = {a, b, c} :=
    Finset.eq_of_subset_of_card_le sub (by rw [c3]; exact Finset.card_le_three)
  have jn : j ∉ ({a, b, c} : Finset (Fin 5)) := by
    rw [← eq]; simp [Ne.symm ij, Ne.symm uj, Ne.symm wj]
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at jn
  have m : j ∈ ({h, a, b, c, d} : Finset (Fin 5)) := univ5 T.nodup ▸ Finset.mem_univ j
  simp only [Finset.mem_insert, Finset.mem_singleton, Ne.symm hj, jn.1, jn.2.1, jn.2.2,
    false_or] at m
  exact m

/-- The joint condition of the couple with shared partner `P q`. -/
theorem nd_J {h a b c d : Fin 5} (T : ThreeBad v h a b c d) {q j l : Fin 3} (qj : q ≠ j)
    (ql : q ≠ l) (jl : j ≠ l) (C : CutP v h (P a b c q) d) :
    0 < 2 * v {h, P a b c q, P a b c j} + 2 * v {h, P a b c q, P a b c l} + v {h, d} +
      v {P a b c q, d} - 3 * v {h, P a b c q} - 2 := by
  obtain ⟨u, w, n, bu, bw, J⟩ := C
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨hi, hu, hw, -⟩, ⟨iu, iw, -⟩, ⟨uw, -⟩, -⟩ := n0
  obtain ⟨t, ht⟩ := idx (badin T (x := P a b c q) (y := u) (by simp [hi, hu, iu]) bu).2
  obtain ⟨t', ht'⟩ := idx (badin T (x := P a b c q) (y := w) (by simp [hi, hw, iw]) bw).2
  have tq : t ≠ q := fun e => iu (by rw [ht, e])
  have tq' : t' ≠ q := fun e => iw (by rw [ht', e])
  have tt : t ≠ t' := fun e => uw (by rw [ht, ht', e])
  have key : ∀ q j l t t' : Fin 3, q ≠ j → q ≠ l → j ≠ l → t ≠ q → t' ≠ q → t ≠ t' →
      (t = j ∧ t' = l) ∨ (t = l ∧ t' = j) := by decide
  rw [ht, ht'] at J
  rcases key q j l t t' qj ql jl tq tq' tt with ⟨r, s⟩ | ⟨r, s⟩ <;> rw [r, s] at J <;> linarith

/-- `x(p_i d)` on a point of `W`. -/
theorem wsum (H : Game v) {h a b c d : Fin 5} (T : ThreeBad v h a b c d) {x : Fin 5 → ℝ}
    {k : ℝ} {s : Fin 3 → ℝ} (xd : x d = v {h, d} - (lv v h + k))
    (xp : ∀ i, x (P a b c i) = v {h, P a b c i} +
        (De v h a b - ex v h a b c i + 2 * k + s i) - (lv v h + k))
    (i j l : Fin 3) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l) :
    x (P a b c i) + x d = 1 - v {h, P a b c j, P a b c l} + s i := by
  have F := facts H T
  have e := ex_tri (v := v) (h := h) (a := a) (b := b) (c := c) (i := i) (j := j) (k := l) ij il jl
  obtain ⟨hp, -, inj, -⟩ := partners T.nodup
  have nd : [h, P a b c j, P a b c l].Nodup := by simp [hp j, hp l, inj.ne jl]
  unfold Ex at e
  rw [X_triple _ _ _ nd] at e
  have es := ex_sum v h a b c
  have s1 := sum_three (f := ex v h a b c) ij il jl
  have dd : De v h a b = Ex v h {h, a, b} := rfl
  have g2 := F.g2
  have f3 := F.f3
  have dD := F.dD
  have key : ∀ i j l : Fin 3, i ≠ j → i ≠ l → j ≠ l →
      v {h, P a b c i} + v {h, d} + De v h a b - ex v h a b c i - 2 * lv v h
        = 1 - v {h, P a b c j, P a b c l} := by
    intro i j l ij il jl
    have e := ex_tri (v := v) (h := h) (a := a) (b := b) (c := c) (i := i) (j := j) (k := l) ij il jl
    have nd : [h, P a b c j, P a b c l].Nodup := by simp [hp j, hp l, inj.ne jl]
    unfold Ex at e
    rw [X_triple _ _ _ nd] at e
    have u : ∀ i j l : Fin 3, i ≠ j → i ≠ l → j ≠ l →
        v {h, P a b c i} + v {h, P a b c j} + v {h, P a b c l} = v {h, a} + v {h, b} + v {h, c} := by
      intro i j l ij il jl
      have := sum_three (f := fun t => v {h, P a b c t}) ij il jl
      exact this.symm
    have := u i j l ij il jl
    rw [dd]
    linarith
  have := key i j l ij il jl
  rw [xp i, xd]
  linarith

/-- A point of `W` with the values of `mk` satisfies the cuts if `s_i >= -1/10` at every joint
partner. -/
theorem mkc (H : Game v) {h a b c d : Fin 5} (T : ThreeBad v h a b c d) (k : ℝ) (s : Fin 3 → ℝ)
    (k0 : 0 ≤ k) (ke : k ≤ Ex v h {h, a, c})
    (two : ∃ (t : Fin 3) (mu : ℝ), (∀ i, i ≠ t → s i = mu) ∧ 0 ≤ mu ∧ s t ≤ 0)
    (tot : s 0 + s 1 + s 2 = EE v h a b c - 3 * k)
    (rho : ∀ i, 0 ≤ De v h a b - ex v h a b c i + 2 * k + s i)
    (cut : ∀ i, CutP v h (P a b c i) d → -(1/10) ≤ s i) :
    ∃ x ∈ W v h a b c d ∩ Cut v h, x h = lv v h + k ∧ x d = v {h, d} - (lv v h + k) ∧
      ∀ i, x (P a b c i) = v {h, P a b c i} +
        (De v h a b - ex v h a b c i + 2 * k + s i) - (lv v h + k) := by
  obtain ⟨x, mx, xh, xd, xp⟩ := mk H T k s k0 ke two tot rho
  refine ⟨x, ⟨mx, fun i j C => ?_⟩, xh, xd, xp⟩
  obtain ⟨jd, t, it⟩ := cut_nd T C
  rw [jd, it] at C ⊢
  have others : ∀ t : Fin 3, ∃ j l : Fin 3, t ≠ j ∧ t ≠ l ∧ j ≠ l := by decide
  obtain ⟨j, l, tj, tl, jl⟩ := others t
  obtain ⟨hp, pd, inj, hd⟩ := partners T.nodup
  rw [wsum H T xd xp t j l tj tl jl]
  have nd : [h, P a b c j, P a b c l].Nodup := by simp [hp j, hp l, inj.ne jl]
  have tri3 : ({h, P a b c j, P a b c l} : Finset (Fin 5)).card = 3 :=
    Finset.card_eq_three.mpr ⟨_, _, _, hp j, hp l, inj.ne jl, rfl⟩
  have t1 := (H.three _ tri3).2
  have t2 := (H.two _ (Finset.card_pair (pd t))).2
  have := cut t C
  linarith

/-- [J.3]: a two-bad point of an N or D player is on the cut piece `W` if it has `al = 0` or
`E <= 3 k`. -/
theorem tbW (H : Game v) {h a b c d : Fin 5} (T : ThreeBad v h a b c d) {q j l : Fin 3}
    (qj : q ≠ j) (ql : q ≠ l) (jl : j ≠ l) {x : Fin 5 → ℝ}
    (t : TB v h (P a b c q) (P a b c j) (P a b c l) d x)
    (side : x h + x (P a b c q) = v {h, P a b c q} ∨ EE v h a b c ≤ 3 * (x h - lv v h)) :
    x ∈ W v h a b c d ∩ Cut v h := by
  have F := facts H T
  obtain ⟨hp, pd, inj, hd⟩ := partners T.nodup
  obtain ⟨k, hk⟩ : ∃ k, k = x h - lv v h := ⟨_, rfl⟩
  have k0 : 0 ≤ k := by have := t.k0; linarith
  have es := ex_sum v h a b c
  have f3 := F.f3
  have dD := F.dD
  have g2 := F.g2
  have dd : De v h a b = Ex v h {h, a, b} := rfl
  have E : EE v h a b c = Ex v h {h, a, c} + Ex v h {h, b, c} - Ex v h {h, a, b} := rfl
  have x0 : ex v h a b c 0 = Ex v h {h, b, c} := rfl
  have x1 : ex v h a b c 1 = Ex v h {h, a, c} := rfl
  have x2 : ex v h a b c 2 = Ex v h {h, a, b} := rfl
  have exD : ∀ t, ex v h a b c t ≤ De v h a b := by
    intro t; fin_cases t
    exacts [T.le2.trans T.le1, T.le1, le_rfl]
  have nd : [h, P a b c q, P a b c j].Nodup := by simp [hp q, hp j, inj.ne qj]
  have nd' : [h, P a b c q, P a b c l].Nodup := by simp [hp q, hp l, inj.ne ql]
  have Tj := ex_tri (v := v) (h := h) (a := a) (b := b) (c := c) (i := l) (j := q) (k := j)
    ql.symm jl.symm qj
  have Tl := ex_tri (v := v) (h := h) (a := a) (b := b) (c := c) (i := j) (j := q) (k := l)
    qj.symm jl ql
  unfold Ex at Tj Tl
  rw [X_triple _ _ _ nd] at Tj
  rw [X_triple _ _ _ nd'] at Tl
  obtain ⟨s, hs⟩ : ∃ s : Fin 3 → ℝ, s = fun i => x (P a b c i) + x h - v {h, P a b c i} -
      De v h a b + ex v h a b c i - 2 * k := ⟨_, rfl⟩
  have se : ∀ i, s i = x (P a b c i) + x h - v {h, P a b c i} - De v h a b + ex v h a b c i -
      2 * k := fun i => by rw [hs]
  have tot5 : x h + x (P a b c 0) + x (P a b c 1) + x (P a b c 2) + x d = 1 := by
    rw [← sum_partners T.nodup x, t.imp.1, H.univ]
  have tot5' : x h + x (P a b c q) + x (P a b c j) + x (P a b c l) + x d = 1 := by
    have := sum_three (f := fun i => x (P a b c i)) qj ql jl
    linarith
  have sumv : v {h, P a b c 0} + v {h, P a b c 1} + v {h, P a b c 2} =
      v {h, a} + v {h, b} + v {h, c} := rfl
  have pw := t.pw
  have sv3 : v {h, P a b c q} + v {h, P a b c j} + v {h, P a b c l} =
      v {h, a} + v {h, b} + v {h, c} :=
    (sum_three (f := fun i => v {h, P a b c i}) qj ql jl).symm.trans sumv
  have tot : s 0 + s 1 + s 2 = EE v h a b c - 3 * k := by
    rw [se, se, se, E]
    rw [x0, x1, x2, dd] at *
    linarith
  have bc := t.bc
  have mu0 := t.mu0
  have al0 := t.al0
  have qw := t.qw
  unfold Lc at mu0
  have Dv : De v h a b = 3 * (lv v h - fv v h) := by rw [dd]; exact dD
  have sj : s j = v {h, P a b c q, P a b c l} - (x h + x (P a b c q) + x (P a b c l)) := by
    rw [se]; linarith
  have sl : s l = v {h, P a b c q, P a b c j} - (x h + x (P a b c q) + x (P a b c j)) := by
    rw [se]; linarith
  have eq : s j = s l := by rw [sj, sl]; linarith
  have mu : 0 ≤ s j := by rw [sj]; linarith
  have sq : s q ≤ 0 := by
    rcases side with r | r
    · rw [se]; have := exD q; linarith
    · have := sum_three (f := s) qj ql jl
      linarith
  have rho : ∀ i, 0 ≤ De v h a b - ex v h a b c i + 2 * k + s i := by
    intro i
    have key : ∀ q j l i : Fin 3, q ≠ j → q ≠ l → j ≠ l → i = q ∨ i = j ∨ i = l := by decide
    rcases key q j l i qj ql jl with r | r | r <;> rw [r]
    · rw [se]; linarith
    · linarith [exD j]
    · linarith [exD l]
  have ke : k ≤ Ex v h {h, a, c} := by
    have small : ∀ j l : Fin 3, j ≠ l →
        ex v h a b c j + ex v h a b c l - De v h a b ≤ Ex v h {h, a, c} := by
      intro j l ne
      have e2 := T.le1
      have e3 := T.le2
      fin_cases j <;> fin_cases l <;> simp at ne <;>
        simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, x0, x1, x2, dd] <;>
        linarith
    have := small j l jl
    have xh : x h ≤ v {h, P a b c q, P a b c j} + v {h, P a b c q, P a b c l} + v {h, d} -
        v {h, P a b c q} - 1 := by linarith
    linarith
  refine ⟨⟨t.imp, k, s, k0, ke, ⟨q, s j, fun i ne => ?_, mu, sq⟩, tot, by linarith, by linarith,
    fun i => ⟨rho i, by rw [se]; ring⟩⟩, fun i i' C => ?_⟩
  · have key : ∀ q j l i : Fin 3, q ≠ j → q ≠ l → j ≠ l → i ≠ q → i = j ∨ i = l := by decide
    rcases key q j l i qj ql jl ne with r | r <;> rw [r]
    exact eq.symm
  obtain ⟨jd, u, iu⟩ := cut_nd T C
  rw [jd, iu]
  have key : ∀ q j l i : Fin 3, q ≠ j → q ≠ l → j ≠ l → i = q ∨ i = j ∨ i = l := by decide
  have pos : ∀ u j l : Fin 3, u ≠ j → u ≠ l → j ≠ l → 0 ≤ s u →
      v {P a b c u, d} ≤ x (P a b c u) + x d := by
    intro u j l uj ul jl su
    have nd : [h, P a b c j, P a b c l].Nodup := by simp [hp j, hp l, inj.ne jl]
    have Tu := ex_tri (v := v) (h := h) (a := a) (b := b) (c := c) (i := u) (j := j) (k := l)
      uj ul jl
    unfold Ex at Tu
    rw [X_triple _ _ _ nd] at Tu
    have tot' : x h + x (P a b c u) + x (P a b c j) + x (P a b c l) + x d = 1 := by
      have := sum_three (f := fun i => x (P a b c i)) uj ul jl
      linarith
    have su' : s u = v {h, P a b c j, P a b c l} - (x h + x (P a b c j) + x (P a b c l)) := by
      have sv := sum_three (f := fun i => v {h, P a b c i}) uj ul jl
      have se' := sum_three (f := ex v h a b c) uj ul jl
      rw [se]; linarith
    have tri3 : ({h, P a b c j, P a b c l} : Finset (Fin 5)).card = 3 :=
      Finset.card_eq_three.mpr ⟨_, _, _, hp j, hp l, inj.ne jl, rfl⟩
    have t1 := (H.three _ tri3).2
    have t2 := (H.two _ (Finset.card_pair (pd u))).2
    linarith
  rcases key q j l u qj ql jl with r | r | r <;> rw [r]
  · exact qw
  · exact pos j q l qj.symm jl ql mu
  · exact pos l q j ql.symm jl.symm qj (eq ▸ mu)

end W3

/-- [J.5]: the pair of a joint couple below its couple value, by the `al = 0` two-bad points of the
two players.  Type-free. -/
theorem pair_tb (H : Game v) {h q b c d : Fin 5} (n : [h, q, b, c, d].Nodup)
    (J : 0 < 2 * v {h, q, b} + 2 * v {h, q, c} + v {h, d} + v {q, d} - 3 * v {h, q} - 2)
    (z : Fin 5 → ℝ) (lh : lv v h ≤ z h) (lq : lv v q ≤ z q) (ze : z h < Lc v h q b c d)
    (zj : z h + z q < v {h, q}) (K : Set (Fin 5 → ℝ))
    (own : ∀ x, TB v h q b c d x → x h + x q = v {h, q} → x ∈ K)
    (par : ∀ x, TB v q h b c d x → x q + x h = v {h, q} → x ∈ K) :
    ∃ x ∈ K, VNM.Dominates v x z := by
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨hq, hb, hc, hd⟩, ⟨qb, qc, qd⟩, ⟨bc, bd⟩, cd⟩ := n0
  have na : [q, h, b, c, d].Nodup := by
    simp [Ne.symm hq, qb, qc, qd, hb, hc, hd, bc, bd, cd]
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
    obtain ⟨x, t, e1, e2⟩ := tb_pt H n y (by linarith) y3 y4
    exact ⟨x, own x t (by rw [e1, e2]; ring), dom_pair hq (by rw [e1, e2]; linarith)
      (by rw [e1]; linarith) (by rw [e2]; linarith)⟩
  have use_q : ∀ y : ℝ, z q < y → y < v {h, q} - z h → y ≤ Lc v q h b c d →
      2 * y ≤ v {h, q} + v {q, d} - v {h, d} → ∃ x ∈ K, VNM.Dominates v x z := by
    intro y y1 y2 y3 y4
    obtain ⟨x, t, e1, e2⟩ := tb_pt H na y (by linarith) y3 (by rw [qp]; exact y4)
    rw [qp] at e2
    exact ⟨x, par x t (by rw [e1, e2]; ring), dom_pair (Ne.symm hq) (by rw [qp, e1, e2]; linarith)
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

namespace W3

/-- The pair at the fifth player by the core, from `l_h + E/3` on. -/
theorem pnd (H : Game v) {h a b c d : Fin 5} (T : ThreeBad v h a b c d)
    (z : Fin 5 → ℝ) (h1 : Arm v h (z h)) (lz : Lev v h (z h))
    (low : lv v h + EE v h a b c / 3 ≤ z h) (hd : Thr v d h (z d))
    (hlt : z h + z d < v {h, d}) (hP : Pn v h d ≤ v {h, d}) :
    ∃ x ∈ VNM.core v, VNM.Dominates v x z := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd'⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have F := facts H T
  have E : EE v h a b c = Ex v h {h, a, c} + Ex v h {h, b, c} - Ex v h {h, a, b} := rfl
  have nod : [h, d, a, b, c].Nodup := by
    simp [ha, hb, hc, hd', ab, ac, bc, Ne.symm ad, Ne.symm bd, Ne.symm cd]
  have good : ∀ U : Finset (Fin 5), U.card = 3 → h ∈ U → d ∈ U → Ex v h U ≤ 0 := by
    intro U cU mU dU
    refine not_lt.1 fun q => ?_
    have mem : U ∈ tri h := by
      simp only [tri, Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨⟨Finset.subset_univ _, cU⟩, mU⟩
    rcases T.only U mem q with r | r | r <;> rw [r] at dU <;>
      simp [Ne.symm hd', Ne.symm ad, Ne.symm bd, Ne.symm cd] at dU
  refine lemmaPj3 H z (p := h) (w := d) (q := a) (b := b) (c := c) nod lz h1
    (fun U U' cU mU cU' mU' _ side => ?_) ?_ hd hlt hP
  · rcases side with q | q
    · exact Or.inl (lev_of_good (good U cU mU q))
    · exact Or.inr (Or.inl (lev_of_good (good U' cU' mU' q)))
  · have g2 := F.g2
    have f3 := F.f3
    have dD := F.dD
    have Eab := F.Eab
    have Eac := F.Eac
    have Ebc := F.Ebc
    linarith

/-- [J.5], the pair at the fifth player when H1 fails there, from `l_h + E/3` on. -/
theorem zd3 (H : Game v) {h a b c d : Fin 5} (T : ThreeBad v h a b c d) (z : Fin 5 → ℝ)
    (lo : lv v h ≤ z h) (low : lv v h + EE v h a b c / 3 ≤ z h)
    (up : z h < v {h, d} - (1 - v (Finset.univ.erase d)))
    (vio : z h + z d < v {h, d}) : ∃ x ∈ Zp v h d, VNM.Dominates v x z := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have F := facts H T
  have g2 := F.g2
  have f3 := F.f3
  have dD := F.dD
  have Eab := F.Eab
  have Eac := F.Eac
  have Ebc := F.Ebc
  have g0 := F.g0
  have g1 := F.g1
  have s2 := F.s2
  have e1 := T.le1
  have e2 := T.le2
  have e3 := T.bbc
  have E : EE v h a b c = Ex v h {h, a, c} + Ex v h {h, b, c} - Ex v h {h, a, b} := rfl
  have two : ∀ i j : Fin 5, i ≠ j → 7/25 ≤ v {i, j} ∧ v {i, j} ≤ 7/20 :=
    fun i j h => H.two _ (Finset.card_pair h)
  have md := mp_bounds H d
  obtain ⟨m, hm⟩ : ∃ w, w = max (EE v h a b c) 0 / 3 := ⟨_, rfl⟩
  have m0 : 0 ≤ m := by rw [hm]; have := le_max_right (EE v h a b c) 0; linarith
  have m1 : EE v h a b c ≤ 3 * m := by
    rw [hm]; have := le_max_left (EE v h a b c) 0; linarith
  have m2 : lv v h + m ≤ z h := by
    rw [hm]
    rcases max_cases (EE v h a b c) 0 with ⟨r, -⟩ | ⟨r, -⟩ <;> rw [r] <;> linarith
  have mD : 3 * m ≤ Ex v h {h, a, b} := by
    rw [hm]
    have : max (EE v h a b c) 0 ≤ Ex v h {h, a, b} := max_le (by linarith) (by linarith)
    linarith
  obtain ⟨y, y1, y2⟩ := exists_between
    (lt_min up (show z h < v {h, d} - z d by linarith))
  have y3 := y2.trans_le (min_le_left _ _)
  have y4 := y2.trans_le (min_le_right _ _)
  -- the slacks over the floors of level `l_h + m`
  obtain ⟨sb, hsb⟩ : ∃ w, w = max 0 ((Ex v h {h, a, b} + Ex v h {h, b, c} -
      Ex v h {h, a, c} + m) / 2) := ⟨_, rfl⟩
  obtain ⟨sc, hsc⟩ : ∃ w, w = max 0 ((Ex v h {h, a, c} + Ex v h {h, b, c} -
      Ex v h {h, a, b} + m) / 2) := ⟨_, rfl⟩
  obtain ⟨sa, hsa⟩ : ∃ w, w = Ex v h {h, a, b} + 3 * m - sb - sc := ⟨_, rfl⟩
  have key : 0 ≤ sa ∧ 0 ≤ sb ∧ 0 ≤ sc ∧ Ex v h {h, a, b} + m ≤ sa + sb ∧
      Ex v h {h, a, c} + m ≤ sa + sc ∧ Ex v h {h, b, c} + m ≤ sb + sc := by
    rcases max_cases (0:ℝ) ((Ex v h {h, a, b} + Ex v h {h, b, c} - Ex v h {h, a, c} + m) / 2)
      with ⟨r1, q1⟩ | ⟨r1, q1⟩ <;>
    rcases max_cases (0:ℝ) ((Ex v h {h, a, c} + Ex v h {h, b, c} - Ex v h {h, a, b} + m) / 2)
      with ⟨r2, q2⟩ | ⟨r2, q2⟩ <;>
    rw [r1] at hsb <;> rw [r2] at hsc <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  obtain ⟨sa0, sb0, sc0, pab, pac, pbc⟩ := key
  obtain ⟨xa, hxa⟩ : ∃ w, w = v {h, a} - (lv v h + m) + sa := ⟨_, rfl⟩
  obtain ⟨xb, hxb⟩ : ∃ w, w = v {h, b} - (lv v h + m) + sb := ⟨_, rfl⟩
  obtain ⟨xc, hxc⟩ : ∃ w, w = v {h, c} - (lv v h + m) + sc := ⟨_, rfl⟩
  let X : Fin 5 → ℝ := fun i =>
    if i = h then y else if i = d then v {h, d} - y else if i = a then xa
    else if i = b then xb else xc
  have Xh : X h = y := by simp [X]
  have Xd : X d = v {h, d} - y := by simp [X, Ne.symm hd]
  have Xa : X a = xa := by simp [X, Ne.symm ha, ad]
  have Xb : X b = xb := by simp [X, Ne.symm hb, bd, Ne.symm ab]
  have Xc : X c = xc := by simp [X, Ne.symm hc, cd, Ne.symm ac, Ne.symm bc]
  have Xsum : X h + X a + X b + X c + X d = 1 := by
    rw [Xh, Xa, Xb, Xc, Xd, hxa, hxb, hxc, hsa]
    linarith
  have all : ∀ i : Fin 5, i = h ∨ i = a ∨ i = b ∨ i = c ∨ i = d := by
    have k : ∀ h a b c d i : Fin 5, [h, a, b, c, d].Nodup →
        i = h ∨ i = a ∨ i = b ∨ i = c ∨ i = d := by decide +kernel
    exact fun i => k h a b c d i n
  have wa := two h a ha
  have wb := two h b hb
  have wc := two h c hc
  have wd := two h d hd
  have small : Ex v h {h, a, b} ≤ 1/8 := by linarith
  have yl : lv v h ≤ y := by linarith
  have imp : X ∈ VNM.imputations v := by
    refine ⟨?_, fun i => ?_⟩
    · rw [H.univ]
      exact (sum5 X n).trans Xsum
    · rw [H.single]
      rcases all i with r | r | r | r | r <;> rw [r]
      · rw [Xh]; linarith
      · rw [Xa]; linarith
      · rw [Xb]; linarith
      · rw [Xc]; linarith
      · rw [Xd]; linarith
  have held : ∀ j, h ≠ j → v {h, j} ≤ X h + X j := by
    intro j hj
    rw [Xh]
    rcases all j with r | r | r | r | r <;> rw [r]
    · exact absurd r.symm hj
    · rw [Xa]; linarith
    · rw [Xb]; linarith
    · rw [Xc]; linarith
    · rw [Xd]; linarith
  refine ⟨X, ⟨imp, by rw [Xh]; exact yl, by rw [Xh]; linarith, by rw [Xh, Xd]; ring, held, ?_⟩,
    dom_pair hd (by rw [Xh, Xd]; linarith) (by rw [Xh]; exact y1) (by rw [Xd]; linarith)⟩
  intro i j nij
  have m0' := nij
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at m0'
  obtain ⟨⟨-, hi, hj⟩, ⟨di, dj⟩, ij⟩ := m0'
  have three : ∀ p q : Fin 5, (p = a ∧ q = b) ∨ (p = a ∧ q = c) ∨ (p = b ∧ q = c) →
      v {h, p, q} ≤ X h + X p + X q := by
    rintro p q (⟨r, s⟩ | ⟨r, s⟩ | ⟨r, s⟩) <;> rw [r, s, Xh]
    · rw [Xa, Xb]; linarith
    · rw [Xa, Xc]; linarith
    · rw [Xb, Xc]; linarith
  have sw : ∀ p q : Fin 5, v {h, p, q} ≤ X h + X p + X q → v {h, q, p} ≤ X h + X q + X p := by
    intro p q t
    rw [Finset.pair_comm q p]
    linarith
  rcases all i with ri | ri | ri | ri | ri
  · exact absurd ri.symm hi
  all_goals rcases all j with rj | rj | rj | rj | rj
  all_goals first
    | exact absurd rj.symm hj
    | exact absurd (ri.trans rj.symm) ij
    | exact absurd ri.symm di
    | exact absurd rj.symm dj
    | exact three i j (Or.inl ⟨ri, rj⟩)
    | exact three i j (Or.inr (Or.inl ⟨ri, rj⟩))
    | exact three i j (Or.inr (Or.inr ⟨ri, rj⟩))
    | exact sw _ _ (three j i (Or.inl ⟨rj, ri⟩))
    | exact sw _ _ (three j i (Or.inr (Or.inl ⟨rj, ri⟩)))
    | exact sw _ _ (three j i (Or.inr (Or.inr ⟨rj, ri⟩)))

/-- [J.6] and [J.7] for an N or D player who is unsafe through some couple: the cut piece `W`
serves `z`, unless the couple is joint, `F_0 <= 0` and the partner is the more unsafe one. -/
theorem nd_unsafe (H : Game v) {h a b c d : Fin 5} (T : ThreeBad v h a b c d)
    (z : Fin 5 → ℝ) (hz : z ∈ VNM.imputations v)
    (P2 : ∀ p q : Fin 5, p ≠ q → v {p, q} ≤ z p + z q) (lz : lv v h ≤ z h)
    (K : Set (Fin 5 → ℝ)) (s1 : W v h a b c d ∩ Cut v h ⊆ K) (zK : z ∉ K)
    (i0 j0 l0 : Fin 3) (i0j : i0 ≠ j0) (i0l : i0 ≠ l0) (j0l : j0 ≠ l0)
    (lt : z h - lv v h + (z h + z (P a b c i0) - v {h, P a b c i0}) <
      ex v h a b c j0 + ex v h a b c l0 - De v h a b)
    (other : CutP v h (P a b c i0) d →
      0 < Lc v h (P a b c i0) (P a b c j0) (P a b c l0) d - z h -
        (z h + z (P a b c i0) - v {h, P a b c i0}) →
      v {h, d} - z h < v {P a b c i0, d} - z (P a b c i0) → ∃ x ∈ K, VNM.Dominates v x z) :
    ∃ x ∈ K, VNM.Dominates v x z := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have F := facts H T
  obtain ⟨hp, pd, inj, -⟩ := partners n
  have e2 := T.le1
  have e3 := T.le2
  have E : EE v h a b c = Ex v h {h, a, c} + Ex v h {h, b, c} - Ex v h {h, a, b} := rfl
  have dd : De v h a b = Ex v h {h, a, b} := rfl
  have x0 : ex v h a b c 0 = Ex v h {h, b, c} := rfl
  have x1 : ex v h a b c 1 = Ex v h {h, a, c} := rfl
  have x2 : ex v h a b c 2 = Ex v h {h, a, b} := rfl
  obtain ⟨k0, hk0⟩ : ∃ w, w = z h - lv v h := ⟨_, rfl⟩
  have k00 : 0 ≤ k0 := by linarith
  obtain ⟨sig, hsig⟩ : ∃ w : Fin 3 → ℝ, w = fun i => z h + z (P a b c i) - v {h, P a b c i} :=
    ⟨_, rfl⟩
  have sige : ∀ i, sig i = z h + z (P a b c i) - v {h, P a b c i} := fun i => by rw [hsig]
  have sig0 : ∀ i, 0 ≤ sig i := fun i => by rw [sige]; linarith [P2 h _ (hp i)]
  obtain ⟨r, hr⟩ : ∃ w, w = z h + z d - v {h, d} := ⟨_, rfl⟩
  have r0 : 0 ≤ r := by rw [hr]; linarith [P2 h d hd]
  have zs : z h + z (P a b c 0) + z (P a b c 1) + z (P a b c 2) + z d = 1 := by
    rw [← sum_partners n z, hz.1, H.univ]
  have sumv : v {h, P a b c 0} + v {h, P a b c 1} + v {h, P a b c 2} =
      v {h, a} + v {h, b} + v {h, c} := rfl
  have total : sig 0 + sig 1 + sig 2 + r = De v h a b + 3 * k0 := by
    have f3 := F.f3
    have dD := F.dD
    rw [sige, sige, sige, dd]
    linarith
  rw [← hk0, ← sige] at lt
  obtain ⟨FF, hFF⟩ : ∃ w, w = EE v h a b c - 3 * k0 := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ w : Fin 3 → ℝ, w = fun i => ex v h a b c i + sig i - De v h a b - 2 * k0 :=
    ⟨_, rfl⟩
  have Ae : ∀ i, A i = ex v h a b c i + sig i - De v h a b - 2 * k0 := fun i => by rw [hA]
  have es := ex_sum v h a b c
  have Asum : A 0 + A 1 + A 2 = FF - r := by rw [Ae, Ae, Ae]; linarith
  have exD : ∀ t, ex v h a b c t ≤ De v h a b := by
    intro t; fin_cases t
    exacts [e3.trans e2, e2, le_rfl]
  have below : A i0 < FF := by
    have := sum_three (f := ex v h a b c) i0j i0l j0l
    rw [Ae]; linarith
  have couple : ∀ j l : Fin 3, j ≠ l →
      ex v h a b c j + ex v h a b c l - De v h a b ≤ Ex v h {h, a, c} ∧
      ex v h a b c j + ex v h a b c l - De v h a b ≤ 2/25 := by
    intro j l q
    have m0 : ex v h a b c 0 ≤ 2/25 := by
      have := F.Ebc; have := F.g2; have := F.wb; have := F.wc; have := F.wd
      have n5 : [h, b, c].Nodup := by simp [hb, hc, bc]
      have n3 : [h, a, b].Nodup := by simp [ha, hb, ab]
      have t1 := (t_bounds H n5).2
      have t2 := (t_bounds H n3).2
      have wd := (w_bounds H hd).2
      rw [x0]; linarith
    have m1 : ex v h a b c 1 ≤ 2/25 := by
      have := F.Eac; have := F.g2; have := F.wa; have := F.wc; have := F.wd
      have n4 : [h, a, c].Nodup := by simp [ha, hc, ac]
      have n3 : [h, a, b].Nodup := by simp [ha, hb, ab]
      have t1 := (t_bounds H n4).2
      have t2 := (t_bounds H n3).2
      have wd := (w_bounds H hd).2
      rw [x1]; linarith
    have m2 := x2
    have e30 : ex v h a b c 1 = Ex v h {h, a, c} := x1
    fin_cases j <;> fin_cases l <;> simp at q <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      constructor <;> linarith
  have k0e : k0 < Ex v h {h, a, c} := by
    linarith [sig0 i0, (couple j0 l0 j0l).1]
  have zp : ∀ i, z (P a b c i) = v {h, P a b c i} +
      (De v h a b - ex v h a b c i + 2 * k0 + A i) - z h := fun i => by
    rw [Ae, sige]; ring
  have zsi : ∀ i, 0 ≤ De v h a b - ex v h a b c i + 2 * k0 + A i := fun i => by
    have := sig0 i
    rw [Ae]; linarith
  have three : ∀ a b c t : Fin 3, a ≠ b → a ≠ c → b ≠ c → t = a ∨ t = b ∨ t = c := by decide
  have finish : ∀ (i1 i2 i3 : Fin 3), i1 ≠ i2 → i1 ≠ i3 → i2 ≠ i3 →
      ∀ (eta : ℝ) (s : Fin 3 → ℝ), 0 < eta → eta < Ex v h {h, a, c} - k0 →
      (∃ (t : Fin 3) (mu : ℝ), (∀ i, i ≠ t → s i = mu) ∧ 0 ≤ mu ∧ s t ≤ 0) →
      s 0 + s 1 + s 2 = EE v h a b c - 3 * (k0 + eta) →
      A i1 - eta < s i1 → A i2 - eta < s i2 → 0 ≤ s i3 →
      (∀ i, CutP v h (P a b c i) d → -(1/10) ≤ s i) →
      ∃ x ∈ K, VNM.Dominates v x z := by
    intro i1 i2 i3 i12 i13 i23 eta s eta0 eta1 two tot g1 g2 g3 cut
    have rho : ∀ t, 0 ≤ De v h a b - ex v h a b c t + 2 * (k0 + eta) + s t := by
      intro t
      rcases three i1 i2 i3 t i12 i13 i23 with q | q | q <;> rw [q]
      · linarith [zsi i1]
      · linarith [zsi i2]
      · linarith [exD i3]
    obtain ⟨x, mx, xh, -, xp⟩ := mkc H T (k0 + eta) s (by linarith) (by linarith) two tot rho cut
    refine ⟨x, s1 mx, dom_T H T i13.symm i23.symm i12 tot xh xp g3
      (by rw [xh]; linarith) ?_ ?_⟩
    · rw [zp i1, xp i1]; linarith
    · rw [zp i2, xp i2]; linarith
  -- two equal `s` and no room: `z` itself is on the cut piece
  have onW : ∀ (i1 i2 i3 : Fin 3), i1 ≠ i2 → i1 ≠ i3 → i2 ≠ i3 → A i1 ≤ 0 → A i2 ≤ A i3 →
      ¬ 0 < FF - A i1 - 2 * A i2 → False := by
    intro i1 i2 i3 i12 i13 i23 neg o2 slack
    apply zK
    apply s1
    have Asum' : A i1 + A i2 + A i3 = FF - r := by
      rw [← sum_three (f := A) i12 i13 i23]; exact Asum
    have R : r = 0 := by linarith [not_lt.1 slack]
    have E23 : A i2 = A i3 := by linarith [not_lt.1 slack]
    have A2 : A i2 = (FF - A i1) / 2 := by linarith
    have A1F : A i1 ≤ FF := by
      have := below
      have : A i1 + 2 * A i2 = FF := by linarith
      rcases three i1 i2 i3 i0 i12 i13 i23 with q | q | q <;> rw [q] at below <;> linarith
    refine ⟨⟨hz, k0, A, k00, k0e.le, ⟨i1, (FF - A i1) / 2, fun t q => ?_, by linarith, neg⟩,
      by rw [Asum, R, hFF]; ring, by linarith, by linarith, fun i => ⟨zsi i, zp i⟩⟩,
      fun i j C => P2 i j (C.ne).2.2⟩
    rcases three i1 i2 i3 t i12 i13 i23 with w | w | w
    · exact absurd w q
    · rw [w]; exact A2
    · rw [w, ← E23]; exact A2
  -- the equal two nonnegative, the third with room
  have gen : ∀ (i1 i2 i3 : Fin 3), i1 ≠ i2 → i1 ≠ i3 → i2 ≠ i3 → ∀ (eta mu : ℝ), 0 < eta →
      eta < Ex v h {h, a, c} - k0 → 0 ≤ mu → FF - 3 * eta - 2 * mu ≤ 0 →
      A i1 - eta < FF - 3 * eta - 2 * mu → A i2 - eta < mu → A i3 - eta < mu ∨ 0 ≤ mu →
      (CutP v h (P a b c i1) d → -(1/10) ≤ FF - 3 * eta - 2 * mu) →
      ∃ x ∈ K, VNM.Dominates v x z := by
    intro i1 i2 i3 i12 i13 i23 eta mu eta0 eta1 mu0 neg g1 g2 _ cut
    obtain ⟨s, hs⟩ : ∃ s : Fin 3 → ℝ, s = fun q => if q = i1 then FF - 3 * eta - 2 * mu else mu :=
      ⟨_, rfl⟩
    have s1' : s i1 = FF - 3 * eta - 2 * mu := by simp [hs]
    have s2' : s i2 = mu := by simp [hs, i12.symm]
    have s3' : s i3 = mu := by simp [hs, i13.symm]
    refine finish i1 i2 i3 i12 i13 i23 eta s eta0 eta1 ⟨i1, mu, fun q w => by simp [hs, w], mu0,
      by rw [s1']; exact neg⟩ ?_ (by rw [s1']; exact g1) (by rw [s2']; exact g2)
      (by rw [s3']; exact mu0) (fun i C => ?_)
    · rw [sum_three (f := s) i12 i13 i23, s1', s2', s3']; linarith
    · by_cases q : i = i1
      · rw [q] at C ⊢; rw [s1']; exact cut C
      · have : s i = mu := by simp [hs, q]
        rw [this]; linarith
  have others : ∀ t : Fin 3, ∃ j l : Fin 3, t ≠ j ∧ t ≠ l ∧ j ≠ l := by decide
  by_cases low : FF ≤ 0
  · by_cases C : CutP v h (P a b c i0) d
    · -- the couple is joint: the two-bad point of the more unsafe player
      have sv3 : v {h, P a b c i0} + v {h, P a b c j0} + v {h, P a b c l0} =
          v {h, a} + v {h, b} + v {h, c} :=
        (sum_three (f := fun i => v {h, P a b c i}) i0j i0l j0l).symm.trans sumv
      have nd : [h, P a b c i0, P a b c j0].Nodup := by simp [hp i0, hp j0, inj.ne i0j]
      have nd' : [h, P a b c i0, P a b c l0].Nodup := by simp [hp i0, hp l0, inj.ne i0l]
      have Tj := ex_tri (v := v) (h := h) (a := a) (b := b) (c := c) (i := l0) (j := i0) (k := j0)
        i0l.symm j0l.symm i0j
      have Tl := ex_tri (v := v) (h := h) (a := a) (b := b) (c := c) (i := j0) (j := i0) (k := l0)
        i0j.symm j0l i0l
      unfold Ex at Tj Tl
      rw [X_triple _ _ _ nd] at Tj
      rw [X_triple _ _ _ nd'] at Tl
      have Le : Lc v h (P a b c i0) (P a b c j0) (P a b c l0) d =
          lv v h + (ex v h a b c j0 + ex v h a b c l0 - De v h a b) := by
        have f3 := F.f3
        have dD := F.dD
        have g2 := F.g2
        unfold Lc
        rw [dd]
        linarith
      have U : 0 < Lc v h (P a b c i0) (P a b c j0) (P a b c l0) d - z h -
          (z h + z (P a b c i0) - v {h, P a b c i0}) := by
        rw [Le, ← sige]; linarith
      by_cases side : v {P a b c i0, d} - z (P a b c i0) ≤ v {h, d} - z h
      · have nod : [h, P a b c i0, P a b c j0, P a b c l0, d].Nodup := by
          simp [hp i0, hp j0, hp l0, hd, pd, inj.ne i0j, inj.ne i0l, inj.ne j0l]
        refine joint_case_ge H nod z hz P2 lz U side K (fun x t xz => ?_) zK
        exact s1 (tbW H T i0j i0l j0l t (Or.inr (by rw [hFF] at low; linarith)))
      · exact other C U (not_le.1 side)
    · obtain ⟨j, l, tj, tl, jl⟩ := others i0
      have pick : ∃ i2 i3 : Fin 3, i0 ≠ i2 ∧ i0 ≠ i3 ∧ i2 ≠ i3 ∧ A i2 ≤ A i3 := by
        rcases le_total (A j) (A l) with q | q
        · exact ⟨j, l, tj, tl, jl, q⟩
        · exact ⟨l, j, tl, tj, jl.symm, q⟩
      obtain ⟨i2, i3, i12, i13, i23, o2⟩ := pick
      have neg : A i0 ≤ 0 := by linarith
      by_cases slack : 0 < FF - A i0 - 2 * A i2
      swap
      · exact (onW i0 i2 i3 i12 i13 i23 neg o2 slack).elim
      obtain ⟨eta, eta0, eta1⟩ := exists_between (show (0:ℝ) <
          min (Ex v h {h, a, c} - k0) ((FF - A i0) / 4) from
        lt_min (by linarith) (by linarith))
      have b1 := eta1.trans_le (min_le_left _ _)
      have b2 := eta1.trans_le (min_le_right _ _)
      obtain ⟨t, t0, t1⟩ := exists_between (show (0:ℝ) <
          min (eta / 2) (FF - A i0 - 2 * A i2) from lt_min (by linarith) slack)
      have c1 := t1.trans_le (min_le_left _ _)
      have c2 := t1.trans_le (min_le_right _ _)
      exact gen i0 i2 i3 i12 i13 i23 eta ((FF - A i0 - 2 * eta - t) / 2) eta0 b1 (by linarith)
        (by linarith) (by linarith) (by linarith) (Or.inr (by linarith)) (fun C' => (C C').elim)
  · -- `F_0 > 0`, [J.7]
    have Fp : 0 < FF := not_le.1 low
    obtain ⟨i1, i2, i3, i12, i13, i23, o1, o2⟩ := order A
    have A1F : A i1 < FF := by
      have : A i1 ≤ A i0 := by
        rcases three i1 i2 i3 i0 i12 i13 i23 with q | q | q <;> rw [q]
        exacts [o1, o1.trans o2]
      linarith
    have Asum' : A i1 + A i2 + A i3 = FF - r := by
      rw [← sum_three (f := A) i12 i13 i23]; exact Asum
    by_cases pos : 0 ≤ A i1 ∧ A i2 < FF / 2
    · obtain ⟨pos, a2⟩ := pos
      obtain ⟨eta, eta0, eta1⟩ := exists_between (show (0:ℝ) <
          min (Ex v h {h, a, c} - k0) (min (FF - 2 * A i2) (FF / 3)) from
        lt_min (by linarith) (lt_min (by linarith) (by linarith)))
      have b1 := eta1.trans_le (min_le_left _ _)
      have b2 := eta1.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have b3 := eta1.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      obtain ⟨s, hs⟩ : ∃ s : Fin 3 → ℝ, s = fun t => if t = i3 then 0 else (FF - 3 * eta) / 2 :=
        ⟨_, rfl⟩
      have s3' : s i3 = 0 := by simp [hs]
      have s1' : s i1 = (FF - 3 * eta) / 2 := by simp [hs, i13]
      have s2' : s i2 = (FF - 3 * eta) / 2 := by simp [hs, i23]
      refine finish i1 i2 i3 i12 i13 i23 eta s eta0 b1 ⟨i3, (FF - 3 * eta) / 2,
        fun t q => by simp [hs, q], by linarith, by rw [s3']⟩ ?_ (by rw [s1']; linarith)
        (by rw [s2']; linarith) (by rw [s3']) (fun i _ => ?_)
      · rw [sum_three (f := s) i12 i13 i23, s1', s2', s3']; linarith
      · rcases three i1 i2 i3 i i12 i13 i23 with q | q | q <;> rw [q]
        · rw [s1']; linarith
        · rw [s2']; linarith
        · rw [s3']; linarith
    have neg : A i1 ≤ 0 := by
      by_contra q
      exact pos ⟨(not_le.1 q).le, by linarith [not_le.1 q]⟩
    by_cases slack : 0 < FF - A i1 - 2 * A i2
    swap
    · exact (onW i1 i2 i3 i12 i13 i23 neg o2 slack).elim
    have neg' : A i1 < 0 := lt_of_le_of_ne neg fun q => pos ⟨q.ge, by linarith⟩
    -- the excess of the cut is bounded: `-a_1 < e_q <= 2/25`
    have A1 : -(2/25) ≤ A i1 := by
      have := sum_three (f := ex v h a b c) i12 i13 i23
      have := (couple i2 i3 i23).2
      have := sig0 i1
      rw [Ae]; linarith
    obtain ⟨eta, eta0, eta1⟩ := exists_between (show (0:ℝ) <
        min (Ex v h {h, a, c} - k0) (min ((FF - A i1 - 2 * A i2) / 4) (min (-A i1 / 4) (1/500)))
      from lt_min (by linarith) (lt_min (by linarith) (lt_min (by linarith) (by norm_num))))
    have b1 := eta1.trans_le (min_le_left _ _)
    have b2 := eta1.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have b3 := eta1.trans_le ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
    have b4 := eta1.trans_le ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
    obtain ⟨mu, hmu⟩ : ∃ w, w = max (FF / 2) (A i2) + eta / 2 := ⟨_, rfl⟩
    have h1 : FF / 2 ≤ max (FF / 2) (A i2) := le_max_left _ _
    have h2 : A i2 ≤ max (FF / 2) (A i2) := le_max_right _ _
    have key : 2 * max (FF / 2) (A i2) ≤ FF - A i1 - 4 * eta ∧
        2 * max (FF / 2) (A i2) ≤ FF - A i1 := by
      rcases max_cases (FF / 2) (A i2) with ⟨r1, -⟩ | ⟨r1, -⟩ <;> rw [r1] <;>
        constructor <;> linarith
    have low' : 2 * max (FF / 2) (A i2) ≤ FF - A i1 := key.2
    exact gen i1 i2 i3 i12 i13 i23 eta mu eta0 b1 (by linarith) (by linarith)
      (by linarith [key.1]) (by linarith) (Or.inr (by linarith)) (fun _ => by linarith)

/-- **An N or D partner serves its couple** ([J.6], [J.7] from its own side). -/
theorem nd_serve (H : Game v) {h a b c d : Fin 5} (T : ThreeBad v h a b c d)
    (z : Fin 5 → ℝ) (hz : z ∈ VNM.imputations v)
    (P2 : ∀ p q : Fin 5, p ≠ q → v {p, q} ≤ z p + z q) (lz : lv v h ≤ z h)
    (K : Set (Fin 5 → ℝ)) (s1 : W v h a b c d ∩ Cut v h ⊆ K) (zK : z ∉ K)
    {i j l : Fin 3} (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l) (C : CutP v h (P a b c i) d)
    (unsafe_ : 0 < Lc v h (P a b c i) (P a b c j) (P a b c l) d - z h -
      (z h + z (P a b c i) - v {h, P a b c i}))
    (more : v {P a b c i, d} - z (P a b c i) ≤ v {h, d} - z h) :
    ∃ x ∈ K, VNM.Dominates v x z := by
  obtain ⟨hp, pd, inj, hd⟩ := partners T.nodup
  have nod : [h, P a b c i, P a b c j, P a b c l, d].Nodup := by
    simp [hp i, hp j, hp l, hd, pd, inj.ne ij, inj.ne il, inj.ne jl]
  by_cases low : EE v h a b c ≤ 3 * (z h - lv v h)
  · exact joint_case_ge H nod z hz P2 lz unsafe_ more K
      (fun x t xz => s1 (tbW H T ij il jl t (Or.inr (by linarith)))) zK
  refine nd_unsafe H T z hz P2 lz K s1 zK i j l ij il jl ?_
    (fun _ _ lt => absurd more (not_le.2 lt))
  · have F := facts H T
    have sv3 : v {h, P a b c i} + v {h, P a b c j} + v {h, P a b c l} =
        v {h, a} + v {h, b} + v {h, c} :=
      (sum_three (f := fun i => v {h, P a b c i}) ij il jl).symm.trans
        (show v {h, P a b c 0} + v {h, P a b c 1} + v {h, P a b c 2} =
          v {h, a} + v {h, b} + v {h, c} from rfl)
    have nd : [h, P a b c i, P a b c j].Nodup := by simp [hp i, hp j, inj.ne ij]
    have nd' : [h, P a b c i, P a b c l].Nodup := by simp [hp i, hp l, inj.ne il]
    have Tj := ex_tri (v := v) (h := h) (a := a) (b := b) (c := c) (i := l) (j := i) (k := j)
      il.symm jl.symm ij
    have Tl := ex_tri (v := v) (h := h) (a := a) (b := b) (c := c) (i := j) (j := i) (k := l)
      ij.symm jl il
    unfold Ex at Tj Tl
    rw [X_triple _ _ _ nd] at Tj
    rw [X_triple _ _ _ nd'] at Tl
    have f3 := F.f3
    have dD := F.dD
    have g2 := F.g2
    have dd : De v h a b = Ex v h {h, a, b} := rfl
    unfold Lc at unsafe_
    rw [dd]
    linarith

/-- **A cut N or D player.**  `K` holds the cut piece `W`, the `Z` points, and serves `h` below its
level; of the partner of each joint couple it holds the `al = 0` two-bad points and it serves the
couple when the partner is the more unsafe one. -/
theorem nd_cut (H : Game v) {h a b c d : Fin 5} (T : ThreeBad v h a b c d)
    (K : Set (Fin 5 → ℝ)) (s1 : W v h a b c d ∩ Cut v h ⊆ K) (sZ : Zs v h ⊆ K)
    (hL : ∀ z ∈ VNM.imputations v, z ∉ K → ¬ Lev v h (z h) →
      ∃ x ∈ K ∪ VNM.core v, VNM.Dominates v x z)
    (pa : ∀ i j l : Fin 3, i ≠ j → i ≠ l → j ≠ l → CutP v h (P a b c i) d →
      PaP v h (P a b c i) (P a b c j) (P a b c l) d K)
    (srv : ∀ i j l : Fin 3, i ≠ j → i ≠ l → j ≠ l → CutP v h (P a b c i) d →
      ∀ z ∈ VNM.imputations v, (∀ p q : Fin 5, p ≠ q → v {p, q} ≤ z p + z q) →
        lv v (P a b c i) ≤ z (P a b c i) →
        0 < Lc v h (P a b c i) (P a b c j) (P a b c l) d - z h -
          (z h + z (P a b c i) - v {h, P a b c i}) →
        v {h, d} - z h < v {P a b c i, d} - z (P a b c i) → z ∉ K →
        ∃ x ∈ K, VNM.Dominates v x z) :
    PropsT v h K (fun j t => Thr v h j t ∨
      (j = d ∧ Arm v h t ∧ lv v h + EE v h a b c / 3 ≤ t)) := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have F := facts H T
  obtain ⟨hp, pd, inj, -⟩ := partners n
  have e2 := T.le1
  have e3 := T.le2
  have e30 := T.bbc
  have E : EE v h a b c = Ex v h {h, a, c} + Ex v h {h, b, c} - Ex v h {h, a, b} := rfl
  have dd : De v h a b = Ex v h {h, a, b} := rfl
  have x0 : ex v h a b c 0 = Ex v h {h, b, c} := rfl
  have x1 : ex v h a b c 1 = Ex v h {h, a, c} := rfl
  have x2 : ex v h a b c 2 = Ex v h {h, a, b} := rfl
  have dn : d ∉ ({a, b, c} : Finset (Fin 5)) := by
    simp [Ne.symm ad, Ne.symm bd, Ne.symm cd]
  have viaZ : ∀ (z : Fin 5 → ℝ) (p : Fin 5), h ≠ p → (∃ x ∈ Zp v h p, VNM.Dominates v x z) →
      ∃ x ∈ K ∪ VNM.core v, VNM.Dominates v x z := fun z p hp' ⟨x, m, dm⟩ =>
    ⟨x, Or.inl (sZ (mem_Zs hp' m)), dm⟩
  have sub : ∀ z : Fin 5 → ℝ, (∃ x ∈ K, VNM.Dominates v x z) →
      ∃ x ∈ K ∪ VNM.core v, VNM.Dominates v x z := fun z ⟨x, m, dm⟩ => ⟨x, Or.inl m, dm⟩
  refine ⟨fun z hz zK _ nl => hL z hz zK nl, fun j jh z hz zK _ zj lz lj nt => ?_,
    fun S Sc hS z hz zK _ P2 lz lt ns => ?_, fun t ht z hz zK zc lz P2 P3 lt c => ?_⟩
  · -- (B1)
    have z0 : ∀ i, 0 ≤ z i := fun i => by have := hz.2 i; rwa [H.single] at this
    have L := lv_le h _ lz
    have nt1 : ¬ Thr v h j (z h) := fun a' => nt (Or.inl a')
    have getp : ¬ Arm v h (z h) → ∃ p, p ≠ h ∧ z h < v {h, p} - (1 - v (Finset.univ.erase p)) := by
      intro na
      by_contra q
      exact na fun u hu => not_lt.1 fun r => q ⟨u, hu, r⟩
    by_cases jd : j = d
    · rw [jd] at zj jh
      by_cases low : z h < lv v h + EE v h a b c / 3
      · obtain ⟨k, k1, k2⟩ := exists_between
          (lt_min (show z h - lv v h < EE v h a b c / 3 by linarith)
            (show z h - lv v h < v {h, d} - z d - lv v h by linarith))
        have a1 := k2.trans_le (min_le_left _ _)
        have a2 := k2.trans_le (min_le_right _ _)
        have kk : 0 ≤ k := by linarith
        obtain ⟨s, hs⟩ : ∃ s : Fin 3 → ℝ, s = fun t => if t = 0 then 0
            else (EE v h a b c - 3 * k) / 2 := ⟨_, rfl⟩
        have s0 : s 0 = 0 := by simp [hs]
        have s1' : s 1 = (EE v h a b c - 3 * k) / 2 := by simp [hs]
        have s2' : s 2 = (EE v h a b c - 3 * k) / 2 := by simp [hs]
        have sn : ∀ t, 0 ≤ s t := by
          intro t
          have : s t = 0 ∨ s t = (EE v h a b c - 3 * k) / 2 := by
            by_cases q : t = 0 <;> simp [hs, q]
          rcases this with r | r <;> rw [r]
          linarith
        have rho : ∀ t, 0 ≤ De v h a b - ex v h a b c t + 2 * k + s t := by
          intro t
          have : ex v h a b c t ≤ De v h a b := by
            fin_cases t
            exacts [e3.trans e2, e2, le_rfl]
          linarith [sn t]
        obtain ⟨x, mx, xh, xd, -⟩ := mkc H T k s kk (by linarith)
          ⟨0, (EE v h a b c - 3 * k) / 2, fun i q => by simp [hs, q], by linarith,
            by rw [s0]⟩ (by rw [s0, s1', s2']; ring) rho
          (fun i _ => by linarith [sn i])
        exact ⟨x, Or.inl (s1 mx), dom_pair hd (by rw [xh, xd]; linarith) (by rw [xh]; linarith)
          (by rw [xd]; linarith)⟩
      have low' := not_lt.1 low
      obtain ⟨p, ph, pup⟩ := getp fun A => nt (Or.inr ⟨jd, A, low'⟩)
      by_cases pdd : p = d
      · rw [pdd] at pup
        exact viaZ z d hd (zd3 H T z L low' pup zj)
      have rest : ∀ h p j : Fin 5, p ≠ h → j ≠ h → j ≠ p → ∃ r s : Fin 5,
          [h, p, j, r, s].Nodup := by decide +kernel
      obtain ⟨r, s, m⟩ := rest h p d ph jh (Ne.symm pdd)
      have m0 := m
      simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
        not_false_eq_true, and_true] at m0
      obtain ⟨⟨-, -, hr, -⟩, ⟨-, -, -⟩, ⟨dr, -⟩, -⟩ := m0
      refine viaZ z p (Ne.symm ph) (zp_q H m z L pup zj fun bU _ => ?_)
      exact absurd (badin T (x := d) (y := r) (by simp [hd, hr, dr]) bU).1 dn
    -- `j` is one of the partners of the bad triples
    have jm : j = a ∨ j = b ∨ j = c ∨ j = d := by
      have m : j ∈ ({h, a, b, c, d} : Finset (Fin 5)) := univ5 n ▸ Finset.mem_univ j
      simp only [Finset.mem_insert, Finset.mem_singleton] at m
      exact m.resolve_left jh
    have jabc : j ∈ ({a, b, c} : Finset (Fin 5)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases jm with r | r | r | r
      exacts [Or.inl r, Or.inr (Or.inl r), Or.inr (Or.inr r), absurd r jd]
    obtain ⟨i, ji⟩ := idx jabc
    have others : ∀ t : Fin 3, ∃ j l : Fin 3, t ≠ j ∧ t ≠ l ∧ j ≠ l := by decide
    obtain ⟨j1, j2, i1, i2, i12⟩ := others i
    have nod : [h, P a b c i, P a b c j1, P a b c j2, d].Nodup := by
      simp [hp i, hp j1, hp j2, hd, pd, inj.ne i1, inj.ne i2, inj.ne i12]
    obtain ⟨cv, hcv⟩ : ∃ w, w = ex v h a b c j1 + ex v h a b c j2 - De v h a b := ⟨_, rfl⟩
    have nd : [h, P a b c i, P a b c j1].Nodup := by simp [hp i, hp j1, inj.ne i1]
    have nd' : [h, P a b c i, P a b c j2].Nodup := by simp [hp i, hp j2, inj.ne i2]
    have Tj := ex_tri (v := v) (h := h) (a := a) (b := b) (c := c) (i := j2) (j := i) (k := j1)
      i2.symm i12.symm i1
    have Tl := ex_tri (v := v) (h := h) (a := a) (b := b) (c := c) (i := j1) (j := i) (k := j2)
      i1.symm i12 i2
    have Le : Lc v h (P a b c i) (P a b c j1) (P a b c j2) d = lv v h + cv := by
      have Tj' := Tj
      have Tl' := Tl
      unfold Ex at Tj' Tl'
      rw [X_triple _ _ _ nd] at Tj'
      rw [X_triple _ _ _ nd'] at Tl'
      have sv3 : v {h, P a b c i} + v {h, P a b c j1} + v {h, P a b c j2} =
          v {h, a} + v {h, b} + v {h, c} :=
        (sum_three (f := fun i => v {h, P a b c i}) i1 i2 i12).symm.trans
          (show v {h, P a b c 0} + v {h, P a b c 1} + v {h, P a b c 2} =
            v {h, a} + v {h, b} + v {h, c} from rfl)
      have f3 := F.f3
      have dD := F.dD
      have g2 := F.g2
      unfold Lc
      rw [hcv, dd]
      linarith
    have cle : cv ≤ Ex v h {h, a, c} := by
      have : ∀ j l : Fin 3, j ≠ l →
          ex v h a b c j + ex v h a b c l - De v h a b ≤ Ex v h {h, a, c} := by
        intro j l q
        fin_cases j <;> fin_cases l <;> simp at q <;>
          simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, x0, x1, x2, dd] <;>
          linarith
      rw [hcv]; exact this j1 j2 i12
    rw [ji] at zj lj jh
    by_cases zc : z h < lv v h + cv
    · by_cases C : CutP v h (P a b c i) d
      · refine sub z (pair_pts H nod (nd_J T i1 i2 i12 C) z L (lv_le _ _ lj)
          (by rw [Le]; exact zc) zj K (fun y ly yL yw _ => ?_) (pa i j1 j2 i1 i2 i12 C))
        obtain ⟨x, t, e1, e2⟩ := tb_pt H nod y ly yL yw
        exact ⟨x, s1 (tbW H T i1 i2 i12 t (Or.inl (by rw [e1, e2]; ring))), e1, e2⟩
      -- the point of [21] with `rho_i = 0`; the third `s` is at an uncut partner
      obtain ⟨k, k1, k2⟩ := exists_between
        (lt_min (show z h - lv v h < cv by linarith)
          (show z h - lv v h < v {h, P a b c i} - z (P a b c i) - lv v h by linarith))
      have a1 := k2.trans_le (min_le_left _ _)
      have a2 := k2.trans_le (min_le_right _ _)
      have kk : 0 ≤ k := by linarith
      have exD : ∀ t, ex v h a b c t ≤ De v h a b := by
        intro t; fin_cases t
        exacts [e3.trans e2, e2, le_rfl]
      obtain ⟨s, hs⟩ : ∃ s : Fin 3 → ℝ, s = fun t => if t = i then
          ex v h a b c i - De v h a b - 2 * k else
          (EE v h a b c - 3 * k - (ex v h a b c i - De v h a b - 2 * k)) / 2 := ⟨_, rfl⟩
      have si : s i = ex v h a b c i - De v h a b - 2 * k := by simp [hs]
      have so : ∀ t, t ≠ i → s t =
          (EE v h a b c - 3 * k - (ex v h a b c i - De v h a b - 2 * k)) / 2 := fun t q => by
        simp [hs, q]
      have tot : s 0 + s 1 + s 2 = EE v h a b c - 3 * k := by
        rw [sum_three (f := s) i1 i2 i12, si, so j1 i1.symm, so j2 i2.symm]; ring
      have half : 0 ≤ (EE v h a b c - 3 * k - (ex v h a b c i - De v h a b - 2 * k)) / 2 := by
        have es := ex_sum v h a b c
        have s3 := sum_three (f := ex v h a b c) i1 i2 i12
        linarith
      have neg : s i ≤ 0 := by rw [si]; have := exD i; linarith
      have rho : ∀ t, 0 ≤ De v h a b - ex v h a b c t + 2 * k + s t := by
        intro t
        by_cases q : t = i
        · rw [q, si]; linarith
        · rw [so t q]; have := exD t; linarith
      obtain ⟨x, mx, xh, -, xp⟩ := mkc H T k s kk (by linarith) ⟨i, _, so, half, neg⟩ tot rho
        (fun t C' => by
          have q : t ≠ i := fun e => C (e ▸ C')
          rw [so t q]; linarith)
      have xi : x (P a b c i) = v {h, P a b c i} - (lv v h + k) := by rw [xp i, si]; ring
      exact ⟨x, Or.inl (s1 mx), dom_pair (hp i) (by rw [xh, xi]; linarith) (by rw [xh]; linarith)
        (by rw [xi]; linarith)⟩
    -- above the couple value the couple rows hold, so H1 fails
    have zc' := not_lt.1 zc
    have i3 : ∀ t : Fin 3, t = 0 ∨ t = 1 ∨ t = 2 := by decide
    have cpl : Cpl v h j (z h) := by
      have val : ∀ t : Fin 3, i = t → ∀ j1' j2' : Fin 3, t ≠ j1' → t ≠ j2' → j1' ≠ j2' →
          cv = ex v h a b c j1' + ex v h a b c j2' - De v h a b := by
        intro t it j1' j2' q1 q2 q12
        have := sum_three (f := ex v h a b c) q1 q2 q12
        have := sum_three (f := ex v h a b c) i1 i2 i12
        rw [hcv]
        rw [it] at this
        linarith
      refine thr_cpl H T (z h) j lz (fun q => ?_) (fun q => ?_) (fun q => ?_) jm
      · have it : i = 0 := inj (a₁ := i) (a₂ := 0)
          (ji.symm.trans (q.resolve_right jd))
        have := val 0 it 1 2 (by decide) (by decide) (by decide)
        rw [x1, x2, dd] at this; linarith
      · have it : i = 1 := inj (a₁ := i) (a₂ := 1) (ji.symm.trans q)
        have := val 1 it 0 2 (by decide) (by decide) (by decide)
        rw [x0, x2, dd] at this; linarith
      · have it : i = 2 := inj (a₁ := i) (a₂ := 2) (ji.symm.trans q)
        have := val 2 it 0 1 (by decide) (by decide) (by decide)
        rw [x0, x1, dd] at this; rw [E]; linarith
    obtain ⟨p, ph, pup⟩ := getp fun A => nt1 ⟨lz, A, cpl⟩
    rw [ji] at jabc
    by_cases jp : P a b c i = p
    · rw [← jp] at pup
      have rest : ∀ h p : Fin 5, p ≠ h → ∃ q r s : Fin 5, [h, p, q, r, s].Nodup := by
        decide +kernel
      obtain ⟨q, r, s, m⟩ := rest h (P a b c i) (Ne.symm (hp i))
      have m0 := m
      simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
        not_false_eq_true, and_true] at m0
      obtain ⟨⟨-, hq, hr, hs⟩, ⟨pq, pr, ps⟩, ⟨qr, qs⟩, rs⟩ := m0
      refine viaZ z _ (hp i) (zp_p H m z L pup zj fun U U' u u' ne bU bU' => ?_)
      have form : ∀ U : Finset (Fin 5), U = {h, q, r} ∨ U = {h, q, s} ∨ U = {h, r, s} →
          U ∈ tri h ∧ P a b c i ∉ U := by
        rintro U (r' | r' | r') <;> rw [r']
        · exact ⟨tri_mem h q r (by simp [hq, hr, qr]), by simp [Ne.symm (hp i), pq, pr]⟩
        · exact ⟨tri_mem h q s (by simp [hq, hs, qs]), by simp [Ne.symm (hp i), pq, ps]⟩
        · exact ⟨tri_mem h r s (by simp [hr, hs, rs]), by simp [Ne.symm (hp i), pr, ps]⟩
      obtain ⟨t1, o1⟩ := form U u
      obtain ⟨t2, o2⟩ := form U' u'
      exfalso
      apply ne
      simp only [Finset.mem_insert, Finset.mem_singleton] at jabc
      rcases T.only U t1 bU with r1 | r1 | r1 <;> rcases T.only U' t2 bU' with r2 | r2 | r2 <;>
        rw [r1] at o1 ⊢ <;> rw [r2] at o2 ⊢ <;>
        rcases jabc with q' | q' | q' <;> rw [q'] at o1 o2 <;> simp at o1 o2
    · have rest : ∀ h p j : Fin 5, p ≠ h → j ≠ h → j ≠ p → ∃ r s : Fin 5,
          [h, p, j, r, s].Nodup := by decide +kernel
      obtain ⟨r, s, m⟩ := rest h p (P a b c i) ph jh jp
      have m0 := m
      simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
        not_false_eq_true, and_true] at m0
      obtain ⟨⟨-, -, hr, hs⟩, ⟨-, -, -⟩, ⟨jr, js⟩, rs⟩ := m0
      refine viaZ z p (Ne.symm ph) (zp_q H m z L pup zj fun bU bU' => ?_)
      have key : ∀ w : Fin 5, h ≠ w → P a b c i ≠ w → 0 < Ex v h {h, P a b c i, w} →
          (w = P a b c j1 ∧ Ex v h {h, P a b c i, w} = ex v h a b c j2) ∨
          (w = P a b c j2 ∧ Ex v h {h, P a b c i, w} = ex v h a b c j1) := by
        intro w hw iw bw
        obtain ⟨t, tw⟩ := idx (badin T (x := P a b c i) (y := w) (by simp [hp i, hw, iw]) bw).2
        have ti : t ≠ i := fun e => iw (by rw [tw, e])
        have k : ∀ i j1 j2 t : Fin 3, i ≠ j1 → i ≠ j2 → j1 ≠ j2 → t ≠ i → t = j1 ∨ t = j2 := by
          decide
        rcases k i j1 j2 t i1 i2 i12 ti with r' | r'
        · exact Or.inl ⟨by rw [tw, r'], by rw [tw, r']; exact Tj⟩
        · exact Or.inr ⟨by rw [tw, r'], by rw [tw, r']; exact Tl⟩
      have dD := F.dD
      rcases key r hr jr bU with ⟨w1, v1⟩ | ⟨w1, v1⟩ <;>
        rcases key s hs js bU' with ⟨w2, v2⟩ | ⟨w2, v2⟩
      · exact absurd (w1.trans w2.symm) rs
      · rw [v1, v2]; rw [dd] at hcv; linarith
      · rw [v1, v2]; rw [dd] at hcv; linarith
      · exact absurd (w1.trans w2.symm) rs
  · -- (B2)
    have z0 : ∀ i, 0 ≤ z i := fun i => by have := hz.2 i; rwa [H.single] at this
    have L := lv_le h _ (lz h)
    by_cases cr : CRows v h S z
    · obtain ⟨p, ph, pS, pup⟩ : ∃ p, p ≠ h ∧ p ∉ S ∧
          z h < v {h, p} - (1 - v (Finset.univ.erase p)) := by
        by_contra q
        exact ns (safe_at z (lz h) S Sc hS
          (fun a aS ah => not_lt.1 fun r => q ⟨a, ah, aS, r⟩) cr.1 cr.2.1 cr.2.2)
      have e2 : (S.erase h).card = 2 := by rw [Finset.card_erase_of_mem hS, Sc]
      obtain ⟨q, r, qr, eS⟩ := Finset.card_eq_two.1 e2
      have Se : S = {h, q, r} := by rw [← eS, Finset.insert_erase hS]
      have hq : h ≠ q := (Finset.ne_of_mem_erase (show q ∈ S.erase h by rw [eS]; simp)).symm
      have hr : h ≠ r := (Finset.ne_of_mem_erase (show r ∈ S.erase h by rw [eS]; simp)).symm
      rw [Se] at pS lt cr
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at pS
      have rest : ∀ h p q r : Fin 5, p ≠ h → p ≠ q → p ≠ r → h ≠ q → h ≠ r → q ≠ r →
          ∃ s : Fin 5, [h, p, q, r, s].Nodup := by decide +kernel
      obtain ⟨s, m⟩ := rest h p q r ph pS.2.1 pS.2.2 hq hr qr
      rw [sum3 z h q r (by simp [hq, hr, qr])] at lt
      exact viaZ z p (Ne.symm ph) (zp_S H m z L pup lt cr (P2 h q hq) (P2 h r hr))
    have ns := cr
    have P0 : P a b c 0 = a := rfl
    have P1 : P a b c 1 = b := rfl
    have P2' : P a b c 2 = c := rfl
    have z0 : ∀ i, 0 ≤ z i := fun i => by have := hz.2 i; rwa [H.single] at this
    have zs : z h + z (P a b c 0) + z (P a b c 1) + z (P a b c 2) + z d = 1 := by
      rw [← sum_partners n z, hz.1, H.univ]
    have L := lv_le h _ (lz h)
    obtain ⟨k0, hk0⟩ : ∃ w, w = z h - lv v h := ⟨_, rfl⟩
    have k00 : 0 ≤ k0 := by linarith
    obtain ⟨sig, hsig⟩ : ∃ w : Fin 3 → ℝ, w = fun i => z h + z (P a b c i) - v {h, P a b c i} :=
      ⟨_, rfl⟩
    have sige : ∀ i, sig i = z h + z (P a b c i) - v {h, P a b c i} := fun i => by rw [hsig]
    have sig0 : ∀ i, 0 ≤ sig i := fun i => by rw [sige]; linarith [P2 h _ (hp i)]
    obtain ⟨r, hr⟩ : ∃ w, w = z h + z d - v {h, d} := ⟨_, rfl⟩
    have r0 : 0 ≤ r := by rw [hr]; linarith [P2 h d hd]
    have total : sig 0 + sig 1 + sig 2 + r = De v h a b + 3 * k0 := by
      have f3 := F.f3
      have dD := F.dD
      rw [sige, sige, sige, dd, P0, P1, P2'] at *
      linarith
    -- the couple through which `h` is unsafe
    have uns : ∃ i j l : Fin 3, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧
        k0 + sig i < ex v h a b c j + ex v h a b c l - De v h a b := by
      by_contra cn
      apply ns
      have tm : ∀ x y : Fin 5, [h, x, y].Nodup → ({h, x, y} : Finset (Fin 5)) ∈ tri h :=
        fun x y => tri_mem h x y
      have bmax : ∀ U ∈ tri h, Ex v h U ≤ 3 * (lv v h - fv v h) := by
        intro U hU
        have d0 : fv v h ≤ lv v h := le_max_left _ _
        by_cases q : 0 < Ex v h U
        · rcases T.only U hU q with r' | r' | r' <;> rw [r']
          · exact F.dD.le
          · exact e2.trans F.dD.le
          · exact (e3.trans e2).trans F.dD.le
        · linarith [not_lt.1 q]
      have good : ∀ U ∈ tri h, ∀ U' ∈ tri h, ¬ (0 < Ex v h U ∧ 0 < Ex v h U') →
          Ex v h U + Ex v h U' ≤ 3 * (lv v h - fv v h) := by
        intro U hU U' hU' nb
        by_cases q : 0 < Ex v h U
        · have : Ex v h U' ≤ 0 := not_lt.1 fun q' => nb ⟨q, q'⟩
          linarith [bmax U hU]
        · linarith [bmax U' hU', not_lt.1 q]
      -- a bad triple of `h` has two of `a`, `b`, `c` as partners
      have inK : ∀ x y : Fin 5, [h, x, y].Nodup → 0 < Ex v h {h, x, y} →
          (∃ i, x = P a b c i) ∧ (∃ i, y = P a b c i) := by
        intro x y nd q
        have nd0 := nd
        simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
          not_false_eq_true, and_true] at nd0
        obtain ⟨⟨hx, hy⟩, xy⟩ := nd0
        have key : ∀ w : Fin 5, w ∈ ({h, x, y} : Finset (Fin 5)) → h ≠ w →
            ({h, x, y} : Finset (Fin 5)) = {h, a, b} ∨ ({h, x, y} : Finset (Fin 5)) = {h, a, c} ∨
              ({h, x, y} : Finset (Fin 5)) = {h, b, c} → ∃ i, w = P a b c i := by
          intro w mw hw q'
          have : w = a ∨ w = b ∨ w = c := by
            rcases q' with q' | q' | q' <;> rw [q'] at mw <;>
              simp only [Finset.mem_insert, Finset.mem_singleton, Ne.symm hw, false_or] at mw
            · exact mw.elim Or.inl (fun e => Or.inr (Or.inl e))
            · exact mw.elim Or.inl (fun e => Or.inr (Or.inr e))
            · exact Or.inr mw
          rcases this with e | e | e
          exacts [⟨0, e⟩, ⟨1, e⟩, ⟨2, e⟩]
        have o := T.only _ (tm x y nd) q
        exact ⟨key x (by simp) hx o, key y (by simp) hy o⟩
      have d0 : fv v h ≤ lv v h := le_max_left _ _
      refine ⟨fun j k x o nn Se => ?_, fun j k x o nn Se => ?_,
        fun j k x o nn Se => ?_⟩
      all_goals
        have nn0 := nn
        simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
          not_false_eq_true, and_true] at nn0
        obtain ⟨⟨hj, hk, hx, ho⟩, ⟨jk, jx, jo⟩, ⟨kx, ko⟩, xo⟩ := nn0
      -- disjoint partner pairs are never both bad
      · have m1 := tm j k (by simp [hj, hk, jk])
        have m2 := tm x o (by simp [hx, ho, xo])
        have := good _ m1 _ m2 fun ⟨q, q'⟩ => by
          obtain ⟨⟨i1, r1⟩, ⟨i2, r2⟩⟩ := inK j k (by simp [hj, hk, jk]) q
          obtain ⟨⟨i3, r3⟩, ⟨i4, r4⟩⟩ := inK x o (by simp [hx, ho, xo]) q'
          have : ∀ i1 i2 i3 i4 : Fin 3, i1 ≠ i2 → i1 ≠ i3 → i1 ≠ i4 → i2 ≠ i3 → i2 ≠ i4 →
              i3 ≠ i4 → False := fun _ _ _ _ _ _ _ _ _ _ => by omega
          exact this i1 i2 i3 i4 (fun e => jk (by rw [r1, r2, e]))
            (fun e => jx (by rw [r1, r3, e])) (fun e => jo (by rw [r1, r4, e]))
            (fun e => kx (by rw [r2, r3, e])) (fun e => ko (by rw [r2, r4, e]))
            (fun e => xo (by rw [r3, r4, e]))
        linarith
      · have m1 := tm j k (by simp [hj, hk, jk])
        have m2 := tm j o (by simp [hj, ho, jo])
        have Pj := P2 h j hj
        by_cases q : 0 < Ex v h {h, j, k} ∧ 0 < Ex v h {h, j, o}
        swap
        · have := good _ m1 _ m2 q
          linarith
        obtain ⟨⟨i, ri⟩, ⟨i2, r2⟩⟩ := inK j k (by simp [hj, hk, jk]) q.1
        obtain ⟨-, ⟨i3, r3⟩⟩ := inK j o (by simp [hj, ho, jo]) q.2
        have ii2 : i ≠ i2 := fun e => jk (by rw [ri, r2, e])
        have ii3 : i ≠ i3 := fun e => jo (by rw [ri, r3, e])
        have i23 : i2 ≠ i3 := fun e => ko (by rw [r2, r3, e])
        have q1 : Ex v h {h, j, k} = ex v h a b c i3 := by
          rw [ri, r2]; exact ex_tri ii3.symm i23.symm ii2
        have q2 : Ex v h {h, j, o} = ex v h a b c i2 := by
          rw [ri, r3]; exact ex_tri ii2.symm i23 ii3
        have big : ex v h a b c i3 + ex v h a b c i2 - De v h a b ≤ k0 + sig i :=
          not_lt.1 fun c' => cn ⟨i, i3, i2, ii3, ii2, i23.symm, c'⟩
        have dD := F.dD
        rw [q1, q2]
        rw [sige, ← ri] at big
        rw [dd] at big
        linarith
      · have m1 := tm j x (by simp [hj, hx, jx])
        have m2 := tm k o (by simp [hk, ho, ko])
        have := good _ m1 _ m2 fun ⟨q, q'⟩ => by
          obtain ⟨⟨i1, r1⟩, ⟨i2, r2⟩⟩ := inK j x (by simp [hj, hx, jx]) q
          obtain ⟨⟨i3, r3⟩, ⟨i4, r4⟩⟩ := inK k o (by simp [hk, ho, ko]) q'
          have : ∀ i1 i2 i3 i4 : Fin 3, i1 ≠ i2 → i1 ≠ i3 → i1 ≠ i4 → i2 ≠ i3 → i2 ≠ i4 →
              i3 ≠ i4 → False := fun _ _ _ _ _ _ _ _ _ _ => by omega
          exact this i1 i2 i3 i4 (fun e => jx (by rw [r1, r2, e]))
            (fun e => jk (by rw [r1, r3, e])) (fun e => jo (by rw [r1, r4, e]))
            (fun e => kx (by rw [r3, r2, e])) (fun e => xo (by rw [r2, r4, e]))
            (fun e => ko (by rw [r3, r4, e]))
        linarith
    have e : z h - lv v h = k0 := by linarith
    obtain ⟨i0, j0, l0, i0j, i0l, j0l, lt0⟩ := uns
    rw [sige, ← e] at lt0
    exact sub z (nd_unsafe H T z hz P2 L K s1 zK i0 j0 l0 i0j i0l j0l lt0
      (fun C u m => srv i0 j0 l0 i0j i0l j0l C z hz P2 (lv_le _ _ (lz _)) u m zK))
  · -- (B3)
    have L := lv_le h _ (lz h)
    have rest : ∀ h p : Fin 5, h ≠ p → ∃ q r s : Fin 5, [h, p, q, r, s].Nodup := by decide +kernel
    obtain ⟨q, r, s, m⟩ := rest h t ht
    rw [Finset.pair_comm] at c
    exact viaZ z t ht (zp_B3 H m z hz (fun q' => zK (sZ (mem_Zs ht q'))) L c P2 P3 lt)

/-- **A cut player of type D inside the assembly**; the demands on the partners are `pa`, `srv`. -/
theorem nd_cut_D (H : Game v) {h a b c d : Fin 5} (T : ThreeBad v h a b c d) (hE : 0 ≤ EE v h a b c)
    (Kc : Fin 5 → Set (Fin 5 → ℝ))
    (Ch : Kc h = ((W v h a b c d ∩ Cut v h) ∪ D3.Low v h a b c d) ∪ Zs v h)
    (pa : ∀ i j l : Fin 3, i ≠ j → i ≠ l → j ≠ l → CutP v h (P a b c i) d →
      PaP v h (P a b c i) (P a b c j) (P a b c l) d (VNM.core v ∪ ⋃ h, Kc h))
    (srv : ∀ i j l : Fin 3, i ≠ j → i ≠ l → j ≠ l → CutP v h (P a b c i) d →
      ∀ z ∈ VNM.imputations v, (∀ p q : Fin 5, p ≠ q → v {p, q} ≤ z p + z q) →
        lv v (P a b c i) ≤ z (P a b c i) →
        0 < Lc v h (P a b c i) (P a b c j) (P a b c l) d - z h -
          (z h + z (P a b c i) - v {h, P a b c i}) →
        v {h, d} - z h < v {P a b c i, d} - z (P a b c i) → z ∉ VNM.core v ∪ ⋃ h, Kc h →
        ∃ x ∈ VNM.core v ∪ ⋃ h, Kc h, VNM.Dominates v x z) :
    PropsT v h (VNM.core v ∪ ⋃ h, Kc h) (fun j t => Thr v h j t ∨
      (j = d ∧ Arm v h t ∧ lv v h + EE v h a b c / 3 ≤ t)) := by
  have kh : ∀ x ∈ Kc h, x ∈ VNM.core v ∪ ⋃ h, Kc h := fun x hx =>
    Or.inr (Set.mem_iUnion.2 ⟨h, hx⟩)
  have low : D3.Low v h a b c d ⊆ VNM.core v ∪ ⋃ h, Kc h := fun x hx =>
    kh x (by rw [Ch]; exact .inl (.inr hx))
  refine nd_cut H T _ (fun x hx => kh x (by rw [Ch]; exact .inl (.inl hx)))
    (fun x hx => kh x (by rw [Ch]; exact .inr hx)) (fun z hz zK nl => ?_) pa srv
  exact D3.lower_D H T hE _ low z hz (fun m => zK (low m)) nl

/-- **A cut player of type N inside the assembly**; the demands on the partners are `pa`, `srv`. -/
theorem nd_cut_N (H : Game v) {h a b c d : Fin 5} (T : ThreeBad v h a b c d) (hE : EE v h a b c < 0)
    (Kc : Fin 5 → Set (Fin 5 → ℝ))
    (Ch : Kc h = ((W v h a b c d ∩ Cut v h) ∪ N3.Low v h a b c d) ∪ Zs v h)
    (pa : ∀ i j l : Fin 3, i ≠ j → i ≠ l → j ≠ l → CutP v h (P a b c i) d →
      PaP v h (P a b c i) (P a b c j) (P a b c l) d (VNM.core v ∪ ⋃ h, Kc h))
    (srv : ∀ i j l : Fin 3, i ≠ j → i ≠ l → j ≠ l → CutP v h (P a b c i) d →
      ∀ z ∈ VNM.imputations v, (∀ p q : Fin 5, p ≠ q → v {p, q} ≤ z p + z q) →
        lv v (P a b c i) ≤ z (P a b c i) →
        0 < Lc v h (P a b c i) (P a b c j) (P a b c l) d - z h -
          (z h + z (P a b c i) - v {h, P a b c i}) →
        v {h, d} - z h < v {P a b c i, d} - z (P a b c i) → z ∉ VNM.core v ∪ ⋃ h, Kc h →
        ∃ x ∈ VNM.core v ∪ ⋃ h, Kc h, VNM.Dominates v x z) :
    PropsT v h (VNM.core v ∪ ⋃ h, Kc h) (fun j t => Thr v h j t ∨
      (j = d ∧ Arm v h t ∧ lv v h + EE v h a b c / 3 ≤ t)) := by
  have kh : ∀ x ∈ Kc h, x ∈ VNM.core v ∪ ⋃ h, Kc h := fun x hx =>
    Or.inr (Set.mem_iUnion.2 ⟨h, hx⟩)
  have low : N3.Low v h a b c d ⊆ VNM.core v ∪ ⋃ h, Kc h := fun x hx =>
    kh x (by rw [Ch]; exact .inl (.inr hx))
  refine nd_cut H T _ (fun x hx => kh x (by rw [Ch]; exact .inl (.inl hx)))
    (fun x hx => kh x (by rw [Ch]; exact .inr hx)) (fun z hz zK nl => ?_) pa srv
  exact N3.lower_N H T hE _ low z hz (fun m => zK (low m)) nl

#print axioms nd_cut_D
#print axioms nd_cut_N
#print axioms pnd
#print axioms zd3
#print axioms nd_unsafe
#print axioms nd_serve
#print axioms nd_cut

end W3

#print axioms pair_tb

end VNM.Tops
