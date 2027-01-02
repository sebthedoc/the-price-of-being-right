import CutB
import H5Joint

/-!
[J.5] and [J.6] for a two-bad player under the cut: all four properties, with no assumption on H1
and none on the type of the partner beyond its two-bad points lying in the set.
-/

set_option maxHeartbeats 4000000

namespace VNM.Tops

variable {v : Finset (Fin 5) → ℝ}

/-- The two-bad point with `al = 0` at height `y` ([J.3], [J.5]). -/
theorem tb_pt (H : Game v) {p q b c w : Fin 5} (n : [p, q, b, c, w].Nodup) (y : ℝ)
    (lp : lv v p ≤ y) (yL : y ≤ Lc v p q b c w) (yh : 2 * y ≤ v {p, q} + v {p, w} - v {q, w}) :
    ∃ x, TB v p q b c w x ∧ x p = y ∧ x q = v {p, q} - y := by
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨pq, pb, pc, pw⟩, ⟨qb, qc, qw⟩, ⟨bc, bw⟩, cw⟩ := n0
  have two : ∀ i j : Fin 5, i ≠ j → 7/25 ≤ v {i, j} ∧ v {i, j} ≤ 7/20 :=
    fun i j h => H.two _ (Finset.card_pair h)
  have three : ∀ i j k : Fin 5, i ≠ j → i ≠ k → j ≠ k → 9/20 ≤ v {i, j, k} ∧ v {i, j, k} ≤ 11/20 :=
    fun i j k a b c => H.three _ (Finset.card_eq_three.mpr ⟨i, j, k, a, b, c, rfl⟩)
  have y0 : 0 ≤ y := by
    have f : fv v p ≤ lv v p := le_max_left _ _
    have f3 := three_f (v := v) n
    have := (two p q pq).1
    have := (two p b pb).1
    have := (two p c pc).1
    have := (two p w pw).1
    linarith
  have t1 := three p q b pq pb qb
  have t2 := three p q c pq pc qc
  have d1 := two p w pw
  have d2 := two p q pq
  have d5 := two q w qw
  let X : Fin 5 → ℝ := fun i =>
    if i = p then y else if i = q then v {p, q} - y else if i = w then v {p, w} - y
    else if i = b then (1 - v {p, q} - (v {p, w} - y) + v {p, q, b} - v {p, q, c}) / 2
    else (1 - v {p, q} - (v {p, w} - y) - v {p, q, b} + v {p, q, c}) / 2
  have Xp : X p = y := by simp [X]
  have Xq : X q = v {p, q} - y := by simp [X, Ne.symm pq]
  have Xw : X w = v {p, w} - y := by simp [X, Ne.symm pw, Ne.symm qw]
  have Xb : X b = (1 - v {p, q} - (v {p, w} - y) + v {p, q, b} - v {p, q, c}) / 2 := by
    simp [X, Ne.symm pb, Ne.symm qb, bw]
  have Xc : X c = (1 - v {p, q} - (v {p, w} - y) - v {p, q, b} + v {p, q, c}) / 2 := by
    simp [X, Ne.symm pc, Ne.symm qc, cw, Ne.symm bc]
  have Xsum : X p + X q + X b + X c + X w = 1 := by
    rw [Xp, Xq, Xb, Xc, Xw]
    ring
  refine ⟨X, ⟨⟨?_, fun i => ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, Xp, Xq⟩
  · rw [H.univ]
    exact (sum5 X n).trans Xsum
  · rw [H.single]
    have key : ∀ p q b c w i : Fin 5, [p, q, b, c, w].Nodup →
        i = p ∨ i = q ∨ i = b ∨ i = c ∨ i = w := by decide +kernel
    rcases key p q b c w i n with r | r | r | r | r <;> rw [r]
    · rw [Xp]; exact y0
    · rw [Xq]; linarith
    · rw [Xb]; linarith
    · rw [Xc]; linarith
    · rw [Xw]; linarith
  · rw [Xp]; exact lp
  · rw [Xp, Xq]; linarith
  · rw [Xp, Xq]; linarith
  · rw [Xp, Xw]; ring
  · rw [Xq, Xw]; linarith
  · rw [Xb, Xc]; ring

/-- [J.5], the pair at the fifth player when H1 fails there: the point of `Z_d`.  Its other three
coordinates are those of level `l_h`; no condition on the couple `hab, hac` is needed. -/
theorem zd_dom (H : Game v) {h a b c d : Fin 5} (T : TwoBad v h a b c d) (z : Fin 5 → ℝ)
    (lo : lv v h ≤ z h) (up : z h < v {h, d} - (1 - v (Finset.univ.erase d)))
    (vio : z h + z d < v {h, d}) : ∃ x ∈ Zp v h d, VNM.Dominates v x z := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have N := nums H T
  have nab : [h, a, b].Nodup := by simp [ha, hb, ab]
  have nac : [h, a, c].Nodup := by simp [ha, hc, ac]
  have nbc : [h, b, c].Nodup := by simp [hb, hc, bc]
  obtain ⟨g2, f3, dD, DeT, DeU, e0, eD, s2b, gp, gq, gr, gs, g1, H3, pl, ql, rl, sl, pu, qu,
    ru, su, tl, tu, ul, uu⟩ := N
  have ebc : Ex v h {h, b, c} ≤ 0 := by
    refine not_lt.1 fun q => ?_
    rcases T.only _ (tri_mem h b c nbc) q with r | r
    · have : a ∈ ({h, b, c} : Finset (Fin 5)) := by rw [r]; simp
      simp [Ne.symm ha, ab, ac] at this
    · have : a ∈ ({h, b, c} : Finset (Fin 5)) := by rw [r]; simp
      simp [Ne.symm ha, ab, ac] at this
  have eac : Ex v h {h, a, c} ≤ Ex v h {h, a, b} := T.le
  have Eab : Ex v h {h, a, b} = 3 * (lv v h - fv v h) := by
    unfold Ex; rw [X_triple h a b nab]; linarith
  have x1 := X_triple (v := v) h a b nab
  have x2 := X_triple (v := v) h a c nac
  have x3 := X_triple (v := v) h b c nbc
  have f := three_f (v := v) n
  have d0 : fv v h ≤ lv v h := le_max_left _ _
  have two : ∀ i j : Fin 5, i ≠ j → 7/25 ≤ v {i, j} ∧ v {i, j} ≤ 7/20 :=
    fun i j h => H.two _ (Finset.card_pair h)
  have t1 := two h a ha
  have t2 := two h b hb
  have t3 := two h c hc
  have t4 := two h d hd
  have md := mp_bounds H d
  have hac : v {h, a, c} - lv v h ≤ v {h, a} - lv v h + (v {h, c} - lv v h) - 0 +
      (3 * lv v h - v {h, a} - v {h, c} - lv v h) - (3 * lv v h - v {h, a} - v {h, c} - lv v h) +
      (1 - v {h, d} - (v {h, b} - lv v h) - (v {h, a} - lv v h)) := by
    unfold Ex at Eab eac; linarith
  have hbc : v {h, b, c} - lv v h ≤ v {h, b} - lv v h + (v {h, c} - lv v h) := by
    unfold Ex at ebc; linarith
  obtain ⟨y, y1, y2⟩ := exists_between
    (lt_min up (show z h < v {h, d} - z d by linarith))
  have y3 := y2.trans_le (min_le_left _ _)
  have y4 := y2.trans_le (min_le_right _ _)
  have yl : lv v h ≤ y := by linarith
  obtain ⟨al, hal⟩ : ∃ w, w = 1 - v {h, d} - (v {h, b} - lv v h) - (v {h, c} - lv v h) := ⟨_, rfl⟩
  have al1 : v {h, a} - lv v h ≤ al := by linarith
  have al2 : v {h, a, b} - lv v h ≤ al + (v {h, b} - lv v h) := by linarith
  have al3 : v {h, a, c} - lv v h ≤ al + (v {h, c} - lv v h) := by linarith
  let X : Fin 5 → ℝ := fun i =>
    if i = h then y else if i = d then v {h, d} - y else if i = a then al
    else if i = b then v {h, b} - lv v h else v {h, c} - lv v h
  have Xh : X h = y := by simp [X]
  have Xd : X d = v {h, d} - y := by simp [X, Ne.symm hd]
  have Xa : X a = al := by simp [X, Ne.symm ha, ad]
  have Xb : X b = v {h, b} - lv v h := by simp [X, Ne.symm hb, bd, Ne.symm ab]
  have Xc : X c = v {h, c} - lv v h := by simp [X, Ne.symm hc, cd, Ne.symm ac, Ne.symm bc]
  have Xsum : X h + X a + X b + X c + X d = 1 := by
    rw [Xh, Xa, Xb, Xc, Xd, hal]
    ring
  have key : ∀ i : Fin 5, i = h ∨ i = a ∨ i = b ∨ i = c ∨ i = d := by
    have k : ∀ h a b c d i : Fin 5, [h, a, b, c, d].Nodup →
        i = h ∨ i = a ∨ i = b ∨ i = c ∨ i = d := by decide +kernel
    exact fun i => k h a b c d i n
  have imp : X ∈ VNM.imputations v := by
    refine ⟨?_, fun i => ?_⟩
    · rw [H.univ]
      exact (sum5 X n).trans Xsum
    · rw [H.single]
      rcases key i with r | r | r | r | r <;> rw [r]
      · rw [Xh]; linarith
      · rw [Xa]; linarith
      · rw [Xb]; linarith
      · rw [Xc]; linarith
      · rw [Xd]; linarith
  have held : ∀ j, h ≠ j → v {h, j} ≤ X h + X j := by
    intro j hj
    rw [Xh]
    rcases key j with r | r | r | r | r <;> rw [r]
    · exact absurd r.symm hj
    · rw [Xa]; linarith
    · rw [Xb]; linarith
    · rw [Xc]; linarith
    · rw [Xd]; linarith
  refine ⟨X, ⟨imp, by rw [Xh]; exact yl, by rw [Xh]; linarith, by rw [Xh, Xd]; ring, held, ?_⟩,
    dom_pair hd (by rw [Xh, Xd]; linarith) (by rw [Xh]; exact y1) (by rw [Xd]; linarith)⟩
  intro i j m
  have m0 := m
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at m0
  obtain ⟨⟨-, hi, hj⟩, ⟨di, dj⟩, ij⟩ := m0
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
  rcases key i with ri | ri | ri | ri | ri
  · exact absurd ri.symm hi
  all_goals rcases key j with rj | rj | rj | rj | rj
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

/-- The pair lemma at the fifth player, with H1 only at the height of `z`. -/
theorem lemmaPd_arm (H : Game v) {h a b c d : Fin 5} (T : TwoBad v h a b c d)
    (z : Fin 5 → ℝ) (h1 : Arm v h (z h)) (lz : Lev v h (z h)) (hd : Thr v d h (z d))
    (hlt : z h + z d < v {h, d}) (hP : Pn v h d ≤ v {h, d}) :
    ∃ x ∈ VNM.core v, VNM.Dominates v x z := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd'⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have N := nums H T
  have nab : [h, a, b].Nodup := by simp [ha, hb, ab]
  have nac : [h, a, c].Nodup := by simp [ha, hc, ac]
  have nbc : [h, b, c].Nodup := by simp [hb, hc, bc]
  have L := lv_le h _ lz
  have mem : ∀ W : Finset (Fin 5), W.card = 3 → h ∈ W → W ∈ tri h := fun W x y => by
    simp only [tri, Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨⟨Finset.subset_univ _, x⟩, y⟩
  refine lemmaPj H z (p := h) (w := d) (q := a) (b := b) (c := c)
    (by simp [ha, hb, hc, hd', ab, ac, bc, Ne.symm ad, Ne.symm bd, Ne.symm cd])
    lz h1 (fun U U' cU mU cU' mU' cp ne => ?_) ?_ hd hlt hP
  · by_cases bU : 0 < Ex v h U
    swap
    · exact Or.inl (lev_of_good (not_lt.1 bU))
    by_cases bU' : 0 < Ex v h U'
    swap
    · exact Or.inr (Or.inl (lev_of_good (not_lt.1 bU')))
    rcases T.only U (mem U cU mU) bU with rfl | rfl <;>
      rcases T.only U' (mem U' cU' mU') bU' with rfl | rfl
    · exact absurd rfl cp.1
    · exact absurd (Or.inl ⟨rfl, rfl⟩) ne
    · exact absurd (Or.inr ⟨rfl, rfl⟩) ne
    · exact absurd rfl cp.1
  · have Eab : Ex v h {h, a, b} = 3 * (lv v h - fv v h) := by
      have := N.De_t; have := N.dD
      unfold Ex; rw [X_triple h a b nab]; linarith
    have eac : Ex v h {h, a, c} ≤ Ex v h {h, a, b} := T.le
    have ebc : Ex v h {h, b, c} ≤ 0 := by
      refine not_lt.1 fun q => ?_
      rcases T.only _ (tri_mem h b c nbc) q with r | r
      · have : a ∈ ({h, b, c} : Finset (Fin 5)) := by rw [r]; simp
        simp [Ne.symm ha, ab, ac] at this
      · have : a ∈ ({h, b, c} : Finset (Fin 5)) := by rw [r]; simp
        simp [Ne.symm ha, ab, ac] at this
    have d0 : fv v h ≤ lv v h := le_max_left _ _
    have f := three_f (v := v) n
    have x1 := X_triple (v := v) h a b nab
    have x2 := X_triple (v := v) h a c nac
    have x3 := X_triple (v := v) h b c nbc
    unfold Ex at Eab eac ebc
    linarith

/-- **A cut two-bad player.**  `h` has partner `a` and fifth player `d`, and the couple is joint.
The set `K` holds the two-bad points of `h` and of `a`, the lower pieces of `h` and its `Z` points.
The lowered threshold at `d` is H1 alone. -/
theorem two_cut (H : Game v) {h a b c d : Fin 5} (T : TwoBad v h a b c d)
    (J : 0 < 2 * v {h, a, b} + 2 * v {h, a, c} + v {h, d} + v {a, d} - 3 * v {h, a} - 2)
    (K : Set (Fin 5 → ℝ)) (s1 : ∀ x, TB v h a b c d x → x ∈ K)
    (pa : PaP v h a b c d K) (srv : SrvP v h a b c d K) (s3 : Low v h a b c d ⊆ K) (s4 : Zs v h ⊆ K) :
    PropsT v h K (fun j t => Thr v h j t ∨ (j = d ∧ Arm v h t)) := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have na : [a, h, b, c, d].Nodup := by
    simp [Ne.symm ha, ab, ac, ad, hb, hc, hd, bc, bd, cd]
  have N := nums H T
  have nab : [h, a, b].Nodup := by simp [ha, hb, ab]
  have nac : [h, a, c].Nodup := by simp [ha, hc, ac]
  obtain ⟨g2, f3, dD, DeT, DeU, e0, eD, s2b, gp, gq, gr, gs, g1, H3, pl, ql, rl, sl, pu, qu,
    ru, su, tl, tu, ul, uu⟩ := N
  obtain ⟨e, he⟩ : ∃ e, e = Ex v h {h, a, c} := ⟨_, rfl⟩
  have Eab : Ex v h {h, a, b} = 3 * (lv v h - fv v h) := by
    unfold Ex; rw [X_triple h a b nab]; linarith
  have Xab : X v h {h, a, b} = 3 * (lv v h - fv v h) - lv v h := by
    have := Eab; unfold Ex at this; linarith
  have Xac : X v h {h, a, c} = e - lv v h := by rw [he]; unfold Ex; ring
  rw [← he] at DeU e0 eD
  have Lh : Lc v h a b c d = lv v h + e := by
    have Eac : e = lv v h + (v {h, a, c} - v {h, a} - v {h, c}) := by
      rw [he]; unfold Ex; rw [X_triple h a c nac]; ring
    unfold Lc
    linarith
  have c1 : ∀ x : Fin 5, ({a, h, x} : Finset (Fin 5)) = {h, a, x} := fun x =>
    Finset.insert_comm a h {x}
  have qp : ({a, h} : Finset (Fin 5)) = {h, a} := Finset.pair_comm a h
  have La : Lc v a h b c d = lv v h + e - v {h, d} + v {a, d} := by
    rw [← Lh]
    unfold Lc
    rw [c1, c1, qp]
    ring
  have J' : v {h, a} < Lc v h a b c d + Lc v a h b c d := by
    unfold Lc
    rw [c1, c1, qp]
    linarith
  have hh : v {h, a} + v {h, d} - v {a, d} ≤ 2 * Lc v h a b c d := by
    unfold Lc
    linarith
  have sub : ∀ z : Fin 5 → ℝ, (∃ x ∈ K, VNM.Dominates v x z) →
      ∃ x ∈ K ∪ VNM.core v, VNM.Dominates v x z := fun z ⟨x, m, dm⟩ => ⟨x, Or.inl m, dm⟩
  have viaZ : ∀ (z : Fin 5 → ℝ) (p : Fin 5), h ≠ p → (∃ x ∈ Zp v h p, VNM.Dominates v x z) →
      ∃ x ∈ K ∪ VNM.core v, VNM.Dominates v x z := fun z p hp ⟨x, m, dm⟩ =>
    ⟨x, Or.inl (s4 (mem_Zs hp m)), dm⟩
  have badtwo : ∀ U ∈ tri h, ∀ U' ∈ tri h, U ≠ U' → 0 < Ex v h U → 0 < Ex v h U' →
      (U = {h, a, b} ∧ U' = {h, a, c}) ∨ (U = {h, a, c} ∧ U' = {h, a, b}) := by
    intro U hU U' hU' ne q q'
    rcases T.only U hU q with r | r <;> rcases T.only U' hU' q' with r' | r'
    · exact absurd (r.trans r'.symm) ne
    · exact Or.inl ⟨r, r'⟩
    · exact Or.inr ⟨r, r'⟩
    · exact absurd (r.trans r'.symm) ne
  refine ⟨fun z hz zK _ nl => ?_, fun j jh z hz zK _ zj lz lj nt => ?_,
    fun S Sc hS z hz zK _ P2 lz lt ns => ?_, fun t ht z hz zK zc lz P2 P3 lt c => ?_⟩
  · obtain ⟨x, hx, dm⟩ := lower_Low H T z hz (fun a' => zK (s3 a')) nl
    exact ⟨x, hx.elim (fun m => Or.inl (s3 m)) Or.inr, dm⟩
  · -- (B1)
    have z0 : ∀ i, 0 ≤ z i := fun i => by have := hz.2 i; rwa [H.single] at this
    have L := lv_le h _ lz
    have nt1 : ¬ Thr v h j (z h) := fun a' => nt (Or.inl a')
    by_cases hja : j = a ∧ z h < lv v h + e
    · -- two-bad points of `h` or of the partner
      obtain ⟨rj, ze⟩ := hja
      rw [rj] at zj lj
      have La' := lv_le a _ lj
      have use_h : ∀ y : ℝ, z h < y → y < v {h, a} - z a → y ≤ Lc v h a b c d →
          2 * y ≤ v {h, a} + v {h, d} - v {a, d} →
          ∃ x ∈ K ∪ VNM.core v, VNM.Dominates v x z := by
        intro y y1 y2 y3 y4
        obtain ⟨x, t, e1, e2⟩ := tb_pt H n y (by linarith) y3 y4
        exact ⟨x, Or.inl (s1 x t), dom_pair ha (by rw [e1, e2]; linarith) (by rw [e1]; linarith)
          (by rw [e2]; linarith)⟩
      have use_a : ∀ y : ℝ, z a < y → y < v {h, a} - z h → y ≤ Lc v a h b c d →
          2 * y ≤ v {h, a} + v {a, d} - v {h, d} →
          ∃ x ∈ K ∪ VNM.core v, VNM.Dominates v x z := by
        intro y y1 y2 y3 y4
        obtain ⟨x, m, e1, e2⟩ := pa y (by linarith) y3 y4 (by linarith)
        exact ⟨x, Or.inl m, dom_pair (Ne.symm ha) (by rw [qp, e1, e2]; linarith)
          (by rw [e1]; linarith) (by rw [e2]; linarith)⟩
      rw [← Lh] at ze
      by_cases zq : z a < Lc v a h b c d
      · obtain ⟨y, y1, y2⟩ := exists_between
          (show max (z h) (v {h, a} - Lc v a h b c d) <
              min (v {h, a} - z a) (Lc v h a b c d) from
            max_lt (lt_min (by linarith) ze) (lt_min (by linarith) (by linarith)))
        have b1 := (le_max_left _ _).trans_lt y1
        have b2 := (le_max_right _ _).trans_lt y1
        have a1 := y2.trans_le (min_le_left _ _)
        have a2 := y2.trans_le (min_le_right _ _)
        by_cases cc : 2 * y ≤ v {h, a} + v {h, d} - v {a, d}
        · exact use_h y b1 a1 a2.le cc
        · exact use_a (v {h, a} - y) (by linarith) (by linarith) (by linarith) (by linarith)
      · have zq' := not_lt.1 zq
        obtain ⟨y, y1, y2⟩ := exists_between (show z h < v {h, a} - z a by linarith)
        have : 2 * (v {h, a} - Lc v a h b c d) ≤ v {h, a} + v {h, d} - v {a, d} := by
          unfold Lc
          rw [c1, c1, qp]
          linarith
        exact use_h y y1 y2 (by linarith) (by linarith)
    have jae : j = a → lv v h + e ≤ z h := fun r => not_lt.1 fun q => hja ⟨r, q⟩
    have noarm : ¬ Arm v h (z h) := by
      intro A
      by_cases jd : j = d
      · exact nt (Or.inr ⟨jd, A⟩)
      refine nt1 ⟨lz, A, ?_⟩
      have cnd : j = b ∨ j = c ∨ lv v h + e ≤ z h := by
        have m : j ∈ ({h, a, b, c, d} : Finset (Fin 5)) := univ5 n ▸ Finset.mem_univ j
        simp only [Finset.mem_insert, Finset.mem_singleton] at m
        rcases m with r | r | r | r | r
        · exact absurd r jh
        · exact Or.inr (Or.inr (jae r))
        · exact Or.inl r
        · exact Or.inr (Or.inl r)
        · exact absurd r jd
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
      have f := three_f (v := v) n
      have S : ∑ u ∈ Finset.univ.erase h, v {h, u} - 1 = 3 * fv v h := by unfold fv; ring
      rw [S]
      have val : X v h {h, a, b} + X v h {h, a, c} + 3 * fv v h = lv v h + e := by
        rw [Xab, Xac]; ring
      have notbc : j = b ∨ j = c → ¬ Couple h j {h, a, b} {h, a, c} := by
        rintro jj ⟨-, c' | ⟨m1, m2⟩ | ⟨m1, m2⟩⟩
        · have : a ∈ ({h, a, b} : Finset (Fin 5)).erase h := by simp [Ne.symm ha]
          have h2 : a ∈ ({h, a, c} : Finset (Fin 5)).erase h := by simp [Ne.symm ha]
          exact Finset.disjoint_left.1 c' this h2
        · rcases jj with rfl | rfl
          · simp [jh, Ne.symm ab, bc] at m2
          · simp [jh, Ne.symm ac, Ne.symm bc] at m1
        · rcases jj with rfl | rfl
          · exact m1 (by simp)
          · exact m2 (by simp)
      have symm : ∀ x y : Finset (Fin 5), Couple h j x y → Couple h j y x := by
        rintro x y ⟨ne, c' | ⟨m1, m2⟩ | ⟨m1, m2⟩⟩
        · exact ⟨ne.symm, Or.inl c'.symm⟩
        · exact ⟨ne.symm, Or.inr (Or.inl ⟨m2, m1⟩)⟩
        · exact ⟨ne.symm, Or.inr (Or.inr ⟨m2, m1⟩)⟩
      rcases T.only U (mem U cU mU) bU with rfl | rfl <;>
        rcases T.only U' (mem U' cU' mU') bU' with rfl | rfl
      · exact absurd rfl cp.1
      · rcases cnd with q | q | q
        · exact absurd cp (notbc (Or.inl q))
        · exact absurd cp (notbc (Or.inr q))
        · rw [val]; exact q
      · rcases cnd with q | q | q
        · exact absurd (symm _ _ cp) (notbc (Or.inl q))
        · exact absurd (symm _ _ cp) (notbc (Or.inr q))
        · rw [add_comm (X v h {h, a, c}), val]; exact q
      · exact absurd rfl cp.1
    obtain ⟨p, ph, pup⟩ : ∃ p, p ≠ h ∧ z h < v {h, p} - (1 - v (Finset.univ.erase p)) := by
      by_contra q
      exact noarm fun u hu => not_lt.1 fun r => q ⟨u, hu, r⟩
    by_cases jp : j = p
    · rw [← jp] at pup
      by_cases jd : j = d
      · rw [jd] at pup zj
        exact viaZ z d hd (zd_dom H T z L pup zj)
      have rest : ∀ h p : Fin 5, p ≠ h → ∃ q r s : Fin 5, [h, p, q, r, s].Nodup := by
        decide +kernel
      obtain ⟨q, r, s, m⟩ := rest h j jh
      have m0 := m
      simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
        not_false_eq_true, and_true] at m0
      obtain ⟨⟨hp, hq, hr, hs⟩, ⟨pq, pr, ps⟩, ⟨qr, qs⟩, rs⟩ := m0
      refine viaZ z j hp (zp_p H m z L pup zj fun U U' u u' ne bU bU' => ?_)
      have form : ∀ U : Finset (Fin 5), U = {h, q, r} ∨ U = {h, q, s} ∨ U = {h, r, s} →
          U ∈ tri h ∧ j ∉ U := by
        rintro U (r' | r' | r') <;> rw [r']
        · exact ⟨tri_mem h q r (by simp [hq, hr, qr]), by simp [jh, pq, pr]⟩
        · exact ⟨tri_mem h q s (by simp [hq, hs, qs]), by simp [jh, pq, ps]⟩
        · exact ⟨tri_mem h r s (by simp [hr, hs, rs]), by simp [jh, pr, ps]⟩
      obtain ⟨t1, o1⟩ := form U u
      obtain ⟨t2, o2⟩ := form U' u'
      exfalso
      have both : (∀ w, w = a ∨ w = b → w ∈ ({h, a, b} : Finset (Fin 5))) ∧
          (∀ w, w = a ∨ w = c → w ∈ ({h, a, c} : Finset (Fin 5))) := by
        constructor <;> rintro w (r' | r') <;> rw [r'] <;> simp
      have no : j ∉ ({h, a, b} : Finset (Fin 5)) ∧ j ∉ ({h, a, c} : Finset (Fin 5)) := by
        rcases badtwo U t1 U' t2 ne bU bU' with ⟨r1, r2⟩ | ⟨r1, r2⟩
        · exact ⟨r1 ▸ o1, r2 ▸ o2⟩
        · exact ⟨r2 ▸ o2, r1 ▸ o1⟩
      have m' : j ∈ ({h, a, b, c, d} : Finset (Fin 5)) := univ5 n ▸ Finset.mem_univ j
      simp only [Finset.mem_insert, Finset.mem_singleton] at m'
      rcases m' with r' | r' | r' | r' | r'
      · exact jh r'
      · exact no.1 (both.1 j (Or.inl r'))
      · exact no.1 (both.1 j (Or.inr r'))
      · exact no.2 (both.2 j (Or.inr r'))
      · exact jd r'
    · have rest : ∀ h p j : Fin 5, p ≠ h → j ≠ h → j ≠ p → ∃ r s : Fin 5,
          [h, p, j, r, s].Nodup := by decide +kernel
      obtain ⟨r, s, m⟩ := rest h p j ph jh jp
      have m0 := m
      simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
        not_false_eq_true, and_true] at m0
      obtain ⟨⟨hp, hq, hr, hs⟩, ⟨pq, pr, ps⟩, ⟨qr, qs⟩, rs⟩ := m0
      refine viaZ z p hp (zp_q H m z L pup zj fun bU bU' => ?_)
      have ne : ({h, j, r} : Finset (Fin 5)) ≠ {h, j, s} := by
        intro c'
        have : r ∈ ({h, j, s} : Finset (Fin 5)) := by rw [← c']; simp
        simp [Ne.symm hr, Ne.symm qr, rs] at this
      have cases := badtwo _ (tri_mem h j r (by simp [hq, hr, qr])) _
        (tri_mem h j s (by simp [hq, hs, qs])) ne bU bU'
      have ja : j = a := by
        have am : j ∈ ({h, a, b} : Finset (Fin 5)) ∧ j ∈ ({h, a, c} : Finset (Fin 5)) := by
          rcases cases with ⟨r1, r2⟩ | ⟨r1, r2⟩
          · exact ⟨r1 ▸ by simp, r2 ▸ by simp⟩
          · exact ⟨r2 ▸ by simp, r1 ▸ by simp⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, jh, false_or] at am
        rcases am with ⟨r1 | r1, r2 | r2⟩
        · exact r1
        · exact r1
        · exact r2
        · exact absurd (r1.symm.trans r2) bc
      have := jae ja
      have sumE : Ex v h {h, j, r} + Ex v h {h, j, s} = 3 * (lv v h - fv v h) + e := by
        rcases cases with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> rw [r1, r2, Eab, ← he]
        ring
      rw [sumE]; linarith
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
    have zs : z h + z a + z b + z c + z d = 1 := by rw [← sum5 z n, hz.1, H.univ]
    have uns : (S = {h, a, b} ∨ S = {h, a, c}) ∧ z h - lv v h + (z h + z a - v {h, a}) < e := by
      by_contra cn
      apply ns
      have tm : ∀ x y : Fin 5, [h, x, y].Nodup → ({h, x, y} : Finset (Fin 5)) ∈ tri h :=
        fun x y => tri_mem h x y
      have d0 : fv v h ≤ lv v h := le_max_left _ _
      have le1 : ∀ U ∈ tri h, Ex v h U ≤ 3 * (lv v h - fv v h) := by
        intro U hU
        by_cases q : 0 < Ex v h U
        · rcases T.only U hU q with r | r
          · rw [r, Eab]
          · rw [r, ← he]; exact eD
        · linarith [not_lt.1 q]
      have good : ∀ U ∈ tri h, ∀ U' ∈ tri h, ¬ (0 < Ex v h U ∧ 0 < Ex v h U') →
          Ex v h U + Ex v h U' ≤ 3 * (lv v h - fv v h) := by
        intro U hU U' hU' nb
        by_cases q : 0 < Ex v h U
        · have : Ex v h U' ≤ 0 := not_lt.1 fun q' => nb ⟨q, q'⟩
          linarith [le1 U hU]
        · linarith [le1 U' hU', not_lt.1 q]
      have both : ∀ U ∈ tri h, ∀ U' ∈ tri h, U ≠ U' → 0 < Ex v h U → 0 < Ex v h U' →
          (U = {h, a, b} ∧ U' = {h, a, c}) ∨ (U = {h, a, c} ∧ U' = {h, a, b}) := by
        intro U hU U' hU' ne q q'
        rcases T.only U hU q with r | r <;> rcases T.only U' hU' q' with r' | r'
        · exact absurd (r.trans r'.symm) ne
        · exact Or.inl ⟨r, r'⟩
        · exact Or.inr ⟨r, r'⟩
        · exact absurd (r.trans r'.symm) ne
      have aab : a ∈ ({h, a, b} : Finset (Fin 5)) := by simp
      have aac : a ∈ ({h, a, c} : Finset (Fin 5)) := by simp
      refine ⟨fun j k x o nn Se => ?_,
        fun j k x o nn Se => ?_, fun j k x o nn Se => ?_⟩
      all_goals
        have nn0 := nn
        simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
          not_false_eq_true, and_true] at nn0
        obtain ⟨⟨hj, hk, hx, ho⟩, ⟨jk, jx, jo⟩, ⟨kx, ko⟩, xo⟩ := nn0
      · have m1 := tm j k (by simp [hj, hk, jk])
        have m2 := tm x o (by simp [hx, ho, xo])
        have := good _ m1 _ m2 fun ⟨q, q'⟩ => by
          have ne : ({h, j, k} : Finset (Fin 5)) ≠ {h, x, o} := by
            intro c'
            have : j ∈ ({h, x, o} : Finset (Fin 5)) := by rw [← c']; simp
            simp [Ne.symm hj, jx, jo] at this
          have am : a ∈ ({h, j, k} : Finset (Fin 5)) ∧ a ∈ ({h, x, o} : Finset (Fin 5)) := by
            rcases both _ m1 _ m2 ne q q' with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> rw [r1, r2]
            · exact ⟨aab, aac⟩
            · exact ⟨aac, aab⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, Ne.symm ha, false_or] at am
          rcases am with ⟨r1 | r1, r2 | r2⟩
          · exact jx (r1.symm.trans r2)
          · exact jo (r1.symm.trans r2)
          · exact kx (r1.symm.trans r2)
          · exact ko (r1.symm.trans r2)
        linarith
      · have m1 := tm j k (by simp [hj, hk, jk])
        have m2 := tm j o (by simp [hj, ho, jo])
        have P := P2 h j hj
        by_cases q : 0 < Ex v h {h, j, k} ∧ 0 < Ex v h {h, j, o}
        swap
        · have := good _ m1 _ m2 q
          linarith
        have ne : ({h, j, k} : Finset (Fin 5)) ≠ {h, j, o} := by
          intro c'
          have : k ∈ ({h, j, o} : Finset (Fin 5)) := by rw [← c']; simp
          simp [Ne.symm hk, Ne.symm jk, ko] at this
        have cases := both _ m1 _ m2 ne q.1 q.2
        have am : a ∈ ({h, j, k} : Finset (Fin 5)) ∧ a ∈ ({h, j, o} : Finset (Fin 5)) := by
          rcases cases with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> rw [r1, r2]
          · exact ⟨aab, aac⟩
          · exact ⟨aac, aab⟩
        have aj : a = j := by
          simp only [Finset.mem_insert, Finset.mem_singleton, Ne.symm ha, false_or] at am
          rcases am with ⟨r1 | r1, r2 | r2⟩
          · exact r1
          · exact r1
          · exact r2
          · exact absurd (r1.symm.trans r2) ko
        have Sm : S = {h, a, b} ∨ S = {h, a, c} := by
          rcases cases with ⟨r1, -⟩ | ⟨r1, -⟩
          · exact Or.inl (Se.trans r1)
          · exact Or.inr (Se.trans r1)
        have big : e ≤ z h - lv v h + (z h + z a - v {h, a}) :=
          not_lt.1 fun c' => cn ⟨Sm, c'⟩
        have sumE : Ex v h {h, j, k} + Ex v h {h, j, o} = 3 * (lv v h - fv v h) + e := by
          rcases cases with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> rw [r1, r2, Eab, ← he]
          ring
        rw [sumE, ← aj]; linarith
      · have m1 := tm j x (by simp [hj, hx, jx])
        have m2 := tm k o (by simp [hk, ho, ko])
        have := good _ m1 _ m2 fun ⟨q, q'⟩ => by
          have ne : ({h, j, x} : Finset (Fin 5)) ≠ {h, k, o} := by
            intro c'
            have : j ∈ ({h, k, o} : Finset (Fin 5)) := by rw [← c']; simp
            simp [Ne.symm hj, jk, jo] at this
          have am : a ∈ ({h, j, x} : Finset (Fin 5)) ∧ a ∈ ({h, k, o} : Finset (Fin 5)) := by
            rcases both _ m1 _ m2 ne q q' with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> rw [r1, r2]
            · exact ⟨aab, aac⟩
            · exact ⟨aac, aab⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, Ne.symm ha, false_or] at am
          rcases am with ⟨r1 | r1, r2 | r2⟩
          · exact jk (r1.symm.trans r2)
          · exact jo (r1.symm.trans r2)
          · exact kx (r2.symm.trans r1)
          · exact xo (r1.symm.trans r2)
        linarith
    obtain ⟨-, lt'⟩ := uns
    have sig := P2 h a ha
    by_cases side : v {a, d} - z a ≤ v {h, d} - z h
    · exact sub z (joint_case H n z hz P2 L (by rw [Lh]; linarith) side K s1 zK)
    · have side' := (not_le.1 side).le
      refine sub z (srv z hz P2 (lv_le a _ (lz a)) ?_ (not_le.1 side) zK)
      rw [La, qp]
      linarith
  · -- (B3)
    have L := lv_le h _ (lz h)
    have rest : ∀ h p : Fin 5, h ≠ p → ∃ q r s : Fin 5, [h, p, q, r, s].Nodup := by decide +kernel
    obtain ⟨q, r, s, m⟩ := rest h t ht
    rw [Finset.pair_comm] at c
    exact viaZ z t ht (zp_B3 H m z hz (fun q' => zK (s4 (mem_Zs ht q'))) L c P2 P3 lt)

/-- The two-bad point does not depend on the order of `b` and `c`. -/
theorem TB.swap {p q b c w : Fin 5} {x : Fin 5 → ℝ} (T : TB v p q c b w x) : TB v p q b c w x := by
  have l : Lc v p q c b w = Lc v p q b c w := by unfold Lc; ring
  exact ⟨T.imp, T.k0, T.al0, by rw [← l]; exact T.mu0, T.pw, T.qw, by have := T.bc; linarith⟩

/-- **A cut two-bad player inside the assembly.**  All that is asked of the partner is that its
two-bad points are in the union of the cut sets; `tb_mem` gives this for a two-bad or M partner. -/
theorem two_cut_K (H : Game v) {h a b c d : Fin 5} (T : TwoBad v h a b c d)
    (J : 0 < 2 * v {h, a, b} + 2 * v {h, a, c} + v {h, d} + v {a, d} - 3 * v {h, a} - 2)
    (Kc : Fin 5 → Set (Fin 5 → ℝ))
    (Ch : Kc h = (PW v h a b c d ∩ Cut v h) ∪ PS v h a b c d ∪ PZ v h a b c d ∪
      PM v h a b c d ∪ PL v h a b c d ∪ Zs v h)
    (Pa : PaP v h a b c d (VNM.core v ∪ ⋃ h, Kc h))
    (Sr : SrvP v h a b c d (VNM.core v ∪ ⋃ h, Kc h)) :
    PropsT v h (VNM.core v ∪ ⋃ h, Kc h) (fun j t => Thr v h j t ∨ (j = d ∧ Arm v h t)) := by
  have kh : ∀ x ∈ Kc h, x ∈ VNM.core v ∪ ⋃ h, Kc h := fun x hx =>
    Or.inr (Set.mem_iUnion.2 ⟨h, hx⟩)
  have N := nums H T
  obtain ⟨g2, -⟩ := N
  refine two_cut H T J _ (fun x t => kh x ?_) Pa Sr (fun x hx => kh x ?_)
    (fun x hx => kh x ?_)
  · rw [Ch]
    exact .inl (.inl (.inl (.inl (.inl (tb_mem H T.nodup (by linarith) (fun i j C => cut_two T C) t)))))
  · rw [Ch]
    rcases hx with ((hx | hx) | hx) | hx
    exacts [.inl (.inl (.inl (.inl (.inr hx)))), .inl (.inl (.inl (.inr hx))),
      .inl (.inl (.inr hx)), .inl (.inr hx)]
  · rw [Ch]
    exact .inr hx

#print axioms two_cut_K
#print axioms tb_pt
#print axioms zd_dom
#print axioms lemmaPd_arm
#print axioms two_cut

end VNM.Tops
