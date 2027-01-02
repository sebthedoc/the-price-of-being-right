import CutT

/-!
Assembly of `CutsHarmless`, generic part: a joint couple is mutual, the partner demands from one
statement per player, and the core pair lemma when both thresholds are lowered.
-/

set_option maxHeartbeats 4000000

namespace VNM.Tops

variable {v : Finset (Fin 5) → ℝ}

theorem lemmaPd_z (H : Game v) {h a b c d : Fin 5} (T : TwoBad v h a b c d)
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
/-- The expression of the cut of `p` at shared partner `q` with fifth `w`. -/
def Jc (v : Finset (Fin 5) → ℝ) (p q b c w : Fin 5) : ℝ :=
  2 * v {p, q, b} + 2 * v {p, q, c} + v {p, w} + v {q, w} - 3 * v {p, q} - 2

theorem Jc_symm (p q b c w : Fin 5) : Jc v q p b c w = Jc v p q b c w := by
  have e : ∀ x : Fin 5, ({q, p, x} : Finset (Fin 5)) = {p, q, x} := fun x =>
    Finset.insert_comm q p {x}
  unfold Jc; rw [e, e, Finset.pair_comm q p]; ring

theorem Jc_swap (p q b c w : Fin 5) : Jc v p q c b w = Jc v p q b c w := by
  unfold Jc; ring

theorem univ_two : ∀ p q b c w : Fin 5, [p, q, b, c, w].Nodup →
    Finset.univ \ {w, b} = ({p, q, c} : Finset (Fin 5)) := by decide +kernel

/-- **A joint couple is mutual**: the two triples are bad at the partner too. -/
theorem partner_bad (H : Game v) {p q b c w : Fin 5} (n : [p, q, b, c, w].Nodup)
    (J : 0 < Jc v p q b c w) : 0 < Ex v q {q, p, b} := by
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨pq, pb, pc, pw⟩, ⟨qb, qc, qw⟩, ⟨bc, bw⟩, cw⟩ := n0
  have nq : [q, p, b].Nodup := by simp [Ne.symm pq, qb, pb]
  have L := (lev_lv (v := v) q).2 w b (Ne.symm qw) (Ne.symm qb) (Ne.symm bw)
  rw [univ_two p q b c w n] at L
  have t := (H.three {p, q, c} (Finset.card_eq_three.mpr ⟨p, q, c, pq, pc, qc, rfl⟩)).2
  have two : ∀ i j : Fin 5, i ≠ j → 7/25 ≤ v {i, j} ∧ v {i, j} ≤ 7/20 :=
    fun i j h => H.two _ (Finset.card_pair h)
  have e : ({q, p, b} : Finset (Fin 5)) = {p, q, b} := Finset.insert_comm q p {b}
  unfold Ex
  rw [X_triple q p b nq, e, Finset.pair_comm q p]
  unfold Jc at J
  have := two p q pq
  have := two q b qb
  have := two p w pw
  linarith

/-- `q` serves every joint couple it takes part in. -/
def Serves (v : Finset (Fin 5) → ℝ) (K : Set (Fin 5 → ℝ)) (q : Fin 5) : Prop :=
  ∀ p b c w : Fin 5, [q, p, b, c, w].Nodup → 0 < Jc v q p b c w →
    PaP v p q b c w K ∧ SrvP v p q b c w K

theorem other_two {p q b c w u u' : Fin 5} (n : [p, q, b, c, w].Nodup)
    (m : [p, q, u, u', w].Nodup) : (u = b ∧ u' = c) ∨ (u = c ∧ u' = b) := by
  have a : ∀ x : Fin 5, x ∈ ({p, q, b, c, w} : Finset (Fin 5)) := fun x =>
    univ5 n ▸ Finset.mem_univ x
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at m
  obtain ⟨⟨-, pu, pu', -⟩, ⟨qu, qu', -⟩, ⟨uu', uw⟩, u'w⟩ := m
  have h1 := a u
  have h2 := a u'
  simp only [Finset.mem_insert, Finset.mem_singleton, Ne.symm pu, Ne.symm qu, uw, false_or,
    or_false] at h1
  simp only [Finset.mem_insert, Finset.mem_singleton, Ne.symm pu', Ne.symm qu', u'w, false_or,
    or_false] at h2
  rcases h1 with r | r <;> rcases h2 with s | s
  exacts [absurd (r.trans s.symm) uu', Or.inl ⟨r, s⟩, Or.inr ⟨r, s⟩,
    absurd (r.trans s.symm) uu']

theorem cutP_Jc {p q b c w : Fin 5} (n : [p, q, b, c, w].Nodup) (C : CutP v p q w) :
    0 < Jc v p q b c w := by
  obtain ⟨u, u', m, -, -, J⟩ := C
  have J' : 0 < Jc v p q u u' w := J
  rcases other_two n m with ⟨r, s⟩ | ⟨r, s⟩ <;> rw [r, s] at J'
  exacts [J', by rwa [Jc_swap] at J']

/-- The demands of `p` on its shared partner `q`. -/
theorem demand {K : Set (Fin 5 → ℝ)} (S : ∀ q, Serves v K q) {p q b c w : Fin 5}
    (n : [p, q, b, c, w].Nodup) (C : CutP v p q w) :
    PaP v p q b c w K ∧ SrvP v p q b c w K := by
  have key : ∀ p q b c w : Fin 5, [p, q, b, c, w].Nodup → [q, p, b, c, w].Nodup := by
    decide +kernel
  exact S q p b c w (key _ _ _ _ _ n) (by rw [Jc_symm]; exact cutP_Jc n C)

theorem TB_swap {q p b c w : Fin 5} {x : Fin 5 → ℝ} (t : TB v q p b c w x) :
    TB v q p c b w x := by
  have e : Lc v q p c b w = Lc v q p b c w := by unfold Lc; ring
  exact ⟨t.imp, t.k0, t.al0, e.symm ▸ t.mu0, t.pw, t.qw, by linarith [t.bc]⟩

/-- A player whose cut pieces hold all its two-bad points of the couple serves it. -/
theorem serve_tb (H : Game v) {q p b c w : Fin 5} (n : [q, p, b, c, w].Nodup)
    (K : Set (Fin 5 → ℝ)) (mem : ∀ x, TB v q p b c w x → x ∈ K) :
    PaP v p q b c w K ∧ SrvP v p q b c w K := by
  refine ⟨fun y ly yL h2 _ => ?_, fun z hz P2 lz U more zK => ?_⟩
  · obtain ⟨x, t, e1, e2⟩ := tb_pt H n y ly yL (by rw [Finset.pair_comm q p]; linarith)
    exact ⟨x, mem x t, e1, by rw [e2, Finset.pair_comm q p]⟩
  · exact joint_case_ge H n z hz P2 lz U more.le K (fun x t _ => mem x t) zK

/-- The couple rows of `p` for the pair `pq`: they hold at `t`, or the row is below
`v(pq) - .18`. -/
def CondC (v : Finset (Fin 5) → ℝ) (p q : Fin 5) (t : ℝ) : Prop :=
  ∀ U U' : Finset (Fin 5), U.card = 3 → p ∈ U → U'.card = 3 → p ∈ U' → Couple p q U U' →
    Lev v p (-X v p U) ∨ Lev v p (-X v p U') ∨
      X v p U + X v p U' + (∑ u ∈ Finset.univ.erase p, v {p, u} - 1) ≤ t ∨
      X v p U + X v p U' + (∑ u ∈ Finset.univ.erase p, v {p, u} - 1) ≤ v {p, q} - 9/50

theorem cond_of (H : Game v) {h j : Fin 5} (hj : h ≠ j) (t : ℝ)
    (side : ∀ U U' : Finset (Fin 5), U.card = 3 → h ∈ U → U'.card = 3 → h ∈ U' →
      0 < Ex v h U → 0 < Ex v h U' → U ≠ U' → j ∈ U → j ∈ U' →
      X v h U + X v h U' + (∑ u ∈ Finset.univ.erase h, v {h, u} - 1) ≤ t) :
    CondC v h j t := by
  intro U U' cU mU cU' mU' cp
  by_cases bU : 0 < Ex v h U
  swap
  · exact Or.inl (lev_of_good (not_lt.1 bU))
  by_cases bU' : 0 < Ex v h U'
  swap
  · exact Or.inr (Or.inl (lev_of_good (not_lt.1 bU')))
  refine Or.inr (Or.inr ?_)
  have two : ∀ i k : Fin 5, i ≠ k → 7/25 ≤ v {i, k} ∧ v {i, k} ≤ 7/20 :=
    fun i k ik => H.two _ (Finset.card_pair ik)
  have vj := (two h j hj).1
  obtain ⟨ne, way⟩ := cp
  by_cases both : j ∈ U ∧ j ∈ U'
  · exact Or.inl (side U U' cU mU cU' mU' bU bU' ne both.1 both.2)
  right
  rcases way with d | d | d
  · have ce : ∀ W : Finset (Fin 5), W.card = 3 → h ∈ W → (W.erase h).card = 2 := fun W c m => by
      rw [Finset.card_erase_of_mem m, c]
    have un : U.erase h ∪ U'.erase h = Finset.univ.erase h := by
      refine Finset.eq_of_subset_of_card_le (Finset.union_subset
        (Finset.erase_subset_erase h (Finset.subset_univ _))
        (Finset.erase_subset_erase h (Finset.subset_univ _))) ?_
      rw [Finset.card_union_of_disjoint d, ce U cU mU, ce U' cU' mU',
        Finset.card_erase_of_mem (Finset.mem_univ h)]
      decide
    have S : ∑ u ∈ Finset.univ.erase h, v {h, u} =
        ∑ u ∈ U.erase h, v {h, u} + ∑ u ∈ U'.erase h, v {h, u} := by
      rw [← un, Finset.sum_union d]
    have t1 := (H.three U cU).2
    have t2 := (H.three U' cU').2
    unfold X
    linarith
  · exact absurd d both
  obtain ⟨a, b, c, n⟩ : ∃ a b c : Fin 5, [h, j, a, b, c].Nodup := by
    have key : ∀ h j : Fin 5, h ≠ j → ∃ a b c : Fin 5, [h, j, a, b, c].Nodup := by
      decide +kernel
    exact key h j hj
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨-, ha, hb, hc⟩, ⟨ja, jb, jc⟩, ⟨ab, ac⟩, bc⟩ := n0
  have three : ∀ W : Finset (Fin 5), W.card = 3 → h ∈ W → j ∉ W →
      W = {h, a, b} ∨ W = {h, a, c} ∨ W = {h, b, c} := fun W c' m nj => by
    have mW : W ∈ tri h := by
      simp only [tri, Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨⟨Finset.subset_univ _, c'⟩, m⟩
    rcases tri_six h j a b c n W mW with r | r | r | r | r | r
    · exact absurd (by rw [r]; simp) nj
    · exact absurd (by rw [r]; simp) nj
    · exact absurd (by rw [r]; simp) nj
    exacts [Or.inl r, Or.inr (Or.inl r), Or.inr (Or.inr r)]
  have u4 : Finset.univ.erase h = ({j, a, b, c} : Finset (Fin 5)) := by
    rw [univ5 n, Finset.erase_insert (by simp [hj, ha, hb, hc])]
  have S : ∑ u ∈ Finset.univ.erase h, v {h, u} =
      v {h, j} + v {h, a} + v {h, b} + v {h, c} := by
    rw [u4, Finset.sum_insert (by simp [ja, jb, jc]), Finset.sum_insert (by simp [ab, ac]),
      Finset.sum_pair bc]
    ring
  have nab : [h, a, b].Nodup := by simp [ha, hb, ab]
  have nac : [h, a, c].Nodup := by simp [ha, hc, ac]
  have nbc : [h, b, c].Nodup := by simp [hb, hc, bc]
  have x1 := X_triple (v := v) h a b nab
  have x2 := X_triple (v := v) h a c nac
  have x3 := X_triple (v := v) h b c nbc
  have t1 := (H.three {h, a, b} (Finset.card_eq_three.mpr ⟨h, a, b, ha, hb, ab, rfl⟩)).2
  have t2 := (H.three {h, a, c} (Finset.card_eq_three.mpr ⟨h, a, c, ha, hc, ac, rfl⟩)).2
  have t3 := (H.three {h, b, c} (Finset.card_eq_three.mpr ⟨h, b, c, hb, hc, bc, rfl⟩)).2
  have := two h a ha
  have := two h b hb
  have := two h c hc
  rw [S]
  rcases three U cU mU d.1 with r | r | r <;> rcases three U' cU' mU' d.2 with s | s | s <;>
    rw [r, s] at ne ⊢ <;> first
    | exact absurd rfl ne
    | (simp only [x1, x2, x3]; linarith)

/-- **Both thresholds lowered.**  The couple rows at both players sum below `v(pq)`, so a core
point serves the pair `pq`. -/
theorem pair_low (H : Game v) (h5 : H5 v) {p q : Fin 5} (pq : p ≠ q) (z : Fin 5 → ℝ)
    (lp : Lev v p (z p)) (ap : Arm v p (z p)) (cp : CondC v p q (z p))
    (lq : Lev v q (z q)) (aq : Arm v q (z q)) (cq : CondC v q p (z q))
    (np : ¬ Thr v p q (z p)) (nq : ¬ Thr v q p (z q)) :
    ∃ x ∈ VNM.core v, VNM.Dominates v x z := by
  have low : ∀ p q : Fin 5, Lev v p (z p) → Arm v p (z p) → CondC v p q (z p) →
      ¬ Thr v p q (z p) → z p < v {p, q} - 9/50 ∧ Thr v p q (v {p, q} - 9/50) := by
    intro p q l a c nt
    have zl : z p < v {p, q} - 9/50 := by
      refine not_le.1 fun big => nt ⟨l, a, fun U U' h1 h2 h3 h4 h5' => ?_⟩
      rcases c U U' h1 h2 h3 h4 h5' with r | r | r | r
      exacts [Or.inl r, Or.inr (Or.inl r), Or.inr (Or.inr r), Or.inr (Or.inr (r.trans big))]
    refine ⟨zl, l.mono zl.le, a.mono zl.le, fun U U' h1 h2 h3 h4 h5' => ?_⟩
    rcases c U U' h1 h2 h3 h4 h5' with r | r | r | r
    exacts [Or.inl r, Or.inr (Or.inl r), Or.inr (Or.inr (r.trans zl.le)), Or.inr (Or.inr r)]
  obtain ⟨z1, t1⟩ := low p q lp ap cp np
  obtain ⟨z2, t2⟩ := low q p lq aq cq nq
  rw [Finset.pair_comm q p] at z2 t2
  obtain ⟨y, hy⟩ : ∃ y : Fin 5 → ℝ, y = fun i => if i = p then v {p, q} - 9/50 else
      if i = q then v {p, q} - 9/50 else z i := ⟨_, rfl⟩
  have yp : y p = v {p, q} - 9/50 := by simp [hy]
  have yq : y q = v {p, q} - 9/50 := by simp [hy]
  have zy : ∀ i, z i ≤ y i := by
    intro i
    by_cases a : i = p
    · rw [a, yp]; exact z1.le
    by_cases b : i = q
    · rw [b, yq]; exact z2.le
    simp [hy, a, b]
  have two := (H.two {p, q} (Finset.card_pair pq)).2
  obtain ⟨x, xm, S, ne, le, lt⟩ := lemmaP H y p q pq (by rw [yp]; exact t1)
    (by rw [yq]; exact t2) (by rw [yp, yq]; linarith) (h5 p q pq)
  exact ⟨x, xm, S, ne, le, fun i m => (zy i).trans_lt (lt i m)⟩

/-- What a lowered threshold `t` of `h` at the fifth player `j` supplies. -/
def LowT (v : Finset (Fin 5) → ℝ) (h j : Fin 5) (t : ℝ) : Prop :=
  Lev v h t → Arm v h t ∧ CondC v h j t ∧ ∀ z : Fin 5 → ℝ, z h = t → Thr v j h (z j) →
    z h + z j < v {h, j} → ∃ x ∈ VNM.core v, VNM.Dominates v x z

theorem core_pair (H : Game v) (h5 : H5 v) (p q : Fin 5) (z : Fin 5 → ℝ) (pq : p ≠ q)
    (lp : Lev v p (z p)) (lq : Lev v q (z q))
    (tp : Thr v p q (z p) ∨ LowT v p q (z p)) (tq : Thr v q p (z q) ∨ LowT v q p (z q))
    (hlt : z p + z q < v {p, q}) : ∃ x ∈ VNM.core v, VNM.Dominates v x z := by
  have hlt' : z q + z p < v {q, p} := by rw [Finset.pair_comm, add_comm]; exact hlt
  by_cases a : Thr v p q (z p)
  · by_cases b : Thr v q p (z q)
    · exact lemmaP H z p q pq a b hlt (h5 p q pq)
    · exact ((tq.resolve_left b) lq).2.2 z rfl a hlt'
  · have gp := (tp.resolve_left a) lp
    by_cases b : Thr v q p (z q)
    · exact gp.2.2 z rfl b hlt
    have gq := (tq.resolve_left b) lq
    exact pair_low H h5 pq z lp gp.1 gp.2.1 lq gq.1 gq.2.1 a b

theorem PropsT.weaken {h : Fin 5} {K : Set (Fin 5 → ℝ)} {Th Th' : Fin 5 → ℝ → Prop}
    (P : PropsT v h K Th) (i : ∀ j t, Th j t → Th' j t) : PropsT v h K Th' :=
  ⟨P.L, fun j jh z hz a b c l l' nt => P.B1 j jh z hz a b c l l' (fun q => nt (i _ _ q)),
    P.B2, P.B3⟩

#print axioms partner_bad
#print axioms demand
#print axioms serve_tb
#print axioms cond_of
#print axioms pair_low
#print axioms core_pair

end VNM.Tops
