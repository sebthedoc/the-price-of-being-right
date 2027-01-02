import TwoH
import H5Joint

/-!
`CutsHarmless`, [J] of THEOREM-H5-draft13: which pairs are cut at two-bad and M players ([J.2]),
the assembly from per-player properties, and the first joint couple.
-/

set_option maxHeartbeats 4000000

namespace VNM.Tops

variable {v : Finset (Fin 5) → ℝ}

theorem tri2 : ∀ h i u x y : Fin 5, [h, i, u].Nodup → [h, x, y].Nodup →
    ({h, i, u} : Finset (Fin 5)) = {h, x, y} → (i = x ∧ u = y) ∨ (i = y ∧ u = x) := by
  decide +kernel

/-- A two-bad player has at most the couple at `a` with fifth `d`. -/
theorem cut_two {h a b c d : Fin 5} (T : TwoBad v h a b c d) {i j : Fin 5} (C : CutP v h i j) :
    i = a ∧ j = d := by
  obtain ⟨u, w, n, bu, bw, -⟩ := C
  have m : ∀ k l : Fin 5, [h, k, l].Nodup → 0 < Ex v h {h, k, l} →
      ({h, k, l} : Finset (Fin 5)) = {h, a, b} ∨ ({h, k, l} : Finset (Fin 5)) = {h, a, c} :=
    fun k l n3 bad => T.only _ (tri_mem h k l n3) bad
  have nd : ∀ h i u w j : Fin 5, [h, i, u, w, j].Nodup →
      [h, i, u].Nodup ∧ [h, i, w].Nodup ∧ j ≠ h ∧ j ≠ i ∧ j ≠ u ∧ j ≠ w ∧ u ≠ w := by
    decide +kernel
  obtain ⟨n1, n2, jh, ji, ju, jw, uw⟩ := nd _ _ _ _ _ n
  have n0 := T.nodup
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have hab : [h, a, b].Nodup := by simp [ha, hb, ab]
  have hac : [h, a, c].Nodup := by simp [ha, hc, ac]
  have jn := names T.nodup j jh
  rcases m i u n1 bu with e | e <;> rcases m i w n2 bw with f | f <;>
    (first
      | have e' := tri2 _ _ _ _ _ n1 hab e
      | have e' := tri2 _ _ _ _ _ n1 hac e) <;>
    (first
      | have f' := tri2 _ _ _ _ _ n2 hab f
      | have f' := tri2 _ _ _ _ _ n2 hac f) <;> grind

/-- [J.2], the lemma: a pendant couple is never joint.  So an M player has at most the couple at
`a` with fifth `d`.  (H5 is not used.) -/
theorem cut_m (H : Game v) {h a b c d : Fin 5} (T : TypeM v h a b c d) {i j : Fin 5}
    (C : CutP v h i j) : i = a ∧ j = d := by
  obtain ⟨u, w, n, bu, bw, J⟩ := C
  have m : ∀ k l : Fin 5, [h, k, l].Nodup → 0 < Ex v h {h, k, l} →
      ({h, k, l} : Finset (Fin 5)) = {h, a, b} ∨ ({h, k, l} : Finset (Fin 5)) = {h, a, c} ∨
        ({h, k, l} : Finset (Fin 5)) = {h, c, d} :=
    fun k l n3 bad => T.only _ (tri_mem h k l n3) bad
  have nd : ∀ h i u w j : Fin 5, [h, i, u, w, j].Nodup →
      [h, i, u].Nodup ∧ [h, i, w].Nodup ∧ j ≠ h ∧ j ≠ i ∧ j ≠ u ∧ j ≠ w ∧ u ≠ w := by
    decide +kernel
  obtain ⟨n1, n2, jh, ji, ju, jw, uw⟩ := nd _ _ _ _ _ n
  have n0 := T.nodup
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have hab : [h, a, b].Nodup := by simp [ha, hb, ab]
  have hac : [h, a, c].Nodup := by simp [ha, hc, ac]
  have hcd : [h, c, d].Nodup := by simp [hc, hd, cd]
  have jn := names T.nodup j jh
  have mu := m i u n1 bu
  have mw := m i w n2 bw
  have ev : ∀ k, [h, i, k].Nodup →
      (({h, i, k} : Finset (Fin 5)) = {h, a, b} → (i = a ∧ k = b) ∨ (i = b ∧ k = a)) ∧
      (({h, i, k} : Finset (Fin 5)) = {h, a, c} → (i = a ∧ k = c) ∨ (i = c ∧ k = a)) ∧
      (({h, i, k} : Finset (Fin 5)) = {h, c, d} → (i = c ∧ k = d) ∨ (i = d ∧ k = c)) :=
    fun k nk => ⟨tri2 _ _ _ _ _ nk hab, tri2 _ _ _ _ _ nk hac, tri2 _ _ _ _ _ nk hcd⟩
  have eu := ev u n1
  have ew := ev w n2
  have class_ : (i = a ∧ j = d) ∨ (i = c ∧ j = b ∧
      ((({h, i, u} : Finset (Fin 5)) = {h, a, c} ∧ ({h, i, w} : Finset (Fin 5)) = {h, c, d}) ∨
      (({h, i, u} : Finset (Fin 5)) = {h, c, d} ∧ ({h, i, w} : Finset (Fin 5)) = {h, a, c}))) := by
    rcases mu with e | e | e <;> rcases mw with f | f | f
    all_goals
      have A := eu.1
      have B := eu.2.1
      have C := eu.2.2
      have A' := ew.1
      have B' := ew.2.1
      have C' := ew.2.2
      simp only [e, f, forall_const] at A B C A' B' C' ⊢
      grind
  rcases class_ with r | ⟨ic, jb, e⟩
  · exact r
  exfalso
  have sum : v {h, i, u} + v {h, i, w} = v {h, a, c} + v {h, c, d} := by
    rcases e with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2]
    · rw [e1, e2, add_comm]
  rw [ic, jb] at J
  rw [ic] at sum
  have g2 := lv_worst H T.nodup (lt_of_lt_of_le T.bac T.le) T.max
  have lev := (lev_lv (v := v) h).2 b d (Ne.symm hb) (Ne.symm hd) bd
  have comp : ∀ h a b c d : Fin 5, [h, a, b, c, d].Nodup →
      Finset.univ \ {b, d} = ({h, a, c} : Finset (Fin 5)) := by decide +kernel
  have lev' : (v {h, b} + v {h, d} + v {h, a, c} - 1) / 2 ≤ lv v h := by
    have e := comp h a b c d T.nodup
    first
      | (rw [e] at lev; exact lev)
      | (rw [Finset.sum_pair bd, e] at lev; exact lev)
  have t := (H.three {h, c, d} (Finset.card_eq_three.mpr ⟨h, c, d, hc, hd, cd, rfl⟩)).2
  have t2 := (H.three {h, a, b} (Finset.card_eq_three.mpr ⟨h, a, b, ha, hb, ab, rfl⟩)).2
  have e1 := (H.two {c, b} (Finset.card_pair (Ne.symm bc))).2
  have a1 := (H.two {h, c} (Finset.card_pair hc)).1
  have d1 := (H.two {h, b} (Finset.card_pair hb)).1
  linarith

/-- **Assembly.**  External stability of the core plus all cut pieces, hence `CutsHarmless`, from
properties of the players.  `Lo h q t` is the lowered threshold of [J.5] at a joint couple. -/
theorem cutsHarmless_of (H : Game v) (h5 : H5 v) (Kh Kc : Fin 5 → Set (Fin 5 → ℝ))
    (Lo : Fin 5 → Fin 5 → ℝ → Prop)
    (core : ∀ (p q : Fin 5) (z : Fin 5 → ℝ), p ≠ q → Lev v p (z p) → Lev v q (z q) →
      (Thr v p q (z p) ∨ Lo p q (z p)) → (Thr v q p (z q) ∨ Lo q p (z q)) →
      z p + z q < v {p, q} → ∃ x ∈ VNM.core v, VNM.Dominates v x z)
    (joint : ∀ h, (∃ i j, CutP v h i j) →
      PropsT v h (VNM.core v ∪ ⋃ h, Kc h) (fun q t => Thr v h q t ∨ Lo h q t))
    (uncut : ∀ h, (∀ i j, ¬CutP v h i j) → IsCut v h (Kh h) (Kc h)) :
    CutsHarmless v Kh Kc := by
  intro z hz zK _
  refine gluingT H h5 (fun h q t => Thr v h q t ∨ Lo h q t) core
    (VNM.core v ∪ ⋃ h, Kc h) (fun _ => VNM.core v ∪ ⋃ h, Kc h) (fun x hx => Or.inl hx)
    (fun _ => subset_rfl) ?_ ?_ ?_ ?_ z hz zK
  all_goals
    have out : ∀ h (z : Fin 5 → ℝ), z ∉ VNM.core v ∪ ⋃ h, Kc h →
        z ∉ Kc h ∧ z ∉ VNM.core v := fun h z n =>
      ⟨fun c => n (Or.inr (Set.mem_iUnion.2 ⟨h, c⟩)), fun c => n (Or.inl c)⟩
    have all : ∀ h, PropsT v h (VNM.core v ∪ ⋃ h, Kc h) (fun q t => Thr v h q t ∨ Lo h q t) := by
      intro h
      by_cases cj : ∃ i j, CutP v h i j
      · exact joint h cj
      have no : ∀ i j, ¬CutP v h i j := fun i j c => cj ⟨i, j, c⟩
      have C := uncut h no
      have e := cut_eq C no
      have P := props_of_pieces H h5 C.isPieces
      have sub : Kh h ∪ VNM.core v ⊆ VNM.core v ∪ ⋃ h, Kc h := by
        rintro x (hx | hx)
        exacts [Or.inr (Set.mem_iUnion.2 ⟨h, e ▸ hx⟩), Or.inl hx]
      have big : ∀ z, z ∉ VNM.core v ∪ ⋃ h, Kc h → z ∉ Kh h ∧ z ∉ VNM.core v := fun z n =>
        ⟨e ▸ (out h z n).1, (out h z n).2⟩
      have up : ∀ z : Fin 5 → ℝ, (∃ x ∈ Kh h ∪ VNM.core v, VNM.Dominates v x z) →
          ∃ x ∈ (VNM.core v ∪ ⋃ h, Kc h) ∪ VNM.core v, VNM.Dominates v x z :=
        fun z ⟨x, hx, d⟩ => ⟨x, Or.inl (sub hx), d⟩
      refine ⟨fun z hz zK _ nl => up z (P.L z hz (big z zK).1 (big z zK).2 nl),
        fun j jh z hz zK _ a b _ nt => up z (P.B1 j jh z hz (big z zK).1 (big z zK).2 a b
          (fun t => nt (Or.inl t))),
        fun S c m z hz zK _ a b s ns => up z (P.B2 S c m z hz (big z zK).1 (big z zK).2 a b s ns),
        fun t ht z hz zK _ a b c s l => up z (P.B3 t ht z hz (big z zK).1 (big z zK).2 a b c s l)⟩
    have dn : ∀ z : Fin 5 → ℝ, (∃ x ∈ (VNM.core v ∪ ⋃ h, Kc h) ∪ VNM.core v, VNM.Dominates v x z) →
        ∃ x ∈ (VNM.core v ∪ ⋃ h, Kc h) ∪ VNM.core v, VNM.Dominates v x z := fun _ h => h
  · intro h z hz n l
    exact (all h).L z hz n (out h z n).2 l
  · intro h j hj z hz n a b c e
    exact (all h).B1 j hj z hz n (out h z n).2 a b c e
  · intro h S c m z hz n p l s ns
    exact (all h).B2 S c m z hz n (out h z n).2 p l s ns
  · intro h t ht z hz n l p q r s
    obtain ⟨x, hx, d⟩ := (all h).B3 t ht z hz n (out h z n).2 l p q r s
    exact ⟨x, hx.elim id Or.inl, d⟩

/-- **One joint couple of two-bad players** (`p`, `q`, shared partner of each the other, fifth `d`),
with H1 at both: `CutsHarmless`.  The points are those of `propsJ2` (al=0 two-bad points on `WC`,
the pair lemma `lemmaPd` at the fifth player). -/
theorem cutsHarmless_twoTwo (H : Game v) (h5 : H5 v) {p q b c b' c' d : Fin 5}
    (T : TwoBad v p q b c d) (T' : TwoBad v q p b' c' d) (h1p : Arm v p (lv v p))
    (h1q : Arm v q (lv v q))
    (J0 : v {p, q} < (lv v p + Ex v p {p, q, c}) + (lv v q + Ex v q {q, p, c'}))
    (Kh Kc : Fin 5 → Set (Fin 5 → ℝ))
    (Cp : Kc p = (PW v p q b c d ∩ Cut v p) ∪ PS v p q b c d ∪ PZ v p q b c d ∪
      PM v p q b c d ∪ PL v p q b c d ∪ Zs v p)
    (Cq : Kc q = (PW v q p b' c' d ∩ Cut v q) ∪ PS v q p b' c' d ∪ PZ v q p b' c' d ∪
      PM v q p b' c' d ∪ PL v q p b' c' d ∪ Zs v q)
    (others : ∀ h, h ≠ p → h ≠ q → (∀ i j, ¬CutP v h i j) ∧ IsCut v h (Kh h) (Kc h)) :
    CutsHarmless v Kh Kc := by
  have n := T.nodup
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n
  obtain ⟨⟨pq, -, -, pd⟩, ⟨-, -, qd⟩, -⟩ := n
  have wc : ∀ (p q b c : Fin 5) (T : TwoBad v p q b c d),
      WC v p q b c d ⊆ PW v p q b c d ∩ Cut v p := by
    intro p q b c T x hx
    refine ⟨hx.1, fun i j C => ?_⟩
    obtain ⟨rfl, rfl⟩ := cut_two T C
    exact hx.2
  have kp : ∀ h, Kc h ⊆ VNM.core v ∪ ⋃ h, Kc h := fun h x hx =>
    Or.inr (Set.mem_iUnion.2 ⟨h, hx⟩)
  have s1 : WC v p q b c d ⊆ VNM.core v ∪ ⋃ h, Kc h := fun x hx => kp p (by
    rw [Cp]; exact .inl (.inl (.inl (.inl (.inl (wc p q b c T hx))))))
  have s2 : WC v q p b' c' d ⊆ VNM.core v ∪ ⋃ h, Kc h := fun x hx => kp q (by
    rw [Cq]; exact .inl (.inl (.inl (.inl (.inl (wc q p b' c' T' hx))))))
  have s3 : Low v p q b c d ⊆ VNM.core v ∪ ⋃ h, Kc h := fun x hx => kp p (by
    rw [Cp]
    rcases hx with ((hx | hx) | hx) | hx
    exacts [.inl (.inl (.inl (.inl (.inr hx)))), .inl (.inl (.inl (.inr hx))),
      .inl (.inl (.inr hx)), .inl (.inr hx)])
  have s4 : Low v q p b' c' d ⊆ VNM.core v ∪ ⋃ h, Kc h := fun x hx => kp q (by
    rw [Cq]
    rcases hx with ((hx | hx) | hx) | hx
    exacts [.inl (.inl (.inl (.inl (.inr hx)))), .inl (.inl (.inl (.inr hx))),
      .inl (.inl (.inr hx)), .inl (.inr hx)])
  refine cutsHarmless_of H h5 Kh Kc (fun h j _ => j = d ∧ (h = p ∨ h = q)) ?_ ?_ ?_
  · intro i j z ij li lj ti tj hlt
    have joint : ∀ i j : Fin 5, Lev v i (z i) → (j = d ∧ (i = p ∨ i = q)) →
        (Thr v j i (z j) ∨ (i = d ∧ (j = p ∨ j = q))) → z i + z j < v {i, j} →
        ∃ x ∈ VNM.core v, VNM.Dominates v x z := by
      rintro i j li ⟨jd, ipq⟩ tj hlt
      have tj' : Thr v j i (z j) := by
        rcases tj with t | ⟨-, r | r⟩
        · exact t
        · exact absurd (r.symm.trans jd) pd
        · exact absurd (r.symm.trans jd) qd
      rw [jd] at tj' hlt
      rcases ipq with r | r <;> rw [r] at li tj' hlt
      · exact lemmaPd H T h1p z li tj' hlt (h5 p d pd)
      · exact lemmaPd H T' h1q z li tj' hlt (h5 q d qd)
    rcases ti with ti | ti
    · rcases tj with tj | tj
      · exact lemmaP H z i j ij ti tj hlt (h5 i j ij)
      · exact joint j i lj tj (Or.inl ti) (by rw [Finset.pair_comm, add_comm]; exact hlt)
    · exact joint i j li ti tj hlt
  · intro h ⟨i, j, C⟩
    by_cases hp : h = p
    · have A := propsJ2 H T T' h1p h1q J0 _ s1 s2 s3
      rw [hp]
      exact ⟨A.L, fun j jh z hz a b c l l' nt => A.B1 j jh z hz a b c l l'
        (fun q' => nt (q'.imp id fun e => ⟨e, Or.inl rfl⟩)), A.B2, A.B3⟩
    by_cases hq : h = q
    · have J0' : v {q, p} < (lv v q + Ex v q {q, p, c'}) + (lv v p + Ex v p {p, q, c}) := by
        rw [Finset.pair_comm, add_comm]; exact J0
      have A := propsJ2 H T' T h1q h1p J0' _ s2 s1 s4
      rw [hq]
      exact ⟨A.L, fun j jh z hz a b c l l' nt => A.B1 j jh z hz a b c l l'
        (fun q' => nt (q'.imp id fun e => ⟨e, Or.inr rfl⟩)), A.B2, A.B3⟩
    exact absurd C ((others h hp hq).1 i j)
  · intro h no
    have cpq : CutP v p q d ∧ CutP v q p d := by
      have SL := sum_L H T
      have SL' := sum_L H T'
      have qp : ({q, p} : Finset (Fin 5)) = {p, q} := Finset.pair_comm q p
      rw [qp] at SL'
      have tw : v {q, p, b'} + v {q, p, c'} = v {p, q, b} + v {p, q, c} := by
        have c1 : ∀ x : Fin 5, ({q, p, x} : Finset (Fin 5)) = {p, q, x} := fun x =>
          Finset.insert_comm q p {x}
        rcases same_pair T.nodup T'.nodup with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [c1, c1]
        · rw [c1, c1, add_comm]
      have J : 0 < 2 * v {p, q, b} + 2 * v {p, q, c} + v {p, d} + v {q, d} - 3 * v {p, q} - 2 := by
        linarith
      have c : CutP v p q d := ⟨b, c, T.nodup, T.bab, T.bac, J⟩
      exact ⟨c, c.symm H⟩
    have hp : h ≠ p := fun e => no q d (e ▸ cpq.1)
    have hq : h ≠ q := fun e => no p d (e ▸ cpq.2)
    exact (others h hp hq).2

#print axioms cut_m
#print axioms cutsHarmless_twoTwo

end VNM.Tops
