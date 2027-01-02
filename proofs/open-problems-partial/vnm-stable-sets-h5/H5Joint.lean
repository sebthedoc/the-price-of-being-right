import H5Ext
import JointCut5

/-!
# One joint couple of two-bad players, with H1 asked only of the couple

`propsJ2` and `external_joint2` are `JointCut5.propsJ` and `external_joint` with H1 asked of `p`
and `q` only.  `h5_external_one_joint`: the external side of THEOREM-H5 with the cut pieces of the
couple and the pieces of the three other players.
-/

open Finset

namespace VNM.Tops

variable {v : Finset (Fin 5) → ℝ}

set_option maxHeartbeats 4000000 in
theorem propsJ2 (H : Game v) {h a b c b' c' d : Fin 5} (T : TwoBad v h a b c d)
    (T' : TwoBad v a h b' c' d) (h1 : Arm v h (lv v h)) (h1a : Arm v a (lv v a))
    (J0 : v {h, a} < (lv v h + Ex v h {h, a, c}) + (lv v a + Ex v a {a, h, c'}))
    (K : Set (Fin 5 → ℝ)) (s1 : WC v h a b c d ⊆ K) (s2 : WC v a h b' c' d ⊆ K)
    (s3 : Low v h a b c d ⊆ K) :
    PropsT v h K (fun j t => Thr v h j t ∨ j = d) := by
  have SL := sum_L H T
  have SL' := sum_L H T'
  have tw : v {a, h, b'} + v {a, h, c'} = v {h, a, b} + v {h, a, c} := by
    have c1 : ∀ x : Fin 5, ({a, h, x} : Finset (Fin 5)) = {h, a, x} := fun x =>
      Finset.insert_comm a h {x}
    rcases same_pair T.nodup T'.nodup with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [c1, c1]
    · rw [c1, c1, add_comm]
  have qp : ({a, h} : Finset (Fin 5)) = {h, a} := Finset.pair_comm a h
  rw [qp] at SL'
  have W1 := wpt H T
  have W2 := wpt H T'
  have TL := thrTwo H T h1
  have TL' := thr_le H T'
  have B2a := wb2 H T
  have B2b := wb2 H T'
  have low := lower_Low H T
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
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
  have pd : h ≠ d := hd
  refine ⟨fun z hz zK _ nl => ?_, ?_, ?_, ?_⟩
  · obtain ⟨x, hx, dm⟩ := low z hz (fun a' => zK (s3 a')) nl
    exact ⟨x, hx.elim (fun m => Or.inl (s3 m)) Or.inr, dm⟩
  · -- (B1)
    intro j jp z hz _ _ zj lz lj nt
    have nt1 : ¬ Thr v h j (z h) := fun a' => nt (Or.inl a')
    have jd : j ≠ d := fun a' => nt (Or.inr a')
    have jb : j ≠ b := fun a' => nt1 (TL z j jp lz (Or.inl a'))
    have jc : j ≠ c := fun a' => nt1 (TL z j jp lz (Or.inr (Or.inl a')))
    have ze : z h < lv v h + Ex v h {h, a, c} :=
      not_le.1 fun a' => nt1 (TL z j jp lz (Or.inr (Or.inr a')))
    have m : j ∈ ({h, a, b, c, d} : Finset (Fin 5)) := univ5 n ▸ Finset.mem_univ j
    simp only [Finset.mem_insert, Finset.mem_singleton] at m
    have jq : j = a := by
      rcases m with r | r | r | r | r
      · exact absurd r jp
      · exact r
      · exact absurd r jb
      · exact absurd r jc
      · exact absurd r jd
    rw [jq] at zj lj
    have L := lv_le h _ lz
    have Lq := lv_le a _ lj
    have usep : ∀ y : ℝ, z h < y → y < v {h, a} - z a → y ≤ lv v h + Ex v h {h, a, c} →
        y ≤ (v {h, a} + v {h, d} - v {a, d}) / 2 → ∃ x ∈ K ∪ VNM.core v, VNM.Dominates v x z := by
      intro y y1 y2 y3 y4
      obtain ⟨P, m, e1, e2, e5⟩ := W1 y (by linarith) y3
      have mc : P ∈ WC v h a b c d := ⟨m, show v {a, d} ≤ P a + P d by rw [e2, e5]; linarith⟩
      exact ⟨P, Or.inl (s1 mc), dom_pair ha (by rw [e1, e2]; linarith) (by rw [e1]; linarith)
        (by rw [e2]; linarith)⟩
    have useq : ∀ y : ℝ, z a < y → y < v {h, a} - z h → y ≤ lv v a + Ex v a {a, h, c'} →
        y ≤ (v {h, a} + v {a, d} - v {h, d}) / 2 → ∃ x ∈ K ∪ VNM.core v, VNM.Dominates v x z := by
      intro y y1 y2 y3 y4
      obtain ⟨P, m, e1, e2, e5⟩ := W2 y (by linarith) y3
      rw [qp] at e2
      have mc : P ∈ WC v a h b' c' d := ⟨m, show v {h, d} ≤ P h + P d by rw [e2, e5]; linarith⟩
      refine ⟨P, Or.inl (s2 mc), dom_pair (Ne.symm ha) ?_ (by rw [e1]; linarith)
        (by rw [e2]; linarith)⟩
      rw [qp, e1, e2]; linarith
    by_cases tq : Thr v a h (z a)
    · have zq := TL' (z a) tq
      obtain ⟨y, y1, y2⟩ := exists_between
        (lt_min (show z h < v {h, a} - z a by linarith) ze)
      have a1 := y2.trans_le (min_le_left _ _)
      have a2 := y2.trans_le (min_le_right _ _)
      exact usep y y1 a1 a2.le (by linarith)
    · have zq : z a < lv v a + Ex v a {a, h, c'} := by
        refine not_le.1 fun a' => tq (thrTwo H T' h1a z h ha lj (Or.inr (Or.inr a')))
      obtain ⟨y, y1, y2⟩ := exists_between
        (show max (z h) (v {h, a} - (lv v a + Ex v a {a, h, c'})) <
            min (v {h, a} - z a) (lv v h + Ex v h {h, a, c}) from
          max_lt (lt_min (by linarith) ze) (lt_min (by linarith) (by linarith)))
      have b1 := (le_max_left _ _).trans_lt y1
      have b2 := (le_max_right _ _).trans_lt y1
      have a1 := y2.trans_le (min_le_left _ _)
      have a2 := y2.trans_le (min_le_right _ _)
      by_cases c1 : y ≤ (v {h, a} + v {h, d} - v {a, d}) / 2
      · exact usep y b1 a1 a2.le c1
      · exact useq (v {h, a} - y) (by linarith) (by linarith) (by linarith) (by linarith)
  · -- (B2)
    intro S Sc hS z hz zK _ P2 lz _ ns
    have z0 : ∀ i, 0 ≤ z i := fun i => by have := hz.2 i; rwa [H.single] at this
    have zs : z h + z a + z b + z c + z d = 1 := by rw [← sum5 z n, hz.1, H.univ]
    have L := lv_le h _ (lz h)
    have uns : (S = {h, a, b} ∨ S = {h, a, c}) ∧ z h - lv v h + (z h + z a - v {h, a}) < e := by
      by_contra cn
      apply ns
      have tm : ∀ x y : Fin 5, [h, x, y].Nodup → ({h, x, y} : Finset (Fin 5)) ∈ tri h :=
        fun x y => tri_mem h x y
      have d0 : fv v h ≤ lv v h := le_max_left _ _
      have le1 : ∀ U ∈ tri h, Ex v h U ≤ 3 * (lv v h - fv v h) := by
        intro U hU
        by_cases w1 : 0 < Ex v h U
        · rcases T.only U hU w1 with r | r
          · rw [r, Eab]
          · rw [r, ← he]; exact eD
        · linarith [not_lt.1 w1]
      have good : ∀ U ∈ tri h, ∀ U' ∈ tri h, ¬ (0 < Ex v h U ∧ 0 < Ex v h U') →
          Ex v h U + Ex v h U' ≤ 3 * (lv v h - fv v h) := by
        intro U hU U' hU' nb
        by_cases w1 : 0 < Ex v h U
        · have : Ex v h U' ≤ 0 := not_lt.1 fun w2 => nb ⟨w1, w2⟩
          linarith [le1 U hU]
        · linarith [le1 U' hU', not_lt.1 w1]
      have both : ∀ U ∈ tri h, ∀ U' ∈ tri h, U ≠ U' → 0 < Ex v h U → 0 < Ex v h U' →
          (U = {h, a, b} ∧ U' = {h, a, c}) ∨ (U = {h, a, c} ∧ U' = {h, a, b}) := by
        intro U hU U' hU' ne w1 w2
        rcases T.only U hU w1 with r | r <;> rcases T.only U' hU' w2 with r' | r'
        · exact absurd (r.trans r'.symm) ne
        · exact Or.inl ⟨r, r'⟩
        · exact Or.inr ⟨r, r'⟩
        · exact absurd (r.trans r'.symm) ne
      have aab : a ∈ ({h, a, b} : Finset (Fin 5)) := by simp
      have aac : a ∈ ({h, a, c} : Finset (Fin 5)) := by simp
      refine safe_of_excess h1 z (lz h) S Sc hS (fun j k x o nn Se => ?_)
        (fun j k x o nn Se => ?_) (fun j k x o nn Se => ?_)
      all_goals
        have nn0 := nn
        simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
          not_false_eq_true, and_true] at nn0
        obtain ⟨⟨hj, hk, hx, ho⟩, ⟨jk, jx, jo⟩, ⟨kx, ko⟩, xo⟩ := nn0
      · have m1 := tm j k (by simp [hj, hk, jk])
        have m2 := tm x o (by simp [hx, ho, xo])
        have := good _ m1 _ m2 fun ⟨w1, w2⟩ => by
          have ne : ({h, j, k} : Finset (Fin 5)) ≠ {h, x, o} := by
            intro c'
            have : j ∈ ({h, x, o} : Finset (Fin 5)) := by rw [← c']; simp
            simp [Ne.symm hj, jx, jo] at this
          have am : a ∈ ({h, j, k} : Finset (Fin 5)) ∧ a ∈ ({h, x, o} : Finset (Fin 5)) := by
            rcases both _ m1 _ m2 ne w1 w2 with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> rw [r1, r2]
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
        by_cases w1 : 0 < Ex v h {h, j, k} ∧ 0 < Ex v h {h, j, o}
        swap
        · have := good _ m1 _ m2 w1
          linarith
        have ne : ({h, j, k} : Finset (Fin 5)) ≠ {h, j, o} := by
          intro c'
          have : k ∈ ({h, j, o} : Finset (Fin 5)) := by rw [← c']; simp
          simp [Ne.symm hk, Ne.symm jk, ko] at this
        have cases := both _ m1 _ m2 ne w1.1 w1.2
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
        have := good _ m1 _ m2 fun ⟨w1, w2⟩ => by
          have ne : ({h, j, x} : Finset (Fin 5)) ≠ {h, k, o} := by
            intro c'
            have : j ∈ ({h, k, o} : Finset (Fin 5)) := by rw [← c']; simp
            simp [Ne.symm hj, jk, jo] at this
          have am : a ∈ ({h, j, x} : Finset (Fin 5)) ∧ a ∈ ({h, k, o} : Finset (Fin 5)) := by
            rcases both _ m1 _ m2 ne w1 w2 with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> rw [r1, r2]
            · exact ⟨aab, aac⟩
            · exact ⟨aac, aab⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, Ne.symm ha, false_or] at am
          rcases am with ⟨r1 | r1, r2 | r2⟩
          · exact jk (r1.symm.trans r2)
          · exact jo (r1.symm.trans r2)
          · exact kx (r2.symm.trans r1)
          · exact xo (r1.symm.trans r2)
        linarith
    obtain ⟨-, lt⟩ := uns
    by_cases cdir : v {a, d} + z h ≤ z a + v {h, d}
    · obtain ⟨x, hx, dm⟩ := B2a z hz P2 (lz h) (by rw [← he]; exact lt) cdir
        (fun a' => zK (s1 a'))
      exact ⟨x, Or.inl (s1 hx), dm⟩
    · have cd' := not_le.1 cdir
      obtain ⟨x, hx, dm⟩ := B2b z hz P2 (lz a)
        (by rw [qp, add_comm (z a) (z h)]; linarith) (by linarith) (fun a' => zK (s2 a'))
      exact ⟨x, Or.inl (s2 hx), dm⟩
  · -- (B3)
    intro t th z _ _ _ lz _ _ _ a'
    have a1 := h1 t th.symm
    have L := lv_le h _ (lz h)
    rw [Finset.pair_comm] at a'
    linarith

/-- The joint couple with H1 at `p` and `q` only. -/
theorem external_joint2 (H : Game v) (h5 : H5 v) {p q b c b' c' d : Fin 5}
    (T : TwoBad v p q b c d) (T' : TwoBad v q p b' c' d) (h1p : Arm v p (lv v p)) (h1q : Arm v q (lv v q))
    (J0 : v {p, q} < (lv v p + Ex v p {p, q, c}) + (lv v q + Ex v q {q, p, c'}))
    (Kh : Fin 5 → Set (Fin 5 → ℝ)) (Kp : Kh p = kJ v p q b c b' c' d)
    (Kq : Kh q = kJ v p q b c b' c' d) (P : ∀ h, h ≠ p → h ≠ q → Props v h (Kh h)) :
    ∀ z ∈ VNM.imputations v, z ∉ VNM.core v ∪ ⋃ h, Kh h →
      ∃ x ∈ VNM.core v ∪ ⋃ h, Kh h, VNM.Dominates v x z := by
  have sub : ∀ h, Kh h ⊆ VNM.core v ∪ ⋃ h, Kh h := fun h x hx =>
    Or.inr (Set.mem_iUnion.2 ⟨h, hx⟩)
  have out : ∀ h (z : Fin 5 → ℝ), z ∉ VNM.core v ∪ ⋃ h, Kh h → z ∉ Kh h ∧ z ∉ VNM.core v :=
    fun h z n => ⟨fun c => n (sub h c), fun c => n (Or.inl c)⟩
  have n := T.nodup
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n
  obtain ⟨⟨pq, -, -, pd⟩, ⟨-, -, qd⟩, -⟩ := n
  -- the properties of every player, with its thresholds
  have all : ∀ h, PropsT v h (Kh h)
      (fun j t => Thr v h j t ∨ (j = d ∧ (h = p ∨ h = q))) := by
    intro h
    by_cases hp : h = p
    · have A := propsJ2 H T T' h1p h1q J0 (kJ v p q b c b' c' d)
        (fun x m => Or.inl (Or.inl (Or.inl m))) (fun x m => Or.inl (Or.inl (Or.inr m)))
        (fun x m => Or.inl (Or.inr m))
      rw [hp, Kp]
      exact ⟨A.L, fun j jh z hz a b c l l' nt => A.B1 j jh z hz a b c l l'
        (fun q' => nt (q'.imp id fun e => ⟨e, Or.inl rfl⟩)), A.B2, A.B3⟩
    by_cases hq : h = q
    · have J0' : v {q, p} < (lv v q + Ex v q {q, p, c'}) + (lv v p + Ex v p {p, q, c}) := by
        rw [Finset.pair_comm, add_comm]; exact J0
      have A := propsJ2 H T' T h1q h1p J0' (kJ v p q b c b' c' d)
        (fun x m => Or.inl (Or.inl (Or.inr m))) (fun x m => Or.inl (Or.inl (Or.inl m)))
        (fun x m => Or.inr m)
      rw [hq, Kq]
      exact ⟨A.L, fun j jh z hz a b c l l' nt => A.B1 j jh z hz a b c l l'
        (fun q' => nt (q'.imp id fun e => ⟨e, Or.inr rfl⟩)), A.B2, A.B3⟩
    · have A := P h hp hq
      exact ⟨A.L, fun j jh z hz a b c l _ nt => A.B1 j jh z hz a b c l
        (fun q' => nt (Or.inl q')), A.B2, A.B3⟩
  refine gluingT H h5 (fun h j t => Thr v h j t ∨ (j = d ∧ (h = p ∨ h = q))) ?_ _ Kh
    (fun x hx => Or.inl hx) sub ?_ ?_ ?_ ?_
  · -- core points for two players above their thresholds
    intro i j z ij li lj ti tj hlt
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
  · intro h z hz n l
    exact (all h).L z hz (out h z n).1 (out h z n).2 l
  · intro h j hj z hz n a b c e
    exact (all h).B1 j hj z hz (out h z n).1 (out h z n).2 a b c e
  · intro h S c m z hz n p l s ns
    exact (all h).B2 S c m z hz (out h z n).1 (out h z n).2 p l s ns
  · intro h t ht z hz n l p q r s
    obtain ⟨x, hx, d⟩ := (all h).B3 t ht z hz (out h z n).1 (out h z n).2 l p q r s
    exact ⟨x, hx.elim (fun c => sub h c) (fun c => Or.inl c), d⟩

/-- **External side, one joint couple `p, q` of two-bad players**: cut pieces for the couple,
`IsPieces` for the other three. -/
theorem h5_external_one_joint (H : Game v) (h5 : H5 v) {p q b c b' c' d : Fin 5}
    (T : TwoBad v p q b c d) (T' : TwoBad v q p b' c' d)
    (h1p : Arm v p (lv v p)) (h1q : Arm v q (lv v q))
    (J0 : v {p, q} < (lv v p + Ex v p {p, q, c}) + (lv v q + Ex v q {q, p, c'}))
    (Kh : Fin 5 → Set (Fin 5 → ℝ)) (Kp : Kh p = kJ v p q b c b' c' d)
    (Kq : Kh q = kJ v p q b c b' c' d) (P : ∀ h, h ≠ p → h ≠ q → IsPieces v h (Kh h)) :
    ∀ z ∈ VNM.imputations v, z ∉ VNM.core v ∪ ⋃ h, Kh h →
      ∃ x ∈ VNM.core v ∪ ⋃ h, Kh h, VNM.Dominates v x z :=
  external_joint2 H h5 T T' h1p h1q J0 Kh Kp Kq
    fun h hp hq => props_of_pieces H h5 (P h hp hq)

end VNM.Tops

#print axioms VNM.Tops.h5_external_one_joint
