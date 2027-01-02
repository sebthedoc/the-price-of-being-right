import TypeM5

/-!
# H and Z_p ([20]): the extra piece of a player with `v(hp) > m_p + l_h`

Each type's pieces serve without H1 the states where a couple row fails (`Weak`); the sets `Zp`
serve the rest. Own-piece stability [24] for the union.
-/

open Finset

namespace VNM.Tops

variable {v : Finset (Fin 5) → ℝ}

/-- The couple entries of `c_h(j)` are at most `t`. -/
def Cpl (v : Finset (Fin 5) → ℝ) (h j : Fin 5) (t : ℝ) : Prop :=
  ∀ U U' : Finset (Fin 5), U.card = 3 → h ∈ U → U'.card = 3 → h ∈ U' → Couple h j U U' →
    Lev v h (-X v h U) ∨ Lev v h (-X v h U') ∨
      X v h U + X v h U' + (∑ u ∈ Finset.univ.erase h, v {h, u} - 1) ≤ t

/-- The couple rows (y1), (y2), (y3) of `h` at `S` hold at `z`. -/
def CRows (v : Finset (Fin 5) → ℝ) (h : Fin 5) (S : Finset (Fin 5)) (z : Fin 5 → ℝ) : Prop :=
  (∀ j k a o : Fin 5, [h, j, k, a, o].Nodup → S = {h, j, k} →
    Ex v h {h, j, k} + Ex v h {h, a, o} ≤ 3 * (lv v h - fv v h) + (z h - lv v h)) ∧
  (∀ j k a o : Fin 5, [h, j, k, a, o].Nodup → S = {h, j, k} →
    Ex v h {h, j, k} + Ex v h {h, j, o} ≤
      3 * (lv v h - fv v h) + (z h - lv v h) + (z h + z j - v {h, j})) ∧
  (∀ j k a o : Fin 5, [h, j, k, a, o].Nodup → S = {h, j, k} →
    Ex v h {h, j, a} + Ex v h {h, k, o} ≤ 3 * (lv v h - fv v h) + (z h - lv v h))

/-- What a type's pieces do without H1. -/
structure Weak (v : Finset (Fin 5) → ℝ) (h : Fin 5) (Kh : Set (Fin 5 → ℝ)) : Prop where
  L : ∀ z ∈ VNM.imputations v, z ∉ Kh → z ∉ VNM.core v → ¬ Lev v h (z h) →
    ∃ x ∈ Kh ∪ VNM.core v, VNM.Dominates v x z
  B1 : ∀ j : Fin 5, j ≠ h → ∀ z ∈ VNM.imputations v, z ∉ Kh → z ∉ VNM.core v →
    z h + z j < v {h, j} → Lev v h (z h) → ¬ Cpl v h j (z h) →
    ∃ x ∈ Kh ∪ VNM.core v, VNM.Dominates v x z
  B2 : ∀ S : Finset (Fin 5), S.card = 3 → h ∈ S → ∀ z ∈ VNM.imputations v, z ∉ Kh →
    z ∉ VNM.core v → (∀ p q : Fin 5, p ≠ q → v {p, q} ≤ z p + z q) → (∀ i, Lev v i (z i)) →
    ∑ i ∈ S, z i < v S → ¬ CRows v h S z → ∃ x ∈ Kh ∪ VNM.core v, VNM.Dominates v x z

/-- A point that holds the pairs `hj` and the triples through `h`: the core and every `Zp`. -/
def Hi (v : Finset (Fin 5) → ℝ) (h : Fin 5) : Set (Fin 5 → ℝ) :=
  {x | x ∈ VNM.imputations v ∧ (∀ j, h ≠ j → v {h, j} ≤ x h + x j) ∧
    ∀ i j : Fin 5, [h, i, j].Nodup → v {h, i, j} ≤ x h + x i + x j}

theorem core_hi {h : Fin 5} {x : Fin 5 → ℝ} (q : x ∈ VNM.core v) : x ∈ Hi v h := by
  refine ⟨q.1, fun j hj => ?_, fun i j n => ?_⟩
  · have := q.2 {h, j}; rwa [Finset.sum_pair hj] at this
  · have := q.2 {h, i, j}; rwa [sum3 x h i j n] at this

theorem high_level (H : Game v) {x : Fin 5 → ℝ} {h : Fin 5} (hx : x ∈ Hi v h) :
    lv v h ≤ x h := by
  have s1 : ∑ i, x i = 1 := by rw [hx.1.1, H.univ]
  have sp : ∑ i ∈ Finset.univ.erase h, x i = 1 - x h := by
    have := Finset.sum_erase_add Finset.univ x (Finset.mem_univ h)
    linarith
  have c : (Finset.univ.erase h).card = 4 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl
  have pair : ∀ j, j ≠ h → v {h, j} ≤ x h + x j := fun j hj => hx.2.1 j hj.symm
  refine lv_le h _ ⟨?_, fun a b ha hb ab => ?_⟩
  · have s : ∑ j ∈ Finset.univ.erase h, v {h, j} ≤ ∑ j ∈ Finset.univ.erase h, (x h + x j) :=
      Finset.sum_le_sum fun j hj => pair j (Finset.ne_of_mem_erase hj)
    rw [Finset.sum_add_distrib, Finset.sum_const, c, nsmul_eq_mul, Nat.cast_ofNat, sp] at s
    linarith
  · have p := pair a ha
    have q := pair b hb
    have key : ∀ h a b : Fin 5, a ≠ h → b ≠ h → a ≠ b →
        ∃ s t : Fin 5, [h, s, t].Nodup ∧ Finset.univ \ {a, b} = {h, s, t} ∧
          [h, a, b, s, t].Nodup := by decide +kernel
    obtain ⟨s, t, n3, e, n5⟩ := key h a b ha hb ab
    have U := hx.2.2 s t n3
    have tot := sum5 x n5
    rw [e]
    linarith

/-- (I1) with the dominators taken from `Hi`. -/
def OwnHi (v : Finset (Fin 5) → ℝ) (h : Fin 5) (Kh : Set (Fin 5 → ℝ)) : Prop :=
  ∀ x ∈ Hi v h ∪ Kh, ∀ y ∈ Kh, ∀ S : Finset (Fin 5),
    (S ∈ bads v h ∨ (y h < lv v h ∧ ∃ j, j ≠ h ∧ S = {h, j})) →
    ∑ i ∈ S, x i ≤ v S → ¬ ∀ i ∈ S, y i < x i

/-! ## The types without H1 -/

/-- Type H: no bad triple. -/
theorem weakG (H : Game v) {h s : Fin 5} (hs : h ≠ s) (g : ∀ U ∈ tri h, Ex v h U ≤ 0) :
    Weak v h (Seg' v h s) := by
  have mem : ∀ W : Finset (Fin 5), W.card = 3 → h ∈ W → Ex v h W ≤ 0 := fun W a b => by
    refine g W ?_
    simp only [tri, Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨⟨Finset.subset_univ _, a⟩, b⟩
  refine ⟨fun z hz zK _ nl => segment_L H hs g z hz zK nl,
    fun j _ z _ _ _ _ _ nc => absurd (fun U U' c m _ _ _ => ?_) nc,
    fun S _ _ z _ _ _ P2 l _ nr => absurd ?_ nr⟩
  · exact Or.inl (lev_of_good (mem U c m))
  have L := lv_le h _ (l h)
  have d : fv v h ≤ lv v h := le_max_left _ _
  have le : ∀ s t : Fin 5, [h, s, t].Nodup → Ex v h {h, s, t} ≤ 0 := fun s t m =>
    g _ (tri_mem h s t m)
  refine ⟨fun j k a o n _ => ?_, fun j k a o n _ => ?_, fun j k a o n _ => ?_⟩
  all_goals
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true] at n
    obtain ⟨⟨hj, hk, ha, ho⟩, ⟨jk, ja, jo⟩, ⟨ka, ko⟩, ao⟩ := n
  · linarith [le j k (by simp [hj, hk, jk]), le a o (by simp [ha, ho, ao])]
  · have := P2 h j hj
    linarith [le j k (by simp [hj, hk, jk]), le j o (by simp [hj, ho, jo])]
  · linarith [le j a (by simp [hj, ha, ja]), le k o (by simp [hk, ho, ko])]

/-- Type A. -/
theorem weakA (H : Game v) {h a b c d : Fin 5} (A : TypeA v h a b c d) :
    Weak v h (ArmA v h a b c d) := by
  have one : OneBad v h := fun U hU U' hU' p q => (A.only U hU p).trans (A.only U' hU' q).symm
  have mem : ∀ W : Finset (Fin 5), W.card = 3 → h ∈ W → W ∈ tri h := fun W x y => by
    simp only [tri, Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨⟨Finset.subset_univ _, x⟩, y⟩
  refine ⟨fun z hz zK _ nl => arm_L H A z hz zK nl,
    fun j _ z _ _ _ _ _ nc => absurd (fun U U' c m c' m' cp => ?_) nc,
    fun S _ _ z _ _ _ P2 l _ nr => absurd ?_ nr⟩
  · by_cases b : 0 < Ex v h U
    · have g : Ex v h U' ≤ 0 :=
        not_lt.1 fun q => cp.1 (one _ (mem U c m) _ (mem U' c' m') b q)
      exact Or.inr (Or.inl (lev_of_good g))
    · exact Or.inl (lev_of_good (not_lt.1 b))
  have L := lv_le h _ (l h)
  have d : fv v h ≤ lv v h := le_max_left _ _
  have D := worst_excess h _ (mem {h, a, b} (by
      have n := A.nodup
      simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
        not_false_eq_true, and_true] at n
      rw [Finset.card_insert_of_notMem (by simp [n.1.1, n.1.2.1]), Finset.card_pair n.2.1.1])
    (by simp)) (fun U hU => by
      by_cases q : 0 < Ex v h U
      · rw [A.only U hU q]
      · exact le_trans (not_lt.1 q) A.bad.le) A.bad
  have two : ∀ U ∈ tri h, ∀ U' ∈ tri h, U ≠ U' →
      Ex v h U + Ex v h U' ≤ 3 * (lv v h - fv v h) := by
    intro U hU U' hU' ne
    have e : ∀ W ∈ tri h, Ex v h W ≤ 3 * (lv v h - fv v h) := fun W hW => by
      by_cases q : 0 < Ex v h W
      · rw [A.only W hW q, D]
      · linarith [not_lt.1 q]
    by_cases q : 0 < Ex v h U
    · have : Ex v h U' ≤ 0 := not_lt.1 fun q' => ne (one U hU U' hU' q q')
      linarith [e U hU]
    · linarith [e U' hU', not_lt.1 q]
  have ne : ∀ (s t p q x : Fin 5), x ∈ ({h, s, t} : Finset (Fin 5)) →
      x ∉ ({h, p, q} : Finset (Fin 5)) → ({h, s, t} : Finset (Fin 5)) ≠ {h, p, q} :=
    fun _ _ _ _ x m nm e => nm (e ▸ m)
  refine ⟨fun j k a' o n _ => ?_, fun j k a' o n _ => ?_, fun j k a' o n _ => ?_⟩
  all_goals
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true] at n
    obtain ⟨⟨hj, hk, ha, ho⟩, ⟨jk, ja, jo⟩, ⟨ka, ko⟩, ao⟩ := n
  · have := two _ (tri_mem h j k (by simp [hj, hk, jk])) _ (tri_mem h a' o (by simp [ha, ho, ao]))
      (ne _ _ _ _ j (by simp) (by simp [Ne.symm hj, ja, jo]))
    linarith
  · have := two _ (tri_mem h j k (by simp [hj, hk, jk])) _ (tri_mem h j o (by simp [hj, ho, jo]))
      (ne _ _ _ _ k (by simp) (by simp [Ne.symm hk, Ne.symm jk, ko]))
    have := P2 h j hj
    linarith
  · have := two _ (tri_mem h j a' (by simp [hj, ha, ja])) _ (tri_mem h k o (by simp [hk, ho, ko]))
      (ne _ _ _ _ j (by simp) (by simp [Ne.symm hj, jk, jo]))
    linarith

set_option maxHeartbeats 4000000 in
theorem weakTwo (H : Game v) {h a b c d : Fin 5} (T : TwoBad v h a b c d)
    : Weak v h (K2 v h a b c d) := by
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
  -- a point of `W`
  have mW : ∀ k al : ℝ, 0 ≤ k → k ≤ e → 0 ≤ al → al ≤ e - k →
      ∃ P ∈ K2 v h a b c d, P h = lv v h + k ∧ P a = v {h, a} + al - (lv v h + k) ∧
        P b = v {h, b} + (3 * (lv v h - fv v h) + (3 * k - e - al) / 2) - (lv v h + k) ∧
        P c = v {h, c} + (3 * k + e - al) / 2 - (lv v h + k) ∧
        P d = v {h, d} - (lv v h + k) := by
    intro k al k0 ke al0 ale
    obtain ⟨e1, e2, e3, e4, e5⟩ := pt_vals n (lv v h + k) (v {h, a} + al - (lv v h + k))
      (v {h, b} + (3 * (lv v h - fv v h) + (3 * k - e - al) / 2) - (lv v h + k))
      (v {h, c} + (3 * k + e - al) / 2 - (lv v h + k)) (v {h, d} - (lv v h + k))
    have lv0 : 0 ≤ lv v h := by linarith
    refine ⟨_, Or.inl (Or.inl (Or.inl (Or.inl ⟨imp_of H n _ (by rw [e1, e2, e3, e4, e5]; linarith)
      (by rw [e1]; linarith) (by rw [e2]; linarith) (by rw [e3]; linarith)
      (by rw [e4]; linarith) (by rw [e5]; linarith), k, al, k0, by rw [← he]; exact ke, al0,
      by rw [← he]; exact ale, e1, by rw [e5, e1], by rw [e2, e1], by rw [e3, e1, ← he],
      by rw [e4, e1, ← he]⟩))), e1, e2, e3, e4, e5⟩
  refine ⟨fun z hz zK _ nl => lower_L H T z hz zK nl, ?_, ?_⟩
  · -- (B1)
    intro j jh z hz _ _ zj lz nt
    have z0 : ∀ i, 0 ≤ z i := fun i => by have := hz.2 i; rwa [H.single] at this
    have L := lv_le h _ lz
    have thr : j = b ∨ j = c ∨ lv v h + e ≤ z h → Cpl v h j (z h) := by
      intro cnd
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
      -- the couple is `hab`, `hac`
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
    have jb : j ≠ b := fun q => nt (thr (Or.inl q))
    have jc : j ≠ c := fun q => nt (thr (Or.inr (Or.inl q)))
    have ze : z h < lv v h + e := not_le.1 fun q => nt (thr (Or.inr (Or.inr q)))
    have m : j ∈ ({h, a, b, c, d} : Finset (Fin 5)) := univ5 n ▸ Finset.mem_univ j
    simp only [Finset.mem_insert, Finset.mem_singleton] at m
    rcases m with r | r | r | r | r
    · exact absurd r jh
    · rw [r] at zj
      obtain ⟨x, x1, x2⟩ := exists_between
        (lt_min ze (show z h < v {h, a} - z a by linarith))
      have y1 := x2.trans_le (min_le_left _ _)
      have y2 := x2.trans_le (min_le_right _ _)
      obtain ⟨P, m, e1, e2, -⟩ := mW (x - lv v h) 0 (by linarith) (by linarith) le_rfl
        (by linarith)
      exact ⟨P, Or.inl m, dom_pair ha (by rw [e1, e2]; linarith) (by rw [e1]; linarith)
        (by rw [e2]; linarith)⟩
    · exact absurd r jb
    · exact absurd r jc
    · rw [r] at zj
      obtain ⟨x, x1, x2⟩ := exists_between
        (lt_min ze (show z h < v {h, d} - z d by linarith))
      have y1 := x2.trans_le (min_le_left _ _)
      have y2 := x2.trans_le (min_le_right _ _)
      obtain ⟨P, m, e1, -, -, -, e5⟩ := mW (x - lv v h) 0 (by linarith) (by linarith) le_rfl
        (by linarith)
      exact ⟨P, Or.inl m, dom_pair hd (by rw [e1, e5]; linarith) (by rw [e1]; linarith)
        (by rw [e5]; linarith)⟩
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
    -- the dominating point of `W`
    obtain ⟨-, lt⟩ := uns
    obtain ⟨k0, hk0⟩ : ∃ w, w = z h - lv v h := ⟨_, rfl⟩
    obtain ⟨sa, hsa⟩ : ∃ w, w = z h + z a - v {h, a} := ⟨_, rfl⟩
    obtain ⟨sb, hsb⟩ : ∃ w, w = z h + z b - v {h, b} := ⟨_, rfl⟩
    obtain ⟨sc, hsc⟩ : ∃ w, w = z h + z c - v {h, c} := ⟨_, rfl⟩
    obtain ⟨sd, hsd⟩ : ∃ w, w = z h + z d - v {h, d} := ⟨_, rfl⟩
    have sa0 : 0 ≤ sa := by rw [hsa]; linarith [P2 h a ha]
    have sb0 : 0 ≤ sb := by rw [hsb]; linarith [P2 h b hb]
    have sc0 : 0 ≤ sc := by rw [hsc]; linarith [P2 h c hc]
    have sd0 : 0 ≤ sd := by rw [hsd]; linarith [P2 h d hd]
    have k00 : 0 ≤ k0 := by linarith
    have lt' : k0 + sa < e := by rw [hk0, hsa]; exact lt
    have total : sa + sb + sc + sd = 3 * (lv v h - fv v h) + 3 * k0 := by linarith
    obtain ⟨Bb, hBb⟩ : ∃ w, w = 3 * (lv v h - fv v h) + (3 * k0 - e - sa) / 2 - sb := ⟨_, rfl⟩
    obtain ⟨Bc, hBc⟩ : ∃ w, w = (3 * k0 + e - sa) / 2 - sc := ⟨_, rfl⟩
    have sumB : Bb + Bc = sd := by linarith
    have pos : ∀ B : ℝ, 0 < B → ∃ eta : ℝ, 0 < eta ∧ 3 * eta ≤ e - k0 - sa ∧ 3 * eta < B := by
      intro B B0
      obtain ⟨y, y1, y2⟩ := exists_between
        (lt_min (show (0:ℝ) < (e - k0 - sa) / 3 by linarith) (show (0:ℝ) < B / 3 by linarith))
      have a1 := y2.trans_le (min_le_left _ _)
      have a2 := y2.trans_le (min_le_right _ _)
      exact ⟨y, y1, by linarith, by linarith⟩
    by_cases pb : 0 < Bb
    · obtain ⟨eta, eta0, eta1, eta2⟩ := pos Bb pb
      obtain ⟨P, m, e1, e2, e3, -, -⟩ := mW (k0 + eta) (sa + 2 * eta) (by linarith)
        (by linarith) (by linarith) (by linarith)
      refine ⟨P, Or.inl m, dom_triple nab ?_ ?_ ?_ ?_⟩
      · rw [e1, e2, e3]; linarith
      · rw [e1]; linarith
      · rw [e2]; linarith
      · rw [e3]; linarith
    by_cases pc : 0 < Bc
    · obtain ⟨eta, eta0, eta1, eta2⟩ := pos Bc pc
      obtain ⟨P, m, e1, e2, -, e4, -⟩ := mW (k0 + eta) (sa + 2 * eta) (by linarith)
        (by linarith) (by linarith) (by linarith)
      refine ⟨P, Or.inl m, dom_triple nac ?_ ?_ ?_ ?_⟩
      · rw [e1, e2, e4]; linarith
      · rw [e1]; linarith
      · rw [e2]; linarith
      · rw [e4]; linarith
    exfalso
    apply zK
    have eb : Bb = 0 := by linarith [not_lt.1 pb, not_lt.1 pc]
    have ec : Bc = 0 := by linarith [not_lt.1 pb, not_lt.1 pc]
    have ed : sd = 0 := by linarith
    refine Or.inl (Or.inl (Or.inl (Or.inl ⟨hz, k0, sa, k00, by rw [← he]; linarith, sa0,
      by rw [← he]; linarith, by linarith, by linarith, by linarith, ?_, ?_⟩)))
    · rw [← he]; linarith
    · rw [← he]; linarith

set_option maxHeartbeats 2000000 in
theorem weakK (H : Game v) {h a b c d : Fin 5} (T : TypeK v h a b c d)
    : Weak v h (KK v h a b c d) := by
  have N := knums H T
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have D := N.D
  have Eab := N.Eab
  have Ecd := N.Ecd
  have f := N.f
  have rD := N.rD
  have Eac := N.Eac
  have Ead := N.Ead
  have Ebc := N.Ebc
  have Ebd := N.Ebd
  -- at or above `g + E_cd` every triple is safe
  have big : ∀ U U' : Finset (Fin 5), U ∈ tri h → U' ∈ tri h → U ≠ U' → 0 < Ex v h U →
      0 < Ex v h U' → Ex v h U + Ex v h U' = Ex v h {h, a, b} + Ex v h {h, c, d} := by
    intro U U' m m' ne p p'
    rcases T.only U m p with rfl | rfl <;> rcases T.only U' m' p' with rfl | rfl
    · exact absurd rfl ne
    · rfl
    · exact add_comm _ _
    · exact absurd rfl ne
  have le_D : ∀ U ∈ tri h, Ex v h U ≤ Ex v h {h, a, b} := T.worst.max
  refine ⟨fun z hz zK _ nl => lower_K H T z hz zK nl, ?_, ?_⟩
  · -- (B1)
    intro j jh z hz zK _ zj lz nt
    have z0 : ∀ i, 0 ≤ z i := fun i => by have := hz.2 i; rwa [H.single] at this
    have L := lv_le h _ lz
    have ze : z h < lv v h + Ex v h {h, c, d} := by
      by_contra q
      refine nt (fun U U' cU mU cU' mU' cp => ?_)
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
      have s := big U U' (mem U cU mU) (mem U' cU' mU') cp.1 bU bU'
      unfold Ex at s D Eab Ecd
      unfold Ex at q
      linarith
    have m : j ∈ ({h, a, b, c, d} : Finset (Fin 5)) := univ5 n ▸ Finset.mem_univ j
    simp only [Finset.mem_insert, Finset.mem_singleton] at m
    obtain ⟨y, y1, y2⟩ := exists_between
      (lt_min ze (show z h < v {h, j} - z j by linarith))
    have y3 := y2.trans_le (min_le_left _ _)
    have y4 := y2.trans_le (min_le_right _ _)
    have zj0 := z0 j
    have fin : ∀ x ∈ ZK v h a b c d, x h = y → x j = v {h, j} - y →
        ∃ x ∈ KK v h a b c d ∪ VNM.core v, VNM.Dominates v x z := by
      intro x xm xh xj
      refine ⟨x, Or.inl (Or.inr xm), dom_pair (p := h) (q := j) (Ne.symm jh) ?_ ?_ ?_⟩
      all_goals linarith
    rcases m with r | r | r | r | r
    · exact absurd r jh
    · obtain ⟨x, xm, e1, e2, -⟩ := mem_ZK H T (y - lv v h) 0 (y - lv v h)
        (by linarith) (by linarith) le_rfl (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith)
      exact fin x xm (by linarith) (by rw [r]; linarith)
    · obtain ⟨x, xm, e1, -, e3, -⟩ := mem_ZK H T (y - lv v h) (Ex v h {h, a, b} + (y - lv v h))
        (y - lv v h) (by linarith) (by linarith) (by linarith) le_rfl (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith)
      exact fin x xm (by linarith) (by rw [r]; linarith)
    · obtain ⟨x, xm, e1, -, -, e4, -⟩ := mem_ZK H T (y - lv v h) (y - lv v h) 0
        (by linarith) (by linarith) (by linarith) (by linarith) le_rfl (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith)
      exact fin x xm (by linarith) (by rw [r]; linarith)
    · obtain ⟨x, xm, e1, -, -, -, e5⟩ := mem_ZK H T (y - lv v h) (y - lv v h) (2 * (y - lv v h))
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) le_rfl
        (by linarith) (by linarith) (by linarith) (by linarith)
      exact fin x xm (by linarith) (by rw [r]; linarith)
  · -- (B2)
    intro S Sc hS z hz zK _ P2 l _ ns
    have L := lv_le h _ (l h)
    have ze : z h < lv v h + Ex v h {h, c, d} := by
      by_contra q
      have mem : ∀ s t : Fin 5, [h, s, t].Nodup → ({h, s, t} : Finset (Fin 5)) ∈ tri h :=
        fun s t m => tri_mem h s t m
      -- any two different triples through `h` keep the sum of their excesses low
      have two : ∀ U U' : Finset (Fin 5), U ∈ tri h → U' ∈ tri h → U ≠ U' →
          Ex v h U + Ex v h U' ≤ 3 * (lv v h - fv v h) + (z h - lv v h) := by
        intro U U' m m' ne
        have a1 := le_D U m
        have a2 := le_D U' m'
        have r0 := N.r0
        by_cases p : 0 < Ex v h U
        swap
        · linarith [not_lt.1 p]
        by_cases p' : 0 < Ex v h U'
        swap
        · linarith [not_lt.1 p']
        rw [big U U' m m' ne p p']
        linarith
      have ne : ∀ (s t p q x : Fin 5), x ∈ ({h, s, t} : Finset (Fin 5)) →
          x ∉ ({h, p, q} : Finset (Fin 5)) → ({h, s, t} : Finset (Fin 5)) ≠ {h, p, q} :=
        fun _ _ _ _ x m nm e => nm (e ▸ m)
      refine ns (⟨fun j k a' o m _ => ?_,
        fun j k a' o m _ => ?_, fun j k a' o m _ => ?_⟩)
      all_goals
        simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
          not_false_eq_true, and_true] at m
        obtain ⟨⟨hj, hk, ha', ho⟩, ⟨jk, ja, jo⟩, ⟨ka, ko⟩, ao⟩ := m
      · exact two _ _ (mem j k (by simp [hj, hk, jk])) (mem a' o (by simp [ha', ho, ao]))
          (ne _ _ _ _ j (by simp) (by simp [Ne.symm hj, ja, jo]))
      · have := P2 h j hj
        have := two _ _ (mem j k (by simp [hj, hk, jk])) (mem j o (by simp [hj, ho, jo]))
          (ne _ _ _ _ k (by simp) (by simp [Ne.symm hk, Ne.symm jk, ko]))
        linarith
      · exact two _ _ (mem j a' (by simp [hj, ha', ja])) (mem k o (by simp [hk, ho, ko]))
          (ne _ _ _ _ j (by simp) (by simp [Ne.symm hj, jk, jo]))
    obtain ⟨x, xm, xd⟩ := upper_dom H T z hz zK L ze (P2 h a ha) (P2 h b hb) (P2 h c hc)
      (P2 h d hd)
    exact ⟨x, Or.inl (Or.inr xm), xd⟩

set_option maxHeartbeats 2000000 in
theorem weakM (H : Game v) {h a b c d : Fin 5} (T : TypeM v h a b c d)
    (h5a : Pn v h a ≤ v {h, a}) (h5c : Pn v h c ≤ v {h, c}) :
    Weak v h (MK v h a b c d) := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have Z := T.zdata H h5a h5c
  have N := zn H n
  have D := Z.D
  have rD := Z.rD
  have r0 := Z.r0
  have sa := Z.sa
  have sc := Z.sc
  have X1 := Z.X1
  have bac := T.bac
  have le := T.le
  -- couples of bad triples other than `(hab, hac)`
  have pairsum : ∀ U U' : Finset (Fin 5), U ∈ tri h → U' ∈ tri h → U ≠ U' → 0 < Ex v h U →
      0 < Ex v h U' →
      Ex v h U + Ex v h U' ≤ Ex v h {h, a, b} + Ex v h {h, c, d} ∨
      (U = {h, a, b} ∧ U' = {h, a, c}) ∨ (U = {h, a, c} ∧ U' = {h, a, b}) := by
    intro U U' m m' ne p p'
    rcases T.only U m p with rfl | rfl | rfl <;> rcases T.only U' m' p' with rfl | rfl | rfl
    all_goals first
      | exact absurd rfl ne
      | exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      | exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      | exact Or.inl (by linarith)
  have small : ∀ U U' : Finset (Fin 5), U ∈ tri h → U' ∈ tri h →
      ¬ (0 < Ex v h U ∧ 0 < Ex v h U') → Ex v h U + Ex v h U' ≤ Ex v h {h, a, b} := by
    intro U U' m m' nb
    have a1 := T.max U m
    have a2 := T.max U' m'
    by_cases q : 0 < Ex v h U
    · have : Ex v h U' ≤ 0 := not_lt.1 fun q' => nb ⟨q, q'⟩
      linarith
    · linarith [not_lt.1 q]
  refine ⟨fun z hz zK _ nl => ?_, ?_, ?_⟩
  · obtain ⟨x, x1, x2⟩ := lowerM_L H T.two z hz (fun q => zK (Or.inl q)) nl
    exact ⟨x, x1.elim (fun q => Or.inl (Or.inl q)) Or.inr, x2⟩
  · -- (B1)
    intro j jh z hz zK _ zj lz nt
    have z0 : ∀ i, 0 ≤ z i := fun i => by have := hz.2 i; rwa [H.single] at this
    have L := lv_le h _ lz
    have thr : (j = b ∨ j = c ∨ lv v h + Ex v h {h, a, c} ≤ z h) →
        lv v h + Ex v h {h, c, d} ≤ z h → Cpl v h j (z h) := by
      intro cnd big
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
      have fin : Ex v h U + Ex v h U' ≤ Ex v h {h, a, b} + (z h - lv v h) →
          X v h U + X v h U' + 3 * fv v h ≤ z h := fun q => by
        unfold Ex at q D
        linarith
      apply fin
      rcases pairsum U U' (mem U cU mU) (mem U' cU' mU') cp.1 bU bU' with q | q
      · linarith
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
      have sumv : Ex v h U + Ex v h U' = Ex v h {h, a, b} + Ex v h {h, a, c} := by
        rcases q with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> rw [r1, r2]
        exact add_comm _ _
      have cab : Couple h j {h, a, b} {h, a, c} := by
        rcases q with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> rw [r1, r2] at cp
        exacts [cp, symm _ _ cp]
      rcases cnd with r | r | r
      · exact absurd cab (notbc (Or.inl r))
      · exact absurd cab (notbc (Or.inr r))
      · linarith
    have m : j ∈ ({h, a, b, c, d} : Finset (Fin 5)) := univ5 n ▸ Finset.mem_univ j
    simp only [Finset.mem_insert, Finset.mem_singleton] at m
    have m' : j = a ∨ j = b ∨ j = c ∨ j = d := m.resolve_left jh
    by_cases cA : (j = a ∨ j = d) ∧ z h < lv v h + Ex v h {h, a, c}
    · obtain ⟨jj, ze⟩ := cA
      obtain ⟨y, y1, y2⟩ := exists_between
        (lt_min ze (show z h < v {h, j} - z j by linarith))
      have y3 := y2.trans_le (min_le_left _ _)
      have y4 := y2.trans_le (min_le_right _ _)
      obtain ⟨P, m, e1, e2, -, -, e5⟩ := memW H T.two (y - lv v h) 0 (by linarith)
        (by linarith) le_rfl (by linarith)
      have Pj : P j = v {h, j} - y := by
        rcases jj with rfl | rfl
        · rw [e2]; ring
        · rw [e5]; ring
      have zj0 := z0 j
      exact ⟨P, Or.inl (Or.inl m), dom_pair (p := h) (q := j) (Ne.symm jh)
        (by rw [e1, Pj]; linarith) (by rw [e1]; linarith) (by rw [Pj]; linarith)⟩
    have zr : z h < lv v h + Ex v h {h, c, d} := by
      by_contra q
      refine cA ⟨?_, not_le.1 fun q' => nt (thr (Or.inr (Or.inr q')) (not_lt.1 q))⟩
      rcases m' with r | r | r | r
      · exact Or.inl r
      · exact absurd (thr (Or.inl r) (not_lt.1 q)) nt
      · exact absurd (thr (Or.inr (Or.inl r)) (not_lt.1 q)) nt
      · exact Or.inr r
    obtain ⟨y, y1, y2⟩ := exists_between
      (lt_min zr (show z h < v {h, j} - z j by linarith))
    have y3 := y2.trans_le (min_le_left _ _)
    have y4 := y2.trans_le (min_le_right _ _)
    have zj0 := z0 j
    have bcd := T.bcd
    have gad : Ex v h {h, a, d} ≤ -Ex v h {h, a, c} := by linarith
    have gbc : Ex v h {h, b, c} ≤ 0 := by
      refine not_lt.1 fun q => ?_
      rcases T.only _ (tri_mem h b c (by simp [hb, hc, bc])) q with r | r | r
      · exact tri_ne_of_mem (x := c) (by simp) (by simp [Ne.symm hc, Ne.symm ac, Ne.symm bc]) r
      · exact tri_ne_of_mem (x := b) (by simp) (by simp [Ne.symm hb, Ne.symm ab, bc]) r
      · exact tri_ne_of_mem (x := b) (by simp) (by simp [Ne.symm hb, bc, bd]) r
    have gbd : Ex v h {h, b, d} ≤ 0 := by
      refine not_lt.1 fun q => ?_
      rcases T.only _ (tri_mem h b d (by simp [hb, hd, bd])) q with r | r | r
      · exact tri_ne_of_mem (x := d) (by simp) (by simp [Ne.symm hd, Ne.symm ad, Ne.symm bd]) r
      · exact tri_ne_of_mem (x := b) (by simp) (by simp [Ne.symm hb, Ne.symm ab, bc]) r
      · exact tri_ne_of_mem (x := b) (by simp) (by simp [Ne.symm hb, bc, bd]) r
    have fin : ∀ x ∈ ZK v h a b c d, x h = y → x j = v {h, j} - y →
        ∃ x ∈ MK v h a b c d ∪ VNM.core v, VNM.Dominates v x z := by
      intro x xm xh xj
      refine ⟨x, Or.inl (Or.inr xm), dom_pair (p := h) (q := j) (Ne.symm jh) ?_ ?_ ?_⟩
      all_goals linarith
    rcases m' with r | r | r | r
    · have big : lv v h + Ex v h {h, a, c} ≤ z h := not_lt.1 fun q => cA ⟨Or.inl r, q⟩
      obtain ⟨x, xm, e1, e2, -⟩ := mem_Z H Z (y - lv v h) 0 (y - lv v h + Ex v h {h, a, c})
        (by linarith) (by linarith) le_rfl (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith)
      exact fin x xm (by linarith) (by rw [r]; linarith)
    · obtain ⟨x, xm, e1, -, e3, -⟩ := mem_Z H Z (y - lv v h) (Ex v h {h, a, b} + (y - lv v h))
        (y - lv v h) (by linarith) (by linarith) (by linarith) le_rfl (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith)
      exact fin x xm (by linarith) (by rw [r]; linarith)
    · obtain ⟨mx, hmx⟩ : ∃ w, w = max 0 (y - lv v h + Ex v h {h, b, c}) := ⟨_, rfl⟩
      have mx0 : 0 ≤ mx := hmx ▸ le_max_left _ _
      have mx1 : y - lv v h + Ex v h {h, b, c} ≤ mx := hmx ▸ le_max_right _ _
      have mx2 : mx ≤ Ex v h {h, a, b} - Ex v h {h, a, c} := by
        rw [hmx]; exact max_le (by linarith) (by linarith)
      have mx3 : mx ≤ y - lv v h := by rw [hmx]; exact max_le (by linarith) (by linarith)
      obtain ⟨x, xm, e1, -, -, e4, -⟩ := mem_Z H Z (y - lv v h)
        (Ex v h {h, a, b} + (y - lv v h) - mx) 0
        (by linarith) (by linarith) (by linarith) (by linarith) le_rfl (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith)
      exact fin x xm (by linarith) (by rw [r]; linarith)
    · have big : lv v h + Ex v h {h, a, c} ≤ z h := not_lt.1 fun q => cA ⟨Or.inr r, q⟩
      obtain ⟨x, xm, e1, -, -, -, e5⟩ := mem_Z H Z (y - lv v h) (y - lv v h) (2 * (y - lv v h))
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) le_rfl
        (by linarith) (by linarith) (by linarith) (by linarith)
      exact fin x xm (by linarith) (by rw [r]; linarith)
  · -- (B2)
    intro S Sc hS z hz zK _ P2 lz _ ns
    have L := lv_le h _ (lz h)
    by_cases cW : z h - lv v h + (z h + z a - v {h, a}) < Ex v h {h, a, c}
    · obtain ⟨x, x1, x2⟩ := wdom H T.two z hz (fun q => zK (Or.inl q)) P2 L cW
      exact ⟨x, x1.elim (fun q => Or.inl (Or.inl q)) Or.inr, x2⟩
    have big := not_lt.1 cW
    have zr : z h < lv v h + Ex v h {h, c, d} := by
      by_contra q
      have tm : ∀ x y : Fin 5, [h, x, y].Nodup → ({h, x, y} : Finset (Fin 5)) ∈ tri h :=
        fun x y => tri_mem h x y
      -- every couple other than `(hab, hac)` is safe
      have two : ∀ U ∈ tri h, ∀ U' ∈ tri h, U ≠ U' →
          Ex v h U + Ex v h U' ≤ 3 * (lv v h - fv v h) + (z h - lv v h) ∨
          (0 < Ex v h U ∧ 0 < Ex v h U' ∧
            ((U = {h, a, b} ∧ U' = {h, a, c}) ∨ (U = {h, a, c} ∧ U' = {h, a, b}))) := by
        intro U m U' m' ne
        by_cases b' : 0 < Ex v h U ∧ 0 < Ex v h U'
        swap
        · exact Or.inl (by linarith [small U U' m m' b'])
        rcases pairsum U U' m m' ne b'.1 b'.2 with r | r
        · exact Or.inl (by linarith)
        · exact Or.inr ⟨b'.1, b'.2, r⟩
      have disj : ∀ j k x o : Fin 5, [h, j, k].Nodup → [h, x, o].Nodup → j ≠ x → j ≠ o →
          k ≠ x → k ≠ o → Ex v h {h, j, k} + Ex v h {h, x, o}
            ≤ 3 * (lv v h - fv v h) + (z h - lv v h) := by
        intro j k x o m1 m2 jx jo kx ko
        have m10 := m1
        simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
          not_false_eq_true, and_true] at m10
        obtain ⟨⟨hj, hk⟩, jk⟩ := m10
        have ne : ({h, j, k} : Finset (Fin 5)) ≠ {h, x, o} :=
          tri_ne_of_mem (x := j) (by simp) (by simp [Ne.symm hj, jx, jo])
        rcases two _ (tm j k m1) _ (tm x o m2) ne with r | ⟨-, -, r⟩
        · exact r
        have am : a ∈ ({h, j, k} : Finset (Fin 5)) ∧ a ∈ ({h, x, o} : Finset (Fin 5)) := by
          rcases r with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> rw [r1, r2] <;> simp
        simp only [Finset.mem_insert, Finset.mem_singleton, Ne.symm ha, false_or] at am
        rcases am with ⟨r1 | r1, r2 | r2⟩
        · exact absurd (r1.symm.trans r2) jx
        · exact absurd (r1.symm.trans r2) jo
        · exact absurd (r1.symm.trans r2) kx
        · exact absurd (r1.symm.trans r2) ko
      apply ns
      refine ⟨fun j k x o nn _ => ?_,
        fun j k x o nn _ => ?_, fun j k x o nn _ => ?_⟩
      all_goals
        simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
          not_false_eq_true, and_true] at nn
        obtain ⟨⟨hj, hk, hx, ho⟩, ⟨jk, jx, jo⟩, ⟨kx, ko⟩, xo⟩ := nn
      · exact disj j k x o (by simp [hj, hk, jk]) (by simp [hx, ho, xo]) jx jo kx ko
      · have P := P2 h j hj
        have ne : ({h, j, k} : Finset (Fin 5)) ≠ {h, j, o} :=
          tri_ne_of_mem (x := k) (by simp) (by simp [Ne.symm hk, Ne.symm jk, ko])
        rcases two _ (tm j k (by simp [hj, hk, jk])) _ (tm j o (by simp [hj, ho, jo])) ne with
          r | ⟨-, -, r⟩
        · linarith
        have am : a ∈ ({h, j, k} : Finset (Fin 5)) ∧ a ∈ ({h, j, o} : Finset (Fin 5)) := by
          rcases r with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> rw [r1, r2] <;> simp
        have aj : a = j := by
          simp only [Finset.mem_insert, Finset.mem_singleton, Ne.symm ha, false_or] at am
          rcases am with ⟨r1 | r1, r2 | r2⟩
          · exact r1
          · exact r1
          · exact r2
          · exact absurd (r1.symm.trans r2) ko
        have sumE : Ex v h {h, j, k} + Ex v h {h, j, o}
            = Ex v h {h, a, b} + Ex v h {h, a, c} := by
          rcases r with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> rw [r1, r2]
          exact add_comm _ _
        have sig : z h + z j - v {h, j} = z h + z a - v {h, a} := by rw [aj]
        linarith
      · exact disj j x k o (by simp [hj, hx, jx]) (by simp [hk, ho, ko]) jk jo (Ne.symm kx) xo
    have e0 : 0 ≤ z h - lv v h := by linarith
    have s0 : ∀ j, h ≠ j → 0 ≤ z h + z j - v {h, j} := fun j hj => by
      have := P2 h j hj; linarith
    have sa0 := s0 a ha
    have sb0 := s0 b hb
    have Ead : Ex v h {h, a, d} ≤ 0 := by linarith
    have Ebc : Ex v h {h, b, c} ≤ 0 := by
      refine not_lt.1 fun q => ?_
      rcases T.only _ (tri_mem h b c (by simp [hb, hc, bc])) q with r | r | r
      · exact tri_ne_of_mem (x := c) (by simp) (by simp [Ne.symm hc, Ne.symm ac, Ne.symm bc]) r
      · exact tri_ne_of_mem (x := b) (by simp) (by simp [Ne.symm hb, Ne.symm ab, bc]) r
      · exact tri_ne_of_mem (x := b) (by simp) (by simp [Ne.symm hb, bc, bd]) r
    have Ebd : Ex v h {h, b, d} ≤ 0 := by
      refine not_lt.1 fun q => ?_
      rcases T.only _ (tri_mem h b d (by simp [hb, hd, bd])) q with r | r | r
      · exact tri_ne_of_mem (x := d) (by simp) (by simp [Ne.symm hd, Ne.symm ad, Ne.symm bd]) r
      · exact tri_ne_of_mem (x := b) (by simp) (by simp [Ne.symm hb, Ne.symm ab, bc]) r
      · exact tri_ne_of_mem (x := b) (by simp) (by simp [Ne.symm hb, bc, bd]) r
    obtain ⟨x, xm, xd⟩ := Z_upper H Z z hz (fun q => zK (Or.inr q)) L zr (P2 h a ha) (P2 h b hb)
      (P2 h c hc) (P2 h d hd) (by linarith) (by linarith) (by linarith) (by linarith)
    exact ⟨x, Or.inl (Or.inr xm), xd⟩

/-! ## Own-piece stability against `Hi` (copies of the proofs of [24]) -/

theorem ownG_hi (H : Game v) {h s : Fin 5} (hs : h ≠ s) (g : ∀ U ∈ tri h, Ex v h U ≤ 0) :
    OwnHi v h (Seg' v h s) := by
  intro x hx y hy S hS le gt
  rcases hS with bad | ⟨yl, j, jh, rfl⟩
  · rw [bads, Finset.mem_filter] at bad
    exact absurd bad.2 (not_lt.2 (g _ bad.1))
  have hj : h ≠ j := (Ne.symm jh)
  rw [Finset.sum_pair hj] at le
  have gh := gt h (by simp)
  have gj := gt j (by simp)
  have lf := lv_of_good g
  have ssum : ∀ u ∈ Seg' v h s, u h + u s = v {h, s} := by
    intro u hu
    obtain ⟨c1, c2, c3, n⟩ := rest2 h s hs
    have f3 := three_f (v := v) n
    have us : u h + u s + u c1 + u c2 + u c3 = 1 := by rw [← sum5 u n, hu.1.1, H.univ]
    have n0 := n
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true] at n0
    obtain ⟨⟨-, h1, h2, h3⟩, ⟨s1, s2, s3⟩, -⟩ := n0
    have e1 := hu.2.2 c1 (Ne.symm h1) (Ne.symm s1)
    have e2 := hu.2.2 c2 (Ne.symm h2) (Ne.symm s2)
    have e3 := hu.2.2 c3 (Ne.symm h3) (Ne.symm s3)
    linarith
  by_cases js : j = s
  · subst js
    have := ssum y hy
    linarith
  have ej := hy.2.2 j jh js
  rcases hx with core | seg
  · have := high_level H core
    linarith
  · have := seg.2.2 j jh js
    linarith

theorem ownA_hi (H : Game v) {h a b c d : Fin 5} (A : TypeA v h a b c d) :
    OwnHi v h (ArmA v h a b c d) := by
  intro x hx y hy S hS le gt
  have n := A.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have n3 : [h, a, b].Nodup := by simp [ha, hb, ab]
  obtain ⟨g2, s0, sg⟩ := armNums H A
  obtain ⟨-, yc, yd, yT, ypart⟩ := hy
  -- on the arm, `x_a >= w_a - x_h`
  have arm_a : ∀ u ∈ ArmA v h a b c d, v {h, a} - u h ≤ u a := by
    intro u hu
    rcases hu.2.2.2.2 with ⟨-, -, -, q⟩ | ⟨-, q, -⟩
    · have := hu.2.2.2.1; linarith
    · linarith
  have core_abc : x ∈ Hi v h → v {h, a, b} ≤ x h + x a + x b := fun q => q.2.2 a b n3
  rcases hS with bad | ⟨yl, j, jh, rfl⟩
  · rw [bads, Finset.mem_filter] at bad
    have e := A.only S bad.1 bad.2
    subst e
    rw [sum3 x h a b n3] at le
    have g1 := gt h (by simp)
    have g2' := gt a (by simp)
    have g3 := gt b (by simp)
    linarith
  have hj : h ≠ j := (Ne.symm jh)
  rw [Finset.sum_pair hj] at le
  have gh := gt h (by simp)
  have gj := gt j (by simp)
  -- membership of `x` on the arm once it is below the level
  have below : x h < lv v h → x ∈ ArmA v h a b c d := fun q => by
    rcases hx with core | arm
    · exact absurd (high_level H core) (not_le.2 q)
    · exact arm
  have m : j ∈ ({h, a, b, c, d} : Finset (Fin 5)) := univ5 n ▸ Finset.mem_univ j
  simp only [Finset.mem_insert, Finset.mem_singleton] at m
  have ya : v {h, a} - y h ≤ y a := by
    rcases ypart with ⟨-, -, -, q⟩ | ⟨-, q, -⟩ <;> linarith
  rcases m with rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl jh
  · linarith
  · rcases le_or_gt (v {h, a} + v {h, j} - v {h, a, j}) (y h) with hi | lo
    · have : v {h, j} - y h ≤ y j := by
        rcases ypart with ⟨-, -, q, -⟩ | ⟨p, q, r⟩
        · linarith
        · linarith
      linarith
    · have yb : y j = v {h, j} - (v {h, a} + v {h, j} - v {h, a, j}) := by
        rcases ypart with ⟨p, -⟩ | ⟨-, -, q⟩
        · linarith
        · exact q
      have xs : x h < v {h, a} + v {h, j} - v {h, a, j} := by linarith
      have xa := below (xs.trans sg)
      rcases xa.2.2.2.2 with ⟨p, -⟩ | ⟨-, -, q⟩
      · linarith
      · linarith
  · have xl : x h < lv v h := by linarith
    have := (below xl).2.1
    linarith
  · have xl : x h < lv v h := by linarith
    have := (below xl).2.2.1
    linarith


/-- What [24.5] to [24.7] use of a dominator from above the level. -/
def P4 (v : Finset (Fin 5) → ℝ) (h a b c d : Fin 5) : Set (Fin 5 → ℝ) :=
  {x | x ∈ VNM.imputations v ∧ (lv v h ≤ x h ∧ v {h, a} ≤ x h + x a ∧ v {h, b} ≤ x h + x b ∧
    v {h, c} ≤ x h + x c ∧ v {h, d} ≤ x h + x d ∧ v {h, a, b} ≤ x h + x a + x b ∧
    v {h, a, c} ≤ x h + x a + x c)}

theorem hi_P4 (H : Game v) {h a b c d : Fin 5} (n : [h, a, b, c, d].Nodup) {x : Fin 5 → ℝ}
    (q : x ∈ Hi v h) : x ∈ P4 v h a b c d := by
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  exact ⟨q.1, high_level H q, q.2.1 a ha, q.2.1 b hb, q.2.1 c hc, q.2.1 d hd,
    q.2.2 a b (by simp [ha, hb, ab]), q.2.2 a c (by simp [ha, hc, ac])⟩

theorem zk_P4 {h a b c d : Fin 5} {x : Fin 5 → ℝ} (q : x ∈ ZK v h a b c d) :
    x ∈ P4 v h a b c d :=
  ⟨q.1, q.2.1, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2.1, q.2.2.2.2.2.2.1,
    q.2.2.2.2.2.2.2.1.ge, q.2.2.2.2.2.2.2.2.1⟩

set_option maxHeartbeats 20000000 in
theorem ownW_hi (H : Game v) {h a b c d : Fin 5} (T : WorstTwo v h a b c d) (x y : Fin 5 → ℝ)
    (hx : x ∈ P4 v h a b c d ∨ x ∈ K2 v h a b c d) (hy : y ∈ K2 v h a b c d)
    (S : Finset (Fin 5)) (hS : (S = {h, a, b} ∨ S = {h, a, c}) ∨
      (y h < lv v h ∧ ∃ j, j ≠ h ∧ S = {h, j}))
    (le : ∑ i ∈ S, x i ≤ v S) (gt : ∀ i ∈ S, y i < x i) : False := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have N := numsM H T
  obtain ⟨c1, c2, c3, c4, c5, c6, K, Ks⟩ := chainM H T
  have nab : [h, a, b].Nodup := by simp [ha, hb, ab]
  have nac : [h, a, c].Nodup := by simp [ha, hc, ac]
  obtain ⟨g2, f3, dD, DeT, DeU, e0, eD, s2b, gp, gq, gr, gs, g1, H3, pl, ql, rl, sl, pu, qu,
    ru, su, tl, tu, ul, uu⟩ := N
  have lmv : lam v h a b c d = v {h, a, c} + 1 - v {h, a, b} - v {h, d} := rfl
  -- facts on a point of the core or of the pieces
  have imp : ∀ u ∈ VNM.imputations v, u h + u a + u b + u c + u d = 1 ∧ 0 ≤ u h ∧ 0 ≤ u a ∧
      0 ≤ u b ∧ 0 ≤ u c ∧ 0 ≤ u d := fun u hu => by
    have z0 : ∀ i, 0 ≤ u i := fun i => by have := hu.2 i; rwa [H.single] at this
    exact ⟨by rw [← sum5 u n, hu.1, H.univ], z0 _, z0 _, z0 _, z0 _, z0 _⟩
  have pieces : ∀ u ∈ K2 v h a b c d,
      (∃ k al : ℝ, 0 ≤ k ∧ k ≤ Ex v h {h, a, c} ∧ 0 ≤ al ∧ al ≤ Ex v h {h, a, c} - k ∧
        u h = lv v h + k ∧ u d = v {h, d} - u h ∧ u a = v {h, a} + al - u h ∧
        u b = v {h, b} + (3 * (lv v h - fv v h) + (3 * k - Ex v h {h, a, c} - al) / 2) - u h ∧
        u c = v {h, c} + (3 * k + Ex v h {h, a, c} - al) / 2 - u h) ∨
      (u d = v {h, d} - lv v h ∧ u h + u c = v {h, c} ∧ k1 v h a b c d ≤ u h ∧ u h ≤ lv v h ∧
        lam v h a b c d ≤ u a + 2 * u c ∧ v {h, a} ≤ u h + u a ∧ v {h, b} ≤ u h + u b) ∨
      (u d = v {h, d} - lv v h ∧ u a + 2 * u c = lam v h a b c d ∧ k1 v h a b c d ≤ u h ∧
        u h ≤ lv v h ∧ v {h, c} ≤ u h + u c ∧ v {h, a} ≤ u h + u a) ∨
      (u d = v {h, d} - lv v h ∧ u h + 2 * u c = 2 * v {h, c} - k1 v h a b c d ∧
        ks v h a b c d ≤ u h ∧ u h ≤ k1 v h a b c d ∧ v {h, a} ≤ u h + u a ∧
        v {h, b} ≤ u h + u b) ∨
      (u d = v {h, d} - lv v h ∧ u a = v {h, a} - ks v h a b c d ∧
        u b = v {h, b} - ks v h a b c d ∧ 0 ≤ u h ∧ u h ≤ ks v h a b c d) := by
    rintro u ((((⟨-, q⟩ | ⟨-, q⟩) | ⟨-, q⟩) | ⟨-, q⟩) | ⟨-, q⟩)
    · exact Or.inl q
    · exact Or.inr (Or.inl q)
    · exact Or.inr (Or.inr (Or.inl q))
    · exact Or.inr (Or.inr (Or.inr (Or.inl q)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr q)))
  have impK : ∀ u ∈ K2 v h a b c d, u ∈ VNM.imputations v := by
    rintro u ((((⟨q, -⟩ | ⟨q, -⟩) | ⟨q, -⟩) | ⟨q, -⟩) | ⟨q, -⟩) <;> exact q
  have Y := pieces y hy
  have Yi := imp y (impK y hy)
  have Xi : x h + x a + x b + x c + x d = 1 ∧ 0 ≤ x h ∧ 0 ≤ x a ∧ 0 ≤ x b ∧ 0 ≤ x c ∧
      0 ≤ x d := imp x (hx.elim (fun q => q.1) (impK x))
  have core : x ∈ P4 v h a b c d → lv v h ≤ x h ∧ v {h, a} ≤ x h + x a ∧ v {h, b} ≤ x h + x b ∧
      v {h, c} ≤ x h + x c ∧ v {h, d} ≤ x h + x d ∧ v {h, a, b} ≤ x h + x a + x b ∧
      v {h, a, c} ≤ x h + x a + x c := fun q => q.2
  have X := hx.imp core (pieces x)
  have Sc : (S = {h, a, b} ∨ S = {h, a, c}) ∨ (y h < lv v h ∧
      (S = {h, a} ∨ S = {h, b} ∨ S = {h, c} ∨ S = {h, d})) := by
    rcases hS with bad | ⟨yl, j, jh, rfl⟩
    · exact Or.inl bad
    · refine Or.inr ⟨yl, ?_⟩
      have m : j ∈ ({h, a, b, c, d} : Finset (Fin 5)) := univ5 n ▸ Finset.mem_univ j
      simp only [Finset.mem_insert, Finset.mem_singleton] at m
      rcases m with r | r | r | r | r
      · exact absurd r jh
      all_goals simp [r]
  have gh : y h < x h := by
    refine gt h ?_
    rcases Sc with (r | r) | ⟨-, r | r | r | r⟩ <;> rw [r] <;> simp
  obtain ⟨e, he⟩ : ∃ e, e = Ex v h {h, a, c} := ⟨_, rfl⟩
  rw [← he] at Y X DeU e0 eD
  clear hx hy core pieces impK imp hS
  have PT : ∀ j : Fin 5, j ∈ S → y j < x j := gt
  rcases Sc with (rfl | rfl) | ⟨yl, rfl | rfl | rfl | rfl⟩
  all_goals first
    | (rw [sum3 x h a b nab] at le; have g1' := PT a (by simp); have g2' := PT b (by simp))
    | (rw [sum3 x h a c nac] at le; have g1' := PT a (by simp); have g2' := PT c (by simp))
    | (rw [Finset.sum_pair ha] at le; have g1' := PT a (by simp))
    | (rw [Finset.sum_pair hb] at le; have g1' := PT b (by simp))
    | (rw [Finset.sum_pair hc] at le; have g1' := PT c (by simp))
    | (rw [Finset.sum_pair hd] at le; have g1' := PT d (by simp))
  all_goals clear gt PT
  all_goals
    obtain ⟨xs, x0, xa0, xb0, xc0, xd0⟩ := Xi
    obtain ⟨ys, y0, ya0, yb0, yc0, yd0⟩ := Yi
  all_goals
    rcases X with ⟨x1, x2, x3, x4, x5, x6, x7⟩ |
      ⟨k, al, x1, x2, x3, x4, x5, x6, x7, x8, x9⟩ | ⟨x1, x2, x3, x4, x5, x6, x7⟩ |
      ⟨x1, x2, x3, x4, x5, x6⟩ | ⟨x1, x2, x3, x4, x5, x6⟩ | ⟨x1, x2, x3, x4, x5⟩ <;>
    rcases Y with ⟨k', al', y1, y2, y3, y4, y5, y6, y7, y8, y9⟩ |
      ⟨y1, y2, y3, y4, y5, y6, y7⟩ | ⟨y1, y2, y3, y4, y5, y6⟩ |
      ⟨y1, y2, y3, y4, y5, y6⟩ | ⟨y1, y2, y3, y4, y5⟩ <;>
    linarith

theorem ownTwo_hi (H : Game v) {h a b c d : Fin 5} (T : TwoBad v h a b c d) :
    OwnHi v h (K2 v h a b c d) := by
  intro x hx y hy S hS le gt
  have W : WorstTwo v h a b c d := ⟨T.nodup, T.bac, T.le, fun U hU => by
    by_cases q : 0 < Ex v h U
    · rcases T.only U hU q with r | r
      · rw [r]
      · rw [r]; exact T.le
    · exact le_trans (not_lt.1 q) T.bab.le⟩
  refine ownW_hi H W x y (hx.imp (hi_P4 H T.nodup) id) hy S ?_ le gt
  refine hS.imp (fun bad => ?_) id
  rw [bads, Finset.mem_filter] at bad
  exact T.only S bad.1 bad.2

set_option maxHeartbeats 2000000 in
theorem ownK_hi (H : Game v) {h a b c d : Fin 5} (T : TypeK v h a b c d) :
    OwnHi v h (KK v h a b c d) := by
  intro x hx y hy S hS le gt
  have N := knums H T
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have nab : [h, a, b].Nodup := by simp [ha, hb, ab]
  have ncd : [h, c, d].Nodup := by simp [hc, hd, cd]
  obtain ⟨g2, s0, sg⟩ := worstNums H T.worst
  have xs : ∑ i, x i = 1 := by
    rcases hx with q | q | q
    · rw [q.1.1, H.univ]
    · rw [q.1.1, H.univ]
    · rw [q.1.1, H.univ]
  have ys : ∑ i, y i = 1 := by
    rcases hy with q | q
    · rw [q.1.1, H.univ]
    · rw [q.1.1, H.univ]
  rw [sum5 x n] at xs
  rw [sum5 y n] at ys
  -- on the arm, `x_a >= w_a - x_h`
  have arm_a : ∀ u ∈ ArmA v h a b c d, v {h, a} - u h ≤ u a := by
    intro u hu
    rcases hu.2.2.2.2 with ⟨-, -, -, q⟩ | ⟨-, q, -⟩
    · have := hu.2.2.2.1; linarith
    · linarith
  -- above the level: core and `Z`
  have high : x ∈ Hi v h ∨ x ∈ ZK v h a b c d → lv v h ≤ x h ∧ v {h, a, b} ≤ x h + x a + x b := by
    rintro (q | q)
    · exact ⟨high_level H q, q.2.2 a b nab⟩
    · exact ⟨q.2.1, q.2.2.2.2.2.2.2.1.ge⟩
  have split : x ∈ ArmA v h a b c d ∨ (x ∈ Hi v h ∨ x ∈ ZK v h a b c d) := by
    rcases hx with q | q | q
    exacts [Or.inr (Or.inl q), Or.inl q, Or.inr (Or.inr q)]
  -- `x_c + x_d <= 1 - v(hab)`
  have cd_le : x c + x d ≤ 1 - v {h, a, b} := by
    rcases split with q | q
    · have := q.2.1; have := q.2.2.1; linarith
    · have := (high q).2; linarith
  rcases hS with bad | ⟨yl, j, jh, rfl⟩
  · rw [bads, Finset.mem_filter] at bad
    have yab : y h + y a + y b = v {h, a, b} := by
      rcases hy with q | q
      · exact q.2.2.2.1
      · exact q.2.2.2.2.2.2.2.1
    rcases T.only S bad.1 bad.2 with e | e <;> subst e
    · rw [sum3 x h a b nab] at le
      have g1 := gt h (by simp)
      have g2' := gt a (by simp)
      have g3 := gt b (by simp)
      linarith
    · have g2' := gt c (by simp)
      have g3 := gt d (by simp)
      have ycd : y c + y d = 1 - v {h, a, b} := by linarith
      linarith
  have hj : h ≠ j := (Ne.symm jh)
  rw [Finset.sum_pair hj] at le
  have gh := gt h (by simp)
  have gj := gt j (by simp)
  have yarm : y ∈ ArmA v h a b c d := by
    rcases hy with q | q
    · exact q
    · exact absurd q.2.1 (not_le.2 yl)
  obtain ⟨-, yc, yd, yT, ypart⟩ := yarm
  -- `x` is on the arm once it is below the level
  have below : x h < lv v h → x ∈ ArmA v h a b c d := fun q => by
    rcases split with r | r
    · exact r
    · exact absurd (high r).1 (not_le.2 q)
  have m : j ∈ ({h, a, b, c, d} : Finset (Fin 5)) := univ5 n ▸ Finset.mem_univ j
  simp only [Finset.mem_insert, Finset.mem_singleton] at m
  have ya : v {h, a} - y h ≤ y a := by
    rcases ypart with ⟨-, -, -, q⟩ | ⟨-, q, -⟩ <;> linarith
  rcases m with r | r | r | r | r
  · exact absurd r jh
  · rw [r] at gj le; linarith
  · rw [r] at gj le
    rcases le_or_gt (v {h, a} + v {h, b} - v {h, a, b}) (y h) with hi | lo
    · have : v {h, b} - y h ≤ y b := by
        rcases ypart with ⟨-, -, q, -⟩ | ⟨p, q, r'⟩
        · linarith
        · linarith
      linarith
    · have yb : y b = v {h, b} - (v {h, a} + v {h, b} - v {h, a, b}) := by
        rcases ypart with ⟨p, -⟩ | ⟨-, -, q⟩
        · linarith
        · exact q
      have xs' : x h < v {h, a} + v {h, b} - v {h, a, b} := by linarith
      have xa := below (xs'.trans sg)
      rcases xa.2.2.2.2 with ⟨p, -⟩ | ⟨-, -, q⟩
      · linarith
      · linarith
  · rw [r] at gj le
    have xl : x h < lv v h := by linarith
    have := (below xl).2.1
    linarith
  · rw [r] at gj le
    have xl : x h < lv v h := by linarith
    have := (below xl).2.2.1
    linarith

set_option maxHeartbeats 2000000 in
theorem ownM_hi (H : Game v) {h a b c d : Fin 5} (T : TypeM v h a b c d) :
    OwnHi v h (MK v h a b c d) := by
  intro x hx y hy S hS le gt
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have nab : [h, a, b].Nodup := by simp [ha, hb, ab]
  have nac : [h, a, c].Nodup := by simp [ha, hc, ac]
  have ncd : [h, c, d].Nodup := by simp [hc, hd, cd]
  have hx' : x ∈ P4 v h a b c d ∨ x ∈ K2 v h a b c d := by
    rcases hx with q | q | q
    exacts [Or.inl (hi_P4 H n q), Or.inr q, Or.inl (zk_P4 q)]
  have Sc : ((S = {h, a, b} ∨ S = {h, a, c}) ∨ S = {h, c, d}) ∨
      (y h < lv v h ∧ ∃ j, j ≠ h ∧ S = {h, j}) := by
    rcases hS with bad | q
    · rw [bads, Finset.mem_filter] at bad
      rcases T.only S bad.1 bad.2 with r | r | r
      exacts [Or.inl (Or.inl (Or.inl r)), Or.inl (Or.inl (Or.inr r)), Or.inl (Or.inr r)]
    · exact Or.inr q
  have gh : y h < x h := by
    refine gt h ?_
    rcases Sc with ((r | r) | r) | ⟨-, j, -, r⟩ <;> rw [r] <;> simp
  have high : x ∈ P4 v h a b c d →
      lv v h ≤ x h ∧ v {h, a, b} ≤ x h + x a + x b ∧ x h + x a + x b + x c + x d = 1 :=
    fun q => ⟨q.2.1, q.2.2.2.2.2.2.1, by rw [← sum5 x n, q.1.1, H.univ]⟩
  rcases hy with yK | yZ
  · rcases Sc with (old | rfl) | pair
    · exact ownW_hi H T.two x y hx' yK S (Or.inl old) le gt
    swap
    · exact ownW_hi H T.two x y hx' yK S (Or.inr pair) le gt
    rw [sum3 x h c d ncd] at le
    have g1 := gt c (by simp)
    have g2 := gt d (by simp)
    obtain ⟨ycase, yab, ys⟩ := K2_facts H T.two y yK
    rcases hx' with q | q
    · obtain ⟨-, xab, xs⟩ := high q
      linarith
    obtain ⟨xcase, -, -⟩ := K2_facts H T.two x q
    rcases xcase with ⟨x1, x2⟩ | ⟨x1, x2⟩ <;> rcases ycase with ⟨y1, y2⟩ | ⟨y1, y2⟩ <;> linarith
  -- `y` in `Z`
  have yh : lv v h ≤ y h := yZ.2.1
  have yab : y h + y a + y b = v {h, a, b} := yZ.2.2.2.2.2.2.2.1
  have yac : v {h, a, c} ≤ y h + y a + y c := yZ.2.2.2.2.2.2.2.2.1
  have ys : y h + y a + y b + y c + y d = 1 := by rw [← sum5 y n, yZ.1.1, H.univ]
  have yd : v {h, d} ≤ y h + y d := yZ.2.2.2.2.2.2.1
  rcases Sc with ((rfl | rfl) | rfl) | ⟨yl, -⟩
  · rw [sum3 x h a b nab] at le
    have g1 := gt a (by simp)
    have g2 := gt b (by simp)
    linarith
  · rw [sum3 x h a c nac] at le
    have g1 := gt a (by simp)
    have g2 := gt c (by simp)
    linarith
  · rw [sum3 x h c d ncd] at le
    have g1 := gt c (by simp)
    have g2 := gt d (by simp)
    rcases hx' with q | q
    · obtain ⟨-, xab, xs⟩ := high q
      linarith
    obtain ⟨xcase, -, -⟩ := K2_facts H T.two x q
    rcases xcase with ⟨x1, x2⟩ | ⟨x1, x2⟩ <;> linarith
  · linarith


/-- `safe_of_excess` of TwoBad5 with (y4) asked only of the outside partners, at `z`. -/
theorem safe_at {h : Fin 5} (z : Fin 5 → ℝ)
    (l : Lev v h (z h)) (S : Finset (Fin 5)) (Sc : S.card = 3) (hS : h ∈ S)
    (h1 : ∀ a ∉ S, a ≠ h → v {h, a} - (1 - v (Finset.univ.erase a)) ≤ z h)
    (e1 : ∀ j k a o : Fin 5, [h, j, k, a, o].Nodup → S = {h, j, k} →
      Ex v h {h, j, k} + Ex v h {h, a, o} ≤ 3 * (lv v h - fv v h) + (z h - lv v h))
    (e2 : ∀ j k a o : Fin 5, [h, j, k, a, o].Nodup → S = {h, j, k} →
      Ex v h {h, j, k} + Ex v h {h, j, o} ≤
        3 * (lv v h - fv v h) + (z h - lv v h) + (z h + z j - v {h, j}))
    (e3 : ∀ j k a o : Fin 5, [h, j, k, a, o].Nodup → S = {h, j, k} →
      Ex v h {h, j, a} + Ex v h {h, k, o} ≤ 3 * (lv v h - fv v h) + (z h - lv v h)) :
    Safe v h S z := by
  refine ⟨l, fun a o ha ho ao => ?_⟩
  obtain ⟨j, k, jk, e⟩ := Finset.card_eq_two.1
    (show (S.erase h).card = 2 by rw [Finset.card_erase_of_mem hS, Sc])
  have Se : S = {h, j, k} := by rw [← e, Finset.insert_erase hS]
  have mj : j ∈ S.erase h := by rw [e]; simp
  have mk : k ∈ S.erase h := by rw [e]; simp
  have hj : h ≠ j := (Ne.symm (Finset.ne_of_mem_erase mj))
  have hk : h ≠ k := (Ne.symm (Finset.ne_of_mem_erase mk))
  have aS := ha; have oS := ho
  rw [Se] at aS oS
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at aS oS
  obtain ⟨ah, aj, ak⟩ := aS
  obtain ⟨oh, oj, ok⟩ := oS
  have rows : ∀ p q : Fin 5, [h, p, q, a, o].Nodup → S = {h, p, q} →
      v {h, a, o} + v {h, p, q} - 1 ≤ z h ∧
      v {h, a} + v {h, p, o} - z h - (z h + z p) ≤ 1 - v {h, p, q} ∧
      v {h, p, a} + v {h, q, o} ≤ 1 + z h := by
    intro p q n Sp
    have r1 := e1 p q a o n Sp
    have r2 := e2 p q a o n Sp
    have r3 := e3 p q a o n Sp
    have n0 := n
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true] at n0
    obtain ⟨⟨hp, hq, ha', ho'⟩, ⟨pq, pa, po⟩, ⟨qa, qo⟩, ao'⟩ := n0
    have f : 3 * fv v h = v {h, p} + v {h, q} + v {h, a} + v {h, o} - 1 := three_f n
    unfold Ex at r1 r2 r3
    rw [X_triple h p q (by simp [hp, hq, pq]), X_triple h a o (by simp [ha', ho', ao'])] at r1
    rw [X_triple h p q (by simp [hp, hq, pq]), X_triple h p o (by simp [hp, ho', po])] at r2
    rw [X_triple h p a (by simp [hp, ha', pa]), X_triple h q o (by simp [hq, ho', qo])] at r3
    exact ⟨by linarith, by linarith, by linarith⟩
  have n1 : [h, j, k, a, o].Nodup := by
    simp [hj, hk, Ne.symm ah, Ne.symm oh, jk, Ne.symm aj, Ne.symm oj, Ne.symm ak, Ne.symm ok, ao]
  have n2 : [h, k, j, a, o].Nodup := by
    simp [hj, hk, Ne.symm ah, Ne.symm oh, Ne.symm jk, Ne.symm aj, Ne.symm oj, Ne.symm ak,
      Ne.symm ok, ao]
  have Skj : v {h, k, j} = v {h, j, k} := by rw [Finset.pair_comm]
  have R1 := rows j k n1 Se
  have R2 := rows k j n2 (by rw [Se, Finset.pair_comm])
  have Sjk : v S = v {h, j, k} := by rw [Se]
  have A1 : v {h, a} - (1 - v (Finset.univ.erase a)) ≤ z h := h1 a ha ah
  have mem : ∀ p ∈ S, p ≠ h → p = j ∨ p = k := by
    intro p hp ph
    rw [Se] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    exact hp.resolve_left ph
  refine ⟨by rw [Sjk]; exact R1.1, A1, fun p hp ph => ?_, fun p hp q hq ph qh pq => ?_⟩
  · rcases mem p hp ph with rfl | rfl
    · rw [Sjk]; exact R1.2.1
    · have := R2.2.1
      rw [Skj] at this
      rw [Sjk]; exact this
  · rcases mem p hp ph with rfl | rfl <;> rcases mem q hq qh with rfl | rfl
    · exact absurd rfl pq
    · exact R1.2.2
    · exact R2.2.2
    · exact absurd rfl pq


/-! ## The piece `Z_p` -/



/-- `x_h` between `g` and `g + kappa`, `x(hp) = v(hp)`, the other pairs `hj` held and the triples
`hij` with `i, j` outside `{h, p}` held. Empty unless `v(hp) - m_p >= g`. -/
def Zp (v : Finset (Fin 5) → ℝ) (h p : Fin 5) : Set (Fin 5 → ℝ) :=
  {x | x ∈ VNM.imputations v ∧ lv v h ≤ x h ∧ x h ≤ v {h, p} - (1 - v (Finset.univ.erase p)) ∧
    x h + x p = v {h, p} ∧ (∀ j, h ≠ j → v {h, j} ≤ x h + x j) ∧
    ∀ i j : Fin 5, [h, p, i, j].Nodup → v {h, i, j} ≤ x h + x i + x j}

theorem mp_bounds (H : Game v) (p : Fin 5) :
    13 / 20 ≤ v (Finset.univ.erase p) ∧ v (Finset.univ.erase p) ≤ 18 / 25 :=
  H.four _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)

/-- `Z_p` lies in `Hi`: the triples `hpj` are held because `m_p + w_j >= .56`. -/
theorem zp_hi (H : Game v) {h p : Fin 5} (hp : h ≠ p) {x : Fin 5 → ℝ} (q : x ∈ Zp v h p) :
    x ∈ Hi v h := by
  obtain ⟨xi, -, up, xp, pr, tr⟩ := q
  refine ⟨xi, pr, fun i j n => ?_⟩
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨hi, hj⟩, ij⟩ := n0
  have key : ∀ k : Fin 5, h ≠ k → p ≠ k → v {h, p, k} ≤ x h + x p + x k := fun k hk pk => by
    have t := (t_bounds H (p := h) (q := p) (r := k) (by simp [hp, hk, pk])).2
    have := pr k hk
    have := (w_bounds H hk).1
    have := (mp_bounds H p).2
    linarith
  by_cases ip : i = p
  · subst ip; exact key j hj ij
  by_cases jp : j = p
  · subst jp
    have := key i hi (Ne.symm ij)
    rw [Finset.pair_comm]
    linarith
  exact tr i j (by simp [hp, hi, hj, Ne.symm ip, Ne.symm jp, ij])

/-- The data of `Z_p` at a labelling `h, p, q, r, s`. -/
theorem exD (H : Game v) {h : Fin 5} (d : fv v h ≤ lv v h) (U : Finset (Fin 5)) (hU : U ∈ tri h) :
    Ex v h U ≤ 3 * (lv v h - fv v h) := by
  obtain ⟨T, hT, hmax⟩ := Finset.exists_max_image (tri h) (Ex v h) (tri_ne h)
  refine le_trans (hmax U hU) ?_
  by_cases q : 0 < Ex v h T
  · rw [worst_excess h T hT hmax q]
  · linarith [not_lt.1 q]

/-- The numbers at a player with a partner `p`, the three others being `q, r, s`. -/
structure HN (v : Finset (Fin 5) → ℝ) (h p q r s : Fin 5) : Prop where
  d : fv v h ≤ lv v h
  g0 : 0 ≤ lv v h
  f : 3 * fv v h = v {h, p} + v {h, q} + v {h, r} + v {h, s} - 1
  qr : Ex v h {h, q, r} = v {h, q, r} - v {h, q} - v {h, r} + lv v h
  qs : Ex v h {h, q, s} = v {h, q, s} - v {h, q} - v {h, s} + lv v h
  rs : Ex v h {h, r, s} = v {h, r, s} - v {h, r} - v {h, s} + lv v h
  qrD : Ex v h {h, q, r} ≤ 3 * (lv v h - fv v h)
  qsD : Ex v h {h, q, s} ≤ 3 * (lv v h - fv v h)
  rsD : Ex v h {h, r, s} ≤ 3 * (lv v h - fv v h)
  wp : 7 / 25 ≤ v {h, p} ∧ v {h, p} ≤ 7 / 20
  wq : 7 / 25 ≤ v {h, q}
  wr : 7 / 25 ≤ v {h, r}
  ws : 7 / 25 ≤ v {h, s}
  mp : 13 / 20 ≤ v (Finset.univ.erase p) ∧ v (Finset.univ.erase p) ≤ 18 / 25

theorem hn (H : Game v) {h p q r s : Fin 5} (n : [h, p, q, r, s].Nodup) : HN v h p q r s := by
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨hp, hq, hr, hs⟩, ⟨pq, pr, ps⟩, ⟨qr, qs⟩, rs⟩ := n0
  have nqr : [h, q, r].Nodup := by simp [hq, hr, qr]
  have nqs : [h, q, s].Nodup := by simp [hq, hs, qs]
  have nrs : [h, r, s].Nodup := by simp [hr, hs, rs]
  have d : fv v h ≤ lv v h := le_max_left _ _
  have w1 := w_bounds H hp
  have w2 := w_bounds H hq
  have w3 := w_bounds H hr
  have w4 := w_bounds H hs
  have f := three_f (v := v) n
  exact ⟨d, by linarith [w1.1, w2.1, w3.1, w4.1], f, ex3 nqr, ex3 nqs, ex3 nrs,
    exD H d _ (tri_mem h q r nqr), exD H d _ (tri_mem h q s nqs), exD H d _ (tri_mem h r s nrs),
    w1, w2.1, w3.1, w4.1, mp_bounds H p⟩

/-- A point of `Z_p` from `k = x_h - g` and `rho_q, rho_r, rho_s`. -/
theorem mem_Zp (H : Game v) {h p q r s : Fin 5} (n : [h, p, q, r, s].Nodup) (k rq rr rs' : ℝ)
    (k0 : 0 ≤ k) (kk : lv v h + k ≤ v {h, p} - (1 - v (Finset.univ.erase p)))
    (q0 : 0 ≤ rq) (r0 : 0 ≤ rr) (s0 : 0 ≤ rs') (sum : rq + rr + rs' = 3 * (lv v h - fv v h) + 3 * k)
    (rqr : Ex v h {h, q, r} + k ≤ rq + rr) (rqs : Ex v h {h, q, s} + k ≤ rq + rs')
    (rrs : Ex v h {h, r, s} + k ≤ rr + rs') :
    ∃ x ∈ Zp v h p, x h = lv v h + k ∧ x p = v {h, p} - (lv v h + k) ∧
      x q = v {h, q} + rq - (lv v h + k) ∧ x r = v {h, r} + rr - (lv v h + k) ∧
      x s = v {h, s} + rs' - (lv v h + k) := by
  have N := hn H n
  have f := N.f
  have g0 := N.g0
  have wp := N.wp
  have wq := N.wq
  have wr := N.wr
  have ws := N.ws
  have mp := N.mp
  have eqr := N.qr
  have eqs := N.qs
  have ers := N.rs
  have m := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at m
  obtain ⟨⟨hp, hq, hr, hs⟩, ⟨pq, pr, ps⟩, ⟨qr, qs⟩, rs⟩ := m
  obtain ⟨e1, e2, e3, e4, e5⟩ := pt_vals n (lv v h + k) (v {h, p} - (lv v h + k))
    (v {h, q} + rq - (lv v h + k)) (v {h, r} + rr - (lv v h + k)) (v {h, s} + rs' - (lv v h + k))
  refine ⟨_, ⟨imp_of H n _ (by rw [e1, e2, e3, e4, e5]; linarith) (by rw [e1]; linarith)
    (by rw [e2]; linarith) (by rw [e3]; linarith) (by rw [e4]; linarith) (by rw [e5]; linarith),
    ?_, ?_, ?_, ?_, ?_⟩, e1, e2, e3, e4, e5⟩
  · rw [e1]; linarith
  · rw [e1]; linarith
  · rw [e1, e2]; ring
  · intro j hj
    have mj : j ∈ ({h, p, q, r, s} : Finset (Fin 5)) := univ5 n ▸ Finset.mem_univ j
    simp only [Finset.mem_insert, Finset.mem_singleton] at mj
    rcases mj with c | c | c | c | c <;> rw [c]
    · exact absurd c.symm hj
    all_goals simp only [e1, e2, e3, e4, e5]; linarith
  · intro i j m
    have m0 := m
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true] at m0
    obtain ⟨⟨-, hi, hj⟩, ⟨pi, pj⟩, ij⟩ := m0
    have third : ∀ t : Fin 5, h ≠ t → p ≠ t → t = q ∨ t = r ∨ t = s := by
      intro t a b
      have mt : t ∈ ({h, p, q, r, s} : Finset (Fin 5)) := univ5 n ▸ Finset.mem_univ t
      simp only [Finset.mem_insert, Finset.mem_singleton] at mt
      rcases mt with c | c | c
      exacts [absurd c.symm a, absurd c.symm b, c]
    have c1 : v {h, r, q} = v {h, q, r} := by rw [Finset.pair_comm]
    have c2 : v {h, s, q} = v {h, q, s} := by rw [Finset.pair_comm]
    have c3 : v {h, s, r} = v {h, r, s} := by rw [Finset.pair_comm]
    rcases third i hi pi with a | a | a <;> rcases third j hj pj with b | b | b <;> rw [a, b]
    all_goals first
      | exact absurd (a.trans b.symm) ij
      | (simp only [e1, e3, e4, e5, c1, c2, c3]; linarith)

/-- Two rows through a common player fit: `max(0, k+E) + max(0, k+E') <= Delta + 3k`. -/
theorem two_rows {k E E' D : ℝ} (k0 : 0 ≤ k) (D0 : 0 ≤ D) (a : E ≤ D) (b : E' ≤ D)
    (ab : 0 < E → 0 < E' → E + E' ≤ D + k) : max 0 (k + E) + max 0 (k + E') ≤ D + 3 * k := by
  rcases max_cases 0 (k + E) with ⟨e1, -⟩ | ⟨e1, c1⟩ <;>
    rcases max_cases 0 (k + E') with ⟨e2, -⟩ | ⟨e2, c2⟩ <;> rw [e1, e2]
  · linarith
  · linarith
  · linarith
  by_cases p : 0 < E
  · by_cases q : 0 < E'
    · linarith [ab p q]
    · linarith
  · linarith

/-- (B1), the pair `hq` with `q` outside `{h, p}`: the point with `rho_q = 0`. -/
theorem zp_q (H : Game v) {h p q r s : Fin 5} (n : [h, p, q, r, s].Nodup) (z : Fin 5 → ℝ)
    (lo : lv v h ≤ z h) (up : z h < v {h, p} - (1 - v (Finset.univ.erase p)))
    (vio : z h + z q < v {h, q})
    (c : 0 < Ex v h {h, q, r} → 0 < Ex v h {h, q, s} →
      Ex v h {h, q, r} + Ex v h {h, q, s} ≤ 3 * (lv v h - fv v h) + (z h - lv v h)) :
    ∃ x ∈ Zp v h p, VNM.Dominates v x z := by
  have N := hn H n
  have d := N.d
  have qrD := N.qrD
  have qsD := N.qsD
  have rsD := N.rsD
  have m := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at m
  obtain ⟨⟨-, hq, -, -⟩, -⟩ := m
  obtain ⟨y, y1, y2⟩ := exists_between
    (lt_min up (show z h < v {h, q} - z q by linarith))
  have y3 := y2.trans_le (min_le_left _ _)
  have y4 := y2.trans_le (min_le_right _ _)
  obtain ⟨k, hk⟩ : ∃ w, w = y - lv v h := ⟨_, rfl⟩
  have k0 : 0 ≤ k := by linarith
  have D0 : 0 ≤ 3 * (lv v h - fv v h) := by linarith
  have F := two_rows k0 D0 qrD qsD fun a b => le_trans (c a b) (by linarith)
  obtain ⟨rr, hr⟩ : ∃ w, w = max 0 (k + Ex v h {h, q, r}) := ⟨_, rfl⟩
  have r0 : 0 ≤ rr := hr ▸ le_max_left _ _
  have r1 : k + Ex v h {h, q, r} ≤ rr := hr ▸ le_max_right _ _
  have r2 : rr ≤ 3 * (lv v h - fv v h) + k := by
    rw [hr]; exact max_le (by linarith) (by linarith)
  have F' : rr + max 0 (k + Ex v h {h, q, s}) ≤ 3 * (lv v h - fv v h) + 3 * k := hr ▸ F
  have s1 := le_max_right 0 (k + Ex v h {h, q, s})
  obtain ⟨x, xm, e1, -, e3, -, -⟩ := mem_Zp H n k 0 rr (3 * (lv v h - fv v h) + 3 * k - rr)
    k0 (by linarith) le_rfl r0 (by linarith) (by ring) (by linarith) (by linarith) (by linarith)
  exact ⟨x, xm, dom_pair hq (by rw [e1, e3]; linarith) (by rw [e1]; linarith)
    (by rw [e3]; linarith)⟩

/-- (B1), the pair `hp` itself. -/
theorem zp_p (H : Game v) {h p q r s : Fin 5} (n : [h, p, q, r, s].Nodup) (z : Fin 5 → ℝ)
    (lo : lv v h ≤ z h) (up : z h < v {h, p} - (1 - v (Finset.univ.erase p)))
    (vio : z h + z p < v {h, p})
    (c : ∀ U U' : Finset (Fin 5), U = {h, q, r} ∨ U = {h, q, s} ∨ U = {h, r, s} →
      U' = {h, q, r} ∨ U' = {h, q, s} ∨ U' = {h, r, s} → U ≠ U' → 0 < Ex v h U →
      0 < Ex v h U' → Ex v h U + Ex v h U' ≤ 3 * (lv v h - fv v h) + (z h - lv v h)) :
    ∃ x ∈ Zp v h p, VNM.Dominates v x z := by
  have N := hn H n
  have d := N.d
  have qrD := N.qrD
  have qsD := N.qsD
  have rsD := N.rsD
  have m := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at m
  obtain ⟨⟨hp, hq, hr, hs⟩, ⟨pq, pr, ps⟩, ⟨qr, qs⟩, rs⟩ := m
  obtain ⟨y, y1, y2⟩ := exists_between
    (lt_min up (show z h < v {h, p} - z p by linarith))
  have y3 := y2.trans_le (min_le_left _ _)
  have y4 := y2.trans_le (min_le_right _ _)
  obtain ⟨k, hk⟩ : ∃ w, w = y - lv v h := ⟨_, rfl⟩
  have k0 : 0 ≤ k := by linarith
  have D0 : 0 ≤ 3 * (lv v h - fv v h) := by linarith
  have mem : ∀ a b : Fin 5, ∀ w : Fin 5, w ∈ ({h, a, b} : Finset (Fin 5)) → ∀ c d : Fin 5,
      w ∉ ({h, c, d} : Finset (Fin 5)) → ({h, a, b} : Finset (Fin 5)) ≠ {h, c, d} :=
    fun _ _ w a _ _ b e => b (e ▸ a)
  have n1 : ({h, q, r} : Finset (Fin 5)) ≠ {h, q, s} :=
    mem _ _ r (by simp) _ _ (by simp [Ne.symm hr, Ne.symm qr, rs])
  have n2 : ({h, q, r} : Finset (Fin 5)) ≠ {h, r, s} :=
    mem _ _ q (by simp) _ _ (by simp [Ne.symm hq, qr, qs])
  have n3 : ({h, q, s} : Finset (Fin 5)) ≠ {h, r, s} :=
    mem _ _ q (by simp) _ _ (by simp [Ne.symm hq, qr, qs])
  have F1 := two_rows k0 D0 qrD qsD fun a b =>
    le_trans (c _ _ (Or.inl rfl) (Or.inr (Or.inl rfl)) n1 a b) (by linarith)
  have F2 := two_rows k0 D0 qrD rsD fun a b =>
    le_trans (c _ _ (Or.inl rfl) (Or.inr (Or.inr rfl)) n2 a b) (by linarith)
  have F3 := two_rows k0 D0 qsD rsD fun a b =>
    le_trans (c _ _ (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) n3 a b) (by linarith)
  obtain ⟨A, hA⟩ : ∃ w, w = max 0 (k + Ex v h {h, q, r}) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ w, w = max 0 (k + Ex v h {h, q, s}) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ w, w = max 0 (k + Ex v h {h, r, s}) := ⟨_, rfl⟩
  rw [← hA, ← hB] at F1
  rw [← hA, ← hC] at F2
  rw [← hB, ← hC] at F3
  have le : ∀ E : ℝ, E ≤ 3 * (lv v h - fv v h) → max 0 (k + E) ≤ 3 * (lv v h - fv v h) + k :=
    fun E a => max_le (by linarith) (by linarith)
  have A1 : A ≤ 3 * (lv v h - fv v h) + k := hA ▸ le _ qrD
  have B1 : B ≤ 3 * (lv v h - fv v h) + k := hB ▸ le _ qsD
  have C1 : C ≤ 3 * (lv v h - fv v h) + k := hC ▸ le _ rsD
  have A0 : 0 ≤ A := hA ▸ le_max_left _ _
  have B0 : 0 ≤ B := hB ▸ le_max_left _ _
  have C0 : 0 ≤ C := hC ▸ le_max_left _ _
  have A2 : k + Ex v h {h, q, r} ≤ A := hA ▸ le_max_right _ _
  have B2 : k + Ex v h {h, q, s} ≤ B := hB ▸ le_max_right _ _
  have C2 : k + Ex v h {h, r, s} ≤ C := hC ▸ le_max_right _ _
  obtain ⟨T, hT⟩ : ∃ w, w = 3 * (lv v h - fv v h) + 3 * k := ⟨_, rfl⟩
  obtain ⟨rq, rr, rs', q0, q1, r0, r1, s0, s1, sum⟩ :=
    three_free 0 0 0 (T - C) (T - B) (T - A) T (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith)
  obtain ⟨x, xm, e1, e2, -, -, -⟩ := mem_Zp H n k rq rr rs' k0 (by linarith) q0 r0 s0
    (by linarith) (by linarith) (by linarith) (by linarith)
  exact ⟨x, xm, dom_pair hp (by rw [e1, e2]; linarith) (by rw [e1]; linarith)
    (by rw [e2]; linarith)⟩

/-- (B2), (y4): `S = hqr`, outside it `p` and `s`. -/
theorem zp_S (H : Game v) {h p q r s : Fin 5} (n : [h, p, q, r, s].Nodup) (z : Fin 5 → ℝ)
    (lo : lv v h ≤ z h) (up : z h < v {h, p} - (1 - v (Finset.univ.erase p)))
    (vio : z h + z q + z r < v {h, q, r}) (cr : CRows v h {h, q, r} z)
    (sq : v {h, q} ≤ z h + z q) (sr : v {h, r} ≤ z h + z r) :
    ∃ x ∈ Zp v h p, VNM.Dominates v x z := by
  have N := hn H n
  have d := N.d
  have qrD := N.qrD
  have eqr := N.qr
  have m := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at m
  obtain ⟨⟨hp, hq, hr, hs⟩, ⟨pq, pr, ps⟩, ⟨qr, qs⟩, rs⟩ := m
  have nqr : [h, q, r, p, s].Nodup := by
    simp [hp, hq, hr, hs, Ne.symm pq, Ne.symm pr, ps, qr, qs, rs]
  have nrq : [h, r, q, p, s].Nodup := by
    simp [hp, hq, hr, hs, Ne.symm pq, Ne.symm pr, ps, Ne.symm qr, qs, rs]
  have pc : ({h, r, q} : Finset (Fin 5)) = {h, q, r} := by rw [Finset.pair_comm]
  have row1 := cr.2.1 q r p s nqr rfl
  have row2 := cr.2.1 r q p s nrq pc.symm
  rw [pc] at row2
  obtain ⟨m', m0, m1, m2⟩ : ∃ m' : ℝ, 0 < m' ∧
      m' ≤ v {h, p} - (1 - v (Finset.univ.erase p)) - z h ∧ m' ≤ v {h, q, r} - z h - z q - z r :=
    ⟨_, lt_min (by linarith) (by linarith), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨e, he⟩ : ∃ w : ℝ, w = m' / 4 := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ w, w = z h - lv v h + e := ⟨_, rfl⟩
  obtain ⟨rq, hrq⟩ : ∃ w, w = z h + z q - v {h, q} + 2 * e := ⟨_, rfl⟩
  obtain ⟨x, xm, e1, -, e3, e4, -⟩ := mem_Zp H n k rq (k + Ex v h {h, q, r} - rq)
    (3 * (lv v h - fv v h) + 2 * k - Ex v h {h, q, r})
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by ring)
    (by linarith) (by linarith) (by linarith)
  refine ⟨x, xm, dom_triple (p := h) (q := q) (r := r) (by simp [hq, hr, qr]) ?_ ?_ ?_ ?_⟩
  all_goals simp only [e1, e3, e4]
  all_goals linarith

/-- (B3): all pairs and triples held and `z_h < g + kappa_p`. -/
theorem zp_B3 (H : Game v) {h p q r s : Fin 5} (n : [h, p, q, r, s].Nodup) (z : Fin 5 → ℝ)
    (hz : z ∈ VNM.imputations v) (zK : z ∉ Zp v h p)
    (lo : lv v h ≤ z h) (up : z h < v {h, p} - (1 - v (Finset.univ.erase p)))
    (P2 : ∀ a b : Fin 5, a ≠ b → v {a, b} ≤ z a + z b)
    (P3 : ∀ a b c : Fin 5, [a, b, c].Nodup → v {a, b, c} ≤ z a + z b + z c)
    (vio : ∑ i ∈ Finset.univ.erase p, z i < v (Finset.univ.erase p)) :
    ∃ x ∈ Zp v h p, VNM.Dominates v x z := by
  have N := hn H n
  have d := N.d
  have f := N.f
  have eqr := N.qr
  have eqs := N.qs
  have ers := N.rs
  have mp := N.mp
  have wp := N.wp
  have m := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at m
  obtain ⟨⟨hp, hq, hr, hs⟩, ⟨pq, pr, ps⟩, ⟨qr, qs⟩, rs⟩ := m
  have zs : z h + z p + z q + z r + z s = 1 := by rw [← sum5 z n, hz.1, H.univ]
  have sq : v {h, q} ≤ z h + z q := P2 h q hq
  have sr : v {h, r} ≤ z h + z r := P2 h r hr
  have ss : v {h, s} ≤ z h + z s := P2 h s hs
  have sp : v {h, p} ≤ z h + z p := P2 h p hp
  have tqr := P3 h q r (by simp [hq, hr, qr])
  have tqs := P3 h q s (by simp [hq, hs, qs])
  have trs := P3 h r s (by simp [hr, hs, rs])
  by_cases eq : z h + z p = v {h, p}
  · refine absurd ⟨hz, lo, up.le, eq, fun j hj => P2 h j hj, fun i j m => P3 h i j ?_⟩ zK
    exact m.sublist (List.Sublist.cons_cons _ (List.sublist_cons_self _ _))
  have sp' : v {h, p} < z h + z p := lt_of_le_of_ne sp (Ne.symm eq)
  obtain ⟨e, e0, e1⟩ : ∃ e : ℝ, 0 < e ∧ z h + e ≤ v {h, p} - (1 - v (Finset.univ.erase p)) :=
    ⟨v {h, p} - (1 - v (Finset.univ.erase p)) - z h, by linarith, by linarith⟩
  obtain ⟨t, ht⟩ : ∃ w, w = (z h + z p - v {h, p}) / 3 := ⟨_, rfl⟩
  have t0 : 0 < t := by linarith
  obtain ⟨x, xm, x1, -, x3, x4, x5⟩ := mem_Zp H n (z h - lv v h + e)
    (z h + z q - v {h, q} + e + t) (z h + z r - v {h, r} + e + t) (z h + z s - v {h, s} + e + t)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)
  have gain : ∀ i ∈ Finset.univ.erase p, z i < x i := by
    intro i hi
    have ip := Finset.ne_of_mem_erase hi
    have mi : i ∈ ({h, p, q, r, s} : Finset (Fin 5)) := univ5 n ▸ Finset.mem_univ i
    simp only [Finset.mem_insert, Finset.mem_singleton] at mi
    rcases mi with c | c | c | c | c <;> rw [c]
    · rw [x1]; linarith
    · exact absurd c ip
    · rw [x3]; linarith
    · rw [x4]; linarith
    · rw [x5]; linarith
  have hsum : ∑ i ∈ Finset.univ.erase p, x i ≤ v (Finset.univ.erase p) := by
    have a := Finset.sum_erase_add Finset.univ x (Finset.mem_univ p)
    have b : ∑ i, x i = 1 := by rw [xm.1.1, H.univ]
    have c := xm.2.2.2.1
    have d' := xm.2.2.1
    linarith
  exact ⟨x, xm, _, ⟨h, Finset.mem_erase.2 ⟨hp, Finset.mem_univ _⟩⟩, hsum, gain⟩

/-! ## The player with all its pieces -/

/-- All sets `Z_p` of `h`. -/
def Zs (v : Finset (Fin 5) → ℝ) (h : Fin 5) : Set (Fin 5 → ℝ) := ⋃ p, ⋃ _ : h ≠ p, Zp v h p

theorem mem_Zs {h p : Fin 5} (hp : h ≠ p) {x : Fin 5 → ℝ} (q : x ∈ Zp v h p) : x ∈ Zs v h :=
  Set.mem_iUnion.2 ⟨p, Set.mem_iUnion.2 ⟨hp, q⟩⟩

/-- **(L), (B1), (B2), (B3) without H1.** -/
theorem propsH (H : Game v) {h : Fin 5} {Kh : Set (Fin 5 → ℝ)} (W : Weak v h Kh) :
    Props v h (Kh ∪ Zs v h) := by
  have up : ∀ z x : Fin 5 → ℝ, x ∈ Kh ∪ VNM.core v → VNM.Dominates v x z →
      ∃ x ∈ Kh ∪ Zs v h ∪ VNM.core v, VNM.Dominates v x z := fun z x a b =>
    ⟨x, a.imp Or.inl id, b⟩
  have upZ : ∀ (z : Fin 5 → ℝ) (p : Fin 5), h ≠ p → (∃ x ∈ Zp v h p, VNM.Dominates v x z) →
      ∃ x ∈ Kh ∪ Zs v h ∪ VNM.core v, VNM.Dominates v x z := fun z p hp ⟨x, a, b⟩ =>
    ⟨x, Or.inl (Or.inr (mem_Zs hp a)), b⟩
  have mem : ∀ W : Finset (Fin 5), W.card = 3 → h ∈ W → W ∈ tri h := fun W a b => by
    simp only [tri, Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨⟨Finset.subset_univ _, a⟩, b⟩
  have card : ∀ a b : Fin 5, [h, a, b].Nodup → ({h, a, b} : Finset (Fin 5)).card = 3 := by
    intro a b m
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true] at m
    rw [Finset.card_insert_of_notMem (by simp [m.1.1, m.1.2]), Finset.card_pair m.2]
  refine ⟨fun z hz zK zc nl => ?_, fun j jh z hz zK zc zj lz nt => ?_,
    fun S Sc hS z hz zK zc P2 lz lt ns => ?_, fun t ht z hz zK zc lz P2 P3 lt c => ?_⟩
  · obtain ⟨x, a, b⟩ := W.L z hz (fun q => zK (Or.inl q)) zc nl
    exact up z x a b
  · -- (B1)
    by_cases cp : Cpl v h j (z h)
    swap
    · obtain ⟨x, a, b⟩ := W.B1 j jh z hz (fun q => zK (Or.inl q)) zc zj lz cp
      exact up z x a b
    have L := lv_le h _ lz
    have na : ¬ Arm v h (z h) := fun a => nt ⟨lz, a, cp⟩
    obtain ⟨p, ph, pup⟩ : ∃ p, p ≠ h ∧ z h < v {h, p} - (1 - v (Finset.univ.erase p)) := by
      by_contra q
      exact na fun u hu => not_lt.1 fun r => q ⟨u, hu, r⟩
    -- a bad couple through `j` in the couple entry
    have couple : ∀ a b c d : Fin 5, [h, a, b].Nodup → [h, c, d].Nodup →
        Couple h j {h, a, b} {h, c, d} → 0 < Ex v h {h, a, b} → 0 < Ex v h {h, c, d} →
        Ex v h {h, a, b} + Ex v h {h, c, d} ≤ 3 * (lv v h - fv v h) + (z h - lv v h) := by
      intro a b c d m1 m2 cpl b1 b2
      have S : ∑ u ∈ Finset.univ.erase h, v {h, u} - 1 = 3 * fv v h := by unfold fv; ring
      rcases cp _ _ (card a b m1) (by simp) (card c d m2) (by simp) cpl with q | q | q
      · have := lv_le h _ q
        unfold Ex at b1; linarith
      · have := lv_le h _ q
        unfold Ex at b2; linarith
      · rw [S] at q
        unfold Ex; linarith
    have diff : ∀ a b c d w : Fin 5, w ∈ ({h, a, b} : Finset (Fin 5)) →
        w ∉ ({h, c, d} : Finset (Fin 5)) → ({h, a, b} : Finset (Fin 5)) ≠ {h, c, d} :=
      fun _ _ _ _ w a b e => b (e ▸ a)
    by_cases jp : j = p
    · have rest : ∀ h p : Fin 5, p ≠ h → ∃ q r s : Fin 5, [h, p, q, r, s].Nodup := by
        decide +kernel
      obtain ⟨q, r, s, n⟩ := rest h p ph
      have n0 := n
      simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
        not_false_eq_true, and_true] at n0
      obtain ⟨⟨hp, hq, hr, hs⟩, ⟨pq, pr, ps⟩, ⟨qr, qs⟩, rs⟩ := n0
      refine upZ z p hp (zp_p H n z L pup (jp ▸ zj) fun U U' e e' ne a b => ?_)
      have form : ∀ U : Finset (Fin 5), U = {h, q, r} ∨ U = {h, q, s} ∨ U = {h, r, s} →
          ∃ a b, [h, a, b].Nodup ∧ p ∉ ({h, a, b} : Finset (Fin 5)) ∧ U = {h, a, b} := by
        rintro U (e | e | e)
        · exact ⟨q, r, by simp [hq, hr, qr], by simp [Ne.symm hp, pq, pr], e⟩
        · exact ⟨q, s, by simp [hq, hs, qs], by simp [Ne.symm hp, pq, ps], e⟩
        · exact ⟨r, s, by simp [hr, hs, rs], by simp [Ne.symm hp, pr, ps], e⟩
      obtain ⟨a1, a2, m1, o1, e1⟩ := form U e
      obtain ⟨b1, b2, m2, o2, e2⟩ := form U' e'
      rw [e1] at a ne ⊢
      rw [e2] at b ne ⊢
      exact couple a1 a2 b1 b2 m1 m2 ⟨ne, Or.inr (Or.inr ⟨jp ▸ o1, jp ▸ o2⟩)⟩ a b
    · have rest : ∀ h p j : Fin 5, p ≠ h → j ≠ h → j ≠ p → ∃ r s : Fin 5,
          [h, p, j, r, s].Nodup := by decide +kernel
      obtain ⟨r, s, n⟩ := rest h p j ph jh jp
      have n0 := n
      simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
        not_false_eq_true, and_true] at n0
      obtain ⟨⟨hp, hq, hr, hs⟩, ⟨pq, pr, ps⟩, ⟨qr, qs⟩, rs⟩ := n0
      refine upZ z p hp (zp_q H n z L pup zj fun a b => ?_)
      exact couple j r j s (by simp [hq, hr, qr]) (by simp [hq, hs, qs])
        ⟨diff _ _ _ _ r (by simp) (by simp [Ne.symm hr, Ne.symm qr, rs]),
          Or.inr (Or.inl ⟨by simp, by simp⟩)⟩ a b
  · -- (B2)
    by_cases cr : CRows v h S z
    swap
    · obtain ⟨x, a, b⟩ := W.B2 S Sc hS z hz (fun q => zK (Or.inl q)) zc P2 lz lt cr
      exact up z x a b
    have L := lv_le h _ (lz h)
    obtain ⟨p, ph, pS, pup⟩ : ∃ p, p ≠ h ∧ p ∉ S ∧
        z h < v {h, p} - (1 - v (Finset.univ.erase p)) := by
      by_contra q
      exact ns (safe_at z (lz h) S Sc hS
        (fun a aS ah => not_lt.1 fun r => q ⟨a, ah, aS, r⟩) cr.1 cr.2.1 cr.2.2)
    have e2 : (S.erase h).card = 2 := by rw [Finset.card_erase_of_mem hS, Sc]
    obtain ⟨q, r, qr, e⟩ := Finset.card_eq_two.1 e2
    have Se : S = {h, q, r} := by rw [← e, Finset.insert_erase hS]
    have hq : h ≠ q := (Finset.ne_of_mem_erase (show q ∈ S.erase h by rw [e]; simp)).symm
    have hr : h ≠ r := (Finset.ne_of_mem_erase (show r ∈ S.erase h by rw [e]; simp)).symm
    rw [Se] at pS lt cr
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at pS
    have rest : ∀ h p q r : Fin 5, p ≠ h → p ≠ q → p ≠ r → h ≠ q → h ≠ r → q ≠ r →
        ∃ s : Fin 5, [h, p, q, r, s].Nodup := by decide +kernel
    obtain ⟨s, n⟩ := rest h p q r ph pS.2.1 pS.2.2 hq hr qr
    rw [sum3 z h q r (by simp [hq, hr, qr])] at lt
    exact upZ z p (Ne.symm ph) (zp_S H n z L pup lt cr (P2 h q hq) (P2 h r hr))
  · -- (B3)
    have L := lv_le h _ (lz h)
    have rest : ∀ h p : Fin 5, h ≠ p → ∃ q r s : Fin 5, [h, p, q, r, s].Nodup := by decide +kernel
    obtain ⟨q, r, s, n⟩ := rest h t ht
    rw [Finset.pair_comm] at c
    exact upZ z t ht (zp_B3 H n z hz (fun q' => zK (Or.inr (mem_Zs ht q'))) L c P2 P3 lt)

/-- (I1) with the sets `Z_p`: a point of `Z_p` holds every pair `hj` and every triple of `h`. -/
theorem ownH (H : Game v) {h : Fin 5} {Kh : Set (Fin 5 → ℝ)} (own : OwnHi v h Kh) :
    OwnStable v h (Kh ∪ Zs v h) := by
  intro x hx y hy S hS le gt
  have inZ : ∀ u ∈ Zs v h, u ∈ Hi v h ∧ lv v h ≤ u h := by
    intro u hu
    obtain ⟨p, hu⟩ := Set.mem_iUnion.1 hu
    obtain ⟨hp, hu⟩ := Set.mem_iUnion.1 hu
    exact ⟨zp_hi H hp hu, hu.2.1⟩
  rcases hy with yK | yZ
  swap
  · obtain ⟨yh, yl⟩ := inZ y yZ
    rcases hS with bad | ⟨below, -⟩
    swap
    · linarith
    rw [bads, Finset.mem_filter] at bad
    simp only [tri, Finset.mem_filter, Finset.mem_powersetCard] at bad
    obtain ⟨⟨⟨-, Sc⟩, hS'⟩, -⟩ := bad
    obtain ⟨i, j, ij, e⟩ := Finset.card_eq_two.1
      (show (S.erase h).card = 2 by rw [Finset.card_erase_of_mem hS', Sc])
    have Se : S = {h, i, j} := by rw [← e, Finset.insert_erase hS']
    have hi : h ≠ i := (Finset.ne_of_mem_erase (show i ∈ S.erase h by rw [e]; simp)).symm
    have hj : h ≠ j := (Finset.ne_of_mem_erase (show j ∈ S.erase h by rw [e]; simp)).symm
    have n : [h, i, j].Nodup := by simp [hi, hj, ij]
    have held := yh.2.2 i j n
    rw [← Se] at held
    have lt : ∑ a ∈ S, y a < ∑ a ∈ S, x a :=
      Finset.sum_lt_sum_of_nonempty ⟨h, hS'⟩ gt
    have ys : ∑ a ∈ S, y a = y h + y i + y j := by rw [Se, sum3 y h i j n]
    linarith
  refine own x ?_ y yK S hS le gt
  rcases hx with core | xK | xZ
  · exact Or.inl (core_hi core)
  · exact Or.inr xK
  · exact Or.inl (inZ x xZ).1

/-! ## Witness: a game where H1 fails

Pairs .35 for `01`, .28 otherwise; triples .45; four-sets .72 without player 0 or 1, else .68.
No triple is bad. H1 fails at the pair `01`, both ways. -/

def hn5 (S : Finset (Fin 5)) : ℕ :=
  if S.card = 2 then (if S = {0, 1} then 35 else 28) else if S.card = 3 then 45
  else if S.card = 4 then (if 0 ∈ S ∧ 1 ∈ S then 68 else 72) else if S.card = 5 then 100 else 0

noncomputable def hv (S : Finset (Fin 5)) : ℝ := hn5 S / 100

theorem hn_two : ∀ p q : Fin 5, p ≠ q →
    hn5 {p, q} = 28 ∨ (hn5 {p, q} = 35 ∧ ({p, q} : Finset (Fin 5)) = {0, 1}) := by decide

theorem hn_three : ∀ U : Finset (Fin 5), U.card = 3 → hn5 U = 45 := by decide

theorem hn_four : ∀ U : Finset (Fin 5), U.card = 4 → hn5 U = 68 ∨ hn5 U = 72 := by decide

theorem hval (S : Finset (Fin 5)) (k : ℕ) (h : hn5 S = k) : hv S = k / 100 := by
  unfold hv; rw [h]

theorem hregion : Game hv := by
  refine ⟨?_, fun i => ?_, fun S c => ?_, fun S c => ?_, fun S c => ?_, ?_⟩
  · rw [hval _ 100 (by decide)]; norm_num
  · rw [hval _ 0 (by simp [hn5])]; norm_num
  · obtain ⟨p, q, pq, e⟩ := Finset.card_eq_two.1 c
    rw [e]
    rcases hn_two p q pq with a | a
    · rw [hval _ 28 a]; norm_num
    · rw [hval _ 35 a.1]; norm_num
  · rw [hval _ 45 (hn_three S c)]; norm_num
  · rcases hn_four S c with a | a
    · rw [hval _ 68 a]; norm_num
    · rw [hval _ 72 a]; norm_num
  · rw [hval _ 0 (by decide)]; norm_num

theorem witnessH : (∀ p q : Fin 5, p ≠ q → Pn hv p q ≤ hv {p, q}) ∧
    ¬ Arm hv 0 (lv hv 0) ∧ (Zp hv 0 1).Nonempty ∧
    ∃ Kh : Fin 5 → Set (Fin 5 → ℝ), Kh 0 = Seg' hv 0 2 ∪ Zs hv 0 ∧
    ∀ z ∈ VNM.imputations hv, z ∉ VNM.core hv ∪ ⋃ h, Kh h →
      ∃ x ∈ VNM.core hv ∪ ⋃ h, Kh h, VNM.Dominates hv x z := by
  have H := hregion
  have w : ∀ p q : Fin 5, p ≠ q → 28 / 100 ≤ hv {p, q} ∧ hv {p, q} ≤ 35 / 100 := fun p q pq => by
    rcases hn_two p q pq with a | a
    · rw [hval _ 28 a]; norm_num
    · rw [hval _ 35 a.1]; norm_num
  have w28 : ∀ p q : Fin 5, p ≠ q → ({p, q} : Finset (Fin 5)) ≠ {0, 1} → hv {p, q} = 28 / 100 :=
    fun p q pq ne => by
      rcases hn_two p q pq with a | a
      · rw [hval _ 28 a]; norm_num
      · exact absurd a.2 ne
  have t : ∀ U : Finset (Fin 5), U.card = 3 → hv U = 45 / 100 := fun U c => by
    rw [hval _ 45 (hn_three U c)]; norm_num
  -- the level of every player is its free level
  have lvf : ∀ h : Fin 5, lv hv h = fv hv h := by
    intro h
    refine le_antisymm (lv_le h _ ⟨le_rfl, fun x y hx hy xy => ?_⟩) (le_max_left _ _)
    have rest : ∀ h x y : Fin 5, x ≠ h → y ≠ h → x ≠ y →
        ∃ s t : Fin 5, [h, x, y, s, t].Nodup ∧ (Finset.univ \ {x, y}).card = 3 := by
      decide +kernel
    obtain ⟨s, t', n, c⟩ := rest h x y hx hy xy
    have f := three_f (v := hv) n
    have m := n
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true] at m
    obtain ⟨⟨-, -, hs, ht⟩, -⟩ := m
    have := (w h s hs).1
    have := (w h t' ht).1
    have := (w h x hx.symm).2
    have := (w h y hy.symm).2
    rw [t _ c]
    linarith
  have lvr : ∀ h : Fin 5, 4 / 100 ≤ lv hv h ∧ lv hv h ≤ 19 / 300 := by
    intro h
    rw [lvf h]
    have rest : ∀ h : Fin 5, ∃ a b c d : Fin 5, [h, a, b, c, d].Nodup := by decide +kernel
    obtain ⟨a, b, c, d, n⟩ := rest h
    have f := three_f (v := hv) n
    have m := n
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true] at m
    obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := m
    have one : hv {h, a} + hv {h, b} + hv {h, c} + hv {h, d} ≤ 119 / 100 := by
      have key : ∀ h p q r s : Fin 5, [h, p, q, r, s].Nodup →
          hn5 {h, p} + hn5 {h, q} + hn5 {h, r} + hn5 {h, s} ≤ 119 := by decide +kernel
      have k : ((hn5 {h, a} + hn5 {h, b} + hn5 {h, c} + hn5 {h, d} : ℕ) : ℝ) ≤ 119 := by
        exact_mod_cast key h a b c d n
      push_cast at k
      unfold hv
      linarith
    have := (w h a ha).1
    have := (w h b hb).1
    have := (w h c hc).1
    have := (w h d hd).1
    constructor <;> linarith
  have nb : ∀ h : Fin 5, ∀ U ∈ tri h, Ex hv h U ≤ 0 := by
    intro h U hU
    simp only [tri, Finset.mem_filter, Finset.mem_powersetCard] at hU
    have s : ∑ j ∈ U.erase h, (28 / 100 : ℝ) ≤ ∑ j ∈ U.erase h, hv {h, j} :=
      Finset.sum_le_sum fun j hj => (w h j (Finset.ne_of_mem_erase hj).symm).1
    rw [Finset.sum_const, Finset.card_erase_of_mem hU.2, hU.1.2] at s
    norm_num at s
    have := (lvr h).2
    unfold Ex X
    rw [t U hU.1.2]
    linarith
  have h5 : ∀ p q : Fin 5, p ≠ q → Pn hv p q ≤ hv {p, q} := by
    intro p q pq
    have key : ∀ p q : Fin 5, p ≠ q → (Finset.univ \ {p, q}).card = 3 ∧
        ∀ j ∈ Finset.univ \ {p, q}, ({p, q, j} : Finset (Fin 5)).card = 3 := by decide
    have s : ∑ j ∈ Finset.univ \ {p, q}, hv {p, q, j}
        = ∑ j ∈ Finset.univ \ {p, q}, (45 / 100 : ℝ) :=
      Finset.sum_congr rfl fun j hj => t _ ((key p q pq).2 j hj)
    unfold Pn
    rw [s, Finset.sum_const, (key p q pq).1]
    have := (w p q pq).1
    norm_num
    linarith
  have er : ∀ u : Fin 5, hv (Finset.univ.erase u) = if u = 0 ∨ u = 1 then 72 / 100 else 68 / 100 := by
    intro u
    have key : ∀ u : Fin 5, hn5 (Finset.univ.erase u) = if u = 0 ∨ u = 1 then 72 else 68 := by
      decide
    unfold hv
    rw [key u]
    split <;> norm_num
  have p01 : hv {0, 1} = 35 / 100 := by rw [hval _ 35 (by decide)]; norm_num
  have p10 : hv {1, 0} = 35 / 100 := by rw [Finset.pair_comm]; exact p01
  -- the players 2, 3, 4 satisfy H1
  have h1 : ∀ h : Fin 5, h ≠ 0 → h ≠ 1 → Arm hv h (lv hv h) := by
    intro h h0 h1 u hu
    have a : hv {h, u} = 28 / 100 := by
      refine w28 h u hu.symm fun c => ?_
      have key : ∀ h u : Fin 5, ({h, u} : Finset (Fin 5)) = {0, 1} → h = 0 ∨ h = 1 := by decide
      exact (key h u c).elim h0 h1
    have := (lvr h).1
    rw [a, er u]
    split <;> linarith
  have l0 : lv hv 0 = 19 / 300 := by
    rw [lvf]
    have f := three_f (v := hv) (h := 0) (a := 1) (b := 2) (c := 3) (d := 4) (by decide)
    rw [p01, w28 0 2 (by decide) (by decide), w28 0 3 (by decide) (by decide),
      w28 0 4 (by decide) (by decide)] at f
    linarith
  have na : ¬ Arm hv 0 (lv hv 0) := fun a => by
    have := a 1 (by decide)
    rw [p01, er 1, l0] at this
    simp at this
    norm_num at this
  have ne : (Zp hv 0 1).Nonempty := by
    have n : [(0 : Fin 5), 1, 2, 3, 4].Nodup := by decide
    have f := three_f (v := hv) n
    have lf := lvf 0
    have E : ∀ i j : Fin 5, [(0 : Fin 5), i, j].Nodup → Ex hv 0 {0, i, j} ≤ 0 :=
      fun i j m => nb 0 _ (tri_mem 0 i j m)
    have a := E 2 3 (by decide)
    have b := E 2 4 (by decide)
    have c := E 3 4 (by decide)
    obtain ⟨x, xm, -⟩ := mem_Zp H n 0 0 0 0 le_rfl (by rw [p01, er 1, l0]; simp; norm_num)
      le_rfl le_rfl le_rfl (by rw [lf]; ring) (by linarith) (by linarith) (by linarith)
    exact ⟨x, xm⟩
  refine ⟨h5, na, ne, ![Seg' hv 0 2 ∪ Zs hv 0, Seg' hv 1 2 ∪ Zs hv 1, Seg' hv 2 0, Seg' hv 3 0,
    Seg' hv 4 0], rfl, external_of_props H h5 _ fun h => ?_⟩
  fin_cases h
  · exact propsH H (weakG H (by decide) (nb 0))
  · exact propsH H (weakG H (by decide) (nb 1))
  · exact propsG H (by decide) (nb 2) (h1 2 (by decide) (by decide))
  · exact propsG H (by decide) (nb 3) (h1 3 (by decide) (by decide))
  · exact propsG H (by decide) (nb 4) (h1 4 (by decide) (by decide))

#print axioms propsH
#print axioms ownH
#print axioms weakTwo
#print axioms weakM
#print axioms ownTwo_hi
#print axioms ownM_hi
#print axioms witnessH

end VNM.Tops
