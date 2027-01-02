import Joint5

/-!
# Types G and A (THEOREM-H5-frozen-v4, sections [9] to [12] and [24])

`h` is the player, `a b c d` the partners, `g = lv v h` the level, `f = fv v h`.
H1 at every pair `(u,h)`, assumed in these sections, is `Arm v h (lv v h)`.
`Props v h Kh` is the list of the four hypotheses of `gluing` for the player `h`, in the stronger
form with `z` only outside `Kh` and the core.
-/

open Finset

namespace VNM.Tops

variable {v : Finset (Fin 5) → ℝ}

/-! ## The four properties and the joining of players -/

/-- (L), (B1), (B2), (B3) for the player `h` with the set `Kh`. -/
structure Props (v : Finset (Fin 5) → ℝ) (h : Fin 5) (Kh : Set (Fin 5 → ℝ)) : Prop where
  L : ∀ z ∈ VNM.imputations v, z ∉ Kh → z ∉ VNM.core v → ¬ Lev v h (z h) →
    ∃ x ∈ Kh ∪ VNM.core v, VNM.Dominates v x z
  B1 : ∀ j : Fin 5, j ≠ h → ∀ z ∈ VNM.imputations v, z ∉ Kh → z ∉ VNM.core v →
    z h + z j < v {h, j} → Lev v h (z h) → ¬ Thr v h j (z h) →
    ∃ x ∈ Kh ∪ VNM.core v, VNM.Dominates v x z
  B2 : ∀ S : Finset (Fin 5), S.card = 3 → h ∈ S → ∀ z ∈ VNM.imputations v, z ∉ Kh →
    z ∉ VNM.core v → (∀ p q : Fin 5, p ≠ q → v {p, q} ≤ z p + z q) → (∀ i, Lev v i (z i)) →
    ∑ i ∈ S, z i < v S → ¬ Safe v h S z → ∃ x ∈ Kh ∪ VNM.core v, VNM.Dominates v x z
  B3 : ∀ t : Fin 5, h ≠ t → ∀ z ∈ VNM.imputations v, z ∉ Kh → z ∉ VNM.core v →
    (∀ i, Lev v i (z i)) → (∀ p q : Fin 5, p ≠ q → v {p, q} ≤ z p + z q) →
    (∀ a b c : Fin 5, [a, b, c].Nodup → v {a, b, c} ≤ z a + z b + z c) →
    ∑ i ∈ Finset.univ.erase t, z i < v (Finset.univ.erase t) →
    z h < v {t, h} - (1 - v (Finset.univ.erase t)) → ∃ x ∈ Kh ∪ VNM.core v, VNM.Dominates v x z

/-- External stability for any mixture of players that have the four properties. -/
theorem external_of_props (H : Game v) (h5 : H5 v) (Kh : Fin 5 → Set (Fin 5 → ℝ))
    (P : ∀ h, Props v h (Kh h)) :
    ∀ z ∈ VNM.imputations v, z ∉ VNM.core v ∪ ⋃ h, Kh h →
      ∃ x ∈ VNM.core v ∪ ⋃ h, Kh h, VNM.Dominates v x z := by
  have sub : ∀ h, Kh h ⊆ VNM.core v ∪ ⋃ h, Kh h := fun h x hx =>
    Or.inr (Set.mem_iUnion.2 ⟨h, hx⟩)
  have out : ∀ h (z : Fin 5 → ℝ), z ∉ VNM.core v ∪ ⋃ h, Kh h → z ∉ Kh h ∧ z ∉ VNM.core v :=
    fun h z n => ⟨fun c => n (sub h c), fun c => n (Or.inl c)⟩
  refine gluing H h5 _ Kh (fun x hx => Or.inl hx) sub ?_ ?_ ?_ ?_
  · intro h z hz n l
    exact (P h).L z hz (out h z n).1 (out h z n).2 l
  · intro h j hj z hz n a b c
    exact (P h).B1 j hj z hz (out h z n).1 (out h z n).2 a b c
  · intro h S c m z hz n p l s ns
    exact (P h).B2 S c m z hz (out h z n).1 (out h z n).2 p l s ns
  · intro h t ht z hz n l p q r s
    obtain ⟨x, hx, d⟩ := (P h).B3 t ht z hz (out h z n).1 (out h z n).2 l p q r s
    exact ⟨x, hx.elim (fun c => sub h c) (fun c => Or.inl c), d⟩

/-! ## Levels and excesses -/

theorem lv_le (i : Fin 5) (t : ℝ) (h : Lev v i t) : lv v i ≤ t := by
  refine max_le h.1 (Finset.sup'_le _ _ fun A hA => ?_)
  rw [Finset.mem_powersetCard] at hA
  obtain ⟨x, y, xy, rfl⟩ := Finset.card_eq_two.1 hA.2
  have hx := Finset.ne_of_mem_erase (hA.1 (Finset.mem_insert_self x {y}))
  have hy := Finset.ne_of_mem_erase (hA.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))
  rw [Finset.sum_pair xy]
  exact h.2 x y hx hy xy

/-- Five distinct labels list all players. -/
theorem univ5 {h a b c d : Fin 5} (n : [h, a, b, c, d].Nodup) :
    (Finset.univ : Finset (Fin 5)) = {h, a, b, c, d} := by
  have : [h, a, b, c, d].toFinset = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [List.toFinset_card_of_nodup n]; rfl)
  rw [← this]; simp

theorem sum5 (x : Fin 5 → ℝ) {h a b c d : Fin 5} (n : [h, a, b, c, d].Nodup) :
    ∑ i, x i = x h + x a + x b + x c + x d := by
  have e := univ5 n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n
  rw [e, Finset.sum_insert (by simp [ha, hb, hc, hd]), sum4 x a b c d (by
    simp [ab, ac, ad, bc, bd, cd])]
  ring

theorem three_f {h a b c d : Fin 5} (n : [h, a, b, c, d].Nodup) :
    3 * fv v h = v {h, a} + v {h, b} + v {h, c} + v {h, d} - 1 := by
  have e := univ5 n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n
  have E : Finset.univ.erase h = {a, b, c, d} := by
    rw [e, Finset.erase_insert (by simp [ha, hb, hc, hd])]
  unfold fv
  rw [E, sum4 (fun j => v {h, j}) a b c d (by simp [ab, ac, ad, bc, bd, cd])]
  ring

/-- The level expression of the pair `x y` of partners: `(w_x + w_y + v(h j k) - 1) / 2 <= l_h`. -/
theorem arm_le_lv {h j k x y : Fin 5} (n : [h, j, k, x, y].Nodup) :
    (v {h, x} + v {h, y} + v {h, j, k} - 1) / 2 ≤ lv v h := by
  have e := univ5 n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n
  obtain ⟨⟨hj, hk, hx, hy⟩, ⟨jk, jx, jy⟩, ⟨kx, ky⟩, xy⟩ := n
  have E : (Finset.univ \ {x, y} : Finset (Fin 5)) = {h, j, k} := by
    rw [e]; ext i
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor
    · rintro ⟨r | r | r | r | r, n1, n2⟩
      · exact Or.inl r
      · exact Or.inr (Or.inl r)
      · exact Or.inr (Or.inr r)
      · exact absurd r n1
      · exact absurd r n2
    · rintro (rfl | rfl | rfl)
      · exact ⟨Or.inl rfl, hx, hy⟩
      · exact ⟨Or.inr (Or.inl rfl), jx, jy⟩
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), kx, ky⟩
  have := (lev_lv (v := v) h).2 x y (Ne.symm hx) (Ne.symm hy) xy
  rwa [E] at this

/-- `E_U <= Delta = 3 (l_h - f_h)`. -/
theorem ex_le {h j k x y : Fin 5} (n : [h, j, k, x, y].Nodup) :
    Ex v h {h, j, k} ≤ 3 * (lv v h - fv v h) := by
  have a := arm_le_lv (v := v) n
  have f := three_f (v := v) n
  have n3 : [h, j, k].Nodup := n.sublist (by
    exact List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _
      (List.nil_sublist _))))
  unfold Ex
  rw [X_triple h j k n3]
  linarith

/-- A player has at most one bad triple (types G and A). -/
def OneBad (v : Finset (Fin 5) → ℝ) (h : Fin 5) : Prop :=
  ∀ U ∈ tri h, ∀ U' ∈ tri h, 0 < Ex v h U → 0 < Ex v h U' → U = U'

theorem lev_of_good {h : Fin 5} {U : Finset (Fin 5)} (g : Ex v h U ≤ 0) : Lev v h (-X v h U) :=
  (lev_lv h).mono (by unfold Ex at g; linarith)

theorem lv_nonneg_delta {h a b c d : Fin 5} (n : [h, a, b, c, d].Nodup) : fv v h ≤ lv v h := by
  have := three_f (v := v) n
  exact le_max_left _ _

/-! ## (B1), (B2), (B3): the same for types G and A -/

theorem ex_sum {h : Fin 5} (one : OneBad v h) {j k x y j' k' x' y' : Fin 5}
    (n : [h, j, k, x, y].Nodup) (n' : [h, j', k', x', y'].Nodup)
    (ne : ({h, j, k} : Finset (Fin 5)) ≠ {h, j', k'}) :
    Ex v h {h, j, k} + Ex v h {h, j', k'} ≤ 3 * (lv v h - fv v h) := by
  have e1 := ex_le (v := v) n
  have e2 := ex_le (v := v) n'
  have d0 : fv v h ≤ lv v h := le_max_left _ _
  have m : ∀ {j k x y : Fin 5}, [h, j, k, x, y].Nodup → ({h, j, k} : Finset (Fin 5)) ∈ tri h := by
    intro j k x y n
    exact tri_mem h j k (n.sublist (List.Sublist.cons_cons _ (List.Sublist.cons_cons _
      (List.Sublist.cons_cons _ (List.nil_sublist _)))))
  by_cases b : 0 < Ex v h {h, j, k}
  · have g : Ex v h {h, j', k'} ≤ 0 := not_lt.1 fun c => ne (one _ (m n) _ (m n') b c)
    linarith
  · linarith

theorem thr_of {h j : Fin 5} {t : ℝ} (one : OneBad v h) (h1 : Arm v h (lv v h))
    (l : Lev v h t) : Thr v h j t := by
  refine ⟨l, h1.mono (lv_le h t l), fun U U' c m c' m' cp => ?_⟩
  have mem : ∀ W : Finset (Fin 5), W.card = 3 → h ∈ W → W ∈ tri h := fun W a b => by
    simp only [tri, Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨⟨Finset.subset_univ _, a⟩, b⟩
  by_cases b : 0 < Ex v h U
  · have g : Ex v h U' ≤ 0 :=
      not_lt.1 fun d => cp.1 (one _ (mem U c m) _ (mem U' c' m') b d)
    exact Or.inr (Or.inl (lev_of_good g))
  · exact Or.inl (lev_of_good (not_lt.1 b))

/-- Lemma R for a player with at most one bad triple: safe at every triple for every point that
holds the pairs and is at or above the level of `h`. -/
theorem safe_of (one : OneBad v h) (h1 : Arm v h (lv v h)) (z : Fin 5 → ℝ)
    (P2 : ∀ p q : Fin 5, p ≠ q → v {p, q} ≤ z p + z q) (l : Lev v h (z h))
    (S : Finset (Fin 5)) (Sc : S.card = 3) (hS : h ∈ S) : Safe v h S z := by
  have L := lv_le h _ l
  refine ⟨l, fun a o ha ho ao => ?_⟩
  obtain ⟨j, k, jk, e⟩ := Finset.card_eq_two.1
    (show (S.erase h).card = 2 by rw [Finset.card_erase_of_mem hS, Sc])
  have Se : S = {h, j, k} := by rw [← e, Finset.insert_erase hS]
  have mj : j ∈ S.erase h := by rw [e]; simp
  have mk : k ∈ S.erase h := by rw [e]; simp
  have hj : h ≠ j := (Finset.ne_of_mem_erase mj).symm
  have hk : h ≠ k := (Finset.ne_of_mem_erase mk).symm
  have aS := ha; have oS := ho
  rw [Se] at aS oS
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at aS oS
  obtain ⟨ah, aj, ak⟩ := aS
  obtain ⟨oh, oj, ok⟩ := oS
  have N : ∀ p q r s : Fin 5, h ≠ p → h ≠ q → h ≠ r → h ≠ s → p ≠ q → p ≠ r → p ≠ s →
      q ≠ r → q ≠ s → r ≠ s → [h, p, q, r, s].Nodup := by
    intro p q r s a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
    simp [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10]
  -- the three rows, for the two other members `p`, `q` of `S`
  have rows : ∀ p q : Fin 5, h ≠ p → h ≠ q → p ≠ q → a ≠ p → a ≠ q → o ≠ p → o ≠ q →
      v {h, a, o} + v {h, p, q} - 1 ≤ z h ∧
      v {h, a} + v {h, p, o} - z h - (z h + z p) ≤ 1 - v {h, p, q} ∧
      v {h, p, a} + v {h, q, o} ≤ 1 + z h := by
    intro p q hp hq pq ap aq op oq
    have n1 : [h, p, q, a, o].Nodup := N p q a o hp hq (Ne.symm ah) (Ne.symm oh) pq (Ne.symm ap) (Ne.symm op)
      (Ne.symm aq) (Ne.symm oq) ao
    have n2 : [h, a, o, p, q].Nodup := N a o p q (Ne.symm ah) (Ne.symm oh) hp hq ao ap aq op oq pq
    have n3 : [h, p, o, a, q].Nodup := N p o a q hp (Ne.symm oh) (Ne.symm ah) hq (Ne.symm op) (Ne.symm ap) pq
      (Ne.symm ao) oq aq
    have n4 : [h, p, a, q, o].Nodup := N p a q o hp (Ne.symm ah) hq (Ne.symm oh) (Ne.symm ap) pq (Ne.symm op) aq ao (Ne.symm oq)
    have n5 : [h, q, o, p, a].Nodup := N q o p a hq (Ne.symm oh) hp (Ne.symm ah) (Ne.symm oq) (Ne.symm pq) (Ne.symm aq) op (Ne.symm ao) (Ne.symm ap)
    have f := three_f (v := v) n1
    have s3 : ∀ x y : Fin 5, [h, x, y].Nodup → X v h {h, x, y} = v {h, x, y} - v {h, x} - v {h, y} :=
      fun x y => X_triple h x y
    have t : ∀ x y r s : Fin 5, [h, x, y, r, s].Nodup → [h, x, y].Nodup := fun x y r s n =>
      n.sublist (List.Sublist.cons_cons _ (List.Sublist.cons_cons _
        (List.Sublist.cons_cons _ (List.nil_sublist _))))
    have d1 : ({h, a, o} : Finset (Fin 5)) ≠ {h, p, q} := by
      intro c
      have : a ∈ ({h, p, q} : Finset (Fin 5)) := by rw [← c]; simp
      simp [ah, ap, aq] at this
    have d2 : ({h, p, q} : Finset (Fin 5)) ≠ {h, p, o} := by
      intro c
      have : o ∈ ({h, p, q} : Finset (Fin 5)) := by rw [c]; simp
      simp [oh, op, oq] at this
    have d3 : ({h, p, a} : Finset (Fin 5)) ≠ {h, q, o} := by
      intro c
      have : a ∈ ({h, q, o} : Finset (Fin 5)) := by rw [← c]; simp
      simp [ah, aq, ao] at this
    have r1 := ex_sum one n2 n1 d1
    have r2 := ex_sum one n1 n3 d2
    have r3 := ex_sum one n4 n5 d3
    unfold Ex at r1 r2 r3
    rw [s3 a o (t _ _ _ _ n2), s3 p q (t _ _ _ _ n1)] at r1
    rw [s3 p q (t _ _ _ _ n1), s3 p o (t _ _ _ _ n3)] at r2
    rw [s3 p a (t _ _ _ _ n4), s3 q o (t _ _ _ _ n5)] at r3
    refine ⟨by linarith, ?_, by linarith⟩
    have := P2 h p hp
    linarith
  have A1 : v {h, a} - (1 - v (Finset.univ.erase a)) ≤ z h :=
    (h1 a ah).trans L
  have R1 := rows j k hj hk jk aj ak oj ok
  have R2 := rows k j hk hj (Ne.symm jk) ak aj ok oj
  have Sjk : v S = v {h, j, k} := by rw [Se]
  have Skj : v {h, k, j} = v {h, j, k} := by rw [Finset.pair_comm]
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

/-- (B1), (B2), (B3) for types G and A, with any set `Kh`; only (L) depends on the pieces. -/
theorem props_of_L {h : Fin 5} (one : OneBad v h) (h1 : Arm v h (lv v h))
    (Kh : Set (Fin 5 → ℝ))
    (L : ∀ z ∈ VNM.imputations v, z ∉ Kh → z ∉ VNM.core v → ¬ Lev v h (z h) →
      ∃ x ∈ Kh ∪ VNM.core v, VNM.Dominates v x z) : Props v h Kh := by
  refine ⟨L, fun j _ z _ _ _ _ l nt => absurd (thr_of one h1 l) nt,
    fun S Sc hS z _ _ _ P2 l _ ns => absurd (safe_of one h1 z P2 (l h) S Sc hS) ns,
    fun t ht z _ _ _ l _ _ _ c => ?_⟩
  have a := h1 t (Ne.symm ht)
  have L' := lv_le h _ (l h)
  rw [Finset.pair_comm] at c
  linarith

/-! ## Points with prescribed coordinates -/

/-- The point with value `p` at `h`, `q` at `a`, `r` at `b`, `s` at `c`, `t` at `d`. -/
noncomputable def pt (h a b c : Fin 5) (p q r s t : ℝ) : Fin 5 → ℝ :=
  fun i => if i = h then p else if i = a then q else if i = b then r else if i = c then s else t

theorem pt_vals {h a b c d : Fin 5} (n : [h, a, b, c, d].Nodup) (p q r s t : ℝ) :
    pt h a b c p q r s t h = p ∧ pt h a b c p q r s t a = q ∧ pt h a b c p q r s t b = r ∧
    pt h a b c p q r s t c = s ∧ pt h a b c p q r s t d = t := by
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n
  simp [pt, (Ne.symm ha), (Ne.symm hb), (Ne.symm hc), (Ne.symm hd), (Ne.symm ab), (Ne.symm ac), (Ne.symm ad), (Ne.symm bc), (Ne.symm bd),
    (Ne.symm cd)]

theorem imp_of (H : Game v) {h a b c d : Fin 5} (n : [h, a, b, c, d].Nodup) (x : Fin 5 → ℝ)
    (s : x h + x a + x b + x c + x d = 1) (h0 : 0 ≤ x h) (a0 : 0 ≤ x a) (b0 : 0 ≤ x b)
    (c0 : 0 ≤ x c) (d0 : 0 ≤ x d) : x ∈ VNM.imputations v := by
  refine ⟨by rw [sum5 x n, H.univ]; exact s, fun i => ?_⟩
  rw [H.single]
  have m : i ∈ ({h, a, b, c, d} : Finset (Fin 5)) := univ5 n ▸ Finset.mem_univ i
  simp only [Finset.mem_insert, Finset.mem_singleton] at m
  rcases m with rfl | rfl | rfl | rfl | rfl <;> assumption

theorem dom_pair {x z : Fin 5 → ℝ} {p q : Fin 5} (pq : p ≠ q) (s : x p + x q ≤ v {p, q})
    (a : z p < x p) (b : z q < x q) : VNM.Dominates v x z := by
  refine ⟨{p, q}, Finset.insert_nonempty _ _, by rw [Finset.sum_pair pq]; exact s, fun i hi => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl <;> assumption

theorem dom_triple {x z : Fin 5 → ℝ} {p q r : Fin 5} (n : [p, q, r].Nodup)
    (s : x p + x q + x r ≤ v {p, q, r}) (a : z p < x p) (b : z q < x q) (c : z r < x r) :
    VNM.Dominates v x z := by
  refine ⟨{p, q, r}, Finset.insert_nonempty _ _, by rw [sum3 x p q r n]; exact s, fun i hi => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl <;> assumption

/-- Basic bounds: `w` in [.28,.35], `l_h <= 2/15`. -/
theorem w_bounds (H : Game v) {p q : Fin 5} (pq : p ≠ q) : 7/25 ≤ v {p, q} ∧ v {p, q} ≤ 7/20 :=
  H.two _ (Finset.card_pair pq)

theorem t_bounds (H : Game v) {p q r : Fin 5} (n : [p, q, r].Nodup) :
    9/20 ≤ v {p, q, r} ∧ v {p, q, r} ≤ 11/20 := by
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n
  exact H.three _ (by rw [Finset.card_insert_of_notMem (by simp [n.1.1, n.1.2]),
    Finset.card_pair n.2])

theorem lv_small (H : Game v) (h : Fin 5) : lv v h ≤ 2/15 := by
  refine lv_le h _ ⟨?_, fun x y hx hy xy => ?_⟩
  · have s : ∑ j ∈ Finset.univ.erase h, v {h, j} ≤ ∑ j ∈ Finset.univ.erase h, (7/20 : ℝ) :=
      Finset.sum_le_sum fun j hj => (w_bounds H (Finset.ne_of_mem_erase hj).symm).2
    have c : (Finset.univ.erase h).card = 4 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl
    rw [Finset.sum_const, c, nsmul_eq_mul, Nat.cast_ofNat] at s
    linarith
  · have a := (w_bounds H (p := h) (q := x) hx.symm).2
    have b := (w_bounds H (p := h) (q := y) hy.symm).2
    have c : (Finset.univ \ {x, y} : Finset (Fin 5)).card = 3 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_pair xy]; rfl
    have d := (H.three _ c).2
    linarith

/-- On the core the player is at or above the level. -/
theorem core_level (H : Game v) {x : Fin 5 → ℝ} (hx : x ∈ VNM.core v) (h : Fin 5) :
    lv v h ≤ x h := by
  have s1 : ∑ i, x i = 1 := by rw [hx.1.1, H.univ]
  have sp : ∑ i ∈ Finset.univ.erase h, x i = 1 - x h := by
    have := Finset.sum_erase_add Finset.univ x (Finset.mem_univ h)
    linarith
  have c : (Finset.univ.erase h).card = 4 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl
  have pair : ∀ j, j ≠ h → v {h, j} ≤ x h + x j := fun j hj => by
    have := hx.2 {h, j}
    rwa [Finset.sum_pair (Ne.symm hj)] at this
  refine lv_le h _ ⟨?_, fun a b ha hb ab => ?_⟩
  · have s : ∑ j ∈ Finset.univ.erase h, v {h, j} ≤ ∑ j ∈ Finset.univ.erase h, (x h + x j) :=
      Finset.sum_le_sum fun j hj => pair j (Finset.ne_of_mem_erase hj)
    rw [Finset.sum_add_distrib, Finset.sum_const, c, nsmul_eq_mul, Nat.cast_ofNat, sp] at s
    linarith
  · have p := pair a ha
    have q := pair b hb
    have U := hx.2 (Finset.univ \ {a, b})
    have d : ∑ i ∈ Finset.univ \ {a, b}, x i + (x a + x b) = 1 := by
      rw [← Finset.sum_pair ab, Finset.sum_sdiff (Finset.subset_univ _), s1]
    linarith

/-! ## Type G: the segment -/

/-- The segment of the player `h` with moving partner `s`:
`x_h <= f_h`, `x_j = w_j - f_h` for `j ≠ s`, `x_s = w_s - x_h`. -/
def Seg' (v : Finset (Fin 5) → ℝ) (h s : Fin 5) : Set (Fin 5 → ℝ) :=
  {x | x ∈ VNM.imputations v ∧ x h ≤ fv v h ∧ ∀ j, j ≠ h → j ≠ s → x j = v {h, j} - fv v h}

theorem lv_of_good {h : Fin 5} (g : ∀ U ∈ tri h, Ex v h U ≤ 0) : lv v h = fv v h := by
  refine le_antisymm (lv_le h _ ⟨le_rfl, fun a b ha hb ab => ?_⟩) (le_max_left _ _)
  by_contra c
  obtain ⟨j, k, jk, e⟩ := Finset.card_eq_two.1 (show (Finset.univ.erase h \ {a, b}).card = 2 by
    rw [Finset.card_sdiff_of_subset (by simp [Finset.insert_subset_iff, ha, hb]),
      Finset.card_pair ab, Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)
  have mj : j ∈ Finset.univ.erase h \ {a, b} := by rw [e]; simp
  have mk : k ∈ Finset.univ.erase h \ {a, b} := by rw [e]; simp
  simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
    Finset.mem_singleton, not_or] at mj mk
  have n : [h, j, k, a, b].Nodup := by
    simp [Ne.symm mj.1, Ne.symm mk.1, (Ne.symm ha), (Ne.symm hb), jk, mj.2.1, mj.2.2, mk.2.1, mk.2.2, ab]
  have n3 : [h, j, k].Nodup := by
    simp [Ne.symm mj.1, Ne.symm mk.1, jk]
  have E : (Finset.univ \ {a, b} : Finset (Fin 5)) = {h, j, k} := by
    have : (Finset.univ \ {a, b} : Finset (Fin 5)) = insert h (Finset.univ.erase h \ {a, b}) := by
      ext i
      by_cases hi : i = h
      · subst hi; simp [(Ne.symm ha), (Ne.symm hb)]
      · simp [hi]
    rw [this, e]
  rw [E] at c
  have f := three_f (v := v) n
  have l : (v {h, a} + v {h, b} + v {h, j, k} - 1) / 2 ≤ lv v h := arm_le_lv n
  have := g _ (tri_mem h j k n3)
  unfold Ex at this
  rw [X_triple h j k n3] at this
  linarith

theorem segment_L (H : Game v) {h s : Fin 5} (hs : h ≠ s) (g : ∀ U ∈ tri h, Ex v h U ≤ 0) :
    ∀ z ∈ VNM.imputations v, z ∉ Seg' v h s → ¬ Lev v h (z h) →
      ∃ x ∈ Seg' v h s ∪ VNM.core v, VNM.Dominates v x z := by
  intro z hz zK nl
  have zf : z h < fv v h := by
    rw [← lv_of_good g]
    exact not_le.1 fun c => nl ((lev_lv h).mono c)
  have z0 : ∀ i, 0 ≤ z i := fun i => by have := hz.2 i; rwa [H.single] at this
  obtain ⟨c1, c2, c3, n⟩ : ∃ c1 c2 c3 : Fin 5, [h, s, c1, c2, c3].Nodup := by
    obtain ⟨c, d, e, n⟩ := rest2 h s hs
    exact ⟨c, d, e, n⟩
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨-, h1, h2, h3⟩, ⟨s1, s2, s3⟩, ⟨c12, c13⟩, c23⟩ := n0
  have f3 := three_f (v := v) n
  have zs : z h + z s + z c1 + z c2 + z c3 = 1 := by
    rw [← sum5 z n, hz.1, H.univ]
  have f0 : fv v h ≤ 2/15 := (le_max_left _ _).trans (lv_small H h)
  have ws := w_bounds H hs
  have w1 := w_bounds H h1
  have w2 := w_bounds H h2
  have w3 := w_bounds H h3
  have mem : ∀ t : ℝ, 0 ≤ t → t ≤ fv v h →
      pt h s c1 c2 t (v {h, s} - t) (v {h, c1} - fv v h) (v {h, c2} - fv v h)
        (v {h, c3} - fv v h) ∈ Seg' v h s := by
    intro t t0 tf
    obtain ⟨p, q, r, u, w⟩ := pt_vals n t (v {h, s} - t) (v {h, c1} - fv v h)
      (v {h, c2} - fv v h) (v {h, c3} - fv v h)
    refine ⟨imp_of H n _ (by rw [p, q, r, u, w]; linarith) (by rw [p]; exact t0)
      (by rw [q]; linarith [ws.1]) (by rw [r]; linarith [w1.1]) (by rw [u]; linarith [w2.1])
      (by rw [w]; linarith [w3.1]), by rw [p]; exact tf, fun j jh js => ?_⟩
    have m : j ∈ ({h, s, c1, c2, c3} : Finset (Fin 5)) := univ5 n ▸ Finset.mem_univ j
    simp only [Finset.mem_insert, Finset.mem_singleton] at m
    rcases m with rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl jh
    · exact absurd rfl js
    · exact r
    · exact u
    · exact w
  have f00 : 0 ≤ fv v h := le_trans (z0 h) zf.le
  have T := mem (fv v h) f00 le_rfl
  obtain ⟨tp, tq, tr, tu, tw⟩ := pt_vals n (fv v h) (v {h, s} - fv v h) (v {h, c1} - fv v h)
    (v {h, c2} - fv v h) (v {h, c3} - fv v h)
  by_cases a1 : z c1 < v {h, c1} - fv v h
  · exact ⟨_, Or.inl T, dom_pair h1 (by rw [tp, tr]; linarith) (by rw [tp]; exact zf)
      (by rw [tr]; exact a1)⟩
  by_cases a2 : z c2 < v {h, c2} - fv v h
  · exact ⟨_, Or.inl T, dom_pair h2 (by rw [tp, tu]; linarith) (by rw [tp]; exact zf)
      (by rw [tu]; exact a2)⟩
  by_cases a3 : z c3 < v {h, c3} - fv v h
  · exact ⟨_, Or.inl T, dom_pair h3 (by rw [tp, tw]; linarith) (by rw [tp]; exact zf)
      (by rw [tw]; exact a3)⟩
  have le : z h + z s ≤ v {h, s} := by
    linarith [not_lt.1 a1, not_lt.1 a2, not_lt.1 a3]
  rcases eq_or_lt_of_le le with eq | lt
  · exfalso
    apply zK
    have e1 : z c1 = v {h, c1} - fv v h := by
      linarith [not_lt.1 a1, not_lt.1 a2, not_lt.1 a3]
    have e2 : z c2 = v {h, c2} - fv v h := by
      linarith [not_lt.1 a1, not_lt.1 a2, not_lt.1 a3]
    have e3 : z c3 = v {h, c3} - fv v h := by
      linarith [not_lt.1 a1, not_lt.1 a2, not_lt.1 a3]
    refine ⟨hz, zf.le, fun j jh js => ?_⟩
    have m : j ∈ ({h, s, c1, c2, c3} : Finset (Fin 5)) := univ5 n ▸ Finset.mem_univ j
    simp only [Finset.mem_insert, Finset.mem_singleton] at m
    rcases m with rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl jh
    · exact absurd rfl js
    · exact e1
    · exact e2
    · exact e3
  · obtain ⟨t, t1, t2⟩ := exists_between (lt_min zf (show z h < v {h, s} - z s by linarith))
    have tf := t2.trans_le (min_le_left _ _)
    have ts := t2.trans_le (min_le_right _ _)
    have M := mem t (le_trans (z0 h) t1.le) tf.le
    obtain ⟨p, q, -, -, -⟩ := pt_vals n t (v {h, s} - t) (v {h, c1} - fv v h)
      (v {h, c2} - fv v h) (v {h, c3} - fv v h)
    exact ⟨_, Or.inl M, dom_pair hs (by rw [p, q]; linarith) (by rw [p]; exact t1)
      (by rw [q]; linarith)⟩

/-- Type G: the segment has the properties (L), (B1), (B2), (B3). -/
theorem propsG (H : Game v) {h s : Fin 5} (hs : h ≠ s) (g : ∀ U ∈ tri h, Ex v h U ≤ 0)
    (h1 : Arm v h (lv v h)) : Props v h (Seg' v h s) :=
  props_of_L (fun U hU _ _ b _ => absurd b (not_lt.2 (g U hU))) h1 _
    (fun z hz zK _ nl => segment_L H hs g z hz zK nl)

/-! ## Type A: the arm -/

/-- The arm of the player `h` with bad triple `hab` (sections [11], [12]). -/
def ArmA (v : Finset (Fin 5) → ℝ) (h a b c d : Fin 5) : Set (Fin 5 → ℝ) :=
  {x | x ∈ VNM.imputations v ∧ x c = v {h, c} - lv v h ∧ x d = v {h, d} - lv v h ∧
    x h + x a + x b = v {h, a, b} ∧
    ((v {h, a} + v {h, b} - v {h, a, b} ≤ x h ∧ x h ≤ lv v h ∧
        x a ≤ v {h, a} - (v {h, a} + v {h, b} - v {h, a, b}) ∧
        x b ≤ v {h, b} - (v {h, a} + v {h, b} - v {h, a, b})) ∨
      (x h ≤ v {h, a} + v {h, b} - v {h, a, b} ∧ x a = v {h, a} - x h ∧
        x b = v {h, b} - (v {h, a} + v {h, b} - v {h, a, b})))}

/-- `hab` is the bad triple of `h` and no other triple through `h` is bad. -/
structure TypeA (v : Finset (Fin 5) → ℝ) (h a b c d : Fin 5) : Prop where
  nodup : [h, a, b, c, d].Nodup
  bad : 0 < Ex v h {h, a, b}
  only : ∀ U ∈ tri h, 0 < Ex v h U → U = {h, a, b}

/-- The numbers of an arm: `g = (w_c + w_d + t - 1) / 2`, `s2 = g - Delta > 0`, `s2 < g`. -/
theorem armNums (H : Game v) {h a b c d : Fin 5} (A : TypeA v h a b c d) :
    2 * lv v h = v {h, c} + v {h, d} + v {h, a, b} - 1 ∧
    0 < v {h, a} + v {h, b} - v {h, a, b} ∧
    v {h, a} + v {h, b} - v {h, a, b} < lv v h := by
  have n := A.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have n3 : [h, a, b].Nodup := by simp [ha, hb, ab]
  have mT := tri_mem h a b n3
  have w := worst_excess h _ mT (fun U hU => by
    by_cases q : 0 < Ex v h U
    · rw [A.only U hU q]
    · exact le_trans (not_lt.1 q) A.bad.le) A.bad
  have f := three_f (v := v) n
  have b0 := A.bad
  unfold Ex at w b0
  rw [X_triple h a b n3] at w b0
  have w1 := w_bounds H ha
  have w2 := w_bounds H hb
  have t := t_bounds H n3
  refine ⟨by linarith, by linarith [w1.1, w2.1, t.2], by linarith⟩

set_option maxHeartbeats 2000000 in
theorem arm_L (H : Game v) {h a b c d : Fin 5} (A : TypeA v h a b c d) :
    ∀ z ∈ VNM.imputations v, z ∉ ArmA v h a b c d → ¬ Lev v h (z h) →
      ∃ x ∈ ArmA v h a b c d ∪ VNM.core v, VNM.Dominates v x z := by
  intro z hz zK nl
  have n := A.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have n3 : [h, a, b].Nodup := by simp [ha, hb, ab]
  obtain ⟨g2, s0, sg⟩ := armNums H A
  obtain ⟨g, hg⟩ : ∃ g, g = lv v h := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = v {h, a} + v {h, b} - v {h, a, b} := ⟨_, rfl⟩
  rw [← hg] at g2 sg
  rw [← hs] at s0 sg
  have zg : z h < g := by
    rw [hg]; exact not_le.1 fun q => nl ((lev_lv h).mono q)
  have z0 : ∀ i, 0 ≤ z i := fun i => by have := hz.2 i; rwa [H.single] at this
  have zs : z h + z a + z b + z c + z d = 1 := by
    rw [← sum5 z n, hz.1, H.univ]
  have g0 : g ≤ 2/15 := hg ▸ lv_small H h
  have wa := w_bounds H ha
  have wb := w_bounds H hb
  have wc := w_bounds H hc
  have wd := w_bounds H hd
  have tt := t_bounds H n3
  -- a point of the arm from its coordinates at h, a, b
  have mem : ∀ p q r : ℝ, p + q + r = v {h, a, b} → 0 ≤ p → 0 ≤ q → 0 ≤ r →
      ((s ≤ p ∧ p ≤ g ∧ q ≤ v {h, a} - s ∧ r ≤ v {h, b} - s) ∨
        (p ≤ s ∧ q = v {h, a} - p ∧ r = v {h, b} - s)) →
      pt h a b c p q r (v {h, c} - g) (v {h, d} - g) ∈ ArmA v h a b c d ∧
      pt h a b c p q r (v {h, c} - g) (v {h, d} - g) h = p ∧
      pt h a b c p q r (v {h, c} - g) (v {h, d} - g) a = q ∧
      pt h a b c p q r (v {h, c} - g) (v {h, d} - g) b = r ∧
      pt h a b c p q r (v {h, c} - g) (v {h, d} - g) c = v {h, c} - g ∧
      pt h a b c p q r (v {h, c} - g) (v {h, d} - g) d = v {h, d} - g := by
    intro p q r sum p0 q0 r0 part
    obtain ⟨e1, e2, e3, e4, e5⟩ := pt_vals n p q r (v {h, c} - g) (v {h, d} - g)
    refine ⟨⟨imp_of H n _ (by rw [e1, e2, e3, e4, e5]; linarith) (by rw [e1]; exact p0)
      (by rw [e2]; exact q0) (by rw [e3]; exact r0) (by rw [e4]; linarith [wc.1])
      (by rw [e5]; linarith [wd.1]), ?_, ?_, ?_, ?_⟩, e1, e2, e3, e4, e5⟩
    · rw [e4, hg]
    · rw [e5, hg]
    · rw [e1, e2, e3]; exact sum
    · rw [e1, e2, e3, ← hs, ← hg]; exact part
  -- the point at the level
  have P1 := mem g (v {h, a} - s - (g - s) / 2) (v {h, b} - s - (g - s) / 2)
    (by linarith) (by linarith) (by linarith [wa.1]) (by linarith [wb.1])
    (Or.inl ⟨sg.le, le_rfl, by linarith, by linarith⟩)
  obtain ⟨M, e1, e2, e3, e4, e5⟩ := P1
  by_cases cc : z c < v {h, c} - g
  · exact ⟨_, Or.inl M, dom_pair hc (by rw [e1, e4]; linarith) (by rw [e1]; exact zg)
      (by rw [e4]; exact cc)⟩
  by_cases dd : z d < v {h, d} - g
  · exact ⟨_, Or.inl M, dom_pair hd (by rw [e1, e5]; linarith) (by rw [e1]; exact zg)
      (by rw [e5]; exact dd)⟩
  have cc' := not_lt.1 cc
  have dd' := not_lt.1 dd
  have zT : z h + z a + z b ≤ v {h, a, b} := by linarith
  -- z on the arm
  have onArm : z h + z a + z b = v {h, a, b} →
      ((s ≤ z h ∧ z h ≤ g ∧ z a ≤ v {h, a} - s ∧ z b ≤ v {h, b} - s) ∨
        (z h ≤ s ∧ z a = v {h, a} - z h ∧ z b = v {h, b} - s)) → False := by
    intro sum part
    apply zK
    have ec : z c = v {h, c} - g := by linarith
    have ed : z d = v {h, d} - g := by linarith
    refine ⟨hz, by rw [← hg]; exact ec, by rw [← hg]; exact ed, sum, ?_⟩
    rw [← hs, ← hg]; exact part
  by_cases low : z h < s
  · by_cases za : z a < v {h, a} - z h
    · obtain ⟨p, p1, p2⟩ := exists_between
        (lt_min low (show z h < v {h, a} - z a by linarith))
      have ps := p2.trans_le (min_le_left _ _)
      have pa := p2.trans_le (min_le_right _ _)
      obtain ⟨M, e1, e2, -⟩ := mem p (v {h, a} - p) (v {h, b} - s) (by linarith)
        (le_trans (z0 h) p1.le) (by linarith [z0 a]) (by linarith [wb.1])
        (Or.inr ⟨ps.le, rfl, rfl⟩)
      exact ⟨_, Or.inl M, dom_pair ha (by rw [e1, e2]; linarith) (by rw [e1]; exact p1)
        (by rw [e2]; linarith)⟩
    have za' := not_lt.1 za
    have zb : z b ≤ v {h, b} - s := by linarith
    rcases eq_or_lt_of_le zb with eq | lt
    · exact absurd (onArm (by linarith) (Or.inr ⟨low.le, by linarith, eq⟩)) id
    obtain ⟨M, e1, -, e3, -⟩ := mem s (v {h, a} - s) (v {h, b} - s) (by linarith)
      s0.le (by linarith [wa.1]) (by linarith [wb.1]) (Or.inr ⟨le_rfl, rfl, rfl⟩)
    exact ⟨_, Or.inl M, dom_pair hb (by rw [e1, e3]; linarith) (by rw [e1]; exact low)
      (by rw [e3]; exact lt)⟩
  have high := not_lt.1 low
  by_cases za : z a < v {h, a} - s
  · by_cases zb : z b < v {h, b} - s
    · rcases eq_or_lt_of_le zT with eq | lt
      · exact absurd (onArm eq (Or.inl ⟨high, zg.le, za.le, zb.le⟩)) id
      -- a point of the arm above `z` on `h a b`
      obtain ⟨D, hD⟩ : ∃ D, D = v {h, a, b} - (z h + z a + z b) := ⟨_, rfl⟩
      have D0 : 0 < D := by linarith
      obtain ⟨R, hR⟩ : ∃ R, R = D + (lv v h - s) := ⟨_, rfl⟩
      rw [← hg] at hR
      have R0 : 0 < R := by linarith
      obtain ⟨r, hr⟩ : ∃ r, r = D / R := ⟨_, rfl⟩
      have r0 : 0 < r := hr ▸ div_pos D0 R0
      have r1 : r < 1 := by rw [hr, div_lt_one R0]; linarith
      have rR : r * R = D := by rw [hr]; field_simp
      have up : ∀ x u : ℝ, x < u → x < x + r * (u - x) ∧ x + r * (u - x) ≤ u := fun x u q => by
        have e0 : 0 < u - x := by linarith only [q]
        have e1 := mul_pos r0 e0
        have e2 := mul_le_of_le_one_left e0.le r1.le
        constructor <;> linarith only [e1, e2]
      have u1 := up _ _ zg
      have u2 := up _ _ za
      have u3 := up _ _ zb
      obtain ⟨M, e1, e2, e3, -⟩ := mem (z h + r * (g - z h)) (z a + r * (v {h, a} - s - z a))
        (z b + r * (v {h, b} - s - z b)) (by
          have : r * (g - z h) + r * (v {h, a} - s - z a) + r * (v {h, b} - s - z b) = D := by
            rw [← rR, hR]
            have : v {h, a, b} = v {h, a} + v {h, b} - s := by linarith
            rw [hD, this]; ring
          linarith)
        (by linarith [z0 h]) (by linarith [z0 a]) (by linarith [z0 b])
        (Or.inl ⟨by linarith, u1.2, u2.2, u3.2⟩)
      exact ⟨_, Or.inl M, dom_triple n3 (by rw [e1, e2, e3]; linarith [M.2.2.2.1, e1, e2, e3])
        (by rw [e1]; exact u1.1) (by rw [e2]; exact u2.1) (by rw [e3]; exact u3.1)⟩
    · have zb' := not_lt.1 zb
      have le : z h + z a ≤ v {h, a} := by linarith
      rcases eq_or_lt_of_le le with eq | lt
      · exact absurd (onArm (by linarith) (Or.inl ⟨high, zg.le, za.le, by linarith⟩)) id
      obtain ⟨p, p1, p2⟩ := exists_between
        (lt_min zg (show z h < v {h, a} - z a by linarith))
      have pg' := p2.trans_le (min_le_left _ _)
      have pa := p2.trans_le (min_le_right _ _)
      obtain ⟨M, e1, e2, -⟩ := mem p (v {h, a} - p) (v {h, b} - s) (by linarith)
        (le_trans (z0 h) p1.le) (by linarith [z0 a]) (by linarith [wb.1])
        (Or.inl ⟨by linarith, pg'.le, by linarith, le_rfl⟩)
      exact ⟨_, Or.inl M, dom_pair ha (by rw [e1, e2]; linarith) (by rw [e1]; exact p1)
        (by rw [e2]; linarith)⟩
  · have za' := not_lt.1 za
    have le : z h + z b ≤ v {h, b} := by linarith
    rcases eq_or_lt_of_le le with eq | lt
    · exact absurd (onArm (by linarith)
        (Or.inl ⟨high, zg.le, by linarith, by linarith⟩)) id
    obtain ⟨p, p1, p2⟩ := exists_between
      (lt_min zg (show z h < v {h, b} - z b by linarith))
    have pg' := p2.trans_le (min_le_left _ _)
    have pb := p2.trans_le (min_le_right _ _)
    obtain ⟨M, e1, -, e3, -⟩ := mem p (v {h, a} - s) (v {h, b} - p) (by linarith)
      (le_trans (z0 h) p1.le) (by linarith [wa.1]) (by linarith [z0 b])
      (Or.inl ⟨by linarith, pg'.le, le_rfl, by linarith⟩)
    exact ⟨_, Or.inl M, dom_pair hb (by rw [e1, e3]; linarith) (by rw [e1]; exact p1)
      (by rw [e3]; linarith)⟩

/-- Type A: the arm has the properties (L), (B1), (B2), (B3). -/
theorem propsA (H : Game v) {h a b c d : Fin 5} (A : TypeA v h a b c d)
    (h1 : Arm v h (lv v h)) : Props v h (ArmA v h a b c d) :=
  props_of_L (fun U hU U' hU' p q => (A.only U hU p).trans (A.only U' hU' q).symm) h1 _
    (fun z hz zK _ nl => arm_L H A z hz zK nl)

/-! ## Own-piece stability, section [24] -/

/-- (I1): no core point and no point of `Kh` dominates a point `y` of `Kh` through a bad triple of
`h`, or, if `y_h < l_h`, through a pair `hj`. -/
def OwnStable (v : Finset (Fin 5) → ℝ) (h : Fin 5) (Kh : Set (Fin 5 → ℝ)) : Prop :=
  ∀ x ∈ VNM.core v ∪ Kh, ∀ y ∈ Kh, ∀ S : Finset (Fin 5),
    (S ∈ bads v h ∨ (y h < lv v h ∧ ∃ j, j ≠ h ∧ S = {h, j})) →
    ∑ i ∈ S, x i ≤ v S → ¬ ∀ i ∈ S, y i < x i

/-- (I1) for type G (24.1). -/
theorem ownG (H : Game v) {h s : Fin 5} (hs : h ≠ s) (g : ∀ U ∈ tri h, Ex v h U ≤ 0) :
    OwnStable v h (Seg' v h s) := by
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
  · have := core_level H core h
    linarith
  · have := seg.2.2 j jh js
    linarith

/-- (I1) for type A (24.2). -/
theorem ownA (H : Game v) {h a b c d : Fin 5} (A : TypeA v h a b c d) :
    OwnStable v h (ArmA v h a b c d) := by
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
  have core_abc : x ∈ VNM.core v → v {h, a, b} ≤ x h + x a + x b := fun q => by
    have := q.2 {h, a, b}
    rwa [sum3 x h a b n3] at this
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
    · exact absurd (core_level H core h) (not_le.2 q)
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

/-! ## Games with players of types G and A only -/

/-- External stability of core plus pieces when every player is of type G or A (with H1). -/
theorem externalGA (H : Game v) (h5 : H5 v) (Kh : Fin 5 → Set (Fin 5 → ℝ))
    (h1 : ∀ h, Arm v h (lv v h))
    (ty : ∀ h, (∃ s, h ≠ s ∧ (∀ U ∈ tri h, Ex v h U ≤ 0) ∧ Kh h = Seg' v h s) ∨
      (∃ a b c d, TypeA v h a b c d ∧ Kh h = ArmA v h a b c d)) :
    ∀ z ∈ VNM.imputations v, z ∉ VNM.core v ∪ ⋃ h, Kh h →
      ∃ x ∈ VNM.core v ∪ ⋃ h, Kh h, VNM.Dominates v x z := by
  refine external_of_props H h5 Kh fun h => ?_
  rcases ty h with ⟨s, hs, g, e⟩ | ⟨a, b, c, d, A, e⟩
  · rw [e]; exact propsG H hs g (h1 h)
  · rw [e]; exact propsA H A (h1 h)

/-! ## Witnesses -/

/-- In the game `wv` every player is of type G with H1: a gluing witness with non-empty (L). -/
theorem witnessGA : ∀ z ∈ VNM.imputations wv,
    z ∉ VNM.core wv ∪ ⋃ h : Fin 5, Seg' wv h (h + 1) →
    ∃ x ∈ VNM.core wv ∪ ⋃ h : Fin 5, Seg' wv h (h + 1), VNM.Dominates wv x z := by
  have two : ∀ p q : Fin 5, p ≠ q → wv {p, q} = 3/10 := fun p q h => by
    rw [wv_card _ 2 (Finset.card_pair h)]; norm_num
  have h5 : H5 wv := fun p q h => by rw [w_pn p q h, two p q h]; norm_num
  have good : ∀ h : Fin 5, ∀ U ∈ tri h, Ex wv h U ≤ 0 := by
    intro h U hU
    simp only [tri, Finset.mem_filter, Finset.mem_powersetCard] at hU
    have X0 : X wv h U = -(1/10) := by
      unfold X
      rw [Finset.sum_congr rfl fun j hj => two h j (Finset.ne_of_mem_erase hj).symm,
        Finset.sum_const, Finset.card_erase_of_mem hU.2, hU.1.2, wv_card U 3 hU.1.2]
      norm_num
    have l : lv wv h ≤ 1/15 := lv_le h _ (w_lev h _ le_rfl)
    unfold Ex; linarith
  have lo : ∀ h : Fin 5, 1/15 ≤ lv wv h := fun h => by
    have := (lev_lv (v := wv) h).1
    rw [Finset.sum_congr rfl fun j hj => two h j (Finset.ne_of_mem_erase hj).symm,
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _)] at this
    norm_num at this ⊢
    linarith
  have h1 : ∀ h : Fin 5, Arm wv h (lv wv h) := fun h u hu => by
    have c : (Finset.univ.erase u : Finset (Fin 5)).card = 4 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl
    rw [two h u hu.symm, wv_card _ 4 c]
    have := lo h
    norm_num
    linarith
  have ne : ∀ h : Fin 5, h ≠ h + 1 := by decide
  exact externalGA wgame h5 _ h1 fun h => Or.inl ⟨h + 1, ne h, good h, rfl⟩

#print axioms external_of_props
#print axioms propsG
#print axioms propsA
#print axioms ownG
#print axioms ownA
#print axioms externalGA
#print axioms witnessGA

end VNM.Tops
