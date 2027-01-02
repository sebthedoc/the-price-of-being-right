import Gluing5

/-!
# The graph of bad triples of a player under (H5) (RULE-TWO, section 86)

`E_U = X_U + l_h` is the excess of a triple `U` through `h`; `U` is bad if `E_U > 0`.  The graph of
`h` has the edge `ij` when `hij` is bad.  No region hypothesis is used.
-/

open Finset

namespace VNM.Tops

variable {v : Finset (Fin 5) → ℝ}

/-- `f_h`. -/
noncomputable def fv (v : Finset (Fin 5) → ℝ) (h : Fin 5) : ℝ :=
  (∑ j ∈ Finset.univ.erase h, v {h, j} - 1) / 3

/-- The excess `E_U` of the triple `U` at `h`. -/
noncomputable def Ex (v : Finset (Fin 5) → ℝ) (h : Fin 5) (U : Finset (Fin 5)) : ℝ :=
  X v h U + lv v h

/-- If `T` has the largest excess at `h` and is bad, then `E_T = 3 (l_h - f_h) = Delta_h`. -/
theorem worst_excess (h : Fin 5) (T : Finset (Fin 5)) (hT : T ∈ tri h)
    (hmax : ∀ U ∈ tri h, Ex v h U ≤ Ex v h T) (hbad : 0 < Ex v h T) :
    Ex v h T = 3 * (lv v h - fv v h) := by
  simp only [tri, Finset.mem_filter, Finset.mem_powersetCard] at hT
  obtain ⟨⟨-, Tc⟩, hTm⟩ := hT
  have Bc : (T.erase h).card = 2 := by rw [Finset.card_erase_of_mem hTm, Tc]
  have hnB : h ∉ T.erase h := Finset.notMem_erase _ _
  have BsU : T.erase h ⊆ Finset.univ.erase h := Finset.erase_subset_erase _ (Finset.subset_univ _)
  -- the pair expression belonging to a triple `U` is `(3 f_h + X_U) / 2`
  have expr : ∀ A ∈ (Finset.univ.erase h).powersetCard 2,
      (∑ a ∈ A, v {h, a} + v (Finset.univ \ A) - 1) / 2 =
        (3 * fv v h + X v h (Finset.univ \ A)) / 2 ∧ Finset.univ \ A ∈ tri h := by
    intro A hA
    rw [Finset.mem_powersetCard] at hA
    have hhA : h ∉ A := fun c => Finset.notMem_erase h _ (hA.1 c)
    have e : (Finset.univ \ A).erase h = Finset.univ.erase h \ A := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and, and_true]
    refine ⟨?_, ?_⟩
    · unfold fv X
      rw [e, ← Finset.sum_sdiff hA.1]; ring
    · simp only [tri, Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, ?_⟩, by simp [hhA]⟩
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), hA.2]; rfl
  have mA : Finset.univ \ T ∪ ∅ = Finset.univ \ T := Finset.union_empty _
  let A0 := Finset.univ.erase h \ T.erase h
  have A0m : A0 ∈ (Finset.univ.erase h).powersetCard 2 := by
    refine Finset.mem_powersetCard.2 ⟨Finset.sdiff_subset, ?_⟩
    rw [Finset.card_sdiff_of_subset BsU, Bc, Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl
  have A0c : Finset.univ \ A0 = T := by
    ext x
    by_cases hx : x = h
    · subst hx; simp [A0, hTm]
    · simp [A0, hx]
  have e0 := (expr A0 A0m).1
  rw [A0c] at e0
  have le0 : (3 * fv v h + X v h T) / 2 ≤ lv v h := by
    rw [← e0]
    have s := Finset.le_sup' (fun A => (∑ a ∈ A, v {h, a} + v (Finset.univ \ A) - 1) / 2) A0m
    rw [A0c] at s
    exact le_trans s (le_max_right _ _)
  have ge0 : lv v h ≤ max (fv v h) ((3 * fv v h + X v h T) / 2) := by
    refine max_le (le_max_left _ _) (le_trans (Finset.sup'_le _ _ fun A hA => ?_)
      (le_max_right _ _))
    obtain ⟨e, m⟩ := expr A hA
    have := hmax _ m
    unfold Ex at this
    rw [e]; linarith
  have eq : lv v h = (3 * fv v h + X v h T) / 2 := by
    refine le_antisymm ?_ le0
    rcases le_max_iff.1 ge0 with c | c
    · have f0 : fv v h ≤ lv v h := le_max_left _ _
      have lf : lv v h = fv v h := le_antisymm c f0
      unfold Ex at hbad
      linarith
    · exact c
  unfold Ex; linarith

/-- (H5) at the pair `ha` bounds the sum of the three excesses through `ha` by `Delta_h`. -/
theorem excess_sum (h a b c d : Fin 5) (n : [h, a, b, c, d].Nodup)
    (h5 : Pn v h a ≤ v {h, a}) :
    Ex v h {h, a, b} + Ex v h {h, a, c} + Ex v h {h, a, d} ≤ 3 * (lv v h - fv v h) := by
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n
  have U : (Finset.univ : Finset (Fin 5)) = {h, a, b, c, d} := by
    refine (Finset.eq_univ_of_card _ ?_).symm
    rw [Finset.card_insert_of_notMem (by simp [ha, hb, hc, hd]),
      Finset.card_insert_of_notMem (by simp [ab, ac, ad]),
      Finset.card_insert_of_notMem (by simp [bc, bd]), Finset.card_pair cd]; rfl
  have E : Finset.univ.erase h = {a, b, c, d} := by
    rw [U, Finset.erase_insert (by simp [ha, hb, hc, hd])]
  have P : (Finset.univ : Finset (Fin 5)) \ {h, a} = {b, c, d} := by
    ext x
    have hx : x ∈ ({h, a, b, c, d} : Finset (Fin 5)) := U ▸ Finset.mem_univ x
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, not_or] at hx ⊢
    constructor
    · rintro ⟨x1, x2⟩
      rcases hx with r | r | r
      · exact absurd r x1
      · exact absurd r x2
      · exact r
    · rintro (rfl | rfl | rfl)
      · exact ⟨Ne.symm hb, Ne.symm ab⟩
      · exact ⟨Ne.symm hc, Ne.symm ac⟩
      · exact ⟨Ne.symm hd, Ne.symm ad⟩
  have X3 : ∀ s t : Fin 5, h ≠ s → h ≠ t → s ≠ t →
      X v h {h, s, t} = v {h, s, t} - v {h, s} - v {h, t} := by
    intro s t hs ht st
    refine X_eq h s t _ _ _ ?_ st rfl rfl
    rw [Finset.erase_insert (by simp [hs, ht])]
  unfold Pn at h5
  rw [P, sum3 (fun j => v {h, a, j}) b c d (by simp [bc, bd, cd])] at h5
  have S : ∑ j ∈ Finset.univ.erase h, v {h, j} = v {h, a} + v {h, b} + v {h, c} + v {h, d} := by
    rw [E, sum4 (fun j => v {h, j}) a b c d (by simp [ab, ac, ad, bc, bd, cd])]
  unfold Ex fv
  rw [X3 a b ha hb ab, X3 a c ha hc ac, X3 a d ha hd ad, S]
  linarith

/-- The classification lemma with `T = hab` the worst triple: at `a` and at `b` at most one other
triple is bad, and the third one is below its level by at least as much. -/
theorem two_sums (h a b c d : Fin 5) (n : [h, a, b, c, d].Nodup)
    (ha5 : Pn v h a ≤ v {h, a}) (hb5 : Pn v h b ≤ v {h, b})
    (hmax : ∀ U ∈ tri h, Ex v h U ≤ Ex v h {h, a, b}) (hbad : 0 < Ex v h {h, a, b})
    (hT : ({h, a, b} : Finset (Fin 5)) ∈ tri h) :
    Ex v h {h, a, c} + Ex v h {h, a, d} ≤ 0 ∧ Ex v h {h, b, c} + Ex v h {h, b, d} ≤ 0 := by
  have w := worst_excess h _ hT hmax hbad
  have n' : [h, b, a, c, d].Nodup :=
    ((List.Perm.swap a b [c, d]).cons h).nodup_iff.2 n
  have s1 := excess_sum h a b c d n ha5
  have s2 := excess_sum h b a c d n' hb5
  rw [show ({h, b, a} : Finset (Fin 5)) = {h, a, b} by rw [Finset.pair_comm]] at s2
  constructor <;> linarith

/-- The bad triples of `h`: the edges of its graph. -/
noncomputable def bads (v : Finset (Fin 5) → ℝ) (h : Fin 5) : Finset (Finset (Fin 5)) :=
  (tri h).filter fun U => 0 < Ex v h U

/-- The nine graphs: none, ab, ab+ac, ab+cd, ab+ac+cd, ab+ac+bc, ab+ac+bd, ab+ac+bc+cd,
ab+ac+bd+cd, where `ab` is a worst triple. -/
theorem classify (h : Fin 5) (h5 : ∀ q : Fin 5, h ≠ q → Pn v h q ≤ v {h, q}) :
    bads v h = ∅ ∨ ∃ a b c d : Fin 5, [h, a, b, c, d].Nodup ∧
      (∀ U ∈ tri h, Ex v h U ≤ Ex v h {h, a, b}) ∧
      (bads v h = {{h, a, b}} ∨
       bads v h = {{h, a, b}, {h, a, c}} ∨
       bads v h = {{h, a, b}, {h, c, d}} ∨
       bads v h = {{h, a, b}, {h, a, c}, {h, c, d}} ∨
       bads v h = {{h, a, b}, {h, a, c}, {h, b, c}} ∨
       bads v h = {{h, a, b}, {h, a, c}, {h, b, d}} ∨
       bads v h = {{h, a, b}, {h, a, c}, {h, b, c}, {h, c, d}} ∨
       bads v h = {{h, a, b}, {h, a, c}, {h, b, d}, {h, c, d}}) := by
  by_cases none : bads v h = ∅
  · exact Or.inl none
  refine Or.inr ?_
  obtain ⟨T, hT, hmax⟩ := Finset.exists_max_image (tri h) (Ex v h) (tri_ne h)
  have hbad : 0 < Ex v h T := by
    obtain ⟨U, hU⟩ := Finset.nonempty_iff_ne_empty.2 none
    rw [bads, Finset.mem_filter] at hU
    exact lt_of_lt_of_le hU.2 (hmax _ hU.1)
  have hT' := hT
  simp only [tri, Finset.mem_filter, Finset.mem_powersetCard] at hT'
  obtain ⟨⟨-, Tc⟩, hTm⟩ := hT'
  obtain ⟨a, b, ab, e⟩ := Finset.card_eq_two.1
    (show (T.erase h).card = 2 by rw [Finset.card_erase_of_mem hTm, Tc])
  have Te : T = {h, a, b} := by rw [← e, Finset.insert_erase hTm]
  have hab : a ∈ T.erase h ∧ b ∈ T.erase h := by rw [e]; simp
  have ha : h ≠ a := (Finset.ne_of_mem_erase hab.1).symm
  have hb : h ≠ b := (Finset.ne_of_mem_erase hab.2).symm
  subst Te
  obtain ⟨c, d, n⟩ := rest3 h a b (by simp [ha, hb, ab])
  have six : ∀ U ∈ tri h, U = {h, a, b} ∨ U = {h, a, c} ∨ U = {h, a, d} ∨ U = {h, b, c} ∨
      U = {h, b, d} ∨ U = {h, c, d} := by
    have key : ∀ h a b c d : Fin 5, [h, a, b, c, d].Nodup → ∀ U ∈ tri h,
        U = {h, a, b} ∨ U = {h, a, c} ∨ U = {h, a, d} ∨ U = {h, b, c} ∨
        U = {h, b, d} ∨ U = {h, c, d} := by
      intro h a b c d n U hU
      obtain ⟨σ, s0, s1, s2, s3, s4⟩ := exists_perm h a b c d n
      have base : ∀ W ∈ tri 0, W = {0, 1, 2} ∨ W = {0, 1, 3} ∨ W = {0, 1, 4} ∨ W = {0, 2, 3} ∨
          W = {0, 2, 4} ∨ W = {0, 3, 4} := by decide
      have back : (U.map σ.symm.toEmbedding).map σ.toEmbedding = U := by
        rw [Finset.map_map]
        have : σ.symm.toEmbedding.trans σ.toEmbedding = Function.Embedding.refl _ := by
          ext; simp
        rw [this, Finset.map_refl]
      have mem : U.map σ.symm.toEmbedding ∈ tri 0 := by
        simp only [tri, Finset.mem_filter, Finset.mem_powersetCard] at hU ⊢
        refine ⟨⟨Finset.subset_univ _, by rw [Finset.card_map]; exact hU.1.2⟩, ?_⟩
        have : σ.symm h = 0 := by rw [← s0, Equiv.symm_apply_apply]
        rw [← this]; exact Finset.mem_map_of_mem σ.symm.toEmbedding hU.2
      have img : ∀ W : Finset (Fin 5), U.map σ.symm.toEmbedding = W → U = W.map σ.toEmbedding :=
        fun W hW => by rw [← hW, back]
      rcases base _ mem with q | q | q | q | q | q <;> have r := img _ q <;>
        simp only [Finset.map_insert, Finset.map_singleton, Equiv.toEmbedding_apply,
          s0, s1, s2, s3, s4] at r <;> simp [r]
    exact key h a b c d n
  have mt : ∀ s t : Fin 5, h ≠ s → h ≠ t → s ≠ t → ({h, s, t} : Finset (Fin 5)) ∈ tri h := by
    intro s t hs ht st
    simp only [tri, Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self _ _⟩
    rw [Finset.card_insert_of_notMem (by simp [hs, ht]), Finset.card_pair st]
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨-, -, hc, hd⟩, ⟨-, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have S := two_sums h a b c d n (h5 a ha) (h5 b hb) hmax hbad hT
  -- the graph as a filter of the six
  have graph : bads v h = ({{h, a, b}, {h, a, c}, {h, a, d}, {h, b, c}, {h, b, d}, {h, c, d}} :
      Finset (Finset (Fin 5))).filter fun U => 0 < Ex v h U := by
    ext U
    simp only [bads, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    refine and_congr_left fun _ => ⟨six U, ?_⟩
    rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [mt a b ha hb ab, mt a c ha hc ac, mt a d ha hd ad, mt b c hb hc bc,
      mt b d hb hd bd, mt c d hc hd cd]
  simp only [Finset.filter_insert, Finset.filter_singleton, hbad, if_true] at graph
  have swapab : ({h, b, a} : Finset (Fin 5)) = {h, a, b} := by rw [Finset.pair_comm]
  have swapcd : ({h, d, c} : Finset (Fin 5)) = {h, c, d} := by rw [Finset.pair_comm]
  have nab : [h, b, a, c, d].Nodup := by
    simp [ha, hb, hc, hd, Ne.symm ab, ac, ad, bc, bd, cd]
  have ncd : [h, a, b, d, c].Nodup := by
    simp [ha, hb, hc, hd, ab, ac, ad, bc, bd, Ne.symm cd]
  have nboth : [h, b, a, d, c].Nodup := by
    simp [ha, hb, hc, hd, Ne.symm ab, ac, ad, bc, bd, Ne.symm cd]
  have finish : ∀ a' b' c' d' : Fin 5, [h, a', b', c', d'].Nodup →
      ({h, a', b'} : Finset (Fin 5)) = {h, a, b} →
      (bads v h = {{h, a', b'}} ∨
       bads v h = {{h, a', b'}, {h, a', c'}} ∨
       bads v h = {{h, a', b'}, {h, c', d'}} ∨
       bads v h = {{h, a', b'}, {h, a', c'}, {h, c', d'}} ∨
       bads v h = {{h, a', b'}, {h, a', c'}, {h, b', c'}} ∨
       bads v h = {{h, a', b'}, {h, a', c'}, {h, b', d'}} ∨
       bads v h = {{h, a', b'}, {h, a', c'}, {h, b', c'}, {h, c', d'}} ∨
       bads v h = {{h, a', b'}, {h, a', c'}, {h, b', d'}, {h, c', d'}}) →
      ∃ a b c d : Fin 5, [h, a, b, c, d].Nodup ∧
        (∀ U ∈ tri h, Ex v h U ≤ Ex v h {h, a, b}) ∧
        (bads v h = {{h, a, b}} ∨
         bads v h = {{h, a, b}, {h, a, c}} ∨
         bads v h = {{h, a, b}, {h, c, d}} ∨
         bads v h = {{h, a, b}, {h, a, c}, {h, c, d}} ∨
         bads v h = {{h, a, b}, {h, a, c}, {h, b, c}} ∨
         bads v h = {{h, a, b}, {h, a, c}, {h, b, d}} ∨
         bads v h = {{h, a, b}, {h, a, c}, {h, b, c}, {h, c, d}} ∨
         bads v h = {{h, a, b}, {h, a, c}, {h, b, d}, {h, c, d}}) :=
    fun a' b' c' d' n' e' g => ⟨a', b', c', d', n', fun U hU => e' ▸ hmax U hU, g⟩
  by_cases q1 : 0 < Ex v h {h, a, c} <;> by_cases q2 : 0 < Ex v h {h, a, d} <;>
    by_cases q3 : 0 < Ex v h {h, b, c} <;> by_cases q4 : 0 < Ex v h {h, b, d} <;>
    by_cases q5 : 0 < Ex v h {h, c, d} <;>
    first
    | (exfalso; linarith [S.1, S.2])
    | simp only [q1, q2, q3, q4, q5, if_true, if_false, Finset.insert_empty] at graph
  -- X = ac or ad at `a`, Y = bc or bd at `b`; relabel so that the list is met
  all_goals
    first
    | (refine finish a b c d n rfl ?_
       simp only [graph, swapab, swapcd, true_or, or_true]
       done)
    | (refine finish a b d c ncd rfl ?_
       simp only [graph, swapab, swapcd, true_or, or_true]
       done)
    | (refine finish b a c d nab swapab ?_
       simp only [graph, swapab, swapcd, true_or, or_true]
       done)
    | (refine finish b a d c nboth swapab ?_
       simp only [graph, swapab, swapcd, true_or, or_true]
       done)

/-! ## A witness for the gluing theorem

In the game `wv` no triple is bad and `l_h = 1/15`.  Take for `Kh h` the imputations with
`z_h < 1/15`.  Property (L) then holds because nothing is left to prove for it (a point below the
level is already in `K`); (B1), (B2), (B3) hold because their premises cannot be met.  The
conclusion is not empty: it uses Lemmas P, S and C, and there are imputations outside `K`. -/

noncomputable def Kh (h : Fin 5) : Set (Fin 5 → ℝ) := {z | z ∈ VNM.imputations wv ∧ z h < 1/15}

noncomputable def Kw : Set (Fin 5 → ℝ) := VNM.core wv ∪ ⋃ h, Kh h

theorem w_lev (i : Fin 5) (s : ℝ) (hs : 1/15 ≤ s) : Lev wv i s := by
  have two : ∀ j, j ≠ i → wv {i, j} = 3/10 := fun j hj => by
    rw [wv_card _ 2 (Finset.card_pair hj.symm)]; norm_num
  refine ⟨?_, fun x y hx hy hxy => ?_⟩
  · rw [Finset.sum_congr rfl fun j hj => two j (Finset.ne_of_mem_erase hj), Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _)]
    norm_num; linarith
  · have c : (Finset.univ \ {x, y} : Finset (Fin 5)).card = 3 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_pair hxy]; rfl
    rw [two x hx, two y hy, wv_card _ 3 c]; norm_num; linarith

theorem witness_gluing :
    (∀ z ∈ VNM.imputations wv, z ∉ Kw → ∃ x ∈ Kw, VNM.Dominates wv x z) ∧
    zB ∈ VNM.imputations wv ∧ zB ∉ Kw := by
  have two : ∀ p q : Fin 5, p ≠ q → wv {p, q} = 3/10 := fun p q h => by
    rw [wv_card _ 2 (Finset.card_pair h)]; norm_num
  have three : ∀ p q r : Fin 5, p ≠ q → p ≠ r → q ≠ r → wv {p, q, r} = 1/2 := by
    intro p q r a b c
    have : ({p, q, r} : Finset (Fin 5)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [a, b]), Finset.card_pair c]
    rw [wv_card _ 3 this]; norm_num
  have four : ∀ u : Fin 5, wv (Finset.univ.erase u) = 7/10 := fun u => by
    have : (Finset.univ.erase u : Finset (Fin 5)).card = 4 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl
    rw [wv_card _ 4 this]; norm_num
  have z0 : ∀ z ∈ VNM.imputations wv, ∀ i, 0 ≤ z i := fun z hz i => by
    have := hz.2 i; rwa [wgame.single] at this
  refine ⟨?_, ?_, ?_⟩
  · refine gluing wgame (fun p q h => by rw [w_pn p q h, two p q h]; norm_num) Kw Kh
      (fun x hx => Or.inl hx) (fun h x hx => Or.inr (Set.mem_iUnion.2 ⟨h, hx⟩)) ?_ ?_ ?_ ?_
    · intro h z hz hzK hl
      refine absurd (w_lev h (z h) ?_) hl
      by_contra c
      exact hzK (Or.inr (Set.mem_iUnion.2 ⟨h, hz, not_le.1 c⟩))
    · intro h j hj z hz _ _ lv nt
      refine absurd ?_ nt
      refine ⟨lv, fun u hu => ?_, fun U _ hU hp _ _ _ => Or.inl ?_⟩
      · rw [two h u hu.symm, four u]; have := z0 z hz h; norm_num; exact this
      · have X0 : X wv h U = -(1/10) := by
          unfold X
          rw [Finset.sum_congr rfl fun j hj => two h j (Finset.ne_of_mem_erase hj).symm,
            Finset.sum_const, Finset.card_erase_of_mem hp, hU, wv_card U 3 hU]
          norm_num
        rw [X0]; exact w_lev h _ (by norm_num)
    · intro h S Sc hS z hz _ P2 lv _ ns
      refine absurd ?_ ns
      have nz := z0 z hz h
      refine ⟨lv h, fun a l ha hl al => ?_⟩
      have ne : ∀ s ∈ S, ∀ t : Fin 5, t ∉ S → s ≠ t := fun s hs t ht e => ht (e ▸ hs)
      have vS : wv S = 1/2 := by rw [wv_card _ 3 Sc]; norm_num
      refine ⟨?_, ?_, fun j hj ji => ?_, fun j hj k hk ji ki _ => ?_⟩
      · rw [three h a l (ne h hS a ha) (ne h hS l hl) al, vS]; norm_num; exact nz
      · rw [two h a (ne h hS a ha), four a]; norm_num; exact nz
      · have p := P2 h j ji.symm
        rw [two h j ji.symm] at p
        rw [two h a (ne h hS a ha), three h j l ji.symm (ne h hS l hl) (ne j hj l hl), vS]
        linarith
      · rw [three h j a ji.symm (ne h hS a ha) (ne j hj a ha),
          three h k l ki.symm (ne h hS l hl) (ne k hk l hl)]
        linarith
    · intro h t ht z hz _ _ _ _ _ c
      rw [two t h ht.symm, four t] at c
      have := z0 z hz h
      norm_num at c
      linarith
  · exact witness_outside.2.2.1
  · rintro (c | c)
    · exact witness_outside.2.2.2.1 c
    · obtain ⟨h, _, lt⟩ := Set.mem_iUnion.1 c
      have : (7:ℝ)/100 ≤ zB h := by
        fin_cases h <;> simp [zB] <;> norm_num
      linarith

#print axioms worst_excess
#print axioms excess_sum
#print axioms two_sums
#print axioms classify
#print axioms witness_gluing

end VNM.Tops
