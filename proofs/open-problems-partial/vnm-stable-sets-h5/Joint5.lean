import Classify5

/-!
# The region, Lemma J ([J.1]) and the pendant lemma ([J.2]) of THEOREM-H5-frozen-v4
-/

open Finset

namespace VNM.Tops

variable {v : Finset (Fin 5) → ℝ}

/-- The region: `v univ = 1`, singletons 0, superadditive, pairs in [.28,.35], triples in
[.45,.55], four-sets in [.65,.72]. -/
structure Region (v : Finset (Fin 5) → ℝ) : Prop extends Game v where
  sa : VNM.Superadditive v

/-- Hypothesis (H5). -/
def H5 (v : Finset (Fin 5) → ℝ) : Prop := ∀ p q : Fin 5, p ≠ q → Pn v p q ≤ v {p, q}

theorem tri_mem (p s t : Fin 5) (h : [p, s, t].Nodup) : ({p, s, t} : Finset (Fin 5)) ∈ tri p := by
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at h
  simp only [tri, Finset.mem_filter, Finset.mem_powersetCard]
  refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self _ _⟩
  rw [Finset.card_insert_of_notMem (by simp [h.1.1, h.1.2]), Finset.card_pair h.2]

theorem tri_six : ∀ h a b c d : Fin 5, [h, a, b, c, d].Nodup → ∀ U ∈ tri h,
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

theorem X_triple (p s t : Fin 5) (h : [p, s, t].Nodup) :
    X v p {p, s, t} = v {p, s, t} - v {p, s} - v {p, t} := by
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at h
  refine X_eq p s t _ _ _ ?_ h.2 rfl rfl
  rw [Finset.erase_insert (by simp [h.1.1, h.1.2])]

/-- Lemma J: under (H5) at `pq`, if `pqb` and `pqc` are bad at `p` then
`2 l_p <= v(pq) + v(pz) - v(qz)`. -/
theorem lemmaJ (R : Region v) (p q b c z : Fin 5) (n : [p, q, b, c, z].Nodup)
    (h5 : Pn v p q ≤ v {p, q})
    (bb : 0 < Ex v p {p, q, b}) (bc : 0 < Ex v p {p, q, c}) :
    2 * lv v p ≤ v {p, q} + v {p, z} - v {q, z} := by
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨pq, pb, pc, pz⟩, ⟨qb, qc, qz⟩, ⟨nbc, bz⟩, cz⟩ := n0
  have U : (Finset.univ : Finset (Fin 5)) = {p, q, b, c, z} := by
    refine (Finset.eq_univ_of_card _ ?_).symm
    rw [Finset.card_insert_of_notMem (by simp [pq, pb, pc, pz]),
      Finset.card_insert_of_notMem (by simp [qb, qc, qz]),
      Finset.card_insert_of_notMem (by simp [nbc, bz]), Finset.card_pair cz]; rfl
  obtain ⟨T, hT, hmax⟩ := Finset.exists_max_image (tri p) (Ex v p) (tri_ne p)
  have mb := tri_mem p q b (by simp [pq, pb, qb])
  have hbad : 0 < Ex v p T := lt_of_lt_of_le bb (hmax _ mb)
  have w := worst_excess p T hT hmax hbad
  have lT : 2 * lv v p = X v p T + 3 * fv v p := by unfold Ex at w; linarith
  have S : 3 * fv v p = v {p, q} + v {p, b} + v {p, c} + v {p, z} - 1 := by
    have E : Finset.univ.erase p = {q, b, c, z} := by
      rw [U, Finset.erase_insert (by simp [pq, pb, pc, pz])]
    unfold fv
    rw [E, sum4 (fun j => v {p, j}) q b c z (by simp [qb, qc, qz, nbc, bz, cz])]
    ring
  have h2 := (R.two {p, b} (Finset.card_pair pb)).2
  have h3 := (R.two {p, c} (Finset.card_pair pc)).2
  have h4 := (R.two {q, z} (Finset.card_pair qz)).2
  have h6 := (R.two {p, q} (Finset.card_pair pq)).1
  have h7 := (R.two {p, z} (Finset.card_pair pz)).1
  have card3 : ∀ s t : Fin 5, p ≠ s → p ≠ t → s ≠ t → ({p, s, t} : Finset (Fin 5)).card = 3 :=
    fun s t a b' c' => by
      rw [Finset.card_insert_of_notMem (by simp [a, b']), Finset.card_pair c']
  have six : T = {p, q, b} ∨ T = {p, q, c} ∨ T = {p, q, z} ∨ T = {p, b, c} ∨
      T = {p, b, z} ∨ T = {p, c, z} := by
    exact tri_six p q b c z n T hT
  rcases six with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [X_triple p q b (by simp [pq, pb, qb])] at lT
    have := (R.three _ (card3 q b pq pb qb)).2
    linarith
  · rw [X_triple p q c (by simp [pq, pc, qc])] at lT
    have := (R.three _ (card3 q c pq pc qc)).2
    linarith
  · exfalso
    have n' : [p, q, z, b, c].Nodup := by
      simp [pq, pb, pc, pz, qb, qc, qz, nbc, Ne.symm bz, Ne.symm cz]
    have s := excess_sum p q z b c n' h5
    linarith
  · rw [X_triple p b c (by simp [pb, pc, nbc])] at lT
    have s := R.sa {p, b, c} {q, z} (by
      simp [Ne.symm pq, qb, qc, Ne.symm pz, Ne.symm bz, Ne.symm cz])
    have e : ({p, b, c} : Finset (Fin 5)) ∪ {q, z} = Finset.univ := by
      rw [U]; ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [e, R.univ] at s
    linarith
  · rw [X_triple p b z (by simp [pb, pz, bz])] at lT
    have := (R.three _ (card3 b z pb pz bz)).2
    linarith
  · rw [X_triple p c z (by simp [pc, pz, cz])] at lT
    have := (R.three _ (card3 c z pc pz cz)).2
    linarith

/-- The pendant lemma: if the level term of `pqb` is not larger than that of `pbz`, the couple
`pqb`, `pqc` is not joint, that is `L_p + L_q <= v(pq)` with `L_p = t + u + v(pz) - v(pq) - 1` and
`L_q = t + u + v(qz) - v(pq) - 1`. -/
theorem pendant (R : Region v) (p q b c z : Fin 5) (n : [p, q, b, c, z].Nodup)
    (worst : Ex v p {p, q, b} ≤ Ex v p {p, b, z}) :
    (v {p, q, b} + v {p, q, c} + v {p, z} - v {p, q} - 1) +
      (v {p, q, b} + v {p, q, c} + v {q, z} - v {p, q} - 1) ≤ v {p, q} := by
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n
  obtain ⟨⟨pq, pb, pc, pz⟩, ⟨qb, qc, qz⟩, ⟨nbc, bz⟩, cz⟩ := n
  unfold Ex at worst
  rw [X_triple p q b (by simp [pq, pb, qb]), X_triple p b z (by simp [pb, pz, bz])] at worst
  have card3 : ∀ s t : Fin 5, p ≠ s → p ≠ t → s ≠ t → ({p, s, t} : Finset (Fin 5)).card = 3 :=
    fun s t a b' c' => by
      rw [Finset.card_insert_of_notMem (by simp [a, b']), Finset.card_pair c']
  have h1 := (R.three _ (card3 b z pb pz bz)).2
  have h2 := (R.three _ (card3 q c pq pc qc)).2
  have h3 := (R.two {q, z} (Finset.card_pair qz)).2
  have h4 := (R.two {p, q} (Finset.card_pair pq)).1
  have h5 := (R.two {p, z} (Finset.card_pair pz)).1
  linarith

/-! ## Witness: a region game with (H5) and two bad triples -/

/-- In hundredths: pairs 30, triples 50 except `012` and `013` with 55, four-sets 70. -/
def jn (S : Finset (Fin 5)) : ℕ :=
  if S.card ≤ 1 then 0 else if S.card = 2 then 30
  else if S.card = 3 then (if S = {0, 1, 2} ∨ S = {0, 1, 3} then 55 else 50)
  else if S.card = 4 then 70 else 100

noncomputable def jv (S : Finset (Fin 5)) : ℝ := (jn S : ℝ) / 100

theorem jn_bounds : ∀ S : Finset (Fin 5),
    (S.card = 1 → jn S = 0) ∧ (S.card = 2 → 28 ≤ jn S ∧ jn S ≤ 35) ∧
    (S.card = 3 → 45 ≤ jn S ∧ jn S ≤ 55) ∧ (S.card = 4 → 65 ≤ jn S ∧ jn S ≤ 72) := by decide

theorem jn_sa : ∀ S T : Finset (Fin 5), Disjoint S T → jn S + jn T ≤ jn (S ∪ T) := by decide

theorem jn_h5 : ∀ p q : Fin 5, p ≠ q →
    ∑ j ∈ Finset.univ \ {p, q}, jn {p, q, j} ≤ 100 + 2 * jn {p, q} := by decide

theorem jregion : Region jv where
  univ := by
    have : jn Finset.univ = 100 := by decide
    unfold jv; rw [this]; norm_num
  single i := by
    have := (jn_bounds {i}).1 (Finset.card_singleton _)
    unfold jv; rw [this]; norm_num
  two S h := by
    have := (jn_bounds S).2.1 h
    have a : (28:ℝ) ≤ jn S := by exact_mod_cast this.1
    have b : (jn S : ℝ) ≤ 35 := by exact_mod_cast this.2
    unfold jv; constructor <;> linarith
  three S h := by
    have := (jn_bounds S).2.2.1 h
    have a : (45:ℝ) ≤ jn S := by exact_mod_cast this.1
    have b : (jn S : ℝ) ≤ 55 := by exact_mod_cast this.2
    unfold jv; constructor <;> linarith
  four S h := by
    have := (jn_bounds S).2.2.2 h
    have a : (65:ℝ) ≤ jn S := by exact_mod_cast this.1
    have b : (jn S : ℝ) ≤ 72 := by exact_mod_cast this.2
    unfold jv; constructor <;> linarith
  empty := by
    have : jn ∅ = 0 := by decide
    unfold jv; rw [this]; norm_num
  sa S T h := by
    have : (jn S : ℝ) + jn T ≤ jn (S ∪ T) := by exact_mod_cast jn_sa S T h
    unfold jv; linarith

theorem jh5 : H5 jv := by
  intro p q h
  have : ((∑ j ∈ Finset.univ \ {p, q}, jn {p, q, j} : ℕ) : ℝ) ≤ 100 + 2 * jn {p, q} := by
    exact_mod_cast jn_h5 p q h
  rw [Nat.cast_sum] at this
  unfold Pn jv
  rw [← Finset.sum_div]
  linarith

/-- The witness: player 0 has the bad triples `012` and `013` (partner `q = 1`). -/
theorem witnessJ : Region jv ∧ H5 jv ∧ 0 < Ex jv 0 {0, 1, 2} ∧ 0 < Ex jv 0 {0, 1, 3} ∧
    2 * lv jv 0 ≤ jv {0, 1} + jv {0, 4} - jv {1, 4} := by
  have val : ∀ (S : Finset (Fin 5)) (k : ℕ), jn S = k → jv S = k / 100 := by
    intro S k h; unfold jv; rw [h]
  have bad : ∀ t : Fin 5, t = 2 ∨ t = 3 → 0 < Ex jv 0 {0, 1, t} := by
    intro t ht
    have l := (lev_lv (v := jv) 0).2
    have p03 : jv {0, 1} = 30/100 := val _ 30 (by decide)
    rcases ht with rfl | rfl
    · have h := l 3 4 (by decide) (by decide) (by decide)
      have e : (Finset.univ \ {3, 4} : Finset (Fin 5)) = {0, 1, 2} := by decide
      rw [e, val {0, 3} 30 (by decide), val {0, 4} 30 (by decide), val {0, 1, 2} 55 (by decide)] at h
      unfold Ex
      rw [X_triple 0 1 2 (by decide), p03, val {0, 2} 30 (by decide), val {0, 1, 2} 55 (by decide)]
      norm_num at h ⊢; linarith
    · have h := l 2 4 (by decide) (by decide) (by decide)
      have e : (Finset.univ \ {2, 4} : Finset (Fin 5)) = {0, 1, 3} := by decide
      rw [e, val {0, 2} 30 (by decide), val {0, 4} 30 (by decide), val {0, 1, 3} 55 (by decide)] at h
      unfold Ex
      rw [X_triple 0 1 3 (by decide), p03, val {0, 3} 30 (by decide), val {0, 1, 3} 55 (by decide)]
      norm_num at h ⊢; linarith
  have b2 := bad 2 (Or.inl rfl)
  have b3 := bad 3 (Or.inr rfl)
  exact ⟨jregion, jh5, b2, b3,
    lemmaJ jregion 0 1 2 3 4 (by decide) (jh5 0 1 (by decide)) b2 b3⟩

#print axioms lemmaJ
#print axioms pendant
#print axioms witnessJ

end VNM.Tops
