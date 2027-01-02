import OnePair6

/-!
# The composition for six players (REFEREE-CHAIN-SIX, D3)

A stable set of the five-player game `rst v i` (players of `Fin 5` placed by `i.succAbove`) gives a
stable set `{x_i = 0} × W` of the six-player game.  THEOREM-H5, theorem K5 and Lemma L are **not**
proved here; they are explicit hypotheses.
-/

open Finset

namespace VNM

/-- A stable set moves along a bijection of the player sets. -/
theorem isStable_map {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) {v : Finset α → ℝ} {K : Set (α → ℝ)} (hK : IsStable v K) :
    IsStable (fun S : Finset β => v (S.map e.symm.toEmbedding))
      ((fun x : α → ℝ => fun b => x (e.symm b)) '' K) := by
  have uni : (univ : Finset β).map e.symm.toEmbedding = univ := map_univ_equiv e.symm
  have img : ∀ x : α → ℝ,
      (fun b => x (e.symm b)) ∈ imputations (fun S : Finset β => v (S.map e.symm.toEmbedding)) ↔
        x ∈ imputations v := by
    intro x
    simp only [imputations, Set.mem_ofPred_eq, uni, map_singleton, Equiv.toEmbedding_apply]
    rw [e.symm.sum_comp x]
    exact and_congr_right' ⟨fun h a => by simpa using h (e a), fun h b => h _⟩
  have dom : ∀ x y : α → ℝ,
      Dominates (fun S : Finset β => v (S.map e.symm.toEmbedding))
        (fun b => x (e.symm b)) (fun b => y (e.symm b)) ↔ Dominates v x y := by
    intro x y
    constructor
    · rintro ⟨S, ne, le, gt⟩
      refine ⟨S.map e.symm.toEmbedding, ne.map, ?_, fun a ha => ?_⟩
      · rw [sum_map]; exact le
      · obtain ⟨b, hb, rfl⟩ := mem_map.1 ha
        exact gt b hb
    · rintro ⟨S, ne, le, gt⟩
      have back : (S.map e.toEmbedding).map e.symm.toEmbedding = S := by
        ext a; simp [mem_map_equiv]
      refine ⟨S.map e.toEmbedding, ne.map, ?_, fun b hb => ?_⟩
      · simp only [back, sum_map, Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
        exact le
      · exact gt _ (mem_map_equiv.1 hb)
  have sur : ∀ y : β → ℝ, (fun b => (fun a => y (e a)) (e.symm b)) = y := by
    intro y; funext b; simp
  refine ⟨?_, fun y hy => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (img x).2 (hK.1 hx)
  · obtain ⟨z, rfl⟩ : ∃ z : α → ℝ, (fun b => z (e.symm b)) = y := ⟨fun a => y (e a), sur y⟩
    have hz := (img z).1 hy
    constructor
    · rintro ⟨w, hw, q⟩ ⟨_, ⟨x, hx, rfl⟩, d⟩
      have e1 : w = z := by
        funext a
        have := congrFun q (e a)
        simpa using this
      exact ((hK.2 z hz).1 (e1 ▸ hw)) ⟨x, hx, (dom x z).1 d⟩
    · intro nd
      refine ⟨z, (hK.2 z hz).2 ?_, rfl⟩
      rintro ⟨x, hx, d⟩
      exact nd ⟨_, ⟨x, hx, rfl⟩, (dom x z).2 d⟩

namespace Six

variable {v : Finset (Fin 6) → ℝ}

/-- The players other than `i`, as a copy of `Fin 5`. -/
noncomputable def others (i : Fin 6) : Fin 5 ≃ (({i}ᶜ : Finset (Fin 6))) :=
  Equiv.ofBijective (fun x => ⟨i.succAbove x, by simp [Fin.succAbove_ne]⟩) (by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun a b q => ?_, ?_⟩
    · exact Fin.succAbove_right_injective (Subtype.ext_iff.1 q)
    · simp [card_compl])

theorem others_val (i : Fin 6) (x : Fin 5) : (others i x : Fin 6) = i.succAbove x := rfl

/-- `{x_i = 0} × W`. -/
def lift6 (i : Fin 6) (z : Fin 5 → ℝ) : Fin 6 → ℝ := Fin.insertNth (α := fun _ => ℝ) i 0 z

theorem lift6_self (i : Fin 6) (z : Fin 5 → ℝ) : lift6 i z i = 0 := by simp [lift6]

theorem lift6_eq (i : Fin 6) (z : Fin 5 → ℝ) :
    extend ({i}ᶜ : Finset (Fin 6)) (fun b => z ((others i).symm b)) = lift6 i z := by
  funext j
  rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨x, rfl⟩
  · simp [extend, lift6]
  · have m : i.succAbove x ∈ ({i}ᶜ : Finset (Fin 6)) := by simp [Fin.succAbove_ne]
    have s : (others i).symm ⟨i.succAbove x, m⟩ = x :=
      (others i).symm_apply_eq.2 rfl
    simp [extend, lift6, Fin.succAbove_ne, s]

/-- **A stable set of the game without `i` gives one of the six-player game.** -/
theorem stable_of_five (cs : ∀ T : Finset (Fin 6), v T + v Tᶜ = 1)
    (single : ∀ i, v {i} = 0) (univ6 : v univ = 1) (i : Fin 6)
    {W : Set (Fin 5 → ℝ)} (hW : IsStable (rst v i) W) : IsStable v (lift6 i '' W) := by
  have v0 : v ∅ = 0 := by
    have := cs ∅
    rw [compl_empty, univ6] at this
    linarith
  have hK : v ({i}ᶜ : Finset (Fin 6)) = v univ := by
    have := cs {i}
    rw [single] at this
    linarith
  have M := isStable_map (others i) hW
  have e : (fun S : Finset (({i}ᶜ : Finset (Fin 6))) =>
      rst v i (S.map (others i).symm.toEmbedding)) = restrict v ({i}ᶜ : Finset (Fin 6)) := by
    funext S
    unfold rst restrict
    rw [map_map]
    refine congrArg v (congrArg (fun f => S.map f) ?_)
    apply Function.Embedding.ext
    intro s
    exact congrArg Subtype.val ((others i).apply_symm_apply s)
  rw [e] at M
  have := stable_extend v0 (fun j _ => single j) hK M
  rw [Set.image_image] at this
  simpa only [lift6_eq] using this

/-- **The translation, for every player**: the game without `i` is in the region of THEOREM-H5, and
its violated pairs are exactly the violated `(i, pq)` of the six-player game. -/
theorem translate (cs : ∀ T : Finset (Fin 6), v T + v Tᶜ = 1)
    (sa : VNM.Superadditive v) (single : ∀ i, v {i} = 0) (univ6 : v univ = 1)
    (two : ∀ S : Finset (Fin 6), S.card = 2 → 7 / 25 ≤ v S ∧ v S ≤ 7 / 20)
    (three : ∀ S : Finset (Fin 6), S.card = 3 → 9 / 20 ≤ v S ∧ v S ≤ 11 / 20) (i : Fin 6) :
    Tops.Region (rst v i) ∧ ∀ p q : Fin 5, p ≠ q →
      (¬ Tops.Pn (rst v i) p q ≤ rst v i {p, q} ↔ Viol v i (i.succAbove p) (i.succAbove q)) := by
  have card : ∀ U : Finset (Fin 5), (U.map i.succAboveEmb).card = U.card := fun U => card_map _
  have off : ∀ x, i ≠ i.succAboveEmb x := fun x => (Fin.succAbove_ne i x).symm
  have all : (univ : Finset (Fin 5)).map i.succAboveEmb = {i}ᶜ := by
    have key : ∀ i : Fin 6, (univ : Finset (Fin 5)).map i.succAboveEmb = {i}ᶜ := by decide +kernel
    exact key i
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, fun p q pq => ?_⟩
  · have := cs {i}
    rw [single] at this
    unfold rst; rw [all]; linarith
  · intro x; unfold rst; rw [map_singleton]; exact single _
  · intro S c; exact two _ (by rw [card]; exact c)
  · intro S c; exact three _ (by rw [card]; exact c)
  · intro S c
    have c2 : (S.map i.succAboveEmb)ᶜ.card = 2 := by
      rw [card_compl, card, c]; rfl
    have := two _ c2
    have := cs (S.map i.succAboveEmb)
    unfold rst; constructor <;> linarith
  · have := sa ∅ ∅ (disjoint_empty_left _)
    rw [empty_union] at this
    unfold rst; rw [map_empty]; linarith
  · intro S T d
    unfold rst; rw [map_union]; exact sa _ _ ((disjoint_map _).2 d)
  have set : univ \ {i, i.succAboveEmb p, i.succAboveEmb q}
      = (univ \ {p, q} : Finset (Fin 5)).map i.succAboveEmb := by
    have key : ∀ (i : Fin 6) (p q : Fin 5),
        univ \ {i, i.succAboveEmb p, i.succAboveEmb q}
          = (univ \ {p, q} : Finset (Fin 5)).map i.succAboveEmb := by decide +kernel
    exact key i p q
  have same : Tops.Pn (rst v i) p q = (∑ m ∈ univ \ {i, i.succAboveEmb p, i.succAboveEmb q},
      v {i.succAboveEmb p, i.succAboveEmb q, m} - 1) / 2 := by
    unfold Tops.Pn rst
    rw [set, sum_map]
    simp only [map_insert, map_singleton]
  have pv : rst v i {p, q} = v {i.succAboveEmb p, i.succAboveEmb q} := by
    unfold rst; simp only [map_insert, map_singleton]
  rw [not_le, same, pv]
  exact ⟨fun h => ⟨fun e => pq (i.succAboveEmb.injective e), off p, off q, h⟩, fun h => h.2.2.2⟩

/-- THEOREM-H5's statement (a hypothesis here, not proved). -/
def TheoremH5 : Prop :=
  ∀ u : Finset (Fin 5) → ℝ, Tops.Region u → Tops.H5 u → ∃ K, IsStable u K

/-- Theorem K5's statement with side condition `C` on the violated pair (a hypothesis here). -/
def TheoremK5 (C : (Finset (Fin 5) → ℝ) → Fin 5 → Fin 5 → Prop) : Prop :=
  ∀ u : Finset (Fin 5) → ℝ, Tops.Region u → ∀ p₀ q₀ : Fin 5, p₀ ≠ q₀ →
    ¬ Tops.Pn u p₀ q₀ ≤ u {p₀, q₀} →
    (∀ p q : Fin 5, p ≠ q → ({p, q} : Finset (Fin 5)) ≠ {p₀, q₀} → Tops.Pn u p q ≤ u {p, q}) →
    C u p₀ q₀ → ∃ K, IsStable u K

/-- **The composition at a given player** (the player Lemma L chooses): if the game without `i`
has no violated pair, or exactly one and it satisfies `C`, the six-player game is solvable. -/
theorem solvable_at (C : (Finset (Fin 5) → ℝ) → Fin 5 → Fin 5 → Prop)
    (h5 : TheoremH5) (k5 : TheoremK5 C)
    (cs : ∀ T : Finset (Fin 6), v T + v Tᶜ = 1)
    (sa : VNM.Superadditive v) (single : ∀ i, v {i} = 0) (univ6 : v univ = 1)
    (two : ∀ S : Finset (Fin 6), S.card = 2 → 7 / 25 ≤ v S ∧ v S ≤ 7 / 20)
    (three : ∀ S : Finset (Fin 6), S.card = 3 → 9 / 20 ≤ v S ∧ v S ≤ 11 / 20) (i : Fin 6)
    (L : Tops.H5 (rst v i) ∨ ∃ p₀ q₀ : Fin 5, p₀ ≠ q₀ ∧
      ¬ Tops.Pn (rst v i) p₀ q₀ ≤ rst v i {p₀, q₀} ∧
      (∀ p q : Fin 5, p ≠ q → ({p, q} : Finset (Fin 5)) ≠ {p₀, q₀} →
        Tops.Pn (rst v i) p q ≤ rst v i {p, q}) ∧ C (rst v i) p₀ q₀) :
    ∃ W : Set (Fin 5 → ℝ), IsStable (rst v i) W ∧ IsStable v (lift6 i '' W) := by
  have R := (translate cs sa single univ6 two three i).1
  have : ∃ W, IsStable (rst v i) W := by
    rcases L with h | ⟨p₀, q₀, n, bad, rest, c⟩
    · exact h5 _ R h
    · exact k5 _ R p₀ q₀ n bad rest c
  obtain ⟨W, hW⟩ := this
  exact ⟨W, hW, stable_of_five cs single univ6 i hW⟩

/-- **Without Lemma L**: if theorem K5 held with no side condition, every game of the region would
be solvable, by `one_violated_pair`. -/
theorem solvable_six (h5 : TheoremH5) (k5 : TheoremK5 fun _ _ _ => True)
    (cs : ∀ T : Finset (Fin 6), v T + v Tᶜ = 1)
    (sa : VNM.Superadditive v) (single : ∀ i, v {i} = 0) (univ6 : v univ = 1)
    (two : ∀ S : Finset (Fin 6), S.card = 2 → 7 / 25 ≤ v S ∧ v S ≤ 7 / 20)
    (three : ∀ S : Finset (Fin 6), S.card = 3 → 9 / 20 ≤ v S ∧ v S ≤ 11 / 20) :
    ∃ (i : Fin 6) (W : Set (Fin 5 → ℝ)), IsStable (rst v i) W ∧ IsStable v (lift6 i '' W) := by
  obtain ⟨i, -, p₀, q₀, only⟩ := h5_except_one cs sa single univ6 two three
  refine ⟨i, solvable_at _ h5 k5 cs sa single univ6 two three i ?_⟩
  by_cases h : Tops.H5 (rst v i)
  · exact Or.inl h
  have : ∃ a b : Fin 5, a ≠ b ∧ ¬ Tops.Pn (rst v i) a b ≤ rst v i {a, b} := by
    by_contra no
    exact h fun a b ab => by_contra fun q => no ⟨a, b, ab, q⟩
  obtain ⟨a, b, ab, bad⟩ := this
  have eab : ({a, b} : Finset (Fin 5)) = {p₀, q₀} := by
    by_contra ne
    exact bad (only a b ab ne)
  refine Or.inr ⟨a, b, ab, bad, fun p q pq ne => ?_, trivial⟩
  exact only p q pq (eab ▸ ne)

end Six
end VNM

#print axioms VNM.isStable_map
#print axioms VNM.Six.stable_of_five
#print axioms VNM.Six.translate
#print axioms VNM.Six.solvable_at
#print axioms VNM.Six.solvable_six
