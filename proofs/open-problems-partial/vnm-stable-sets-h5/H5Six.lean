import H5Final
import Chain6

/-!
# THEOREM-H5 in the six-player composition

* `theoremH5_proved` : the proposition `TheoremH5` of `Chain6.lean`, from `h5_stable`.
* `h5_six` : a six-player constant-sum game in the range that satisfies (H5) at every pair of the
  five-player game without some player `i` has a stable set `{x_i = 0} × W`.
  Superadditivity is not needed.  `v univ = 1` is the normalisation of `Chain6.lean`.
* `h5_six_nonempty` : a game satisfying all hypotheses of `h5_six`, superadditivity included.
-/

open Finset

namespace VNM.Six

/-- THEOREM-H5 in the form used by the composition (`Chain6.lean`). -/
theorem theoremH5_proved : TheoremH5 :=
  fun _ R h => VNM.Tops.h5_stable R.toGame h

variable {v : Finset (Fin 6) → ℝ}

/-- The game without `i` is in the five-player range of `h5_stable`; the four-set range comes from
the pair range by the constant-sum identity. -/
theorem game_rst (cs : ∀ T : Finset (Fin 6), v T + v Tᶜ = 1)
    (single : ∀ i, v {i} = 0) (univ6 : v univ = 1)
    (two : ∀ S : Finset (Fin 6), S.card = 2 → 7 / 25 ≤ v S ∧ v S ≤ 7 / 20)
    (three : ∀ S : Finset (Fin 6), S.card = 3 → 9 / 20 ≤ v S ∧ v S ≤ 11 / 20) (i : Fin 6) :
    Tops.Game (rst v i) := by
  have card : ∀ U : Finset (Fin 5), (U.map i.succAboveEmb).card = U.card := fun U => card_map _
  have all : (univ : Finset (Fin 5)).map i.succAboveEmb = {i}ᶜ := by
    have key : ∀ i : Fin 6, (univ : Finset (Fin 5)).map i.succAboveEmb = {i}ᶜ := by decide +kernel
    exact key i
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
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
  · have := cs ∅
    rw [compl_empty, univ6] at this
    unfold rst; rw [map_empty]; linarith

/-- **Six players.**  If (H5) holds at every pair of the game without `i`, the six-player game has
a stable set of the form `{x_i = 0} × W`. -/
theorem h5_six (cs : ∀ T : Finset (Fin 6), v T + v Tᶜ = 1)
    (single : ∀ i, v {i} = 0) (univ6 : v univ = 1)
    (two : ∀ S : Finset (Fin 6), S.card = 2 → 7 / 25 ≤ v S ∧ v S ≤ 7 / 20)
    (three : ∀ S : Finset (Fin 6), S.card = 3 → 9 / 20 ≤ v S ∧ v S ≤ 11 / 20) (i : Fin 6)
    (h5 : Tops.H5 (rst v i)) :
    ∃ W : Set (Fin 5 → ℝ), IsStable v (lift6 i '' W) := by
  obtain ⟨W, hW⟩ := VNM.Tops.h5_stable (game_rst cs single univ6 two three i) h5
  exact ⟨W, stable_of_five cs single univ6 i hW⟩

/-- The same, without naming the form of the stable set. -/
theorem h5_six_solvable (cs : ∀ T : Finset (Fin 6), v T + v Tᶜ = 1)
    (single : ∀ i, v {i} = 0) (univ6 : v univ = 1)
    (two : ∀ S : Finset (Fin 6), S.card = 2 → 7 / 25 ≤ v S ∧ v S ≤ 7 / 20)
    (three : ∀ S : Finset (Fin 6), S.card = 3 → 9 / 20 ≤ v S ∧ v S ≤ 11 / 20)
    (h5 : ∃ i, Tops.H5 (rst v i)) : ∃ K : Set (Fin 6 → ℝ), IsStable v K := by
  obtain ⟨i, h⟩ := h5
  obtain ⟨W, hW⟩ := h5_six cs single univ6 two three i h
  exact ⟨_, hW⟩

/-- The symmetric game `wv` of `OnePair6.lean` (pairs .3, triples .5, four-sets .7) satisfies (H5)
at every pair of every five-player game `rst wv i`. -/
theorem wv_h5 (i : Fin 6) : Tops.H5 (rst wv i) := by
  obtain ⟨-, -, -, -, two, -⟩ := witness
  have val : ∀ (S : Finset (Fin 5)) (k : ℕ), S.card = k →
      rst wv i S = ([0, 0, 30, 50, 70, 100, 100].getD k 0 : ℕ) / 100 := by
    intro S k h; unfold rst wv wn; rw [card_map, h]
  intro p q pq
  have c3 : ∀ p q : Fin 5, p ≠ q → (univ \ {p, q} : Finset (Fin 5)).card = 3 := by decide +kernel
  have t3 : ∀ p q : Fin 5, p ≠ q → ∀ m ∈ (univ \ {p, q} : Finset (Fin 5)),
      ({p, q, m} : Finset (Fin 5)).card = 3 := by decide +kernel
  have s : ∑ m ∈ univ \ {p, q}, rst wv i {p, q, m} = ∑ _m ∈ univ \ {p, q}, (1 / 2 : ℝ) := by
    refine sum_congr rfl fun m hm => ?_
    rw [val _ 3 (t3 p q pq m hm)]; norm_num [List.getD]
  unfold Tops.Pn
  rw [s, sum_const, c3 p q pq, val _ 2 (card_pair pq)]
  norm_num [List.getD]

/-- The hypotheses of `h5_six` are not empty, superadditivity included. -/
theorem h5_six_nonempty : ∃ v : Finset (Fin 6) → ℝ, (∀ T, v T + v Tᶜ = 1) ∧ VNM.Superadditive v ∧
    (∀ i, v {i} = 0) ∧ v univ = 1 ∧
    (∀ S : Finset (Fin 6), S.card = 2 → 7 / 25 ≤ v S ∧ v S ≤ 7 / 20) ∧
    (∀ S : Finset (Fin 6), S.card = 3 → 9 / 20 ≤ v S ∧ v S ≤ 11 / 20) ∧
    ∀ i, Tops.H5 (rst v i) := by
  obtain ⟨cs, sa, single, univ6, two, three⟩ := witness
  exact ⟨wv, cs, sa, single, univ6, two, three, wv_h5⟩

/-- Some game satisfying them, together with a stable set of it. -/
theorem h5_six_witness : ∃ K : Set (Fin 6 → ℝ), IsStable wv K := by
  obtain ⟨cs, -, single, univ6, two, three⟩ := witness
  exact h5_six_solvable cs single univ6 two three ⟨0, wv_h5 0⟩

#print axioms theoremH5_proved
#print axioms h5_six
#print axioms h5_six_solvable
#print axioms wv_h5
#print axioms h5_six_nonempty
#print axioms h5_six_witness

end VNM.Six
