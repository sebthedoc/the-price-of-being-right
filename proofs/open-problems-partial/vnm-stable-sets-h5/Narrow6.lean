import H5Six

/-!
# Six players with narrow triples: an unconditional theorem

Pairs in [7/25, 7/20] and triples in [12/25, 13/25].  Then in every five-player game `rst v i` every
pair satisfies (H5): `Pn = (sum of three triples - 1)/2 ≤ (3·13/25 - 1)/2 = 7/25 ≤ v{p,q}`.  So
`h5_six` applies at **every** player.  The bound 13/25 is exact for this argument:
`3·13/25 - 1 = 2·7/25`.

* `narrow_h5`, `narrow_six`, `narrow_six_solvable`.
* Not vacuous: `narrow_witness_wv` (the symmetric game) and `narrow_witness_asym` (a game with two
  different extreme pairs and two complementary extreme triples), both with superadditivity.
-/

open Finset

namespace VNM.Six

variable {v : Finset (Fin 6) → ℝ}

/-- With narrow triples every five-player game obtained by deleting a player satisfies (H5). -/
theorem narrow_h5
    (two : ∀ S : Finset (Fin 6), S.card = 2 → 7 / 25 ≤ v S ∧ v S ≤ 7 / 20)
    (three : ∀ S : Finset (Fin 6), S.card = 3 → 12 / 25 ≤ v S ∧ v S ≤ 13 / 25) (i : Fin 6) :
    Tops.H5 (rst v i) := by
  intro p q pq
  have card : ∀ U : Finset (Fin 5), (U.map i.succAboveEmb).card = U.card := fun U => card_map _
  have c3 : ∀ p q : Fin 5, p ≠ q → (univ \ {p, q} : Finset (Fin 5)).card = 3 := by decide +kernel
  have t3 : ∀ p q : Fin 5, p ≠ q → ∀ m ∈ (univ \ {p, q} : Finset (Fin 5)),
      ({p, q, m} : Finset (Fin 5)).card = 3 := by decide +kernel
  have s : ∑ m ∈ univ \ {p, q}, rst v i {p, q, m} ≤ ∑ _m ∈ univ \ {p, q}, (13 / 25 : ℝ) := by
    refine sum_le_sum fun m hm => ?_
    exact (three _ (by rw [card]; exact t3 p q pq m hm)).2
  rw [sum_const, c3 p q pq, nsmul_eq_mul] at s
  have l : 7 / 25 ≤ rst v i {p, q} := (two _ (by rw [card]; exact card_pair pq)).1
  have e : ((3 : ℕ) : ℝ) * (13 / 25) = 39 / 25 := by norm_num
  rw [e] at s
  unfold Tops.Pn
  linarith

/-- **Six players, narrow triples**: at every player `i` there is a stable set of the form
`{x_i = 0} × W`. -/
theorem narrow_six (cs : ∀ T : Finset (Fin 6), v T + v Tᶜ = 1)
    (single : ∀ i, v {i} = 0) (univ6 : v univ = 1)
    (two : ∀ S : Finset (Fin 6), S.card = 2 → 7 / 25 ≤ v S ∧ v S ≤ 7 / 20)
    (three : ∀ S : Finset (Fin 6), S.card = 3 → 12 / 25 ≤ v S ∧ v S ≤ 13 / 25) (i : Fin 6) :
    ∃ W : Set (Fin 5 → ℝ), IsStable v (lift6 i '' W) := by
  refine h5_six cs single univ6 two (fun S c => ?_) i (narrow_h5 two three i)
  obtain ⟨a, b⟩ := three S c
  constructor <;> linarith

/-- Every such game has a stable set. -/
theorem narrow_six_solvable (cs : ∀ T : Finset (Fin 6), v T + v Tᶜ = 1)
    (single : ∀ i, v {i} = 0) (univ6 : v univ = 1)
    (two : ∀ S : Finset (Fin 6), S.card = 2 → 7 / 25 ≤ v S ∧ v S ≤ 7 / 20)
    (three : ∀ S : Finset (Fin 6), S.card = 3 → 12 / 25 ≤ v S ∧ v S ≤ 13 / 25) :
    ∃ K : Set (Fin 6 → ℝ), IsStable v K := by
  obtain ⟨W, hW⟩ := narrow_six cs single univ6 two three 0
  exact ⟨_, hW⟩

/-- The symmetric game `wv` (pairs .3, triples .5) is in the region. -/
theorem narrow_witness_wv : (∀ T, wv T + wv Tᶜ = 1) ∧ VNM.Superadditive wv ∧ (∀ i, wv {i} = 0) ∧
    wv univ = 1 ∧ (∀ S : Finset (Fin 6), S.card = 2 → 7 / 25 ≤ wv S ∧ wv S ≤ 7 / 20) ∧
    (∀ S : Finset (Fin 6), S.card = 3 → 12 / 25 ≤ wv S ∧ wv S ≤ 13 / 25) := by
  obtain ⟨cs, sa, single, univ6, two, -⟩ := witness
  refine ⟨cs, sa, single, univ6, two, fun S c => ?_⟩
  have : wv S = 1 / 2 := by
    unfold wv wn; rw [c]; norm_num [List.getD]
  rw [this]; norm_num

/-- Worths in hundredths of the asymmetric game: pair 01 at 28, pair 23 at 35, triple 024 at 48, its
complement 135 at 52; every other pair 30, triple 50; four-player sets from the constant sum. -/
def an (S : Finset (Fin 6)) : ℕ :=
  if S = {0, 1} then 28 else if S = {2, 3} then 35
  else if S = {0, 2, 4} then 48 else if S = {1, 3, 5} then 52
  else if S = {2, 3, 4, 5} then 72 else if S = {0, 1, 4, 5} then 65
  else [0, 0, 30, 50, 70, 100, 100].getD S.card 0

noncomputable def av (S : Finset (Fin 6)) : ℝ := an S / 100

/-- The asymmetric game satisfies all hypotheses, superadditivity included. -/
theorem narrow_witness_asym : (∀ T, av T + av Tᶜ = 1) ∧ VNM.Superadditive av ∧ (∀ i, av {i} = 0) ∧
    av univ = 1 ∧ (∀ S : Finset (Fin 6), S.card = 2 → 7 / 25 ≤ av S ∧ av S ≤ 7 / 20) ∧
    (∀ S : Finset (Fin 6), S.card = 3 → 12 / 25 ≤ av S ∧ av S ≤ 13 / 25) ∧
    av {0, 1} = 7 / 25 ∧ av {2, 3} = 7 / 20 ∧ av {0, 2, 4} = 12 / 25 ∧ av {1, 3, 5} = 13 / 25 := by
  have k1 : ∀ T : Finset (Fin 6), an T + an Tᶜ = 100 := by decide +kernel
  have k2 : ∀ S T : Finset (Fin 6), Disjoint S T → an S + an T ≤ an (S ∪ T) := by decide +kernel
  have k3 : ∀ i : Fin 6, an {i} = 0 := by decide +kernel
  have k4 : an univ = 100 := by decide +kernel
  have k5 : ∀ S : Finset (Fin 6), S.card = 2 → 28 ≤ an S ∧ an S ≤ 35 := by decide +kernel
  have k6 : ∀ S : Finset (Fin 6), S.card = 3 → 48 ≤ an S ∧ an S ≤ 52 := by decide +kernel
  have k7 : an {0, 1} = 28 ∧ an {2, 3} = 35 ∧ an {0, 2, 4} = 48 ∧ an {1, 3, 5} = 52 := by
    decide +kernel
  refine ⟨fun T => ?_, fun S T d => ?_, fun i => ?_, ?_, fun S c => ?_, fun S c => ?_,
    ?_, ?_, ?_, ?_⟩
  · have : (an T : ℝ) + an Tᶜ = 100 := by exact_mod_cast k1 T
    unfold av; linarith
  · have : (an S : ℝ) + an T ≤ an (S ∪ T) := by exact_mod_cast k2 S T d
    unfold av; linarith
  · unfold av; rw [k3]; norm_num
  · unfold av; rw [k4]; norm_num
  · have a : (28 : ℝ) ≤ an S := by exact_mod_cast (k5 S c).1
    have b : (an S : ℝ) ≤ 35 := by exact_mod_cast (k5 S c).2
    unfold av; constructor <;> linarith
  · have a : (48 : ℝ) ≤ an S := by exact_mod_cast (k6 S c).1
    have b : (an S : ℝ) ≤ 52 := by exact_mod_cast (k6 S c).2
    unfold av; constructor <;> linarith
  · unfold av; rw [k7.1]; norm_num
  · unfold av; rw [k7.2.1]; norm_num
  · unfold av; rw [k7.2.2.1]; norm_num
  · unfold av; rw [k7.2.2.2]; norm_num

/-- The asymmetric game has a stable set. -/
theorem narrow_asym_solvable : ∃ K : Set (Fin 6 → ℝ), IsStable av K := by
  obtain ⟨cs, -, single, univ6, two, three, -⟩ := narrow_witness_asym
  exact narrow_six_solvable cs single univ6 two three

#print axioms narrow_h5
#print axioms narrow_six
#print axioms narrow_six_solvable
#print axioms narrow_witness_wv
#print axioms narrow_witness_asym
#print axioms narrow_asym_solvable

end VNM.Six
