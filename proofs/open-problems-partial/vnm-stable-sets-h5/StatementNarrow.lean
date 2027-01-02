import StatementH5
import Narrow6
/-! The six-player statement with narrow triples, restated in the gate's terms, with an asymmetric game
that meets the hypotheses. -/
set_option autoImplicit false
open Finset

namespace VNMStable3

theorem narrow (v : Finset (Fin 6) → ℝ) (zero : ∀ i, v {i} = 0) (one : v univ = 1)
    (cs : ∀ S : Finset (Fin 6), v S + v Sᶜ = v univ)
    (pairs : ∀ S : Finset (Fin 6), S.card = 2 → 28 / 100 ≤ v S ∧ v S ≤ 35 / 100)
    (triples : ∀ S : Finset (Fin 6), S.card = 3 → 48 / 100 ≤ v S ∧ v S ≤ 52 / 100)
    (i : Fin 6) : ∃ K, Stab v K ∧ ∀ x ∈ K, x i = 0 := by
  refine six v zero one cs pairs (fun S c => ?_) i (fun p q n => ?_)
  · have := triples S c; constructor <;> linarith [this.1, this.2]
  have n' := n
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at n'
  obtain ⟨⟨ip, iq⟩, pq⟩ := n'
  set S := ((univ.erase i).erase p).erase q with hS
  have cardS : S.card = 3 := by
    rw [hS, card_erase_of_mem, card_erase_of_mem, card_erase_of_mem]
    · rfl
    · simp
    · simp [Ne.symm ip]
    · simp [Ne.symm pq, Ne.symm iq]
  have s : ∑ j ∈ S, v {p, q, j} ≤ S.card • (52 / 100 : ℝ) := by
    refine sum_le_card_nsmul S _ _ fun j hj => (triples _ ?_).2
    have jq : j ≠ q := by rw [hS] at hj; exact (mem_erase.1 hj).1
    have jp : j ≠ p := by rw [hS] at hj; exact (mem_erase.1 (mem_erase.1 hj).2).1
    rw [card_insert_of_notMem, card_pair (Ne.symm jq)]
    simp [pq, Ne.symm jp]
  rw [cardS] at s
  norm_num at s
  have := (pairs {p, q} (card_pair pq)).1
  linarith

/-- An asymmetric superadditive game in the narrow range. -/
theorem narrow_example : (∀ S T : Finset (Fin 6), Disjoint S T →
    VNM.Six.av S + VNM.Six.av T ≤ VNM.Six.av (S ∪ T)) ∧ ∃ K, Stab VNM.Six.av K := by
  obtain ⟨-, sa, zero, -⟩ := VNM.Six.narrow_witness_asym
  obtain ⟨K, h⟩ := VNM.Six.narrow_asym_solvable
  exact ⟨sa, K, bridge _ zero K h⟩

end VNMStable3
#print axioms VNMStable3.narrow
#print axioms VNMStable3.narrow_example
#print axioms VNM.Six.narrow_six_solvable
