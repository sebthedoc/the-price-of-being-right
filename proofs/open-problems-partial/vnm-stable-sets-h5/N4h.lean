import PairL
/-! Theorem N (H5-INTERNAL-BY-HAND-6): no four-set carries a domination between two pieces of `h`,
and Lemma N2. Case splits over the rows of the pieces. -/
namespace VNM.Tops

variable {v : Finset (Fin 5) → ℝ}

set_option maxHeartbeats 20000000
set_option linter.all false

theorem mx_of (v : Finset (Fin 5) → ℝ) (h a b : Fin 5) (bad : 0 < Ex v h {h, a, b})
    (o : ∀ U ∈ tri h, 0 < Ex v h U → Ex v h U ≤ Ex v h {h, a, b}) :
    ∀ U ∈ tri h, Ex v h U ≤ Ex v h {h, a, b} := fun U hU => by
  by_cases q : 0 < Ex v h U
  · exact o U hU q
  · exact le_trans (not_lt.1 q) bad.le

theorem names {h a b c d : Fin 5} (n : [h, a, b, c, d].Nodup) (o : Fin 5) (ho : o ≠ h) :
    o = a ∨ o = b ∨ o = c ∨ o = d := by
  have : o ∈ ({h, a, b, c, d} : Finset (Fin 5)) := univ5 n ▸ Finset.mem_univ o
  simpa [ho] using this

theorem three_s (s : Fin 3 → ℝ) (t : Fin 3) (mu : ℝ) (sm : ∀ i, i ≠ t → s i = mu) (st : s t ≤ 0) :
    (s 1 = mu ∧ s 2 = mu ∧ s 0 ≤ 0) ∨ (s 0 = mu ∧ s 2 = mu ∧ s 1 ≤ 0) ∨
      (s 0 = mu ∧ s 1 = mu ∧ s 2 ≤ 0) := by
  fin_cases t
  · exact .inl ⟨sm 1 (by decide), sm 2 (by decide), st⟩
  · exact .inr (.inl ⟨sm 0 (by decide), sm 2 (by decide), st⟩)
  · exact .inr (.inr ⟨sm 0 (by decide), sm 1 (by decide), st⟩)

end VNM.Tops
