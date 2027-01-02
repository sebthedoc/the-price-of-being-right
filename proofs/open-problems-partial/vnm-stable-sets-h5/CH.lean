import N4h
namespace VNM.Tops
variable {v : Finset (Fin 5) → ℝ}

theorem pn5 (h5 : H5 v) {h j a b c : Fin 5} (n : [h, j, a, b, c].Nodup) :
    (v {h, j, a} + v {h, j, b} + v {h, j, c} - 1) / 2 ≤ v {h, j} := by
  have e : ∀ h j a b c : Fin 5, [h, j, a, b, c].Nodup →
      h ≠ j ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ (Finset.univ \ {h, j} : Finset (Fin 5)) = {a, b, c} := by
    decide +kernel
  obtain ⟨hj, ab, ac, bc, e1⟩ := e h j a b c n
  have q := h5 h j hj
  unfold Pn at q
  rw [e1, Finset.sum_insert (by simp [ab, ac]), Finset.sum_pair bc] at q
  linarith

theorem perm4 : ∀ h a b c d : Fin 5, [h, a, b, c, d].Nodup →
    [h, a, b, c, d].Nodup ∧ [h, b, a, c, d].Nodup ∧ [h, c, a, b, d].Nodup ∧
      [h, d, a, b, c].Nodup := by decide +kernel

end VNM.Tops
