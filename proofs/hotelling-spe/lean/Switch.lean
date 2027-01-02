import Verify

/-! # Type switches: the parts that do not depend on the numerics

At the switch points y1 (T1c to T1b) and y2 (T1b to T1a) a gap of one firm's support closes, `b = a + 2z` in
`Side`.  Then the atom of that distribution is zero, so the solution of the type with the gap solves the
equations of the next type (RESULT.md, 3.4 step 1).  The switch y0 (T2 to T1c) is not treated here.
`one_of_two` is the sign argument that follows once the two switching quantities are monotone. -/

open Set

namespace Hotelling

lemma Side.atom_zero {x y z E a c d b : ℝ} (h : Side x y z E a c d b) (hb : b = a + 2 * z) :
    UD x y E z a c d b = 0 := by
  have hbz : b - z = a + z := by rw [hb]; ring
  have hmem : b - z ∈ Icc (d - z) (b - z) := ⟨by linarith [h.hdb], le_rfl⟩
  have h1 := h.Af_const hmem
  have h2 := h.Af_ci
  rw [h1, hbz, ← h.Bf_di, h.Bf_di_eq] at h2
  have hpos : 0 < a + z := add_pos h.ha h.hz
  have h3 : (a + z) * (y * UD x y E z a c d b) = 0 := by linarith
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact absurd h4 hpos.ne'
  · exact (mul_eq_zero.1 h4).resolve_left h.hy.ne'

/-- If `q` (left type) decreases, `r` (right type) increases and both vanish at `yk`, then at every `y` of the
window one of the two types is valid. -/
lemma one_of_two {u v yk : ℝ} {q r : ℝ → ℝ} (hq : AntitoneOn q (Icc u v)) (hr : MonotoneOn r (Icc u v))
    (hk : yk ∈ Icc u v) (q0 : q yk = 0) (r0 : r yk = 0) : ∀ y ∈ Icc u v, 0 ≤ q y ∨ 0 ≤ r y := by
  intro y hy
  rcases le_total y yk with h | h
  · exact Or.inl (q0 ▸ hq hy hk h)
  · exact Or.inr (r0 ▸ hr hk hy h)

end Hotelling

#print axioms Hotelling.Side.atom_zero
#print axioms Hotelling.one_of_two
