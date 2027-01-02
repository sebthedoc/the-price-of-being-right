import TwoL

/-! Lemmas K1 and K2 of H5-OPEN-CASES-O1-O2 (199782a7), and `OpenLH`, `OpenHH` restated as what
they leave. -/

set_option maxHeartbeats 1000000

namespace VNM.Tops

variable {v : Finset (Fin 5) → ℝ}

/-- The rows of K1 for `y` and the choice `c`, `d` of the two other players. -/
def K1Rows (v : Finset (Fin 5) → ℝ) (p q j c d : Fin 5) (y : Fin 5 → ℝ) : Prop :=
  y p + y d ≤ v {p, d} ∧ v {p, q, j} - (y p + y q + y j) ≤ v {p, j, c} - (y p + y j + y c)

/-- The rows of K2 for `y` and `x`. -/
def K2Rows (v : Finset (Fin 5) → ℝ) (p q j c d : Fin 5) (x y : Fin 5 → ℝ) : Prop :=
  y p + y d ≤ v {p, d} ∧ v {p, q, j} - (y p + y q + y j) ≤ v {p, q, c} - (y p + y q + y c) ∧
    v {p, q, c} - (x p + x q + x c) ≤ v {p, q, j} - (x p + x q + x j)

theorem lemma_K1 {p q j c d : Fin 5} {x y : Fin 5 → ℝ}
    (sx : x p + x q + x j + x c + x d = 1) (sy : y p + y q + y j + y c + y d = 1)
    (h : v {p, d} ≤ x p + x d) (t : v {p, j, c} ≤ x p + x j + x c)
    (le : x p + x q + x j ≤ v {p, q, j}) (r : K1Rows v p q j c d y)
    (gp : y p < x p) (gq : y q < x q) (gj : y j < x j) : False := by
  obtain ⟨r1, r2⟩ := r
  linarith

theorem lemma_K2 {p q j c d : Fin 5} {x y : Fin 5 → ℝ}
    (sx : x p + x q + x j + x c + x d = 1) (sy : y p + y q + y j + y c + y d = 1)
    (h : v {p, d} ≤ x p + x d) (r : K2Rows v p q j c d x y)
    (gq : y q < x q) (gj : y j < x j) : False := by
  obtain ⟨r1, r2, r3⟩ := r
  linarith

/-- Neither K1 nor K2 applies, for any naming of the two other players. -/
def NoK (v : Finset (Fin 5) → ℝ) (p q j : Fin 5) (x y : Fin 5 → ℝ) : Prop :=
  ∀ c d, [p, q, j, c, d].Nodup → ¬K1Rows v p q j c d y ∧ ¬K2Rows v p q j c d x y

/-- What K1 and K2 leave of `OpenLH`. -/
def OpenLH' (v : Finset (Fin 5) → ℝ) : Prop :=
  ∀ p q j x y, Pair v p q x y → [p, q, j].Nodup →
    IsLow v q x → x q < lv v q → lv v p ≤ y p →
    0 < Ex v p {p, q, j} → 0 < Ex v q {p, q, j} → NoK v p q j x y →
    x p + x q + x j ≤ v {p, q, j} → y p < x p → y q < x q → y j < x j → False

/-- What K1 and K2 leave of `OpenHH`. -/
def OpenHH' (v : Finset (Fin 5) → ℝ) : Prop :=
  ∀ p q j x y, Pair v p q x y → [p, q, j].Nodup →
    lv v q ≤ x q → lv v p ≤ y p →
    0 < Ex v p {p, q, j} → 0 < Ex v q {p, q, j} → NoK v p q j x y →
    x p + x q + x j ≤ v {p, q, j} → y p < x p → y q < x q → y j < x j → False

/-- The facts on the two points that K1 and K2 use. -/
theorem noK_of (H : Game v) (h5 : H5 v) {p q j : Fin 5} {x y : Fin 5 → ℝ} (P : Pair v p q x y)
    (n : [p, q, j].Nodup) (le : x p + x q + x j ≤ v {p, q, j}) (gp : y p < x p) (gq : y q < x q)
    (gj : y j < x j) : NoK v p q j x y := by
  intro c d n5
  obtain ⟨Kq, Cq, Dq, hx⟩ := P.xm
  obtain ⟨Kp, Cp, Dp, hy⟩ := P.ym
  have xi := imp_of_pieces Dq.isPieces x (Dq.subset hx)
  have yi := imp_of_pieces Dp.isPieces y (Dp.subset hy)
  have n0 := n5
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨pq, pj, pc, pd⟩, ⟨qj, qc, qd⟩, ⟨jc, jd⟩, cd⟩ := n0
  have sx : x p + x q + x j + x c + x d = 1 := (sum5 x n5).symm.trans (xi.1.trans H.univ)
  have sy : y p + y q + y j + y c + y d = 1 := (sum5 y n5).symm.trans (yi.1.trans H.univ)
  have h : v {p, d} ≤ x p + x d :=
    full_of_cutpieces H h5 Dq x hx p d pq (Ne.symm qd) pd
  have t : v {p, j, c} ≤ x p + x j + x c := by
    have card : ({p, j, c} : Finset (Fin 5)).card = 3 :=
      Finset.card_eq_three.mpr ⟨p, j, c, pj, pc, jc, rfl⟩
    have nq : q ∉ ({p, j, c} : Finset (Fin 5)) := by simp [Ne.symm pq, qj, qc]
    have a := (lemma_T H h5 Dq.isPieces (Dq.subset hx) card nq).2
    rwa [sum3 x p j c (by simp [pj, pc, jc])] at a
  exact ⟨fun r => lemma_K1 sx sy h t le r gp gq gj, fun r => lemma_K2 sx sy h r gq gj⟩

theorem openLH_of' (H : Game v) (h5 : H5 v) (O : OpenLH' v) : OpenLH v := by
  intro p q j x y P n L xl yh bp bq le gp gq gj
  exact O p q j x y P n L xl yh bp bq (noK_of H h5 P n le gp gq gj) le gp gq gj

theorem openHH_of' (H : Game v) (h5 : H5 v) (O : OpenHH' v) : OpenHH v := by
  intro p q j x y P n xh yh bp bq le gp gq gj
  exact O p q j x y P n xh yh bp bq (noK_of H h5 P n le gp gq gj) le gp gq gj

#print axioms noK_of
#print axioms openHH_of'

end VNM.Tops
