import TwoBad5

/-!
# The joint cut [J] for a couple of two-bad players (THEOREM-H5-frozen-v4, section [J])

`p` and `q` have the same two bad triples `pqb`, `pqc`; `d` is the fifth player.  The upper piece
`W` of `p` is cut by `x(qd) >= v(qd)`, that of `q` by `x(pd) >= v(pd)`; the lower pieces are not
cut.  `kJ` is the union.

* Pair `pd`: no piece is needed.  For a two-bad `p` Lemma P holds as soon as `z_p` is at the level
  (`lemmaPd`): the couple row of `(pqb, pqc)` is used in one certificate row only (`rP137`), and
  that row follows from the level.  `J.coreP` below is Lemma P without that couple row.
* Pair `pq` and the triples: [J.5] and [J.6], Case 1.
-/

open Finset

namespace VNM.Tops

namespace J

variable {v : Finset (Fin 5) → ℝ}

/-- The hypotheses of player `0` of Lemma P, without the couple row of `({0,2,3}, {0,2,4})`
(seen from the partner `1`); in its place the one inequality that row served (`row`). -/
structure Thr0 (v : Finset (Fin 5) → ℝ) (t : ℝ) : Prop where
  lev : Lev v 0 t
  arm : Arm v 0 t
  couples : ∀ U U' : Finset (Fin 5), U.card = 3 → 0 ∈ U → U'.card = 3 → 0 ∈ U' → Couple 0 1 U U' →
    ¬ ((U = {0,2,3} ∧ U' = {0,2,4}) ∨ (U = {0,2,4} ∧ U' = {0,2,3})) →
    Lev v 0 (-X v 0 U) ∨ Lev v 0 (-X v 0 U') ∨
      X v 0 U + X v 0 U' + (∑ u ∈ Finset.univ.erase 0, v {0, u} - 1) ≤ t
  row : v {0,1} + (v {0,2,3} + v {0,2,4} + v {0,3,4}) / 2 - 1 ≤ 3 / 2 * t

/-- Lemma P, hypotheses on `y` over the pair `{0,1}`. -/
structure HP (v : Finset (Fin 5) → ℝ) (y : Fin 5 → ℝ) : Prop where
  sum : y 0 + y 1 = v {0,1}
  t0 : Thr0 v (y 0)
  t1 : Thr v 1 0 (y 1)
  P : Pn v 0 1 ≤ v {0,1}

theorem cp0_0 {t : ℝ} (h : Thr0 v t) :
    Lev v 0 (-(v ({0,1,2} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({0,2} : Finset (Fin 5)))) ∨ Lev v 0 (-(v ({0,1,3} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({0,3} : Finset (Fin 5)))) ∨
    (v ({0,1,2} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({0,2} : Finset (Fin 5))) + (v ({0,1,3} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({0,3} : Finset (Fin 5))) + (v ({0,1} : Finset (Fin 5)) + v ({0,2} : Finset (Fin 5)) + v ({0,3} : Finset (Fin 5)) + v ({0,4} : Finset (Fin 5)) - 1) ≤ t := by
  have h1 := h.couples ({0,1,2} : Finset (Fin 5)) ({0,1,3} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide) (by unfold Couple; decide) (by decide)
  rw [X_eq 0 1 2 ({0,1,2} : Finset (Fin 5)) ({0,1} : Finset (Fin 5)) ({0,2} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide),
    X_eq 0 1 3 ({0,1,3} : Finset (Fin 5)) ({0,1} : Finset (Fin 5)) ({0,3} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide), tf0] at h1
  exact h1

theorem cp0_1 {t : ℝ} (h : Thr0 v t) :
    Lev v 0 (-(v ({0,1,2} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({0,2} : Finset (Fin 5)))) ∨ Lev v 0 (-(v ({0,1,4} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({0,4} : Finset (Fin 5)))) ∨
    (v ({0,1,2} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({0,2} : Finset (Fin 5))) + (v ({0,1,4} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({0,4} : Finset (Fin 5))) + (v ({0,1} : Finset (Fin 5)) + v ({0,2} : Finset (Fin 5)) + v ({0,3} : Finset (Fin 5)) + v ({0,4} : Finset (Fin 5)) - 1) ≤ t := by
  have h1 := h.couples ({0,1,2} : Finset (Fin 5)) ({0,1,4} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide) (by unfold Couple; decide) (by decide)
  rw [X_eq 0 1 2 ({0,1,2} : Finset (Fin 5)) ({0,1} : Finset (Fin 5)) ({0,2} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide),
    X_eq 0 1 4 ({0,1,4} : Finset (Fin 5)) ({0,1} : Finset (Fin 5)) ({0,4} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide), tf0] at h1
  exact h1

theorem cp0_2 {t : ℝ} (h : Thr0 v t) :
    Lev v 0 (-(v ({0,1,2} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({0,2} : Finset (Fin 5)))) ∨ Lev v 0 (-(v ({0,3,4} : Finset (Fin 5)) - v ({0,3} : Finset (Fin 5)) - v ({0,4} : Finset (Fin 5)))) ∨
    (v ({0,1,2} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({0,2} : Finset (Fin 5))) + (v ({0,3,4} : Finset (Fin 5)) - v ({0,3} : Finset (Fin 5)) - v ({0,4} : Finset (Fin 5))) + (v ({0,1} : Finset (Fin 5)) + v ({0,2} : Finset (Fin 5)) + v ({0,3} : Finset (Fin 5)) + v ({0,4} : Finset (Fin 5)) - 1) ≤ t := by
  have h1 := h.couples ({0,1,2} : Finset (Fin 5)) ({0,3,4} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide) (by unfold Couple; decide) (by decide)
  rw [X_eq 0 1 2 ({0,1,2} : Finset (Fin 5)) ({0,1} : Finset (Fin 5)) ({0,2} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide),
    X_eq 0 3 4 ({0,3,4} : Finset (Fin 5)) ({0,3} : Finset (Fin 5)) ({0,4} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide), tf0] at h1
  exact h1

theorem cp0_3 {t : ℝ} (h : Thr0 v t) :
    Lev v 0 (-(v ({0,1,3} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({0,3} : Finset (Fin 5)))) ∨ Lev v 0 (-(v ({0,1,4} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({0,4} : Finset (Fin 5)))) ∨
    (v ({0,1,3} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({0,3} : Finset (Fin 5))) + (v ({0,1,4} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({0,4} : Finset (Fin 5))) + (v ({0,1} : Finset (Fin 5)) + v ({0,2} : Finset (Fin 5)) + v ({0,3} : Finset (Fin 5)) + v ({0,4} : Finset (Fin 5)) - 1) ≤ t := by
  have h1 := h.couples ({0,1,3} : Finset (Fin 5)) ({0,1,4} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide) (by unfold Couple; decide) (by decide)
  rw [X_eq 0 1 3 ({0,1,3} : Finset (Fin 5)) ({0,1} : Finset (Fin 5)) ({0,3} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide),
    X_eq 0 1 4 ({0,1,4} : Finset (Fin 5)) ({0,1} : Finset (Fin 5)) ({0,4} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide), tf0] at h1
  exact h1

theorem cp0_4 {t : ℝ} (h : Thr0 v t) :
    Lev v 0 (-(v ({0,1,3} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({0,3} : Finset (Fin 5)))) ∨ Lev v 0 (-(v ({0,2,4} : Finset (Fin 5)) - v ({0,2} : Finset (Fin 5)) - v ({0,4} : Finset (Fin 5)))) ∨
    (v ({0,1,3} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({0,3} : Finset (Fin 5))) + (v ({0,2,4} : Finset (Fin 5)) - v ({0,2} : Finset (Fin 5)) - v ({0,4} : Finset (Fin 5))) + (v ({0,1} : Finset (Fin 5)) + v ({0,2} : Finset (Fin 5)) + v ({0,3} : Finset (Fin 5)) + v ({0,4} : Finset (Fin 5)) - 1) ≤ t := by
  have h1 := h.couples ({0,1,3} : Finset (Fin 5)) ({0,2,4} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide) (by unfold Couple; decide) (by decide)
  rw [X_eq 0 1 3 ({0,1,3} : Finset (Fin 5)) ({0,1} : Finset (Fin 5)) ({0,3} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide),
    X_eq 0 2 4 ({0,2,4} : Finset (Fin 5)) ({0,2} : Finset (Fin 5)) ({0,4} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide), tf0] at h1
  exact h1

theorem cp0_5 {t : ℝ} (h : Thr0 v t) :
    Lev v 0 (-(v ({0,1,4} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({0,4} : Finset (Fin 5)))) ∨ Lev v 0 (-(v ({0,2,3} : Finset (Fin 5)) - v ({0,2} : Finset (Fin 5)) - v ({0,3} : Finset (Fin 5)))) ∨
    (v ({0,1,4} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({0,4} : Finset (Fin 5))) + (v ({0,2,3} : Finset (Fin 5)) - v ({0,2} : Finset (Fin 5)) - v ({0,3} : Finset (Fin 5))) + (v ({0,1} : Finset (Fin 5)) + v ({0,2} : Finset (Fin 5)) + v ({0,3} : Finset (Fin 5)) + v ({0,4} : Finset (Fin 5)) - 1) ≤ t := by
  have h1 := h.couples ({0,1,4} : Finset (Fin 5)) ({0,2,3} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide) (by unfold Couple; decide) (by decide)
  rw [X_eq 0 1 4 ({0,1,4} : Finset (Fin 5)) ({0,1} : Finset (Fin 5)) ({0,4} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide),
    X_eq 0 2 3 ({0,2,3} : Finset (Fin 5)) ({0,2} : Finset (Fin 5)) ({0,3} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide), tf0] at h1
  exact h1

theorem cp0_7 {t : ℝ} (h : Thr0 v t) :
    Lev v 0 (-(v ({0,2,3} : Finset (Fin 5)) - v ({0,2} : Finset (Fin 5)) - v ({0,3} : Finset (Fin 5)))) ∨ Lev v 0 (-(v ({0,3,4} : Finset (Fin 5)) - v ({0,3} : Finset (Fin 5)) - v ({0,4} : Finset (Fin 5)))) ∨
    (v ({0,2,3} : Finset (Fin 5)) - v ({0,2} : Finset (Fin 5)) - v ({0,3} : Finset (Fin 5))) + (v ({0,3,4} : Finset (Fin 5)) - v ({0,3} : Finset (Fin 5)) - v ({0,4} : Finset (Fin 5))) + (v ({0,1} : Finset (Fin 5)) + v ({0,2} : Finset (Fin 5)) + v ({0,3} : Finset (Fin 5)) + v ({0,4} : Finset (Fin 5)) - 1) ≤ t := by
  have h1 := h.couples ({0,2,3} : Finset (Fin 5)) ({0,3,4} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide) (by unfold Couple; decide) (by decide)
  rw [X_eq 0 2 3 ({0,2,3} : Finset (Fin 5)) ({0,2} : Finset (Fin 5)) ({0,3} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide),
    X_eq 0 3 4 ({0,3,4} : Finset (Fin 5)) ({0,3} : Finset (Fin 5)) ({0,4} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide), tf0] at h1
  exact h1

theorem cp0_8 {t : ℝ} (h : Thr0 v t) :
    Lev v 0 (-(v ({0,2,4} : Finset (Fin 5)) - v ({0,2} : Finset (Fin 5)) - v ({0,4} : Finset (Fin 5)))) ∨ Lev v 0 (-(v ({0,3,4} : Finset (Fin 5)) - v ({0,3} : Finset (Fin 5)) - v ({0,4} : Finset (Fin 5)))) ∨
    (v ({0,2,4} : Finset (Fin 5)) - v ({0,2} : Finset (Fin 5)) - v ({0,4} : Finset (Fin 5))) + (v ({0,3,4} : Finset (Fin 5)) - v ({0,3} : Finset (Fin 5)) - v ({0,4} : Finset (Fin 5))) + (v ({0,1} : Finset (Fin 5)) + v ({0,2} : Finset (Fin 5)) + v ({0,3} : Finset (Fin 5)) + v ({0,4} : Finset (Fin 5)) - 1) ≤ t := by
  have h1 := h.couples ({0,2,4} : Finset (Fin 5)) ({0,3,4} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide) (by unfold Couple; decide) (by decide)
  rw [X_eq 0 2 4 ({0,2,4} : Finset (Fin 5)) ({0,2} : Finset (Fin 5)) ({0,4} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide),
    X_eq 0 3 4 ({0,3,4} : Finset (Fin 5)) ({0,3} : Finset (Fin 5)) ({0,4} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide), tf0] at h1
  exact h1

theorem cp1_0 {t : ℝ} (h : Thr v 1 0 t) :
    Lev v 1 (-(v ({0,1,2} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({1,2} : Finset (Fin 5)))) ∨ Lev v 1 (-(v ({0,1,3} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({1,3} : Finset (Fin 5)))) ∨
    (v ({0,1,2} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({1,2} : Finset (Fin 5))) + (v ({0,1,3} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({1,3} : Finset (Fin 5))) + (v ({0,1} : Finset (Fin 5)) + v ({1,2} : Finset (Fin 5)) + v ({1,3} : Finset (Fin 5)) + v ({1,4} : Finset (Fin 5)) - 1) ≤ t := by
  have h1 := h.couples ({0,1,2} : Finset (Fin 5)) ({0,1,3} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide) (by unfold Couple; decide)
  rw [X_eq 1 0 2 ({0,1,2} : Finset (Fin 5)) ({0,1} : Finset (Fin 5)) ({1,2} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide),
    X_eq 1 0 3 ({0,1,3} : Finset (Fin 5)) ({0,1} : Finset (Fin 5)) ({1,3} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide), tf1] at h1
  exact h1

theorem cp1_1 {t : ℝ} (h : Thr v 1 0 t) :
    Lev v 1 (-(v ({0,1,2} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({1,2} : Finset (Fin 5)))) ∨ Lev v 1 (-(v ({0,1,4} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({1,4} : Finset (Fin 5)))) ∨
    (v ({0,1,2} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({1,2} : Finset (Fin 5))) + (v ({0,1,4} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({1,4} : Finset (Fin 5))) + (v ({0,1} : Finset (Fin 5)) + v ({1,2} : Finset (Fin 5)) + v ({1,3} : Finset (Fin 5)) + v ({1,4} : Finset (Fin 5)) - 1) ≤ t := by
  have h1 := h.couples ({0,1,2} : Finset (Fin 5)) ({0,1,4} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide) (by unfold Couple; decide)
  rw [X_eq 1 0 2 ({0,1,2} : Finset (Fin 5)) ({0,1} : Finset (Fin 5)) ({1,2} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide),
    X_eq 1 0 4 ({0,1,4} : Finset (Fin 5)) ({0,1} : Finset (Fin 5)) ({1,4} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide), tf1] at h1
  exact h1

theorem cp1_2 {t : ℝ} (h : Thr v 1 0 t) :
    Lev v 1 (-(v ({0,1,2} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({1,2} : Finset (Fin 5)))) ∨ Lev v 1 (-(v ({1,3,4} : Finset (Fin 5)) - v ({1,3} : Finset (Fin 5)) - v ({1,4} : Finset (Fin 5)))) ∨
    (v ({0,1,2} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({1,2} : Finset (Fin 5))) + (v ({1,3,4} : Finset (Fin 5)) - v ({1,3} : Finset (Fin 5)) - v ({1,4} : Finset (Fin 5))) + (v ({0,1} : Finset (Fin 5)) + v ({1,2} : Finset (Fin 5)) + v ({1,3} : Finset (Fin 5)) + v ({1,4} : Finset (Fin 5)) - 1) ≤ t := by
  have h1 := h.couples ({0,1,2} : Finset (Fin 5)) ({1,3,4} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide) (by unfold Couple; decide)
  rw [X_eq 1 0 2 ({0,1,2} : Finset (Fin 5)) ({0,1} : Finset (Fin 5)) ({1,2} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide),
    X_eq 1 3 4 ({1,3,4} : Finset (Fin 5)) ({1,3} : Finset (Fin 5)) ({1,4} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide), tf1] at h1
  exact h1

theorem cp1_3 {t : ℝ} (h : Thr v 1 0 t) :
    Lev v 1 (-(v ({0,1,3} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({1,3} : Finset (Fin 5)))) ∨ Lev v 1 (-(v ({0,1,4} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({1,4} : Finset (Fin 5)))) ∨
    (v ({0,1,3} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({1,3} : Finset (Fin 5))) + (v ({0,1,4} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({1,4} : Finset (Fin 5))) + (v ({0,1} : Finset (Fin 5)) + v ({1,2} : Finset (Fin 5)) + v ({1,3} : Finset (Fin 5)) + v ({1,4} : Finset (Fin 5)) - 1) ≤ t := by
  have h1 := h.couples ({0,1,3} : Finset (Fin 5)) ({0,1,4} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide) (by unfold Couple; decide)
  rw [X_eq 1 0 3 ({0,1,3} : Finset (Fin 5)) ({0,1} : Finset (Fin 5)) ({1,3} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide),
    X_eq 1 0 4 ({0,1,4} : Finset (Fin 5)) ({0,1} : Finset (Fin 5)) ({1,4} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide), tf1] at h1
  exact h1

theorem cp1_4 {t : ℝ} (h : Thr v 1 0 t) :
    Lev v 1 (-(v ({0,1,3} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({1,3} : Finset (Fin 5)))) ∨ Lev v 1 (-(v ({1,2,4} : Finset (Fin 5)) - v ({1,2} : Finset (Fin 5)) - v ({1,4} : Finset (Fin 5)))) ∨
    (v ({0,1,3} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({1,3} : Finset (Fin 5))) + (v ({1,2,4} : Finset (Fin 5)) - v ({1,2} : Finset (Fin 5)) - v ({1,4} : Finset (Fin 5))) + (v ({0,1} : Finset (Fin 5)) + v ({1,2} : Finset (Fin 5)) + v ({1,3} : Finset (Fin 5)) + v ({1,4} : Finset (Fin 5)) - 1) ≤ t := by
  have h1 := h.couples ({0,1,3} : Finset (Fin 5)) ({1,2,4} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide) (by unfold Couple; decide)
  rw [X_eq 1 0 3 ({0,1,3} : Finset (Fin 5)) ({0,1} : Finset (Fin 5)) ({1,3} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide),
    X_eq 1 2 4 ({1,2,4} : Finset (Fin 5)) ({1,2} : Finset (Fin 5)) ({1,4} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide), tf1] at h1
  exact h1

theorem cp1_5 {t : ℝ} (h : Thr v 1 0 t) :
    Lev v 1 (-(v ({0,1,4} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({1,4} : Finset (Fin 5)))) ∨ Lev v 1 (-(v ({1,2,3} : Finset (Fin 5)) - v ({1,2} : Finset (Fin 5)) - v ({1,3} : Finset (Fin 5)))) ∨
    (v ({0,1,4} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({1,4} : Finset (Fin 5))) + (v ({1,2,3} : Finset (Fin 5)) - v ({1,2} : Finset (Fin 5)) - v ({1,3} : Finset (Fin 5))) + (v ({0,1} : Finset (Fin 5)) + v ({1,2} : Finset (Fin 5)) + v ({1,3} : Finset (Fin 5)) + v ({1,4} : Finset (Fin 5)) - 1) ≤ t := by
  have h1 := h.couples ({0,1,4} : Finset (Fin 5)) ({1,2,3} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide) (by unfold Couple; decide)
  rw [X_eq 1 0 4 ({0,1,4} : Finset (Fin 5)) ({0,1} : Finset (Fin 5)) ({1,4} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide),
    X_eq 1 2 3 ({1,2,3} : Finset (Fin 5)) ({1,2} : Finset (Fin 5)) ({1,3} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide), tf1] at h1
  exact h1

theorem cp1_6 {t : ℝ} (h : Thr v 1 0 t) :
    Lev v 1 (-(v ({1,2,3} : Finset (Fin 5)) - v ({1,2} : Finset (Fin 5)) - v ({1,3} : Finset (Fin 5)))) ∨ Lev v 1 (-(v ({1,2,4} : Finset (Fin 5)) - v ({1,2} : Finset (Fin 5)) - v ({1,4} : Finset (Fin 5)))) ∨
    (v ({1,2,3} : Finset (Fin 5)) - v ({1,2} : Finset (Fin 5)) - v ({1,3} : Finset (Fin 5))) + (v ({1,2,4} : Finset (Fin 5)) - v ({1,2} : Finset (Fin 5)) - v ({1,4} : Finset (Fin 5))) + (v ({0,1} : Finset (Fin 5)) + v ({1,2} : Finset (Fin 5)) + v ({1,3} : Finset (Fin 5)) + v ({1,4} : Finset (Fin 5)) - 1) ≤ t := by
  have h1 := h.couples ({1,2,3} : Finset (Fin 5)) ({1,2,4} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide) (by unfold Couple; decide)
  rw [X_eq 1 2 3 ({1,2,3} : Finset (Fin 5)) ({1,2} : Finset (Fin 5)) ({1,3} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide),
    X_eq 1 2 4 ({1,2,4} : Finset (Fin 5)) ({1,2} : Finset (Fin 5)) ({1,4} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide), tf1] at h1
  exact h1

theorem cp1_7 {t : ℝ} (h : Thr v 1 0 t) :
    Lev v 1 (-(v ({1,2,3} : Finset (Fin 5)) - v ({1,2} : Finset (Fin 5)) - v ({1,3} : Finset (Fin 5)))) ∨ Lev v 1 (-(v ({1,3,4} : Finset (Fin 5)) - v ({1,3} : Finset (Fin 5)) - v ({1,4} : Finset (Fin 5)))) ∨
    (v ({1,2,3} : Finset (Fin 5)) - v ({1,2} : Finset (Fin 5)) - v ({1,3} : Finset (Fin 5))) + (v ({1,3,4} : Finset (Fin 5)) - v ({1,3} : Finset (Fin 5)) - v ({1,4} : Finset (Fin 5))) + (v ({0,1} : Finset (Fin 5)) + v ({1,2} : Finset (Fin 5)) + v ({1,3} : Finset (Fin 5)) + v ({1,4} : Finset (Fin 5)) - 1) ≤ t := by
  have h1 := h.couples ({1,2,3} : Finset (Fin 5)) ({1,3,4} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide) (by unfold Couple; decide)
  rw [X_eq 1 2 3 ({1,2,3} : Finset (Fin 5)) ({1,2} : Finset (Fin 5)) ({1,3} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide),
    X_eq 1 3 4 ({1,3,4} : Finset (Fin 5)) ({1,3} : Finset (Fin 5)) ({1,4} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide), tf1] at h1
  exact h1

theorem cp1_8 {t : ℝ} (h : Thr v 1 0 t) :
    Lev v 1 (-(v ({1,2,4} : Finset (Fin 5)) - v ({1,2} : Finset (Fin 5)) - v ({1,4} : Finset (Fin 5)))) ∨ Lev v 1 (-(v ({1,3,4} : Finset (Fin 5)) - v ({1,3} : Finset (Fin 5)) - v ({1,4} : Finset (Fin 5)))) ∨
    (v ({1,2,4} : Finset (Fin 5)) - v ({1,2} : Finset (Fin 5)) - v ({1,4} : Finset (Fin 5))) + (v ({1,3,4} : Finset (Fin 5)) - v ({1,3} : Finset (Fin 5)) - v ({1,4} : Finset (Fin 5))) + (v ({0,1} : Finset (Fin 5)) + v ({1,2} : Finset (Fin 5)) + v ({1,3} : Finset (Fin 5)) + v ({1,4} : Finset (Fin 5)) - 1) ≤ t := by
  have h1 := h.couples ({1,2,4} : Finset (Fin 5)) ({1,3,4} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide) (by unfold Couple; decide)
  rw [X_eq 1 2 4 ({1,2,4} : Finset (Fin 5)) ({1,2} : Finset (Fin 5)) ({1,4} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide),
    X_eq 1 3 4 ({1,3,4} : Finset (Fin 5)) ({1,3} : Finset (Fin 5)) ({1,4} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide), tf1] at h1
  exact h1

theorem rP0 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({2,3,4} : Finset (Fin 5)) + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.three ({2,3,4} : Finset (Fin 5)) (by decide)).2]

theorem rP1 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2,3,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) ≤ 0 := by
  linarith only [(arm0 h.t0.arm).1]

theorem rP2 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2,3,4} : Finset (Fin 5)) + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(arm1 h.t1.arm).1]

theorem rP3 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 ≤ 0 := by
  linarith only [h.sum.ge]

theorem rP4 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({3,4} : Finset (Fin 5)) + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({3,4} : Finset (Fin 5)) (by decide)).2]

theorem rP5 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,3,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,2} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,3,4} : Finset (Fin 5)) (by decide)).2,
    (lev0 h.t0.lev).2.1]

theorem rP6 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({1,3,4} : Finset (Fin 5)) + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,2} : Finset (Fin 5)) (by decide)).1,
    (H.three ({1,3,4} : Finset (Fin 5)) (by decide)).2,
    (lev1 h.t1.lev).2.1]

theorem rP7 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,3,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.four ({0,1,3,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rP8 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2} : Finset (Fin 5)) + (1 : ℝ) * v ({3,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,2} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,3} : Finset (Fin 5)) (by decide)).1,
    (H.two ({0,4} : Finset (Fin 5)) (by decide)).1,
    (H.two ({3,4} : Finset (Fin 5)) (by decide)).2,
    (lev0 h.t0.lev).1]

theorem rP9 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,3,4} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-1 : ℝ) ≤ 0 := by
  linarith only [(lev0 h.t0.lev).2.1]

theorem rP10 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2} : Finset (Fin 5)) + (1 : ℝ) * v ({1,3,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,2} : Finset (Fin 5)) (by decide)).2,
    (H.three ({1,3,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rP11 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,3,4} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [h.sum.ge,
    (arm0 h.t0.arm).2.1]

theorem rP12 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({3,4} : Finset (Fin 5)) + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,2} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,3} : Finset (Fin 5)) (by decide)).1,
    (H.two ({1,4} : Finset (Fin 5)) (by decide)).1,
    (H.two ({3,4} : Finset (Fin 5)) (by decide)).2,
    (lev1 h.t1.lev).1]

theorem rP13 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,3,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({1,2} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,3,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rP14 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({1,3,4} : Finset (Fin 5)) + (-2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(lev1 h.t1.lev).2.1]

theorem rP15 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,3,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [h.sum.ge,
    (arm1 h.t1.arm).2.1]

theorem rP16 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({3,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({3,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,1,2} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rP17 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,3,4} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  rcases cp0_2 h.t0 with g0_2a | g0_2b | g0_2c
  ·
    linarith only [h.sum.ge,
      (lev0 h.t0.lev).2.1,
      (lev0 g0_2a).2.1]
  ·
    linarith only [h.sum.ge,
      (lev0 h.t0.lev).2.2.2.2.2.2,
      (lev0 g0_2b).2.2.2.2.2.2]
  ·
    linarith only [h.sum.ge,
      g0_2c]

theorem rP18 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({1,3,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  rcases cp1_2 h.t1 with g1_2a | g1_2b | g1_2c
  ·
    linarith only [h.sum.ge,
      (lev1 h.t1.lev).2.1,
      (lev1 g1_2a).2.1]
  ·
    linarith only [h.sum.ge,
      (lev1 h.t1.lev).2.2.2.2.2.2,
      (lev1 g1_2b).2.2.2.2.2.2]
  ·
    linarith only [h.sum.ge,
      g1_2c]

theorem rP19 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,3,4} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,1,2} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,3,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rP20 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({2,4} : Finset (Fin 5)) + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({2,4} : Finset (Fin 5)) (by decide)).2]

theorem rP21 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,3} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,2,4} : Finset (Fin 5)) (by decide)).2,
    (lev0 h.t0.lev).2.2.1]

theorem rP22 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2,4} : Finset (Fin 5)) + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,3} : Finset (Fin 5)) (by decide)).1,
    (H.three ({1,2,4} : Finset (Fin 5)) (by decide)).2,
    (lev1 h.t1.lev).2.2.1]

theorem rP23 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.four ({0,1,2,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rP24 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,3} : Finset (Fin 5)) + (1 : ℝ) * v ({2,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,2} : Finset (Fin 5)) (by decide)).1,
    (H.two ({0,3} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,4} : Finset (Fin 5)) (by decide)).1,
    (H.two ({2,4} : Finset (Fin 5)) (by decide)).2,
    (lev0 h.t0.lev).1]

theorem rP25 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2,4} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-1 : ℝ) ≤ 0 := by
  linarith only [(lev0 h.t0.lev).2.2.1]

theorem rP26 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,3} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,3} : Finset (Fin 5)) (by decide)).2,
    (H.three ({1,2,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rP27 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2,4} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [h.sum.ge,
    (arm0 h.t0.arm).2.2.1]

theorem rP28 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({1,3} : Finset (Fin 5)) + (1 : ℝ) * v ({2,4} : Finset (Fin 5)) + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,2} : Finset (Fin 5)) (by decide)).1,
    (H.two ({1,3} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,4} : Finset (Fin 5)) (by decide)).1,
    (H.two ({2,4} : Finset (Fin 5)) (by decide)).2,
    (lev1 h.t1.lev).1]

theorem rP29 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({1,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({1,3} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,2,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rP30 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({1,3} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2,4} : Finset (Fin 5)) + (-2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(lev1 h.t1.lev).2.2.1]

theorem rP31 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({1,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [h.sum.ge,
    (arm1 h.t1.arm).2.2.1]

theorem rP32 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({2,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,3} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({2,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,1,3} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rP33 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2,4} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  rcases cp0_4 h.t0 with g0_4a | g0_4b | g0_4c
  ·
    linarith only [h.sum.ge,
      (lev0 h.t0.lev).2.2.1,
      (lev0 g0_4a).2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev0 h.t0.lev).2.2.2.2.2.1,
      (lev0 g0_4b).2.2.2.2.2.1]
  ·
    linarith only [h.sum.ge,
      g0_4c]

theorem rP34 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,3} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  rcases cp1_4 h.t1 with g1_4a | g1_4b | g1_4c
  ·
    linarith only [h.sum.ge,
      (lev1 h.t1.lev).2.2.1,
      (lev1 g1_4a).2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev1 h.t1.lev).2.2.2.2.2.1,
      (lev1 g1_4b).2.2.2.2.2.1]
  ·
    linarith only [h.sum.ge,
      g1_4c]

theorem rP35 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2,4} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,1,3} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,2,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rP36 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({2,3} : Finset (Fin 5)) + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({2,3} : Finset (Fin 5)) (by decide)).2]

theorem rP37 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2,3} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,4} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,2,3} : Finset (Fin 5)) (by decide)).2,
    (lev0 h.t0.lev).2.2.2.1]

theorem rP38 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2,3} : Finset (Fin 5)) + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,4} : Finset (Fin 5)) (by decide)).1,
    (H.three ({1,2,3} : Finset (Fin 5)) (by decide)).2,
    (lev1 h.t1.lev).2.2.2.1]

theorem rP39 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2,3} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.four ({0,1,2,3} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rP40 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,4} : Finset (Fin 5)) + (1 : ℝ) * v ({2,3} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,2} : Finset (Fin 5)) (by decide)).1,
    (H.two ({0,3} : Finset (Fin 5)) (by decide)).1,
    (H.two ({0,4} : Finset (Fin 5)) (by decide)).2,
    (H.two ({2,3} : Finset (Fin 5)) (by decide)).2,
    (lev0 h.t0.lev).1]

theorem rP41 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2,3} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-1 : ℝ) ≤ 0 := by
  linarith only [(lev0 h.t0.lev).2.2.2.1]

theorem rP42 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,4} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2,3} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({1,2,3} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rP43 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2,3} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [h.sum.ge,
    (arm0 h.t0.arm).2.2.2]

theorem rP44 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({1,4} : Finset (Fin 5)) + (1 : ℝ) * v ({2,3} : Finset (Fin 5)) + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,2} : Finset (Fin 5)) (by decide)).1,
    (H.two ({1,3} : Finset (Fin 5)) (by decide)).1,
    (H.two ({1,4} : Finset (Fin 5)) (by decide)).2,
    (H.two ({2,3} : Finset (Fin 5)) (by decide)).2,
    (lev1 h.t1.lev).1]

theorem rP45 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({1,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2,3} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({1,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,2,3} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rP46 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({1,4} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2,3} : Finset (Fin 5)) + (-2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(lev1 h.t1.lev).2.2.2.1]

theorem rP47 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({1,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2,3} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [h.sum.ge,
    (arm1 h.t1.arm).2.2.2]

theorem rP48 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({2,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({2,3} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,1,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rP49 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2,3} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  rcases cp0_5 h.t0 with g0_5a | g0_5b | g0_5c
  ·
    linarith only [h.sum.ge,
      (lev0 h.t0.lev).2.2.2.1,
      (lev0 g0_5a).2.2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev0 h.t0.lev).2.2.2.2.1,
      (lev0 g0_5b).2.2.2.2.1]
  ·
    linarith only [h.sum.ge,
      g0_5c]

theorem rP50 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,4} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2,3} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  rcases cp1_5 h.t1 with g1_5a | g1_5b | g1_5c
  ·
    linarith only [h.sum.ge,
      (lev1 h.t1.lev).2.2.2.1,
      (lev1 g1_5a).2.2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev1 h.t1.lev).2.2.2.2.1,
      (lev1 g1_5b).2.2.2.2.1]
  ·
    linarith only [h.sum.ge,
      g1_5c]

theorem rP51 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2,3} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,1,4} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,2,3} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rP52 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2]

theorem rP53 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,2} : Finset (Fin 5)) (by decide)).1,
    (H.two ({0,3} : Finset (Fin 5)) (by decide)).1,
    (H.two ({0,4} : Finset (Fin 5)) (by decide)).2,
    (lev0 h.t0.lev).1]

theorem rP54 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({1,4} : Finset (Fin 5)) + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,2} : Finset (Fin 5)) (by decide)).1,
    (H.two ({1,3} : Finset (Fin 5)) (by decide)).1,
    (H.two ({1,4} : Finset (Fin 5)) (by decide)).2,
    (lev1 h.t1.lev).1]

theorem rP55 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.three ({0,1,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rP56 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,3} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,2} : Finset (Fin 5)) (by decide)).1,
    (H.two ({0,3} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,4} : Finset (Fin 5)) (by decide)).1,
    (lev0 h.t0.lev).1]

theorem rP57 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,4} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,2} : Finset (Fin 5)) (by decide)).1,
    (H.two ({0,3} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,4} : Finset (Fin 5)) (by decide)).2,
    (lev0 h.t0.lev).1]

theorem rP58 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,3} : Finset (Fin 5)) + (1 : ℝ) * v ({1,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,3} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rP59 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,4} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,2} : Finset (Fin 5)) (by decide)).1,
    (H.two ({0,3} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,1,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev0 h.t0.lev).2.2.2.2.1]

theorem rP60 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({1,3} : Finset (Fin 5)) + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,2} : Finset (Fin 5)) (by decide)).1,
    (H.two ({1,3} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,4} : Finset (Fin 5)) (by decide)).1,
    (lev1 h.t1.lev).1]

theorem rP61 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,4} : Finset (Fin 5)) + (1 : ℝ) * v ({1,3} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,4} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,3} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rP62 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({1,3} : Finset (Fin 5)) + (1 : ℝ) * v ({1,4} : Finset (Fin 5)) + (-2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,2} : Finset (Fin 5)) (by decide)).1,
    (H.two ({1,3} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,4} : Finset (Fin 5)) (by decide)).2,
    (lev1 h.t1.lev).1]

theorem rP63 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({1,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({1,2} : Finset (Fin 5)) (by decide)).1,
    (H.two ({1,3} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,1,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev1 h.t1.lev).2.2.2.2.1]

theorem rP64 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,3} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.three ({0,1,3} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rP65 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,3} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,2} : Finset (Fin 5)) (by decide)).1,
    (H.two ({0,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,1,3} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev0 h.t0.lev).2.2.2.2.2.1]

theorem rP66 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({1,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,3} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({1,2} : Finset (Fin 5)) (by decide)).1,
    (H.two ({1,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,1,3} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev1 h.t1.lev).2.2.2.2.2.1]

theorem rP67 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,4} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,1,3} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,1,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rP68 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,2} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,3} : Finset (Fin 5)) (by decide)).1,
    (H.two ({0,4} : Finset (Fin 5)) (by decide)).1,
    (lev0 h.t0.lev).1]

theorem rP69 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,4} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,2} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,3} : Finset (Fin 5)) (by decide)).1,
    (H.two ({0,4} : Finset (Fin 5)) (by decide)).2,
    (lev0 h.t0.lev).1]

theorem rP70 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2} : Finset (Fin 5)) + (1 : ℝ) * v ({1,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,2} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rP71 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,4} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,2} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,3} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,1,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev0 h.t0.lev).2.2.2.2.1]

theorem rP72 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,3} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,2} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,3} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,4} : Finset (Fin 5)) (by decide)).1,
    (lev0 h.t0.lev).1]

theorem rP73 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,4} : Finset (Fin 5)) + (-3 : ℝ) * y 0 + (-1 : ℝ) ≤ 0 := by
  linarith only [(lev0 h.t0.lev).1]

theorem rP74 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,3} : Finset (Fin 5)) + (1 : ℝ) * v ({1,4} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).1,
    (H.two ({0,2} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,3} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,4} : Finset (Fin 5)) (by decide)).1,
    (H.two ({1,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev0 h.t0.lev).1]

theorem rP75 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,4} : Finset (Fin 5)) + (-3 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [h.sum.ge,
    (lev0 h.t0.lev).2.2.2.2.1]

theorem rP76 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2} : Finset (Fin 5)) + (1 : ℝ) * v ({1,3} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,2} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,3} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rP77 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,4} : Finset (Fin 5)) + (1 : ℝ) * v ({1,3} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).1,
    (H.two ({0,2} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,3} : Finset (Fin 5)) (by decide)).1,
    (H.two ({0,4} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,3} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev0 h.t0.lev).1]

theorem rP78 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2} : Finset (Fin 5)) + (1 : ℝ) * v ({1,3} : Finset (Fin 5)) + (1 : ℝ) * v ({1,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).1,
    (H.two ({0,2} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,2} : Finset (Fin 5)) (by decide)).1,
    (H.two ({1,3} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev1 h.t1.lev).1]

theorem rP79 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2} : Finset (Fin 5)) + (1 : ℝ) * v ({1,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,4} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).1,
    (H.two ({0,2} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,3} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,1,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rP80 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,3} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,2} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,4} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,1,3} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev0 h.t0.lev).2.2.2.2.2.1]

theorem rP81 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,3} : Finset (Fin 5)) + (-3 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [h.sum.ge,
    (lev0 h.t0.lev).2.2.2.2.2.1]

theorem rP82 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2} : Finset (Fin 5)) + (1 : ℝ) * v ({1,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,3} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).1,
    (H.two ({0,2} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,1,3} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rP83 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,4} : Finset (Fin 5)) + (-3 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  rcases cp0_3 h.t0 with g0_3a | g0_3b | g0_3c
  ·
    linarith only [h.sum.ge,
      (lev0 h.t0.lev).2.2.2.2.1,
      (lev0 g0_3a).2.2.2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev0 h.t0.lev).2.2.2.2.2.1,
      (lev0 g0_3b).2.2.2.2.2.1]
  ·
    linarith only [h.sum.ge,
      g0_3c]

theorem rP84 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2} : Finset (Fin 5)) + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,2} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,3} : Finset (Fin 5)) (by decide)).1,
    (H.two ({1,4} : Finset (Fin 5)) (by decide)).1,
    (lev1 h.t1.lev).1]

theorem rP85 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,4} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,4} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,2} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rP86 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({1,4} : Finset (Fin 5)) + (-2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,2} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,3} : Finset (Fin 5)) (by decide)).1,
    (H.two ({1,4} : Finset (Fin 5)) (by decide)).2,
    (lev1 h.t1.lev).1]

theorem rP87 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({1,2} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,3} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,1,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev1 h.t1.lev).2.2.2.2.1]

theorem rP88 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,3} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,3} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,2} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rP89 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,4} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).1,
    (H.two ({0,2} : Finset (Fin 5)) (by decide)).1,
    (H.two ({0,3} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,4} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,2} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev0 h.t0.lev).1]

theorem rP90 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,3} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({1,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).1,
    (H.two ({0,3} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,2} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,3} : Finset (Fin 5)) (by decide)).1,
    (H.two ({1,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev1 h.t1.lev).1]

theorem rP91 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,3} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,4} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).1,
    (H.two ({0,3} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,2} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,1,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rP92 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({1,3} : Finset (Fin 5)) + (-2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,2} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,3} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,4} : Finset (Fin 5)) (by decide)).1,
    (lev1 h.t1.lev).1]

theorem rP93 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,4} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({1,3} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).1,
    (H.two ({0,4} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,2} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,3} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,4} : Finset (Fin 5)) (by decide)).1,
    h.sum.ge,
    (lev1 h.t1.lev).1]

theorem rP94 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({1,3} : Finset (Fin 5)) + (1 : ℝ) * v ({1,4} : Finset (Fin 5)) + (-3 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(lev1 h.t1.lev).1]

theorem rP95 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({1,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-3 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [h.sum.ge,
    (lev1 h.t1.lev).2.2.2.2.1]

theorem rP96 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,3} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({1,2} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,4} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,1,3} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev1 h.t1.lev).2.2.2.2.2.1]

theorem rP97 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,4} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,3} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).1,
    (H.two ({0,4} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,2} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,1,3} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rP98 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({1,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,3} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-3 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [h.sum.ge,
    (lev1 h.t1.lev).2.2.2.2.2.1]

theorem rP99 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,4} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-3 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  rcases cp1_3 h.t1 with g1_3a | g1_3b | g1_3c
  ·
    linarith only [h.sum.ge,
      (lev1 h.t1.lev).2.2.2.2.1,
      (lev1 g1_3a).2.2.2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev1 h.t1.lev).2.2.2.2.2.1,
      (lev1 g1_3b).2.2.2.2.2.1]
  ·
    linarith only [h.sum.ge,
      g1_3c]

theorem rP100 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.three ({0,1,2} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rP101 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,3} : Finset (Fin 5)) (by decide)).1,
    (H.two ({0,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,1,2} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev0 h.t0.lev).2.2.2.2.2.2]

theorem rP102 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({1,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({1,3} : Finset (Fin 5)) (by decide)).1,
    (H.two ({1,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,1,2} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev1 h.t1.lev).2.2.2.2.2.2]

theorem rP103 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,4} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,1,2} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,1,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rP104 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,3} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,4} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,1,2} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev0 h.t0.lev).2.2.2.2.2.2]

theorem rP105 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (-3 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [h.sum.ge,
    (lev0 h.t0.lev).2.2.2.2.2.2]

theorem rP106 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,3} : Finset (Fin 5)) + (1 : ℝ) * v ({1,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).1,
    (H.two ({0,3} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,1,2} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rP107 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,4} : Finset (Fin 5)) + (-3 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  rcases cp0_1 h.t0 with g0_1a | g0_1b | g0_1c
  ·
    linarith only [h.sum.ge,
      (lev0 h.t0.lev).2.2.2.2.1,
      (lev0 g0_1a).2.2.2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev0 h.t0.lev).2.2.2.2.2.2,
      (lev0 g0_1b).2.2.2.2.2.2]
  ·
    linarith only [h.sum.ge,
      g0_1c]

theorem rP108 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({1,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({1,3} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,4} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,1,2} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev1 h.t1.lev).2.2.2.2.2.2]

theorem rP109 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,4} : Finset (Fin 5)) + (1 : ℝ) * v ({1,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).1,
    (H.two ({0,4} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,3} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,1,2} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rP110 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({1,3} : Finset (Fin 5)) + (1 : ℝ) * v ({1,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-3 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [h.sum.ge,
    (lev1 h.t1.lev).2.2.2.2.2.2]

theorem rP111 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({1,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,4} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-3 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  rcases cp1_1 h.t1 with g1_1a | g1_1b | g1_1c
  ·
    linarith only [h.sum.ge,
      (lev1 h.t1.lev).2.2.2.2.1,
      (lev1 g1_1a).2.2.2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev1 h.t1.lev).2.2.2.2.2.2,
      (lev1 g1_1b).2.2.2.2.2.2]
  ·
    linarith only [h.sum.ge,
      g1_1c]

theorem rP112 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,3} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,1,2} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,1,3} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rP113 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,3} : Finset (Fin 5)) + (-3 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  rcases cp0_0 h.t0 with g0_0a | g0_0b | g0_0c
  ·
    linarith only [h.sum.ge,
      (lev0 h.t0.lev).2.2.2.2.2.1,
      (lev0 g0_0a).2.2.2.2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev0 h.t0.lev).2.2.2.2.2.2,
      (lev0 g0_0b).2.2.2.2.2.2]
  ·
    linarith only [h.sum.ge,
      g0_0c]

theorem rP114 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({1,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,3} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-3 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  rcases cp1_0 h.t1 with g1_0a | g1_0b | g1_0c
  ·
    linarith only [h.sum.ge,
      (lev1 h.t1.lev).2.2.2.2.2.1,
      (lev1 g1_0a).2.2.2.2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev1 h.t1.lev).2.2.2.2.2.2,
      (lev1 g1_0b).2.2.2.2.2.2]
  ·
    linarith only [h.sum.ge,
      g1_0c]

theorem rP115 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,4} : Finset (Fin 5)) + (-3 : ℝ) * y 0 + (-3 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [h.sum.ge,
    (pn01 ▸ h.P)]

theorem rP116 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({3,4} : Finset (Fin 5)) + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({2,3} : Finset (Fin 5)) (by decide)).2,
    (H.two ({2,4} : Finset (Fin 5)) (by decide)).2,
    (H.two ({3,4} : Finset (Fin 5)) (by decide)).2]

theorem rP117 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,3,4} : Finset (Fin 5)) + (-1/2 : ℝ) * y 0 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,2} : Finset (Fin 5)) (by decide)).1,
    (H.two ({2,3} : Finset (Fin 5)) (by decide)).2,
    (H.two ({2,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,3,4} : Finset (Fin 5)) (by decide)).2,
    (lev0 h.t0.lev).2.1]

theorem rP118 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,3,4} : Finset (Fin 5)) + (-1/2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,2} : Finset (Fin 5)) (by decide)).1,
    (H.two ({2,3} : Finset (Fin 5)) (by decide)).2,
    (H.two ({2,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({1,3,4} : Finset (Fin 5)) (by decide)).2,
    (lev1 h.t1.lev).2.1]

theorem rP119 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,3,4} : Finset (Fin 5)) + (-1/2 : ℝ) * y 0 + (-1/2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({2,3} : Finset (Fin 5)) (by decide)).2,
    (H.two ({2,4} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,3,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rP120 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({3,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,2,4} : Finset (Fin 5)) + (-1/2 : ℝ) * y 0 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,3} : Finset (Fin 5)) (by decide)).1,
    (H.two ({2,3} : Finset (Fin 5)) (by decide)).2,
    (H.two ({3,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,2,4} : Finset (Fin 5)) (by decide)).2,
    (lev0 h.t0.lev).2.2.1]

theorem rP121 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,3,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,2} : Finset (Fin 5)) (by decide)).1,
    (H.two ({2,3} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,2,4} : Finset (Fin 5)) (by decide)).2,
    (lev0 h.t0.lev).2.1]

theorem rP122 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,3,4} : Finset (Fin 5)) + (-1/2 : ℝ) * y 0 + (-1/2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({2,3} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,2,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({1,3,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rP123 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,3,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1/2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,3} : Finset (Fin 5)) (by decide)).1,
    (H.two ({2,3} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,2,4} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,3,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev0 h.t0.lev).2.2.1]

theorem rP124 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({3,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,2,4} : Finset (Fin 5)) + (-1/2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,3} : Finset (Fin 5)) (by decide)).1,
    (H.two ({2,3} : Finset (Fin 5)) (by decide)).2,
    (H.two ({3,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({1,2,4} : Finset (Fin 5)) (by decide)).2,
    (lev1 h.t1.lev).2.2.1]

theorem rP125 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,3,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,2,4} : Finset (Fin 5)) + (-1/2 : ℝ) * y 0 + (-1/2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({2,3} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,3,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({1,2,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rP126 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,3,4} : Finset (Fin 5)) + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,2} : Finset (Fin 5)) (by decide)).1,
    (H.two ({2,3} : Finset (Fin 5)) (by decide)).2,
    (H.three ({1,2,4} : Finset (Fin 5)) (by decide)).2,
    (lev1 h.t1.lev).2.1]

theorem rP127 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,3,4} : Finset (Fin 5)) + (-1/2 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,3} : Finset (Fin 5)) (by decide)).1,
    (H.two ({2,3} : Finset (Fin 5)) (by decide)).2,
    (H.three ({1,2,4} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,3,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev1 h.t1.lev).2.2.1]

theorem rP128 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({3,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,2,4} : Finset (Fin 5)) + (-1/2 : ℝ) * y 0 + (-1/2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({2,3} : Finset (Fin 5)) (by decide)).2,
    (H.two ({3,4} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,2,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rP129 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,3,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,2,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1/2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,2} : Finset (Fin 5)) (by decide)).1,
    (H.two ({2,3} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,3,4} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,2,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev0 h.t0.lev).2.1]

theorem rP130 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,3,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,2,4} : Finset (Fin 5)) + (-1/2 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,2} : Finset (Fin 5)) (by decide)).1,
    (H.two ({2,3} : Finset (Fin 5)) (by decide)).2,
    (H.three ({1,3,4} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,2,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev1 h.t1.lev).2.1]

theorem rP131 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,3,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({2,3} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,2,4} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,3,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rP132 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({3,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,2,3} : Finset (Fin 5)) + (-1/2 : ℝ) * y 0 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,4} : Finset (Fin 5)) (by decide)).1,
    (H.two ({2,4} : Finset (Fin 5)) (by decide)).2,
    (H.two ({3,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,2,3} : Finset (Fin 5)) (by decide)).2,
    (lev0 h.t0.lev).2.2.2.1]

theorem rP133 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,3,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,2} : Finset (Fin 5)) (by decide)).1,
    (H.two ({2,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,2,3} : Finset (Fin 5)) (by decide)).2,
    (lev0 h.t0.lev).2.1]

theorem rP134 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,3,4} : Finset (Fin 5)) + (-1/2 : ℝ) * y 0 + (-1/2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({2,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,2,3} : Finset (Fin 5)) (by decide)).2,
    (H.three ({1,3,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rP135 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,3,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1/2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,4} : Finset (Fin 5)) (by decide)).1,
    (H.two ({2,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,2,3} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,3,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev0 h.t0.lev).2.2.2.1]

theorem rP136 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({3,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,2,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,3} : Finset (Fin 5)) (by decide)).1,
    (H.two ({3,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,2,3} : Finset (Fin 5)) (by decide)).2,
    (lev0 h.t0.lev).2.2.1]

theorem rP137 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,3,4} : Finset (Fin 5)) + (-3/2 : ℝ) * y 0 + (-1 : ℝ) ≤ 0 := by
  linarith only [h.t0.row]

theorem rP138 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,3,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1/2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,3} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,2,3} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,2,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({1,3,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev0 h.t0.lev).2.2.1]

theorem rP139 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,3,4} : Finset (Fin 5)) + (-3/2 : ℝ) * y 0 + (-1/2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,3} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,2,3} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,3,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev0 h.t0.lev).2.2.1]

theorem rP140 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({3,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,2,4} : Finset (Fin 5)) + (-1/2 : ℝ) * y 0 + (-1/2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({3,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,2,3} : Finset (Fin 5)) (by decide)).2,
    (H.three ({1,2,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rP141 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,3,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,2,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1/2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,2} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,2,3} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,3,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({1,2,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev0 h.t0.lev).2.1]

theorem rP142 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,3,4} : Finset (Fin 5)) + (-1/2 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,2} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,2,3} : Finset (Fin 5)) (by decide)).2,
    (H.three ({1,2,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({1,3,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev1 h.t1.lev).2.1]

theorem rP143 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,3,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.three ({0,2,3} : Finset (Fin 5)) (by decide)).2,
    (H.three ({1,2,4} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,3,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rP144 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({3,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,2,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1/2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,4} : Finset (Fin 5)) (by decide)).1,
    (H.two ({3,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,2,3} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,2,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev0 h.t0.lev).2.2.2.1]

theorem rP145 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,3,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,2,4} : Finset (Fin 5)) + (-3/2 : ℝ) * y 0 + (-1/2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,2} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,2,3} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,2,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev0 h.t0.lev).2.1]

theorem rP146 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,3,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,2,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.three ({0,2,3} : Finset (Fin 5)) (by decide)).2,
    (H.three ({1,3,4} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,2,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rP147 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,3,4} : Finset (Fin 5)) + (-3/2 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).1,
    (H.two ({0,4} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,2,3} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,2,4} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,3,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev0 h.t0.lev).2.2.2.1]

theorem rP148 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({3,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,2,3} : Finset (Fin 5)) + (-1/2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,4} : Finset (Fin 5)) (by decide)).1,
    (H.two ({2,4} : Finset (Fin 5)) (by decide)).2,
    (H.two ({3,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({1,2,3} : Finset (Fin 5)) (by decide)).2,
    (lev1 h.t1.lev).2.2.2.1]

theorem rP149 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,3,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,2,3} : Finset (Fin 5)) + (-1/2 : ℝ) * y 0 + (-1/2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({2,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,3,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({1,2,3} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rP150 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,3,4} : Finset (Fin 5)) + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,2} : Finset (Fin 5)) (by decide)).1,
    (H.two ({2,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({1,2,3} : Finset (Fin 5)) (by decide)).2,
    (lev1 h.t1.lev).2.1]

theorem rP151 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,3,4} : Finset (Fin 5)) + (-1/2 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,4} : Finset (Fin 5)) (by decide)).1,
    (H.two ({2,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({1,2,3} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,3,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev1 h.t1.lev).2.2.2.1]

theorem rP152 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({3,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,2,3} : Finset (Fin 5)) + (-1/2 : ℝ) * y 0 + (-1/2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({3,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,2,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({1,2,3} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rP153 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,3,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,2,3} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1/2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,2} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,2,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,3,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({1,2,3} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev0 h.t0.lev).2.1]

theorem rP154 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,3,4} : Finset (Fin 5)) + (-1/2 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,2} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,2,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({1,2,3} : Finset (Fin 5)) (by decide)).2,
    (H.three ({1,3,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev1 h.t1.lev).2.1]

theorem rP155 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,3,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.three ({0,2,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({1,2,3} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,3,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rP156 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({3,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,2,4} : Finset (Fin 5)) + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,3} : Finset (Fin 5)) (by decide)).1,
    (H.two ({3,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({1,2,3} : Finset (Fin 5)) (by decide)).2,
    (lev1 h.t1.lev).2.2.1]

theorem rP157 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,3,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,2,4} : Finset (Fin 5)) + (-1/2 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,3} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,3,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({1,2,3} : Finset (Fin 5)) (by decide)).2,
    (H.three ({1,2,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev1 h.t1.lev).2.2.1]

theorem rP158 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,3,4} : Finset (Fin 5)) + (-3/2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  rcases cp1_6 h.t1 with g1_6a | g1_6b | g1_6c
  ·
    linarith only [(lev1 h.t1.lev).2.1,
      (lev1 h.t1.lev).2.2.1,
      (lev1 g1_6a).2.1]
  ·
    linarith only [(lev1 h.t1.lev).2.1,
      (lev1 h.t1.lev).2.2.2.1,
      (lev1 g1_6b).2.1]
  ·
    linarith only [(lev1 h.t1.lev).2.1,
      g1_6c]

theorem rP159 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,3,4} : Finset (Fin 5)) + (-1/2 : ℝ) * y 0 + (-3/2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({1,3} : Finset (Fin 5)) (by decide)).1,
    (H.three ({1,2,3} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,3,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev1 h.t1.lev).2.2.1]

theorem rP160 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({3,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,2,4} : Finset (Fin 5)) + (-1/2 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,4} : Finset (Fin 5)) (by decide)).1,
    (H.two ({3,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({1,2,3} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,2,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev1 h.t1.lev).2.2.2.1]

theorem rP161 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,3,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,2,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.three ({0,3,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({1,2,3} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,2,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rP162 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,3,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,2,4} : Finset (Fin 5)) + (-1/2 : ℝ) * y 0 + (-3/2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({1,2} : Finset (Fin 5)) (by decide)).1,
    (H.three ({1,2,3} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,2,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev1 h.t1.lev).2.1]

theorem rP163 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,3,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-3/2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).1,
    (H.two ({1,4} : Finset (Fin 5)) (by decide)).1,
    (H.three ({1,2,3} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,2,4} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,3,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev1 h.t1.lev).2.2.2.1]

theorem rP164 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({3,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,2,3} : Finset (Fin 5)) + (-1/2 : ℝ) * y 0 + (-1/2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({2,4} : Finset (Fin 5)) (by decide)).2,
    (H.two ({3,4} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,2,3} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rP165 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,3,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,2,3} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1/2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,2} : Finset (Fin 5)) (by decide)).1,
    (H.two ({2,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,3,4} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,2,3} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev0 h.t0.lev).2.1]

theorem rP166 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,3,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,2,3} : Finset (Fin 5)) + (-1/2 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,2} : Finset (Fin 5)) (by decide)).1,
    (H.two ({2,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({1,3,4} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,2,3} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev1 h.t1.lev).2.1]

theorem rP167 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,3,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({2,4} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,2,3} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,3,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rP168 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({3,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,2,3} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1/2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,3} : Finset (Fin 5)) (by decide)).1,
    (H.two ({3,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,2,4} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,2,3} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev0 h.t0.lev).2.2.1]

theorem rP169 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,3,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,2,3} : Finset (Fin 5)) + (-3/2 : ℝ) * y 0 + (-1/2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,2} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,2,4} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,2,3} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev0 h.t0.lev).2.1]

theorem rP170 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,3,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,2,3} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.three ({0,2,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({1,3,4} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,2,3} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rP171 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,3,4} : Finset (Fin 5)) + (-3/2 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).1,
    (H.two ({0,3} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,2,4} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,2,3} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,3,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev0 h.t0.lev).2.2.1]

theorem rP172 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({3,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,2,3} : Finset (Fin 5)) + (-1/2 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,3} : Finset (Fin 5)) (by decide)).1,
    (H.two ({3,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({1,2,4} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,2,3} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev1 h.t1.lev).2.2.1]

theorem rP173 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,3,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,2,3} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.three ({0,3,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({1,2,4} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,2,3} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rP174 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,3,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,2,3} : Finset (Fin 5)) + (-1/2 : ℝ) * y 0 + (-3/2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({1,2} : Finset (Fin 5)) (by decide)).1,
    (H.three ({1,2,4} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,2,3} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev1 h.t1.lev).2.1]

theorem rP175 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,3,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-3/2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).1,
    (H.two ({1,3} : Finset (Fin 5)) (by decide)).1,
    (H.three ({1,2,4} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,2,3} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,3,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev1 h.t1.lev).2.2.1]

theorem rP176 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({3,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,2,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({3,4} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,2,3} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,2,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rP177 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,3,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,2,4} : Finset (Fin 5)) + (-3/2 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).1,
    (H.two ({0,2} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,3,4} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,2,3} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,2,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev0 h.t0.lev).2.1]

theorem rP178 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,3,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,2,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-3/2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).1,
    (H.two ({1,2} : Finset (Fin 5)) (by decide)).1,
    (H.three ({1,3,4} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,2,3} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,2,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev1 h.t1.lev).2.1]

theorem rP179 (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,3,4} : Finset (Fin 5)) + (-3/2 : ℝ) * y 0 + (-3/2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).1,
    (H.four ({0,1,2,3} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,2,4} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,3,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem lemmaP_core (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    ∃ x2 x3 x4 : ℝ,
      0 ≤ x2 ∧
      v ({0,2} : Finset (Fin 5)) - y 0 ≤ x2 ∧
      v ({1,2} : Finset (Fin 5)) - y 1 ≤ x2 ∧
      v ({0,1,2} : Finset (Fin 5)) - y 0 - y 1 ≤ x2 ∧
      0 ≤ x3 ∧
      v ({0,3} : Finset (Fin 5)) - y 0 ≤ x3 ∧
      v ({1,3} : Finset (Fin 5)) - y 1 ≤ x3 ∧
      v ({0,1,3} : Finset (Fin 5)) - y 0 - y 1 ≤ x3 ∧
      0 ≤ x4 ∧
      v ({0,4} : Finset (Fin 5)) - y 0 ≤ x4 ∧
      v ({1,4} : Finset (Fin 5)) - y 1 ≤ x4 ∧
      v ({0,1,4} : Finset (Fin 5)) - y 0 - y 1 ≤ x4 ∧
      v ({2,3} : Finset (Fin 5)) ≤ x2 + x3 ∧
      v ({0,2,3} : Finset (Fin 5)) - y 0 ≤ x2 + x3 ∧
      v ({1,2,3} : Finset (Fin 5)) - y 1 ≤ x2 + x3 ∧
      v ({0,1,2,3} : Finset (Fin 5)) - y 0 - y 1 ≤ x2 + x3 ∧
      v ({2,4} : Finset (Fin 5)) ≤ x2 + x4 ∧
      v ({0,2,4} : Finset (Fin 5)) - y 0 ≤ x2 + x4 ∧
      v ({1,2,4} : Finset (Fin 5)) - y 1 ≤ x2 + x4 ∧
      v ({0,1,2,4} : Finset (Fin 5)) - y 0 - y 1 ≤ x2 + x4 ∧
      v ({3,4} : Finset (Fin 5)) ≤ x3 + x4 ∧
      v ({0,3,4} : Finset (Fin 5)) - y 0 ≤ x3 + x4 ∧
      v ({1,3,4} : Finset (Fin 5)) - y 1 ≤ x3 + x4 ∧
      v ({0,1,3,4} : Finset (Fin 5)) - y 0 - y 1 ≤ x3 + x4 ∧
      v ({2,3,4} : Finset (Fin 5)) ≤ x2 + x3 + x4 ∧
      v ({0,2,3,4} : Finset (Fin 5)) - y 0 ≤ x2 + x3 + x4 ∧
      v ({1,2,3,4} : Finset (Fin 5)) - y 1 ≤ x2 + x3 + x4 ∧
      1 - y 0 - y 1 ≤ x2 + x3 + x4 ∧
      x2 + x3 + x4 = 1 - v {0,1} := by
  obtain ⟨n2, m2, M2⟩ := exists_max [0, v ({0,2} : Finset (Fin 5)) - y 0, v ({1,2} : Finset (Fin 5)) - y 1, v ({0,1,2} : Finset (Fin 5)) - y 0 - y 1] (List.cons_ne_nil _ _)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at M2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m2
  obtain ⟨n3, m3, M3⟩ := exists_max [0, v ({0,3} : Finset (Fin 5)) - y 0, v ({1,3} : Finset (Fin 5)) - y 1, v ({0,1,3} : Finset (Fin 5)) - y 0 - y 1] (List.cons_ne_nil _ _)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at M3
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m3
  obtain ⟨n4, m4, M4⟩ := exists_max [0, v ({0,4} : Finset (Fin 5)) - y 0, v ({1,4} : Finset (Fin 5)) - y 1, v ({0,1,4} : Finset (Fin 5)) - y 0 - y 1] (List.cons_ne_nil _ _)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at M4
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m4
  obtain ⟨n23, m23, M23⟩ := exists_max [v ({2,3} : Finset (Fin 5)), v ({0,2,3} : Finset (Fin 5)) - y 0, v ({1,2,3} : Finset (Fin 5)) - y 1, v ({0,1,2,3} : Finset (Fin 5)) - y 0 - y 1] (List.cons_ne_nil _ _)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at M23
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m23
  obtain ⟨n24, m24, M24⟩ := exists_max [v ({2,4} : Finset (Fin 5)), v ({0,2,4} : Finset (Fin 5)) - y 0, v ({1,2,4} : Finset (Fin 5)) - y 1, v ({0,1,2,4} : Finset (Fin 5)) - y 0 - y 1] (List.cons_ne_nil _ _)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at M24
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m24
  obtain ⟨n34, m34, M34⟩ := exists_max [v ({3,4} : Finset (Fin 5)), v ({0,3,4} : Finset (Fin 5)) - y 0, v ({1,3,4} : Finset (Fin 5)) - y 1, v ({0,1,3,4} : Finset (Fin 5)) - y 0 - y 1] (List.cons_ne_nil _ _)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at M34
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m34
  obtain ⟨n234, m234, M234⟩ := exists_max [v ({2,3,4} : Finset (Fin 5)), v ({0,2,3,4} : Finset (Fin 5)) - y 0, v ({1,2,3,4} : Finset (Fin 5)) - y 1, 1 - y 0 - y 1] (List.cons_ne_nil _ _)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at M234
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m234
  have c0 : n234 ≤ 1 - v {0,1} := by
    rcases m234 with h0 | h0 | h0 | h0 <;> rw [h0]
    · linarith only [rP0 H y h]
    · linarith only [rP1 H y h]
    · linarith only [rP2 H y h]
    · linarith only [rP3 H y h]
  have c2 : n2 + n34 ≤ 1 - v {0,1} := by
    rcases m2 with h0 | h0 | h0 | h0 <;> rw [h0]
    all_goals rcases m34 with h1 | h1 | h1 | h1 <;> rw [h1]
    · linarith only [rP4 H y h]
    · linarith only [rP5 H y h]
    · linarith only [rP6 H y h]
    · linarith only [rP7 H y h]
    · linarith only [rP8 H y h]
    · linarith only [rP9 H y h]
    · linarith only [rP10 H y h]
    · linarith only [rP11 H y h]
    · linarith only [rP12 H y h]
    · linarith only [rP13 H y h]
    · linarith only [rP14 H y h]
    · linarith only [rP15 H y h]
    · linarith only [rP16 H y h]
    · linarith only [rP17 H y h]
    · linarith only [rP18 H y h]
    · linarith only [rP19 H y h]
  have c3 : n3 + n24 ≤ 1 - v {0,1} := by
    rcases m3 with h0 | h0 | h0 | h0 <;> rw [h0]
    all_goals rcases m24 with h1 | h1 | h1 | h1 <;> rw [h1]
    · linarith only [rP20 H y h]
    · linarith only [rP21 H y h]
    · linarith only [rP22 H y h]
    · linarith only [rP23 H y h]
    · linarith only [rP24 H y h]
    · linarith only [rP25 H y h]
    · linarith only [rP26 H y h]
    · linarith only [rP27 H y h]
    · linarith only [rP28 H y h]
    · linarith only [rP29 H y h]
    · linarith only [rP30 H y h]
    · linarith only [rP31 H y h]
    · linarith only [rP32 H y h]
    · linarith only [rP33 H y h]
    · linarith only [rP34 H y h]
    · linarith only [rP35 H y h]
  have c4 : n4 + n23 ≤ 1 - v {0,1} := by
    rcases m4 with h0 | h0 | h0 | h0 <;> rw [h0]
    all_goals rcases m23 with h1 | h1 | h1 | h1 <;> rw [h1]
    · linarith only [rP36 H y h]
    · linarith only [rP37 H y h]
    · linarith only [rP38 H y h]
    · linarith only [rP39 H y h]
    · linarith only [rP40 H y h]
    · linarith only [rP41 H y h]
    · linarith only [rP42 H y h]
    · linarith only [rP43 H y h]
    · linarith only [rP44 H y h]
    · linarith only [rP45 H y h]
    · linarith only [rP46 H y h]
    · linarith only [rP47 H y h]
    · linarith only [rP48 H y h]
    · linarith only [rP49 H y h]
    · linarith only [rP50 H y h]
    · linarith only [rP51 H y h]
  have c5 : n2 + n3 + n4 ≤ 1 - v {0,1} := by
    rcases m2 with h0 | h0 | h0 | h0 <;> rw [h0]
    all_goals rcases m3 with h1 | h1 | h1 | h1 <;> rw [h1]
    all_goals rcases m4 with h2 | h2 | h2 | h2 <;> rw [h2]
    · linarith only [rP52 H y h]
    · linarith only [rP53 H y h]
    · linarith only [rP54 H y h]
    · linarith only [rP55 H y h]
    · linarith only [rP56 H y h]
    · linarith only [rP57 H y h]
    · linarith only [rP58 H y h]
    · linarith only [rP59 H y h]
    · linarith only [rP60 H y h]
    · linarith only [rP61 H y h]
    · linarith only [rP62 H y h]
    · linarith only [rP63 H y h]
    · linarith only [rP64 H y h]
    · linarith only [rP65 H y h]
    · linarith only [rP66 H y h]
    · linarith only [rP67 H y h]
    · linarith only [rP68 H y h]
    · linarith only [rP69 H y h]
    · linarith only [rP70 H y h]
    · linarith only [rP71 H y h]
    · linarith only [rP72 H y h]
    · linarith only [rP73 H y h]
    · linarith only [rP74 H y h]
    · linarith only [rP75 H y h]
    · linarith only [rP76 H y h]
    · linarith only [rP77 H y h]
    · linarith only [rP78 H y h]
    · linarith only [rP79 H y h]
    · linarith only [rP80 H y h]
    · linarith only [rP81 H y h]
    · linarith only [rP82 H y h]
    · linarith only [rP83 H y h]
    · linarith only [rP84 H y h]
    · linarith only [rP85 H y h]
    · linarith only [rP86 H y h]
    · linarith only [rP87 H y h]
    · linarith only [rP88 H y h]
    · linarith only [rP89 H y h]
    · linarith only [rP90 H y h]
    · linarith only [rP91 H y h]
    · linarith only [rP92 H y h]
    · linarith only [rP93 H y h]
    · linarith only [rP94 H y h]
    · linarith only [rP95 H y h]
    · linarith only [rP96 H y h]
    · linarith only [rP97 H y h]
    · linarith only [rP98 H y h]
    · linarith only [rP99 H y h]
    · linarith only [rP100 H y h]
    · linarith only [rP101 H y h]
    · linarith only [rP102 H y h]
    · linarith only [rP103 H y h]
    · linarith only [rP104 H y h]
    · linarith only [rP105 H y h]
    · linarith only [rP106 H y h]
    · linarith only [rP107 H y h]
    · linarith only [rP108 H y h]
    · linarith only [rP109 H y h]
    · linarith only [rP110 H y h]
    · linarith only [rP111 H y h]
    · linarith only [rP112 H y h]
    · linarith only [rP113 H y h]
    · linarith only [rP114 H y h]
    · linarith only [rP115 H y h]
  have c6 : n23 + n24 + n34 ≤ 2 * (1 - v {0,1}) := by
    rcases m23 with h0 | h0 | h0 | h0 <;> rw [h0]
    all_goals rcases m24 with h1 | h1 | h1 | h1 <;> rw [h1]
    all_goals rcases m34 with h2 | h2 | h2 | h2 <;> rw [h2]
    · linarith only [rP116 H y h]
    · linarith only [rP117 H y h]
    · linarith only [rP118 H y h]
    · linarith only [rP119 H y h]
    · linarith only [rP120 H y h]
    · linarith only [rP121 H y h]
    · linarith only [rP122 H y h]
    · linarith only [rP123 H y h]
    · linarith only [rP124 H y h]
    · linarith only [rP125 H y h]
    · linarith only [rP126 H y h]
    · linarith only [rP127 H y h]
    · linarith only [rP128 H y h]
    · linarith only [rP129 H y h]
    · linarith only [rP130 H y h]
    · linarith only [rP131 H y h]
    · linarith only [rP132 H y h]
    · linarith only [rP133 H y h]
    · linarith only [rP134 H y h]
    · linarith only [rP135 H y h]
    · linarith only [rP136 H y h]
    · linarith only [rP137 H y h]
    · linarith only [rP138 H y h]
    · linarith only [rP139 H y h]
    · linarith only [rP140 H y h]
    · linarith only [rP141 H y h]
    · linarith only [rP142 H y h]
    · linarith only [rP143 H y h]
    · linarith only [rP144 H y h]
    · linarith only [rP145 H y h]
    · linarith only [rP146 H y h]
    · linarith only [rP147 H y h]
    · linarith only [rP148 H y h]
    · linarith only [rP149 H y h]
    · linarith only [rP150 H y h]
    · linarith only [rP151 H y h]
    · linarith only [rP152 H y h]
    · linarith only [rP153 H y h]
    · linarith only [rP154 H y h]
    · linarith only [rP155 H y h]
    · linarith only [rP156 H y h]
    · linarith only [rP157 H y h]
    · linarith only [rP158 H y h]
    · linarith only [rP159 H y h]
    · linarith only [rP160 H y h]
    · linarith only [rP161 H y h]
    · linarith only [rP162 H y h]
    · linarith only [rP163 H y h]
    · linarith only [rP164 H y h]
    · linarith only [rP165 H y h]
    · linarith only [rP166 H y h]
    · linarith only [rP167 H y h]
    · linarith only [rP168 H y h]
    · linarith only [rP169 H y h]
    · linarith only [rP170 H y h]
    · linarith only [rP171 H y h]
    · linarith only [rP172 H y h]
    · linarith only [rP173 H y h]
    · linarith only [rP174 H y h]
    · linarith only [rP175 H y h]
    · linarith only [rP176 H y h]
    · linarith only [rP177 H y h]
    · linarith only [rP178 H y h]
    · linarith only [rP179 H y h]
  obtain ⟨x2, x3, x4, a, b, c, d, e, f, s⟩ := three_free n2 n3 n4 (1 - v {0,1} - n34)
    (1 - v {0,1} - n24) (1 - v {0,1} - n23) (1 - v {0,1}) (by linarith only [c2])
    (by linarith only [c3]) (by linarith only [c4]) c5 (by linarith only [c6])
  refine ⟨x2, x3, x4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, s⟩
  · have q := M2.1
    linarith only [q, a, b, c, d, e, f, s, c0]
  · have q := M2.2.1
    linarith only [q, a, b, c, d, e, f, s, c0]
  · have q := M2.2.2.1
    linarith only [q, a, b, c, d, e, f, s, c0]
  · have q := M2.2.2.2
    linarith only [q, a, b, c, d, e, f, s, c0]
  · have q := M3.1
    linarith only [q, a, b, c, d, e, f, s, c0]
  · have q := M3.2.1
    linarith only [q, a, b, c, d, e, f, s, c0]
  · have q := M3.2.2.1
    linarith only [q, a, b, c, d, e, f, s, c0]
  · have q := M3.2.2.2
    linarith only [q, a, b, c, d, e, f, s, c0]
  · have q := M4.1
    linarith only [q, a, b, c, d, e, f, s, c0]
  · have q := M4.2.1
    linarith only [q, a, b, c, d, e, f, s, c0]
  · have q := M4.2.2.1
    linarith only [q, a, b, c, d, e, f, s, c0]
  · have q := M4.2.2.2
    linarith only [q, a, b, c, d, e, f, s, c0]
  · have q := M23.1
    linarith only [q, a, b, c, d, e, f, s, c0]
  · have q := M23.2.1
    linarith only [q, a, b, c, d, e, f, s, c0]
  · have q := M23.2.2.1
    linarith only [q, a, b, c, d, e, f, s, c0]
  · have q := M23.2.2.2
    linarith only [q, a, b, c, d, e, f, s, c0]
  · have q := M24.1
    linarith only [q, a, b, c, d, e, f, s, c0]
  · have q := M24.2.1
    linarith only [q, a, b, c, d, e, f, s, c0]
  · have q := M24.2.2.1
    linarith only [q, a, b, c, d, e, f, s, c0]
  · have q := M24.2.2.2
    linarith only [q, a, b, c, d, e, f, s, c0]
  · have q := M34.1
    linarith only [q, a, b, c, d, e, f, s, c0]
  · have q := M34.2.1
    linarith only [q, a, b, c, d, e, f, s, c0]
  · have q := M34.2.2.1
    linarith only [q, a, b, c, d, e, f, s, c0]
  · have q := M34.2.2.2
    linarith only [q, a, b, c, d, e, f, s, c0]
  · have q := M234.1
    linarith only [q, a, b, c, d, e, f, s, c0]
  · have q := M234.2.1
    linarith only [q, a, b, c, d, e, f, s, c0]
  · have q := M234.2.2.1
    linarith only [q, a, b, c, d, e, f, s, c0]
  · have q := M234.2.2.2
    linarith only [q, a, b, c, d, e, f, s, c0]

theorem coreP (H : Game v) (y : Fin 5 → ℝ) (h : HP v y) :
    ∃ x ∈ VNM.core v, x 0 = y 0 ∧ x 1 = y 1 := by
  obtain ⟨x2, x3, x4, e2_n, e2_0, e2_1, e2_01, e3_n, e3_0, e3_1, e3_01, e4_n, e4_0, e4_1, e4_01, e23_n, e23_0, e23_1, e23_01, e24_n, e24_0, e24_1, e24_01, e34_n, e34_0, e34_1, e34_01, e234_n, e234_0, e234_1, e234_01, hs⟩ := lemmaP_core H y h
  have n0 := lev_pos H h.t0.lev
  have n1 := lev_pos H h.t1.lev
  have su := H.univ
  have hsum := h.sum
  have s0 := H.single 0
  have s1 := H.single 1
  have s2 := H.single 2
  have s3 := H.single 3
  have s4 := H.single 4
  refine ⟨![y 0, y 1, x2, x3, x4], core_of H _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, rfl, rfl⟩
  · intro i
    fin_cases i
    · exact n0
    · exact n1
    · show 0 ≤ x2
      linarith only [e2_n, s2]
    · show 0 ≤ x3
      linarith only [e3_n, s3]
    · show 0 ≤ x4
      linarith only [e4_n, s4]
  · show v ({0,1} : Finset (Fin 5)) ≤ y 0 + y 1
    linarith only [hsum.le, hsum.ge]
  · show v ({0,2} : Finset (Fin 5)) ≤ y 0 + x2
    linarith only [e2_0]
  · show v ({0,3} : Finset (Fin 5)) ≤ y 0 + x3
    linarith only [e3_0]
  · show v ({0,4} : Finset (Fin 5)) ≤ y 0 + x4
    linarith only [e4_0]
  · show v ({1,2} : Finset (Fin 5)) ≤ y 1 + x2
    linarith only [e2_1]
  · show v ({1,3} : Finset (Fin 5)) ≤ y 1 + x3
    linarith only [e3_1]
  · show v ({1,4} : Finset (Fin 5)) ≤ y 1 + x4
    linarith only [e4_1]
  · show v ({2,3} : Finset (Fin 5)) ≤ x2 + x3
    linarith only [e23_n]
  · show v ({2,4} : Finset (Fin 5)) ≤ x2 + x4
    linarith only [e24_n]
  · show v ({3,4} : Finset (Fin 5)) ≤ x3 + x4
    linarith only [e34_n]
  · show v ({0,1,2} : Finset (Fin 5)) ≤ y 0 + y 1 + x2
    linarith only [e2_01]
  · show v ({0,1,3} : Finset (Fin 5)) ≤ y 0 + y 1 + x3
    linarith only [e3_01]
  · show v ({0,1,4} : Finset (Fin 5)) ≤ y 0 + y 1 + x4
    linarith only [e4_01]
  · show v ({0,2,3} : Finset (Fin 5)) ≤ y 0 + x2 + x3
    linarith only [e23_0]
  · show v ({0,2,4} : Finset (Fin 5)) ≤ y 0 + x2 + x4
    linarith only [e24_0]
  · show v ({0,3,4} : Finset (Fin 5)) ≤ y 0 + x3 + x4
    linarith only [e34_0]
  · show v ({1,2,3} : Finset (Fin 5)) ≤ y 1 + x2 + x3
    linarith only [e23_1]
  · show v ({1,2,4} : Finset (Fin 5)) ≤ y 1 + x2 + x4
    linarith only [e24_1]
  · show v ({1,3,4} : Finset (Fin 5)) ≤ y 1 + x3 + x4
    linarith only [e34_1]
  · show v ({2,3,4} : Finset (Fin 5)) ≤ x2 + x3 + x4
    linarith only [e234_n]
  · show v ({0,1,2,3} : Finset (Fin 5)) ≤ y 0 + y 1 + x2 + x3
    linarith only [e23_01]
  · show v ({0,1,2,4} : Finset (Fin 5)) ≤ y 0 + y 1 + x2 + x4
    linarith only [e24_01]
  · show v ({0,1,3,4} : Finset (Fin 5)) ≤ y 0 + y 1 + x3 + x4
    linarith only [e34_01]
  · show v ({0,2,3,4} : Finset (Fin 5)) ≤ y 0 + x2 + x3 + x4
    linarith only [e234_0]
  · show v ({1,2,3,4} : Finset (Fin 5)) ≤ y 1 + x2 + x3 + x4
    linarith only [e234_1]
  · show y 0 + y 1 + x2 + x3 + x4 = 1
    linarith only [hsum, hs]

end J

variable {v : Finset (Fin 5) → ℝ}

/-- Lemma P for a violated pair `pw` in which the couple row of `(pqb, pqc)` at `p` is replaced by
the inequality `hrow`. -/
theorem lemmaPj (H : Game v) (z : Fin 5 → ℝ) {p w q b c : Fin 5} (n : [p, w, q, b, c].Nodup)
    (lp : Lev v p (z p)) (ap : Arm v p (z p))
    (hc : ∀ U U' : Finset (Fin 5), U.card = 3 → p ∈ U → U'.card = 3 → p ∈ U' → Couple p w U U' →
      ¬ ((U = {p, q, b} ∧ U' = {p, q, c}) ∨ (U = {p, q, c} ∧ U' = {p, q, b})) →
      Lev v p (-X v p U) ∨ Lev v p (-X v p U') ∨
        X v p U + X v p U' + (∑ u ∈ Finset.univ.erase p, v {p, u} - 1) ≤ z p)
    (hrow : v {p, w} + (v {p, q, b} + v {p, q, c} + v {p, b, c}) / 2 - 1 ≤ 3 / 2 * z p)
    (hw : Thr v w p (z w)) (hlt : z p + z w < v {p, w}) (hP : Pn v p w ≤ v {p, w}) :
    ∃ x ∈ VNM.core v, VNM.Dominates v x z := by
  obtain ⟨σ, s0, s1, s2, s3, s4⟩ := exists_perm p w q b c n
  have pw : p ≠ w := by
    simp only [List.nodup_cons, List.mem_cons, not_or] at n; exact n.1.1
  obtain ⟨D, hD⟩ : ∃ D, D = v {p, w} - (z p + z w) := ⟨_, rfl⟩
  have D0 : 0 < D := by linarith
  let y : Fin 5 → ℝ := fun i => z (σ i) + D / 2
  have e0 : y 0 = z p + D / 2 := by simp only [y, s0]
  have e1 : y 1 = z w + D / 2 := by simp only [y, s1]
  have mm : ∀ W : Finset (Fin 5), ∀ i, σ i ∈ W.map σ.toEmbedding ↔ i ∈ W :=
    fun W i => Finset.mem_map' σ.toEmbedding
  have img : ∀ i j k : Fin 5, ({i, j, k} : Finset (Fin 5)).map σ.toEmbedding = {σ i, σ j, σ k} := by
    intro i j k; simp [Finset.map_insert]
  have t0 : J.Thr0 (pg v σ) (y 0) := by
    rw [e0]
    refine ⟨pg_lev σ (by rw [s0]; exact lp.mono (by linarith)),
      pg_arm σ (by rw [s0]; exact ap.mono (by linarith)), fun U U' h1 h2 h3 h4 h5 ne => ?_, ?_⟩
    · have hcp : Couple p w (U.map σ.toEmbedding) (U'.map σ.toEmbedding) := by
        obtain ⟨n5, c5⟩ := h5
        refine ⟨fun e => n5 (Finset.map_injective _ e), ?_⟩
        have er : ∀ W : Finset (Fin 5),
            (W.map σ.toEmbedding).erase p = (W.erase 0).map σ.toEmbedding := fun W => by
          rw [← s0]; exact (Finset.map_erase σ.toEmbedding W 0).symm
        have m1 : ∀ W : Finset (Fin 5), w ∈ W.map σ.toEmbedding ↔ (1 : Fin 5) ∈ W :=
          fun W => by rw [← s1]; exact mm W 1
        rw [er, er, Finset.disjoint_map, m1, m1]; exact c5
      have key := hc (U.map σ.toEmbedding) (U'.map σ.toEmbedding)
        (by rw [Finset.card_map]; exact h1) (s0 ▸ Finset.mem_map_of_mem σ.toEmbedding h2)
        (by rw [Finset.card_map]; exact h3) (s0 ▸ Finset.mem_map_of_mem σ.toEmbedding h4) hcp
        (by
          have a : ({p, q, b} : Finset (Fin 5)) = ({0,2,3} : Finset (Fin 5)).map σ.toEmbedding := by
            rw [img, s0, s2, s3]
          have a' : ({p, q, c} : Finset (Fin 5)) = ({0,2,4} : Finset (Fin 5)).map σ.toEmbedding := by
            rw [img, s0, s2, s4]
          rw [a, a']
          rintro (⟨x1, x2⟩ | ⟨x1, x2⟩)
          · exact ne (Or.inl ⟨Finset.map_injective _ x1, Finset.map_injective _ x2⟩)
          · exact ne (Or.inr ⟨Finset.map_injective _ x1, Finset.map_injective _ x2⟩))
      have tf : ∑ u ∈ Finset.univ.erase 0, pg v σ {0, u} = ∑ u ∈ Finset.univ.erase p, v {p, u} := by
        rw [← s0, ← map_erase_univ, Finset.sum_map]
        simp only [pg_pair, Equiv.toEmbedding_apply]
      rw [pg_X, pg_X, tf, s0]
      rcases key with a | b | c
      · exact Or.inl (pg_lev σ (by rw [s0]; exact a.mono (by linarith)))
      · exact Or.inr (Or.inl (pg_lev σ (by rw [s0]; exact b.mono (by linarith))))
      · exact Or.inr (Or.inr (by linarith))
    · have tr : ∀ i j k : Fin 5, pg v σ {i, j, k} = v {σ i, σ j, σ k} := fun i j k => pg_triple σ i j k
      rw [pg_pair, tr, tr, tr, s0, s1, s2, s3, s4]
      linarith
  have hy : J.HP (pg v σ) y := by
    refine ⟨?_, t0, ?_, ?_⟩
    · rw [e0, e1, pg_pair, s0, s1]; linarith
    · rw [e1]; exact pg_thr σ (by rw [s0, s1]; exact hw.mono (by linarith))
    · rw [pg_Pn, pg_pair, s0, s1]; exact hP
  obtain ⟨x, hx, f0, f1⟩ := J.coreP (pg_game σ H) y hy
  refine ⟨_, pg_core σ hx, {p, w}, Finset.insert_nonempty _ _, ?_, ?_⟩
  all_goals
    have xp : x (σ.symm p) = z p + D / 2 := by
      rw [← s0, Equiv.symm_apply_apply, f0, e0, s0]
    have xw : x (σ.symm w) = z w + D / 2 := by
      rw [← s1, Equiv.symm_apply_apply, f1, e1, s1]
  · rw [Finset.sum_pair pw]
    show x (σ.symm p) + x (σ.symm w) ≤ v {p, w}
    linarith
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · show _ < x (σ.symm _); linarith
    · show _ < x (σ.symm _); linarith

/-- Lemma P for the pair of a two-bad player `h` with the fifth player `d`: the level of `h` is
enough. -/
theorem lemmaPd (H : Game v) {h a b c d : Fin 5} (T : TwoBad v h a b c d)
    (h1 : Arm v h (lv v h)) (z : Fin 5 → ℝ) (lz : Lev v h (z h)) (hd : Thr v d h (z d))
    (hlt : z h + z d < v {h, d}) (hP : Pn v h d ≤ v {h, d}) :
    ∃ x ∈ VNM.core v, VNM.Dominates v x z := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd'⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have N := nums H T
  have nab : [h, a, b].Nodup := by simp [ha, hb, ab]
  have nac : [h, a, c].Nodup := by simp [ha, hc, ac]
  have nbc : [h, b, c].Nodup := by simp [hb, hc, bc]
  have L := lv_le h _ lz
  have mem : ∀ W : Finset (Fin 5), W.card = 3 → h ∈ W → W ∈ tri h := fun W x y => by
    simp only [tri, Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨⟨Finset.subset_univ _, x⟩, y⟩
  refine lemmaPj H z (p := h) (w := d) (q := a) (b := b) (c := c)
    (by simp [ha, hb, hc, hd', ab, ac, bc, Ne.symm ad, Ne.symm bd, Ne.symm cd])
    lz (h1.mono L) (fun U U' cU mU cU' mU' cp ne => ?_) ?_ hd hlt hP
  · by_cases bU : 0 < Ex v h U
    swap
    · exact Or.inl (lev_of_good (not_lt.1 bU))
    by_cases bU' : 0 < Ex v h U'
    swap
    · exact Or.inr (Or.inl (lev_of_good (not_lt.1 bU')))
    rcases T.only U (mem U cU mU) bU with rfl | rfl <;>
      rcases T.only U' (mem U' cU' mU') bU' with rfl | rfl
    · exact absurd rfl cp.1
    · exact absurd (Or.inl ⟨rfl, rfl⟩) ne
    · exact absurd (Or.inr ⟨rfl, rfl⟩) ne
    · exact absurd rfl cp.1
  · have Eab : Ex v h {h, a, b} = 3 * (lv v h - fv v h) := by
      have := N.De_t; have := N.dD
      unfold Ex; rw [X_triple h a b nab]; linarith
    have eac : Ex v h {h, a, c} ≤ Ex v h {h, a, b} := T.le
    have ebc : Ex v h {h, b, c} ≤ 0 := by
      refine not_lt.1 fun q => ?_
      rcases T.only _ (tri_mem h b c nbc) q with r | r
      · have : a ∈ ({h, b, c} : Finset (Fin 5)) := by rw [r]; simp
        simp [Ne.symm ha, ab, ac] at this
      · have : a ∈ ({h, b, c} : Finset (Fin 5)) := by rw [r]; simp
        simp [Ne.symm ha, ab, ac] at this
    have d0 : fv v h ≤ lv v h := le_max_left _ _
    have f := three_f (v := v) n
    have x1 := X_triple (v := v) h a b nab
    have x2 := X_triple (v := v) h a c nac
    have x3 := X_triple (v := v) h b c nbc
    unfold Ex at Eab eac ebc
    linarith

/-! ## The cut pieces -/

/-- The upper piece of `h` cut by `x(ad) >= v(ad)`, `a` the partner of the couple. -/
def WC (v : Finset (Fin 5) → ℝ) (h a b c d : Fin 5) : Set (Fin 5 → ℝ) :=
  PW v h a b c d ∩ {x | v {a, d} ≤ x a + x d}

/-- The lower pieces of [16]. -/
def Low (v : Finset (Fin 5) → ℝ) (h a b c d : Fin 5) : Set (Fin 5 → ℝ) :=
  PS v h a b c d ∪ PZ v h a b c d ∪ PM v h a b c d ∪ PL v h a b c d

/-- The joint set of the couple `p, q`. -/
def kJ (v : Finset (Fin 5) → ℝ) (p q b c b' c' d : Fin 5) : Set (Fin 5 → ℝ) :=
  WC v p q b c d ∪ WC v q p b' c' d ∪ Low v p q b c d ∪ Low v q p b' c' d

set_option maxHeartbeats 4000000 in
theorem lower_Low (H : Game v) {h a b c d : Fin 5} (T : TwoBad v h a b c d) :
    ∀ z ∈ VNM.imputations v, z ∉ Low v h a b c d → ¬ Lev v h (z h) →
      ∃ x ∈ Low v h a b c d ∪ VNM.core v, VNM.Dominates v x z := by
  intro z hz zK nl
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have N := nums H T
  obtain ⟨c1, c2, c3, c4, c5, c6, K, S⟩ := chain H T
  have zg : z h < lv v h := not_le.1 fun q => nl ((lev_lv h).mono q)
  have z0 : ∀ i, 0 ≤ z i := fun i => by have := hz.2 i; rwa [H.single] at this
  have zs : z h + z a + z b + z c + z d = 1 := by rw [← sum5 z n, hz.1, H.univ]
  have nab : [h, a, b].Nodup := by simp [ha, hb, ab]
  have nac : [h, a, c].Nodup := by simp [ha, hc, ac]
  obtain ⟨g2, f3, dD, DeT, DeU, e0, eD, s2b, gp, gq, gr, gs, g1, H3, pl, ql, rl, sl, pu, qu,
    ru, su, tl, tu, ul, uu⟩ := N
  -- names for the numbers
  obtain ⟨g, hg⟩ : ∃ g, g = lv v h := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = v {h, a} := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = v {h, b} := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = v {h, c} := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = v {h, d} := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = v {h, a, b} := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = v {h, a, c} := ⟨_, rfl⟩
  obtain ⟨m1, hm1⟩ : ∃ m, m = k1 v h a b c d := ⟨_, rfl⟩
  obtain ⟨ms, hms⟩ : ∃ m, m = ks v h a b c d := ⟨_, rfl⟩
  obtain ⟨lm, hlm⟩ : ∃ m, m = lam v h a b c d := ⟨_, rfl⟩
  have lmv : lm = u + 1 - t - s := by rw [hlm, hu, ht, hs]; rfl
  rw [← hg] at zg g2 DeT DeU gp gq gr gs g1 c4 c5 K S dD eD
  simp only [← hp, ← hq, ← hr, ← hs, ← ht, ← hu, ← hm1, ← hms] at c1 c2 c3 c4 c5 c6 K S zs DeT DeU s2b gp gq gr gs H3 pl ql rl sl pu qu ru su tl tu ul uu g2 f3
  have mk : ∀ (x : Fin 5 → ℝ), x h + x a + x b + x c + x d = 1 → 0 ≤ x h → 0 ≤ x a → 0 ≤ x b →
      0 ≤ x c → 0 ≤ x d → x ∈ VNM.imputations v := fun x => imp_of H n x
  -- the four lower pieces at a point with given coordinates
  have mS : ∀ x xa : ℝ, m1 ≤ x → x ≤ g → lm - 2 * r + 2 * x ≤ xa → p - x ≤ xa →
      xa ≤ t - g - q + x →
      ∃ P ∈ Low v h a b c d, P h = x ∧ P a = xa ∧ P b = t - g - xa ∧ P c = r - x ∧
        P d = s - g := by
    intro x xa x1 x2 a1 a2 a3
    obtain ⟨e1, e2, e3, e4, e5⟩ := pt_vals n x xa (t - g - xa) (r - x) (s - g)
    refine ⟨_, Or.inl (Or.inl (Or.inl ⟨mk _ (by rw [e1, e2, e3, e4, e5]; linarith)
      (by rw [e1]; linarith) (by rw [e2]; linarith) (by rw [e3]; linarith)
      (by rw [e4]; linarith) (by rw [e5]; linarith), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩)),
      e1, e2, e3, e4, e5⟩
    · rw [e5, hs, hg]
    · rw [e1, e4, ← hr]; ring
    · rw [e1, ← hm1]; exact x1
    · rw [e1, ← hg]; exact x2
    · rw [e2, e4, ← hlm]; linarith
    · rw [e1, e2, ← hp]; linarith
    · rw [e1, e3, ← hq]; linarith
  have mZ : ∀ x xc : ℝ, m1 ≤ x → x ≤ g → r - x ≤ xc → xc ≤ (lm - p + x) / 2 →
      ∃ P ∈ Low v h a b c d, P h = x ∧ P a = lm - 2 * xc ∧ P b = t - u + g - x + xc ∧
        P c = xc ∧ P d = s - g := by
    intro x xc x1 x2 a1 a2
    obtain ⟨e1, e2, e3, e4, e5⟩ := pt_vals n x (lm - 2 * xc) (t - u + g - x + xc) xc (s - g)
    refine ⟨_, Or.inl (Or.inl (Or.inr ⟨mk _ (by rw [e1, e2, e3, e4, e5]; linarith)
      (by rw [e1]; linarith) (by rw [e2]; linarith) (by rw [e3]; linarith)
      (by rw [e4]; linarith) (by rw [e5]; linarith), ?_, ?_, ?_, ?_, ?_, ?_⟩)),
      e1, e2, e3, e4, e5⟩
    · rw [e5, hs, hg]
    · rw [e2, e4, ← hlm]; ring
    · rw [e1, ← hm1]; exact x1
    · rw [e1, ← hg]; exact x2
    · rw [e1, e4, ← hr]; linarith
    · rw [e1, e2, ← hp]; linarith
  have mM : ∀ x xa : ℝ, ms ≤ x → x ≤ m1 → p - x ≤ xa → xa ≤ t - g + (m1 - x) / 2 - q + x →
      ∃ P ∈ Low v h a b c d, P h = x ∧ P a = xa ∧ P b = t - g + (m1 - x) / 2 - xa ∧
        P c = r - (m1 + x) / 2 ∧ P d = s - g := by
    intro x xa x1 x2 a1 a2
    obtain ⟨e1, e2, e3, e4, e5⟩ :=
      pt_vals n x xa (t - g + (m1 - x) / 2 - xa) (r - (m1 + x) / 2) (s - g)
    refine ⟨_, Or.inl (Or.inr ⟨mk _ (by rw [e1, e2, e3, e4, e5]; linarith)
      (by rw [e1]; linarith) (by rw [e2]; linarith) (by rw [e3]; linarith)
      (by rw [e4]; linarith) (by rw [e5]; linarith), ?_, ?_, ?_, ?_, ?_, ?_⟩),
      e1, e2, e3, e4, e5⟩
    · rw [e5, hs, hg]
    · rw [e1, e4, ← hr, ← hm1]; ring
    · rw [e1, ← hms]; exact x1
    · rw [e1, ← hm1]; exact x2
    · rw [e1, e2, ← hp]; linarith
    · rw [e1, e3, ← hq]; linarith
  have mL : ∀ x : ℝ, 0 ≤ x → x ≤ ms →
      ∃ P ∈ Low v h a b c d, P h = x ∧ P a = p - ms ∧ P b = q - ms ∧
        P c = 1 - x - p - q + 2 * ms - s + g ∧ P d = s - g := by
    intro x x1 x2
    obtain ⟨e1, e2, e3, e4, e5⟩ :=
      pt_vals n x (p - ms) (q - ms) (1 - x - p - q + 2 * ms - s + g) (s - g)
    refine ⟨_, Or.inr ⟨mk _ (by rw [e1, e2, e3, e4, e5]; ring)
      (by rw [e1]; linarith) (by rw [e2]; linarith) (by rw [e3]; linarith)
      (by rw [e4]; linarith) (by rw [e5]; linarith), ?_, ?_, ?_, ?_, ?_⟩,
      e1, e2, e3, e4, e5⟩
    · rw [e5, hs, hg]
    · rw [e2, hp, hms]
    · rw [e3, hq, hms]
    · rw [e1]; exact x1
    · rw [e1, ← hms]; exact x2
  -- domination through the pairs and triples
  have viaKa : ∀ P ∈ Low v h a b c d, z h < P h → z a < P a → P h + P a ≤ p →
      ∃ x ∈ Low v h a b c d ∪ VNM.core v, VNM.Dominates v x z := fun P m x1 x2 x3 =>
    ⟨P, Or.inl m, dom_pair ha (by rw [← hp]; exact x3) x1 x2⟩
  have viaKb : ∀ P ∈ Low v h a b c d, z h < P h → z b < P b → P h + P b ≤ q →
      ∃ x ∈ Low v h a b c d ∪ VNM.core v, VNM.Dominates v x z := fun P m x1 x2 x3 =>
    ⟨P, Or.inl m, dom_pair hb (by rw [← hq]; exact x3) x1 x2⟩
  have viaKc : ∀ P ∈ Low v h a b c d, z h < P h → z c < P c → P h + P c ≤ r →
      ∃ x ∈ Low v h a b c d ∪ VNM.core v, VNM.Dominates v x z := fun P m x1 x2 x3 =>
    ⟨P, Or.inl m, dom_pair hc (by rw [← hr]; exact x3) x1 x2⟩
  have viaKd : ∀ P ∈ Low v h a b c d, z h < P h → z d < P d → P h + P d ≤ s →
      ∃ x ∈ Low v h a b c d ∪ VNM.core v, VNM.Dominates v x z := fun P m x1 x2 x3 =>
    ⟨P, Or.inl m, dom_pair hd (by rw [← hs]; exact x3) x1 x2⟩
  have viaAB : ∀ P ∈ Low v h a b c d, z h < P h → z a < P a → z b < P b → P h + P a + P b ≤ t →
      ∃ x ∈ Low v h a b c d ∪ VNM.core v, VNM.Dominates v x z := fun P m x1 x2 x3 x4 =>
    ⟨P, Or.inl m, dom_triple nab (by rw [← ht]; exact x4) x1 x2 x3⟩
  have viaAC : ∀ P ∈ Low v h a b c d, z h < P h → z a < P a → z c < P c → P h + P a + P c ≤ u →
      ∃ x ∈ Low v h a b c d ∪ VNM.core v, VNM.Dominates v x z := fun P m x1 x2 x3 x4 =>
    ⟨P, Or.inl m, dom_triple nac (by rw [← hu]; exact x4) x1 x2 x3⟩
  by_cases A : z h < ms
  · -- (A)
    have ms0 : 0 < ms := lt_of_le_of_lt (z0 h) A
    by_cases dd : z d < s - g
    · obtain ⟨P, m, e1, -, -, -, e5⟩ := mL ms ms0.le le_rfl
      exact viaKd P m (by rw [e1]; exact A) (by rw [e5]; exact dd) (by rw [e1, e5]; linarith)
    by_cases aa : z a < p - ms
    · obtain ⟨P, m, e1, e2, -⟩ := mL ms ms0.le le_rfl
      exact viaKa P m (by rw [e1]; exact A) (by rw [e2]; exact aa) (by rw [e1, e2]; linarith)
    by_cases bb : z b < q - ms
    · obtain ⟨P, m, e1, -, e3, -⟩ := mL ms ms0.le le_rfl
      exact viaKb P m (by rw [e1]; exact A) (by rw [e3]; exact bb) (by rw [e1, e3]; linarith)
    by_cases cc : z c < 1 - z h - p - q + 2 * ms - s + g
    · obtain ⟨x, x1, x2⟩ := exists_between
        (lt_min A (show z h < 1 - z c - p - q + 2 * ms - s + g by linarith))
      have y1 := x2.trans_le (min_le_left _ _)
      have y2 := x2.trans_le (min_le_right _ _)
      obtain ⟨P, m, e1, -, -, e4, -⟩ := mL x (le_trans (z0 h) x1.le) y1.le
      exact viaKc P m (by rw [e1]; exact x1) (by rw [e4]; linarith) (by rw [e1, e4]; linarith)
    exfalso
    apply zK
    have ea : z a = p - ms := by linarith [not_lt.1 aa, not_lt.1 bb, not_lt.1 cc, not_lt.1 dd]
    have eb : z b = q - ms := by linarith [not_lt.1 aa, not_lt.1 bb, not_lt.1 cc, not_lt.1 dd]
    have ed : z d = s - g := by linarith [not_lt.1 aa, not_lt.1 bb, not_lt.1 cc, not_lt.1 dd]
    exact Or.inr ⟨hz, by rw [← hs, ← hg]; exact ed, by rw [← hp, ← hms]; exact ea,
      by rw [← hq, ← hms]; exact eb, z0 h, by rw [← hms]; exact A.le⟩
  have A' := not_lt.1 A
  by_cases B : z h < m1
  · -- (B)
    by_cases dd : z d < s - g
    · obtain ⟨P, m, e1, -, -, -, e5⟩ := mM m1 (p - m1) c6 le_rfl le_rfl (by linarith)
      exact viaKd P m (by rw [e1]; exact B) (by rw [e5]; exact dd) (by rw [e1, e5]; linarith)
    by_cases aa : z a < p - z h
    · obtain ⟨x, x1, x2⟩ := exists_between (lt_min B (show z h < p - z a by linarith))
      have y1 := x2.trans_le (min_le_left _ _)
      have y2 := x2.trans_le (min_le_right _ _)
      obtain ⟨P, m, e1, e2, -⟩ := mM x (p - x) (by linarith) y1.le le_rfl (by linarith)
      exact viaKa P m (by rw [e1]; exact x1) (by rw [e2]; linarith) (by rw [e1, e2]; linarith)
    by_cases bb : z b < q - z h
    · obtain ⟨x, x1, x2⟩ := exists_between (lt_min B (show z h < q - z b by linarith))
      have y1 := x2.trans_le (min_le_left _ _)
      have y2 := x2.trans_le (min_le_right _ _)
      obtain ⟨P, m, e1, -, e3, -⟩ := mM x (t - g + (m1 - x) / 2 - q + x) (by linarith) y1.le
        (by linarith) le_rfl
      exact viaKb P m (by rw [e1]; exact x1) (by rw [e3]; linarith) (by rw [e1, e3]; linarith)
    by_cases cc : z c < r - (m1 + z h) / 2
    · obtain ⟨x, x1, x2⟩ := exists_between
        (lt_min B (show z h < 2 * (r - z c) - m1 by linarith))
      have y1 := x2.trans_le (min_le_left _ _)
      have y2 := x2.trans_le (min_le_right _ _)
      obtain ⟨P, m, e1, -, -, e4, -⟩ := mM x (p - x) (by linarith) y1.le le_rfl (by linarith)
      exact viaKc P m (by rw [e1]; exact x1) (by rw [e4]; linarith) (by rw [e1, e4]; linarith)
    have aa' := not_lt.1 aa
    have bb' := not_lt.1 bb
    by_cases abz : z a + z b < t - g + (m1 - z h) / 2
    · obtain ⟨x, x1, x2⟩ := exists_between
        (lt_min B (show z h < 2 * (t - g - z a - z b) + m1 by linarith))
      have y1 := x2.trans_le (min_le_left _ _)
      have y2 := x2.trans_le (min_le_right _ _)
      obtain ⟨sl', hsl⟩ : ∃ w, w = t - g + (m1 - x) / 2 - z a - z b := ⟨_, rfl⟩
      have sl0 : 0 < sl' := by linarith
      obtain ⟨P, m, e1, e2, e3, -⟩ := mM x (z a + sl' / 2) (by linarith) y1.le (by linarith)
        (by linarith)
      exact viaAB P m (by rw [e1]; exact x1) (by rw [e2]; linarith) (by rw [e3]; linarith)
        (by rw [e1, e2, e3]; linarith)
    exfalso
    apply zK
    have ed : z d = s - g := by linarith [not_lt.1 abz, not_lt.1 cc, not_lt.1 dd]
    have ec : z c = r - (m1 + z h) / 2 := by
      linarith [not_lt.1 abz, not_lt.1 cc, not_lt.1 dd]
    refine Or.inl (Or.inr ⟨hz, by rw [← hs, ← hg]; exact ed, ?_, by rw [← hms]; exact A',
      by rw [← hm1]; exact B.le, by rw [← hp]; linarith, by rw [← hq]; linarith⟩)
    rw [← hr, ← hm1, ec]; ring
  · -- (C)
    have B' := not_lt.1 B
    have half : (p + q - t + g) / 2 ≤ m1 := c5
    by_cases dd : z d < s - g
    · obtain ⟨P, m, e1, -, -, -, e5⟩ := mS g (t - g - q + g) c4 le_rfl (by linarith)
        (by linarith) le_rfl
      exact viaKd P m (by rw [e1]; exact zg) (by rw [e5]; exact dd) (by rw [e1, e5]; linarith)
    by_cases kc : z h + z c < r
    · obtain ⟨x, x1, x2⟩ := exists_between (lt_min zg (show z h < r - z c by linarith))
      have y1 := x2.trans_le (min_le_left _ _)
      have y2 := x2.trans_le (min_le_right _ _)
      obtain ⟨P, m, e1, -, -, e4, -⟩ := mS x (t - g - q + x) (by linarith) y1.le (by linarith)
        (by linarith) le_rfl
      exact viaKc P m (by rw [e1]; exact x1) (by rw [e4]; linarith) (by rw [e1, e4]; linarith)
    by_cases ka : z h + z a < p
    · obtain ⟨x, x1, x2⟩ := exists_between (lt_min zg (show z h < p - z a by linarith))
      have y1 := x2.trans_le (min_le_left _ _)
      have y2 := x2.trans_le (min_le_right _ _)
      obtain ⟨P, m, e1, e2, -⟩ := mZ x ((lm - p + x) / 2) (by linarith) y1.le (by linarith)
        le_rfl
      exact viaKa P m (by rw [e1]; exact x1) (by rw [e2]; linarith) (by rw [e1, e2]; linarith)
    by_cases kb : z h + z b < q
    · obtain ⟨x, x1, x2⟩ := exists_between (lt_min zg (show z h < q - z b by linarith))
      have y1 := x2.trans_le (min_le_left _ _)
      have y2 := x2.trans_le (min_le_right _ _)
      obtain ⟨P, m, e1, -, e3, -⟩ := mS x (t - g - q + x) (by linarith) y1.le (by linarith)
        (by linarith) le_rfl
      exact viaKb P m (by rw [e1]; exact x1) (by rw [e3]; linarith) (by rw [e1, e3]; linarith)
    have ka' := not_lt.1 ka
    have kb' := not_lt.1 kb
    have kc' := not_lt.1 kc
    by_cases ac2 : z a + 2 * z c < lm
    · obtain ⟨x, x1, x2⟩ := exists_between zg
      obtain ⟨xc, w1, w2⟩ := exists_between (show z c < (lm - z a) / 2 by linarith)
      obtain ⟨P, m, e1, e2, -, e4, -⟩ := mZ x xc (by linarith) x2.le (by linarith) (by linarith)
      exact viaAC P m (by rw [e1]; exact x1) (by rw [e2]; linarith) (by rw [e4]; exact w1)
        (by rw [e1, e2, e4]; linarith)
    have ac2' := not_lt.1 ac2
    by_cases abz : t - g ≤ z a + z b
    · exfalso
      apply zK
      have ed : z d = s - g := by linarith [not_lt.1 dd]
      have ec : z h + z c = r := by linarith [not_lt.1 dd]
      exact Or.inl (Or.inl (Or.inl ⟨hz, by rw [← hs, ← hg]; exact ed,
        by rw [← hr]; exact ec, by rw [← hm1]; exact B', by rw [← hg]; exact zg.le,
        by rw [← hlm]; exact ac2', by rw [← hp]; exact ka', by rw [← hq]; exact kb'⟩))
    have abz' := not_le.1 abz
    by_cases zb : z b < q + g + ((p + r - u) - (p + q - t)) - 2 * z h
    · obtain ⟨x, x1, x2⟩ := exists_between
        (lt_min zg (show z h < (q + g + ((p + r - u) - (p + q - t)) - z b) / 2 by linarith))
      have y1 := x2.trans_le (min_le_left _ _)
      have y2 := x2.trans_le (min_le_right _ _)
      have low : max (z a) (max (lm - 2 * r + 2 * x) (p - x)) < min (t - g - z b) (t - g - q + x) := by
        refine max_lt (lt_min (by linarith) (by linarith))
          (max_lt (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith)))
      obtain ⟨xa, w1, w2⟩ := exists_between low
      have l1 := (le_max_left _ _).trans_lt w1
      have l2 := (le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt w1)
      have l3 := (le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt w1)
      have u1 := w2.trans_le (min_le_left _ _)
      have u2 := w2.trans_le (min_le_right _ _)
      obtain ⟨P, m, e1, e2, e3, -⟩ := mS x xa (by linarith) y1.le l2.le l3.le u2.le
      exact viaAB P m (by rw [e1]; exact x1) (by rw [e2]; exact l1) (by rw [e3]; linarith)
        (by rw [e1, e2, e3]; linarith)
    have zb' := not_lt.1 zb
    have zaU : z a < lm - 2 * r + 2 * z h := by linarith
    by_cases last : z a + 2 * z b + 2 * z h < t + 1 - u - s + 2 * g
    · obtain ⟨x, x1, x2⟩ := exists_between
        (lt_min zg (show z h < (lm - z a) / 2 - z b + t - u + g by linarith))
      have y1 := x2.trans_le (min_le_left _ _)
      have y2 := x2.trans_le (min_le_right _ _)
      have low : max (r - x) (z b + x - t + u - g) < (lm - z a) / 2 :=
        max_lt (by linarith) (by linarith)
      obtain ⟨xc, w1, w2⟩ := exists_between low
      have l1 := (le_max_left _ _).trans_lt w1
      have l2 := (le_max_right _ _).trans_lt w1
      obtain ⟨P, m, e1, e2, e3, e4, -⟩ := mZ x xc (by linarith) y1.le l1.le (by linarith)
      exact viaAB P m (by rw [e1]; exact x1) (by rw [e2]; linarith) (by rw [e3]; linarith)
        (by rw [e1, e2, e3]; linarith)
    exfalso
    apply zK
    have last' := not_lt.1 last
    have ed : z d = s - g := by linarith [not_lt.1 dd]
    have eq : z a + 2 * z c = lm := by linarith [not_lt.1 dd]
    exact Or.inl (Or.inl (Or.inr ⟨hz, by rw [← hs, ← hg]; exact ed, by rw [← hlm]; exact eq,
      by rw [← hm1]; exact B', by rw [← hg]; exact zg.le, by rw [← hr]; exact kc',
      by rw [← hp]; exact ka'⟩))


theorem thrTwo (H : Game v) {h a b c d : Fin 5} (T : TwoBad v h a b c d)
  (h1 : Arm v h (lv v h)) (z : Fin 5 → ℝ) (j : Fin 5) (jh : j ≠ h) (lz : Lev v h (z h))
  (cnd : j = b ∨ j = c ∨ lv v h + Ex v h {h, a, c} ≤ z h) : Thr v h j (z h) := by
  have n := T.nodup
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have N := nums H T
  have nab : [h, a, b].Nodup := by simp [ha, hb, ab]
  have nac : [h, a, c].Nodup := by simp [ha, hc, ac]
  obtain ⟨g2, f3, dD, DeT, DeU, e0, eD, s2b, gp, gq, gr, gs, g1, H3, pl, ql, rl, sl, pu, qu,
    ru, su, tl, tu, ul, uu⟩ := N
  obtain ⟨e, he⟩ : ∃ e, e = Ex v h {h, a, c} := ⟨_, rfl⟩
  have Eab : Ex v h {h, a, b} = 3 * (lv v h - fv v h) := by
    unfold Ex; rw [X_triple h a b nab]; linarith
  have Xab : X v h {h, a, b} = 3 * (lv v h - fv v h) - lv v h := by
    have := Eab; unfold Ex at this; linarith
  have Xac : X v h {h, a, c} = e - lv v h := by rw [he]; unfold Ex; ring
  rw [← he] at DeU e0 eD
  rw [← he] at cnd
  have L := lv_le h _ lz
  refine ⟨lz, h1.mono L, fun U U' cU mU cU' mU' cp => ?_⟩
  have mem : ∀ W : Finset (Fin 5), W.card = 3 → h ∈ W → W ∈ tri h := fun W x y => by
    simp only [tri, Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨⟨Finset.subset_univ _, x⟩, y⟩
  by_cases bU : 0 < Ex v h U
  swap
  · exact Or.inl (lev_of_good (not_lt.1 bU))
  by_cases bU' : 0 < Ex v h U'
  swap
  · exact Or.inr (Or.inl (lev_of_good (not_lt.1 bU')))
  refine Or.inr (Or.inr ?_)
  have f := three_f (v := v) n
  have S : ∑ u ∈ Finset.univ.erase h, v {h, u} - 1 = 3 * fv v h := by unfold fv; ring
  rw [S]
  -- the couple is `hab`, `hac`
  have val : X v h {h, a, b} + X v h {h, a, c} + 3 * fv v h = lv v h + e := by
    rw [Xab, Xac]; ring
  have notbc : j = b ∨ j = c → ¬ Couple h j {h, a, b} {h, a, c} := by
    rintro jj ⟨-, c' | ⟨m1, m2⟩ | ⟨m1, m2⟩⟩
    · have : a ∈ ({h, a, b} : Finset (Fin 5)).erase h := by simp [Ne.symm ha]
      have h2 : a ∈ ({h, a, c} : Finset (Fin 5)).erase h := by simp [Ne.symm ha]
      exact Finset.disjoint_left.1 c' this h2
    · rcases jj with rfl | rfl
      · simp [jh, Ne.symm ab, bc] at m2
      · simp [jh, Ne.symm ac, Ne.symm bc] at m1
    · rcases jj with rfl | rfl
      · exact m1 (by simp)
      · exact m2 (by simp)
  have symm : ∀ x y : Finset (Fin 5), Couple h j x y → Couple h j y x := by
    rintro x y ⟨ne, c' | ⟨m1, m2⟩ | ⟨m1, m2⟩⟩
    · exact ⟨ne.symm, Or.inl c'.symm⟩
    · exact ⟨ne.symm, Or.inr (Or.inl ⟨m2, m1⟩)⟩
    · exact ⟨ne.symm, Or.inr (Or.inr ⟨m2, m1⟩)⟩
  rcases T.only U (mem U cU mU) bU with rfl | rfl <;>
    rcases T.only U' (mem U' cU' mU') bU' with rfl | rfl
  · exact absurd rfl cp.1
  · rcases cnd with q | q | q
    · exact absurd cp (notbc (Or.inl q))
    · exact absurd cp (notbc (Or.inr q))
    · rw [val]; exact q
  · rcases cnd with q | q | q
    · exact absurd (symm _ _ cp) (notbc (Or.inl q))
    · exact absurd (symm _ _ cp) (notbc (Or.inr q))
    · rw [add_comm (X v h {h, a, c}), val]; exact q
  · exact absurd rfl cp.1

/-- `c_h(a) >= L_h` for a two-bad `h` and the partner `a` of the couple. -/
theorem thr_le (H : Game v) {h a b c d : Fin 5} (T : TwoBad v h a b c d) (t : ℝ)
    (ht : Thr v h a t) : lv v h + Ex v h {h, a, c} ≤ t := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have N := nums H T
  have nab : [h, a, b].Nodup := by simp [ha, hb, ab]
  have nac : [h, a, c].Nodup := by simp [ha, hc, ac]
  obtain ⟨g2, f3, dD, DeT, DeU, e0, eD, s2b, gp, gq, gr, gs, g1, H3, pl, ql, rl, sl, pu, qu,
    ru, su, tl, tu, ul, uu⟩ := N
  obtain ⟨e, he⟩ : ∃ e, e = Ex v h {h, a, c} := ⟨_, rfl⟩
  have Eab : Ex v h {h, a, b} = 3 * (lv v h - fv v h) := by
    unfold Ex; rw [X_triple h a b nab]; linarith
  have Xab : X v h {h, a, b} = 3 * (lv v h - fv v h) - lv v h := by
    have := Eab; unfold Ex at this; linarith
  have Xac : X v h {h, a, c} = e - lv v h := by rw [he]; unfold Ex; ring
  rw [← he] at DeU e0 eD
  have notLev : ∀ U : Finset (Fin 5), 0 < Ex v h U → ¬ Lev v h (-X v h U) := by
    intro U q hl
    have := lv_le h _ hl
    unfold Ex at q; linarith
  have cp : Couple h a {h, a, b} {h, a, c} := by
    refine ⟨fun q => ?_, Or.inr (Or.inl ⟨by simp, by simp⟩)⟩
    have : b ∈ ({h, a, c} : Finset (Fin 5)) := by rw [← q]; simp
    simp [Ne.symm hb, Ne.symm ab, bc] at this
  have card : ∀ x y : Fin 5, [h, x, y].Nodup → ({h, x, y} : Finset (Fin 5)).card = 3 := by
    intro x y q
    have := tri_mem h x y q
    simp only [tri, Finset.mem_filter, Finset.mem_powersetCard] at this
    exact this.1.2
  rcases ht.couples {h, a, b} {h, a, c} (card a b nab) (by simp) (card a c nac) (by simp) cp
    with q | q | q
  · exact absurd q (notLev _ T.bab)
  · exact absurd q (notLev _ T.bac)
  · have S : ∑ u ∈ Finset.univ.erase h, v {h, u} - 1 = 3 * fv v h := by unfold fv; ring
    rw [S, Xab, Xac] at q
    rw [← he]; linarith

/-- `L_h = v(hab) + v(hac) + v(hd) - v(ha) - 1`. -/
theorem sum_L (H : Game v) {h a b c d : Fin 5} (T : TwoBad v h a b c d) :
    lv v h + Ex v h {h, a, c} =
      v {h, a, b} + v {h, a, c} + v {h, d} - v {h, a} - 1 := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have N := nums H T
  have nab : [h, a, b].Nodup := by simp [ha, hb, ab]
  have nac : [h, a, c].Nodup := by simp [ha, hc, ac]
  obtain ⟨g2, f3, dD, DeT, DeU, e0, eD, s2b, gp, gq, gr, gs, g1, H3, pl, ql, rl, sl, pu, qu,
    ru, su, tl, tu, ul, uu⟩ := N
  obtain ⟨e, he⟩ : ∃ e, e = Ex v h {h, a, c} := ⟨_, rfl⟩
  have Eab : Ex v h {h, a, b} = 3 * (lv v h - fv v h) := by
    unfold Ex; rw [X_triple h a b nab]; linarith
  have Xab : X v h {h, a, b} = 3 * (lv v h - fv v h) - lv v h := by
    have := Eab; unfold Ex at this; linarith
  have Xac : X v h {h, a, c} = e - lv v h := by rw [he]; unfold Ex; ring
  rw [← he] at DeU e0 eD
  have f := three_f (v := v) n
  have x1 := X_triple (v := v) h a b nab
  have x2 := X_triple (v := v) h a c nac
  rw [← he]; linarith

/-- A point of `W` with `al = 0` and `x_h = y`. -/
theorem wpt (H : Game v) {h a b c d : Fin 5} (T : TwoBad v h a b c d) (y : ℝ)
    (y0 : lv v h ≤ y) (y1 : y ≤ lv v h + Ex v h {h, a, c}) :
    ∃ P ∈ PW v h a b c d, P h = y ∧ P a = v {h, a} - y ∧ P d = v {h, d} - y := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have N := nums H T
  have nab : [h, a, b].Nodup := by simp [ha, hb, ab]
  have nac : [h, a, c].Nodup := by simp [ha, hc, ac]
  obtain ⟨g2, f3, dD, DeT, DeU, e0, eD, s2b, gp, gq, gr, gs, g1, H3, pl, ql, rl, sl, pu, qu,
    ru, su, tl, tu, ul, uu⟩ := N
  obtain ⟨e, he⟩ : ∃ e, e = Ex v h {h, a, c} := ⟨_, rfl⟩
  have Eab : Ex v h {h, a, b} = 3 * (lv v h - fv v h) := by
    unfold Ex; rw [X_triple h a b nab]; linarith
  have Xab : X v h {h, a, b} = 3 * (lv v h - fv v h) - lv v h := by
    have := Eab; unfold Ex at this; linarith
  have Xac : X v h {h, a, c} = e - lv v h := by rw [he]; unfold Ex; ring
  rw [← he] at DeU e0 eD
  have mW : ∀ k al : ℝ, 0 ≤ k → k ≤ e → 0 ≤ al → al ≤ e - k →
      ∃ P ∈ PW v h a b c d, P h = lv v h + k ∧ P a = v {h, a} + al - (lv v h + k) ∧
        P b = v {h, b} + (3 * (lv v h - fv v h) + (3 * k - e - al) / 2) - (lv v h + k) ∧
        P c = v {h, c} + (3 * k + e - al) / 2 - (lv v h + k) ∧
        P d = v {h, d} - (lv v h + k) := by
    intro k al k0 ke al0 ale
    obtain ⟨e1, e2, e3, e4, e5⟩ := pt_vals n (lv v h + k) (v {h, a} + al - (lv v h + k))
      (v {h, b} + (3 * (lv v h - fv v h) + (3 * k - e - al) / 2) - (lv v h + k))
      (v {h, c} + (3 * k + e - al) / 2 - (lv v h + k)) (v {h, d} - (lv v h + k))
    have lv0 : 0 ≤ lv v h := by linarith
    refine ⟨_, ⟨imp_of H n _ (by rw [e1, e2, e3, e4, e5]; linarith)
      (by rw [e1]; linarith) (by rw [e2]; linarith) (by rw [e3]; linarith)
      (by rw [e4]; linarith) (by rw [e5]; linarith), k, al, k0, by rw [← he]; exact ke, al0,
      by rw [← he]; exact ale, e1, by rw [e5, e1], by rw [e2, e1], by rw [e3, e1, ← he],
      by rw [e4, e1, ← he]⟩, e1, e2, e3, e4, e5⟩
  obtain ⟨P, m, e1, e2, -, -, e5⟩ := mW (y - lv v h) 0 (by linarith) (by linarith) le_rfl
    (by linarith)
  exact ⟨P, m, by rw [e1]; ring, by rw [e2]; ring, by rw [e5]; ring⟩

/-- [J.6], Case 1: the triple of `h` is unsafe through the couple and `h` has the larger `u`. -/
theorem wb2 (H : Game v) {h a b c d : Fin 5} (T : TwoBad v h a b c d) (z : Fin 5 → ℝ)
    (hz : z ∈ VNM.imputations v) (P2 : ∀ p q : Fin 5, p ≠ q → v {p, q} ≤ z p + z q)
    (lz : Lev v h (z h))
    (lt : z h - lv v h + (z h + z a - v {h, a}) < Ex v h {h, a, c})
    (cut : v {a, d} + z h ≤ z a + v {h, d}) (zK : z ∉ WC v h a b c d) :
    ∃ x ∈ WC v h a b c d, VNM.Dominates v x z := by
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have N := nums H T
  have nab : [h, a, b].Nodup := by simp [ha, hb, ab]
  have nac : [h, a, c].Nodup := by simp [ha, hc, ac]
  obtain ⟨g2, f3, dD, DeT, DeU, e0, eD, s2b, gp, gq, gr, gs, g1, H3, pl, ql, rl, sl, pu, qu,
    ru, su, tl, tu, ul, uu⟩ := N
  obtain ⟨e, he⟩ : ∃ e, e = Ex v h {h, a, c} := ⟨_, rfl⟩
  have Eab : Ex v h {h, a, b} = 3 * (lv v h - fv v h) := by
    unfold Ex; rw [X_triple h a b nab]; linarith
  have Xab : X v h {h, a, b} = 3 * (lv v h - fv v h) - lv v h := by
    have := Eab; unfold Ex at this; linarith
  have Xac : X v h {h, a, c} = e - lv v h := by rw [he]; unfold Ex; ring
  rw [← he] at DeU e0 eD
  have z0 : ∀ i, 0 ≤ z i := fun i => by have := hz.2 i; rwa [H.single] at this
  have zs : z h + z a + z b + z c + z d = 1 := by rw [← sum5 z n, hz.1, H.univ]
  have L := lv_le h _ lz
  rw [← he] at lt
  have mW : ∀ k al : ℝ, 0 ≤ k → k ≤ e → 0 ≤ al → al ≤ e - k →
      ∃ P ∈ PW v h a b c d, P h = lv v h + k ∧ P a = v {h, a} + al - (lv v h + k) ∧
        P b = v {h, b} + (3 * (lv v h - fv v h) + (3 * k - e - al) / 2) - (lv v h + k) ∧
        P c = v {h, c} + (3 * k + e - al) / 2 - (lv v h + k) ∧
        P d = v {h, d} - (lv v h + k) := by
    intro k al k0 ke al0 ale
    obtain ⟨e1, e2, e3, e4, e5⟩ := pt_vals n (lv v h + k) (v {h, a} + al - (lv v h + k))
      (v {h, b} + (3 * (lv v h - fv v h) + (3 * k - e - al) / 2) - (lv v h + k))
      (v {h, c} + (3 * k + e - al) / 2 - (lv v h + k)) (v {h, d} - (lv v h + k))
    have lv0 : 0 ≤ lv v h := by linarith
    refine ⟨_, ⟨imp_of H n _ (by rw [e1, e2, e3, e4, e5]; linarith)
      (by rw [e1]; linarith) (by rw [e2]; linarith) (by rw [e3]; linarith)
      (by rw [e4]; linarith) (by rw [e5]; linarith), k, al, k0, by rw [← he]; exact ke, al0,
      by rw [← he]; exact ale, e1, by rw [e5, e1], by rw [e2, e1], by rw [e3, e1, ← he],
      by rw [e4, e1, ← he]⟩, e1, e2, e3, e4, e5⟩
  obtain ⟨k0, hk0⟩ : ∃ w, w = z h - lv v h := ⟨_, rfl⟩
  obtain ⟨sa, hsa⟩ : ∃ w, w = z h + z a - v {h, a} := ⟨_, rfl⟩
  obtain ⟨sb, hsb⟩ : ∃ w, w = z h + z b - v {h, b} := ⟨_, rfl⟩
  obtain ⟨sc, hsc⟩ : ∃ w, w = z h + z c - v {h, c} := ⟨_, rfl⟩
  obtain ⟨sd, hsd⟩ : ∃ w, w = z h + z d - v {h, d} := ⟨_, rfl⟩
  have sa0 : 0 ≤ sa := by rw [hsa]; linarith [P2 h a ha]
  have sb0 : 0 ≤ sb := by rw [hsb]; linarith [P2 h b hb]
  have sc0 : 0 ≤ sc := by rw [hsc]; linarith [P2 h c hc]
  have sd0 : 0 ≤ sd := by rw [hsd]; linarith [P2 h d hd]
  have k00 : 0 ≤ k0 := by linarith
  have lt' : k0 + sa < e := by rw [hk0, hsa]; exact lt
  have total : sa + sb + sc + sd = 3 * (lv v h - fv v h) + 3 * k0 := by linarith
  obtain ⟨Bb, hBb⟩ : ∃ w, w = 3 * (lv v h - fv v h) + (3 * k0 - e - sa) / 2 - sb := ⟨_, rfl⟩
  obtain ⟨Bc, hBc⟩ : ∃ w, w = (3 * k0 + e - sa) / 2 - sc := ⟨_, rfl⟩
  have sumB : Bb + Bc = sd := by linarith
  have pos : ∀ B : ℝ, 0 < B → ∃ eta : ℝ, 0 < eta ∧ 3 * eta ≤ e - k0 - sa ∧ 3 * eta < B := by
    intro B B0
    obtain ⟨y, y1, y2⟩ := exists_between
      (lt_min (show (0:ℝ) < (e - k0 - sa) / 3 by linarith) (show (0:ℝ) < B / 3 by linarith))
    have a1 := y2.trans_le (min_le_left _ _)
    have a2 := y2.trans_le (min_le_right _ _)
    exact ⟨y, y1, by linarith, by linarith⟩
  have inW : ∀ (P : Fin 5 → ℝ) (eta : ℝ), P ∈ PW v h a b c d → P h = lv v h + (k0 + eta) →
      P a = v {h, a} + (sa + 2 * eta) - (lv v h + (k0 + eta)) →
      P d = v {h, d} - (lv v h + (k0 + eta)) → P ∈ WC v h a b c d := by
    intro P eta m e1 e2 e5
    exact ⟨m, show v {a, d} ≤ P a + P d by rw [e2, e5]; linarith⟩
  by_cases pb : 0 < Bb
  · obtain ⟨eta, eta0, eta1, eta2⟩ := pos Bb pb
    obtain ⟨P, m, e1, e2, e3, -, e5⟩ := mW (k0 + eta) (sa + 2 * eta) (by linarith)
      (by linarith) (by linarith) (by linarith)
    refine ⟨P, inW P eta m e1 e2 e5, dom_triple nab ?_ ?_ ?_ ?_⟩
    · rw [e1, e2, e3]; linarith
    · rw [e1]; linarith
    · rw [e2]; linarith
    · rw [e3]; linarith
  by_cases pc : 0 < Bc
  · obtain ⟨eta, eta0, eta1, eta2⟩ := pos Bc pc
    obtain ⟨P, m, e1, e2, -, e4, e5⟩ := mW (k0 + eta) (sa + 2 * eta) (by linarith)
      (by linarith) (by linarith) (by linarith)
    refine ⟨P, inW P eta m e1 e2 e5, dom_triple nac ?_ ?_ ?_ ?_⟩
    · rw [e1, e2, e4]; linarith
    · rw [e1]; linarith
    · rw [e2]; linarith
    · rw [e4]; linarith
  exfalso
  apply zK
  have eb : Bb = 0 := by linarith [not_lt.1 pb, not_lt.1 pc]
  have ec : Bc = 0 := by linarith [not_lt.1 pb, not_lt.1 pc]
  have ed : sd = 0 := by linarith
  refine ⟨⟨hz, k0, sa, k00, by rw [← he]; linarith, sa0,
    by rw [← he]; linarith, by linarith, by linarith, by linarith, ?_, ?_⟩,
    show v {a, d} ≤ z a + z d by linarith [P2 a d ad]⟩
  · rw [← he]; linarith
  · rw [← he]; linarith

/-! ## The properties of a joint player -/

/-- `Props` with the threshold `Th` of the pair `hj` as a parameter; (B1) may use that the partner
is at its level. -/
structure PropsT (v : Finset (Fin 5) → ℝ) (h : Fin 5) (Kh : Set (Fin 5 → ℝ))
    (Th : Fin 5 → ℝ → Prop) : Prop where
  L : ∀ z ∈ VNM.imputations v, z ∉ Kh → z ∉ VNM.core v → ¬ Lev v h (z h) →
    ∃ x ∈ Kh ∪ VNM.core v, VNM.Dominates v x z
  B1 : ∀ j : Fin 5, j ≠ h → ∀ z ∈ VNM.imputations v, z ∉ Kh → z ∉ VNM.core v →
    z h + z j < v {h, j} → Lev v h (z h) → Lev v j (z j) → ¬ Th j (z h) →
    ∃ x ∈ Kh ∪ VNM.core v, VNM.Dominates v x z
  B2 : ∀ S : Finset (Fin 5), S.card = 3 → h ∈ S → ∀ z ∈ VNM.imputations v, z ∉ Kh →
    z ∉ VNM.core v → (∀ p q : Fin 5, p ≠ q → v {p, q} ≤ z p + z q) → (∀ i, Lev v i (z i)) →
    ∑ i ∈ S, z i < v S → ¬ Safe v h S z → ∃ x ∈ Kh ∪ VNM.core v, VNM.Dominates v x z
  B3 : ∀ t : Fin 5, h ≠ t → ∀ z ∈ VNM.imputations v, z ∉ Kh → z ∉ VNM.core v →
    (∀ i, Lev v i (z i)) → (∀ p q : Fin 5, p ≠ q → v {p, q} ≤ z p + z q) →
    (∀ a b c : Fin 5, [a, b, c].Nodup → v {a, b, c} ≤ z a + z b + z c) →
    ∑ i ∈ Finset.univ.erase t, z i < v (Finset.univ.erase t) →
    z h < v {t, h} - (1 - v (Finset.univ.erase t)) → ∃ x ∈ Kh ∪ VNM.core v, VNM.Dominates v x z

/-- The other players' labels are the same up to order. -/
theorem same_pair {p q b c b' c' d : Fin 5} (n : [p, q, b, c, d].Nodup)
    (n' : [q, p, b', c', d].Nodup) : (b' = b ∧ c' = c) ∨ (b' = c ∧ c' = b) := by
  have m : ∀ x : Fin 5, x ∈ ({p, q, b, c, d} : Finset (Fin 5)) := fun x =>
    univ5 n ▸ Finset.mem_univ x
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n'
  obtain ⟨⟨-, qb, qc, -⟩, ⟨pb, pc, -⟩, ⟨bc', bd'⟩, cd'⟩ := n'
  have k : ∀ x : Fin 5, q ≠ x → p ≠ x → x ≠ d → x = b ∨ x = c := by
    intro x h1 h2 h3
    have := m x
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with r | r | r | r | r
    · exact absurd r.symm h2
    · exact absurd r.symm h1
    · exact Or.inl r
    · exact Or.inr r
    · exact absurd r h3
  rcases k b' qb pb bd' with r | r <;> rcases k c' qc pc cd' with s | s
  · exact absurd (r.trans s.symm) bc'
  · exact Or.inl ⟨r, s⟩
  · exact Or.inr ⟨r, s⟩
  · exact absurd (r.trans s.symm) bc'

set_option maxHeartbeats 4000000 in
/-- (L), (B1), (B2), (B3) for one player `h` of a joint couple, with the joint set.  The pair with
the fifth player `d` is left to Lemma P. -/
theorem propsJ (H : Game v) {h a b c b' c' d : Fin 5} (T : TwoBad v h a b c d)
    (T' : TwoBad v a h b' c' d) (h1 : ∀ i, Arm v i (lv v i))
    (J0 : v {h, a} < (lv v h + Ex v h {h, a, c}) + (lv v a + Ex v a {a, h, c'}))
    (K : Set (Fin 5 → ℝ)) (s1 : WC v h a b c d ⊆ K) (s2 : WC v a h b' c' d ⊆ K)
    (s3 : Low v h a b c d ⊆ K) :
    PropsT v h K (fun j t => Thr v h j t ∨ j = d) := by
  have SL := sum_L H T
  have SL' := sum_L H T'
  have tw : v {a, h, b'} + v {a, h, c'} = v {h, a, b} + v {h, a, c} := by
    have c1 : ∀ x : Fin 5, ({a, h, x} : Finset (Fin 5)) = {h, a, x} := fun x =>
      Finset.insert_comm a h {x}
    rcases same_pair T.nodup T'.nodup with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [c1, c1]
    · rw [c1, c1, add_comm]
  have qp : ({a, h} : Finset (Fin 5)) = {h, a} := Finset.pair_comm a h
  rw [qp] at SL'
  have W1 := wpt H T
  have W2 := wpt H T'
  have TL := thrTwo H T (h1 h)
  have TL' := thr_le H T'
  have B2a := wb2 H T
  have B2b := wb2 H T'
  have low := lower_Low H T
  have n := T.nodup
  have n0 := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n0
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := n0
  have N := nums H T
  have nab : [h, a, b].Nodup := by simp [ha, hb, ab]
  have nac : [h, a, c].Nodup := by simp [ha, hc, ac]
  obtain ⟨g2, f3, dD, DeT, DeU, e0, eD, s2b, gp, gq, gr, gs, g1, H3, pl, ql, rl, sl, pu, qu,
    ru, su, tl, tu, ul, uu⟩ := N
  obtain ⟨e, he⟩ : ∃ e, e = Ex v h {h, a, c} := ⟨_, rfl⟩
  have Eab : Ex v h {h, a, b} = 3 * (lv v h - fv v h) := by
    unfold Ex; rw [X_triple h a b nab]; linarith
  have Xab : X v h {h, a, b} = 3 * (lv v h - fv v h) - lv v h := by
    have := Eab; unfold Ex at this; linarith
  have Xac : X v h {h, a, c} = e - lv v h := by rw [he]; unfold Ex; ring
  rw [← he] at DeU e0 eD
  have pd : h ≠ d := hd
  refine ⟨fun z hz zK _ nl => ?_, ?_, ?_, ?_⟩
  · obtain ⟨x, hx, dm⟩ := low z hz (fun a' => zK (s3 a')) nl
    exact ⟨x, hx.elim (fun m => Or.inl (s3 m)) Or.inr, dm⟩
  · -- (B1)
    intro j jp z hz _ _ zj lz lj nt
    have nt1 : ¬ Thr v h j (z h) := fun a' => nt (Or.inl a')
    have jd : j ≠ d := fun a' => nt (Or.inr a')
    have jb : j ≠ b := fun a' => nt1 (TL z j jp lz (Or.inl a'))
    have jc : j ≠ c := fun a' => nt1 (TL z j jp lz (Or.inr (Or.inl a')))
    have ze : z h < lv v h + Ex v h {h, a, c} :=
      not_le.1 fun a' => nt1 (TL z j jp lz (Or.inr (Or.inr a')))
    have m : j ∈ ({h, a, b, c, d} : Finset (Fin 5)) := univ5 n ▸ Finset.mem_univ j
    simp only [Finset.mem_insert, Finset.mem_singleton] at m
    have jq : j = a := by
      rcases m with r | r | r | r | r
      · exact absurd r jp
      · exact r
      · exact absurd r jb
      · exact absurd r jc
      · exact absurd r jd
    rw [jq] at zj lj
    have L := lv_le h _ lz
    have Lq := lv_le a _ lj
    have usep : ∀ y : ℝ, z h < y → y < v {h, a} - z a → y ≤ lv v h + Ex v h {h, a, c} →
        y ≤ (v {h, a} + v {h, d} - v {a, d}) / 2 → ∃ x ∈ K ∪ VNM.core v, VNM.Dominates v x z := by
      intro y y1 y2 y3 y4
      obtain ⟨P, m, e1, e2, e5⟩ := W1 y (by linarith) y3
      have mc : P ∈ WC v h a b c d := ⟨m, show v {a, d} ≤ P a + P d by rw [e2, e5]; linarith⟩
      exact ⟨P, Or.inl (s1 mc), dom_pair ha (by rw [e1, e2]; linarith) (by rw [e1]; linarith)
        (by rw [e2]; linarith)⟩
    have useq : ∀ y : ℝ, z a < y → y < v {h, a} - z h → y ≤ lv v a + Ex v a {a, h, c'} →
        y ≤ (v {h, a} + v {a, d} - v {h, d}) / 2 → ∃ x ∈ K ∪ VNM.core v, VNM.Dominates v x z := by
      intro y y1 y2 y3 y4
      obtain ⟨P, m, e1, e2, e5⟩ := W2 y (by linarith) y3
      rw [qp] at e2
      have mc : P ∈ WC v a h b' c' d := ⟨m, show v {h, d} ≤ P h + P d by rw [e2, e5]; linarith⟩
      refine ⟨P, Or.inl (s2 mc), dom_pair (Ne.symm ha) ?_ (by rw [e1]; linarith)
        (by rw [e2]; linarith)⟩
      rw [qp, e1, e2]; linarith
    by_cases tq : Thr v a h (z a)
    · have zq := TL' (z a) tq
      obtain ⟨y, y1, y2⟩ := exists_between
        (lt_min (show z h < v {h, a} - z a by linarith) ze)
      have a1 := y2.trans_le (min_le_left _ _)
      have a2 := y2.trans_le (min_le_right _ _)
      exact usep y y1 a1 a2.le (by linarith)
    · have zq : z a < lv v a + Ex v a {a, h, c'} := by
        refine not_le.1 fun a' => tq (thrTwo H T' (h1 a) z h ha lj (Or.inr (Or.inr a')))
      obtain ⟨y, y1, y2⟩ := exists_between
        (show max (z h) (v {h, a} - (lv v a + Ex v a {a, h, c'})) <
            min (v {h, a} - z a) (lv v h + Ex v h {h, a, c}) from
          max_lt (lt_min (by linarith) ze) (lt_min (by linarith) (by linarith)))
      have b1 := (le_max_left _ _).trans_lt y1
      have b2 := (le_max_right _ _).trans_lt y1
      have a1 := y2.trans_le (min_le_left _ _)
      have a2 := y2.trans_le (min_le_right _ _)
      by_cases c1 : y ≤ (v {h, a} + v {h, d} - v {a, d}) / 2
      · exact usep y b1 a1 a2.le c1
      · exact useq (v {h, a} - y) (by linarith) (by linarith) (by linarith) (by linarith)
  · -- (B2)
    intro S Sc hS z hz zK _ P2 lz _ ns
    have z0 : ∀ i, 0 ≤ z i := fun i => by have := hz.2 i; rwa [H.single] at this
    have zs : z h + z a + z b + z c + z d = 1 := by rw [← sum5 z n, hz.1, H.univ]
    have L := lv_le h _ (lz h)
    have uns : (S = {h, a, b} ∨ S = {h, a, c}) ∧ z h - lv v h + (z h + z a - v {h, a}) < e := by
      by_contra cn
      apply ns
      have tm : ∀ x y : Fin 5, [h, x, y].Nodup → ({h, x, y} : Finset (Fin 5)) ∈ tri h :=
        fun x y => tri_mem h x y
      have d0 : fv v h ≤ lv v h := le_max_left _ _
      have le1 : ∀ U ∈ tri h, Ex v h U ≤ 3 * (lv v h - fv v h) := by
        intro U hU
        by_cases w1 : 0 < Ex v h U
        · rcases T.only U hU w1 with r | r
          · rw [r, Eab]
          · rw [r, ← he]; exact eD
        · linarith [not_lt.1 w1]
      have good : ∀ U ∈ tri h, ∀ U' ∈ tri h, ¬ (0 < Ex v h U ∧ 0 < Ex v h U') →
          Ex v h U + Ex v h U' ≤ 3 * (lv v h - fv v h) := by
        intro U hU U' hU' nb
        by_cases w1 : 0 < Ex v h U
        · have : Ex v h U' ≤ 0 := not_lt.1 fun w2 => nb ⟨w1, w2⟩
          linarith [le1 U hU]
        · linarith [le1 U' hU', not_lt.1 w1]
      have both : ∀ U ∈ tri h, ∀ U' ∈ tri h, U ≠ U' → 0 < Ex v h U → 0 < Ex v h U' →
          (U = {h, a, b} ∧ U' = {h, a, c}) ∨ (U = {h, a, c} ∧ U' = {h, a, b}) := by
        intro U hU U' hU' ne w1 w2
        rcases T.only U hU w1 with r | r <;> rcases T.only U' hU' w2 with r' | r'
        · exact absurd (r.trans r'.symm) ne
        · exact Or.inl ⟨r, r'⟩
        · exact Or.inr ⟨r, r'⟩
        · exact absurd (r.trans r'.symm) ne
      have aab : a ∈ ({h, a, b} : Finset (Fin 5)) := by simp
      have aac : a ∈ ({h, a, c} : Finset (Fin 5)) := by simp
      refine safe_of_excess (h1 h) z (lz h) S Sc hS (fun j k x o nn Se => ?_)
        (fun j k x o nn Se => ?_) (fun j k x o nn Se => ?_)
      all_goals
        have nn0 := nn
        simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
          not_false_eq_true, and_true] at nn0
        obtain ⟨⟨hj, hk, hx, ho⟩, ⟨jk, jx, jo⟩, ⟨kx, ko⟩, xo⟩ := nn0
      · have m1 := tm j k (by simp [hj, hk, jk])
        have m2 := tm x o (by simp [hx, ho, xo])
        have := good _ m1 _ m2 fun ⟨w1, w2⟩ => by
          have ne : ({h, j, k} : Finset (Fin 5)) ≠ {h, x, o} := by
            intro c'
            have : j ∈ ({h, x, o} : Finset (Fin 5)) := by rw [← c']; simp
            simp [Ne.symm hj, jx, jo] at this
          have am : a ∈ ({h, j, k} : Finset (Fin 5)) ∧ a ∈ ({h, x, o} : Finset (Fin 5)) := by
            rcases both _ m1 _ m2 ne w1 w2 with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> rw [r1, r2]
            · exact ⟨aab, aac⟩
            · exact ⟨aac, aab⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, Ne.symm ha, false_or] at am
          rcases am with ⟨r1 | r1, r2 | r2⟩
          · exact jx (r1.symm.trans r2)
          · exact jo (r1.symm.trans r2)
          · exact kx (r1.symm.trans r2)
          · exact ko (r1.symm.trans r2)
        linarith
      · have m1 := tm j k (by simp [hj, hk, jk])
        have m2 := tm j o (by simp [hj, ho, jo])
        have P := P2 h j hj
        by_cases w1 : 0 < Ex v h {h, j, k} ∧ 0 < Ex v h {h, j, o}
        swap
        · have := good _ m1 _ m2 w1
          linarith
        have ne : ({h, j, k} : Finset (Fin 5)) ≠ {h, j, o} := by
          intro c'
          have : k ∈ ({h, j, o} : Finset (Fin 5)) := by rw [← c']; simp
          simp [Ne.symm hk, Ne.symm jk, ko] at this
        have cases := both _ m1 _ m2 ne w1.1 w1.2
        have am : a ∈ ({h, j, k} : Finset (Fin 5)) ∧ a ∈ ({h, j, o} : Finset (Fin 5)) := by
          rcases cases with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> rw [r1, r2]
          · exact ⟨aab, aac⟩
          · exact ⟨aac, aab⟩
        have aj : a = j := by
          simp only [Finset.mem_insert, Finset.mem_singleton, Ne.symm ha, false_or] at am
          rcases am with ⟨r1 | r1, r2 | r2⟩
          · exact r1
          · exact r1
          · exact r2
          · exact absurd (r1.symm.trans r2) ko
        have Sm : S = {h, a, b} ∨ S = {h, a, c} := by
          rcases cases with ⟨r1, -⟩ | ⟨r1, -⟩
          · exact Or.inl (Se.trans r1)
          · exact Or.inr (Se.trans r1)
        have big : e ≤ z h - lv v h + (z h + z a - v {h, a}) :=
          not_lt.1 fun c' => cn ⟨Sm, c'⟩
        have sumE : Ex v h {h, j, k} + Ex v h {h, j, o} = 3 * (lv v h - fv v h) + e := by
          rcases cases with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> rw [r1, r2, Eab, ← he]
          ring
        rw [sumE, ← aj]; linarith
      · have m1 := tm j x (by simp [hj, hx, jx])
        have m2 := tm k o (by simp [hk, ho, ko])
        have := good _ m1 _ m2 fun ⟨w1, w2⟩ => by
          have ne : ({h, j, x} : Finset (Fin 5)) ≠ {h, k, o} := by
            intro c'
            have : j ∈ ({h, k, o} : Finset (Fin 5)) := by rw [← c']; simp
            simp [Ne.symm hj, jk, jo] at this
          have am : a ∈ ({h, j, x} : Finset (Fin 5)) ∧ a ∈ ({h, k, o} : Finset (Fin 5)) := by
            rcases both _ m1 _ m2 ne w1 w2 with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> rw [r1, r2]
            · exact ⟨aab, aac⟩
            · exact ⟨aac, aab⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, Ne.symm ha, false_or] at am
          rcases am with ⟨r1 | r1, r2 | r2⟩
          · exact jk (r1.symm.trans r2)
          · exact jo (r1.symm.trans r2)
          · exact kx (r2.symm.trans r1)
          · exact xo (r1.symm.trans r2)
        linarith
    obtain ⟨-, lt⟩ := uns
    by_cases cdir : v {a, d} + z h ≤ z a + v {h, d}
    · obtain ⟨x, hx, dm⟩ := B2a z hz P2 (lz h) (by rw [← he]; exact lt) cdir
        (fun a' => zK (s1 a'))
      exact ⟨x, Or.inl (s1 hx), dm⟩
    · have cd' := not_le.1 cdir
      obtain ⟨x, hx, dm⟩ := B2b z hz P2 (lz a)
        (by rw [qp, add_comm (z a) (z h)]; linarith) (by linarith) (fun a' => zK (s2 a'))
      exact ⟨x, Or.inl (s2 hx), dm⟩
  · -- (B3)
    intro t th z _ _ _ lz _ _ _ a'
    have a1 := h1 h t th.symm
    have L := lv_le h _ (lz h)
    rw [Finset.pair_comm] at a'
    linarith

theorem gluingT (H : Game v) (h5 : ∀ p q : Fin 5, p ≠ q → Pn v p q ≤ v {p, q})
    (Th : Fin 5 → Fin 5 → ℝ → Prop)
    (hP : ∀ (p q : Fin 5) (z : Fin 5 → ℝ), p ≠ q → Lev v p (z p) → Lev v q (z q) → Th p q (z p) →
      Th q p (z q) → z p + z q < v {p, q} → ∃ x ∈ VNM.core v, VNM.Dominates v x z)
    (K : Set (Fin 5 → ℝ)) (Kh : Fin 5 → Set (Fin 5 → ℝ))
    (hcore : VNM.core v ⊆ K) (hKh : ∀ h, Kh h ⊆ K)
    (L : ∀ h : Fin 5, ∀ z ∈ VNM.imputations v, z ∉ K → ¬ Lev v h (z h) →
      ∃ x ∈ Kh h ∪ VNM.core v, VNM.Dominates v x z)
    (B1 : ∀ h j : Fin 5, j ≠ h → ∀ z ∈ VNM.imputations v, z ∉ K → z h + z j < v {h, j} →
      Lev v h (z h) → Lev v j (z j) → ¬ Th h j (z h) → ∃ x ∈ Kh h ∪ VNM.core v, VNM.Dominates v x z)
    (B2 : ∀ h : Fin 5, ∀ S : Finset (Fin 5), S.card = 3 → h ∈ S → ∀ z ∈ VNM.imputations v, z ∉ K →
      (∀ p q : Fin 5, p ≠ q → v {p, q} ≤ z p + z q) → (∀ i, Lev v i (z i)) →
      ∑ i ∈ S, z i < v S → ¬ Safe v h S z → ∃ x ∈ Kh h ∪ VNM.core v, VNM.Dominates v x z)
    (B3 : ∀ h t : Fin 5, h ≠ t → ∀ z ∈ VNM.imputations v, z ∉ K → (∀ i, Lev v i (z i)) →
      (∀ p q : Fin 5, p ≠ q → v {p, q} ≤ z p + z q) →
      (∀ a b c : Fin 5, [a, b, c].Nodup → v {a, b, c} ≤ z a + z b + z c) →
      ∑ i ∈ Finset.univ.erase t, z i < v (Finset.univ.erase t) →
      z h < v {t, h} - (1 - v (Finset.univ.erase t)) → ∃ x ∈ K, VNM.Dominates v x z) :
    ∀ z ∈ VNM.imputations v, z ∉ K → ∃ x ∈ K, VNM.Dominates v x z := by
  intro z hz hzK
  have inK : ∀ h, (∃ x ∈ Kh h ∪ VNM.core v, VNM.Dominates v x z) →
      ∃ x ∈ K, VNM.Dominates v x z := by
    rintro h ⟨x, hx, d⟩
    exact ⟨x, hx.elim (fun a => hKh h a) (fun a => hcore a), d⟩
  have ofCore : (∃ x ∈ VNM.core v, VNM.Dominates v x z) → ∃ x ∈ K, VNM.Dominates v x z :=
    fun ⟨x, hx, d⟩ => ⟨x, hcore hx, d⟩
  by_cases c1 : ∃ h, ¬ Lev v h (z h)
  · obtain ⟨h, hh⟩ := c1
    exact inK h (L h z hz hzK hh)
  have lv' : ∀ i, Lev v i (z i) := fun i => by_contra fun c => c1 ⟨i, c⟩
  by_cases c2 : ∃ p q : Fin 5, p ≠ q ∧ z p + z q < v {p, q}
  · obtain ⟨p, q, hpq, hlt⟩ := c2
    by_cases tp : Th p q (z p)
    · by_cases tq : Th q p (z q)
      · exact ofCore (hP p q z hpq (lv' p) (lv' q) tp tq hlt)
      · refine inK q (B1 q p hpq z hz hzK ?_ (lv' q) (lv' p) tq)
        rw [Finset.pair_comm, add_comm]; exact hlt
    · exact inK p (B1 p q (Ne.symm hpq) z hz hzK hlt (lv' p) (lv' q) tp)
  have P2 : ∀ p q : Fin 5, p ≠ q → v {p, q} ≤ z p + z q := fun p q h =>
    not_lt.1 fun c => c2 ⟨p, q, h, c⟩
  by_cases c3 : ∃ a b c : Fin 5, [a, b, c].Nodup ∧ z a + z b + z c < v {a, b, c}
  · obtain ⟨a, b, c, hn, hlt⟩ := c3
    have n := hn
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil] at n
    have card : ({a, b, c} : Finset (Fin 5)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [n.1.1, n.1.2.1]), Finset.card_pair n.2.1.1]
    have lt : ∑ i ∈ ({a, b, c} : Finset (Fin 5)), z i < v {a, b, c} := by
      rw [sum3 z a b c hn]; exact hlt
    by_cases safe : ∀ h ∈ ({a, b, c} : Finset (Fin 5)), Safe v h {a, b, c} z
    · exact ofCore (lemmaS H z a b c hn (safe a (by simp)) (safe b (by simp)) (safe c (by simp))
        (P2 _ _ n.1.1) (P2 _ _ n.1.2.1) (P2 _ _ n.2.1.1) h5 hlt)
    · obtain ⟨h, hh⟩ := not_forall.1 safe
      obtain ⟨hS, ns⟩ := Classical.not_imp.1 hh
      exact inK h (B2 h _ card hS z hz hzK P2 lv' lt ns)
  have P3 : ∀ a b c : Fin 5, [a, b, c].Nodup → v {a, b, c} ≤ z a + z b + z c := fun a b c h =>
    not_lt.1 fun d => c3 ⟨a, b, c, h, d⟩
  by_cases c4 : ∃ t : Fin 5, ∑ i ∈ Finset.univ.erase t, z i < v (Finset.univ.erase t)
  · obtain ⟨t, hlt⟩ := c4
    by_cases arm : ∀ i, i ≠ t → v {t, i} - (1 - v (Finset.univ.erase t)) ≤ z i
    · exact ofCore (lemmaC H z hz t P2 P3 hlt arm)
    · obtain ⟨h, hh⟩ := not_forall.1 arm
      obtain ⟨ht, hlt'⟩ := Classical.not_imp.1 hh
      exact B3 h t ht z hz hzK lv' P2 P3 hlt (not_le.1 hlt')
  have P4 : ∀ t : Fin 5, v (Finset.univ.erase t) ≤ ∑ i ∈ Finset.univ.erase t, z i := fun t =>
    not_lt.1 fun d => c4 ⟨t, d⟩
  exact absurd (hcore (core_of_held H z hz P2 P3 P4)) hzK

/-- External stability for a region game with (H5) and a joint couple `p, q`: the core, the joint
set for `p` and `q`, and for the other players any pieces with (L), (B1), (B2), (B3). -/
theorem external_joint (H : Game v) (h5 : H5 v) {p q b c b' c' d : Fin 5}
    (T : TwoBad v p q b c d) (T' : TwoBad v q p b' c' d) (h1 : ∀ i, Arm v i (lv v i))
    (J0 : v {p, q} < (lv v p + Ex v p {p, q, c}) + (lv v q + Ex v q {q, p, c'}))
    (Kh : Fin 5 → Set (Fin 5 → ℝ)) (Kp : Kh p = kJ v p q b c b' c' d)
    (Kq : Kh q = kJ v p q b c b' c' d) (P : ∀ h, h ≠ p → h ≠ q → Props v h (Kh h)) :
    ∀ z ∈ VNM.imputations v, z ∉ VNM.core v ∪ ⋃ h, Kh h →
      ∃ x ∈ VNM.core v ∪ ⋃ h, Kh h, VNM.Dominates v x z := by
  have sub : ∀ h, Kh h ⊆ VNM.core v ∪ ⋃ h, Kh h := fun h x hx =>
    Or.inr (Set.mem_iUnion.2 ⟨h, hx⟩)
  have out : ∀ h (z : Fin 5 → ℝ), z ∉ VNM.core v ∪ ⋃ h, Kh h → z ∉ Kh h ∧ z ∉ VNM.core v :=
    fun h z n => ⟨fun c => n (sub h c), fun c => n (Or.inl c)⟩
  have n := T.nodup
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n
  obtain ⟨⟨pq, -, -, pd⟩, ⟨-, -, qd⟩, -⟩ := n
  -- the properties of every player, with its thresholds
  have all : ∀ h, PropsT v h (Kh h)
      (fun j t => Thr v h j t ∨ (j = d ∧ (h = p ∨ h = q))) := by
    intro h
    by_cases hp : h = p
    · have A := propsJ H T T' h1 J0 (kJ v p q b c b' c' d)
        (fun x m => Or.inl (Or.inl (Or.inl m))) (fun x m => Or.inl (Or.inl (Or.inr m)))
        (fun x m => Or.inl (Or.inr m))
      rw [hp, Kp]
      exact ⟨A.L, fun j jh z hz a b c l l' nt => A.B1 j jh z hz a b c l l'
        (fun q' => nt (q'.imp id fun e => ⟨e, Or.inl rfl⟩)), A.B2, A.B3⟩
    by_cases hq : h = q
    · have J0' : v {q, p} < (lv v q + Ex v q {q, p, c'}) + (lv v p + Ex v p {p, q, c}) := by
        rw [Finset.pair_comm, add_comm]; exact J0
      have A := propsJ H T' T h1 J0' (kJ v p q b c b' c' d)
        (fun x m => Or.inl (Or.inl (Or.inr m))) (fun x m => Or.inl (Or.inl (Or.inl m)))
        (fun x m => Or.inr m)
      rw [hq, Kq]
      exact ⟨A.L, fun j jh z hz a b c l l' nt => A.B1 j jh z hz a b c l l'
        (fun q' => nt (q'.imp id fun e => ⟨e, Or.inr rfl⟩)), A.B2, A.B3⟩
    · have A := P h hp hq
      exact ⟨A.L, fun j jh z hz a b c l _ nt => A.B1 j jh z hz a b c l
        (fun q' => nt (Or.inl q')), A.B2, A.B3⟩
  refine gluingT H h5 (fun h j t => Thr v h j t ∨ (j = d ∧ (h = p ∨ h = q))) ?_ _ Kh
    (fun x hx => Or.inl hx) sub ?_ ?_ ?_ ?_
  · -- core points for two players above their thresholds
    intro i j z ij li lj ti tj hlt
    have joint : ∀ i j : Fin 5, Lev v i (z i) → (j = d ∧ (i = p ∨ i = q)) →
        (Thr v j i (z j) ∨ (i = d ∧ (j = p ∨ j = q))) → z i + z j < v {i, j} →
        ∃ x ∈ VNM.core v, VNM.Dominates v x z := by
      rintro i j li ⟨jd, ipq⟩ tj hlt
      have tj' : Thr v j i (z j) := by
        rcases tj with t | ⟨-, r | r⟩
        · exact t
        · exact absurd (r.symm.trans jd) pd
        · exact absurd (r.symm.trans jd) qd
      rw [jd] at tj' hlt
      rcases ipq with r | r <;> rw [r] at li tj' hlt
      · exact lemmaPd H T (h1 p) z li tj' hlt (h5 p d pd)
      · exact lemmaPd H T' (h1 q) z li tj' hlt (h5 q d qd)
    rcases ti with ti | ti
    · rcases tj with tj | tj
      · exact lemmaP H z i j ij ti tj hlt (h5 i j ij)
      · exact joint j i lj tj (Or.inl ti) (by rw [Finset.pair_comm, add_comm]; exact hlt)
    · exact joint i j li ti tj hlt
  · intro h z hz n l
    exact (all h).L z hz (out h z n).1 (out h z n).2 l
  · intro h j hj z hz n a b c e
    exact (all h).B1 j hj z hz (out h z n).1 (out h z n).2 a b c e
  · intro h S c m z hz n p l s ns
    exact (all h).B2 S c m z hz (out h z n).1 (out h z n).2 p l s ns
  · intro h t ht z hz n l p q r s
    obtain ⟨x, hx, d⟩ := (all h).B3 t ht z hz (out h z n).1 (out h z n).2 l p q r s
    exact ⟨x, hx.elim (fun c => sub h c) (fun c => Or.inl c), d⟩

#print axioms lemmaPd
#print axioms propsJ
#print axioms external_joint

/-! ## Witness: a region game with (H5) and a joint couple -/

/-- In hundredths: pair `01` 28, pairs `04`, `14` 35, the others 28; triples `012`, `013` 55, the
others 45; four-sets 70. -/
def wJn (S : Finset (Fin 5)) : ℕ :=
  if S.card ≤ 1 then 0
  else if S.card = 2 then (if S = {0, 4} ∨ S = {1, 4} then 35 else 28)
  else if S.card = 3 then (if S = {0, 1, 2} ∨ S = {0, 1, 3} then 55 else 45)
  else if S.card = 4 then 70 else 100

noncomputable def wJv (S : Finset (Fin 5)) : ℝ := (wJn S : ℝ) / 100

theorem wJn_bounds : ∀ S : Finset (Fin 5),
    (S.card = 1 → wJn S = 0) ∧ (S.card = 2 → 28 ≤ wJn S ∧ wJn S ≤ 35) ∧
    (S.card = 3 → 45 ≤ wJn S ∧ wJn S ≤ 55) ∧ (S.card = 4 → 65 ≤ wJn S ∧ wJn S ≤ 72) := by decide

theorem wJn_sa : ∀ S T : Finset (Fin 5), Disjoint S T → wJn S + wJn T ≤ wJn (S ∪ T) := by decide

theorem wJn_h5 : ∀ p q : Fin 5, p ≠ q →
    ∑ j ∈ Finset.univ \ {p, q}, wJn {p, q, j} ≤ 100 + 2 * wJn {p, q} := by decide

/-- The levels of the players, in units of `1/600`. -/
def wT : Fin 5 → ℕ := ![54, 54, 33, 33, 52]

theorem wT_three : ∀ h : Fin 5,
    6 * ∑ u ∈ Finset.univ.erase h, wJn {h, u} ≤ 600 + 3 * wT h := by decide

theorem wT_pairs : ∀ h x y : Fin 5, x ≠ h → y ≠ h → x ≠ y →
    6 * (wJn {h, x} + wJn {h, y} + wJn (Finset.univ \ {x, y})) ≤ 600 + 2 * wT h := by decide

theorem wT_bad : ∀ h : Fin 5, ∀ U ∈ tri h,
    6 * wJn U + wT h ≤ 6 * ∑ u ∈ U.erase h, wJn {h, u} ∨
      U = {0, 1, 2} ∨ U = {0, 1, 3} := by decide

theorem wJ_region : Region wJv := by
  have val : ∀ (S : Finset (Fin 5)) (k : ℕ), wJn S = k → wJv S = k / 100 := by
    intro S k h; unfold wJv; rw [h]
  have b := wJn_bounds
  refine
    { univ := by rw [val _ 100 (by decide)]; norm_num
      single := fun i => by rw [val _ 0 ((b _).1 rfl)]; norm_num
      two := fun S h => ?_
      three := fun S h => ?_
      four := fun S h => ?_
      empty := by rw [val _ 0 (by decide)]; norm_num
      sa := fun S T d => ?_ }
  · have q := (b S).2.1 h
    unfold wJv
    constructor
    · have : (28:ℝ) ≤ wJn S := by exact_mod_cast q.1
      linarith
    · have : (wJn S : ℝ) ≤ 35 := by exact_mod_cast q.2
      linarith
  · have q := (b S).2.2.1 h
    unfold wJv
    constructor
    · have : (45:ℝ) ≤ wJn S := by exact_mod_cast q.1
      linarith
    · have : (wJn S : ℝ) ≤ 55 := by exact_mod_cast q.2
      linarith
  · have q := (b S).2.2.2 h
    unfold wJv
    constructor
    · have : (65:ℝ) ≤ wJn S := by exact_mod_cast q.1
      linarith
    · have : (wJn S : ℝ) ≤ 72 := by exact_mod_cast q.2
      linarith
  · have q : (wJn S : ℝ) + wJn T ≤ wJn (S ∪ T) := by exact_mod_cast wJn_sa S T d
    unfold wJv
    linarith

theorem wJ_h5 : H5 wJv := by
  intro p q h
  have : ((∑ j ∈ Finset.univ \ {p, q}, wJn {p, q, j} : ℕ) : ℝ) ≤ 100 + 2 * wJn {p, q} := by
    exact_mod_cast wJn_h5 p q h
  rw [Nat.cast_sum] at this
  unfold Pn wJv
  rw [← Finset.sum_div]
  linarith

/-- The witness: players `0`, `1` form a joint couple (`L_0 = L_1 = .17 > v(01)/2`). -/
theorem witnessJoint : ∃ Kh : Fin 5 → Set (Fin 5 → ℝ),
    Kh 0 = kJ wJv 0 1 2 3 2 3 4 ∧
    wJv {0, 1} < (lv wJv 0 + Ex wJv 0 {0, 1, 3}) + (lv wJv 1 + Ex wJv 1 {1, 0, 3}) ∧
    ∀ z ∈ VNM.imputations wJv, z ∉ VNM.core wJv ∪ ⋃ h, Kh h →
      ∃ x ∈ VNM.core wJv ∪ ⋃ h, Kh h, VNM.Dominates wJv x z := by
  have val : ∀ (S : Finset (Fin 5)) (k : ℕ), wJn S = k → wJv S = k / 100 := by
    intro S k h; unfold wJv; rw [h]
  have G := wJ_region.toGame
  have sums : ∀ (h : Fin 5) (s : Finset (Fin 5)),
      ∑ u ∈ s, wJv {h, u} = ((∑ u ∈ s, wJn {h, u} : ℕ) : ℝ) / 100 := by
    intro h s
    rw [Nat.cast_sum, Finset.sum_div]
    rfl
  have up : ∀ h : Fin 5, lv wJv h ≤ (wT h : ℝ) / 600 := by
    intro h
    refine lv_le h _ ⟨?_, fun x y hx hy xy => ?_⟩
    · have c : (6:ℝ) * ((∑ u ∈ Finset.univ.erase h, wJn {h, u} : ℕ) : ℝ) ≤ 600 + 3 * (wT h : ℝ) := by
        exact_mod_cast wT_three h
      rw [sums]
      linarith
    · have c : (6:ℝ) * ((wJn {h, x} : ℝ) + wJn {h, y} + wJn (Finset.univ \ {x, y}))
          ≤ 600 + 2 * (wT h : ℝ) := by
        exact_mod_cast wT_pairs h x y hx hy xy
      unfold wJv
      linarith
  have low : ∀ h j k x y : Fin 5, [h, j, k, x, y].Nodup → ∀ a b c : ℕ, wJn {h, x} = a →
      wJn {h, y} = b → wJn {h, j, k} = c →
      ((a:ℝ) / 100 + b / 100 + c / 100 - 1) / 2 ≤ lv wJv h := by
    intro h j k x y n a b c e1 e2 e3
    have := arm_le_lv (v := wJv) n
    rw [val _ a e1, val _ b e2, val _ c e3] at this
    exact this
  have l0 : lv wJv 0 = 9/100 := by
    refine le_antisymm ((up 0).trans (by simp [wT]; norm_num)) ?_
    exact le_trans (by norm_num) (low 0 1 2 3 4 (by decide) 28 35 55 (by decide) (by decide)
      (by decide))
  have l1 : lv wJv 1 = 9/100 := by
    refine le_antisymm ((up 1).trans (by simp [wT]; norm_num)) ?_
    exact le_trans (by norm_num) (low 1 0 2 3 4 (by decide) 28 35 55 (by decide) (by decide)
      (by decide))
  have l2 : lv wJv 2 = 11/200 := by
    refine le_antisymm ((up 2).trans (by simp [wT]; norm_num)) ?_
    exact le_trans (by norm_num) (low 2 0 1 3 4 (by decide) 28 28 55 (by decide) (by decide)
      (by decide))
  have l3 : lv wJv 3 = 11/200 := by
    refine le_antisymm ((up 3).trans (by simp [wT]; norm_num)) ?_
    exact le_trans (by norm_num) (low 3 0 1 2 4 (by decide) 28 28 55 (by decide) (by decide)
      (by decide))
  have h1 : ∀ h : Fin 5, Arm wJv h (lv wJv h) := by
    intro h u hu
    have four : wJv (Finset.univ.erase u) = 70/100 := by
      refine val _ 70 ?_
      have : ∀ u : Fin 5, wJn (Finset.univ.erase u) = 70 := by decide
      exact this u
    rw [four]
    have f : fv wJv h ≤ lv wJv h := le_max_left _ _
    have pr : ∀ h u : Fin 5, u ≠ h → wJn {h, u} = 28 ∨
        (wJn {h, u} = 35 ∧ 105 ≤ ∑ j ∈ Finset.univ.erase h, wJn {h, j}) := by decide
    have nn : ∀ h : Fin 5, 100 ≤ ∑ j ∈ Finset.univ.erase h, wJn {h, j} := by decide
    have s : fv wJv h = (((∑ j ∈ Finset.univ.erase h, wJn {h, j} : ℕ) : ℝ) / 100 - 1) / 3 := by
      unfold fv; rw [sums]
    rcases pr h u hu with q | ⟨q, q'⟩
    · have : (100:ℝ) ≤ ((∑ j ∈ Finset.univ.erase h, wJn {h, j} : ℕ) : ℝ) := by exact_mod_cast nn h
      rw [val _ 28 q]; push_cast at this s ⊢; linarith
    · have : (115:ℝ) ≤ ((∑ j ∈ Finset.univ.erase h, wJn {h, j} : ℕ) : ℝ) := by
        have : ∀ h u : Fin 5, u ≠ h → wJn {h, u} = 35 →
            115 ≤ ∑ j ∈ Finset.univ.erase h, wJn {h, j} := by decide
        exact_mod_cast this h u hu q
      rw [val _ 35 q]; push_cast at this s ⊢; linarith
  have exv : ∀ h : Fin 5, ∀ U : Finset (Fin 5), Ex wJv h U =
      (wJn U : ℝ) / 100 - ((∑ u ∈ U.erase h, wJn {h, u} : ℕ) : ℝ) / 100 + lv wJv h := by
    intro h U
    unfold Ex X
    rw [sums]
    rfl
  have badj : ∀ h : Fin 5, lv wJv h ≤ (wT h : ℝ) / 600 → ∀ U ∈ tri h, 0 < Ex wJv h U →
      U = {0, 1, 2} ∨ U = {0, 1, 3} := by
    intro h l U hU b
    rcases wT_bad h U hU with q | q
    · have c : (6:ℝ) * (wJn U : ℝ) + (wT h : ℝ) ≤
          6 * ((∑ u ∈ U.erase h, wJn {h, u} : ℕ) : ℝ) := by exact_mod_cast q
      rw [exv] at b
      linarith
    · exact q
  have isbad : ∀ (h : Fin 5) (U : Finset (Fin 5)) (s : ℕ), wJn U = 55 →
      ∑ u ∈ U.erase h, wJn {h, u} = s → Ex wJv h U = 55/100 - (s:ℝ)/100 + lv wJv h := by
    intro h U s e1 e2
    rw [exv, e1, e2]; norm_num
  have T0 : TwoBad wJv 0 1 2 3 4 := by
    have e2 := isbad 0 {0, 1, 2} 56 (by decide) (by decide)
    have e3 := isbad 0 {0, 1, 3} 56 (by decide) (by decide)
    rw [l0] at e2 e3
    exact ⟨by decide, by rw [e2]; norm_num, by rw [e3]; norm_num, by rw [e2, e3],
      fun U hU b => badj 0 (up 0) U hU b⟩
  have a1 : ({1, 0, 2} : Finset (Fin 5)) = {0, 1, 2} := by decide
  have b1 : ({1, 0, 3} : Finset (Fin 5)) = {0, 1, 3} := by decide
  have e12 := isbad 1 {0, 1, 2} 56 (by decide) (by decide)
  have e13 := isbad 1 {0, 1, 3} 56 (by decide) (by decide)
  rw [l1] at e12 e13
  have T1 : TwoBad wJv 1 0 2 3 4 :=
    ⟨by decide, by rw [a1, e12]; norm_num, by rw [b1, e13]; norm_num,
      by rw [a1, b1, e12, e13], fun U hU q => by rw [a1, b1]; exact badj 1 (up 1) U hU q⟩
  have A2 : TypeA wJv 2 0 1 3 4 := by
    have a : ({2, 0, 1} : Finset (Fin 5)) = {0, 1, 2} := by decide
    have e2 := isbad 2 {0, 1, 2} 56 (by decide) (by decide)
    rw [l2] at e2
    have no : (2 : Fin 5) ∉ ({0, 1, 3} : Finset (Fin 5)) := by decide
    refine ⟨by decide, by rw [a, e2]; norm_num, fun U hU q => ?_⟩
    rcases badj 2 (up 2) U hU q with r | r
    · rw [a]; exact r
    · simp only [tri, Finset.mem_filter] at hU
      exact absurd (r ▸ hU.2) no
  have A3 : TypeA wJv 3 0 1 2 4 := by
    have a : ({3, 0, 1} : Finset (Fin 5)) = {0, 1, 3} := by decide
    have e3 := isbad 3 {0, 1, 3} 56 (by decide) (by decide)
    rw [l3] at e3
    have no : (3 : Fin 5) ∉ ({0, 1, 2} : Finset (Fin 5)) := by decide
    refine ⟨by decide, by rw [a, e3]; norm_num, fun U hU q => ?_⟩
    rcases badj 3 (up 3) U hU q with r | r
    · simp only [tri, Finset.mem_filter] at hU
      exact absurd (r ▸ hU.2) no
    · rw [a]; exact r
  have G4 : ∀ U ∈ tri 4, Ex wJv 4 U ≤ 0 := by
    intro U hU
    by_contra c
    have no1 : (4 : Fin 5) ∉ ({0, 1, 2} : Finset (Fin 5)) := by decide
    have no2 : (4 : Fin 5) ∉ ({0, 1, 3} : Finset (Fin 5)) := by decide
    have q := badj 4 (up 4) U hU (not_le.1 c)
    simp only [tri, Finset.mem_filter] at hU
    rcases q with r | r
    · exact no1 (r ▸ hU.2)
    · exact no2 (r ▸ hU.2)
  have J0 : wJv {0, 1} < (lv wJv 0 + Ex wJv 0 {0, 1, 3}) + (lv wJv 1 + Ex wJv 1 {1, 0, 3}) := by
    have e3 := isbad 0 {0, 1, 3} 56 (by decide) (by decide)
    rw [b1, e3, e13, l0, l1, val _ 28 (show wJn {0, 1} = 28 by decide)]
    norm_num
  refine ⟨![kJ wJv 0 1 2 3 2 3 4, kJ wJv 0 1 2 3 2 3 4, ArmA wJv 2 0 1 3 4,
    ArmA wJv 3 0 1 2 4, Seg' wJv 4 0], rfl, J0,
    external_joint G wJ_h5 T0 T1 h1 J0 _ rfl rfl fun h p q => ?_⟩
  fin_cases h
  · exact absurd rfl p
  · exact absurd rfl q
  · exact propsA G A2 (h1 2)
  · exact propsA G A3 (h1 3)
  · exact propsG G (by decide) G4 (h1 4)

#print axioms witnessJoint

end VNM.Tops
