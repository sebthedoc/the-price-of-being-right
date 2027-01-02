import JointCut5

/-!
The pair lemma of the core when only the couples that meet the other end of the pair are needed:
the three couples among the triples without `w` enter only through the one inequality `hrow`.
-/

set_option maxHeartbeats 4000000
open Finset

namespace VNM.Tops

namespace J3

variable {v : Finset (Fin 5) → ℝ}

/-- The hypotheses of player `0` of Lemma P, without the couple row of `({0,2,3}, {0,2,4})`
(seen from the partner `1`); in its place the one inequality that row served (`row`). -/
structure Thr0 (v : Finset (Fin 5) → ℝ) (t : ℝ) : Prop where
  lev : Lev v 0 t
  arm : Arm v 0 t
  couples : ∀ U U' : Finset (Fin 5), U.card = 3 → 0 ∈ U → U'.card = 3 → 0 ∈ U' → Couple 0 1 U U' →
    (1 ∈ U ∨ 1 ∈ U') →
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

end J3

variable {v : Finset (Fin 5) → ℝ}

/-- Lemma P for a violated pair `pw` in which the couple row of `(pqb, pqc)` at `p` is replaced by
the inequality `hrow`. -/
theorem lemmaPj3 (H : Game v) (z : Fin 5 → ℝ) {p w q b c : Fin 5} (n : [p, w, q, b, c].Nodup)
    (lp : Lev v p (z p)) (ap : Arm v p (z p))
    (hc : ∀ U U' : Finset (Fin 5), U.card = 3 → p ∈ U → U'.card = 3 → p ∈ U' → Couple p w U U' →
      (w ∈ U ∨ w ∈ U') →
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
  have t0 : J3.Thr0 (pg v σ) (y 0) := by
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
          rcases ne with r | r
          · exact Or.inl (s1 ▸ Finset.mem_map_of_mem σ.toEmbedding r)
          · exact Or.inr (s1 ▸ Finset.mem_map_of_mem σ.toEmbedding r))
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
  have hy : J3.HP (pg v σ) y := by
    refine ⟨?_, t0, ?_, ?_⟩
    · rw [e0, e1, pg_pair, s0, s1]; linarith
    · rw [e1]; exact pg_thr σ (by rw [s0, s1]; exact hw.mono (by linarith))
    · rw [pg_Pn, pg_pair, s0, s1]; exact hP
  obtain ⟨x, hx, f0, f1⟩ := J3.coreP (pg_game σ H) y hy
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

#print axioms lemmaPj3

end VNM.Tops
