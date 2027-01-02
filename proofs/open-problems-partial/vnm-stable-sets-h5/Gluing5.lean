import AboveTops

/-!
# Lemmas P, S, C and the gluing theorem (THEOREM-M4-part2j-frozen-v1, sections 4 to 7)

The game hypotheses are `Tops.Game` (region and `v ∅ <= 0`) and, where the text uses it, (H5):
`P_pq <= v(pq)`.  The elimination certificates are those of `results/lemma-checker/systems.py new`.
-/

open Finset

namespace VNM.Tops

variable {v : Finset (Fin 5) → ℝ}

/-- A couple of triples through `p`, seen from the partner `q`: different triples whose partner
pairs are disjoint, or both contain `q`, or both avoid `q`. -/
def Couple (p q : Fin 5) (U U' : Finset (Fin 5)) : Prop :=
  U ≠ U' ∧ (Disjoint (U.erase p) (U'.erase p) ∨ (q ∈ U ∧ q ∈ U') ∨ (q ∉ U ∧ q ∉ U'))

/-- `t >= c_p(q)`, as separate inequalities.  `U` is bad at `p` if `X_U + l_p > 0`, that is, if
`Lev v p (-X_U)` fails; `X_U + X_U' + 3 f_p` is `l_p + E_U + E_U' - Delta_p`. -/
structure Thr (v : Finset (Fin 5) → ℝ) (p q : Fin 5) (t : ℝ) : Prop where
  lev : Lev v p t
  arm : Arm v p t
  couples : ∀ U U' : Finset (Fin 5), U.card = 3 → p ∈ U → U'.card = 3 → p ∈ U' → Couple p q U U' →
    Lev v p (-X v p U) ∨ Lev v p (-X v p U') ∨
      X v p U + X v p U' + (∑ u ∈ Finset.univ.erase p, v {p, u} - 1) ≤ t

theorem Thr.mono {p q : Fin 5} {s t : ℝ} (h : Thr v p q s) (le : s ≤ t) : Thr v p q t :=
  ⟨h.lev.mono le, h.arm.mono le, fun U U' h1 h2 h3 h4 h5 => by
    rcases h.couples U U' h1 h2 h3 h4 h5 with a | b | c
    · exact Or.inl a
    · exact Or.inr (Or.inl b)
    · exact Or.inr (Or.inr (c.trans le))⟩

theorem tf0 : ∑ u ∈ Finset.univ.erase (0 : Fin 5), v {0, u} - 1 =
    v ({0,1} : Finset (Fin 5)) + v ({0,2} : Finset (Fin 5)) + v ({0,3} : Finset (Fin 5)) + v ({0,4} : Finset (Fin 5)) - 1 := by
  rw [show (Finset.univ.erase 0 : Finset (Fin 5)) = {1,2,3,4} from by decide,
    Finset.sum_insert (by decide), sum3 _ 2 3 4 (by decide)]
  ring

theorem tf1 : ∑ u ∈ Finset.univ.erase (1 : Fin 5), v {1, u} - 1 =
    v ({0,1} : Finset (Fin 5)) + v ({1,2} : Finset (Fin 5)) + v ({1,3} : Finset (Fin 5)) + v ({1,4} : Finset (Fin 5)) - 1 := by
  rw [show (Finset.univ.erase 1 : Finset (Fin 5)) = {0,2,3,4} from by decide,
    Finset.sum_insert (by decide), sum3 _ 2 3 4 (by decide)]
  rw [show ({1,0} : Finset (Fin 5)) = {0,1} from by decide]
  ring

/-- Lemma P, hypotheses on `y` over the pair `{0,1}`. -/
structure HP (v : Finset (Fin 5) → ℝ) (y : Fin 5 → ℝ) : Prop where
  sum : y 0 + y 1 = v {0,1}
  t0 : Thr v 0 1 (y 0)
  t1 : Thr v 1 0 (y 1)
  P : Pn v 0 1 ≤ v {0,1}

theorem cp0_0 {t : ℝ} (h : Thr v 0 1 t) :
    Lev v 0 (-(v ({0,1,2} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({0,2} : Finset (Fin 5)))) ∨ Lev v 0 (-(v ({0,1,3} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({0,3} : Finset (Fin 5)))) ∨
    (v ({0,1,2} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({0,2} : Finset (Fin 5))) + (v ({0,1,3} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({0,3} : Finset (Fin 5))) + (v ({0,1} : Finset (Fin 5)) + v ({0,2} : Finset (Fin 5)) + v ({0,3} : Finset (Fin 5)) + v ({0,4} : Finset (Fin 5)) - 1) ≤ t := by
  have h1 := h.couples ({0,1,2} : Finset (Fin 5)) ({0,1,3} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide) (by unfold Couple; decide)
  rw [X_eq 0 1 2 ({0,1,2} : Finset (Fin 5)) ({0,1} : Finset (Fin 5)) ({0,2} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide),
    X_eq 0 1 3 ({0,1,3} : Finset (Fin 5)) ({0,1} : Finset (Fin 5)) ({0,3} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide), tf0] at h1
  exact h1

theorem cp0_1 {t : ℝ} (h : Thr v 0 1 t) :
    Lev v 0 (-(v ({0,1,2} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({0,2} : Finset (Fin 5)))) ∨ Lev v 0 (-(v ({0,1,4} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({0,4} : Finset (Fin 5)))) ∨
    (v ({0,1,2} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({0,2} : Finset (Fin 5))) + (v ({0,1,4} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({0,4} : Finset (Fin 5))) + (v ({0,1} : Finset (Fin 5)) + v ({0,2} : Finset (Fin 5)) + v ({0,3} : Finset (Fin 5)) + v ({0,4} : Finset (Fin 5)) - 1) ≤ t := by
  have h1 := h.couples ({0,1,2} : Finset (Fin 5)) ({0,1,4} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide) (by unfold Couple; decide)
  rw [X_eq 0 1 2 ({0,1,2} : Finset (Fin 5)) ({0,1} : Finset (Fin 5)) ({0,2} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide),
    X_eq 0 1 4 ({0,1,4} : Finset (Fin 5)) ({0,1} : Finset (Fin 5)) ({0,4} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide), tf0] at h1
  exact h1

theorem cp0_2 {t : ℝ} (h : Thr v 0 1 t) :
    Lev v 0 (-(v ({0,1,2} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({0,2} : Finset (Fin 5)))) ∨ Lev v 0 (-(v ({0,3,4} : Finset (Fin 5)) - v ({0,3} : Finset (Fin 5)) - v ({0,4} : Finset (Fin 5)))) ∨
    (v ({0,1,2} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({0,2} : Finset (Fin 5))) + (v ({0,3,4} : Finset (Fin 5)) - v ({0,3} : Finset (Fin 5)) - v ({0,4} : Finset (Fin 5))) + (v ({0,1} : Finset (Fin 5)) + v ({0,2} : Finset (Fin 5)) + v ({0,3} : Finset (Fin 5)) + v ({0,4} : Finset (Fin 5)) - 1) ≤ t := by
  have h1 := h.couples ({0,1,2} : Finset (Fin 5)) ({0,3,4} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide) (by unfold Couple; decide)
  rw [X_eq 0 1 2 ({0,1,2} : Finset (Fin 5)) ({0,1} : Finset (Fin 5)) ({0,2} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide),
    X_eq 0 3 4 ({0,3,4} : Finset (Fin 5)) ({0,3} : Finset (Fin 5)) ({0,4} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide), tf0] at h1
  exact h1

theorem cp0_3 {t : ℝ} (h : Thr v 0 1 t) :
    Lev v 0 (-(v ({0,1,3} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({0,3} : Finset (Fin 5)))) ∨ Lev v 0 (-(v ({0,1,4} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({0,4} : Finset (Fin 5)))) ∨
    (v ({0,1,3} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({0,3} : Finset (Fin 5))) + (v ({0,1,4} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({0,4} : Finset (Fin 5))) + (v ({0,1} : Finset (Fin 5)) + v ({0,2} : Finset (Fin 5)) + v ({0,3} : Finset (Fin 5)) + v ({0,4} : Finset (Fin 5)) - 1) ≤ t := by
  have h1 := h.couples ({0,1,3} : Finset (Fin 5)) ({0,1,4} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide) (by unfold Couple; decide)
  rw [X_eq 0 1 3 ({0,1,3} : Finset (Fin 5)) ({0,1} : Finset (Fin 5)) ({0,3} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide),
    X_eq 0 1 4 ({0,1,4} : Finset (Fin 5)) ({0,1} : Finset (Fin 5)) ({0,4} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide), tf0] at h1
  exact h1

theorem cp0_4 {t : ℝ} (h : Thr v 0 1 t) :
    Lev v 0 (-(v ({0,1,3} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({0,3} : Finset (Fin 5)))) ∨ Lev v 0 (-(v ({0,2,4} : Finset (Fin 5)) - v ({0,2} : Finset (Fin 5)) - v ({0,4} : Finset (Fin 5)))) ∨
    (v ({0,1,3} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({0,3} : Finset (Fin 5))) + (v ({0,2,4} : Finset (Fin 5)) - v ({0,2} : Finset (Fin 5)) - v ({0,4} : Finset (Fin 5))) + (v ({0,1} : Finset (Fin 5)) + v ({0,2} : Finset (Fin 5)) + v ({0,3} : Finset (Fin 5)) + v ({0,4} : Finset (Fin 5)) - 1) ≤ t := by
  have h1 := h.couples ({0,1,3} : Finset (Fin 5)) ({0,2,4} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide) (by unfold Couple; decide)
  rw [X_eq 0 1 3 ({0,1,3} : Finset (Fin 5)) ({0,1} : Finset (Fin 5)) ({0,3} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide),
    X_eq 0 2 4 ({0,2,4} : Finset (Fin 5)) ({0,2} : Finset (Fin 5)) ({0,4} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide), tf0] at h1
  exact h1

theorem cp0_5 {t : ℝ} (h : Thr v 0 1 t) :
    Lev v 0 (-(v ({0,1,4} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({0,4} : Finset (Fin 5)))) ∨ Lev v 0 (-(v ({0,2,3} : Finset (Fin 5)) - v ({0,2} : Finset (Fin 5)) - v ({0,3} : Finset (Fin 5)))) ∨
    (v ({0,1,4} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({0,4} : Finset (Fin 5))) + (v ({0,2,3} : Finset (Fin 5)) - v ({0,2} : Finset (Fin 5)) - v ({0,3} : Finset (Fin 5))) + (v ({0,1} : Finset (Fin 5)) + v ({0,2} : Finset (Fin 5)) + v ({0,3} : Finset (Fin 5)) + v ({0,4} : Finset (Fin 5)) - 1) ≤ t := by
  have h1 := h.couples ({0,1,4} : Finset (Fin 5)) ({0,2,3} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide) (by unfold Couple; decide)
  rw [X_eq 0 1 4 ({0,1,4} : Finset (Fin 5)) ({0,1} : Finset (Fin 5)) ({0,4} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide),
    X_eq 0 2 3 ({0,2,3} : Finset (Fin 5)) ({0,2} : Finset (Fin 5)) ({0,3} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide), tf0] at h1
  exact h1

theorem cp0_6 {t : ℝ} (h : Thr v 0 1 t) :
    Lev v 0 (-(v ({0,2,3} : Finset (Fin 5)) - v ({0,2} : Finset (Fin 5)) - v ({0,3} : Finset (Fin 5)))) ∨ Lev v 0 (-(v ({0,2,4} : Finset (Fin 5)) - v ({0,2} : Finset (Fin 5)) - v ({0,4} : Finset (Fin 5)))) ∨
    (v ({0,2,3} : Finset (Fin 5)) - v ({0,2} : Finset (Fin 5)) - v ({0,3} : Finset (Fin 5))) + (v ({0,2,4} : Finset (Fin 5)) - v ({0,2} : Finset (Fin 5)) - v ({0,4} : Finset (Fin 5))) + (v ({0,1} : Finset (Fin 5)) + v ({0,2} : Finset (Fin 5)) + v ({0,3} : Finset (Fin 5)) + v ({0,4} : Finset (Fin 5)) - 1) ≤ t := by
  have h1 := h.couples ({0,2,3} : Finset (Fin 5)) ({0,2,4} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide) (by unfold Couple; decide)
  rw [X_eq 0 2 3 ({0,2,3} : Finset (Fin 5)) ({0,2} : Finset (Fin 5)) ({0,3} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide),
    X_eq 0 2 4 ({0,2,4} : Finset (Fin 5)) ({0,2} : Finset (Fin 5)) ({0,4} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide), tf0] at h1
  exact h1

theorem cp0_7 {t : ℝ} (h : Thr v 0 1 t) :
    Lev v 0 (-(v ({0,2,3} : Finset (Fin 5)) - v ({0,2} : Finset (Fin 5)) - v ({0,3} : Finset (Fin 5)))) ∨ Lev v 0 (-(v ({0,3,4} : Finset (Fin 5)) - v ({0,3} : Finset (Fin 5)) - v ({0,4} : Finset (Fin 5)))) ∨
    (v ({0,2,3} : Finset (Fin 5)) - v ({0,2} : Finset (Fin 5)) - v ({0,3} : Finset (Fin 5))) + (v ({0,3,4} : Finset (Fin 5)) - v ({0,3} : Finset (Fin 5)) - v ({0,4} : Finset (Fin 5))) + (v ({0,1} : Finset (Fin 5)) + v ({0,2} : Finset (Fin 5)) + v ({0,3} : Finset (Fin 5)) + v ({0,4} : Finset (Fin 5)) - 1) ≤ t := by
  have h1 := h.couples ({0,2,3} : Finset (Fin 5)) ({0,3,4} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide) (by unfold Couple; decide)
  rw [X_eq 0 2 3 ({0,2,3} : Finset (Fin 5)) ({0,2} : Finset (Fin 5)) ({0,3} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide),
    X_eq 0 3 4 ({0,3,4} : Finset (Fin 5)) ({0,3} : Finset (Fin 5)) ({0,4} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide), tf0] at h1
  exact h1

theorem cp0_8 {t : ℝ} (h : Thr v 0 1 t) :
    Lev v 0 (-(v ({0,2,4} : Finset (Fin 5)) - v ({0,2} : Finset (Fin 5)) - v ({0,4} : Finset (Fin 5)))) ∨ Lev v 0 (-(v ({0,3,4} : Finset (Fin 5)) - v ({0,3} : Finset (Fin 5)) - v ({0,4} : Finset (Fin 5)))) ∨
    (v ({0,2,4} : Finset (Fin 5)) - v ({0,2} : Finset (Fin 5)) - v ({0,4} : Finset (Fin 5))) + (v ({0,3,4} : Finset (Fin 5)) - v ({0,3} : Finset (Fin 5)) - v ({0,4} : Finset (Fin 5))) + (v ({0,1} : Finset (Fin 5)) + v ({0,2} : Finset (Fin 5)) + v ({0,3} : Finset (Fin 5)) + v ({0,4} : Finset (Fin 5)) - 1) ≤ t := by
  have h1 := h.couples ({0,2,4} : Finset (Fin 5)) ({0,3,4} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide) (by unfold Couple; decide)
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
  rcases cp0_6 h.t0 with g0_6a | g0_6b | g0_6c
  ·
    linarith only [(lev0 h.t0.lev).2.1,
      (lev0 h.t0.lev).2.2.1,
      (lev0 g0_6a).2.1]
  ·
    linarith only [(lev0 h.t0.lev).2.1,
      (lev0 h.t0.lev).2.2.2.1,
      (lev0 g0_6b).2.1]
  ·
    linarith only [(lev0 h.t0.lev).2.1,
      g0_6c]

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

/-- Lemma S, hypotheses on `y` over the triple `{0,1,2}`. -/
structure HS (v : Finset (Fin 5) → ℝ) (y : Fin 5 → ℝ) : Prop where
  sum : y 0 + y 1 + y 2 = v {0,1,2}
  p01 : v {0,1} ≤ y 0 + y 1
  P01 : Pn v 0 1 ≤ v {0,1}
  p02 : v {0,2} ≤ y 0 + y 2
  P02 : Pn v 0 2 ≤ v {0,2}
  p12 : v {1,2} ≤ y 1 + y 2
  P12 : Pn v 1 2 ≤ v {1,2}
  l0 : Lev v 0 (y 0)
  u03 : v ({0,3,4} : Finset (Fin 5)) + v {0,1,2} - 1 ≤ y 0
  m03 : v ({0,3} : Finset (Fin 5)) - (1 - v ({0,1,2,4} : Finset (Fin 5))) ≤ y 0
  w031 : v ({0,3} : Finset (Fin 5)) + v ({0,1,4} : Finset (Fin 5)) - y 0 - (y 0 + y 1) ≤ 1 - v {0,1,2}
  t031 : v ({0,1,3} : Finset (Fin 5)) + v ({0,2,4} : Finset (Fin 5)) - (y 0 + y 1) - (y 0 + y 2) ≤ 1 - v {0,1,2}
  w032 : v ({0,3} : Finset (Fin 5)) + v ({0,2,4} : Finset (Fin 5)) - y 0 - (y 0 + y 2) ≤ 1 - v {0,1,2}
  t032 : v ({0,2,3} : Finset (Fin 5)) + v ({0,1,4} : Finset (Fin 5)) - (y 0 + y 2) - (y 0 + y 1) ≤ 1 - v {0,1,2}
  u04 : v ({0,3,4} : Finset (Fin 5)) + v {0,1,2} - 1 ≤ y 0
  m04 : v ({0,4} : Finset (Fin 5)) - (1 - v ({0,1,2,3} : Finset (Fin 5))) ≤ y 0
  w041 : v ({0,4} : Finset (Fin 5)) + v ({0,1,3} : Finset (Fin 5)) - y 0 - (y 0 + y 1) ≤ 1 - v {0,1,2}
  t041 : v ({0,1,4} : Finset (Fin 5)) + v ({0,2,3} : Finset (Fin 5)) - (y 0 + y 1) - (y 0 + y 2) ≤ 1 - v {0,1,2}
  w042 : v ({0,4} : Finset (Fin 5)) + v ({0,2,3} : Finset (Fin 5)) - y 0 - (y 0 + y 2) ≤ 1 - v {0,1,2}
  t042 : v ({0,2,4} : Finset (Fin 5)) + v ({0,1,3} : Finset (Fin 5)) - (y 0 + y 2) - (y 0 + y 1) ≤ 1 - v {0,1,2}
  l1 : Lev v 1 (y 1)
  u13 : v ({1,3,4} : Finset (Fin 5)) + v {0,1,2} - 1 ≤ y 1
  m13 : v ({1,3} : Finset (Fin 5)) - (1 - v ({0,1,2,4} : Finset (Fin 5))) ≤ y 1
  w130 : v ({1,3} : Finset (Fin 5)) + v ({0,1,4} : Finset (Fin 5)) - y 1 - (y 1 + y 0) ≤ 1 - v {0,1,2}
  t130 : v ({0,1,3} : Finset (Fin 5)) + v ({1,2,4} : Finset (Fin 5)) - (y 1 + y 0) - (y 1 + y 2) ≤ 1 - v {0,1,2}
  w132 : v ({1,3} : Finset (Fin 5)) + v ({1,2,4} : Finset (Fin 5)) - y 1 - (y 1 + y 2) ≤ 1 - v {0,1,2}
  t132 : v ({1,2,3} : Finset (Fin 5)) + v ({0,1,4} : Finset (Fin 5)) - (y 1 + y 2) - (y 1 + y 0) ≤ 1 - v {0,1,2}
  u14 : v ({1,3,4} : Finset (Fin 5)) + v {0,1,2} - 1 ≤ y 1
  m14 : v ({1,4} : Finset (Fin 5)) - (1 - v ({0,1,2,3} : Finset (Fin 5))) ≤ y 1
  w140 : v ({1,4} : Finset (Fin 5)) + v ({0,1,3} : Finset (Fin 5)) - y 1 - (y 1 + y 0) ≤ 1 - v {0,1,2}
  t140 : v ({0,1,4} : Finset (Fin 5)) + v ({1,2,3} : Finset (Fin 5)) - (y 1 + y 0) - (y 1 + y 2) ≤ 1 - v {0,1,2}
  w142 : v ({1,4} : Finset (Fin 5)) + v ({1,2,3} : Finset (Fin 5)) - y 1 - (y 1 + y 2) ≤ 1 - v {0,1,2}
  t142 : v ({1,2,4} : Finset (Fin 5)) + v ({0,1,3} : Finset (Fin 5)) - (y 1 + y 2) - (y 1 + y 0) ≤ 1 - v {0,1,2}
  l2 : Lev v 2 (y 2)
  u23 : v ({2,3,4} : Finset (Fin 5)) + v {0,1,2} - 1 ≤ y 2
  m23 : v ({2,3} : Finset (Fin 5)) - (1 - v ({0,1,2,4} : Finset (Fin 5))) ≤ y 2
  w230 : v ({2,3} : Finset (Fin 5)) + v ({0,2,4} : Finset (Fin 5)) - y 2 - (y 2 + y 0) ≤ 1 - v {0,1,2}
  t230 : v ({0,2,3} : Finset (Fin 5)) + v ({1,2,4} : Finset (Fin 5)) - (y 2 + y 0) - (y 2 + y 1) ≤ 1 - v {0,1,2}
  w231 : v ({2,3} : Finset (Fin 5)) + v ({1,2,4} : Finset (Fin 5)) - y 2 - (y 2 + y 1) ≤ 1 - v {0,1,2}
  t231 : v ({1,2,3} : Finset (Fin 5)) + v ({0,2,4} : Finset (Fin 5)) - (y 2 + y 1) - (y 2 + y 0) ≤ 1 - v {0,1,2}
  u24 : v ({2,3,4} : Finset (Fin 5)) + v {0,1,2} - 1 ≤ y 2
  m24 : v ({2,4} : Finset (Fin 5)) - (1 - v ({0,1,2,3} : Finset (Fin 5))) ≤ y 2
  w240 : v ({2,4} : Finset (Fin 5)) + v ({0,2,3} : Finset (Fin 5)) - y 2 - (y 2 + y 0) ≤ 1 - v {0,1,2}
  t240 : v ({0,2,4} : Finset (Fin 5)) + v ({1,2,3} : Finset (Fin 5)) - (y 2 + y 0) - (y 2 + y 1) ≤ 1 - v {0,1,2}
  w241 : v ({2,4} : Finset (Fin 5)) + v ({1,2,3} : Finset (Fin 5)) - y 2 - (y 2 + y 1) ≤ 1 - v {0,1,2}
  t241 : v ({1,2,4} : Finset (Fin 5)) + v ({0,2,3} : Finset (Fin 5)) - (y 2 + y 1) - (y 2 + y 0) ≤ 1 - v {0,1,2}

theorem rS0 (H : Game v) (y : Fin 5 → ℝ) (h : HS v y) :
    (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.three ({0,1,2} : Finset (Fin 5)) (by decide)).2]

theorem rS1 (H : Game v) (y : Fin 5 → ℝ) (h : HS v y) :
    (1 : ℝ) * v ({0,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,3} : Finset (Fin 5)) (by decide)).1,
    (H.two ({0,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,1,2} : Finset (Fin 5)) (by decide)).2,
    (lev0 h.l0).2.2.2.2.2.2]

theorem rS2 (H : Game v) (y : Fin 5 → ℝ) (h : HS v y) :
    (1 : ℝ) * v ({1,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({1,3} : Finset (Fin 5)) (by decide)).1,
    (H.two ({1,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,1,2} : Finset (Fin 5)) (by decide)).2,
    (lev1 h.l1).2.2.2.2.2.2]

theorem rS3 (H : Game v) (y : Fin 5 → ℝ) (h : HS v y) :
    (1 : ℝ) * v ({2,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (-1 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({2,3} : Finset (Fin 5)) (by decide)).1,
    (H.two ({2,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,1,2} : Finset (Fin 5)) (by decide)).2,
    (lev2 h.l2).2.2.2.2.2.2]

theorem rS4 (H : Game v) (y : Fin 5 → ℝ) (h : HS v y) :
    (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,1,2} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,1,4} : Finset (Fin 5)) (by decide)).2,
    h.p01]

theorem rS5 (H : Game v) (y : Fin 5 → ℝ) (h : HS v y) :
    (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,2} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,1,2} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,2,4} : Finset (Fin 5)) (by decide)).2,
    h.p02]

theorem rS6 (H : Game v) (y : Fin 5 → ℝ) (h : HS v y) :
    (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2,4} : Finset (Fin 5)) + (-1 : ℝ) * y 1 + (-1 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({1,2} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,1,2} : Finset (Fin 5)) (by decide)).2,
    (H.three ({1,2,4} : Finset (Fin 5)) (by decide)).2,
    h.p12]

theorem rS7 (H : Game v) (y : Fin 5 → ℝ) (h : HS v y) :
    (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.four ({0,1,2,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rS8 (H : Game v) (y : Fin 5 → ℝ) (h : HS v y) :
    (1 : ℝ) * v ({0,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,3} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,4} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,1,2} : Finset (Fin 5)) (by decide)).2,
    (lev0 h.l0).2.2.2.2.2.2]

theorem rS9 (H : Game v) (y : Fin 5 → ℝ) (h : HS v y) :
    (1 : ℝ) * v ({0,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-1 : ℝ) ≤ 0 := by
  linarith only [(lev0 h.l0).2.2.2.2.2.2]

theorem rS10 (H : Game v) (y : Fin 5 → ℝ) (h : HS v y) :
    (1 : ℝ) * v ({0,3} : Finset (Fin 5)) + (1 : ℝ) * v ({1,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).1,
    (H.two ({0,3} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,1,2} : Finset (Fin 5)) (by decide)).2,
    h.p01]

theorem rS11 (H : Game v) (y : Fin 5 → ℝ) (h : HS v y) :
    (1 : ℝ) * v ({0,3} : Finset (Fin 5)) + (1 : ℝ) * v ({2,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,2} : Finset (Fin 5)) (by decide)).1,
    (H.two ({0,3} : Finset (Fin 5)) (by decide)).2,
    (H.two ({2,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,1,2} : Finset (Fin 5)) (by decide)).2,
    h.p02]

theorem rS12 (H : Game v) (y : Fin 5 → ℝ) (h : HS v y) :
    (1 : ℝ) * v ({0,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,4} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [h.w031]

theorem rS13 (H : Game v) (y : Fin 5 → ℝ) (h : HS v y) :
    (1 : ℝ) * v ({0,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2,4} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-1 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [h.w032]

theorem rS14 (H : Game v) (y : Fin 5 → ℝ) (h : HS v y) :
    (1 : ℝ) * v ({0,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,3} : Finset (Fin 5)) (by decide)).2,
    (H.three ({1,2,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rS15 (H : Game v) (y : Fin 5 → ℝ) (h : HS v y) :
    (1 : ℝ) * v ({0,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2,4} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [h.sum.ge,
    h.m03]

theorem rS16 (H : Game v) (y : Fin 5 → ℝ) (h : HS v y) :
    (1 : ℝ) * v ({1,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({1,3} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,4} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,1,2} : Finset (Fin 5)) (by decide)).2,
    (lev1 h.l1).2.2.2.2.2.2]

theorem rS17 (H : Game v) (y : Fin 5 → ℝ) (h : HS v y) :
    (1 : ℝ) * v ({0,4} : Finset (Fin 5)) + (1 : ℝ) * v ({1,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).1,
    (H.two ({0,4} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,3} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,1,2} : Finset (Fin 5)) (by decide)).2,
    h.p01]

theorem rS18 (H : Game v) (y : Fin 5 → ℝ) (h : HS v y) :
    (1 : ℝ) * v ({1,3} : Finset (Fin 5)) + (1 : ℝ) * v ({1,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (-2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(lev1 h.l1).2.2.2.2.2.2]

theorem rS19 (H : Game v) (y : Fin 5 → ℝ) (h : HS v y) :
    (1 : ℝ) * v ({1,3} : Finset (Fin 5)) + (1 : ℝ) * v ({2,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (-1 : ℝ) * y 1 + (-1 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({1,2} : Finset (Fin 5)) (by decide)).1,
    (H.two ({1,3} : Finset (Fin 5)) (by decide)).2,
    (H.two ({2,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,1,2} : Finset (Fin 5)) (by decide)).2,
    h.p12]

theorem rS20 (H : Game v) (y : Fin 5 → ℝ) (h : HS v y) :
    (1 : ℝ) * v ({1,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [h.w130]

theorem rS21 (H : Game v) (y : Fin 5 → ℝ) (h : HS v y) :
    (1 : ℝ) * v ({1,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({1,3} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,2,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rS22 (H : Game v) (y : Fin 5 → ℝ) (h : HS v y) :
    (1 : ℝ) * v ({1,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2,4} : Finset (Fin 5)) + (-2 : ℝ) * y 1 + (-1 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [h.w132]

theorem rS23 (H : Game v) (y : Fin 5 → ℝ) (h : HS v y) :
    (1 : ℝ) * v ({1,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-1 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [h.sum.ge,
    h.m13]

theorem rS24 (H : Game v) (y : Fin 5 → ℝ) (h : HS v y) :
    (1 : ℝ) * v ({2,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (-1 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({2,3} : Finset (Fin 5)) (by decide)).2,
    (H.two ({2,4} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,1,2} : Finset (Fin 5)) (by decide)).2,
    (lev2 h.l2).2.2.2.2.2.2]

theorem rS25 (H : Game v) (y : Fin 5 → ℝ) (h : HS v y) :
    (1 : ℝ) * v ({0,4} : Finset (Fin 5)) + (1 : ℝ) * v ({2,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,2} : Finset (Fin 5)) (by decide)).1,
    (H.two ({0,4} : Finset (Fin 5)) (by decide)).2,
    (H.two ({2,3} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,1,2} : Finset (Fin 5)) (by decide)).2,
    h.p02]

theorem rS26 (H : Game v) (y : Fin 5 → ℝ) (h : HS v y) :
    (1 : ℝ) * v ({1,4} : Finset (Fin 5)) + (1 : ℝ) * v ({2,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (-1 : ℝ) * y 1 + (-1 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({1,2} : Finset (Fin 5)) (by decide)).1,
    (H.two ({1,4} : Finset (Fin 5)) (by decide)).2,
    (H.two ({2,3} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,1,2} : Finset (Fin 5)) (by decide)).2,
    h.p12]

theorem rS27 (H : Game v) (y : Fin 5 → ℝ) (h : HS v y) :
    (1 : ℝ) * v ({2,3} : Finset (Fin 5)) + (1 : ℝ) * v ({2,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (-2 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [(lev2 h.l2).2.2.2.2.2.2]

theorem rS28 (H : Game v) (y : Fin 5 → ℝ) (h : HS v y) :
    (1 : ℝ) * v ({2,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({2,3} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,1,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rS29 (H : Game v) (y : Fin 5 → ℝ) (h : HS v y) :
    (1 : ℝ) * v ({2,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-2 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [h.w230]

theorem rS30 (H : Game v) (y : Fin 5 → ℝ) (h : HS v y) :
    (1 : ℝ) * v ({2,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2,4} : Finset (Fin 5)) + (-1 : ℝ) * y 1 + (-2 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [h.w231]

theorem rS31 (H : Game v) (y : Fin 5 → ℝ) (h : HS v y) :
    (1 : ℝ) * v ({2,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-2 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [h.sum.ge,
    h.m23]

theorem rS32 (H : Game v) (y : Fin 5 → ℝ) (h : HS v y) :
    (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,3} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,1,2} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,1,3} : Finset (Fin 5)) (by decide)).2,
    h.p01]

theorem rS33 (H : Game v) (y : Fin 5 → ℝ) (h : HS v y) :
    (1 : ℝ) * v ({0,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,3} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [h.w041]

theorem rS34 (H : Game v) (y : Fin 5 → ℝ) (h : HS v y) :
    (1 : ℝ) * v ({1,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,3} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [h.w140]

theorem rS35 (H : Game v) (y : Fin 5 → ℝ) (h : HS v y) :
    (1 : ℝ) * v ({2,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,3} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({2,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,1,3} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rS36 (H : Game v) (y : Fin 5 → ℝ) (h : HS v y) :
    (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,4} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [h.p01,
    (pn01 ▸ h.P01)]

theorem rS37 (H : Game v) (y : Fin 5 → ℝ) (h : HS v y) :
    (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2,4} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [h.t031]

theorem rS38 (H : Game v) (y : Fin 5 → ℝ) (h : HS v y) :
    (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,3} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-1 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [h.t130]

theorem rS39 (H : Game v) (y : Fin 5 → ℝ) (h : HS v y) :
    (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2,4} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-1 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,1,3} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,2,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    h.p01]

theorem rS40 (H : Game v) (y : Fin 5 → ℝ) (h : HS v y) :
    (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2,3} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,2} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,1,2} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,2,3} : Finset (Fin 5)) (by decide)).2,
    h.p02]

theorem rS41 (H : Game v) (y : Fin 5 → ℝ) (h : HS v y) :
    (1 : ℝ) * v ({0,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2,3} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-1 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [h.w042]

theorem rS42 (H : Game v) (y : Fin 5 → ℝ) (h : HS v y) :
    (1 : ℝ) * v ({1,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2,3} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({1,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,2,3} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rS43 (H : Game v) (y : Fin 5 → ℝ) (h : HS v y) :
    (1 : ℝ) * v ({2,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2,3} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-2 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [h.w240]

theorem rS44 (H : Game v) (y : Fin 5 → ℝ) (h : HS v y) :
    (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2,3} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [h.t032]

theorem rS45 (H : Game v) (y : Fin 5 → ℝ) (h : HS v y) :
    (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2,4} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-2 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [h.p02,
    (pn02 ▸ h.P02)]

theorem rS46 (H : Game v) (y : Fin 5 → ℝ) (h : HS v y) :
    (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2,3} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-2 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [h.t230]

theorem rS47 (H : Game v) (y : Fin 5 → ℝ) (h : HS v y) :
    (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2,4} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-2 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,2} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,2,3} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,2,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    h.p02]

theorem rS48 (H : Game v) (y : Fin 5 → ℝ) (h : HS v y) :
    (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2,3} : Finset (Fin 5)) + (-1 : ℝ) * y 1 + (-1 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({1,2} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,1,2} : Finset (Fin 5)) (by decide)).2,
    (H.three ({1,2,3} : Finset (Fin 5)) (by decide)).2,
    h.p12]

theorem rS49 (H : Game v) (y : Fin 5 → ℝ) (h : HS v y) :
    (1 : ℝ) * v ({0,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2,3} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({1,2,3} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rS50 (H : Game v) (y : Fin 5 → ℝ) (h : HS v y) :
    (1 : ℝ) * v ({1,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2,3} : Finset (Fin 5)) + (-2 : ℝ) * y 1 + (-1 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [h.w142]

theorem rS51 (H : Game v) (y : Fin 5 → ℝ) (h : HS v y) :
    (1 : ℝ) * v ({2,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2,3} : Finset (Fin 5)) + (-1 : ℝ) * y 1 + (-2 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [h.w241]

theorem rS52 (H : Game v) (y : Fin 5 → ℝ) (h : HS v y) :
    (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,4} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2,3} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-1 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [h.t132]

theorem rS53 (H : Game v) (y : Fin 5 → ℝ) (h : HS v y) :
    (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2,4} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2,3} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-2 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [h.t231]

theorem rS54 (H : Game v) (y : Fin 5 → ℝ) (h : HS v y) :
    (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2,3} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2,4} : Finset (Fin 5)) + (-2 : ℝ) * y 1 + (-2 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [h.p12,
    (pn12 ▸ h.P12)]

theorem rS55 (H : Game v) (y : Fin 5 → ℝ) (h : HS v y) :
    (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-2 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({1,2} : Finset (Fin 5)) (by decide)).1,
    (H.three ({1,2,3} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,2,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    h.p12]

theorem rS56 (H : Game v) (y : Fin 5 → ℝ) (h : HS v y) :
    (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2,3} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.four ({0,1,2,3} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rS57 (H : Game v) (y : Fin 5 → ℝ) (h : HS v y) :
    (1 : ℝ) * v ({0,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2,3} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [h.sum.ge,
    h.m04]

theorem rS58 (H : Game v) (y : Fin 5 → ℝ) (h : HS v y) :
    (1 : ℝ) * v ({1,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2,3} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-1 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [h.sum.ge,
    h.m14]

theorem rS59 (H : Game v) (y : Fin 5 → ℝ) (h : HS v y) :
    (1 : ℝ) * v ({2,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2,3} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-2 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [h.sum.ge,
    h.m24]

theorem rS60 (H : Game v) (y : Fin 5 → ℝ) (h : HS v y) :
    (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2,3} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-1 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,1,4} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,2,3} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    h.p01]

theorem rS61 (H : Game v) (y : Fin 5 → ℝ) (h : HS v y) :
    (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2,3} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-2 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,2} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,2,4} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,2,3} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    h.p02]

theorem rS62 (H : Game v) (y : Fin 5 → ℝ) (h : HS v y) :
    (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2,3} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-2 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({1,2} : Finset (Fin 5)) (by decide)).1,
    (H.three ({1,2,4} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,2,3} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    h.p12]

theorem rS63 (H : Game v) (y : Fin 5 → ℝ) (h : HS v y) :
    (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2,4} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-2 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.three ({0,1,2} : Finset (Fin 5)) (by decide)).1,
    (H.four ({0,1,2,3} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,2,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rS64 (H : Game v) (y : Fin 5 → ℝ) (h : HS v y) :
    (1 : ℝ) * v ({3,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({3,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,1,2} : Finset (Fin 5)) (by decide)).2]

theorem rS65 (H : Game v) (y : Fin 5 → ℝ) (h : HS v y) :
    (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,3,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) ≤ 0 := by
  linarith only [h.u03]

theorem rS66 (H : Game v) (y : Fin 5 → ℝ) (h : HS v y) :
    (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({1,3,4} : Finset (Fin 5)) + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [h.u13]

theorem rS67 (H : Game v) (y : Fin 5 → ℝ) (h : HS v y) :
    (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({2,3,4} : Finset (Fin 5)) + (-1 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [h.u23]

theorem rS68 (H : Game v) (y : Fin 5 → ℝ) (h : HS v y) :
    (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,3,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,1,2} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,3,4} : Finset (Fin 5)) (by decide)).2,
    h.p01]

theorem rS69 (H : Game v) (y : Fin 5 → ℝ) (h : HS v y) :
    (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2,3,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,2} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,1,2} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,2,3,4} : Finset (Fin 5)) (by decide)).2,
    h.p02]

theorem rS70 (H : Game v) (y : Fin 5 → ℝ) (h : HS v y) :
    (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2,3,4} : Finset (Fin 5)) + (-1 : ℝ) * y 1 + (-1 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({1,2} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,1,2} : Finset (Fin 5)) (by decide)).2,
    (H.four ({1,2,3,4} : Finset (Fin 5)) (by decide)).2,
    h.p12]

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

theorem lemmaS_free (H : Game v) (y : Fin 5 → ℝ) (h : HS v y) :
    ∃ t : ℝ,
      0 ≤ t ∧
      v ({0,3} : Finset (Fin 5)) - y 0 ≤ t ∧
      v ({1,3} : Finset (Fin 5)) - y 1 ≤ t ∧
      v ({2,3} : Finset (Fin 5)) - y 2 ≤ t ∧
      v ({0,1,3} : Finset (Fin 5)) - y 0 - y 1 ≤ t ∧
      v ({0,2,3} : Finset (Fin 5)) - y 0 - y 2 ≤ t ∧
      v ({1,2,3} : Finset (Fin 5)) - y 1 - y 2 ≤ t ∧
      v ({0,1,2,3} : Finset (Fin 5)) - y 0 - y 1 - y 2 ≤ t ∧
      t ≤ 1 - v {0,1,2} - (0) ∧
      t ≤ 1 - v {0,1,2} - (v ({0,4} : Finset (Fin 5)) - y 0) ∧
      t ≤ 1 - v {0,1,2} - (v ({1,4} : Finset (Fin 5)) - y 1) ∧
      t ≤ 1 - v {0,1,2} - (v ({2,4} : Finset (Fin 5)) - y 2) ∧
      t ≤ 1 - v {0,1,2} - (v ({0,1,4} : Finset (Fin 5)) - y 0 - y 1) ∧
      t ≤ 1 - v {0,1,2} - (v ({0,2,4} : Finset (Fin 5)) - y 0 - y 2) ∧
      t ≤ 1 - v {0,1,2} - (v ({1,2,4} : Finset (Fin 5)) - y 1 - y 2) ∧
      t ≤ 1 - v {0,1,2} - (v ({0,1,2,4} : Finset (Fin 5)) - y 0 - y 1 - y 2) := by
  have hLU : ∀ l ∈ [0,
      v ({0,3} : Finset (Fin 5)) - y 0,
      v ({1,3} : Finset (Fin 5)) - y 1,
      v ({2,3} : Finset (Fin 5)) - y 2,
      v ({0,1,3} : Finset (Fin 5)) - y 0 - y 1,
      v ({0,2,3} : Finset (Fin 5)) - y 0 - y 2,
      v ({1,2,3} : Finset (Fin 5)) - y 1 - y 2,
      v ({0,1,2,3} : Finset (Fin 5)) - y 0 - y 1 - y 2],
      ∀ u ∈ [1 - v {0,1,2} - (0),
      1 - v {0,1,2} - (v ({0,4} : Finset (Fin 5)) - y 0),
      1 - v {0,1,2} - (v ({1,4} : Finset (Fin 5)) - y 1),
      1 - v {0,1,2} - (v ({2,4} : Finset (Fin 5)) - y 2),
      1 - v {0,1,2} - (v ({0,1,4} : Finset (Fin 5)) - y 0 - y 1),
      1 - v {0,1,2} - (v ({0,2,4} : Finset (Fin 5)) - y 0 - y 2),
      1 - v {0,1,2} - (v ({1,2,4} : Finset (Fin 5)) - y 1 - y 2),
      1 - v {0,1,2} - (v ({0,1,2,4} : Finset (Fin 5)) - y 0 - y 1 - y 2)], l ≤ u := by
    intro l hl u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl hu
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · linarith only [rS0 H y h]
    · linarith only [rS1 H y h]
    · linarith only [rS2 H y h]
    · linarith only [rS3 H y h]
    · linarith only [rS4 H y h]
    · linarith only [rS5 H y h]
    · linarith only [rS6 H y h]
    · linarith only [rS7 H y h]
    · linarith only [rS8 H y h]
    · linarith only [rS9 H y h]
    · linarith only [rS10 H y h]
    · linarith only [rS11 H y h]
    · linarith only [rS12 H y h]
    · linarith only [rS13 H y h]
    · linarith only [rS14 H y h]
    · linarith only [rS15 H y h]
    · linarith only [rS16 H y h]
    · linarith only [rS17 H y h]
    · linarith only [rS18 H y h]
    · linarith only [rS19 H y h]
    · linarith only [rS20 H y h]
    · linarith only [rS21 H y h]
    · linarith only [rS22 H y h]
    · linarith only [rS23 H y h]
    · linarith only [rS24 H y h]
    · linarith only [rS25 H y h]
    · linarith only [rS26 H y h]
    · linarith only [rS27 H y h]
    · linarith only [rS28 H y h]
    · linarith only [rS29 H y h]
    · linarith only [rS30 H y h]
    · linarith only [rS31 H y h]
    · linarith only [rS32 H y h]
    · linarith only [rS33 H y h]
    · linarith only [rS34 H y h]
    · linarith only [rS35 H y h]
    · linarith only [rS36 H y h]
    · linarith only [rS37 H y h]
    · linarith only [rS38 H y h]
    · linarith only [rS39 H y h]
    · linarith only [rS40 H y h]
    · linarith only [rS41 H y h]
    · linarith only [rS42 H y h]
    · linarith only [rS43 H y h]
    · linarith only [rS44 H y h]
    · linarith only [rS45 H y h]
    · linarith only [rS46 H y h]
    · linarith only [rS47 H y h]
    · linarith only [rS48 H y h]
    · linarith only [rS49 H y h]
    · linarith only [rS50 H y h]
    · linarith only [rS51 H y h]
    · linarith only [rS52 H y h]
    · linarith only [rS53 H y h]
    · linarith only [rS54 H y h]
    · linarith only [rS55 H y h]
    · linarith only [rS56 H y h]
    · linarith only [rS57 H y h]
    · linarith only [rS58 H y h]
    · linarith only [rS59 H y h]
    · linarith only [rS60 H y h]
    · linarith only [rS61 H y h]
    · linarith only [rS62 H y h]
    · linarith only [rS63 H y h]
  obtain ⟨t, h1, h2⟩ := between _ _ (List.cons_ne_nil _ _) hLU
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at h1 h2
  exact ⟨t, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1, h2.2.2.2.2.2.1, h2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2⟩

theorem constS (H : Game v) (y : Fin 5 → ℝ) (h : HS v y) :
    v ({3,4} : Finset (Fin 5)) ≤ (1 - v {0,1,2}) ∧
    v ({0,3,4} : Finset (Fin 5)) ≤ y 0 + (1 - v {0,1,2}) ∧
    v ({1,3,4} : Finset (Fin 5)) ≤ y 1 + (1 - v {0,1,2}) ∧
    v ({2,3,4} : Finset (Fin 5)) ≤ y 2 + (1 - v {0,1,2}) ∧
    v ({0,1,3,4} : Finset (Fin 5)) ≤ y 0 + y 1 + (1 - v {0,1,2}) ∧
    v ({0,2,3,4} : Finset (Fin 5)) ≤ y 0 + y 2 + (1 - v {0,1,2}) ∧
    v ({1,2,3,4} : Finset (Fin 5)) ≤ y 1 + y 2 + (1 - v {0,1,2}) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith only [rS64 H y h]
  · linarith only [rS65 H y h]
  · linarith only [rS66 H y h]
  · linarith only [rS67 H y h]
  · linarith only [rS68 H y h]
  · linarith only [rS69 H y h]
  · linarith only [rS70 H y h]

/-- Lemma S for the triple `{0,1,2}`: `y` extends to a core point. -/
theorem coreS (H : Game v) (y : Fin 5 → ℝ) (h : HS v y) :
    ∃ x ∈ VNM.core v, x 0 = y 0 ∧ x 1 = y 1 ∧ x 2 = y 2 := by
  obtain ⟨t, ht⟩ := lemmaS_free H y h
  obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7, u0, u1, u2, u3, u4, u5, u6, u7⟩ := ht
  have c := constS H y h
  obtain ⟨c0, c1, c2, c3, c4, c5, c6⟩ := c
  have n0 := lev_pos H h.l0
  have n1 := lev_pos H h.l1
  have n2 := lev_pos H h.l2
  have s3 := H.single 3
  have s4 := H.single 4
  have su := H.univ
  have hsum := h.sum
  refine ⟨![y 0, y 1, y 2, t, 1 - v {0,1,2} - t], core_of H _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, rfl, rfl, rfl⟩
  · intro i
    fin_cases i
    · exact n0
    · exact n1
    · exact n2
    · show 0 ≤ t
      linarith only [l0, s3]
    · show 0 ≤ 1 - v {0,1,2} - t
      linarith only [u0, s4]
  · show v ({0,1} : Finset (Fin 5)) ≤ y 0 + y 1
    linarith only [h.p01]
  · show v ({0,2} : Finset (Fin 5)) ≤ y 0 + y 2
    linarith only [h.p02]
  · show v ({0,3} : Finset (Fin 5)) ≤ y 0 + t
    linarith only [l1]
  · show v ({0,4} : Finset (Fin 5)) ≤ y 0 + (1 - v {0,1,2} - t)
    linarith only [u1]
  · show v ({1,2} : Finset (Fin 5)) ≤ y 1 + y 2
    linarith only [h.p12]
  · show v ({1,3} : Finset (Fin 5)) ≤ y 1 + t
    linarith only [l2]
  · show v ({1,4} : Finset (Fin 5)) ≤ y 1 + (1 - v {0,1,2} - t)
    linarith only [u2]
  · show v ({2,3} : Finset (Fin 5)) ≤ y 2 + t
    linarith only [l3]
  · show v ({2,4} : Finset (Fin 5)) ≤ y 2 + (1 - v {0,1,2} - t)
    linarith only [u3]
  · show v ({3,4} : Finset (Fin 5)) ≤ t + (1 - v {0,1,2} - t)
    linarith only [c0]
  · show v ({0,1,2} : Finset (Fin 5)) ≤ y 0 + y 1 + y 2
    linarith only [hsum.le, hsum.ge]
  · show v ({0,1,3} : Finset (Fin 5)) ≤ y 0 + y 1 + t
    linarith only [l4]
  · show v ({0,1,4} : Finset (Fin 5)) ≤ y 0 + y 1 + (1 - v {0,1,2} - t)
    linarith only [u4]
  · show v ({0,2,3} : Finset (Fin 5)) ≤ y 0 + y 2 + t
    linarith only [l5]
  · show v ({0,2,4} : Finset (Fin 5)) ≤ y 0 + y 2 + (1 - v {0,1,2} - t)
    linarith only [u5]
  · show v ({0,3,4} : Finset (Fin 5)) ≤ y 0 + t + (1 - v {0,1,2} - t)
    linarith only [c1]
  · show v ({1,2,3} : Finset (Fin 5)) ≤ y 1 + y 2 + t
    linarith only [l6]
  · show v ({1,2,4} : Finset (Fin 5)) ≤ y 1 + y 2 + (1 - v {0,1,2} - t)
    linarith only [u6]
  · show v ({1,3,4} : Finset (Fin 5)) ≤ y 1 + t + (1 - v {0,1,2} - t)
    linarith only [c2]
  · show v ({2,3,4} : Finset (Fin 5)) ≤ y 2 + t + (1 - v {0,1,2} - t)
    linarith only [c3]
  · show v ({0,1,2,3} : Finset (Fin 5)) ≤ y 0 + y 1 + y 2 + t
    linarith only [l7]
  · show v ({0,1,2,4} : Finset (Fin 5)) ≤ y 0 + y 1 + y 2 + (1 - v {0,1,2} - t)
    linarith only [u7]
  · show v ({0,1,3,4} : Finset (Fin 5)) ≤ y 0 + y 1 + t + (1 - v {0,1,2} - t)
    linarith only [c4]
  · show v ({0,2,3,4} : Finset (Fin 5)) ≤ y 0 + y 2 + t + (1 - v {0,1,2} - t)
    linarith only [c5]
  · show v ({1,2,3,4} : Finset (Fin 5)) ≤ y 1 + y 2 + t + (1 - v {0,1,2} - t)
    linarith only [c6]
  · show y 0 + y 1 + y 2 + t + (1 - v {0,1,2} - t) = 1
    linarith only [hsum]

/-- Lemma P for the pair `{0,1}`: `y` extends to a core point. -/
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

/-! ## Relabelling -/

variable (σ : Equiv.Perm (Fin 5))

theorem pg_thr {p q : Fin 5} {t : ℝ} (h : Thr v (σ p) (σ q) t) : Thr (pg v σ) p q t := by
  refine ⟨pg_lev σ h.lev, pg_arm σ h.arm, fun U U' h1 h2 h3 h4 h5 => ?_⟩
  have hc : Couple (σ p) (σ q) (U.map σ.toEmbedding) (U'.map σ.toEmbedding) := by
    obtain ⟨ne, c⟩ := h5
    refine ⟨fun e => ne (Finset.map_injective _ e), ?_⟩
    have er : ∀ W : Finset (Fin 5),
        (W.map σ.toEmbedding).erase (σ p) = (W.erase p).map σ.toEmbedding :=
      fun W => (Finset.map_erase σ.toEmbedding W p).symm
    have mm : ∀ W : Finset (Fin 5), σ q ∈ W.map σ.toEmbedding ↔ q ∈ W :=
      fun W => Finset.mem_map' σ.toEmbedding
    rw [er, er, Finset.disjoint_map, mm, mm]; exact c
  have key := h.couples (U.map σ.toEmbedding) (U'.map σ.toEmbedding)
    (by rw [Finset.card_map]; exact h1) (Finset.mem_map_of_mem σ.toEmbedding h2)
    (by rw [Finset.card_map]; exact h3) (Finset.mem_map_of_mem σ.toEmbedding h4) hc
  have tf : ∑ u ∈ Finset.univ.erase p, pg v σ {p, u} = ∑ u ∈ Finset.univ.erase (σ p), v {σ p, u} := by
    rw [← map_erase_univ, Finset.sum_map]
    simp only [pg_pair, Equiv.toEmbedding_apply]
  rw [pg_X, pg_X, tf]
  rcases key with a | b | c
  · exact Or.inl (pg_lev σ a)
  · exact Or.inr (Or.inl (pg_lev σ b))
  · exact Or.inr (Or.inr c)

/-! ## Lemma P -/

/-- Lemma P (violated pairs), section 4. -/
theorem lemmaP (H : Game v) (z : Fin 5 → ℝ) (p q : Fin 5) (h : p ≠ q)
    (hp : Thr v p q (z p)) (hq : Thr v q p (z q))
    (hlt : z p + z q < v {p, q}) (hP : Pn v p q ≤ v {p, q}) :
    ∃ x ∈ VNM.core v, VNM.Dominates v x z := by
  obtain ⟨c, d, e, hn⟩ := rest2 p q h
  obtain ⟨σ, s0, s1, -, -, -⟩ := exists_perm p q c d e hn
  obtain ⟨D, hD⟩ : ∃ D, D = v {p, q} - (z p + z q) := ⟨_, rfl⟩
  have D0 : 0 < D := by linarith
  let y : Fin 5 → ℝ := fun i => z (σ i) + D / 2
  have e0 : y 0 = z p + D / 2 := by simp only [y, s0]
  have e1 : y 1 = z q + D / 2 := by simp only [y, s1]
  have hy : HP (pg v σ) y := by
    constructor
    · rw [e0, e1, pg_pair, s0, s1]; linarith
    · rw [e0]; exact pg_thr σ (by rw [s0, s1]; exact hp.mono (by linarith))
    · rw [e1]; exact pg_thr σ (by rw [s0, s1]; exact hq.mono (by linarith))
    · rw [pg_Pn, pg_pair, s0, s1]; exact hP
  obtain ⟨x, hx, f0, f1⟩ := coreP (pg_game σ H) y hy
  refine ⟨_, pg_core σ hx, {p, q}, Finset.insert_nonempty _ _, ?_, ?_⟩
  all_goals
    have xp : x (σ.symm p) = z p + D / 2 := by
      rw [← s0, Equiv.symm_apply_apply, f0, e0, s0]
    have xq : x (σ.symm q) = z q + D / 2 := by
      rw [← s1, Equiv.symm_apply_apply, f1, e1, s1]
  · rw [Finset.sum_pair h]
    show x (σ.symm p) + x (σ.symm q) ≤ v {p, q}
    linarith
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · show _ < x (σ.symm _); linarith
    · show _ < x (σ.symm _); linarith

/-! ## Lemma S -/

/-- Player `i` of the triple `S` is safe at `S` for `y`: `y_i >= l_i` and (y1) to (y4), for both
orientations of the two outside players `a`, `l`. -/
structure Safe (v : Finset (Fin 5) → ℝ) (i : Fin 5) (S : Finset (Fin 5)) (y : Fin 5 → ℝ) : Prop where
  lev : Lev v i (y i)
  rows : ∀ a l : Fin 5, a ∉ S → l ∉ S → a ≠ l →
    v {i, a, l} + v S - 1 ≤ y i ∧
    v {i, a} - (1 - v (Finset.univ.erase a)) ≤ y i ∧
    (∀ j ∈ S, j ≠ i → v {i, a} + v {i, j, l} - y i - (y i + y j) ≤ 1 - v S) ∧
    (∀ j ∈ S, ∀ k ∈ S, j ≠ i → k ≠ i → j ≠ k → v {i, j, a} + v {i, k, l} ≤ 1 + y i)

/-- Lemma S (all members safe), section 5. -/
theorem lemmaS (H : Game v) (z : Fin 5 → ℝ) (a b c : Fin 5) (h : [a, b, c].Nodup)
    (Sa : Safe v a {a, b, c} z) (Sb : Safe v b {a, b, c} z) (Sc : Safe v c {a, b, c} z)
    (pab_ab : v {a, b} ≤ z a + z b) (pab_ac : v {a, c} ≤ z a + z c)
    (pab_bc : v {b, c} ≤ z b + z c)
    (h5 : ∀ p q : Fin 5, p ≠ q → Pn v p q ≤ v {p, q})
    (hlt : z a + z b + z c < v {a, b, c}) :
    ∃ x ∈ VNM.core v, VNM.Dominates v x z := by
  obtain ⟨d, e, hn⟩ := rest3 a b c h
  obtain ⟨σ, s0, s1, s2, s3, s4⟩ := exists_perm a b c d e hn
  obtain ⟨D, hD⟩ : ∃ D, D = v {a, b, c} - (z a + z b + z c) := ⟨_, rfl⟩
  have D0 : 0 < D := by linarith
  let y : Fin 5 → ℝ := fun i => z (σ i) + D / 3
  have n := hn
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at n
  obtain ⟨⟨ab, ac, ad, ae⟩, ⟨bc, bd, be⟩, ⟨cd, ce⟩, de⟩ := n
  have ba := Ne.symm ab
  have ca := Ne.symm ac
  have cb := Ne.symm bc
  have ed := Ne.symm de
  have dS : d ∉ ({a, b, c} : Finset (Fin 5)) := by
    simp [Ne.symm ad, Ne.symm bd, Ne.symm cd]
  have eS : e ∉ ({a, b, c} : Finset (Fin 5)) := by
    simp [Ne.symm ae, Ne.symm be, Ne.symm ce]
  have hy : HS (pg v σ) y := by
    constructor
    · show z (σ 0) + D / 3 + (z (σ 1) + D / 3) + (z (σ 2) + D / 3) = pg v σ {0,1,2}
      rw [pg_triple, s0, s1, s2]; linarith
    · rw [pg_pair, s0, s1]; show v {a,b} ≤ z (σ 0) + D / 3 + (z (σ 1) + D / 3)
      rw [s0, s1]; linarith only [pab_ab, D0]
    · rw [pg_Pn, pg_pair, s0, s1]; exact h5 a b (by assumption)
    · rw [pg_pair, s0, s2]; show v {a,c} ≤ z (σ 0) + D / 3 + (z (σ 2) + D / 3)
      rw [s0, s2]; linarith only [pab_ac, D0]
    · rw [pg_Pn, pg_pair, s0, s2]; exact h5 a c (by assumption)
    · rw [pg_pair, s1, s2]; show v {b,c} ≤ z (σ 1) + D / 3 + (z (σ 2) + D / 3)
      rw [s1, s2]; linarith only [pab_bc, D0]
    · rw [pg_Pn, pg_pair, s1, s2]; exact h5 b c (by assumption)
    · exact pg_lev σ (by rw [s0, show y 0 = z a + D / 3 by simp only [y, s0]]; exact Sa.lev.mono (by linarith only [D0]))
    · have h1 := Sa.rows d e (by assumption) (by assumption) (by assumption)
      have e0 : y 0 = z a + D / 3 := by simp only [y, s0]
      simp only [pg_pair, pg_triple, s0, s1, s2, s3, s4, e0]
      linarith only [h1.1, D0]
    · have h1 := Sa.rows d e (by assumption) (by assumption) (by assumption)
      have e0 : y 0 = z a + D / 3 := by simp only [y, s0]
      have M : ({0,1,2,4} : Finset (Fin 5)).map σ.toEmbedding = Finset.univ.erase (σ 3) := by
        rw [show ({0,1,2,4} : Finset (Fin 5)) = Finset.univ.erase 3 by decide, map_erase_univ]
      simp only [pg_pair, pg_triple, s0, s1, s2, s3, s4, e0]
      unfold pg
      rw [M, s3]
      linarith only [h1.2.1, D0]
    · have h1 := Sa.rows d e (by assumption) (by assumption) (by assumption)
      have e0 : y 0 = z a + D / 3 := by simp only [y, s0]
      have e1 : y 1 = z b + D / 3 := by simp only [y, s1]
      have h2 := h1.2.2.1 b (by simp) (by assumption)
      simp only [pg_pair, pg_triple, s0, s1, s2, s3, s4, e0, e1]
      linarith only [h2, D0]
    · have h1 := Sa.rows d e (by assumption) (by assumption) (by assumption)
      have e0 : y 0 = z a + D / 3 := by simp only [y, s0]
      have e1 : y 1 = z b + D / 3 := by simp only [y, s1]
      have e2 : y 2 = z c + D / 3 := by simp only [y, s2]
      have h2 := h1.2.2.2 b (by simp) c (by simp) (by assumption) (by assumption) (by assumption)
      simp only [pg_pair, pg_triple, s0, s1, s2, s3, s4, e0, e1, e2]
      linarith only [h2, D0, hD]
    · have h1 := Sa.rows d e (by assumption) (by assumption) (by assumption)
      have e0 : y 0 = z a + D / 3 := by simp only [y, s0]
      have e2 : y 2 = z c + D / 3 := by simp only [y, s2]
      have h2 := h1.2.2.1 c (by simp) (by assumption)
      simp only [pg_pair, pg_triple, s0, s1, s2, s3, s4, e0, e2]
      linarith only [h2, D0]
    · have h1 := Sa.rows d e (by assumption) (by assumption) (by assumption)
      have e0 : y 0 = z a + D / 3 := by simp only [y, s0]
      have e1 : y 1 = z b + D / 3 := by simp only [y, s1]
      have e2 : y 2 = z c + D / 3 := by simp only [y, s2]
      have h2 := h1.2.2.2 c (by simp) b (by simp) (by assumption) (by assumption) (by assumption)
      simp only [pg_pair, pg_triple, s0, s1, s2, s3, s4, e0, e1, e2]
      linarith only [h2, D0, hD]
    · have h1 := Sa.rows d e (by assumption) (by assumption) (by assumption)
      have e0 : y 0 = z a + D / 3 := by simp only [y, s0]
      simp only [pg_pair, pg_triple, s0, s1, s2, s3, s4, e0]
      linarith only [h1.1, D0]
    · have h1 := Sa.rows e d (by assumption) (by assumption) (by assumption)
      have e0 : y 0 = z a + D / 3 := by simp only [y, s0]
      have M : ({0,1,2,3} : Finset (Fin 5)).map σ.toEmbedding = Finset.univ.erase (σ 4) := by
        rw [show ({0,1,2,3} : Finset (Fin 5)) = Finset.univ.erase 4 by decide, map_erase_univ]
      simp only [pg_pair, pg_triple, s0, s1, s2, s3, s4, e0]
      unfold pg
      rw [M, s4]
      linarith only [h1.2.1, D0]
    · have h1 := Sa.rows e d (by assumption) (by assumption) (by assumption)
      have e0 : y 0 = z a + D / 3 := by simp only [y, s0]
      have e1 : y 1 = z b + D / 3 := by simp only [y, s1]
      have h2 := h1.2.2.1 b (by simp) (by assumption)
      simp only [pg_pair, pg_triple, s0, s1, s2, s3, s4, e0, e1]
      linarith only [h2, D0]
    · have h1 := Sa.rows e d (by assumption) (by assumption) (by assumption)
      have e0 : y 0 = z a + D / 3 := by simp only [y, s0]
      have e1 : y 1 = z b + D / 3 := by simp only [y, s1]
      have e2 : y 2 = z c + D / 3 := by simp only [y, s2]
      have h2 := h1.2.2.2 b (by simp) c (by simp) (by assumption) (by assumption) (by assumption)
      simp only [pg_pair, pg_triple, s0, s1, s2, s3, s4, e0, e1, e2]
      linarith only [h2, D0, hD]
    · have h1 := Sa.rows e d (by assumption) (by assumption) (by assumption)
      have e0 : y 0 = z a + D / 3 := by simp only [y, s0]
      have e2 : y 2 = z c + D / 3 := by simp only [y, s2]
      have h2 := h1.2.2.1 c (by simp) (by assumption)
      simp only [pg_pair, pg_triple, s0, s1, s2, s3, s4, e0, e2]
      linarith only [h2, D0]
    · have h1 := Sa.rows e d (by assumption) (by assumption) (by assumption)
      have e0 : y 0 = z a + D / 3 := by simp only [y, s0]
      have e1 : y 1 = z b + D / 3 := by simp only [y, s1]
      have e2 : y 2 = z c + D / 3 := by simp only [y, s2]
      have h2 := h1.2.2.2 c (by simp) b (by simp) (by assumption) (by assumption) (by assumption)
      simp only [pg_pair, pg_triple, s0, s1, s2, s3, s4, e0, e1, e2]
      linarith only [h2, D0, hD]
    · exact pg_lev σ (by rw [s1, show y 1 = z b + D / 3 by simp only [y, s1]]; exact Sb.lev.mono (by linarith only [D0]))
    · have h1 := Sb.rows d e (by assumption) (by assumption) (by assumption)
      have e1 : y 1 = z b + D / 3 := by simp only [y, s1]
      simp only [pg_pair, pg_triple, s0, s1, s2, s3, s4, e1]
      linarith only [h1.1, D0]
    · have h1 := Sb.rows d e (by assumption) (by assumption) (by assumption)
      have e1 : y 1 = z b + D / 3 := by simp only [y, s1]
      have M : ({0,1,2,4} : Finset (Fin 5)).map σ.toEmbedding = Finset.univ.erase (σ 3) := by
        rw [show ({0,1,2,4} : Finset (Fin 5)) = Finset.univ.erase 3 by decide, map_erase_univ]
      simp only [pg_pair, pg_triple, s0, s1, s2, s3, s4, e1]
      unfold pg
      rw [M, s3]
      linarith only [h1.2.1, D0]
    · have h1 := Sb.rows d e (by assumption) (by assumption) (by assumption)
      have e0 : y 0 = z a + D / 3 := by simp only [y, s0]
      have e1 : y 1 = z b + D / 3 := by simp only [y, s1]
      have h2 := h1.2.2.1 a (by simp) (by assumption)
      try rw [Finset.insert_comm b a] at h2
      simp only [pg_pair, pg_triple, s0, s1, s2, s3, s4, e0, e1]
      linarith only [h2, D0]
    · have h1 := Sb.rows d e (by assumption) (by assumption) (by assumption)
      have e0 : y 0 = z a + D / 3 := by simp only [y, s0]
      have e1 : y 1 = z b + D / 3 := by simp only [y, s1]
      have e2 : y 2 = z c + D / 3 := by simp only [y, s2]
      have h2 := h1.2.2.2 a (by simp) c (by simp) (by assumption) (by assumption) (by assumption)
      try rw [Finset.insert_comm b a] at h2
      simp only [pg_pair, pg_triple, s0, s1, s2, s3, s4, e0, e1, e2]
      linarith only [h2, D0, hD]
    · have h1 := Sb.rows d e (by assumption) (by assumption) (by assumption)
      have e1 : y 1 = z b + D / 3 := by simp only [y, s1]
      have e2 : y 2 = z c + D / 3 := by simp only [y, s2]
      have h2 := h1.2.2.1 c (by simp) (by assumption)
      simp only [pg_pair, pg_triple, s0, s1, s2, s3, s4, e1, e2]
      linarith only [h2, D0]
    · have h1 := Sb.rows d e (by assumption) (by assumption) (by assumption)
      have e0 : y 0 = z a + D / 3 := by simp only [y, s0]
      have e1 : y 1 = z b + D / 3 := by simp only [y, s1]
      have e2 : y 2 = z c + D / 3 := by simp only [y, s2]
      have h2 := h1.2.2.2 c (by simp) a (by simp) (by assumption) (by assumption) (by assumption)
      try rw [Finset.insert_comm b a] at h2
      simp only [pg_pair, pg_triple, s0, s1, s2, s3, s4, e0, e1, e2]
      linarith only [h2, D0, hD]
    · have h1 := Sb.rows d e (by assumption) (by assumption) (by assumption)
      have e1 : y 1 = z b + D / 3 := by simp only [y, s1]
      simp only [pg_pair, pg_triple, s0, s1, s2, s3, s4, e1]
      linarith only [h1.1, D0]
    · have h1 := Sb.rows e d (by assumption) (by assumption) (by assumption)
      have e1 : y 1 = z b + D / 3 := by simp only [y, s1]
      have M : ({0,1,2,3} : Finset (Fin 5)).map σ.toEmbedding = Finset.univ.erase (σ 4) := by
        rw [show ({0,1,2,3} : Finset (Fin 5)) = Finset.univ.erase 4 by decide, map_erase_univ]
      simp only [pg_pair, pg_triple, s0, s1, s2, s3, s4, e1]
      unfold pg
      rw [M, s4]
      linarith only [h1.2.1, D0]
    · have h1 := Sb.rows e d (by assumption) (by assumption) (by assumption)
      have e0 : y 0 = z a + D / 3 := by simp only [y, s0]
      have e1 : y 1 = z b + D / 3 := by simp only [y, s1]
      have h2 := h1.2.2.1 a (by simp) (by assumption)
      try rw [Finset.insert_comm b a] at h2
      simp only [pg_pair, pg_triple, s0, s1, s2, s3, s4, e0, e1]
      linarith only [h2, D0]
    · have h1 := Sb.rows e d (by assumption) (by assumption) (by assumption)
      have e0 : y 0 = z a + D / 3 := by simp only [y, s0]
      have e1 : y 1 = z b + D / 3 := by simp only [y, s1]
      have e2 : y 2 = z c + D / 3 := by simp only [y, s2]
      have h2 := h1.2.2.2 a (by simp) c (by simp) (by assumption) (by assumption) (by assumption)
      try rw [Finset.insert_comm b a] at h2
      simp only [pg_pair, pg_triple, s0, s1, s2, s3, s4, e0, e1, e2]
      linarith only [h2, D0, hD]
    · have h1 := Sb.rows e d (by assumption) (by assumption) (by assumption)
      have e1 : y 1 = z b + D / 3 := by simp only [y, s1]
      have e2 : y 2 = z c + D / 3 := by simp only [y, s2]
      have h2 := h1.2.2.1 c (by simp) (by assumption)
      simp only [pg_pair, pg_triple, s0, s1, s2, s3, s4, e1, e2]
      linarith only [h2, D0]
    · have h1 := Sb.rows e d (by assumption) (by assumption) (by assumption)
      have e0 : y 0 = z a + D / 3 := by simp only [y, s0]
      have e1 : y 1 = z b + D / 3 := by simp only [y, s1]
      have e2 : y 2 = z c + D / 3 := by simp only [y, s2]
      have h2 := h1.2.2.2 c (by simp) a (by simp) (by assumption) (by assumption) (by assumption)
      try rw [Finset.insert_comm b a] at h2
      simp only [pg_pair, pg_triple, s0, s1, s2, s3, s4, e0, e1, e2]
      linarith only [h2, D0, hD]
    · exact pg_lev σ (by rw [s2, show y 2 = z c + D / 3 by simp only [y, s2]]; exact Sc.lev.mono (by linarith only [D0]))
    · have h1 := Sc.rows d e (by assumption) (by assumption) (by assumption)
      have e2 : y 2 = z c + D / 3 := by simp only [y, s2]
      simp only [pg_pair, pg_triple, s0, s1, s2, s3, s4, e2]
      linarith only [h1.1, D0]
    · have h1 := Sc.rows d e (by assumption) (by assumption) (by assumption)
      have e2 : y 2 = z c + D / 3 := by simp only [y, s2]
      have M : ({0,1,2,4} : Finset (Fin 5)).map σ.toEmbedding = Finset.univ.erase (σ 3) := by
        rw [show ({0,1,2,4} : Finset (Fin 5)) = Finset.univ.erase 3 by decide, map_erase_univ]
      simp only [pg_pair, pg_triple, s0, s1, s2, s3, s4, e2]
      unfold pg
      rw [M, s3]
      linarith only [h1.2.1, D0]
    · have h1 := Sc.rows d e (by assumption) (by assumption) (by assumption)
      have e0 : y 0 = z a + D / 3 := by simp only [y, s0]
      have e2 : y 2 = z c + D / 3 := by simp only [y, s2]
      have h2 := h1.2.2.1 a (by simp) (by assumption)
      try rw [Finset.insert_comm c a] at h2
      simp only [pg_pair, pg_triple, s0, s1, s2, s3, s4, e0, e2]
      linarith only [h2, D0]
    · have h1 := Sc.rows d e (by assumption) (by assumption) (by assumption)
      have e0 : y 0 = z a + D / 3 := by simp only [y, s0]
      have e1 : y 1 = z b + D / 3 := by simp only [y, s1]
      have e2 : y 2 = z c + D / 3 := by simp only [y, s2]
      have h2 := h1.2.2.2 a (by simp) b (by simp) (by assumption) (by assumption) (by assumption)
      try rw [Finset.insert_comm c a] at h2
      try rw [Finset.insert_comm c b] at h2
      simp only [pg_pair, pg_triple, s0, s1, s2, s3, s4, e0, e1, e2]
      linarith only [h2, D0, hD]
    · have h1 := Sc.rows d e (by assumption) (by assumption) (by assumption)
      have e1 : y 1 = z b + D / 3 := by simp only [y, s1]
      have e2 : y 2 = z c + D / 3 := by simp only [y, s2]
      have h2 := h1.2.2.1 b (by simp) (by assumption)
      try rw [Finset.insert_comm c b] at h2
      simp only [pg_pair, pg_triple, s0, s1, s2, s3, s4, e1, e2]
      linarith only [h2, D0]
    · have h1 := Sc.rows d e (by assumption) (by assumption) (by assumption)
      have e0 : y 0 = z a + D / 3 := by simp only [y, s0]
      have e1 : y 1 = z b + D / 3 := by simp only [y, s1]
      have e2 : y 2 = z c + D / 3 := by simp only [y, s2]
      have h2 := h1.2.2.2 b (by simp) a (by simp) (by assumption) (by assumption) (by assumption)
      try rw [Finset.insert_comm c b] at h2
      try rw [Finset.insert_comm c a] at h2
      simp only [pg_pair, pg_triple, s0, s1, s2, s3, s4, e0, e1, e2]
      linarith only [h2, D0, hD]
    · have h1 := Sc.rows d e (by assumption) (by assumption) (by assumption)
      have e2 : y 2 = z c + D / 3 := by simp only [y, s2]
      simp only [pg_pair, pg_triple, s0, s1, s2, s3, s4, e2]
      linarith only [h1.1, D0]
    · have h1 := Sc.rows e d (by assumption) (by assumption) (by assumption)
      have e2 : y 2 = z c + D / 3 := by simp only [y, s2]
      have M : ({0,1,2,3} : Finset (Fin 5)).map σ.toEmbedding = Finset.univ.erase (σ 4) := by
        rw [show ({0,1,2,3} : Finset (Fin 5)) = Finset.univ.erase 4 by decide, map_erase_univ]
      simp only [pg_pair, pg_triple, s0, s1, s2, s3, s4, e2]
      unfold pg
      rw [M, s4]
      linarith only [h1.2.1, D0]
    · have h1 := Sc.rows e d (by assumption) (by assumption) (by assumption)
      have e0 : y 0 = z a + D / 3 := by simp only [y, s0]
      have e2 : y 2 = z c + D / 3 := by simp only [y, s2]
      have h2 := h1.2.2.1 a (by simp) (by assumption)
      try rw [Finset.insert_comm c a] at h2
      simp only [pg_pair, pg_triple, s0, s1, s2, s3, s4, e0, e2]
      linarith only [h2, D0]
    · have h1 := Sc.rows e d (by assumption) (by assumption) (by assumption)
      have e0 : y 0 = z a + D / 3 := by simp only [y, s0]
      have e1 : y 1 = z b + D / 3 := by simp only [y, s1]
      have e2 : y 2 = z c + D / 3 := by simp only [y, s2]
      have h2 := h1.2.2.2 a (by simp) b (by simp) (by assumption) (by assumption) (by assumption)
      try rw [Finset.insert_comm c a] at h2
      try rw [Finset.insert_comm c b] at h2
      simp only [pg_pair, pg_triple, s0, s1, s2, s3, s4, e0, e1, e2]
      linarith only [h2, D0, hD]
    · have h1 := Sc.rows e d (by assumption) (by assumption) (by assumption)
      have e1 : y 1 = z b + D / 3 := by simp only [y, s1]
      have e2 : y 2 = z c + D / 3 := by simp only [y, s2]
      have h2 := h1.2.2.1 b (by simp) (by assumption)
      try rw [Finset.insert_comm c b] at h2
      simp only [pg_pair, pg_triple, s0, s1, s2, s3, s4, e1, e2]
      linarith only [h2, D0]
    · have h1 := Sc.rows e d (by assumption) (by assumption) (by assumption)
      have e0 : y 0 = z a + D / 3 := by simp only [y, s0]
      have e1 : y 1 = z b + D / 3 := by simp only [y, s1]
      have e2 : y 2 = z c + D / 3 := by simp only [y, s2]
      have h2 := h1.2.2.2 b (by simp) a (by simp) (by assumption) (by assumption) (by assumption)
      try rw [Finset.insert_comm c b] at h2
      try rw [Finset.insert_comm c a] at h2
      simp only [pg_pair, pg_triple, s0, s1, s2, s3, s4, e0, e1, e2]
      linarith only [h2, D0, hD]
  obtain ⟨x, hx, f0, f1, f2⟩ := coreS (pg_game σ H) y hy
  refine ⟨_, pg_core σ hx, {a, b, c}, Finset.insert_nonempty _ _, ?_, ?_⟩
  all_goals
    have xa : x (σ.symm a) = z a + D / 3 := by
      rw [← s0, Equiv.symm_apply_apply, f0]
    have xb : x (σ.symm b) = z b + D / 3 := by
      rw [← s1, Equiv.symm_apply_apply, f1]
    have xc : x (σ.symm c) = z c + D / 3 := by
      rw [← s2, Equiv.symm_apply_apply, f2]
  · rw [sum3 _ a b c h]
    show x (σ.symm a) + x (σ.symm b) + x (σ.symm c) ≤ v {a, b, c}
    linarith
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · show _ < x (σ.symm _); linarith
    · show _ < x (σ.symm _); linarith
    · show _ < x (σ.symm _); linarith

/-! ## Lemma C (section 6) -/

theorem lemmaC (H : Game v) (z : Fin 5 → ℝ) (hz : z ∈ VNM.imputations v) (t : Fin 5)
    (hp : ∀ p q : Fin 5, p ≠ q → v {p, q} ≤ z p + z q)
    (ht : ∀ a b c : Fin 5, [a, b, c].Nodup → v {a, b, c} ≤ z a + z b + z c)
    (hlt : ∑ i ∈ Finset.univ.erase t, z i < v (Finset.univ.erase t))
    (harm : ∀ i, i ≠ t → v {t, i} - (1 - v (Finset.univ.erase t)) ≤ z i) :
    ∃ x ∈ VNM.core v, VNM.Dominates v x z :=
  theoremC H z t (fun i _ => by have := hz.2 i; rwa [H.single] at this)
    (fun p q _ _ h => hp p q h) (fun a b c _ _ _ h => ht a b c h) hlt harm

/-! ## The gluing theorem (section 7) -/

/-- An imputation that holds every pair, triple and four-set is in the core. -/
theorem core_of_held (H : Game v) (z : Fin 5 → ℝ) (hz : z ∈ VNM.imputations v)
    (P2 : ∀ p q : Fin 5, p ≠ q → v {p, q} ≤ z p + z q)
    (P3 : ∀ a b c : Fin 5, [a, b, c].Nodup → v {a, b, c} ≤ z a + z b + z c)
    (P4 : ∀ t : Fin 5, v (Finset.univ.erase t) ≤ ∑ i ∈ Finset.univ.erase t, z i) :
    z ∈ VNM.core v := by
  have z0 : ∀ i, 0 ≤ z i := fun i => by have := hz.2 i; rwa [H.single] at this
  have zs : ∑ i, z i = 1 := by rw [hz.1, H.univ]
  refine ⟨hz, fun S => ?_⟩
  have card : S.card ≤ 5 := le_of_le_of_eq (Finset.card_le_univ S) (by simp)
  obtain h | h | h | h | h | h : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 ∨ S.card = 3 ∨
      S.card = 4 ∨ S.card = 5 := by omega
  · rw [Finset.card_eq_zero] at h; subst h; rw [Finset.sum_empty]; exact H.empty
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h
    rw [Finset.sum_singleton, H.single]; exact z0 a
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 h
    rw [Finset.sum_pair hab]; exact P2 a b hab
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 h
    have hn : [a, b, c].Nodup := by simp [hab, hac, hbc]
    rw [sum3 z a b c hn]; exact P3 a b c hn
  · have : Sᶜ.card = 1 := by rw [Finset.card_compl, h]; rfl
    obtain ⟨t, ht⟩ := Finset.card_eq_one.1 this
    have : S = Finset.univ.erase t := by
      rw [← compl_compl S, ht]; ext; simp
    subst this
    exact P4 t
  · have : S = Finset.univ := Finset.eq_univ_of_card S (by rw [h]; rfl)
    subst this; rw [zs, H.univ]

/-- The gluing theorem.  `K` contains the core and every `Kh h`; if every player `h` has the
properties (L), (B1), (B2), (B3), then every imputation outside `K` is dominated by a point of `K`. -/
theorem gluing (H : Game v) (h5 : ∀ p q : Fin 5, p ≠ q → Pn v p q ≤ v {p, q})
    (K : Set (Fin 5 → ℝ)) (Kh : Fin 5 → Set (Fin 5 → ℝ))
    (hcore : VNM.core v ⊆ K) (hKh : ∀ h, Kh h ⊆ K)
    (L : ∀ h : Fin 5, ∀ z ∈ VNM.imputations v, z ∉ K → ¬ Lev v h (z h) →
      ∃ x ∈ Kh h ∪ VNM.core v, VNM.Dominates v x z)
    (B1 : ∀ h j : Fin 5, j ≠ h → ∀ z ∈ VNM.imputations v, z ∉ K → z h + z j < v {h, j} →
      Lev v h (z h) → ¬ Thr v h j (z h) → ∃ x ∈ Kh h ∪ VNM.core v, VNM.Dominates v x z)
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
    by_cases tp : Thr v p q (z p)
    · by_cases tq : Thr v q p (z q)
      · exact ofCore (lemmaP H z p q hpq tp tq hlt (h5 p q hpq))
      · refine inK q (B1 q p hpq z hz hzK ?_ (lv' q) tq)
        rw [Finset.pair_comm, add_comm]; exact hlt
    · exact inK p (B1 p q (Ne.symm hpq) z hz hzK hlt (lv' p) tp)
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

/-! ## Witnesses for Lemmas P and S (the game `wv` of `AboveTops`) -/

theorem witnessP : ∃ x ∈ VNM.core wv, VNM.Dominates wv x zB := by
  have c : wv {0, 1} = 3/10 := by rw [wv_card _ 2 (by rfl)]; norm_num
  have thr : ∀ p q : Fin 5, p ≠ q → Thr wv p q (7/100) := by
    intro p q _
    have a := w_above p (7/100) le_rfl
    refine ⟨a.lev, a.arm, fun U _ hU hp _ _ _ => Or.inl ?_⟩
    have two : ∀ j, j ≠ p → wv {p, j} = 3/10 := fun j hj => by
      rw [wv_card _ 2 (Finset.card_pair hj.symm)]; norm_num
    have X0 : X wv p U = -(1/10) := by
      unfold X
      rw [Finset.sum_congr rfl fun j hj => two j (Finset.ne_of_mem_erase hj), Finset.sum_const,
        Finset.card_erase_of_mem hp, hU, wv_card U 3 hU]
      norm_num
    rw [X0]; exact (w_above p _ (by norm_num)).lev
  refine lemmaP wgame zB 0 1 (by decide) (thr 0 1 (by decide)) (thr 1 0 (by decide)) ?_ ?_
  · rw [c]; show (7:ℝ)/100 + 7/100 < 3/10; norm_num
  · rw [w_pn _ _ (by decide), c]; norm_num

theorem witnessS : ∃ x ∈ VNM.core wv, VNM.Dominates wv x zA := by
  have two : ∀ p q : Fin 5, p ≠ q → wv {p, q} = 3/10 := fun p q h => by
    rw [wv_card _ 2 (Finset.card_pair h)]; norm_num
  have three : ∀ p q r : Fin 5, p ≠ q → p ≠ r → q ≠ r → wv {p, q, r} = 1/2 := by
    intro p q r a b c
    have : ({p, q, r} : Finset (Fin 5)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [a, b]), Finset.card_pair c]
    rw [wv_card _ 3 this]; norm_num
  have zS : ∀ i ∈ ({0, 1, 2} : Finset (Fin 5)), zA i = 15/100 := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> rfl
  have safe : ∀ i ∈ ({0, 1, 2} : Finset (Fin 5)), Safe wv i {0, 1, 2} zA := by
    intro i hi
    refine ⟨by rw [zS i hi]; exact (w_above i _ (by norm_num)).lev, fun a l ha hl al => ?_⟩
    have ne : ∀ s ∈ ({0, 1, 2} : Finset (Fin 5)), ∀ t : Fin 5, t ∉ ({0, 1, 2} : Finset (Fin 5)) →
        s ≠ t := fun s hs t ht e => ht (e ▸ hs)
    have vS : wv {0, 1, 2} = 1/2 := three 0 1 2 (by decide) (by decide) (by decide)
    have four : wv (Finset.univ.erase a) = 7/10 := by
      have : (Finset.univ.erase a : Finset (Fin 5)).card = 4 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl
      rw [wv_card _ 4 this]; norm_num
    refine ⟨?_, ?_, fun j hj ji => ?_, fun j hj k hk ji ki _ => ?_⟩
    · rw [three i a l (ne i hi a ha) (ne i hi l hl) al, vS, zS i hi]; norm_num
    · rw [two i a (ne i hi a ha), four, zS i hi]; norm_num
    · rw [two i a (ne i hi a ha), three i j l ji.symm (ne i hi l hl) (ne j hj l hl), vS,
        zS i hi, zS j hj]
      norm_num
    · rw [three i j a ji.symm (ne i hi a ha) (ne j hj a ha),
        three i k l ki.symm (ne i hi l hl) (ne k hk l hl), zS i hi]
      norm_num
  refine lemmaS wgame zA 0 1 2 (by decide) (safe 0 (by decide)) (safe 1 (by decide))
    (safe 2 (by decide)) ?_ ?_ ?_ (fun p q h => ?_) ?_
  · rw [two _ _ (by decide)]; show (3:ℝ)/10 ≤ 15/100 + 15/100; norm_num
  · rw [two _ _ (by decide)]; show (3:ℝ)/10 ≤ 15/100 + 15/100; norm_num
  · rw [two _ _ (by decide)]; show (3:ℝ)/10 ≤ 15/100 + 15/100; norm_num
  · rw [w_pn p q h, two p q h]; norm_num
  · rw [three 0 1 2 (by decide) (by decide) (by decide)]
    show (15:ℝ)/100 + 15/100 + 15/100 < 1/2; norm_num

#print axioms lemmaP
#print axioms lemmaS
#print axioms lemmaC
#print axioms gluing
#print axioms witnessP
#print axioms witnessS

end VNM.Tops
