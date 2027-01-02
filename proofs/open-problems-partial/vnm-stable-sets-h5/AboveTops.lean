import StableSets

/-!
# Stable sets above the tops (Theorem D, sections 103 to 105 of RULE-M4-s105-frozen-v2)

Five players, `v univ = 1`, singletons 0, pairs in [.28, .35], triples in [.45, .55],
four-sets in [.65, .72], `v ∅ <= 0`.  Superadditivity (of the six-player constant-sum game,
equivalent to superadditivity of `v` when `v univ = 1`) is assumed in the text but no
certificate uses any of its rows; only `v ∅ <= 0`, which follows from it, is needed.  The certificates for the two elimination lemmas were produced by an
exact simplex (`results/lemma-checker/systems.py`) and are checked here by `linarith`.
-/

open Finset

namespace VNM.Tops

variable {v : Finset (Fin 5) → ℝ}

structure Game (v : Finset (Fin 5) → ℝ) : Prop where
  univ : v Finset.univ = 1
  single : ∀ i, v {i} = 0
  two : ∀ S : Finset (Fin 5), S.card = 2 → 7/25 ≤ v S ∧ v S ≤ 7/20
  three : ∀ S : Finset (Fin 5), S.card = 3 → 9/20 ≤ v S ∧ v S ≤ 11/20
  four : ∀ S : Finset (Fin 5), S.card = 4 → 13/20 ≤ v S ∧ v S ≤ 18/25
  empty : v ∅ ≤ 0

/-- The free share of player `i` over a triple `U`: `v(U) - v(is) - v(it)`. -/
def X (v : Finset (Fin 5) → ℝ) (i : Fin 5) (U : Finset (Fin 5)) : ℝ :=
  v U - ∑ j ∈ U.erase i, v {i, j}

/-- `t` is at least every expression whose maximum is `l_i`. -/
def Lev (v : Finset (Fin 5) → ℝ) (i : Fin 5) (t : ℝ) : Prop :=
  (∑ j ∈ Finset.univ.erase i, v {i, j} - 1) / 3 ≤ t ∧
  ∀ x y : Fin 5, x ≠ i → y ≠ i → x ≠ y →
    (v {i, x} + v {i, y} + v (Finset.univ \ {x, y}) - 1) / 2 ≤ t

/-- `t >= v(iu) - m_u` for all `u`. -/
def Arm (v : Finset (Fin 5) → ℝ) (i : Fin 5) (t : ℝ) : Prop :=
  ∀ u, u ≠ i → v {i, u} - (1 - v (Finset.univ.erase u)) ≤ t

/-- All triples through `i` except at most one (`T`) satisfy `t >= l_i + E_U`. -/
def Exc (v : Finset (Fin 5) → ℝ) (i : Fin 5) (t : ℝ) : Prop :=
  ∃ T : Finset (Fin 5), ∀ U : Finset (Fin 5), U.card = 3 → i ∈ U → U ≠ T →
    Lev v i ((t - X v i U) / 2)

/-- The pair number `P_pq`. -/
noncomputable def Pn (v : Finset (Fin 5) → ℝ) (p q : Fin 5) : ℝ :=
  (∑ j ∈ Finset.univ \ {p, q}, v {p, q, j} - 1) / 2

theorem X_eq (i s t : Fin 5) (U A B : Finset (Fin 5)) (h : U.erase i = {s, t}) (hst : s ≠ t)
    (hs : ({i, s} : Finset (Fin 5)) = A) (ht : ({i, t} : Finset (Fin 5)) = B) :
    X v i U = v U - v A - v B := by
  unfold X; rw [h, Finset.sum_pair hst, hs, ht]; ring

theorem lev_pos (H : Game v) {i : Fin 5} {t : ℝ} (h : Lev v i t) : 0 ≤ t := by
  have h1 := h.1
  have h2 : ∑ j ∈ Finset.univ.erase i, (7/25 : ℝ) ≤ ∑ j ∈ Finset.univ.erase i, v {i, j} := by
    refine Finset.sum_le_sum fun j hj => (H.two _ ?_).1
    rw [Finset.card_pair (Finset.ne_of_mem_erase hj).symm]
  have c : (Finset.univ.erase i).card = 4 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl
  rw [Finset.sum_const, c, nsmul_eq_mul, Nat.cast_ofNat] at h2
  linarith

theorem exists_max (L : List ℝ) (h : L ≠ []) : ∃ m ∈ L, ∀ l ∈ L, l ≤ m := by
  have hne : L.toFinset.Nonempty := by
    simpa [Finset.nonempty_iff_ne_empty, List.toFinset_eq_empty_iff] using h
  refine ⟨L.toFinset.max' hne, ?_, fun l hl => Finset.le_max' _ _ (List.mem_toFinset.2 hl)⟩
  exact List.mem_toFinset.1 (Finset.max'_mem _ _)

theorem between (L U : List ℝ) (h : L ≠ []) (hLU : ∀ l ∈ L, ∀ u ∈ U, l ≤ u) :
    ∃ t, (∀ l ∈ L, l ≤ t) ∧ ∀ u ∈ U, t ≤ u := by
  obtain ⟨m, hm, hmax⟩ := exists_max L h
  exact ⟨m, hmax, fun u hu => hLU m hm u hu⟩

theorem three_free (a2 a3 a4 b2 b3 b4 s : ℝ) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3) (h4 : a4 ≤ b4)
    (hl : a2 + a3 + a4 ≤ s) (hu : s ≤ b2 + b3 + b4) :
    ∃ x2 x3 x4, a2 ≤ x2 ∧ x2 ≤ b2 ∧ a3 ≤ x3 ∧ x3 ≤ b3 ∧ a4 ≤ x4 ∧ x4 ≤ b4 ∧
      x2 + x3 + x4 = s := by
  refine ⟨max a2 (s - b3 - b4), max a3 (s - max a2 (s - b3 - b4) - b4),
    s - max a2 (s - b3 - b4) - max a3 (s - max a2 (s - b3 - b4) - b4), ?_⟩
  rcases max_cases a2 (s - b3 - b4) with ⟨e2, c2⟩ | ⟨e2, c2⟩ <;> rw [e2]
  · rcases max_cases a3 (s - a2 - b4) with ⟨e3, c3⟩ | ⟨e3, c3⟩ <;> rw [e3] <;>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · rcases max_cases a3 (s - (s - b3 - b4) - b4) with ⟨e3, c3⟩ | ⟨e3, c3⟩ <;> rw [e3] <;>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem sets5 : ∀ S : Finset (Fin 5), S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {2} ∨ S = {3} ∨ S = {4} ∨
    S = {0,1} ∨ S = {0,2} ∨ S = {0,3} ∨ S = {0,4} ∨ S = {1,2} ∨ S = {1,3} ∨ S = {1,4} ∨
    S = {2,3} ∨ S = {2,4} ∨ S = {3,4} ∨ S = {0,1,2} ∨ S = {0,1,3} ∨ S = {0,1,4} ∨
    S = {0,2,3} ∨ S = {0,2,4} ∨ S = {0,3,4} ∨ S = {1,2,3} ∨ S = {1,2,4} ∨ S = {1,3,4} ∨
    S = {2,3,4} ∨ S = {0,1,2,3} ∨ S = {0,1,2,4} ∨ S = {0,1,3,4} ∨ S = {0,2,3,4} ∨
    S = {1,2,3,4} ∨ S = Finset.univ := by decide

theorem sum3 (x : Fin 5 → ℝ) (a b c : Fin 5) (h : [a, b, c].Nodup) :
    ∑ i ∈ ({a, b, c} : Finset (Fin 5)), x i = x a + x b + x c := by
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil] at h
  rw [Finset.sum_insert (by simp [h.1.1, h.1.2.1]), Finset.sum_pair h.2.1.1, add_assoc]

theorem sum4 (x : Fin 5 → ℝ) (a b c d : Fin 5) (h : [a, b, c, d].Nodup) :
    ∑ i ∈ ({a, b, c, d} : Finset (Fin 5)), x i = x a + x b + x c + x d := by
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil] at h
  rw [Finset.sum_insert (by simp [h.1.1, h.1.2.1, h.1.2.2.1]), sum3 x b c d (by simp [h.2.1, h.2.2.1])]
  ring

theorem lev0 {t : ℝ} (h : Lev v 0 t) :
    (v ({0,1} : Finset (Fin 5)) + v ({0,2} : Finset (Fin 5)) + v ({0,3} : Finset (Fin 5)) + v ({0,4} : Finset (Fin 5)) - 1) / 3 ≤ t ∧
    (v ({0,1} : Finset (Fin 5)) + v ({0,2} : Finset (Fin 5)) + v ({0,3,4} : Finset (Fin 5)) - 1) / 2 ≤ t ∧
    (v ({0,1} : Finset (Fin 5)) + v ({0,3} : Finset (Fin 5)) + v ({0,2,4} : Finset (Fin 5)) - 1) / 2 ≤ t ∧
    (v ({0,1} : Finset (Fin 5)) + v ({0,4} : Finset (Fin 5)) + v ({0,2,3} : Finset (Fin 5)) - 1) / 2 ≤ t ∧
    (v ({0,2} : Finset (Fin 5)) + v ({0,3} : Finset (Fin 5)) + v ({0,1,4} : Finset (Fin 5)) - 1) / 2 ≤ t ∧
    (v ({0,2} : Finset (Fin 5)) + v ({0,4} : Finset (Fin 5)) + v ({0,1,3} : Finset (Fin 5)) - 1) / 2 ≤ t ∧
    (v ({0,3} : Finset (Fin 5)) + v ({0,4} : Finset (Fin 5)) + v ({0,1,2} : Finset (Fin 5)) - 1) / 2 ≤ t := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := h.1
    rw [show (Finset.univ.erase 0 : Finset (Fin 5)) = {1,2,3,4} from by decide,
      Finset.sum_insert (by decide), sum3 _ 2 3 4 (by decide)] at h1
    linear_combination h1
  · have h1 := h.2 1 2 (by decide) (by decide) (by decide)
    have e1 : (Finset.univ \ {1,2} : Finset (Fin 5)) = {0,3,4} := by decide
    rw [e1] at h1
    exact h1
  · have h1 := h.2 1 3 (by decide) (by decide) (by decide)
    have e1 : (Finset.univ \ {1,3} : Finset (Fin 5)) = {0,2,4} := by decide
    rw [e1] at h1
    exact h1
  · have h1 := h.2 1 4 (by decide) (by decide) (by decide)
    have e1 : (Finset.univ \ {1,4} : Finset (Fin 5)) = {0,2,3} := by decide
    rw [e1] at h1
    exact h1
  · have h1 := h.2 2 3 (by decide) (by decide) (by decide)
    have e1 : (Finset.univ \ {2,3} : Finset (Fin 5)) = {0,1,4} := by decide
    rw [e1] at h1
    exact h1
  · have h1 := h.2 2 4 (by decide) (by decide) (by decide)
    have e1 : (Finset.univ \ {2,4} : Finset (Fin 5)) = {0,1,3} := by decide
    rw [e1] at h1
    exact h1
  · have h1 := h.2 3 4 (by decide) (by decide) (by decide)
    have e1 : (Finset.univ \ {3,4} : Finset (Fin 5)) = {0,1,2} := by decide
    rw [e1] at h1
    exact h1

theorem arm0 {t : ℝ} (h : Arm v 0 t) :
    v ({0,1} : Finset (Fin 5)) - (1 - v ({0,2,3,4} : Finset (Fin 5))) ≤ t ∧
    v ({0,2} : Finset (Fin 5)) - (1 - v ({0,1,3,4} : Finset (Fin 5))) ≤ t ∧
    v ({0,3} : Finset (Fin 5)) - (1 - v ({0,1,2,4} : Finset (Fin 5))) ≤ t ∧
    v ({0,4} : Finset (Fin 5)) - (1 - v ({0,1,2,3} : Finset (Fin 5))) ≤ t := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 := h 1 (by decide)
    have e1 : (Finset.univ.erase 1 : Finset (Fin 5)) = {0,2,3,4} := by decide
    rw [e1] at h1
    exact h1
  · have h1 := h 2 (by decide)
    have e1 : (Finset.univ.erase 2 : Finset (Fin 5)) = {0,1,3,4} := by decide
    rw [e1] at h1
    exact h1
  · have h1 := h 3 (by decide)
    have e1 : (Finset.univ.erase 3 : Finset (Fin 5)) = {0,1,2,4} := by decide
    rw [e1] at h1
    exact h1
  · have h1 := h 4 (by decide)
    have e1 : (Finset.univ.erase 4 : Finset (Fin 5)) = {0,1,2,3} := by decide
    rw [e1] at h1
    exact h1

theorem exc0 {t : ℝ} (h : Exc v 0 t) :
    (Lev v 0 ((t - (v ({0,1,3} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({0,3} : Finset (Fin 5)))) / 2) ∧ Lev v 0 ((t - (v ({0,1,4} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({0,4} : Finset (Fin 5)))) / 2) ∧ Lev v 0 ((t - (v ({0,2,3} : Finset (Fin 5)) - v ({0,2} : Finset (Fin 5)) - v ({0,3} : Finset (Fin 5)))) / 2) ∧ Lev v 0 ((t - (v ({0,2,4} : Finset (Fin 5)) - v ({0,2} : Finset (Fin 5)) - v ({0,4} : Finset (Fin 5)))) / 2) ∧ Lev v 0 ((t - (v ({0,3,4} : Finset (Fin 5)) - v ({0,3} : Finset (Fin 5)) - v ({0,4} : Finset (Fin 5)))) / 2)) ∨
    (Lev v 0 ((t - (v ({0,1,2} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({0,2} : Finset (Fin 5)))) / 2) ∧ Lev v 0 ((t - (v ({0,1,4} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({0,4} : Finset (Fin 5)))) / 2) ∧ Lev v 0 ((t - (v ({0,2,3} : Finset (Fin 5)) - v ({0,2} : Finset (Fin 5)) - v ({0,3} : Finset (Fin 5)))) / 2) ∧ Lev v 0 ((t - (v ({0,2,4} : Finset (Fin 5)) - v ({0,2} : Finset (Fin 5)) - v ({0,4} : Finset (Fin 5)))) / 2) ∧ Lev v 0 ((t - (v ({0,3,4} : Finset (Fin 5)) - v ({0,3} : Finset (Fin 5)) - v ({0,4} : Finset (Fin 5)))) / 2)) ∨
    (Lev v 0 ((t - (v ({0,1,2} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({0,2} : Finset (Fin 5)))) / 2) ∧ Lev v 0 ((t - (v ({0,1,3} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({0,3} : Finset (Fin 5)))) / 2) ∧ Lev v 0 ((t - (v ({0,2,3} : Finset (Fin 5)) - v ({0,2} : Finset (Fin 5)) - v ({0,3} : Finset (Fin 5)))) / 2) ∧ Lev v 0 ((t - (v ({0,2,4} : Finset (Fin 5)) - v ({0,2} : Finset (Fin 5)) - v ({0,4} : Finset (Fin 5)))) / 2) ∧ Lev v 0 ((t - (v ({0,3,4} : Finset (Fin 5)) - v ({0,3} : Finset (Fin 5)) - v ({0,4} : Finset (Fin 5)))) / 2)) ∨
    (Lev v 0 ((t - (v ({0,1,2} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({0,2} : Finset (Fin 5)))) / 2) ∧ Lev v 0 ((t - (v ({0,1,3} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({0,3} : Finset (Fin 5)))) / 2) ∧ Lev v 0 ((t - (v ({0,1,4} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({0,4} : Finset (Fin 5)))) / 2) ∧ Lev v 0 ((t - (v ({0,2,4} : Finset (Fin 5)) - v ({0,2} : Finset (Fin 5)) - v ({0,4} : Finset (Fin 5)))) / 2) ∧ Lev v 0 ((t - (v ({0,3,4} : Finset (Fin 5)) - v ({0,3} : Finset (Fin 5)) - v ({0,4} : Finset (Fin 5)))) / 2)) ∨
    (Lev v 0 ((t - (v ({0,1,2} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({0,2} : Finset (Fin 5)))) / 2) ∧ Lev v 0 ((t - (v ({0,1,3} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({0,3} : Finset (Fin 5)))) / 2) ∧ Lev v 0 ((t - (v ({0,1,4} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({0,4} : Finset (Fin 5)))) / 2) ∧ Lev v 0 ((t - (v ({0,2,3} : Finset (Fin 5)) - v ({0,2} : Finset (Fin 5)) - v ({0,3} : Finset (Fin 5)))) / 2) ∧ Lev v 0 ((t - (v ({0,3,4} : Finset (Fin 5)) - v ({0,3} : Finset (Fin 5)) - v ({0,4} : Finset (Fin 5)))) / 2)) ∨
    (Lev v 0 ((t - (v ({0,1,2} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({0,2} : Finset (Fin 5)))) / 2) ∧ Lev v 0 ((t - (v ({0,1,3} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({0,3} : Finset (Fin 5)))) / 2) ∧ Lev v 0 ((t - (v ({0,1,4} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({0,4} : Finset (Fin 5)))) / 2) ∧ Lev v 0 ((t - (v ({0,2,3} : Finset (Fin 5)) - v ({0,2} : Finset (Fin 5)) - v ({0,3} : Finset (Fin 5)))) / 2) ∧ Lev v 0 ((t - (v ({0,2,4} : Finset (Fin 5)) - v ({0,2} : Finset (Fin 5)) - v ({0,4} : Finset (Fin 5)))) / 2)) := by
  obtain ⟨T, hT⟩ := h
  have g0 : ({0,1,2} : Finset (Fin 5)) ≠ T → Lev v 0 ((t - (v ({0,1,2} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({0,2} : Finset (Fin 5)))) / 2) := by
    intro hne
    have h1 := hT _ (by decide : ({0,1,2} : Finset (Fin 5)).card = 3) (by decide) hne
    rwa [X_eq 0 1 2 ({0,1,2} : Finset (Fin 5)) ({0,1} : Finset (Fin 5)) ({0,2} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide)] at h1
  have g1 : ({0,1,3} : Finset (Fin 5)) ≠ T → Lev v 0 ((t - (v ({0,1,3} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({0,3} : Finset (Fin 5)))) / 2) := by
    intro hne
    have h1 := hT _ (by decide : ({0,1,3} : Finset (Fin 5)).card = 3) (by decide) hne
    rwa [X_eq 0 1 3 ({0,1,3} : Finset (Fin 5)) ({0,1} : Finset (Fin 5)) ({0,3} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide)] at h1
  have g2 : ({0,1,4} : Finset (Fin 5)) ≠ T → Lev v 0 ((t - (v ({0,1,4} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({0,4} : Finset (Fin 5)))) / 2) := by
    intro hne
    have h1 := hT _ (by decide : ({0,1,4} : Finset (Fin 5)).card = 3) (by decide) hne
    rwa [X_eq 0 1 4 ({0,1,4} : Finset (Fin 5)) ({0,1} : Finset (Fin 5)) ({0,4} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide)] at h1
  have g3 : ({0,2,3} : Finset (Fin 5)) ≠ T → Lev v 0 ((t - (v ({0,2,3} : Finset (Fin 5)) - v ({0,2} : Finset (Fin 5)) - v ({0,3} : Finset (Fin 5)))) / 2) := by
    intro hne
    have h1 := hT _ (by decide : ({0,2,3} : Finset (Fin 5)).card = 3) (by decide) hne
    rwa [X_eq 0 2 3 ({0,2,3} : Finset (Fin 5)) ({0,2} : Finset (Fin 5)) ({0,3} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide)] at h1
  have g4 : ({0,2,4} : Finset (Fin 5)) ≠ T → Lev v 0 ((t - (v ({0,2,4} : Finset (Fin 5)) - v ({0,2} : Finset (Fin 5)) - v ({0,4} : Finset (Fin 5)))) / 2) := by
    intro hne
    have h1 := hT _ (by decide : ({0,2,4} : Finset (Fin 5)).card = 3) (by decide) hne
    rwa [X_eq 0 2 4 ({0,2,4} : Finset (Fin 5)) ({0,2} : Finset (Fin 5)) ({0,4} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide)] at h1
  have g5 : ({0,3,4} : Finset (Fin 5)) ≠ T → Lev v 0 ((t - (v ({0,3,4} : Finset (Fin 5)) - v ({0,3} : Finset (Fin 5)) - v ({0,4} : Finset (Fin 5)))) / 2) := by
    intro hne
    have h1 := hT _ (by decide : ({0,3,4} : Finset (Fin 5)).card = 3) (by decide) hne
    rwa [X_eq 0 3 4 ({0,3,4} : Finset (Fin 5)) ({0,3} : Finset (Fin 5)) ({0,4} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide)] at h1
  by_cases h0 : T = ({0,1,2} : Finset (Fin 5))
  · subst h0
    exact Or.inl (⟨g1 (by decide), g2 (by decide), g3 (by decide), g4 (by decide), g5 (by decide)⟩)
  by_cases h1 : T = ({0,1,3} : Finset (Fin 5))
  · subst h1
    exact Or.inr (Or.inl (⟨g0 (by decide), g2 (by decide), g3 (by decide), g4 (by decide), g5 (by decide)⟩))
  by_cases h2 : T = ({0,1,4} : Finset (Fin 5))
  · subst h2
    exact Or.inr (Or.inr (Or.inl (⟨g0 (by decide), g1 (by decide), g3 (by decide), g4 (by decide), g5 (by decide)⟩)))
  by_cases h3 : T = ({0,2,3} : Finset (Fin 5))
  · subst h3
    exact Or.inr (Or.inr (Or.inr (Or.inl (⟨g0 (by decide), g1 (by decide), g2 (by decide), g4 (by decide), g5 (by decide)⟩))))
  by_cases h4 : T = ({0,2,4} : Finset (Fin 5))
  · subst h4
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨g0 (by decide), g1 (by decide), g2 (by decide), g3 (by decide), g5 (by decide)⟩)))))
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨g0 (Ne.symm h0), g1 (Ne.symm h1), g2 (Ne.symm h2), g3 (Ne.symm h3), g4 (Ne.symm h4)⟩)))))

theorem lev1 {t : ℝ} (h : Lev v 1 t) :
    (v ({0,1} : Finset (Fin 5)) + v ({1,2} : Finset (Fin 5)) + v ({1,3} : Finset (Fin 5)) + v ({1,4} : Finset (Fin 5)) - 1) / 3 ≤ t ∧
    (v ({0,1} : Finset (Fin 5)) + v ({1,2} : Finset (Fin 5)) + v ({1,3,4} : Finset (Fin 5)) - 1) / 2 ≤ t ∧
    (v ({0,1} : Finset (Fin 5)) + v ({1,3} : Finset (Fin 5)) + v ({1,2,4} : Finset (Fin 5)) - 1) / 2 ≤ t ∧
    (v ({0,1} : Finset (Fin 5)) + v ({1,4} : Finset (Fin 5)) + v ({1,2,3} : Finset (Fin 5)) - 1) / 2 ≤ t ∧
    (v ({1,2} : Finset (Fin 5)) + v ({1,3} : Finset (Fin 5)) + v ({0,1,4} : Finset (Fin 5)) - 1) / 2 ≤ t ∧
    (v ({1,2} : Finset (Fin 5)) + v ({1,4} : Finset (Fin 5)) + v ({0,1,3} : Finset (Fin 5)) - 1) / 2 ≤ t ∧
    (v ({1,3} : Finset (Fin 5)) + v ({1,4} : Finset (Fin 5)) + v ({0,1,2} : Finset (Fin 5)) - 1) / 2 ≤ t := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := h.1
    rw [show (Finset.univ.erase 1 : Finset (Fin 5)) = {0,2,3,4} from by decide,
      Finset.sum_insert (by decide), sum3 _ 2 3 4 (by decide)] at h1
    rw [show ({1,0} : Finset (Fin 5)) = {0,1} from by decide] at h1
    linear_combination h1
  · have h1 := h.2 0 2 (by decide) (by decide) (by decide)
    have e1 : (Finset.univ \ {0,2} : Finset (Fin 5)) = {1,3,4} := by decide
    rw [e1, show ({1,0} : Finset (Fin 5)) = {0,1} from by decide] at h1
    exact h1
  · have h1 := h.2 0 3 (by decide) (by decide) (by decide)
    have e1 : (Finset.univ \ {0,3} : Finset (Fin 5)) = {1,2,4} := by decide
    rw [e1, show ({1,0} : Finset (Fin 5)) = {0,1} from by decide] at h1
    exact h1
  · have h1 := h.2 0 4 (by decide) (by decide) (by decide)
    have e1 : (Finset.univ \ {0,4} : Finset (Fin 5)) = {1,2,3} := by decide
    rw [e1, show ({1,0} : Finset (Fin 5)) = {0,1} from by decide] at h1
    exact h1
  · have h1 := h.2 2 3 (by decide) (by decide) (by decide)
    have e1 : (Finset.univ \ {2,3} : Finset (Fin 5)) = {0,1,4} := by decide
    rw [e1] at h1
    exact h1
  · have h1 := h.2 2 4 (by decide) (by decide) (by decide)
    have e1 : (Finset.univ \ {2,4} : Finset (Fin 5)) = {0,1,3} := by decide
    rw [e1] at h1
    exact h1
  · have h1 := h.2 3 4 (by decide) (by decide) (by decide)
    have e1 : (Finset.univ \ {3,4} : Finset (Fin 5)) = {0,1,2} := by decide
    rw [e1] at h1
    exact h1

theorem arm1 {t : ℝ} (h : Arm v 1 t) :
    v ({0,1} : Finset (Fin 5)) - (1 - v ({1,2,3,4} : Finset (Fin 5))) ≤ t ∧
    v ({1,2} : Finset (Fin 5)) - (1 - v ({0,1,3,4} : Finset (Fin 5))) ≤ t ∧
    v ({1,3} : Finset (Fin 5)) - (1 - v ({0,1,2,4} : Finset (Fin 5))) ≤ t ∧
    v ({1,4} : Finset (Fin 5)) - (1 - v ({0,1,2,3} : Finset (Fin 5))) ≤ t := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 := h 0 (by decide)
    have e1 : (Finset.univ.erase 0 : Finset (Fin 5)) = {1,2,3,4} := by decide
    rw [e1, show ({1,0} : Finset (Fin 5)) = {0,1} from by decide] at h1
    exact h1
  · have h1 := h 2 (by decide)
    have e1 : (Finset.univ.erase 2 : Finset (Fin 5)) = {0,1,3,4} := by decide
    rw [e1] at h1
    exact h1
  · have h1 := h 3 (by decide)
    have e1 : (Finset.univ.erase 3 : Finset (Fin 5)) = {0,1,2,4} := by decide
    rw [e1] at h1
    exact h1
  · have h1 := h 4 (by decide)
    have e1 : (Finset.univ.erase 4 : Finset (Fin 5)) = {0,1,2,3} := by decide
    rw [e1] at h1
    exact h1

theorem exc1 {t : ℝ} (h : Exc v 1 t) :
    (Lev v 1 ((t - (v ({0,1,3} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({1,3} : Finset (Fin 5)))) / 2) ∧ Lev v 1 ((t - (v ({0,1,4} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({1,4} : Finset (Fin 5)))) / 2) ∧ Lev v 1 ((t - (v ({1,2,3} : Finset (Fin 5)) - v ({1,2} : Finset (Fin 5)) - v ({1,3} : Finset (Fin 5)))) / 2) ∧ Lev v 1 ((t - (v ({1,2,4} : Finset (Fin 5)) - v ({1,2} : Finset (Fin 5)) - v ({1,4} : Finset (Fin 5)))) / 2) ∧ Lev v 1 ((t - (v ({1,3,4} : Finset (Fin 5)) - v ({1,3} : Finset (Fin 5)) - v ({1,4} : Finset (Fin 5)))) / 2)) ∨
    (Lev v 1 ((t - (v ({0,1,2} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({1,2} : Finset (Fin 5)))) / 2) ∧ Lev v 1 ((t - (v ({0,1,4} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({1,4} : Finset (Fin 5)))) / 2) ∧ Lev v 1 ((t - (v ({1,2,3} : Finset (Fin 5)) - v ({1,2} : Finset (Fin 5)) - v ({1,3} : Finset (Fin 5)))) / 2) ∧ Lev v 1 ((t - (v ({1,2,4} : Finset (Fin 5)) - v ({1,2} : Finset (Fin 5)) - v ({1,4} : Finset (Fin 5)))) / 2) ∧ Lev v 1 ((t - (v ({1,3,4} : Finset (Fin 5)) - v ({1,3} : Finset (Fin 5)) - v ({1,4} : Finset (Fin 5)))) / 2)) ∨
    (Lev v 1 ((t - (v ({0,1,2} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({1,2} : Finset (Fin 5)))) / 2) ∧ Lev v 1 ((t - (v ({0,1,3} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({1,3} : Finset (Fin 5)))) / 2) ∧ Lev v 1 ((t - (v ({1,2,3} : Finset (Fin 5)) - v ({1,2} : Finset (Fin 5)) - v ({1,3} : Finset (Fin 5)))) / 2) ∧ Lev v 1 ((t - (v ({1,2,4} : Finset (Fin 5)) - v ({1,2} : Finset (Fin 5)) - v ({1,4} : Finset (Fin 5)))) / 2) ∧ Lev v 1 ((t - (v ({1,3,4} : Finset (Fin 5)) - v ({1,3} : Finset (Fin 5)) - v ({1,4} : Finset (Fin 5)))) / 2)) ∨
    (Lev v 1 ((t - (v ({0,1,2} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({1,2} : Finset (Fin 5)))) / 2) ∧ Lev v 1 ((t - (v ({0,1,3} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({1,3} : Finset (Fin 5)))) / 2) ∧ Lev v 1 ((t - (v ({0,1,4} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({1,4} : Finset (Fin 5)))) / 2) ∧ Lev v 1 ((t - (v ({1,2,4} : Finset (Fin 5)) - v ({1,2} : Finset (Fin 5)) - v ({1,4} : Finset (Fin 5)))) / 2) ∧ Lev v 1 ((t - (v ({1,3,4} : Finset (Fin 5)) - v ({1,3} : Finset (Fin 5)) - v ({1,4} : Finset (Fin 5)))) / 2)) ∨
    (Lev v 1 ((t - (v ({0,1,2} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({1,2} : Finset (Fin 5)))) / 2) ∧ Lev v 1 ((t - (v ({0,1,3} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({1,3} : Finset (Fin 5)))) / 2) ∧ Lev v 1 ((t - (v ({0,1,4} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({1,4} : Finset (Fin 5)))) / 2) ∧ Lev v 1 ((t - (v ({1,2,3} : Finset (Fin 5)) - v ({1,2} : Finset (Fin 5)) - v ({1,3} : Finset (Fin 5)))) / 2) ∧ Lev v 1 ((t - (v ({1,3,4} : Finset (Fin 5)) - v ({1,3} : Finset (Fin 5)) - v ({1,4} : Finset (Fin 5)))) / 2)) ∨
    (Lev v 1 ((t - (v ({0,1,2} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({1,2} : Finset (Fin 5)))) / 2) ∧ Lev v 1 ((t - (v ({0,1,3} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({1,3} : Finset (Fin 5)))) / 2) ∧ Lev v 1 ((t - (v ({0,1,4} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({1,4} : Finset (Fin 5)))) / 2) ∧ Lev v 1 ((t - (v ({1,2,3} : Finset (Fin 5)) - v ({1,2} : Finset (Fin 5)) - v ({1,3} : Finset (Fin 5)))) / 2) ∧ Lev v 1 ((t - (v ({1,2,4} : Finset (Fin 5)) - v ({1,2} : Finset (Fin 5)) - v ({1,4} : Finset (Fin 5)))) / 2)) := by
  obtain ⟨T, hT⟩ := h
  have g0 : ({0,1,2} : Finset (Fin 5)) ≠ T → Lev v 1 ((t - (v ({0,1,2} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({1,2} : Finset (Fin 5)))) / 2) := by
    intro hne
    have h1 := hT _ (by decide : ({0,1,2} : Finset (Fin 5)).card = 3) (by decide) hne
    rwa [X_eq 1 0 2 ({0,1,2} : Finset (Fin 5)) ({0,1} : Finset (Fin 5)) ({1,2} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide)] at h1
  have g1 : ({0,1,3} : Finset (Fin 5)) ≠ T → Lev v 1 ((t - (v ({0,1,3} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({1,3} : Finset (Fin 5)))) / 2) := by
    intro hne
    have h1 := hT _ (by decide : ({0,1,3} : Finset (Fin 5)).card = 3) (by decide) hne
    rwa [X_eq 1 0 3 ({0,1,3} : Finset (Fin 5)) ({0,1} : Finset (Fin 5)) ({1,3} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide)] at h1
  have g2 : ({0,1,4} : Finset (Fin 5)) ≠ T → Lev v 1 ((t - (v ({0,1,4} : Finset (Fin 5)) - v ({0,1} : Finset (Fin 5)) - v ({1,4} : Finset (Fin 5)))) / 2) := by
    intro hne
    have h1 := hT _ (by decide : ({0,1,4} : Finset (Fin 5)).card = 3) (by decide) hne
    rwa [X_eq 1 0 4 ({0,1,4} : Finset (Fin 5)) ({0,1} : Finset (Fin 5)) ({1,4} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide)] at h1
  have g3 : ({1,2,3} : Finset (Fin 5)) ≠ T → Lev v 1 ((t - (v ({1,2,3} : Finset (Fin 5)) - v ({1,2} : Finset (Fin 5)) - v ({1,3} : Finset (Fin 5)))) / 2) := by
    intro hne
    have h1 := hT _ (by decide : ({1,2,3} : Finset (Fin 5)).card = 3) (by decide) hne
    rwa [X_eq 1 2 3 ({1,2,3} : Finset (Fin 5)) ({1,2} : Finset (Fin 5)) ({1,3} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide)] at h1
  have g4 : ({1,2,4} : Finset (Fin 5)) ≠ T → Lev v 1 ((t - (v ({1,2,4} : Finset (Fin 5)) - v ({1,2} : Finset (Fin 5)) - v ({1,4} : Finset (Fin 5)))) / 2) := by
    intro hne
    have h1 := hT _ (by decide : ({1,2,4} : Finset (Fin 5)).card = 3) (by decide) hne
    rwa [X_eq 1 2 4 ({1,2,4} : Finset (Fin 5)) ({1,2} : Finset (Fin 5)) ({1,4} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide)] at h1
  have g5 : ({1,3,4} : Finset (Fin 5)) ≠ T → Lev v 1 ((t - (v ({1,3,4} : Finset (Fin 5)) - v ({1,3} : Finset (Fin 5)) - v ({1,4} : Finset (Fin 5)))) / 2) := by
    intro hne
    have h1 := hT _ (by decide : ({1,3,4} : Finset (Fin 5)).card = 3) (by decide) hne
    rwa [X_eq 1 3 4 ({1,3,4} : Finset (Fin 5)) ({1,3} : Finset (Fin 5)) ({1,4} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide)] at h1
  by_cases h0 : T = ({0,1,2} : Finset (Fin 5))
  · subst h0
    exact Or.inl (⟨g1 (by decide), g2 (by decide), g3 (by decide), g4 (by decide), g5 (by decide)⟩)
  by_cases h1 : T = ({0,1,3} : Finset (Fin 5))
  · subst h1
    exact Or.inr (Or.inl (⟨g0 (by decide), g2 (by decide), g3 (by decide), g4 (by decide), g5 (by decide)⟩))
  by_cases h2 : T = ({0,1,4} : Finset (Fin 5))
  · subst h2
    exact Or.inr (Or.inr (Or.inl (⟨g0 (by decide), g1 (by decide), g3 (by decide), g4 (by decide), g5 (by decide)⟩)))
  by_cases h3 : T = ({1,2,3} : Finset (Fin 5))
  · subst h3
    exact Or.inr (Or.inr (Or.inr (Or.inl (⟨g0 (by decide), g1 (by decide), g2 (by decide), g4 (by decide), g5 (by decide)⟩))))
  by_cases h4 : T = ({1,2,4} : Finset (Fin 5))
  · subst h4
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨g0 (by decide), g1 (by decide), g2 (by decide), g3 (by decide), g5 (by decide)⟩)))))
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨g0 (Ne.symm h0), g1 (Ne.symm h1), g2 (Ne.symm h2), g3 (Ne.symm h3), g4 (Ne.symm h4)⟩)))))

theorem lev2 {t : ℝ} (h : Lev v 2 t) :
    (v ({0,2} : Finset (Fin 5)) + v ({1,2} : Finset (Fin 5)) + v ({2,3} : Finset (Fin 5)) + v ({2,4} : Finset (Fin 5)) - 1) / 3 ≤ t ∧
    (v ({0,2} : Finset (Fin 5)) + v ({1,2} : Finset (Fin 5)) + v ({2,3,4} : Finset (Fin 5)) - 1) / 2 ≤ t ∧
    (v ({0,2} : Finset (Fin 5)) + v ({2,3} : Finset (Fin 5)) + v ({1,2,4} : Finset (Fin 5)) - 1) / 2 ≤ t ∧
    (v ({0,2} : Finset (Fin 5)) + v ({2,4} : Finset (Fin 5)) + v ({1,2,3} : Finset (Fin 5)) - 1) / 2 ≤ t ∧
    (v ({1,2} : Finset (Fin 5)) + v ({2,3} : Finset (Fin 5)) + v ({0,2,4} : Finset (Fin 5)) - 1) / 2 ≤ t ∧
    (v ({1,2} : Finset (Fin 5)) + v ({2,4} : Finset (Fin 5)) + v ({0,2,3} : Finset (Fin 5)) - 1) / 2 ≤ t ∧
    (v ({2,3} : Finset (Fin 5)) + v ({2,4} : Finset (Fin 5)) + v ({0,1,2} : Finset (Fin 5)) - 1) / 2 ≤ t := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := h.1
    rw [show (Finset.univ.erase 2 : Finset (Fin 5)) = {0,1,3,4} from by decide,
      Finset.sum_insert (by decide), sum3 _ 1 3 4 (by decide)] at h1
    rw [show ({2,0} : Finset (Fin 5)) = {0,2} from by decide, show ({2,1} : Finset (Fin 5)) = {1,2} from by decide] at h1
    linear_combination h1
  · have h1 := h.2 0 1 (by decide) (by decide) (by decide)
    have e1 : (Finset.univ \ {0,1} : Finset (Fin 5)) = {2,3,4} := by decide
    rw [e1, show ({2,0} : Finset (Fin 5)) = {0,2} from by decide, show ({2,1} : Finset (Fin 5)) = {1,2} from by decide] at h1
    exact h1
  · have h1 := h.2 0 3 (by decide) (by decide) (by decide)
    have e1 : (Finset.univ \ {0,3} : Finset (Fin 5)) = {1,2,4} := by decide
    rw [e1, show ({2,0} : Finset (Fin 5)) = {0,2} from by decide] at h1
    exact h1
  · have h1 := h.2 0 4 (by decide) (by decide) (by decide)
    have e1 : (Finset.univ \ {0,4} : Finset (Fin 5)) = {1,2,3} := by decide
    rw [e1, show ({2,0} : Finset (Fin 5)) = {0,2} from by decide] at h1
    exact h1
  · have h1 := h.2 1 3 (by decide) (by decide) (by decide)
    have e1 : (Finset.univ \ {1,3} : Finset (Fin 5)) = {0,2,4} := by decide
    rw [e1, show ({2,1} : Finset (Fin 5)) = {1,2} from by decide] at h1
    exact h1
  · have h1 := h.2 1 4 (by decide) (by decide) (by decide)
    have e1 : (Finset.univ \ {1,4} : Finset (Fin 5)) = {0,2,3} := by decide
    rw [e1, show ({2,1} : Finset (Fin 5)) = {1,2} from by decide] at h1
    exact h1
  · have h1 := h.2 3 4 (by decide) (by decide) (by decide)
    have e1 : (Finset.univ \ {3,4} : Finset (Fin 5)) = {0,1,2} := by decide
    rw [e1] at h1
    exact h1

theorem arm2 {t : ℝ} (h : Arm v 2 t) :
    v ({0,2} : Finset (Fin 5)) - (1 - v ({1,2,3,4} : Finset (Fin 5))) ≤ t ∧
    v ({1,2} : Finset (Fin 5)) - (1 - v ({0,2,3,4} : Finset (Fin 5))) ≤ t ∧
    v ({2,3} : Finset (Fin 5)) - (1 - v ({0,1,2,4} : Finset (Fin 5))) ≤ t ∧
    v ({2,4} : Finset (Fin 5)) - (1 - v ({0,1,2,3} : Finset (Fin 5))) ≤ t := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 := h 0 (by decide)
    have e1 : (Finset.univ.erase 0 : Finset (Fin 5)) = {1,2,3,4} := by decide
    rw [e1, show ({2,0} : Finset (Fin 5)) = {0,2} from by decide] at h1
    exact h1
  · have h1 := h 1 (by decide)
    have e1 : (Finset.univ.erase 1 : Finset (Fin 5)) = {0,2,3,4} := by decide
    rw [e1, show ({2,1} : Finset (Fin 5)) = {1,2} from by decide] at h1
    exact h1
  · have h1 := h 3 (by decide)
    have e1 : (Finset.univ.erase 3 : Finset (Fin 5)) = {0,1,2,4} := by decide
    rw [e1] at h1
    exact h1
  · have h1 := h 4 (by decide)
    have e1 : (Finset.univ.erase 4 : Finset (Fin 5)) = {0,1,2,3} := by decide
    rw [e1] at h1
    exact h1

theorem exc2 {t : ℝ} (h : Exc v 2 t) :
    (Lev v 2 ((t - (v ({0,2,3} : Finset (Fin 5)) - v ({0,2} : Finset (Fin 5)) - v ({2,3} : Finset (Fin 5)))) / 2) ∧ Lev v 2 ((t - (v ({0,2,4} : Finset (Fin 5)) - v ({0,2} : Finset (Fin 5)) - v ({2,4} : Finset (Fin 5)))) / 2) ∧ Lev v 2 ((t - (v ({1,2,3} : Finset (Fin 5)) - v ({1,2} : Finset (Fin 5)) - v ({2,3} : Finset (Fin 5)))) / 2) ∧ Lev v 2 ((t - (v ({1,2,4} : Finset (Fin 5)) - v ({1,2} : Finset (Fin 5)) - v ({2,4} : Finset (Fin 5)))) / 2) ∧ Lev v 2 ((t - (v ({2,3,4} : Finset (Fin 5)) - v ({2,3} : Finset (Fin 5)) - v ({2,4} : Finset (Fin 5)))) / 2)) ∨
    (Lev v 2 ((t - (v ({0,1,2} : Finset (Fin 5)) - v ({0,2} : Finset (Fin 5)) - v ({1,2} : Finset (Fin 5)))) / 2) ∧ Lev v 2 ((t - (v ({0,2,4} : Finset (Fin 5)) - v ({0,2} : Finset (Fin 5)) - v ({2,4} : Finset (Fin 5)))) / 2) ∧ Lev v 2 ((t - (v ({1,2,3} : Finset (Fin 5)) - v ({1,2} : Finset (Fin 5)) - v ({2,3} : Finset (Fin 5)))) / 2) ∧ Lev v 2 ((t - (v ({1,2,4} : Finset (Fin 5)) - v ({1,2} : Finset (Fin 5)) - v ({2,4} : Finset (Fin 5)))) / 2) ∧ Lev v 2 ((t - (v ({2,3,4} : Finset (Fin 5)) - v ({2,3} : Finset (Fin 5)) - v ({2,4} : Finset (Fin 5)))) / 2)) ∨
    (Lev v 2 ((t - (v ({0,1,2} : Finset (Fin 5)) - v ({0,2} : Finset (Fin 5)) - v ({1,2} : Finset (Fin 5)))) / 2) ∧ Lev v 2 ((t - (v ({0,2,3} : Finset (Fin 5)) - v ({0,2} : Finset (Fin 5)) - v ({2,3} : Finset (Fin 5)))) / 2) ∧ Lev v 2 ((t - (v ({1,2,3} : Finset (Fin 5)) - v ({1,2} : Finset (Fin 5)) - v ({2,3} : Finset (Fin 5)))) / 2) ∧ Lev v 2 ((t - (v ({1,2,4} : Finset (Fin 5)) - v ({1,2} : Finset (Fin 5)) - v ({2,4} : Finset (Fin 5)))) / 2) ∧ Lev v 2 ((t - (v ({2,3,4} : Finset (Fin 5)) - v ({2,3} : Finset (Fin 5)) - v ({2,4} : Finset (Fin 5)))) / 2)) ∨
    (Lev v 2 ((t - (v ({0,1,2} : Finset (Fin 5)) - v ({0,2} : Finset (Fin 5)) - v ({1,2} : Finset (Fin 5)))) / 2) ∧ Lev v 2 ((t - (v ({0,2,3} : Finset (Fin 5)) - v ({0,2} : Finset (Fin 5)) - v ({2,3} : Finset (Fin 5)))) / 2) ∧ Lev v 2 ((t - (v ({0,2,4} : Finset (Fin 5)) - v ({0,2} : Finset (Fin 5)) - v ({2,4} : Finset (Fin 5)))) / 2) ∧ Lev v 2 ((t - (v ({1,2,4} : Finset (Fin 5)) - v ({1,2} : Finset (Fin 5)) - v ({2,4} : Finset (Fin 5)))) / 2) ∧ Lev v 2 ((t - (v ({2,3,4} : Finset (Fin 5)) - v ({2,3} : Finset (Fin 5)) - v ({2,4} : Finset (Fin 5)))) / 2)) ∨
    (Lev v 2 ((t - (v ({0,1,2} : Finset (Fin 5)) - v ({0,2} : Finset (Fin 5)) - v ({1,2} : Finset (Fin 5)))) / 2) ∧ Lev v 2 ((t - (v ({0,2,3} : Finset (Fin 5)) - v ({0,2} : Finset (Fin 5)) - v ({2,3} : Finset (Fin 5)))) / 2) ∧ Lev v 2 ((t - (v ({0,2,4} : Finset (Fin 5)) - v ({0,2} : Finset (Fin 5)) - v ({2,4} : Finset (Fin 5)))) / 2) ∧ Lev v 2 ((t - (v ({1,2,3} : Finset (Fin 5)) - v ({1,2} : Finset (Fin 5)) - v ({2,3} : Finset (Fin 5)))) / 2) ∧ Lev v 2 ((t - (v ({2,3,4} : Finset (Fin 5)) - v ({2,3} : Finset (Fin 5)) - v ({2,4} : Finset (Fin 5)))) / 2)) ∨
    (Lev v 2 ((t - (v ({0,1,2} : Finset (Fin 5)) - v ({0,2} : Finset (Fin 5)) - v ({1,2} : Finset (Fin 5)))) / 2) ∧ Lev v 2 ((t - (v ({0,2,3} : Finset (Fin 5)) - v ({0,2} : Finset (Fin 5)) - v ({2,3} : Finset (Fin 5)))) / 2) ∧ Lev v 2 ((t - (v ({0,2,4} : Finset (Fin 5)) - v ({0,2} : Finset (Fin 5)) - v ({2,4} : Finset (Fin 5)))) / 2) ∧ Lev v 2 ((t - (v ({1,2,3} : Finset (Fin 5)) - v ({1,2} : Finset (Fin 5)) - v ({2,3} : Finset (Fin 5)))) / 2) ∧ Lev v 2 ((t - (v ({1,2,4} : Finset (Fin 5)) - v ({1,2} : Finset (Fin 5)) - v ({2,4} : Finset (Fin 5)))) / 2)) := by
  obtain ⟨T, hT⟩ := h
  have g0 : ({0,1,2} : Finset (Fin 5)) ≠ T → Lev v 2 ((t - (v ({0,1,2} : Finset (Fin 5)) - v ({0,2} : Finset (Fin 5)) - v ({1,2} : Finset (Fin 5)))) / 2) := by
    intro hne
    have h1 := hT _ (by decide : ({0,1,2} : Finset (Fin 5)).card = 3) (by decide) hne
    rwa [X_eq 2 0 1 ({0,1,2} : Finset (Fin 5)) ({0,2} : Finset (Fin 5)) ({1,2} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide)] at h1
  have g1 : ({0,2,3} : Finset (Fin 5)) ≠ T → Lev v 2 ((t - (v ({0,2,3} : Finset (Fin 5)) - v ({0,2} : Finset (Fin 5)) - v ({2,3} : Finset (Fin 5)))) / 2) := by
    intro hne
    have h1 := hT _ (by decide : ({0,2,3} : Finset (Fin 5)).card = 3) (by decide) hne
    rwa [X_eq 2 0 3 ({0,2,3} : Finset (Fin 5)) ({0,2} : Finset (Fin 5)) ({2,3} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide)] at h1
  have g2 : ({0,2,4} : Finset (Fin 5)) ≠ T → Lev v 2 ((t - (v ({0,2,4} : Finset (Fin 5)) - v ({0,2} : Finset (Fin 5)) - v ({2,4} : Finset (Fin 5)))) / 2) := by
    intro hne
    have h1 := hT _ (by decide : ({0,2,4} : Finset (Fin 5)).card = 3) (by decide) hne
    rwa [X_eq 2 0 4 ({0,2,4} : Finset (Fin 5)) ({0,2} : Finset (Fin 5)) ({2,4} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide)] at h1
  have g3 : ({1,2,3} : Finset (Fin 5)) ≠ T → Lev v 2 ((t - (v ({1,2,3} : Finset (Fin 5)) - v ({1,2} : Finset (Fin 5)) - v ({2,3} : Finset (Fin 5)))) / 2) := by
    intro hne
    have h1 := hT _ (by decide : ({1,2,3} : Finset (Fin 5)).card = 3) (by decide) hne
    rwa [X_eq 2 1 3 ({1,2,3} : Finset (Fin 5)) ({1,2} : Finset (Fin 5)) ({2,3} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide)] at h1
  have g4 : ({1,2,4} : Finset (Fin 5)) ≠ T → Lev v 2 ((t - (v ({1,2,4} : Finset (Fin 5)) - v ({1,2} : Finset (Fin 5)) - v ({2,4} : Finset (Fin 5)))) / 2) := by
    intro hne
    have h1 := hT _ (by decide : ({1,2,4} : Finset (Fin 5)).card = 3) (by decide) hne
    rwa [X_eq 2 1 4 ({1,2,4} : Finset (Fin 5)) ({1,2} : Finset (Fin 5)) ({2,4} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide)] at h1
  have g5 : ({2,3,4} : Finset (Fin 5)) ≠ T → Lev v 2 ((t - (v ({2,3,4} : Finset (Fin 5)) - v ({2,3} : Finset (Fin 5)) - v ({2,4} : Finset (Fin 5)))) / 2) := by
    intro hne
    have h1 := hT _ (by decide : ({2,3,4} : Finset (Fin 5)).card = 3) (by decide) hne
    rwa [X_eq 2 3 4 ({2,3,4} : Finset (Fin 5)) ({2,3} : Finset (Fin 5)) ({2,4} : Finset (Fin 5)) (by decide) (by decide) (by decide) (by decide)] at h1
  by_cases h0 : T = ({0,1,2} : Finset (Fin 5))
  · subst h0
    exact Or.inl (⟨g1 (by decide), g2 (by decide), g3 (by decide), g4 (by decide), g5 (by decide)⟩)
  by_cases h1 : T = ({0,2,3} : Finset (Fin 5))
  · subst h1
    exact Or.inr (Or.inl (⟨g0 (by decide), g2 (by decide), g3 (by decide), g4 (by decide), g5 (by decide)⟩))
  by_cases h2 : T = ({0,2,4} : Finset (Fin 5))
  · subst h2
    exact Or.inr (Or.inr (Or.inl (⟨g0 (by decide), g1 (by decide), g3 (by decide), g4 (by decide), g5 (by decide)⟩)))
  by_cases h3 : T = ({1,2,3} : Finset (Fin 5))
  · subst h3
    exact Or.inr (Or.inr (Or.inr (Or.inl (⟨g0 (by decide), g1 (by decide), g2 (by decide), g4 (by decide), g5 (by decide)⟩))))
  by_cases h4 : T = ({1,2,4} : Finset (Fin 5))
  · subst h4
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨g0 (by decide), g1 (by decide), g2 (by decide), g3 (by decide), g5 (by decide)⟩)))))
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨g0 (Ne.symm h0), g1 (Ne.symm h1), g2 (Ne.symm h2), g3 (Ne.symm h3), g4 (Ne.symm h4)⟩)))))

/-- Lemma A, hypotheses on `y` over the triple `{0,1,2}`. -/
structure HA (v : Finset (Fin 5) → ℝ) (y : Fin 5 → ℝ) : Prop where
  sum : y 0 + y 1 + y 2 = v {0,1,2}
  l0 : Lev v 0 (y 0)
  a0 : Arm v 0 (y 0)
  x0 : Exc v 0 (y 0)
  l1 : Lev v 1 (y 1)
  a1 : Arm v 1 (y 1)
  x1 : Exc v 1 (y 1)
  l2 : Lev v 2 (y 2)
  a2 : Arm v 2 (y 2)
  x2 : Exc v 2 (y 2)
  p01 : v {0,1} ≤ y 0 + y 1
  q01 : Pn v 0 1 ≤ y 0 + y 1
  p02 : v {0,2} ≤ y 0 + y 2
  q02 : Pn v 0 2 ≤ y 0 + y 2
  p12 : v {1,2} ≤ y 1 + y 2
  q12 : Pn v 1 2 ≤ y 1 + y 2

/-- Lemma B, hypotheses on `y` over the pair `{0,1}`. -/
structure HB (v : Finset (Fin 5) → ℝ) (y : Fin 5 → ℝ) : Prop where
  sum : y 0 + y 1 = v {0,1}
  l0 : Lev v 0 (y 0)
  a0 : Arm v 0 (y 0)
  x0 : Exc v 0 (y 0)
  l1 : Lev v 1 (y 1)
  a1 : Arm v 1 (y 1)
  x1 : Exc v 1 (y 1)
  P : Pn v 0 1 ≤ v {0,1}

theorem pn01 : Pn v 0 1 = (v ({0,1,2} : Finset (Fin 5)) + v ({0,1,3} : Finset (Fin 5)) + v ({0,1,4} : Finset (Fin 5)) - 1) / 2 := by
  unfold Pn
  rw [show (Finset.univ \ {0,1} : Finset (Fin 5)) = {2,3,4} from by decide, sum3 _ 2 3 4 (by decide)]

theorem pn02 : Pn v 0 2 = (v ({0,1,2} : Finset (Fin 5)) + v ({0,2,3} : Finset (Fin 5)) + v ({0,2,4} : Finset (Fin 5)) - 1) / 2 := by
  unfold Pn
  rw [show (Finset.univ \ {0,2} : Finset (Fin 5)) = {1,3,4} from by decide, sum3 _ 1 3 4 (by decide)]
  rw [show ({0,2,1} : Finset (Fin 5)) = {0,1,2} from by decide]

theorem pn12 : Pn v 1 2 = (v ({0,1,2} : Finset (Fin 5)) + v ({1,2,3} : Finset (Fin 5)) + v ({1,2,4} : Finset (Fin 5)) - 1) / 2 := by
  unfold Pn
  rw [show (Finset.univ \ {1,2} : Finset (Fin 5)) = {0,3,4} from by decide, sum3 _ 0 3 4 (by decide)]
  rw [show ({1,2,0} : Finset (Fin 5)) = {0,1,2} from by decide]

theorem rA0 (H : Game v) (y : Fin 5 → ℝ) (h : HA v y) :
    (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.three ({0,1,2} : Finset (Fin 5)) (by decide)).2]

theorem rA1 (H : Game v) (y : Fin 5 → ℝ) (h : HA v y) :
    (1 : ℝ) * v ({0,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,3} : Finset (Fin 5)) (by decide)).1,
    (H.two ({0,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,1,2} : Finset (Fin 5)) (by decide)).2,
    (lev0 h.l0).2.2.2.2.2.2]

theorem rA2 (H : Game v) (y : Fin 5 → ℝ) (h : HA v y) :
    (1 : ℝ) * v ({1,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({1,3} : Finset (Fin 5)) (by decide)).1,
    (H.two ({1,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,1,2} : Finset (Fin 5)) (by decide)).2,
    (lev1 h.l1).2.2.2.2.2.2]

theorem rA3 (H : Game v) (y : Fin 5 → ℝ) (h : HA v y) :
    (1 : ℝ) * v ({2,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (-1 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({2,3} : Finset (Fin 5)) (by decide)).1,
    (H.two ({2,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,1,2} : Finset (Fin 5)) (by decide)).2,
    (lev2 h.l2).2.2.2.2.2.2]

theorem rA4 (H : Game v) (y : Fin 5 → ℝ) (h : HA v y) :
    (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,1,2} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,1,4} : Finset (Fin 5)) (by decide)).2,
    h.p01]

theorem rA5 (H : Game v) (y : Fin 5 → ℝ) (h : HA v y) :
    (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,2} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,1,2} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,2,4} : Finset (Fin 5)) (by decide)).2,
    h.p02]

theorem rA6 (H : Game v) (y : Fin 5 → ℝ) (h : HA v y) :
    (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2,4} : Finset (Fin 5)) + (-1 : ℝ) * y 1 + (-1 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({1,2} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,1,2} : Finset (Fin 5)) (by decide)).2,
    (H.three ({1,2,4} : Finset (Fin 5)) (by decide)).2,
    h.p12]

theorem rA7 (H : Game v) (y : Fin 5 → ℝ) (h : HA v y) :
    (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.four ({0,1,2,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rA8 (H : Game v) (y : Fin 5 → ℝ) (h : HA v y) :
    (1 : ℝ) * v ({0,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,3} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,4} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,1,2} : Finset (Fin 5)) (by decide)).2,
    (lev0 h.l0).2.2.2.2.2.2]

theorem rA9 (H : Game v) (y : Fin 5 → ℝ) (h : HA v y) :
    (1 : ℝ) * v ({0,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-1 : ℝ) ≤ 0 := by
  linarith only [(lev0 h.l0).2.2.2.2.2.2]

theorem rA10 (H : Game v) (y : Fin 5 → ℝ) (h : HA v y) :
    (1 : ℝ) * v ({0,3} : Finset (Fin 5)) + (1 : ℝ) * v ({1,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).1,
    (H.two ({0,3} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,1,2} : Finset (Fin 5)) (by decide)).2,
    h.p01]

theorem rA11 (H : Game v) (y : Fin 5 → ℝ) (h : HA v y) :
    (1 : ℝ) * v ({0,3} : Finset (Fin 5)) + (1 : ℝ) * v ({2,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,2} : Finset (Fin 5)) (by decide)).1,
    (H.two ({0,3} : Finset (Fin 5)) (by decide)).2,
    (H.two ({2,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,1,2} : Finset (Fin 5)) (by decide)).2,
    h.p02]

theorem rA12 (H : Game v) (y : Fin 5 → ℝ) (h : HA v y) :
    (1 : ℝ) * v ({0,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,4} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  rcases exc0 h.x0 with ⟨g0_1, g0_2, g0_3, g0_4, g0_5⟩ | ⟨g0_0, g0_2, g0_3, g0_4, g0_5⟩ | ⟨g0_0, g0_1, g0_3, g0_4, g0_5⟩ | ⟨g0_0, g0_1, g0_2, g0_4, g0_5⟩ | ⟨g0_0, g0_1, g0_2, g0_3, g0_5⟩ | ⟨g0_0, g0_1, g0_2, g0_3, g0_4⟩
  ·
    linarith only [h.p01,
      (lev0 g0_2).2.2.2.2.2.2]
  ·
    linarith only [h.p01,
      (lev0 g0_0).2.2.2.2.1]
  ·
    linarith only [h.p01,
      (lev0 g0_0).2.2.2.2.1]
  ·
    linarith only [h.p01,
      (lev0 g0_0).2.2.2.2.1]
  ·
    linarith only [h.p01,
      (lev0 g0_0).2.2.2.2.1]
  ·
    linarith only [h.p01,
      (lev0 g0_0).2.2.2.2.1]

theorem rA13 (H : Game v) (y : Fin 5 → ℝ) (h : HA v y) :
    (1 : ℝ) * v ({0,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2,4} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-1 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  rcases exc0 h.x0 with ⟨g0_1, g0_2, g0_3, g0_4, g0_5⟩ | ⟨g0_0, g0_2, g0_3, g0_4, g0_5⟩ | ⟨g0_0, g0_1, g0_3, g0_4, g0_5⟩ | ⟨g0_0, g0_1, g0_2, g0_4, g0_5⟩ | ⟨g0_0, g0_1, g0_2, g0_3, g0_5⟩ | ⟨g0_0, g0_1, g0_2, g0_3, g0_4⟩
  ·
    linarith only [h.p02,
      (lev0 g0_4).2.2.2.2.2.2]
  ·
    linarith only [h.p02,
      (lev0 g0_0).2.2.1]
  ·
    linarith only [h.p02,
      (lev0 g0_0).2.2.1]
  ·
    linarith only [h.p02,
      (lev0 g0_0).2.2.1]
  ·
    linarith only [h.p02,
      (lev0 g0_0).2.2.1]
  ·
    linarith only [h.p02,
      (lev0 g0_0).2.2.1]

theorem rA14 (H : Game v) (y : Fin 5 → ℝ) (h : HA v y) :
    (1 : ℝ) * v ({0,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,3} : Finset (Fin 5)) (by decide)).2,
    (H.three ({1,2,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rA15 (H : Game v) (y : Fin 5 → ℝ) (h : HA v y) :
    (1 : ℝ) * v ({0,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2,4} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [h.sum.ge,
    (arm0 h.a0).2.2.1]

theorem rA16 (H : Game v) (y : Fin 5 → ℝ) (h : HA v y) :
    (1 : ℝ) * v ({1,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({1,3} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,4} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,1,2} : Finset (Fin 5)) (by decide)).2,
    (lev1 h.l1).2.2.2.2.2.2]

theorem rA17 (H : Game v) (y : Fin 5 → ℝ) (h : HA v y) :
    (1 : ℝ) * v ({0,4} : Finset (Fin 5)) + (1 : ℝ) * v ({1,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).1,
    (H.two ({0,4} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,3} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,1,2} : Finset (Fin 5)) (by decide)).2,
    h.p01]

theorem rA18 (H : Game v) (y : Fin 5 → ℝ) (h : HA v y) :
    (1 : ℝ) * v ({1,3} : Finset (Fin 5)) + (1 : ℝ) * v ({1,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (-2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(lev1 h.l1).2.2.2.2.2.2]

theorem rA19 (H : Game v) (y : Fin 5 → ℝ) (h : HA v y) :
    (1 : ℝ) * v ({1,3} : Finset (Fin 5)) + (1 : ℝ) * v ({2,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (-1 : ℝ) * y 1 + (-1 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({1,2} : Finset (Fin 5)) (by decide)).1,
    (H.two ({1,3} : Finset (Fin 5)) (by decide)).2,
    (H.two ({2,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,1,2} : Finset (Fin 5)) (by decide)).2,
    h.p12]

theorem rA20 (H : Game v) (y : Fin 5 → ℝ) (h : HA v y) :
    (1 : ℝ) * v ({1,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  rcases exc1 h.x1 with ⟨g1_1, g1_2, g1_3, g1_4, g1_5⟩ | ⟨g1_0, g1_2, g1_3, g1_4, g1_5⟩ | ⟨g1_0, g1_1, g1_3, g1_4, g1_5⟩ | ⟨g1_0, g1_1, g1_2, g1_4, g1_5⟩ | ⟨g1_0, g1_1, g1_2, g1_3, g1_5⟩ | ⟨g1_0, g1_1, g1_2, g1_3, g1_4⟩
  ·
    linarith only [h.p01,
      (lev1 g1_2).2.2.2.2.2.2]
  ·
    linarith only [h.p01,
      (lev1 g1_0).2.2.2.2.1]
  ·
    linarith only [h.p01,
      (lev1 g1_0).2.2.2.2.1]
  ·
    linarith only [h.p01,
      (lev1 g1_0).2.2.2.2.1]
  ·
    linarith only [h.p01,
      (lev1 g1_0).2.2.2.2.1]
  ·
    linarith only [h.p01,
      (lev1 g1_0).2.2.2.2.1]

theorem rA21 (H : Game v) (y : Fin 5 → ℝ) (h : HA v y) :
    (1 : ℝ) * v ({1,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({1,3} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,2,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rA22 (H : Game v) (y : Fin 5 → ℝ) (h : HA v y) :
    (1 : ℝ) * v ({1,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2,4} : Finset (Fin 5)) + (-2 : ℝ) * y 1 + (-1 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  rcases exc1 h.x1 with ⟨g1_1, g1_2, g1_3, g1_4, g1_5⟩ | ⟨g1_0, g1_2, g1_3, g1_4, g1_5⟩ | ⟨g1_0, g1_1, g1_3, g1_4, g1_5⟩ | ⟨g1_0, g1_1, g1_2, g1_4, g1_5⟩ | ⟨g1_0, g1_1, g1_2, g1_3, g1_5⟩ | ⟨g1_0, g1_1, g1_2, g1_3, g1_4⟩
  ·
    linarith only [h.p12,
      (lev1 g1_4).2.2.2.2.2.2]
  ·
    linarith only [h.p12,
      (lev1 g1_0).2.2.1]
  ·
    linarith only [h.p12,
      (lev1 g1_0).2.2.1]
  ·
    linarith only [h.p12,
      (lev1 g1_0).2.2.1]
  ·
    linarith only [h.p12,
      (lev1 g1_0).2.2.1]
  ·
    linarith only [h.p12,
      (lev1 g1_0).2.2.1]

theorem rA23 (H : Game v) (y : Fin 5 → ℝ) (h : HA v y) :
    (1 : ℝ) * v ({1,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-1 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [h.sum.ge,
    (arm1 h.a1).2.2.1]

theorem rA24 (H : Game v) (y : Fin 5 → ℝ) (h : HA v y) :
    (1 : ℝ) * v ({2,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (-1 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({2,3} : Finset (Fin 5)) (by decide)).2,
    (H.two ({2,4} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,1,2} : Finset (Fin 5)) (by decide)).2,
    (lev2 h.l2).2.2.2.2.2.2]

theorem rA25 (H : Game v) (y : Fin 5 → ℝ) (h : HA v y) :
    (1 : ℝ) * v ({0,4} : Finset (Fin 5)) + (1 : ℝ) * v ({2,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,2} : Finset (Fin 5)) (by decide)).1,
    (H.two ({0,4} : Finset (Fin 5)) (by decide)).2,
    (H.two ({2,3} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,1,2} : Finset (Fin 5)) (by decide)).2,
    h.p02]

theorem rA26 (H : Game v) (y : Fin 5 → ℝ) (h : HA v y) :
    (1 : ℝ) * v ({1,4} : Finset (Fin 5)) + (1 : ℝ) * v ({2,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (-1 : ℝ) * y 1 + (-1 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({1,2} : Finset (Fin 5)) (by decide)).1,
    (H.two ({1,4} : Finset (Fin 5)) (by decide)).2,
    (H.two ({2,3} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,1,2} : Finset (Fin 5)) (by decide)).2,
    h.p12]

theorem rA27 (H : Game v) (y : Fin 5 → ℝ) (h : HA v y) :
    (1 : ℝ) * v ({2,3} : Finset (Fin 5)) + (1 : ℝ) * v ({2,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (-2 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [(lev2 h.l2).2.2.2.2.2.2]

theorem rA28 (H : Game v) (y : Fin 5 → ℝ) (h : HA v y) :
    (1 : ℝ) * v ({2,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({2,3} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,1,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rA29 (H : Game v) (y : Fin 5 → ℝ) (h : HA v y) :
    (1 : ℝ) * v ({2,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-2 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  rcases exc2 h.x2 with ⟨g2_1, g2_2, g2_3, g2_4, g2_5⟩ | ⟨g2_0, g2_2, g2_3, g2_4, g2_5⟩ | ⟨g2_0, g2_1, g2_3, g2_4, g2_5⟩ | ⟨g2_0, g2_1, g2_2, g2_4, g2_5⟩ | ⟨g2_0, g2_1, g2_2, g2_3, g2_5⟩ | ⟨g2_0, g2_1, g2_2, g2_3, g2_4⟩
  ·
    linarith only [h.p02,
      (lev2 g2_2).2.2.2.2.2.2]
  ·
    linarith only [h.p02,
      (lev2 g2_0).2.2.2.2.1]
  ·
    linarith only [h.p02,
      (lev2 g2_0).2.2.2.2.1]
  ·
    linarith only [h.p02,
      (lev2 g2_0).2.2.2.2.1]
  ·
    linarith only [h.p02,
      (lev2 g2_0).2.2.2.2.1]
  ·
    linarith only [h.p02,
      (lev2 g2_0).2.2.2.2.1]

theorem rA30 (H : Game v) (y : Fin 5 → ℝ) (h : HA v y) :
    (1 : ℝ) * v ({2,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2,4} : Finset (Fin 5)) + (-1 : ℝ) * y 1 + (-2 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  rcases exc2 h.x2 with ⟨g2_1, g2_2, g2_3, g2_4, g2_5⟩ | ⟨g2_0, g2_2, g2_3, g2_4, g2_5⟩ | ⟨g2_0, g2_1, g2_3, g2_4, g2_5⟩ | ⟨g2_0, g2_1, g2_2, g2_4, g2_5⟩ | ⟨g2_0, g2_1, g2_2, g2_3, g2_5⟩ | ⟨g2_0, g2_1, g2_2, g2_3, g2_4⟩
  ·
    linarith only [h.p12,
      (lev2 g2_4).2.2.2.2.2.2]
  ·
    linarith only [h.p12,
      (lev2 g2_0).2.2.1]
  ·
    linarith only [h.p12,
      (lev2 g2_0).2.2.1]
  ·
    linarith only [h.p12,
      (lev2 g2_0).2.2.1]
  ·
    linarith only [h.p12,
      (lev2 g2_0).2.2.1]
  ·
    linarith only [h.p12,
      (lev2 g2_0).2.2.1]

theorem rA31 (H : Game v) (y : Fin 5 → ℝ) (h : HA v y) :
    (1 : ℝ) * v ({2,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-2 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [h.sum.ge,
    (arm2 h.a2).2.2.1]

theorem rA32 (H : Game v) (y : Fin 5 → ℝ) (h : HA v y) :
    (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,3} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,1,2} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,1,3} : Finset (Fin 5)) (by decide)).2,
    h.p01]

theorem rA33 (H : Game v) (y : Fin 5 → ℝ) (h : HA v y) :
    (1 : ℝ) * v ({0,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,3} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  rcases exc0 h.x0 with ⟨g0_1, g0_2, g0_3, g0_4, g0_5⟩ | ⟨g0_0, g0_2, g0_3, g0_4, g0_5⟩ | ⟨g0_0, g0_1, g0_3, g0_4, g0_5⟩ | ⟨g0_0, g0_1, g0_2, g0_4, g0_5⟩ | ⟨g0_0, g0_1, g0_2, g0_3, g0_5⟩ | ⟨g0_0, g0_1, g0_2, g0_3, g0_4⟩
  ·
    linarith only [h.p01,
      (lev0 g0_1).2.2.2.2.2.2]
  ·
    linarith only [h.p01,
      (lev0 g0_0).2.2.2.2.2.1]
  ·
    linarith only [h.p01,
      (lev0 g0_0).2.2.2.2.2.1]
  ·
    linarith only [h.p01,
      (lev0 g0_0).2.2.2.2.2.1]
  ·
    linarith only [h.p01,
      (lev0 g0_0).2.2.2.2.2.1]
  ·
    linarith only [h.p01,
      (lev0 g0_0).2.2.2.2.2.1]

theorem rA34 (H : Game v) (y : Fin 5 → ℝ) (h : HA v y) :
    (1 : ℝ) * v ({1,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,3} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  rcases exc1 h.x1 with ⟨g1_1, g1_2, g1_3, g1_4, g1_5⟩ | ⟨g1_0, g1_2, g1_3, g1_4, g1_5⟩ | ⟨g1_0, g1_1, g1_3, g1_4, g1_5⟩ | ⟨g1_0, g1_1, g1_2, g1_4, g1_5⟩ | ⟨g1_0, g1_1, g1_2, g1_3, g1_5⟩ | ⟨g1_0, g1_1, g1_2, g1_3, g1_4⟩
  ·
    linarith only [h.p01,
      (lev1 g1_1).2.2.2.2.2.2]
  ·
    linarith only [h.p01,
      (lev1 g1_0).2.2.2.2.2.1]
  ·
    linarith only [h.p01,
      (lev1 g1_0).2.2.2.2.2.1]
  ·
    linarith only [h.p01,
      (lev1 g1_0).2.2.2.2.2.1]
  ·
    linarith only [h.p01,
      (lev1 g1_0).2.2.2.2.2.1]
  ·
    linarith only [h.p01,
      (lev1 g1_0).2.2.2.2.2.1]

theorem rA35 (H : Game v) (y : Fin 5 → ℝ) (h : HA v y) :
    (1 : ℝ) * v ({2,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,3} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({2,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,1,3} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rA36 (H : Game v) (y : Fin 5 → ℝ) (h : HA v y) :
    (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,4} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(pn01 ▸ h.q01)]

theorem rA37 (H : Game v) (y : Fin 5 → ℝ) (h : HA v y) :
    (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2,4} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  rcases exc0 h.x0 with ⟨g0_1, g0_2, g0_3, g0_4, g0_5⟩ | ⟨g0_0, g0_2, g0_3, g0_4, g0_5⟩ | ⟨g0_0, g0_1, g0_3, g0_4, g0_5⟩ | ⟨g0_0, g0_1, g0_2, g0_4, g0_5⟩ | ⟨g0_0, g0_1, g0_2, g0_3, g0_5⟩ | ⟨g0_0, g0_1, g0_2, g0_3, g0_4⟩
  ·
    linarith only [h.sum.ge,
      (lev0 g0_1).2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev0 g0_4).2.2.2.2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev0 g0_1).2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev0 g0_1).2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev0 g0_1).2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev0 g0_1).2.2.1]

theorem rA38 (H : Game v) (y : Fin 5 → ℝ) (h : HA v y) :
    (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,3} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-1 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  rcases exc1 h.x1 with ⟨g1_1, g1_2, g1_3, g1_4, g1_5⟩ | ⟨g1_0, g1_2, g1_3, g1_4, g1_5⟩ | ⟨g1_0, g1_1, g1_3, g1_4, g1_5⟩ | ⟨g1_0, g1_1, g1_2, g1_4, g1_5⟩ | ⟨g1_0, g1_1, g1_2, g1_3, g1_5⟩ | ⟨g1_0, g1_1, g1_2, g1_3, g1_4⟩
  ·
    linarith only [h.sum.ge,
      (lev1 g1_1).2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev1 g1_4).2.2.2.2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev1 g1_1).2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev1 g1_1).2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev1 g1_1).2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev1 g1_1).2.2.1]

theorem rA39 (H : Game v) (y : Fin 5 → ℝ) (h : HA v y) :
    (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2,4} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-1 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,1,3} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,2,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    h.p01]

theorem rA40 (H : Game v) (y : Fin 5 → ℝ) (h : HA v y) :
    (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2,3} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,2} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,1,2} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,2,3} : Finset (Fin 5)) (by decide)).2,
    h.p02]

theorem rA41 (H : Game v) (y : Fin 5 → ℝ) (h : HA v y) :
    (1 : ℝ) * v ({0,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2,3} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-1 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  rcases exc0 h.x0 with ⟨g0_1, g0_2, g0_3, g0_4, g0_5⟩ | ⟨g0_0, g0_2, g0_3, g0_4, g0_5⟩ | ⟨g0_0, g0_1, g0_3, g0_4, g0_5⟩ | ⟨g0_0, g0_1, g0_2, g0_4, g0_5⟩ | ⟨g0_0, g0_1, g0_2, g0_3, g0_5⟩ | ⟨g0_0, g0_1, g0_2, g0_3, g0_4⟩
  ·
    linarith only [h.p02,
      (lev0 g0_3).2.2.2.2.2.2]
  ·
    linarith only [h.p02,
      (lev0 g0_0).2.2.2.1]
  ·
    linarith only [h.p02,
      (lev0 g0_0).2.2.2.1]
  ·
    linarith only [h.p02,
      (lev0 g0_0).2.2.2.1]
  ·
    linarith only [h.p02,
      (lev0 g0_0).2.2.2.1]
  ·
    linarith only [h.p02,
      (lev0 g0_0).2.2.2.1]

theorem rA42 (H : Game v) (y : Fin 5 → ℝ) (h : HA v y) :
    (1 : ℝ) * v ({1,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2,3} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({1,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,2,3} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rA43 (H : Game v) (y : Fin 5 → ℝ) (h : HA v y) :
    (1 : ℝ) * v ({2,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2,3} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-2 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  rcases exc2 h.x2 with ⟨g2_1, g2_2, g2_3, g2_4, g2_5⟩ | ⟨g2_0, g2_2, g2_3, g2_4, g2_5⟩ | ⟨g2_0, g2_1, g2_3, g2_4, g2_5⟩ | ⟨g2_0, g2_1, g2_2, g2_4, g2_5⟩ | ⟨g2_0, g2_1, g2_2, g2_3, g2_5⟩ | ⟨g2_0, g2_1, g2_2, g2_3, g2_4⟩
  ·
    linarith only [h.p02,
      (lev2 g2_1).2.2.2.2.2.2]
  ·
    linarith only [h.p02,
      (lev2 g2_0).2.2.2.2.2.1]
  ·
    linarith only [h.p02,
      (lev2 g2_0).2.2.2.2.2.1]
  ·
    linarith only [h.p02,
      (lev2 g2_0).2.2.2.2.2.1]
  ·
    linarith only [h.p02,
      (lev2 g2_0).2.2.2.2.2.1]
  ·
    linarith only [h.p02,
      (lev2 g2_0).2.2.2.2.2.1]

theorem rA44 (H : Game v) (y : Fin 5 → ℝ) (h : HA v y) :
    (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2,3} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  rcases exc0 h.x0 with ⟨g0_1, g0_2, g0_3, g0_4, g0_5⟩ | ⟨g0_0, g0_2, g0_3, g0_4, g0_5⟩ | ⟨g0_0, g0_1, g0_3, g0_4, g0_5⟩ | ⟨g0_0, g0_1, g0_2, g0_4, g0_5⟩ | ⟨g0_0, g0_1, g0_2, g0_3, g0_5⟩ | ⟨g0_0, g0_1, g0_2, g0_3, g0_4⟩
  ·
    linarith only [h.sum.ge,
      (lev0 g0_2).2.2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev0 g0_2).2.2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev0 g0_3).2.2.2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev0 g0_2).2.2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev0 g0_2).2.2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev0 g0_2).2.2.2.1]

theorem rA45 (H : Game v) (y : Fin 5 → ℝ) (h : HA v y) :
    (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2,4} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-2 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [(pn02 ▸ h.q02)]

theorem rA46 (H : Game v) (y : Fin 5 → ℝ) (h : HA v y) :
    (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2,3} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-2 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  rcases exc2 h.x2 with ⟨g2_1, g2_2, g2_3, g2_4, g2_5⟩ | ⟨g2_0, g2_2, g2_3, g2_4, g2_5⟩ | ⟨g2_0, g2_1, g2_3, g2_4, g2_5⟩ | ⟨g2_0, g2_1, g2_2, g2_4, g2_5⟩ | ⟨g2_0, g2_1, g2_2, g2_3, g2_5⟩ | ⟨g2_0, g2_1, g2_2, g2_3, g2_4⟩
  ·
    linarith only [h.sum.ge,
      (lev2 g2_1).2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev2 g2_4).2.2.2.2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev2 g2_1).2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev2 g2_1).2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev2 g2_1).2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev2 g2_1).2.2.1]

theorem rA47 (H : Game v) (y : Fin 5 → ℝ) (h : HA v y) :
    (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2,4} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-2 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,2} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,2,3} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,2,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    h.p02]

theorem rA48 (H : Game v) (y : Fin 5 → ℝ) (h : HA v y) :
    (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2,3} : Finset (Fin 5)) + (-1 : ℝ) * y 1 + (-1 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({1,2} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,1,2} : Finset (Fin 5)) (by decide)).2,
    (H.three ({1,2,3} : Finset (Fin 5)) (by decide)).2,
    h.p12]

theorem rA49 (H : Game v) (y : Fin 5 → ℝ) (h : HA v y) :
    (1 : ℝ) * v ({0,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2,3} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({1,2,3} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rA50 (H : Game v) (y : Fin 5 → ℝ) (h : HA v y) :
    (1 : ℝ) * v ({1,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2,3} : Finset (Fin 5)) + (-2 : ℝ) * y 1 + (-1 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  rcases exc1 h.x1 with ⟨g1_1, g1_2, g1_3, g1_4, g1_5⟩ | ⟨g1_0, g1_2, g1_3, g1_4, g1_5⟩ | ⟨g1_0, g1_1, g1_3, g1_4, g1_5⟩ | ⟨g1_0, g1_1, g1_2, g1_4, g1_5⟩ | ⟨g1_0, g1_1, g1_2, g1_3, g1_5⟩ | ⟨g1_0, g1_1, g1_2, g1_3, g1_4⟩
  ·
    linarith only [h.p12,
      (lev1 g1_3).2.2.2.2.2.2]
  ·
    linarith only [h.p12,
      (lev1 g1_0).2.2.2.1]
  ·
    linarith only [h.p12,
      (lev1 g1_0).2.2.2.1]
  ·
    linarith only [h.p12,
      (lev1 g1_0).2.2.2.1]
  ·
    linarith only [h.p12,
      (lev1 g1_0).2.2.2.1]
  ·
    linarith only [h.p12,
      (lev1 g1_0).2.2.2.1]

theorem rA51 (H : Game v) (y : Fin 5 → ℝ) (h : HA v y) :
    (1 : ℝ) * v ({2,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2,3} : Finset (Fin 5)) + (-1 : ℝ) * y 1 + (-2 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  rcases exc2 h.x2 with ⟨g2_1, g2_2, g2_3, g2_4, g2_5⟩ | ⟨g2_0, g2_2, g2_3, g2_4, g2_5⟩ | ⟨g2_0, g2_1, g2_3, g2_4, g2_5⟩ | ⟨g2_0, g2_1, g2_2, g2_4, g2_5⟩ | ⟨g2_0, g2_1, g2_2, g2_3, g2_5⟩ | ⟨g2_0, g2_1, g2_2, g2_3, g2_4⟩
  ·
    linarith only [h.p12,
      (lev2 g2_3).2.2.2.2.2.2]
  ·
    linarith only [h.p12,
      (lev2 g2_0).2.2.2.1]
  ·
    linarith only [h.p12,
      (lev2 g2_0).2.2.2.1]
  ·
    linarith only [h.p12,
      (lev2 g2_0).2.2.2.1]
  ·
    linarith only [h.p12,
      (lev2 g2_0).2.2.2.1]
  ·
    linarith only [h.p12,
      (lev2 g2_0).2.2.2.1]

theorem rA52 (H : Game v) (y : Fin 5 → ℝ) (h : HA v y) :
    (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,4} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2,3} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-1 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  rcases exc1 h.x1 with ⟨g1_1, g1_2, g1_3, g1_4, g1_5⟩ | ⟨g1_0, g1_2, g1_3, g1_4, g1_5⟩ | ⟨g1_0, g1_1, g1_3, g1_4, g1_5⟩ | ⟨g1_0, g1_1, g1_2, g1_4, g1_5⟩ | ⟨g1_0, g1_1, g1_2, g1_3, g1_5⟩ | ⟨g1_0, g1_1, g1_2, g1_3, g1_4⟩
  ·
    linarith only [h.sum.ge,
      (lev1 g1_2).2.2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev1 g1_2).2.2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev1 g1_3).2.2.2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev1 g1_2).2.2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev1 g1_2).2.2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev1 g1_2).2.2.2.1]

theorem rA53 (H : Game v) (y : Fin 5 → ℝ) (h : HA v y) :
    (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2,4} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2,3} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-2 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  rcases exc2 h.x2 with ⟨g2_1, g2_2, g2_3, g2_4, g2_5⟩ | ⟨g2_0, g2_2, g2_3, g2_4, g2_5⟩ | ⟨g2_0, g2_1, g2_3, g2_4, g2_5⟩ | ⟨g2_0, g2_1, g2_2, g2_4, g2_5⟩ | ⟨g2_0, g2_1, g2_2, g2_3, g2_5⟩ | ⟨g2_0, g2_1, g2_2, g2_3, g2_4⟩
  ·
    linarith only [h.sum.ge,
      (lev2 g2_2).2.2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev2 g2_2).2.2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev2 g2_3).2.2.2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev2 g2_2).2.2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev2 g2_2).2.2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev2 g2_2).2.2.2.1]

theorem rA54 (H : Game v) (y : Fin 5 → ℝ) (h : HA v y) :
    (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2,3} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2,4} : Finset (Fin 5)) + (-2 : ℝ) * y 1 + (-2 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [(pn12 ▸ h.q12)]

theorem rA55 (H : Game v) (y : Fin 5 → ℝ) (h : HA v y) :
    (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-2 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({1,2} : Finset (Fin 5)) (by decide)).1,
    (H.three ({1,2,3} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,2,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    h.p12]

theorem rA56 (H : Game v) (y : Fin 5 → ℝ) (h : HA v y) :
    (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2,3} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.four ({0,1,2,3} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rA57 (H : Game v) (y : Fin 5 → ℝ) (h : HA v y) :
    (1 : ℝ) * v ({0,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2,3} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [h.sum.ge,
    (arm0 h.a0).2.2.2]

theorem rA58 (H : Game v) (y : Fin 5 → ℝ) (h : HA v y) :
    (1 : ℝ) * v ({1,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2,3} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-1 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [h.sum.ge,
    (arm1 h.a1).2.2.2]

theorem rA59 (H : Game v) (y : Fin 5 → ℝ) (h : HA v y) :
    (1 : ℝ) * v ({2,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2,3} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-2 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [h.sum.ge,
    (arm2 h.a2).2.2.2]

theorem rA60 (H : Game v) (y : Fin 5 → ℝ) (h : HA v y) :
    (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2,3} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-1 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,1,4} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,2,3} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    h.p01]

theorem rA61 (H : Game v) (y : Fin 5 → ℝ) (h : HA v y) :
    (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2,3} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-2 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,2} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,2,4} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,2,3} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    h.p02]

theorem rA62 (H : Game v) (y : Fin 5 → ℝ) (h : HA v y) :
    (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2,3} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-2 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({1,2} : Finset (Fin 5)) (by decide)).1,
    (H.three ({1,2,4} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,2,3} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    h.p12]

theorem rA63 (H : Game v) (y : Fin 5 → ℝ) (h : HA v y) :
    (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2,4} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-2 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.three ({0,1,2} : Finset (Fin 5)) (by decide)).1,
    (H.four ({0,1,2,3} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,2,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rA64 (H : Game v) (y : Fin 5 → ℝ) (h : HA v y) :
    (1 : ℝ) * v ({3,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({3,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,1,2} : Finset (Fin 5)) (by decide)).2]

theorem rA65 (H : Game v) (y : Fin 5 → ℝ) (h : HA v y) :
    (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,3,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) ≤ 0 := by
  rcases exc0 h.x0 with ⟨g0_1, g0_2, g0_3, g0_4, g0_5⟩ | ⟨g0_0, g0_2, g0_3, g0_4, g0_5⟩ | ⟨g0_0, g0_1, g0_3, g0_4, g0_5⟩ | ⟨g0_0, g0_1, g0_2, g0_4, g0_5⟩ | ⟨g0_0, g0_1, g0_2, g0_3, g0_5⟩ | ⟨g0_0, g0_1, g0_2, g0_3, g0_4⟩
  ·
    linarith only [(lev0 g0_5).2.2.2.2.2.2]
  ·
    linarith only [(lev0 g0_0).2.1]
  ·
    linarith only [(lev0 g0_0).2.1]
  ·
    linarith only [(lev0 g0_0).2.1]
  ·
    linarith only [(lev0 g0_0).2.1]
  ·
    linarith only [(lev0 g0_0).2.1]

theorem rA66 (H : Game v) (y : Fin 5 → ℝ) (h : HA v y) :
    (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({1,3,4} : Finset (Fin 5)) + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  rcases exc1 h.x1 with ⟨g1_1, g1_2, g1_3, g1_4, g1_5⟩ | ⟨g1_0, g1_2, g1_3, g1_4, g1_5⟩ | ⟨g1_0, g1_1, g1_3, g1_4, g1_5⟩ | ⟨g1_0, g1_1, g1_2, g1_4, g1_5⟩ | ⟨g1_0, g1_1, g1_2, g1_3, g1_5⟩ | ⟨g1_0, g1_1, g1_2, g1_3, g1_4⟩
  ·
    linarith only [(lev1 g1_5).2.2.2.2.2.2]
  ·
    linarith only [(lev1 g1_0).2.1]
  ·
    linarith only [(lev1 g1_0).2.1]
  ·
    linarith only [(lev1 g1_0).2.1]
  ·
    linarith only [(lev1 g1_0).2.1]
  ·
    linarith only [(lev1 g1_0).2.1]

theorem rA67 (H : Game v) (y : Fin 5 → ℝ) (h : HA v y) :
    (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({2,3,4} : Finset (Fin 5)) + (-1 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  rcases exc2 h.x2 with ⟨g2_1, g2_2, g2_3, g2_4, g2_5⟩ | ⟨g2_0, g2_2, g2_3, g2_4, g2_5⟩ | ⟨g2_0, g2_1, g2_3, g2_4, g2_5⟩ | ⟨g2_0, g2_1, g2_2, g2_4, g2_5⟩ | ⟨g2_0, g2_1, g2_2, g2_3, g2_5⟩ | ⟨g2_0, g2_1, g2_2, g2_3, g2_4⟩
  ·
    linarith only [(lev2 g2_5).2.2.2.2.2.2]
  ·
    linarith only [(lev2 g2_0).2.1]
  ·
    linarith only [(lev2 g2_0).2.1]
  ·
    linarith only [(lev2 g2_0).2.1]
  ·
    linarith only [(lev2 g2_0).2.1]
  ·
    linarith only [(lev2 g2_0).2.1]

theorem rA68 (H : Game v) (y : Fin 5 → ℝ) (h : HA v y) :
    (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,3,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,1,2} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,3,4} : Finset (Fin 5)) (by decide)).2,
    h.p01]

theorem rA69 (H : Game v) (y : Fin 5 → ℝ) (h : HA v y) :
    (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2,3,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,2} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,1,2} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,2,3,4} : Finset (Fin 5)) (by decide)).2,
    h.p02]

theorem rA70 (H : Game v) (y : Fin 5 → ℝ) (h : HA v y) :
    (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2,3,4} : Finset (Fin 5)) + (-1 : ℝ) * y 1 + (-1 : ℝ) * y 2 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({1,2} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,1,2} : Finset (Fin 5)) (by decide)).2,
    (H.four ({1,2,3,4} : Finset (Fin 5)) (by decide)).2,
    h.p12]

theorem rB0 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({2,3,4} : Finset (Fin 5)) + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.three ({2,3,4} : Finset (Fin 5)) (by decide)).2]

theorem rB1 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2,3,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) ≤ 0 := by
  linarith only [(arm0 h.a0).1]

theorem rB2 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2,3,4} : Finset (Fin 5)) + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(arm1 h.a1).1]

theorem rB3 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 ≤ 0 := by
  linarith only [h.sum.ge]

theorem rB4 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({3,4} : Finset (Fin 5)) + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({3,4} : Finset (Fin 5)) (by decide)).2]

theorem rB5 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,3,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,2} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,3,4} : Finset (Fin 5)) (by decide)).2,
    (lev0 h.l0).2.1]

theorem rB6 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({1,3,4} : Finset (Fin 5)) + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,2} : Finset (Fin 5)) (by decide)).1,
    (H.three ({1,3,4} : Finset (Fin 5)) (by decide)).2,
    (lev1 h.l1).2.1]

theorem rB7 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,3,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.four ({0,1,3,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rB8 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2} : Finset (Fin 5)) + (1 : ℝ) * v ({3,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,2} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,3} : Finset (Fin 5)) (by decide)).1,
    (H.two ({0,4} : Finset (Fin 5)) (by decide)).1,
    (H.two ({3,4} : Finset (Fin 5)) (by decide)).2,
    (lev0 h.l0).1]

theorem rB9 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,3,4} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-1 : ℝ) ≤ 0 := by
  linarith only [(lev0 h.l0).2.1]

theorem rB10 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2} : Finset (Fin 5)) + (1 : ℝ) * v ({1,3,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,2} : Finset (Fin 5)) (by decide)).2,
    (H.three ({1,3,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rB11 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,3,4} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [h.sum.ge,
    (arm0 h.a0).2.1]

theorem rB12 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({3,4} : Finset (Fin 5)) + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,2} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,3} : Finset (Fin 5)) (by decide)).1,
    (H.two ({1,4} : Finset (Fin 5)) (by decide)).1,
    (H.two ({3,4} : Finset (Fin 5)) (by decide)).2,
    (lev1 h.l1).1]

theorem rB13 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,3,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({1,2} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,3,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rB14 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({1,3,4} : Finset (Fin 5)) + (-2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(lev1 h.l1).2.1]

theorem rB15 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,3,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [h.sum.ge,
    (arm1 h.a1).2.1]

theorem rB16 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({3,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({3,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,1,2} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rB17 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,3,4} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  rcases exc0 h.x0 with ⟨g0_1, g0_2, g0_3, g0_4, g0_5⟩ | ⟨g0_0, g0_2, g0_3, g0_4, g0_5⟩ | ⟨g0_0, g0_1, g0_3, g0_4, g0_5⟩ | ⟨g0_0, g0_1, g0_2, g0_4, g0_5⟩ | ⟨g0_0, g0_1, g0_2, g0_3, g0_5⟩ | ⟨g0_0, g0_1, g0_2, g0_3, g0_4⟩
  ·
    linarith only [h.sum.ge,
      (lev0 g0_5).2.2.2.2.2.2]
  ·
    linarith only [h.sum.ge,
      (lev0 g0_0).2.1]
  ·
    linarith only [h.sum.ge,
      (lev0 g0_0).2.1]
  ·
    linarith only [h.sum.ge,
      (lev0 g0_0).2.1]
  ·
    linarith only [h.sum.ge,
      (lev0 g0_0).2.1]
  ·
    linarith only [h.sum.ge,
      (lev0 g0_0).2.1]

theorem rB18 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({1,3,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  rcases exc1 h.x1 with ⟨g1_1, g1_2, g1_3, g1_4, g1_5⟩ | ⟨g1_0, g1_2, g1_3, g1_4, g1_5⟩ | ⟨g1_0, g1_1, g1_3, g1_4, g1_5⟩ | ⟨g1_0, g1_1, g1_2, g1_4, g1_5⟩ | ⟨g1_0, g1_1, g1_2, g1_3, g1_5⟩ | ⟨g1_0, g1_1, g1_2, g1_3, g1_4⟩
  ·
    linarith only [h.sum.ge,
      (lev1 g1_5).2.2.2.2.2.2]
  ·
    linarith only [h.sum.ge,
      (lev1 g1_0).2.1]
  ·
    linarith only [h.sum.ge,
      (lev1 g1_0).2.1]
  ·
    linarith only [h.sum.ge,
      (lev1 g1_0).2.1]
  ·
    linarith only [h.sum.ge,
      (lev1 g1_0).2.1]
  ·
    linarith only [h.sum.ge,
      (lev1 g1_0).2.1]

theorem rB19 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,3,4} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,1,2} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,3,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rB20 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({2,4} : Finset (Fin 5)) + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({2,4} : Finset (Fin 5)) (by decide)).2]

theorem rB21 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,3} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,2,4} : Finset (Fin 5)) (by decide)).2,
    (lev0 h.l0).2.2.1]

theorem rB22 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2,4} : Finset (Fin 5)) + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,3} : Finset (Fin 5)) (by decide)).1,
    (H.three ({1,2,4} : Finset (Fin 5)) (by decide)).2,
    (lev1 h.l1).2.2.1]

theorem rB23 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.four ({0,1,2,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rB24 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,3} : Finset (Fin 5)) + (1 : ℝ) * v ({2,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,2} : Finset (Fin 5)) (by decide)).1,
    (H.two ({0,3} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,4} : Finset (Fin 5)) (by decide)).1,
    (H.two ({2,4} : Finset (Fin 5)) (by decide)).2,
    (lev0 h.l0).1]

theorem rB25 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2,4} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-1 : ℝ) ≤ 0 := by
  linarith only [(lev0 h.l0).2.2.1]

theorem rB26 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,3} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,3} : Finset (Fin 5)) (by decide)).2,
    (H.three ({1,2,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rB27 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2,4} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [h.sum.ge,
    (arm0 h.a0).2.2.1]

theorem rB28 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({1,3} : Finset (Fin 5)) + (1 : ℝ) * v ({2,4} : Finset (Fin 5)) + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,2} : Finset (Fin 5)) (by decide)).1,
    (H.two ({1,3} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,4} : Finset (Fin 5)) (by decide)).1,
    (H.two ({2,4} : Finset (Fin 5)) (by decide)).2,
    (lev1 h.l1).1]

theorem rB29 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({1,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({1,3} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,2,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rB30 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({1,3} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2,4} : Finset (Fin 5)) + (-2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(lev1 h.l1).2.2.1]

theorem rB31 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({1,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [h.sum.ge,
    (arm1 h.a1).2.2.1]

theorem rB32 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({2,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,3} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({2,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,1,3} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rB33 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2,4} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  rcases exc0 h.x0 with ⟨g0_1, g0_2, g0_3, g0_4, g0_5⟩ | ⟨g0_0, g0_2, g0_3, g0_4, g0_5⟩ | ⟨g0_0, g0_1, g0_3, g0_4, g0_5⟩ | ⟨g0_0, g0_1, g0_2, g0_4, g0_5⟩ | ⟨g0_0, g0_1, g0_2, g0_3, g0_5⟩ | ⟨g0_0, g0_1, g0_2, g0_3, g0_4⟩
  ·
    linarith only [h.sum.ge,
      (lev0 g0_1).2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev0 g0_4).2.2.2.2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev0 g0_1).2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev0 g0_1).2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev0 g0_1).2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev0 g0_1).2.2.1]

theorem rB34 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,3} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  rcases exc1 h.x1 with ⟨g1_1, g1_2, g1_3, g1_4, g1_5⟩ | ⟨g1_0, g1_2, g1_3, g1_4, g1_5⟩ | ⟨g1_0, g1_1, g1_3, g1_4, g1_5⟩ | ⟨g1_0, g1_1, g1_2, g1_4, g1_5⟩ | ⟨g1_0, g1_1, g1_2, g1_3, g1_5⟩ | ⟨g1_0, g1_1, g1_2, g1_3, g1_4⟩
  ·
    linarith only [h.sum.ge,
      (lev1 g1_1).2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev1 g1_4).2.2.2.2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev1 g1_1).2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev1 g1_1).2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev1 g1_1).2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev1 g1_1).2.2.1]

theorem rB35 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2,4} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,1,3} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,2,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rB36 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({2,3} : Finset (Fin 5)) + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({2,3} : Finset (Fin 5)) (by decide)).2]

theorem rB37 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2,3} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,4} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,2,3} : Finset (Fin 5)) (by decide)).2,
    (lev0 h.l0).2.2.2.1]

theorem rB38 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2,3} : Finset (Fin 5)) + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,4} : Finset (Fin 5)) (by decide)).1,
    (H.three ({1,2,3} : Finset (Fin 5)) (by decide)).2,
    (lev1 h.l1).2.2.2.1]

theorem rB39 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2,3} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.four ({0,1,2,3} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rB40 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,4} : Finset (Fin 5)) + (1 : ℝ) * v ({2,3} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,2} : Finset (Fin 5)) (by decide)).1,
    (H.two ({0,3} : Finset (Fin 5)) (by decide)).1,
    (H.two ({0,4} : Finset (Fin 5)) (by decide)).2,
    (H.two ({2,3} : Finset (Fin 5)) (by decide)).2,
    (lev0 h.l0).1]

theorem rB41 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2,3} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-1 : ℝ) ≤ 0 := by
  linarith only [(lev0 h.l0).2.2.2.1]

theorem rB42 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,4} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2,3} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({1,2,3} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rB43 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2,3} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [h.sum.ge,
    (arm0 h.a0).2.2.2]

theorem rB44 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({1,4} : Finset (Fin 5)) + (1 : ℝ) * v ({2,3} : Finset (Fin 5)) + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,2} : Finset (Fin 5)) (by decide)).1,
    (H.two ({1,3} : Finset (Fin 5)) (by decide)).1,
    (H.two ({1,4} : Finset (Fin 5)) (by decide)).2,
    (H.two ({2,3} : Finset (Fin 5)) (by decide)).2,
    (lev1 h.l1).1]

theorem rB45 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({1,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2,3} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({1,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,2,3} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rB46 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({1,4} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2,3} : Finset (Fin 5)) + (-2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(lev1 h.l1).2.2.2.1]

theorem rB47 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({1,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2,3} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [h.sum.ge,
    (arm1 h.a1).2.2.2]

theorem rB48 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({2,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({2,3} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,1,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rB49 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2,3} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  rcases exc0 h.x0 with ⟨g0_1, g0_2, g0_3, g0_4, g0_5⟩ | ⟨g0_0, g0_2, g0_3, g0_4, g0_5⟩ | ⟨g0_0, g0_1, g0_3, g0_4, g0_5⟩ | ⟨g0_0, g0_1, g0_2, g0_4, g0_5⟩ | ⟨g0_0, g0_1, g0_2, g0_3, g0_5⟩ | ⟨g0_0, g0_1, g0_2, g0_3, g0_4⟩
  ·
    linarith only [h.sum.ge,
      (lev0 g0_2).2.2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev0 g0_2).2.2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev0 g0_3).2.2.2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev0 g0_2).2.2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev0 g0_2).2.2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev0 g0_2).2.2.2.1]

theorem rB50 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,4} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2,3} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  rcases exc1 h.x1 with ⟨g1_1, g1_2, g1_3, g1_4, g1_5⟩ | ⟨g1_0, g1_2, g1_3, g1_4, g1_5⟩ | ⟨g1_0, g1_1, g1_3, g1_4, g1_5⟩ | ⟨g1_0, g1_1, g1_2, g1_4, g1_5⟩ | ⟨g1_0, g1_1, g1_2, g1_3, g1_5⟩ | ⟨g1_0, g1_1, g1_2, g1_3, g1_4⟩
  ·
    linarith only [h.sum.ge,
      (lev1 g1_2).2.2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev1 g1_2).2.2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev1 g1_3).2.2.2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev1 g1_2).2.2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev1 g1_2).2.2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev1 g1_2).2.2.2.1]

theorem rB51 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2,3} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,1,4} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,2,3} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rB52 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2]

theorem rB53 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,2} : Finset (Fin 5)) (by decide)).1,
    (H.two ({0,3} : Finset (Fin 5)) (by decide)).1,
    (H.two ({0,4} : Finset (Fin 5)) (by decide)).2,
    (lev0 h.l0).1]

theorem rB54 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({1,4} : Finset (Fin 5)) + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,2} : Finset (Fin 5)) (by decide)).1,
    (H.two ({1,3} : Finset (Fin 5)) (by decide)).1,
    (H.two ({1,4} : Finset (Fin 5)) (by decide)).2,
    (lev1 h.l1).1]

theorem rB55 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.three ({0,1,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rB56 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,3} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,2} : Finset (Fin 5)) (by decide)).1,
    (H.two ({0,3} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,4} : Finset (Fin 5)) (by decide)).1,
    (lev0 h.l0).1]

theorem rB57 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,4} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,2} : Finset (Fin 5)) (by decide)).1,
    (H.two ({0,3} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,4} : Finset (Fin 5)) (by decide)).2,
    (lev0 h.l0).1]

theorem rB58 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,3} : Finset (Fin 5)) + (1 : ℝ) * v ({1,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,3} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rB59 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,4} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,2} : Finset (Fin 5)) (by decide)).1,
    (H.two ({0,3} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,1,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev0 h.l0).2.2.2.2.1]

theorem rB60 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({1,3} : Finset (Fin 5)) + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,2} : Finset (Fin 5)) (by decide)).1,
    (H.two ({1,3} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,4} : Finset (Fin 5)) (by decide)).1,
    (lev1 h.l1).1]

theorem rB61 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,4} : Finset (Fin 5)) + (1 : ℝ) * v ({1,3} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,4} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,3} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rB62 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({1,3} : Finset (Fin 5)) + (1 : ℝ) * v ({1,4} : Finset (Fin 5)) + (-2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,2} : Finset (Fin 5)) (by decide)).1,
    (H.two ({1,3} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,4} : Finset (Fin 5)) (by decide)).2,
    (lev1 h.l1).1]

theorem rB63 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({1,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({1,2} : Finset (Fin 5)) (by decide)).1,
    (H.two ({1,3} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,1,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev1 h.l1).2.2.2.2.1]

theorem rB64 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,3} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.three ({0,1,3} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rB65 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,3} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,2} : Finset (Fin 5)) (by decide)).1,
    (H.two ({0,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,1,3} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev0 h.l0).2.2.2.2.2.1]

theorem rB66 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({1,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,3} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({1,2} : Finset (Fin 5)) (by decide)).1,
    (H.two ({1,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,1,3} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev1 h.l1).2.2.2.2.2.1]

theorem rB67 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,4} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,1,3} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,1,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rB68 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,2} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,3} : Finset (Fin 5)) (by decide)).1,
    (H.two ({0,4} : Finset (Fin 5)) (by decide)).1,
    (lev0 h.l0).1]

theorem rB69 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,4} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,2} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,3} : Finset (Fin 5)) (by decide)).1,
    (H.two ({0,4} : Finset (Fin 5)) (by decide)).2,
    (lev0 h.l0).1]

theorem rB70 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2} : Finset (Fin 5)) + (1 : ℝ) * v ({1,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,2} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rB71 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,4} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,2} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,3} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,1,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev0 h.l0).2.2.2.2.1]

theorem rB72 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,3} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,2} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,3} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,4} : Finset (Fin 5)) (by decide)).1,
    (lev0 h.l0).1]

theorem rB73 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,4} : Finset (Fin 5)) + (-3 : ℝ) * y 0 + (-1 : ℝ) ≤ 0 := by
  linarith only [(lev0 h.l0).1]

theorem rB74 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,3} : Finset (Fin 5)) + (1 : ℝ) * v ({1,4} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).1,
    (H.two ({0,2} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,3} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,4} : Finset (Fin 5)) (by decide)).1,
    (H.two ({1,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev0 h.l0).1]

theorem rB75 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,4} : Finset (Fin 5)) + (-3 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [h.sum.ge,
    (lev0 h.l0).2.2.2.2.1]

theorem rB76 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2} : Finset (Fin 5)) + (1 : ℝ) * v ({1,3} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,2} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,3} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rB77 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,4} : Finset (Fin 5)) + (1 : ℝ) * v ({1,3} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).1,
    (H.two ({0,2} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,3} : Finset (Fin 5)) (by decide)).1,
    (H.two ({0,4} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,3} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev0 h.l0).1]

theorem rB78 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2} : Finset (Fin 5)) + (1 : ℝ) * v ({1,3} : Finset (Fin 5)) + (1 : ℝ) * v ({1,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).1,
    (H.two ({0,2} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,2} : Finset (Fin 5)) (by decide)).1,
    (H.two ({1,3} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev1 h.l1).1]

theorem rB79 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2} : Finset (Fin 5)) + (1 : ℝ) * v ({1,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,4} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).1,
    (H.two ({0,2} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,3} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,1,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rB80 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,3} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,2} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,4} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,1,3} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev0 h.l0).2.2.2.2.2.1]

theorem rB81 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,3} : Finset (Fin 5)) + (-3 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [h.sum.ge,
    (lev0 h.l0).2.2.2.2.2.1]

theorem rB82 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2} : Finset (Fin 5)) + (1 : ℝ) * v ({1,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,3} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).1,
    (H.two ({0,2} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,1,3} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rB83 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,4} : Finset (Fin 5)) + (-3 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  rcases exc0 h.x0 with ⟨g0_1, g0_2, g0_3, g0_4, g0_5⟩ | ⟨g0_0, g0_2, g0_3, g0_4, g0_5⟩ | ⟨g0_0, g0_1, g0_3, g0_4, g0_5⟩ | ⟨g0_0, g0_1, g0_2, g0_4, g0_5⟩ | ⟨g0_0, g0_1, g0_2, g0_3, g0_5⟩ | ⟨g0_0, g0_1, g0_2, g0_3, g0_4⟩
  ·
    linarith only [h.sum.ge,
      (lev0 g0_1).2.2.2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev0 g0_2).2.2.2.2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev0 g0_1).2.2.2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev0 g0_1).2.2.2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev0 g0_1).2.2.2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev0 g0_1).2.2.2.2.1]

theorem rB84 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2} : Finset (Fin 5)) + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,2} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,3} : Finset (Fin 5)) (by decide)).1,
    (H.two ({1,4} : Finset (Fin 5)) (by decide)).1,
    (lev1 h.l1).1]

theorem rB85 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,4} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,4} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,2} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rB86 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({1,4} : Finset (Fin 5)) + (-2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,2} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,3} : Finset (Fin 5)) (by decide)).1,
    (H.two ({1,4} : Finset (Fin 5)) (by decide)).2,
    (lev1 h.l1).1]

theorem rB87 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({1,2} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,3} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,1,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev1 h.l1).2.2.2.2.1]

theorem rB88 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,3} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,3} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,2} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rB89 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,4} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).1,
    (H.two ({0,2} : Finset (Fin 5)) (by decide)).1,
    (H.two ({0,3} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,4} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,2} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev0 h.l0).1]

theorem rB90 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,3} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({1,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).1,
    (H.two ({0,3} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,2} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,3} : Finset (Fin 5)) (by decide)).1,
    (H.two ({1,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev1 h.l1).1]

theorem rB91 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,3} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,4} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).1,
    (H.two ({0,3} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,2} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,1,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rB92 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({1,3} : Finset (Fin 5)) + (-2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,2} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,3} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,4} : Finset (Fin 5)) (by decide)).1,
    (lev1 h.l1).1]

theorem rB93 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,4} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({1,3} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).1,
    (H.two ({0,4} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,2} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,3} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,4} : Finset (Fin 5)) (by decide)).1,
    h.sum.ge,
    (lev1 h.l1).1]

theorem rB94 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({1,3} : Finset (Fin 5)) + (1 : ℝ) * v ({1,4} : Finset (Fin 5)) + (-3 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(lev1 h.l1).1]

theorem rB95 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({1,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-3 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [h.sum.ge,
    (lev1 h.l1).2.2.2.2.1]

theorem rB96 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,3} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({1,2} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,4} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,1,3} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev1 h.l1).2.2.2.2.2.1]

theorem rB97 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,4} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,3} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).1,
    (H.two ({0,4} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,2} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,1,3} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rB98 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({1,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,3} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-3 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [h.sum.ge,
    (lev1 h.l1).2.2.2.2.2.1]

theorem rB99 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,4} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-3 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  rcases exc1 h.x1 with ⟨g1_1, g1_2, g1_3, g1_4, g1_5⟩ | ⟨g1_0, g1_2, g1_3, g1_4, g1_5⟩ | ⟨g1_0, g1_1, g1_3, g1_4, g1_5⟩ | ⟨g1_0, g1_1, g1_2, g1_4, g1_5⟩ | ⟨g1_0, g1_1, g1_2, g1_3, g1_5⟩ | ⟨g1_0, g1_1, g1_2, g1_3, g1_4⟩
  ·
    linarith only [h.sum.ge,
      (lev1 g1_1).2.2.2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev1 g1_2).2.2.2.2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev1 g1_1).2.2.2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev1 g1_1).2.2.2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev1 g1_1).2.2.2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev1 g1_1).2.2.2.2.1]

theorem rB100 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.three ({0,1,2} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rB101 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,3} : Finset (Fin 5)) (by decide)).1,
    (H.two ({0,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,1,2} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev0 h.l0).2.2.2.2.2.2]

theorem rB102 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({1,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({1,3} : Finset (Fin 5)) (by decide)).1,
    (H.two ({1,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,1,2} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev1 h.l1).2.2.2.2.2.2]

theorem rB103 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,4} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,1,2} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,1,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rB104 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,3} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,4} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,1,2} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev0 h.l0).2.2.2.2.2.2]

theorem rB105 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (-3 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [h.sum.ge,
    (lev0 h.l0).2.2.2.2.2.2]

theorem rB106 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,3} : Finset (Fin 5)) + (1 : ℝ) * v ({1,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).1,
    (H.two ({0,3} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,1,2} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rB107 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,4} : Finset (Fin 5)) + (-3 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  rcases exc0 h.x0 with ⟨g0_1, g0_2, g0_3, g0_4, g0_5⟩ | ⟨g0_0, g0_2, g0_3, g0_4, g0_5⟩ | ⟨g0_0, g0_1, g0_3, g0_4, g0_5⟩ | ⟨g0_0, g0_1, g0_2, g0_4, g0_5⟩ | ⟨g0_0, g0_1, g0_2, g0_3, g0_5⟩ | ⟨g0_0, g0_1, g0_2, g0_3, g0_4⟩
  ·
    linarith only [h.sum.ge,
      (lev0 g0_2).2.2.2.2.2.2]
  ·
    linarith only [h.sum.ge,
      (lev0 g0_0).2.2.2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev0 g0_0).2.2.2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev0 g0_0).2.2.2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev0 g0_0).2.2.2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev0 g0_0).2.2.2.2.1]

theorem rB108 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({1,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({1,3} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,4} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,1,2} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev1 h.l1).2.2.2.2.2.2]

theorem rB109 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,4} : Finset (Fin 5)) + (1 : ℝ) * v ({1,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).1,
    (H.two ({0,4} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,3} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,1,2} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rB110 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({1,3} : Finset (Fin 5)) + (1 : ℝ) * v ({1,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-3 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [h.sum.ge,
    (lev1 h.l1).2.2.2.2.2.2]

theorem rB111 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({1,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,4} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-3 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  rcases exc1 h.x1 with ⟨g1_1, g1_2, g1_3, g1_4, g1_5⟩ | ⟨g1_0, g1_2, g1_3, g1_4, g1_5⟩ | ⟨g1_0, g1_1, g1_3, g1_4, g1_5⟩ | ⟨g1_0, g1_1, g1_2, g1_4, g1_5⟩ | ⟨g1_0, g1_1, g1_2, g1_3, g1_5⟩ | ⟨g1_0, g1_1, g1_2, g1_3, g1_4⟩
  ·
    linarith only [h.sum.ge,
      (lev1 g1_2).2.2.2.2.2.2]
  ·
    linarith only [h.sum.ge,
      (lev1 g1_0).2.2.2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev1 g1_0).2.2.2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev1 g1_0).2.2.2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev1 g1_0).2.2.2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev1 g1_0).2.2.2.2.1]

theorem rB112 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,3} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,1,2} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,1,3} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rB113 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,3} : Finset (Fin 5)) + (-3 : ℝ) * y 0 + (-2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  rcases exc0 h.x0 with ⟨g0_1, g0_2, g0_3, g0_4, g0_5⟩ | ⟨g0_0, g0_2, g0_3, g0_4, g0_5⟩ | ⟨g0_0, g0_1, g0_3, g0_4, g0_5⟩ | ⟨g0_0, g0_1, g0_2, g0_4, g0_5⟩ | ⟨g0_0, g0_1, g0_2, g0_3, g0_5⟩ | ⟨g0_0, g0_1, g0_2, g0_3, g0_4⟩
  ·
    linarith only [h.sum.ge,
      (lev0 g0_1).2.2.2.2.2.2]
  ·
    linarith only [h.sum.ge,
      (lev0 g0_0).2.2.2.2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev0 g0_0).2.2.2.2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev0 g0_0).2.2.2.2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev0 g0_0).2.2.2.2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev0 g0_0).2.2.2.2.2.1]

theorem rB114 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({1,4} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,3} : Finset (Fin 5)) + (-2 : ℝ) * y 0 + (-3 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  rcases exc1 h.x1 with ⟨g1_1, g1_2, g1_3, g1_4, g1_5⟩ | ⟨g1_0, g1_2, g1_3, g1_4, g1_5⟩ | ⟨g1_0, g1_1, g1_3, g1_4, g1_5⟩ | ⟨g1_0, g1_1, g1_2, g1_4, g1_5⟩ | ⟨g1_0, g1_1, g1_2, g1_3, g1_5⟩ | ⟨g1_0, g1_1, g1_2, g1_3, g1_4⟩
  ·
    linarith only [h.sum.ge,
      (lev1 g1_1).2.2.2.2.2.2]
  ·
    linarith only [h.sum.ge,
      (lev1 g1_0).2.2.2.2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev1 g1_0).2.2.2.2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev1 g1_0).2.2.2.2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev1 g1_0).2.2.2.2.2.1]
  ·
    linarith only [h.sum.ge,
      (lev1 g1_0).2.2.2.2.2.1]

theorem rB115 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,2} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,3} : Finset (Fin 5)) + (1 : ℝ) * v ({0,1,4} : Finset (Fin 5)) + (-3 : ℝ) * y 0 + (-3 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [h.sum.ge,
    (pn01 ▸ h.P)]

theorem rB116 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({3,4} : Finset (Fin 5)) + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({2,3} : Finset (Fin 5)) (by decide)).2,
    (H.two ({2,4} : Finset (Fin 5)) (by decide)).2,
    (H.two ({3,4} : Finset (Fin 5)) (by decide)).2]

theorem rB117 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,3,4} : Finset (Fin 5)) + (-1/2 : ℝ) * y 0 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,2} : Finset (Fin 5)) (by decide)).1,
    (H.two ({2,3} : Finset (Fin 5)) (by decide)).2,
    (H.two ({2,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,3,4} : Finset (Fin 5)) (by decide)).2,
    (lev0 h.l0).2.1]

theorem rB118 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,3,4} : Finset (Fin 5)) + (-1/2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,2} : Finset (Fin 5)) (by decide)).1,
    (H.two ({2,3} : Finset (Fin 5)) (by decide)).2,
    (H.two ({2,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({1,3,4} : Finset (Fin 5)) (by decide)).2,
    (lev1 h.l1).2.1]

theorem rB119 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,3,4} : Finset (Fin 5)) + (-1/2 : ℝ) * y 0 + (-1/2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({2,3} : Finset (Fin 5)) (by decide)).2,
    (H.two ({2,4} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,3,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rB120 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({3,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,2,4} : Finset (Fin 5)) + (-1/2 : ℝ) * y 0 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,3} : Finset (Fin 5)) (by decide)).1,
    (H.two ({2,3} : Finset (Fin 5)) (by decide)).2,
    (H.two ({3,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,2,4} : Finset (Fin 5)) (by decide)).2,
    (lev0 h.l0).2.2.1]

theorem rB121 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,3,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,2} : Finset (Fin 5)) (by decide)).1,
    (H.two ({2,3} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,2,4} : Finset (Fin 5)) (by decide)).2,
    (lev0 h.l0).2.1]

theorem rB122 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,3,4} : Finset (Fin 5)) + (-1/2 : ℝ) * y 0 + (-1/2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({2,3} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,2,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({1,3,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rB123 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,3,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1/2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,3} : Finset (Fin 5)) (by decide)).1,
    (H.two ({2,3} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,2,4} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,3,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev0 h.l0).2.2.1]

theorem rB124 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({3,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,2,4} : Finset (Fin 5)) + (-1/2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,3} : Finset (Fin 5)) (by decide)).1,
    (H.two ({2,3} : Finset (Fin 5)) (by decide)).2,
    (H.two ({3,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({1,2,4} : Finset (Fin 5)) (by decide)).2,
    (lev1 h.l1).2.2.1]

theorem rB125 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,3,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,2,4} : Finset (Fin 5)) + (-1/2 : ℝ) * y 0 + (-1/2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({2,3} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,3,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({1,2,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rB126 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,3,4} : Finset (Fin 5)) + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,2} : Finset (Fin 5)) (by decide)).1,
    (H.two ({2,3} : Finset (Fin 5)) (by decide)).2,
    (H.three ({1,2,4} : Finset (Fin 5)) (by decide)).2,
    (lev1 h.l1).2.1]

theorem rB127 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,3,4} : Finset (Fin 5)) + (-1/2 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,3} : Finset (Fin 5)) (by decide)).1,
    (H.two ({2,3} : Finset (Fin 5)) (by decide)).2,
    (H.three ({1,2,4} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,3,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev1 h.l1).2.2.1]

theorem rB128 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({3,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,2,4} : Finset (Fin 5)) + (-1/2 : ℝ) * y 0 + (-1/2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({2,3} : Finset (Fin 5)) (by decide)).2,
    (H.two ({3,4} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,2,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rB129 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,3,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,2,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1/2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,2} : Finset (Fin 5)) (by decide)).1,
    (H.two ({2,3} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,3,4} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,2,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev0 h.l0).2.1]

theorem rB130 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,3,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,2,4} : Finset (Fin 5)) + (-1/2 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,2} : Finset (Fin 5)) (by decide)).1,
    (H.two ({2,3} : Finset (Fin 5)) (by decide)).2,
    (H.three ({1,3,4} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,2,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev1 h.l1).2.1]

theorem rB131 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,3,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({2,3} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,2,4} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,3,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rB132 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({3,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,2,3} : Finset (Fin 5)) + (-1/2 : ℝ) * y 0 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,4} : Finset (Fin 5)) (by decide)).1,
    (H.two ({2,4} : Finset (Fin 5)) (by decide)).2,
    (H.two ({3,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,2,3} : Finset (Fin 5)) (by decide)).2,
    (lev0 h.l0).2.2.2.1]

theorem rB133 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,3,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,2} : Finset (Fin 5)) (by decide)).1,
    (H.two ({2,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,2,3} : Finset (Fin 5)) (by decide)).2,
    (lev0 h.l0).2.1]

theorem rB134 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,3,4} : Finset (Fin 5)) + (-1/2 : ℝ) * y 0 + (-1/2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({2,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,2,3} : Finset (Fin 5)) (by decide)).2,
    (H.three ({1,3,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rB135 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,3,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1/2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,4} : Finset (Fin 5)) (by decide)).1,
    (H.two ({2,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,2,3} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,3,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev0 h.l0).2.2.2.1]

theorem rB136 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({3,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,2,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,3} : Finset (Fin 5)) (by decide)).1,
    (H.two ({3,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,2,3} : Finset (Fin 5)) (by decide)).2,
    (lev0 h.l0).2.2.1]

theorem rB137 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,3,4} : Finset (Fin 5)) + (-3/2 : ℝ) * y 0 + (-1 : ℝ) ≤ 0 := by
  rcases exc0 h.x0 with ⟨g0_1, g0_2, g0_3, g0_4, g0_5⟩ | ⟨g0_0, g0_2, g0_3, g0_4, g0_5⟩ | ⟨g0_0, g0_1, g0_3, g0_4, g0_5⟩ | ⟨g0_0, g0_1, g0_2, g0_4, g0_5⟩ | ⟨g0_0, g0_1, g0_2, g0_3, g0_5⟩ | ⟨g0_0, g0_1, g0_2, g0_3, g0_4⟩
  ·
    linarith only [(lev0 g0_3).1,
      (lev0 g0_4).1,
      (lev0 g0_5).1]
  ·
    linarith only [(lev0 g0_3).1,
      (lev0 g0_4).1,
      (lev0 g0_5).1]
  ·
    linarith only [(lev0 g0_3).1,
      (lev0 g0_4).1,
      (lev0 g0_5).1]
  ·
    linarith only [(lev0 h.l0).2.2.2.1,
      (lev0 g0_4).1,
      (lev0 g0_4).2.2.2.1,
      (lev0 g0_5).1]
  ·
    linarith only [(lev0 h.l0).2.2.1,
      (lev0 g0_3).1,
      (lev0 g0_3).2.2.1,
      (lev0 g0_5).1]
  ·
    linarith only [(lev0 h.l0).2.1,
      (lev0 g0_3).1,
      (lev0 g0_3).2.1,
      (lev0 g0_4).1]

theorem rB138 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,3,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1/2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,3} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,2,3} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,2,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({1,3,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev0 h.l0).2.2.1]

theorem rB139 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,3,4} : Finset (Fin 5)) + (-3/2 : ℝ) * y 0 + (-1/2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,3} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,2,3} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,3,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev0 h.l0).2.2.1]

theorem rB140 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({3,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,2,4} : Finset (Fin 5)) + (-1/2 : ℝ) * y 0 + (-1/2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({3,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,2,3} : Finset (Fin 5)) (by decide)).2,
    (H.three ({1,2,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rB141 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,3,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,2,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1/2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,2} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,2,3} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,3,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({1,2,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev0 h.l0).2.1]

theorem rB142 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,3,4} : Finset (Fin 5)) + (-1/2 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,2} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,2,3} : Finset (Fin 5)) (by decide)).2,
    (H.three ({1,2,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({1,3,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev1 h.l1).2.1]

theorem rB143 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,3,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.three ({0,2,3} : Finset (Fin 5)) (by decide)).2,
    (H.three ({1,2,4} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,3,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rB144 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({3,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,2,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1/2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,4} : Finset (Fin 5)) (by decide)).1,
    (H.two ({3,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,2,3} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,2,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev0 h.l0).2.2.2.1]

theorem rB145 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,3,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,2,4} : Finset (Fin 5)) + (-3/2 : ℝ) * y 0 + (-1/2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,2} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,2,3} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,2,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev0 h.l0).2.1]

theorem rB146 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,3,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,2,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.three ({0,2,3} : Finset (Fin 5)) (by decide)).2,
    (H.three ({1,3,4} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,2,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rB147 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,3,4} : Finset (Fin 5)) + (-3/2 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).1,
    (H.two ({0,4} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,2,3} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,2,4} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,3,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev0 h.l0).2.2.2.1]

theorem rB148 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({3,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,2,3} : Finset (Fin 5)) + (-1/2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,4} : Finset (Fin 5)) (by decide)).1,
    (H.two ({2,4} : Finset (Fin 5)) (by decide)).2,
    (H.two ({3,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({1,2,3} : Finset (Fin 5)) (by decide)).2,
    (lev1 h.l1).2.2.2.1]

theorem rB149 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,3,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,2,3} : Finset (Fin 5)) + (-1/2 : ℝ) * y 0 + (-1/2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({2,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,3,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({1,2,3} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rB150 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,3,4} : Finset (Fin 5)) + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,2} : Finset (Fin 5)) (by decide)).1,
    (H.two ({2,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({1,2,3} : Finset (Fin 5)) (by decide)).2,
    (lev1 h.l1).2.1]

theorem rB151 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,3,4} : Finset (Fin 5)) + (-1/2 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,4} : Finset (Fin 5)) (by decide)).1,
    (H.two ({2,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({1,2,3} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,3,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev1 h.l1).2.2.2.1]

theorem rB152 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({3,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,2,3} : Finset (Fin 5)) + (-1/2 : ℝ) * y 0 + (-1/2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({3,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,2,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({1,2,3} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rB153 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,3,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,2,3} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1/2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,2} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,2,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,3,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({1,2,3} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev0 h.l0).2.1]

theorem rB154 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,3,4} : Finset (Fin 5)) + (-1/2 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,2} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,2,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({1,2,3} : Finset (Fin 5)) (by decide)).2,
    (H.three ({1,3,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev1 h.l1).2.1]

theorem rB155 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,3,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.three ({0,2,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({1,2,3} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,3,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rB156 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({3,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,2,4} : Finset (Fin 5)) + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,3} : Finset (Fin 5)) (by decide)).1,
    (H.two ({3,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({1,2,3} : Finset (Fin 5)) (by decide)).2,
    (lev1 h.l1).2.2.1]

theorem rB157 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,3,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,2,4} : Finset (Fin 5)) + (-1/2 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,3} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,3,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({1,2,3} : Finset (Fin 5)) (by decide)).2,
    (H.three ({1,2,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev1 h.l1).2.2.1]

theorem rB158 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,3,4} : Finset (Fin 5)) + (-3/2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  rcases exc1 h.x1 with ⟨g1_1, g1_2, g1_3, g1_4, g1_5⟩ | ⟨g1_0, g1_2, g1_3, g1_4, g1_5⟩ | ⟨g1_0, g1_1, g1_3, g1_4, g1_5⟩ | ⟨g1_0, g1_1, g1_2, g1_4, g1_5⟩ | ⟨g1_0, g1_1, g1_2, g1_3, g1_5⟩ | ⟨g1_0, g1_1, g1_2, g1_3, g1_4⟩
  ·
    linarith only [(lev1 g1_3).1,
      (lev1 g1_4).1,
      (lev1 g1_5).1]
  ·
    linarith only [(lev1 g1_3).1,
      (lev1 g1_4).1,
      (lev1 g1_5).1]
  ·
    linarith only [(lev1 g1_3).1,
      (lev1 g1_4).1,
      (lev1 g1_5).1]
  ·
    linarith only [(lev1 h.l1).2.2.2.1,
      (lev1 g1_4).1,
      (lev1 g1_4).2.2.2.1,
      (lev1 g1_5).1]
  ·
    linarith only [(lev1 h.l1).2.2.1,
      (lev1 g1_3).1,
      (lev1 g1_3).2.2.1,
      (lev1 g1_5).1]
  ·
    linarith only [(lev1 h.l1).2.1,
      (lev1 g1_3).1,
      (lev1 g1_3).2.1,
      (lev1 g1_4).1]

theorem rB159 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,3,4} : Finset (Fin 5)) + (-1/2 : ℝ) * y 0 + (-3/2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({1,3} : Finset (Fin 5)) (by decide)).1,
    (H.three ({1,2,3} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,3,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev1 h.l1).2.2.1]

theorem rB160 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({3,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,2,4} : Finset (Fin 5)) + (-1/2 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,4} : Finset (Fin 5)) (by decide)).1,
    (H.two ({3,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({1,2,3} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,2,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev1 h.l1).2.2.2.1]

theorem rB161 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,3,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,2,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.three ({0,3,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({1,2,3} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,2,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rB162 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,3,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,2,4} : Finset (Fin 5)) + (-1/2 : ℝ) * y 0 + (-3/2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({1,2} : Finset (Fin 5)) (by decide)).1,
    (H.three ({1,2,3} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,2,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev1 h.l1).2.1]

theorem rB163 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,3,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-3/2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).1,
    (H.two ({1,4} : Finset (Fin 5)) (by decide)).1,
    (H.three ({1,2,3} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,2,4} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,3,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev1 h.l1).2.2.2.1]

theorem rB164 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({3,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,2,3} : Finset (Fin 5)) + (-1/2 : ℝ) * y 0 + (-1/2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({2,4} : Finset (Fin 5)) (by decide)).2,
    (H.two ({3,4} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,2,3} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rB165 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,3,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,2,3} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1/2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,2} : Finset (Fin 5)) (by decide)).1,
    (H.two ({2,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,3,4} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,2,3} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev0 h.l0).2.1]

theorem rB166 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,3,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,2,3} : Finset (Fin 5)) + (-1/2 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,2} : Finset (Fin 5)) (by decide)).1,
    (H.two ({2,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({1,3,4} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,2,3} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev1 h.l1).2.1]

theorem rB167 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,3,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({2,4} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,2,3} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,3,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rB168 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({3,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,2,3} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1/2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({0,3} : Finset (Fin 5)) (by decide)).1,
    (H.two ({3,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({0,2,4} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,2,3} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev0 h.l0).2.2.1]

theorem rB169 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,3,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,2,3} : Finset (Fin 5)) + (-3/2 : ℝ) * y 0 + (-1/2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,2} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,2,4} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,2,3} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev0 h.l0).2.1]

theorem rB170 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,3,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,2,3} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.three ({0,2,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({1,3,4} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,2,3} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rB171 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,3,4} : Finset (Fin 5)) + (-3/2 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).1,
    (H.two ({0,3} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,2,4} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,2,3} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,3,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev0 h.l0).2.2.1]

theorem rB172 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({3,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,2,3} : Finset (Fin 5)) + (-1/2 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).2,
    (H.two ({1,3} : Finset (Fin 5)) (by decide)).1,
    (H.two ({3,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({1,2,4} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,2,3} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev1 h.l1).2.2.1]

theorem rB173 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,3,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,2,3} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.three ({0,3,4} : Finset (Fin 5)) (by decide)).2,
    (H.three ({1,2,4} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,2,3} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rB174 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,3,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,2,3} : Finset (Fin 5)) + (-1/2 : ℝ) * y 0 + (-3/2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({1,2} : Finset (Fin 5)) (by decide)).1,
    (H.three ({1,2,4} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,2,3} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev1 h.l1).2.1]

theorem rB175 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,3,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-3/2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).1,
    (H.two ({1,3} : Finset (Fin 5)) (by decide)).1,
    (H.three ({1,2,4} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,2,3} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,3,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev1 h.l1).2.2.1]

theorem rB176 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({3,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,2,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({3,4} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,2,3} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,2,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem rB177 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,3,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,2,4} : Finset (Fin 5)) + (-3/2 : ℝ) * y 0 + (-1 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).1,
    (H.two ({0,2} : Finset (Fin 5)) (by decide)).1,
    (H.three ({0,3,4} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,2,3} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,2,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev0 h.l0).2.1]

theorem rB178 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({1,3,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,2,4} : Finset (Fin 5)) + (-1 : ℝ) * y 0 + (-3/2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).1,
    (H.two ({1,2} : Finset (Fin 5)) (by decide)).1,
    (H.three ({1,3,4} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,2,3} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,2,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge,
    (lev1 h.l1).2.1]

theorem rB179 (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    (1 : ℝ) * v ({0,1} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,2,3} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,2,4} : Finset (Fin 5)) + (1/2 : ℝ) * v ({0,1,3,4} : Finset (Fin 5)) + (-3/2 : ℝ) * y 0 + (-3/2 : ℝ) * y 1 + (-1 : ℝ) ≤ 0 := by
  linarith only [(H.two ({0,1} : Finset (Fin 5)) (by decide)).1,
    (H.four ({0,1,2,3} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,2,4} : Finset (Fin 5)) (by decide)).2,
    (H.four ({0,1,3,4} : Finset (Fin 5)) (by decide)).2,
    h.sum.ge]

theorem lemmaB_core (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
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
    · linarith only [rB0 H y h]
    · linarith only [rB1 H y h]
    · linarith only [rB2 H y h]
    · linarith only [rB3 H y h]
  have c2 : n2 + n34 ≤ 1 - v {0,1} := by
    rcases m2 with h0 | h0 | h0 | h0 <;> rw [h0]
    all_goals rcases m34 with h1 | h1 | h1 | h1 <;> rw [h1]
    · linarith only [rB4 H y h]
    · linarith only [rB5 H y h]
    · linarith only [rB6 H y h]
    · linarith only [rB7 H y h]
    · linarith only [rB8 H y h]
    · linarith only [rB9 H y h]
    · linarith only [rB10 H y h]
    · linarith only [rB11 H y h]
    · linarith only [rB12 H y h]
    · linarith only [rB13 H y h]
    · linarith only [rB14 H y h]
    · linarith only [rB15 H y h]
    · linarith only [rB16 H y h]
    · linarith only [rB17 H y h]
    · linarith only [rB18 H y h]
    · linarith only [rB19 H y h]
  have c3 : n3 + n24 ≤ 1 - v {0,1} := by
    rcases m3 with h0 | h0 | h0 | h0 <;> rw [h0]
    all_goals rcases m24 with h1 | h1 | h1 | h1 <;> rw [h1]
    · linarith only [rB20 H y h]
    · linarith only [rB21 H y h]
    · linarith only [rB22 H y h]
    · linarith only [rB23 H y h]
    · linarith only [rB24 H y h]
    · linarith only [rB25 H y h]
    · linarith only [rB26 H y h]
    · linarith only [rB27 H y h]
    · linarith only [rB28 H y h]
    · linarith only [rB29 H y h]
    · linarith only [rB30 H y h]
    · linarith only [rB31 H y h]
    · linarith only [rB32 H y h]
    · linarith only [rB33 H y h]
    · linarith only [rB34 H y h]
    · linarith only [rB35 H y h]
  have c4 : n4 + n23 ≤ 1 - v {0,1} := by
    rcases m4 with h0 | h0 | h0 | h0 <;> rw [h0]
    all_goals rcases m23 with h1 | h1 | h1 | h1 <;> rw [h1]
    · linarith only [rB36 H y h]
    · linarith only [rB37 H y h]
    · linarith only [rB38 H y h]
    · linarith only [rB39 H y h]
    · linarith only [rB40 H y h]
    · linarith only [rB41 H y h]
    · linarith only [rB42 H y h]
    · linarith only [rB43 H y h]
    · linarith only [rB44 H y h]
    · linarith only [rB45 H y h]
    · linarith only [rB46 H y h]
    · linarith only [rB47 H y h]
    · linarith only [rB48 H y h]
    · linarith only [rB49 H y h]
    · linarith only [rB50 H y h]
    · linarith only [rB51 H y h]
  have c5 : n2 + n3 + n4 ≤ 1 - v {0,1} := by
    rcases m2 with h0 | h0 | h0 | h0 <;> rw [h0]
    all_goals rcases m3 with h1 | h1 | h1 | h1 <;> rw [h1]
    all_goals rcases m4 with h2 | h2 | h2 | h2 <;> rw [h2]
    · linarith only [rB52 H y h]
    · linarith only [rB53 H y h]
    · linarith only [rB54 H y h]
    · linarith only [rB55 H y h]
    · linarith only [rB56 H y h]
    · linarith only [rB57 H y h]
    · linarith only [rB58 H y h]
    · linarith only [rB59 H y h]
    · linarith only [rB60 H y h]
    · linarith only [rB61 H y h]
    · linarith only [rB62 H y h]
    · linarith only [rB63 H y h]
    · linarith only [rB64 H y h]
    · linarith only [rB65 H y h]
    · linarith only [rB66 H y h]
    · linarith only [rB67 H y h]
    · linarith only [rB68 H y h]
    · linarith only [rB69 H y h]
    · linarith only [rB70 H y h]
    · linarith only [rB71 H y h]
    · linarith only [rB72 H y h]
    · linarith only [rB73 H y h]
    · linarith only [rB74 H y h]
    · linarith only [rB75 H y h]
    · linarith only [rB76 H y h]
    · linarith only [rB77 H y h]
    · linarith only [rB78 H y h]
    · linarith only [rB79 H y h]
    · linarith only [rB80 H y h]
    · linarith only [rB81 H y h]
    · linarith only [rB82 H y h]
    · linarith only [rB83 H y h]
    · linarith only [rB84 H y h]
    · linarith only [rB85 H y h]
    · linarith only [rB86 H y h]
    · linarith only [rB87 H y h]
    · linarith only [rB88 H y h]
    · linarith only [rB89 H y h]
    · linarith only [rB90 H y h]
    · linarith only [rB91 H y h]
    · linarith only [rB92 H y h]
    · linarith only [rB93 H y h]
    · linarith only [rB94 H y h]
    · linarith only [rB95 H y h]
    · linarith only [rB96 H y h]
    · linarith only [rB97 H y h]
    · linarith only [rB98 H y h]
    · linarith only [rB99 H y h]
    · linarith only [rB100 H y h]
    · linarith only [rB101 H y h]
    · linarith only [rB102 H y h]
    · linarith only [rB103 H y h]
    · linarith only [rB104 H y h]
    · linarith only [rB105 H y h]
    · linarith only [rB106 H y h]
    · linarith only [rB107 H y h]
    · linarith only [rB108 H y h]
    · linarith only [rB109 H y h]
    · linarith only [rB110 H y h]
    · linarith only [rB111 H y h]
    · linarith only [rB112 H y h]
    · linarith only [rB113 H y h]
    · linarith only [rB114 H y h]
    · linarith only [rB115 H y h]
  have c6 : n23 + n24 + n34 ≤ 2 * (1 - v {0,1}) := by
    rcases m23 with h0 | h0 | h0 | h0 <;> rw [h0]
    all_goals rcases m24 with h1 | h1 | h1 | h1 <;> rw [h1]
    all_goals rcases m34 with h2 | h2 | h2 | h2 <;> rw [h2]
    · linarith only [rB116 H y h]
    · linarith only [rB117 H y h]
    · linarith only [rB118 H y h]
    · linarith only [rB119 H y h]
    · linarith only [rB120 H y h]
    · linarith only [rB121 H y h]
    · linarith only [rB122 H y h]
    · linarith only [rB123 H y h]
    · linarith only [rB124 H y h]
    · linarith only [rB125 H y h]
    · linarith only [rB126 H y h]
    · linarith only [rB127 H y h]
    · linarith only [rB128 H y h]
    · linarith only [rB129 H y h]
    · linarith only [rB130 H y h]
    · linarith only [rB131 H y h]
    · linarith only [rB132 H y h]
    · linarith only [rB133 H y h]
    · linarith only [rB134 H y h]
    · linarith only [rB135 H y h]
    · linarith only [rB136 H y h]
    · linarith only [rB137 H y h]
    · linarith only [rB138 H y h]
    · linarith only [rB139 H y h]
    · linarith only [rB140 H y h]
    · linarith only [rB141 H y h]
    · linarith only [rB142 H y h]
    · linarith only [rB143 H y h]
    · linarith only [rB144 H y h]
    · linarith only [rB145 H y h]
    · linarith only [rB146 H y h]
    · linarith only [rB147 H y h]
    · linarith only [rB148 H y h]
    · linarith only [rB149 H y h]
    · linarith only [rB150 H y h]
    · linarith only [rB151 H y h]
    · linarith only [rB152 H y h]
    · linarith only [rB153 H y h]
    · linarith only [rB154 H y h]
    · linarith only [rB155 H y h]
    · linarith only [rB156 H y h]
    · linarith only [rB157 H y h]
    · linarith only [rB158 H y h]
    · linarith only [rB159 H y h]
    · linarith only [rB160 H y h]
    · linarith only [rB161 H y h]
    · linarith only [rB162 H y h]
    · linarith only [rB163 H y h]
    · linarith only [rB164 H y h]
    · linarith only [rB165 H y h]
    · linarith only [rB166 H y h]
    · linarith only [rB167 H y h]
    · linarith only [rB168 H y h]
    · linarith only [rB169 H y h]
    · linarith only [rB170 H y h]
    · linarith only [rB171 H y h]
    · linarith only [rB172 H y h]
    · linarith only [rB173 H y h]
    · linarith only [rB174 H y h]
    · linarith only [rB175 H y h]
    · linarith only [rB176 H y h]
    · linarith only [rB177 H y h]
    · linarith only [rB178 H y h]
    · linarith only [rB179 H y h]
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

theorem lemmaA_free (H : Game v) (y : Fin 5 → ℝ) (h : HA v y) :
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
    · linarith only [rA0 H y h]
    · linarith only [rA1 H y h]
    · linarith only [rA2 H y h]
    · linarith only [rA3 H y h]
    · linarith only [rA4 H y h]
    · linarith only [rA5 H y h]
    · linarith only [rA6 H y h]
    · linarith only [rA7 H y h]
    · linarith only [rA8 H y h]
    · linarith only [rA9 H y h]
    · linarith only [rA10 H y h]
    · linarith only [rA11 H y h]
    · linarith only [rA12 H y h]
    · linarith only [rA13 H y h]
    · linarith only [rA14 H y h]
    · linarith only [rA15 H y h]
    · linarith only [rA16 H y h]
    · linarith only [rA17 H y h]
    · linarith only [rA18 H y h]
    · linarith only [rA19 H y h]
    · linarith only [rA20 H y h]
    · linarith only [rA21 H y h]
    · linarith only [rA22 H y h]
    · linarith only [rA23 H y h]
    · linarith only [rA24 H y h]
    · linarith only [rA25 H y h]
    · linarith only [rA26 H y h]
    · linarith only [rA27 H y h]
    · linarith only [rA28 H y h]
    · linarith only [rA29 H y h]
    · linarith only [rA30 H y h]
    · linarith only [rA31 H y h]
    · linarith only [rA32 H y h]
    · linarith only [rA33 H y h]
    · linarith only [rA34 H y h]
    · linarith only [rA35 H y h]
    · linarith only [rA36 H y h]
    · linarith only [rA37 H y h]
    · linarith only [rA38 H y h]
    · linarith only [rA39 H y h]
    · linarith only [rA40 H y h]
    · linarith only [rA41 H y h]
    · linarith only [rA42 H y h]
    · linarith only [rA43 H y h]
    · linarith only [rA44 H y h]
    · linarith only [rA45 H y h]
    · linarith only [rA46 H y h]
    · linarith only [rA47 H y h]
    · linarith only [rA48 H y h]
    · linarith only [rA49 H y h]
    · linarith only [rA50 H y h]
    · linarith only [rA51 H y h]
    · linarith only [rA52 H y h]
    · linarith only [rA53 H y h]
    · linarith only [rA54 H y h]
    · linarith only [rA55 H y h]
    · linarith only [rA56 H y h]
    · linarith only [rA57 H y h]
    · linarith only [rA58 H y h]
    · linarith only [rA59 H y h]
    · linarith only [rA60 H y h]
    · linarith only [rA61 H y h]
    · linarith only [rA62 H y h]
    · linarith only [rA63 H y h]
  obtain ⟨t, h1, h2⟩ := between _ _ (List.cons_ne_nil _ _) hLU
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at h1 h2
  exact ⟨t, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1, h2.2.2.2.2.2.1, h2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2⟩

theorem constA (H : Game v) (y : Fin 5 → ℝ) (h : HA v y) :
    v ({3,4} : Finset (Fin 5)) ≤ (1 - v {0,1,2}) ∧
    v ({0,3,4} : Finset (Fin 5)) ≤ y 0 + (1 - v {0,1,2}) ∧
    v ({1,3,4} : Finset (Fin 5)) ≤ y 1 + (1 - v {0,1,2}) ∧
    v ({2,3,4} : Finset (Fin 5)) ≤ y 2 + (1 - v {0,1,2}) ∧
    v ({0,1,3,4} : Finset (Fin 5)) ≤ y 0 + y 1 + (1 - v {0,1,2}) ∧
    v ({0,2,3,4} : Finset (Fin 5)) ≤ y 0 + y 2 + (1 - v {0,1,2}) ∧
    v ({1,2,3,4} : Finset (Fin 5)) ≤ y 1 + y 2 + (1 - v {0,1,2}) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith only [rA64 H y h]
  · linarith only [rA65 H y h]
  · linarith only [rA66 H y h]
  · linarith only [rA67 H y h]
  · linarith only [rA68 H y h]
  · linarith only [rA69 H y h]
  · linarith only [rA70 H y h]

/-- A vector is in the core if the coalition rows hold, listed one by one. -/
theorem core_of (H : Game v) (x : Fin 5 → ℝ) (h1 : ∀ i, 0 ≤ x i)
    (h01 : v ({0,1} : Finset (Fin 5)) ≤ x 0 + x 1)
    (h02 : v ({0,2} : Finset (Fin 5)) ≤ x 0 + x 2)
    (h03 : v ({0,3} : Finset (Fin 5)) ≤ x 0 + x 3)
    (h04 : v ({0,4} : Finset (Fin 5)) ≤ x 0 + x 4)
    (h12 : v ({1,2} : Finset (Fin 5)) ≤ x 1 + x 2)
    (h13 : v ({1,3} : Finset (Fin 5)) ≤ x 1 + x 3)
    (h14 : v ({1,4} : Finset (Fin 5)) ≤ x 1 + x 4)
    (h23 : v ({2,3} : Finset (Fin 5)) ≤ x 2 + x 3)
    (h24 : v ({2,4} : Finset (Fin 5)) ≤ x 2 + x 4)
    (h34 : v ({3,4} : Finset (Fin 5)) ≤ x 3 + x 4)
    (h012 : v ({0,1,2} : Finset (Fin 5)) ≤ x 0 + x 1 + x 2)
    (h013 : v ({0,1,3} : Finset (Fin 5)) ≤ x 0 + x 1 + x 3)
    (h014 : v ({0,1,4} : Finset (Fin 5)) ≤ x 0 + x 1 + x 4)
    (h023 : v ({0,2,3} : Finset (Fin 5)) ≤ x 0 + x 2 + x 3)
    (h024 : v ({0,2,4} : Finset (Fin 5)) ≤ x 0 + x 2 + x 4)
    (h034 : v ({0,3,4} : Finset (Fin 5)) ≤ x 0 + x 3 + x 4)
    (h123 : v ({1,2,3} : Finset (Fin 5)) ≤ x 1 + x 2 + x 3)
    (h124 : v ({1,2,4} : Finset (Fin 5)) ≤ x 1 + x 2 + x 4)
    (h134 : v ({1,3,4} : Finset (Fin 5)) ≤ x 1 + x 3 + x 4)
    (h234 : v ({2,3,4} : Finset (Fin 5)) ≤ x 2 + x 3 + x 4)
    (h0123 : v ({0,1,2,3} : Finset (Fin 5)) ≤ x 0 + x 1 + x 2 + x 3)
    (h0124 : v ({0,1,2,4} : Finset (Fin 5)) ≤ x 0 + x 1 + x 2 + x 4)
    (h0134 : v ({0,1,3,4} : Finset (Fin 5)) ≤ x 0 + x 1 + x 3 + x 4)
    (h0234 : v ({0,2,3,4} : Finset (Fin 5)) ≤ x 0 + x 2 + x 3 + x 4)
    (h1234 : v ({1,2,3,4} : Finset (Fin 5)) ≤ x 1 + x 2 + x 3 + x 4)
    (hu : x 0 + x 1 + x 2 + x 3 + x 4 = 1) : x ∈ VNM.core v := by
  have hs : ∑ i, x i = 1 := by rw [Fin.sum_univ_five]; exact hu
  refine ⟨⟨by rw [hs, H.univ], fun i => by rw [H.single]; exact h1 i⟩, fun S => ?_⟩
  rcases sets5 S with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [Finset.sum_empty]; exact H.empty
  · rw [Finset.sum_singleton, H.single]; exact h1 0
  · rw [Finset.sum_singleton, H.single]; exact h1 1
  · rw [Finset.sum_singleton, H.single]; exact h1 2
  · rw [Finset.sum_singleton, H.single]; exact h1 3
  · rw [Finset.sum_singleton, H.single]; exact h1 4
  · rw [Finset.sum_pair (by decide)]; exact h01
  · rw [Finset.sum_pair (by decide)]; exact h02
  · rw [Finset.sum_pair (by decide)]; exact h03
  · rw [Finset.sum_pair (by decide)]; exact h04
  · rw [Finset.sum_pair (by decide)]; exact h12
  · rw [Finset.sum_pair (by decide)]; exact h13
  · rw [Finset.sum_pair (by decide)]; exact h14
  · rw [Finset.sum_pair (by decide)]; exact h23
  · rw [Finset.sum_pair (by decide)]; exact h24
  · rw [Finset.sum_pair (by decide)]; exact h34
  · rw [sum3 x 0 1 2 (by decide)]; exact h012
  · rw [sum3 x 0 1 3 (by decide)]; exact h013
  · rw [sum3 x 0 1 4 (by decide)]; exact h014
  · rw [sum3 x 0 2 3 (by decide)]; exact h023
  · rw [sum3 x 0 2 4 (by decide)]; exact h024
  · rw [sum3 x 0 3 4 (by decide)]; exact h034
  · rw [sum3 x 1 2 3 (by decide)]; exact h123
  · rw [sum3 x 1 2 4 (by decide)]; exact h124
  · rw [sum3 x 1 3 4 (by decide)]; exact h134
  · rw [sum3 x 2 3 4 (by decide)]; exact h234
  · rw [sum4 x 0 1 2 3 (by decide)]; exact h0123
  · rw [sum4 x 0 1 2 4 (by decide)]; exact h0124
  · rw [sum4 x 0 1 3 4 (by decide)]; exact h0134
  · rw [sum4 x 0 2 3 4 (by decide)]; exact h0234
  · rw [sum4 x 1 2 3 4 (by decide)]; exact h1234
  · rw [hs, H.univ]

/-- Lemma A for the triple `{0,1,2}`: `y` extends to a core point. -/
theorem lemmaA (H : Game v) (y : Fin 5 → ℝ) (h : HA v y) :
    ∃ x ∈ VNM.core v, x 0 = y 0 ∧ x 1 = y 1 ∧ x 2 = y 2 := by
  obtain ⟨t, ht⟩ := lemmaA_free H y h
  obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7, u0, u1, u2, u3, u4, u5, u6, u7⟩ := ht
  have c := constA H y h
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

/-- Lemma B for the pair `{0,1}`: `y` extends to a core point. -/
theorem lemmaB (H : Game v) (y : Fin 5 → ℝ) (h : HB v y) :
    ∃ x ∈ VNM.core v, x 0 = y 0 ∧ x 1 = y 1 := by
  obtain ⟨x2, x3, x4, e2_n, e2_0, e2_1, e2_01, e3_n, e3_0, e3_1, e3_01, e4_n, e4_0, e4_1, e4_01, e23_n, e23_0, e23_1, e23_01, e24_n, e24_0, e24_1, e24_01, e34_n, e34_0, e34_1, e34_01, e234_n, e234_0, e234_1, e234_01, hs⟩ := lemmaB_core H y h
  have n0 := lev_pos H h.l0
  have n1 := lev_pos H h.l1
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

/-- Lemma C for the four players `{0,1,2,3}`: the explicit point is in the core. -/
theorem lemmaC4 (H : Game v) (z : Fin 5 → ℝ) (D : ℝ)
    (hD : z 0 + z 1 + z 2 + z 3 + D = v {0,1,2,3}) (hD0 : 0 < D)
    (hz : ∀ i : Fin 5, i ≠ 4 → 0 ≤ z i)
    (hp : ∀ p q : Fin 5, p ≠ 4 → q ≠ 4 → p ≠ q → v {p, q} ≤ z p + z q)
    (ht : ∀ a b c : Fin 5, a ≠ 4 → b ≠ 4 → c ≠ 4 → [a, b, c].Nodup → v {a, b, c} ≤ z a + z b + z c)
    (harm : ∀ i : Fin 5, i ≠ 4 → v {i, 4} - (1 - v {0,1,2,3}) ≤ z i) :
    ![z 0 + D/4, z 1 + D/4, z 2 + D/4, z 3 + D/4, 1 - v {0,1,2,3}] ∈ VNM.core v := by
  have n0 := hz 0 (by decide)
  have a0 := harm 0 (by decide)
  have n1 := hz 1 (by decide)
  have a1 := harm 1 (by decide)
  have n2 := hz 2 (by decide)
  have a2 := harm 2 (by decide)
  have n3 := hz 3 (by decide)
  have a3 := harm 3 (by decide)
  have p01 := hp 0 1 (by decide) (by decide) (by decide)
  have p02 := hp 0 2 (by decide) (by decide) (by decide)
  have p03 := hp 0 3 (by decide) (by decide) (by decide)
  have p12 := hp 1 2 (by decide) (by decide) (by decide)
  have p13 := hp 1 3 (by decide) (by decide) (by decide)
  have p23 := hp 2 3 (by decide) (by decide) (by decide)
  have t012 := ht 0 1 2 (by decide) (by decide) (by decide) (by decide)
  have t013 := ht 0 1 3 (by decide) (by decide) (by decide) (by decide)
  have t023 := ht 0 2 3 (by decide) (by decide) (by decide) (by decide)
  have t123 := ht 1 2 3 (by decide) (by decide) (by decide) (by decide)
  have m4 := H.four {0,1,2,3} (by decide)
  have su := H.univ
  refine core_of H _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i
    fin_cases i
    · show 0 ≤ z 0 + D/4
      linarith only [n0, hD0]
    · show 0 ≤ z 1 + D/4
      linarith only [n1, hD0]
    · show 0 ≤ z 2 + D/4
      linarith only [n2, hD0]
    · show 0 ≤ z 3 + D/4
      linarith only [n3, hD0]
    · show 0 ≤ 1 - v {0,1,2,3}
      linarith only [m4.2]
  · show v ({0,1} : Finset (Fin 5)) ≤ (z 0 + D/4) + (z 1 + D/4)
    linarith only [p01, hD0]
  · show v ({0,2} : Finset (Fin 5)) ≤ (z 0 + D/4) + (z 2 + D/4)
    linarith only [p02, hD0]
  · show v ({0,3} : Finset (Fin 5)) ≤ (z 0 + D/4) + (z 3 + D/4)
    linarith only [p03, hD0]
  · show v ({0,4} : Finset (Fin 5)) ≤ (z 0 + D/4) + (1 - v {0,1,2,3})
    linarith only [a0, hD0]
  · show v ({1,2} : Finset (Fin 5)) ≤ (z 1 + D/4) + (z 2 + D/4)
    linarith only [p12, hD0]
  · show v ({1,3} : Finset (Fin 5)) ≤ (z 1 + D/4) + (z 3 + D/4)
    linarith only [p13, hD0]
  · show v ({1,4} : Finset (Fin 5)) ≤ (z 1 + D/4) + (1 - v {0,1,2,3})
    linarith only [a1, hD0]
  · show v ({2,3} : Finset (Fin 5)) ≤ (z 2 + D/4) + (z 3 + D/4)
    linarith only [p23, hD0]
  · show v ({2,4} : Finset (Fin 5)) ≤ (z 2 + D/4) + (1 - v {0,1,2,3})
    linarith only [a2, hD0]
  · show v ({3,4} : Finset (Fin 5)) ≤ (z 3 + D/4) + (1 - v {0,1,2,3})
    linarith only [a3, hD0]
  · show v ({0,1,2} : Finset (Fin 5)) ≤ (z 0 + D/4) + (z 1 + D/4) + (z 2 + D/4)
    linarith only [t012, hD0]
  · show v ({0,1,3} : Finset (Fin 5)) ≤ (z 0 + D/4) + (z 1 + D/4) + (z 3 + D/4)
    linarith only [t013, hD0]
  · show v ({0,1,4} : Finset (Fin 5)) ≤ (z 0 + D/4) + (z 1 + D/4) + (1 - v {0,1,2,3})
    have q1 := (H.three ({0,1,4} : Finset (Fin 5)) (by decide)).2
    have q2 := (H.two ({0,1} : Finset (Fin 5)) (by decide)).1
    linarith only [q1, q2, p01, m4.2, hD0]
  · show v ({0,2,3} : Finset (Fin 5)) ≤ (z 0 + D/4) + (z 2 + D/4) + (z 3 + D/4)
    linarith only [t023, hD0]
  · show v ({0,2,4} : Finset (Fin 5)) ≤ (z 0 + D/4) + (z 2 + D/4) + (1 - v {0,1,2,3})
    have q1 := (H.three ({0,2,4} : Finset (Fin 5)) (by decide)).2
    have q2 := (H.two ({0,2} : Finset (Fin 5)) (by decide)).1
    linarith only [q1, q2, p02, m4.2, hD0]
  · show v ({0,3,4} : Finset (Fin 5)) ≤ (z 0 + D/4) + (z 3 + D/4) + (1 - v {0,1,2,3})
    have q1 := (H.three ({0,3,4} : Finset (Fin 5)) (by decide)).2
    have q2 := (H.two ({0,3} : Finset (Fin 5)) (by decide)).1
    linarith only [q1, q2, p03, m4.2, hD0]
  · show v ({1,2,3} : Finset (Fin 5)) ≤ (z 1 + D/4) + (z 2 + D/4) + (z 3 + D/4)
    linarith only [t123, hD0]
  · show v ({1,2,4} : Finset (Fin 5)) ≤ (z 1 + D/4) + (z 2 + D/4) + (1 - v {0,1,2,3})
    have q1 := (H.three ({1,2,4} : Finset (Fin 5)) (by decide)).2
    have q2 := (H.two ({1,2} : Finset (Fin 5)) (by decide)).1
    linarith only [q1, q2, p12, m4.2, hD0]
  · show v ({1,3,4} : Finset (Fin 5)) ≤ (z 1 + D/4) + (z 3 + D/4) + (1 - v {0,1,2,3})
    have q1 := (H.three ({1,3,4} : Finset (Fin 5)) (by decide)).2
    have q2 := (H.two ({1,3} : Finset (Fin 5)) (by decide)).1
    linarith only [q1, q2, p13, m4.2, hD0]
  · show v ({2,3,4} : Finset (Fin 5)) ≤ (z 2 + D/4) + (z 3 + D/4) + (1 - v {0,1,2,3})
    have q1 := (H.three ({2,3,4} : Finset (Fin 5)) (by decide)).2
    have q2 := (H.two ({2,3} : Finset (Fin 5)) (by decide)).1
    linarith only [q1, q2, p23, m4.2, hD0]
  · show v ({0,1,2,3} : Finset (Fin 5)) ≤ (z 0 + D/4) + (z 1 + D/4) + (z 2 + D/4) + (z 3 + D/4)
    linarith only [hD.le, hD.ge]
  · show v ({0,1,2,4} : Finset (Fin 5)) ≤ (z 0 + D/4) + (z 1 + D/4) + (z 2 + D/4) + (1 - v {0,1,2,3})
    have q1 := (H.four ({0,1,2,4} : Finset (Fin 5)) (by decide)).2
    have q2 := (H.three ({0,1,2} : Finset (Fin 5)) (by decide)).1
    linarith only [q1, q2, t012, m4.2, hD0]
  · show v ({0,1,3,4} : Finset (Fin 5)) ≤ (z 0 + D/4) + (z 1 + D/4) + (z 3 + D/4) + (1 - v {0,1,2,3})
    have q1 := (H.four ({0,1,3,4} : Finset (Fin 5)) (by decide)).2
    have q2 := (H.three ({0,1,3} : Finset (Fin 5)) (by decide)).1
    linarith only [q1, q2, t013, m4.2, hD0]
  · show v ({0,2,3,4} : Finset (Fin 5)) ≤ (z 0 + D/4) + (z 2 + D/4) + (z 3 + D/4) + (1 - v {0,1,2,3})
    have q1 := (H.four ({0,2,3,4} : Finset (Fin 5)) (by decide)).2
    have q2 := (H.three ({0,2,3} : Finset (Fin 5)) (by decide)).1
    linarith only [q1, q2, t023, m4.2, hD0]
  · show v ({1,2,3,4} : Finset (Fin 5)) ≤ (z 1 + D/4) + (z 2 + D/4) + (z 3 + D/4) + (1 - v {0,1,2,3})
    have q1 := (H.four ({1,2,3,4} : Finset (Fin 5)) (by decide)).2
    have q2 := (H.three ({1,2,3} : Finset (Fin 5)) (by decide)).1
    linarith only [q1, q2, t123, m4.2, hD0]
  · show (z 0 + D/4) + (z 1 + D/4) + (z 2 + D/4) + (z 3 + D/4) + (1 - v {0,1,2,3}) = 1
    linarith only [hD]

/-! ## Relabelling -/

/-- The game with players renamed by `σ`. -/
def pg (v : Finset (Fin 5) → ℝ) (σ : Equiv.Perm (Fin 5)) (S : Finset (Fin 5)) : ℝ :=
  v (S.map σ.toEmbedding)

variable (σ : Equiv.Perm (Fin 5))

theorem map_compl2 (x y : Fin 5) :
    (Finset.univ \ {x, y} : Finset (Fin 5)).map σ.toEmbedding = Finset.univ \ {σ x, σ y} := by
  ext a
  obtain ⟨b, rfl⟩ := σ.surjective a
  simp [σ.injective.eq_iff]

theorem map_erase_univ (u : Fin 5) :
    (Finset.univ.erase u).map σ.toEmbedding = Finset.univ.erase (σ u) := by
  rw [Finset.map_erase, Finset.map_univ_equiv]; rfl

theorem pg_pair (i j : Fin 5) : pg v σ {i, j} = v {σ i, σ j} := by
  simp [pg, Finset.map_insert]

theorem pg_triple (i j k : Fin 5) : pg v σ {i, j, k} = v {σ i, σ j, σ k} := by
  simp [pg, Finset.map_insert]

theorem pg_game (H : Game v) : Game (pg v σ) where
  univ := by unfold pg; rw [Finset.map_univ_equiv]; exact H.univ
  single i := by unfold pg; rw [Finset.map_singleton]; exact H.single _
  two S h := H.two _ (by rw [Finset.card_map]; exact h)
  three S h := H.three _ (by rw [Finset.card_map]; exact h)
  four S h := H.four _ (by rw [Finset.card_map]; exact h)
  empty := by unfold pg; rw [Finset.map_empty]; exact H.empty

theorem pg_lev {i : Fin 5} {t : ℝ} (h : Lev v (σ i) t) : Lev (pg v σ) i t := by
  constructor
  · have h1 := h.1
    rw [← map_erase_univ, Finset.sum_map] at h1
    simpa only [pg_pair, Equiv.toEmbedding_apply] using h1
  · intro x y hx hy hxy
    have h1 := h.2 (σ x) (σ y) (σ.injective.ne hx) (σ.injective.ne hy) (σ.injective.ne hxy)
    rw [pg_pair, pg_pair]
    unfold pg
    rw [map_compl2]; exact h1

theorem pg_arm {i : Fin 5} {t : ℝ} (h : Arm v (σ i) t) : Arm (pg v σ) i t := by
  intro u hu
  have h1 := h (σ u) (σ.injective.ne hu)
  rw [pg_pair]
  unfold pg
  rw [map_erase_univ]; exact h1

theorem pg_X (i : Fin 5) (U : Finset (Fin 5)) :
    X (pg v σ) i U = X v (σ i) (U.map σ.toEmbedding) := by
  unfold X
  rw [show (U.map σ.toEmbedding).erase (σ i) = (U.erase i).map σ.toEmbedding from
    (Finset.map_erase σ.toEmbedding U i).symm, Finset.sum_map]
  simp only [pg_pair, Equiv.toEmbedding_apply]
  rfl

theorem pg_exc {i : Fin 5} {t : ℝ} (h : Exc v (σ i) t) : Exc (pg v σ) i t := by
  obtain ⟨T, hT⟩ := h
  refine ⟨T.map σ.symm.toEmbedding, fun U hU hi hne => ?_⟩
  refine pg_lev σ ?_
  rw [pg_X]
  refine hT _ (by rw [Finset.card_map]; exact hU) (Finset.mem_map_of_mem σ.toEmbedding hi) ?_
  intro e
  apply hne
  rw [← e, Finset.map_map]
  have : σ.toEmbedding.trans σ.symm.toEmbedding = Function.Embedding.refl _ := by
    ext a; simp
  rw [this, Finset.map_refl]

theorem pg_Pn (p q : Fin 5) : Pn (pg v σ) p q = Pn v (σ p) (σ q) := by
  unfold Pn
  rw [← map_compl2, Finset.sum_map]
  simp only [pg_triple, Equiv.toEmbedding_apply]

theorem sum_symm (x : Fin 5 → ℝ) (S : Finset (Fin 5)) :
    ∑ i ∈ S.map σ.symm.toEmbedding, x i = ∑ i ∈ S, x (σ.symm i) := by
  rw [Finset.sum_map]; rfl

theorem pg_core {x : Fin 5 → ℝ} (h : x ∈ VNM.core (pg v σ)) :
    (fun i => x (σ.symm i)) ∈ VNM.core v := by
  have back : ∀ S : Finset (Fin 5), pg v σ (S.map σ.symm.toEmbedding) = v S := by
    intro S
    unfold pg
    rw [Finset.map_map]
    have : σ.symm.toEmbedding.trans σ.toEmbedding = Function.Embedding.refl _ := by
      ext a; simp
    rw [this, Finset.map_refl]
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨⟨?_, fun i => ?_⟩, fun S => ?_⟩
  · rw [← sum_symm, Finset.map_univ_equiv, h1, ← back Finset.univ, Finset.map_univ_equiv]
  · have := h2 (σ.symm i)
    have e := back {i}
    simp only [Finset.map_singleton, Equiv.toEmbedding_apply] at e
    rw [e] at this; exact this
  · rw [← sum_symm, ← back S]; exact h3 _

theorem exists_perm (a b c d e : Fin 5) (h : [a, b, c, d, e].Nodup) :
    ∃ σ : Equiv.Perm (Fin 5), σ 0 = a ∧ σ 1 = b ∧ σ 2 = c ∧ σ 3 = d ∧ σ 4 = e := by
  have inj : Function.Injective ![a, b, c, d, e] :=
    List.nodup_ofFn.1 (by simpa [List.ofFn_succ] using h)
  exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 inj), rfl, rfl, rfl, rfl, rfl⟩

theorem rest3 : ∀ a b c : Fin 5, [a, b, c].Nodup → ∃ d e : Fin 5, [a, b, c, d, e].Nodup := by
  decide

theorem rest2 : ∀ a b : Fin 5, a ≠ b → ∃ c d e : Fin 5, [a, b, c, d, e].Nodup := by
  decide

theorem rest1 : ∀ t : Fin 5, ∃ a b c d : Fin 5, [a, b, c, d, t].Nodup := by decide

theorem Lev.mono {i : Fin 5} {s t : ℝ} (h : Lev v i s) (le : s ≤ t) : Lev v i t :=
  ⟨h.1.trans le, fun x y hx hy hxy => (h.2 x y hx hy hxy).trans le⟩

theorem Arm.mono {i : Fin 5} {s t : ℝ} (h : Arm v i s) (le : s ≤ t) : Arm v i t :=
  fun u hu => (h u hu).trans le

theorem Exc.mono {i : Fin 5} {s t : ℝ} (h : Exc v i s) (le : s ≤ t) : Exc v i t := by
  obtain ⟨T, hT⟩ := h
  exact ⟨T, fun U h1 h2 h3 => (hT U h1 h2 h3).mono (by linarith)⟩

/-! ## Theorems A, B, C: hypotheses without maxima -/

/-- The conditions on `z` at one player: `z_i >= l_i`, `z_i >= v(iu) - m_u`, and
`z_i >= l_i + E_U` for every triple `U` through `i` except at most one. -/
structure Above (v : Finset (Fin 5) → ℝ) (i : Fin 5) (t : ℝ) : Prop where
  lev : Lev v i t
  arm : Arm v i t
  exc : Exc v i t

/-- Theorem A (triple `{a,b,c}`). -/
theorem theoremA (H : Game v) (z : Fin 5 → ℝ) (a b c : Fin 5) (h : [a, b, c].Nodup)
    (ha : Above v a (z a)) (hb : Above v b (z b)) (hc : Above v c (z c))
    (pab : v {a, b} ≤ z a + z b) (pac : v {a, c} ≤ z a + z c) (pbc : v {b, c} ≤ z b + z c)
    (qab : Pn v a b ≤ z a + z b) (qac : Pn v a c ≤ z a + z c) (qbc : Pn v b c ≤ z b + z c)
    (hlt : z a + z b + z c < v {a, b, c}) :
    ∃ x ∈ VNM.core v, VNM.Dominates v x z := by
  obtain ⟨d, e, hn⟩ := rest3 a b c h
  obtain ⟨σ, s0, s1, s2, -, -⟩ := exists_perm a b c d e hn
  obtain ⟨D, hD⟩ : ∃ D, D = v {a, b, c} - (z a + z b + z c) := ⟨_, rfl⟩
  have D0 : 0 < D := by linarith
  let y : Fin 5 → ℝ := fun i => z (σ i) + D / 3
  have up : ∀ s : ℝ, s ≤ s + D / 3 := fun s => by linarith
  have hy : HA (pg v σ) y := by
    constructor
    · show z (σ 0) + D / 3 + (z (σ 1) + D / 3) + (z (σ 2) + D / 3) = pg v σ {0, 1, 2}
      rw [pg_triple, s0, s1, s2]; linarith
    all_goals simp only [y, s0, s1, s2]
    · exact pg_lev σ (by rw [s0]; exact ha.lev.mono (up _))
    · exact pg_arm σ (by rw [s0]; exact ha.arm.mono (up _))
    · exact pg_exc σ (by rw [s0]; exact ha.exc.mono (up _))
    · exact pg_lev σ (by rw [s1]; exact hb.lev.mono (up _))
    · exact pg_arm σ (by rw [s1]; exact hb.arm.mono (up _))
    · exact pg_exc σ (by rw [s1]; exact hb.exc.mono (up _))
    · exact pg_lev σ (by rw [s2]; exact hc.lev.mono (up _))
    · exact pg_arm σ (by rw [s2]; exact hc.arm.mono (up _))
    · exact pg_exc σ (by rw [s2]; exact hc.exc.mono (up _))
    · rw [pg_pair, s0, s1]; linarith
    · rw [pg_Pn, s0, s1]; linarith
    · rw [pg_pair, s0, s2]; linarith
    · rw [pg_Pn, s0, s2]; linarith
    · rw [pg_pair, s1, s2]; linarith
    · rw [pg_Pn, s1, s2]; linarith
  obtain ⟨x, hx, e0, e1, e2⟩ := lemmaA (pg_game σ H) y hy
  refine ⟨_, pg_core σ hx, {a, b, c}, Finset.insert_nonempty _ _, ?_, ?_⟩
  all_goals
    have xa : x (σ.symm a) = z a + D / 3 := by
      rw [← s0, Equiv.symm_apply_apply, e0]
    have xb : x (σ.symm b) = z b + D / 3 := by
      rw [← s1, Equiv.symm_apply_apply, e1]
    have xc : x (σ.symm c) = z c + D / 3 := by
      rw [← s2, Equiv.symm_apply_apply, e2]
  · rw [sum3 _ a b c h]
    show x (σ.symm a) + x (σ.symm b) + x (σ.symm c) ≤ v {a, b, c}
    linarith
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · show _ < x (σ.symm _); linarith
    · show _ < x (σ.symm _); linarith
    · show _ < x (σ.symm _); linarith

/-- Theorem B (pair `{p,q}`). -/
theorem theoremB (H : Game v) (z : Fin 5 → ℝ) (p q : Fin 5) (h : p ≠ q)
    (hp : Above v p (z p)) (hq : Above v q (z q))
    (hlt : z p + z q < v {p, q}) (hP : Pn v p q ≤ v {p, q}) :
    ∃ x ∈ VNM.core v, VNM.Dominates v x z := by
  obtain ⟨c, d, e, hn⟩ := rest2 p q h
  obtain ⟨σ, s0, s1, -, -, -⟩ := exists_perm p q c d e hn
  obtain ⟨D, hD⟩ : ∃ D, D = v {p, q} - (z p + z q) := ⟨_, rfl⟩
  have D0 : 0 < D := by linarith
  let y : Fin 5 → ℝ := fun i => z (σ i) + D / 2
  have up : ∀ s : ℝ, s ≤ s + D / 2 := fun s => by linarith
  have hy : HB (pg v σ) y := by
    constructor
    · show z (σ 0) + D / 2 + (z (σ 1) + D / 2) = pg v σ {0, 1}
      rw [pg_pair, s0, s1]; linarith
    all_goals try simp only [y, s0, s1]
    · exact pg_lev σ (by rw [s0]; exact hp.lev.mono (up _))
    · exact pg_arm σ (by rw [s0]; exact hp.arm.mono (up _))
    · exact pg_exc σ (by rw [s0]; exact hp.exc.mono (up _))
    · exact pg_lev σ (by rw [s1]; exact hq.lev.mono (up _))
    · exact pg_arm σ (by rw [s1]; exact hq.arm.mono (up _))
    · exact pg_exc σ (by rw [s1]; exact hq.exc.mono (up _))
    · rw [pg_Pn, pg_pair, s0, s1]; exact hP
  obtain ⟨x, hx, e0, e1⟩ := lemmaB (pg_game σ H) y hy
  refine ⟨_, pg_core σ hx, {p, q}, Finset.insert_nonempty _ _, ?_, ?_⟩
  all_goals
    have xp : x (σ.symm p) = z p + D / 2 := by
      rw [← s0, Equiv.symm_apply_apply, e0]
    have xq : x (σ.symm q) = z q + D / 2 := by
      rw [← s1, Equiv.symm_apply_apply, e1]
  · rw [Finset.sum_pair h]
    show x (σ.symm p) + x (σ.symm q) ≤ v {p, q}
    linarith
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · show _ < x (σ.symm _); linarith
    · show _ < x (σ.symm _); linarith

/-- Theorem C (all players but `t`). -/
theorem theoremC (H : Game v) (z : Fin 5 → ℝ) (t : Fin 5)
    (hz : ∀ i, i ≠ t → 0 ≤ z i)
    (hp : ∀ p q : Fin 5, p ≠ t → q ≠ t → p ≠ q → v {p, q} ≤ z p + z q)
    (ht : ∀ a b c : Fin 5, a ≠ t → b ≠ t → c ≠ t → [a, b, c].Nodup → v {a, b, c} ≤ z a + z b + z c)
    (hlt : ∑ i ∈ Finset.univ.erase t, z i < v (Finset.univ.erase t))
    (harm : ∀ i, i ≠ t → v {t, i} - (1 - v (Finset.univ.erase t)) ≤ z i) :
    ∃ x ∈ VNM.core v, VNM.Dominates v x z := by
  obtain ⟨a, b, c, d, hn⟩ := rest1 t
  obtain ⟨σ, s0, s1, s2, s3, s4⟩ := exists_perm a b c d t hn
  have ne : ∀ i : Fin 5, i ≠ 4 → σ i ≠ t := fun i hi => s4 ▸ σ.injective.ne hi
  have M : ({0, 1, 2, 3} : Finset (Fin 5)).map σ.toEmbedding = Finset.univ.erase t := by
    rw [show ({0, 1, 2, 3} : Finset (Fin 5)) = Finset.univ.erase 4 by decide,
      map_erase_univ, s4]
  have pgM : pg v σ {0, 1, 2, 3} = v (Finset.univ.erase t) := by unfold pg; rw [M]
  have zM : ∑ i ∈ Finset.univ.erase t, z i = z (σ 0) + z (σ 1) + z (σ 2) + z (σ 3) := by
    rw [← M, Finset.sum_map, sum4 _ 0 1 2 3 (by decide)]; rfl
  obtain ⟨D, hD⟩ : ∃ D, D = v (Finset.univ.erase t) - ∑ i ∈ Finset.univ.erase t, z i := ⟨_, rfl⟩
  have D0 : 0 < D := by linarith
  have core := lemmaC4 (pg_game σ H) (fun i => z (σ i)) D
    (by rw [pgM]; linarith) D0
    (fun i hi => hz _ (ne i hi))
    (fun p q hp' hq hpq => by
      rw [pg_pair]; exact hp _ _ (ne _ hp') (ne _ hq) (σ.injective.ne hpq))
    (fun a' b' c' h1 h2 h3 hn' => by
      rw [pg_triple]
      exact ht _ _ _ (ne _ h1) (ne _ h2) (ne _ h3) (by
        simpa using (List.nodup_map_iff σ.injective).2 hn'))
    (fun i hi => by
      rw [pg_pair, pgM, s4, Finset.pair_comm]; exact harm _ (ne i hi))
  rw [pgM] at core
  have val : ∀ i, i ≠ t → ∀ j : Fin 5, σ j = i →
      ![z (σ 0) + D/4, z (σ 1) + D/4, z (σ 2) + D/4, z (σ 3) + D/4,
        1 - v (Finset.univ.erase t)] (σ.symm i) = z i + D/4 := by
    intro i hi j hj
    subst hj
    rw [Equiv.symm_apply_apply]
    fin_cases j <;> first | rfl | exact absurd s4 hi
  have val' : ∀ i ∈ Finset.univ.erase t,
      ![z (σ 0) + D/4, z (σ 1) + D/4, z (σ 2) + D/4, z (σ 3) + D/4,
        1 - v (Finset.univ.erase t)] (σ.symm i) = z i + D/4 := fun i hi =>
    val i (Finset.ne_of_mem_erase hi) (σ.symm i) (σ.apply_symm_apply i)
  have card : (Finset.univ.erase t).card = 4 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl
  refine ⟨_, pg_core σ core, Finset.univ.erase t, Finset.card_pos.1 (by rw [card]; norm_num),
    ?_, fun i hi => ?_⟩
  · rw [Finset.sum_congr rfl val', Finset.sum_add_distrib, Finset.sum_const, card]
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    linarith
  · simp only [val' i hi]; linarith

/-! ## The maxima `l_i`, `e2_i`, `L_i` -/

theorem pairs_ne (i : Fin 5) : ((Finset.univ.erase i).powersetCard 2).Nonempty :=
  Finset.powersetCard_nonempty.2
    (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; simp)

/-- `l_i`. -/
noncomputable def lv (v : Finset (Fin 5) → ℝ) (i : Fin 5) : ℝ :=
  max ((∑ j ∈ Finset.univ.erase i, v {i, j} - 1) / 3)
    (((Finset.univ.erase i).powersetCard 2).sup' (pairs_ne i)
      fun A => (∑ a ∈ A, v {i, a} + v (Finset.univ \ A) - 1) / 2)

/-- The six triples through `i`. -/
def tri (i : Fin 5) : Finset (Finset (Fin 5)) :=
  (Finset.univ.powersetCard 3).filter (i ∈ ·)

theorem tri_ne : ∀ i : Fin 5, (tri i).Nonempty := by decide

theorem tri_erase : ∀ (i : Fin 5) (T : Finset (Fin 5)), ((tri i).erase T).Nonempty := by decide

/-- The second largest of the six excesses `E_U = X_U + l_i`: the smallest, over the removed
triple `T`, of the largest of the other five. -/
noncomputable def e2 (v : Finset (Fin 5) → ℝ) (i : Fin 5) : ℝ :=
  (tri i).inf' (tri_ne i) fun T =>
    ((tri i).erase T).sup' (tri_erase i T) fun U => X v i U + lv v i

theorem univ_erase_ne (i : Fin 5) : (Finset.univ.erase i).Nonempty :=
  Finset.card_pos.1 (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; simp)

/-- `max_u (v(iu) - m_u)`. -/
noncomputable def am (v : Finset (Fin 5) → ℝ) (i : Fin 5) : ℝ :=
  (Finset.univ.erase i).sup' (univ_erase_ne i)
    fun u => v {i, u} - (1 - v (Finset.univ.erase u))

/-- The top `L_i = max (l_i + max e2_i 0) (max_u (v(iu) - m_u))`. -/
noncomputable def Lt (v : Finset (Fin 5) → ℝ) (i : Fin 5) : ℝ :=
  max (lv v i + max (e2 v i) 0) (am v i)

theorem lev_lv (i : Fin 5) : Lev v i (lv v i) := by
  refine ⟨le_max_left _ _, fun x y hx hy hxy => le_trans ?_ (le_max_right _ _)⟩
  have m : ({x, y} : Finset (Fin 5)) ∈ (Finset.univ.erase i).powersetCard 2 :=
    Finset.mem_powersetCard.2
      ⟨by simp [Finset.insert_subset_iff, hx, hy], Finset.card_pair hxy⟩
  refine le_trans (le_of_eq ?_)
    (Finset.le_sup' (fun A => (∑ a ∈ A, v {i, a} + v (Finset.univ \ A) - 1) / 2) m)
  rw [Finset.sum_pair hxy]

theorem above_of_top (i : Fin 5) (t : ℝ) (h : Lt v i ≤ t) : Above v i t := by
  have h1 : lv v i + max (e2 v i) 0 ≤ t := le_trans (le_max_left _ _) h
  have h2 : am v i ≤ t := le_trans (le_max_right _ _) h
  have m1 := le_max_left (e2 v i) 0
  have m2 := le_max_right (e2 v i) 0
  refine ⟨(lev_lv i).mono (by linarith), fun u hu => le_trans ?_ h2, ?_⟩
  · exact Finset.le_sup' (fun u => v {i, u} - (1 - v (Finset.univ.erase u)))
      (Finset.mem_erase.2 ⟨hu, Finset.mem_univ _⟩)
  · obtain ⟨T, -, hT⟩ := Finset.exists_mem_eq_inf' (tri_ne i)
      fun T => ((tri i).erase T).sup' (tri_erase i T) fun U => X v i U + lv v i
    refine ⟨T, fun U hU hi hne => (lev_lv i).mono ?_⟩
    have m : U ∈ (tri i).erase T := by
      refine Finset.mem_erase.2 ⟨hne, Finset.mem_filter.2 ⟨?_, hi⟩⟩
      exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hU⟩
    have : X v i U + lv v i ≤ e2 v i := by
      unfold e2
      rw [hT]
      exact Finset.le_sup' (fun U => X v i U + lv v i) m
    linarith

/-! ## Theorem D -/

/-- Theorem D: an imputation at or above the tops, with `z(pq) >= P_pq` wherever `P_pq > v(pq)`,
is in the core or is dominated by a core point. -/
theorem theoremD (H : Game v) (z : Fin 5 → ℝ) (hz : z ∈ VNM.imputations v)
    (hL : ∀ i, Lt v i ≤ z i)
    (hP : ∀ p q : Fin 5, p ≠ q → v {p, q} < Pn v p q → Pn v p q ≤ z p + z q) :
    z ∈ VNM.core v ∨ ∃ x ∈ VNM.core v, VNM.Dominates v x z := by
  have A : ∀ i, Above v i (z i) := fun i => above_of_top i _ (hL i)
  have z0 : ∀ i, 0 ≤ z i := fun i => by
    have := hz.2 i; rwa [H.single] at this
  have zs : ∑ i, z i = 1 := by rw [hz.1, H.univ]
  by_cases c2 : ∃ p q : Fin 5, p ≠ q ∧ z p + z q < v {p, q}
  · obtain ⟨p, q, hpq, hlt⟩ := c2
    have : Pn v p q ≤ v {p, q} := by
      by_contra c
      have := hP p q hpq (not_le.1 c)
      linarith [not_le.1 c]
    exact Or.inr (theoremB H z p q hpq (A p) (A q) hlt this)
  have P2 : ∀ p q : Fin 5, p ≠ q → v {p, q} ≤ z p + z q := fun p q h =>
    not_lt.1 fun c => c2 ⟨p, q, h, c⟩
  have Q2 : ∀ p q : Fin 5, p ≠ q → Pn v p q ≤ z p + z q := fun p q h => by
    by_cases c : v {p, q} < Pn v p q
    · exact hP p q h c
    · exact le_trans (not_lt.1 c) (P2 p q h)
  by_cases c3 : ∃ a b c : Fin 5, [a, b, c].Nodup ∧ z a + z b + z c < v {a, b, c}
  · obtain ⟨a, b, c, hn, hlt⟩ := c3
    have n := hn
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil] at n
    exact Or.inr (theoremA H z a b c hn (A a) (A b) (A c) (P2 _ _ n.1.1) (P2 _ _ n.1.2.1)
      (P2 _ _ n.2.1.1) (Q2 _ _ n.1.1) (Q2 _ _ n.1.2.1) (Q2 _ _ n.2.1.1) hlt)
  have P3 : ∀ a b c : Fin 5, [a, b, c].Nodup → v {a, b, c} ≤ z a + z b + z c := fun a b c h =>
    not_lt.1 fun d => c3 ⟨a, b, c, h, d⟩
  by_cases c4 : ∃ t : Fin 5, ∑ i ∈ Finset.univ.erase t, z i < v (Finset.univ.erase t)
  · obtain ⟨t, hlt⟩ := c4
    refine Or.inr (theoremC H z t (fun i _ => z0 i) (fun p q _ _ h => P2 p q h)
      (fun a b c _ _ _ h => P3 a b c h) hlt fun i hi => ?_)
    exact (A i).arm t (Ne.symm hi) |> fun h => by rwa [Finset.pair_comm] at h
  refine Or.inl ⟨hz, fun S => ?_⟩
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
    exact not_lt.1 fun d => c4 ⟨t, d⟩
  · have : S = Finset.univ := Finset.eq_univ_of_card S (by rw [h]; rfl)
    subst this; rw [zs, H.univ]

/-! ## Witnesses: the hypotheses can be met by a target outside the core -/

/-- All pairs .3, all triples .5, all four-sets .7. -/
noncomputable def wv (S : Finset (Fin 5)) : ℝ :=
  if S.card ≤ 1 then 0 else if S.card = 2 then 3/10 else if S.card = 3 then 1/2
  else if S.card = 4 then 7/10 else 1

theorem wv_card (S : Finset (Fin 5)) (n : ℕ) (h : S.card = n) :
    wv S = if n ≤ 1 then 0 else if n = 2 then 3/10 else if n = 3 then 1/2
      else if n = 4 then 7/10 else 1 := by
  unfold wv; rw [h]

theorem wgame : Game wv where
  univ := by rw [wv_card _ 5 (by rfl)]; norm_num
  single i := by rw [wv_card _ 1 (Finset.card_singleton _)]; norm_num
  two S h := by rw [wv_card _ 2 h]; norm_num
  three S h := by rw [wv_card _ 3 h]; norm_num
  four S h := by rw [wv_card _ 4 h]; norm_num
  empty := by rw [wv_card _ 0 Finset.card_empty]; norm_num

/-- The witness game is superadditive (so also as a six-player constant-sum game). -/
theorem w_superadditive : VNM.Superadditive wv := by
  intro S T h
  have hc := Finset.card_union_of_disjoint h
  have le5 : (S ∪ T).card ≤ 5 := le_of_le_of_eq (Finset.card_le_univ _) (by simp)
  rw [wv_card S _ rfl, wv_card T _ rfl, wv_card (S ∪ T) _ hc]
  rw [hc] at le5
  generalize S.card = a at le5 ⊢
  generalize T.card = b at le5 ⊢
  have ha : a ≤ 5 := by omega
  have hb : b ≤ 5 := by omega
  interval_cases a <;> interval_cases b <;> first | omega | norm_num

theorem w_above (i : Fin 5) (t : ℝ) (h : 7/100 ≤ t) : Above wv i t := by
  have two : ∀ j, j ≠ i → wv {i, j} = 3/10 := fun j hj => by
    rw [wv_card _ 2 (Finset.card_pair hj.symm)]; norm_num
  have lev : ∀ s : ℝ, 1/15 ≤ s → Lev wv i s := by
    intro s hs
    refine ⟨?_, fun x y hx hy hxy => ?_⟩
    · rw [Finset.sum_congr rfl fun j hj => two j (Finset.ne_of_mem_erase hj), Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _)]
      norm_num; linarith
    · have c : (Finset.univ \ {x, y} : Finset (Fin 5)).card = 3 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_pair hxy]; rfl
      rw [two x hx, two y hy, wv_card _ 3 c]; norm_num; linarith
  have X0 : ∀ U : Finset (Fin 5), U.card = 3 → i ∈ U → X wv i U = -(1/10) := by
    intro U hU hi
    unfold X
    rw [Finset.sum_congr rfl fun j hj => two j (Finset.ne_of_mem_erase hj), Finset.sum_const,
      Finset.card_erase_of_mem hi, hU, wv_card U 3 hU]
    norm_num
  refine ⟨lev t (by linarith), fun u hu => ?_, ∅, fun U hU hi _ => lev _ ?_⟩
  · have c : (Finset.univ.erase u : Finset (Fin 5)).card = 4 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl
    rw [two u hu, wv_card _ 4 c]; norm_num; linarith
  · rw [X0 U hU hi]; linarith

/-- A target violating a pair. -/
noncomputable def zB : Fin 5 → ℝ := ![7/100, 7/100, 2/10, 33/100, 33/100]
/-- A target violating the triple `{0,1,2}`, all pairs held. -/
noncomputable def zA : Fin 5 → ℝ := ![15/100, 15/100, 15/100, 275/1000, 275/1000]
/-- A target violating the four-set `{0,1,2,3}`, all pairs and triples held. -/
noncomputable def zC : Fin 5 → ℝ := ![17/100, 17/100, 17/100, 17/100, 32/100]

theorem witnessB : ∃ x ∈ VNM.core wv, VNM.Dominates wv x zB := by
  have c : wv {0, 1} = 3/10 := by rw [wv_card _ 2 (by rfl)]; norm_num
  refine theoremB wgame zB 0 1 (by decide) (w_above _ _ ?_) (w_above _ _ ?_) ?_ ?_
  · show (7:ℝ)/100 ≤ 7/100; norm_num
  · show (7:ℝ)/100 ≤ 7/100; norm_num
  · rw [c]; show (7:ℝ)/100 + 7/100 < 3/10; norm_num
  · unfold Pn
    rw [show (Finset.univ \ {0, 1} : Finset (Fin 5)) = {2, 3, 4} by decide,
      sum3 _ 2 3 4 (by decide), c, wv_card _ 3 (by rfl : ({0, 1, 2} : Finset (Fin 5)).card = 3),
      wv_card _ 3 (by rfl : ({0, 1, 3} : Finset (Fin 5)).card = 3),
      wv_card _ 3 (by rfl : ({0, 1, 4} : Finset (Fin 5)).card = 3)]
    norm_num

theorem w_pn (p q : Fin 5) (h : p ≠ q) : Pn wv p q = 1/4 := by
  unfold Pn
  have c : (Finset.univ \ {p, q} : Finset (Fin 5)).card = 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_pair h]; rfl
  have e : ∀ j ∈ (Finset.univ \ {p, q} : Finset (Fin 5)), wv {p, q, j} = 1/2 := by
    intro j hj
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      not_or, true_and] at hj
    have : ({p, q, j} : Finset (Fin 5)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h, Ne.symm hj.1]),
        Finset.card_pair (Ne.symm hj.2)]
    rw [wv_card _ 3 this]; norm_num
  rw [Finset.sum_congr rfl e, Finset.sum_const, c]; norm_num

theorem witnessA : ∃ x ∈ VNM.core wv, VNM.Dominates wv x zA := by
  have two : ∀ p q : Fin 5, p ≠ q → wv {p, q} = 3/10 := fun p q h => by
    rw [wv_card _ 2 (Finset.card_pair h)]; norm_num
  refine theoremA wgame zA 0 1 2 (by decide) (w_above _ _ ?_) (w_above _ _ ?_) (w_above _ _ ?_)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · show (7:ℝ)/100 ≤ 15/100; norm_num
  · show (7:ℝ)/100 ≤ 15/100; norm_num
  · show (7:ℝ)/100 ≤ 15/100; norm_num
  · rw [two _ _ (by decide)]; show (3:ℝ)/10 ≤ 15/100 + 15/100; norm_num
  · rw [two _ _ (by decide)]; show (3:ℝ)/10 ≤ 15/100 + 15/100; norm_num
  · rw [two _ _ (by decide)]; show (3:ℝ)/10 ≤ 15/100 + 15/100; norm_num
  · rw [w_pn _ _ (by decide)]; show (1:ℝ)/4 ≤ 15/100 + 15/100; norm_num
  · rw [w_pn _ _ (by decide)]; show (1:ℝ)/4 ≤ 15/100 + 15/100; norm_num
  · rw [w_pn _ _ (by decide)]; show (1:ℝ)/4 ≤ 15/100 + 15/100; norm_num
  · rw [wv_card _ 3 (by rfl : ({0, 1, 2} : Finset (Fin 5)).card = 3)]
    show (15:ℝ)/100 + 15/100 + 15/100 < _; norm_num

theorem witnessC : ∃ x ∈ VNM.core wv, VNM.Dominates wv x zC := by
  have z1 : ∀ i : Fin 5, i ≠ 4 → zC i = 17/100 := by
    intro i hi; fin_cases i <;> first | rfl | exact absurd rfl hi
  have c4 : (Finset.univ.erase 4 : Finset (Fin 5)).card = 4 := by decide
  refine theoremC wgame zC 4 (fun i hi => ?_) (fun p q hp hq h => ?_)
    (fun a b c ha hb hc h => ?_) ?_ (fun i hi => ?_)
  · rw [z1 i hi]; norm_num
  · rw [z1 p hp, z1 q hq, wv_card _ 2 (Finset.card_pair h)]; norm_num
  · have : ({a, b, c} : Finset (Fin 5)).card = 3 := by
      simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil] at h
      rw [Finset.card_insert_of_notMem (by simp [h.1.1, h.1.2.1]), Finset.card_pair h.2.1.1]
    rw [z1 a ha, z1 b hb, z1 c hc, wv_card _ 3 this]; norm_num
  · rw [Finset.sum_congr rfl fun i hi => z1 i (Finset.ne_of_mem_erase hi), Finset.sum_const,
      c4, wv_card _ 4 c4]; norm_num
  · have : ({4, i} : Finset (Fin 5)).card = 2 := Finset.card_pair (Ne.symm hi)
    rw [z1 i hi, wv_card _ 2 this, wv_card _ 4 c4]; norm_num

/-- The targets are imputations outside the core, so the statements are not empty. -/
theorem witness_outside : zA ∈ VNM.imputations wv ∧ zA ∉ VNM.core wv ∧
    zB ∈ VNM.imputations wv ∧ zB ∉ VNM.core wv ∧
    zC ∈ VNM.imputations wv ∧ zC ∉ VNM.core wv := by
  have imp : ∀ z : Fin 5 → ℝ, z 0 + z 1 + z 2 + z 3 + z 4 = 1 → (∀ i, 0 ≤ z i) →
      z ∈ VNM.imputations wv := by
    intro z hs h0
    refine ⟨by rw [Fin.sum_univ_five, wgame.univ]; exact hs, fun i => ?_⟩
    rw [wgame.single]; exact h0 i
  refine ⟨imp _ ?_ ?_, fun h => ?_, imp _ ?_ ?_, fun h => ?_, imp _ ?_ ?_, fun h => ?_⟩
  · show (15:ℝ)/100 + 15/100 + 15/100 + 275/1000 + 275/1000 = 1; norm_num
  · intro i; fin_cases i <;> simp [zA] <;> norm_num
  · have := h.2 {0, 1, 2}
    rw [sum3 _ 0 1 2 (by decide), wv_card _ 3 (by rfl : ({0, 1, 2} : Finset (Fin 5)).card = 3)] at this
    change _ ≤ (15:ℝ)/100 + 15/100 + 15/100 at this
    norm_num at this
  · show (7:ℝ)/100 + 7/100 + 2/10 + 33/100 + 33/100 = 1; norm_num
  · intro i; fin_cases i <;> simp [zB] <;> norm_num
  · have := h.2 {0, 1}
    rw [Finset.sum_pair (by decide), wv_card _ 2 (by rfl : ({0, 1} : Finset (Fin 5)).card = 2)] at this
    change _ ≤ (7:ℝ)/100 + 7/100 at this
    norm_num at this
  · show (17:ℝ)/100 + 17/100 + 17/100 + 17/100 + 32/100 = 1; norm_num
  · intro i; fin_cases i <;> simp [zC] <;> norm_num
  · have := h.2 {0, 1, 2, 3}
    rw [sum4 _ 0 1 2 3 (by decide), wv_card _ 4 (by rfl : ({0, 1, 2, 3} : Finset (Fin 5)).card = 4)] at this
    change _ ≤ (17:ℝ)/100 + 17/100 + 17/100 + 17/100 at this
    norm_num at this

#print axioms theoremA
#print axioms theoremB
#print axioms theoremC
#print axioms theoremD
#print axioms witnessA
#print axioms witnessB
#print axioms witnessC
#print axioms witness_outside
#print axioms w_superadditive

end VNM.Tops
