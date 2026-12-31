import Trap

/-!
EXISTENCE-v33, Appendix D s. 12, Theorem 5: the near-equal-pairs family. Six players, constant-sum,
all pairs `a` except `v {1,5} = p`; the triples 014,015,023,025,034,123,124,135,245,345 are worth
`1 - b`, their complements `b`. `{x_1 = p, x_5 = 0} × W` is stable.
Coordinates on `T = {0,2,3,4}`: `X = x_0`, `v = x_2`, `Y = x_3`, `u = x_4`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 2000000
set_option maxHeartbeats 1000000

open Finset

namespace VNM.NearEqual

/-- The parameter range. -/
structure Range (a p b : ℝ) : Prop where
  pa : p < a
  ab : a ≤ b
  bp : b < p + a / 2
  sum : 3 * p + 2 * a + 4 * b < 1

variable {a p b : ℝ}

lemma Range.bounds (r : Range a p b) :
    0 < a ∧ a / 2 < p ∧ 0 ≤ b - p ∧ b - p < a / 2 ∧ b < 3 * a / 2 ∧ 3 * a < 1 - p := by
  obtain ⟨pa, ab, bp, s⟩ := r
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-! ## The game -/

/-- Which of `0, a, p, b, 1-b, 1-a, 1-p, 1` a coalition is worth, indexed by its bit code. -/
def tbl : List ℕ := [0, 0, 0, 1, 0, 1, 1, 3, 0, 1, 1, 3, 1, 4, 4, 5, 0, 1, 1, 4, 1, 3, 4, 5, 1, 4, 3, 5, 3, 6, 5, 7, 0, 1, 2, 4, 1, 4, 3, 5, 1, 3, 4, 5, 3, 5, 5, 7, 1, 3, 3, 5, 4, 5, 5, 7, 4, 5, 5, 7, 5, 7, 7, 7]

def kind (S : Finset (Fin 6)) : ℕ := tbl.getD (∑ i ∈ S, 2 ^ i.val) 0

def val (a p b : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => a
  | 2 => p
  | 3 => b
  | 4 => 1 - b
  | 5 => 1 - a
  | 6 => 1 - p
  | _ => 1

/-- The game. -/
def v (a p b : ℝ) (S : Finset (Fin 6)) : ℝ := val a p b (kind S)

def allowed : List (ℕ × ℕ × ℕ) := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 1), (0, 1, 3), (0, 1, 4), (0, 2, 2), (0, 2, 3), (0, 2, 4), (0, 3, 3), (0, 3, 5), (0, 3, 6), (0, 4, 4), (0, 4, 5), (0, 4, 6), (0, 5, 5), (0, 5, 7), (0, 6, 6), (0, 6, 7), (0, 7, 7), (1, 0, 1), (1, 0, 3), (1, 0, 4), (1, 1, 5), (1, 1, 6), (1, 2, 5), (1, 3, 7), (1, 4, 7), (1, 5, 7), (2, 0, 2), (2, 0, 3), (2, 0, 4), (2, 1, 5), (2, 3, 7), (2, 4, 7), (2, 6, 7), (3, 0, 3), (3, 0, 5), (3, 0, 6), (3, 1, 7), (3, 2, 7), (3, 4, 7), (4, 0, 4), (4, 0, 5), (4, 0, 6), (4, 1, 7), (4, 2, 7), (4, 3, 7), (5, 0, 5), (5, 0, 7), (5, 1, 7), (6, 0, 6), (6, 0, 7), (6, 2, 7), (7, 0, 7)]

lemma n_sa : ∀ S U : Finset (Fin 6), Disjoint S U → (kind S, kind U, kind (S ∪ U)) ∈ allowed := by
  decide
lemma n_cs : ∀ S : Finset (Fin 6), (kind S, kind Sᶜ) ∈
    [(0, 7), (1, 5), (2, 6), (3, 4), (4, 3), (5, 1), (6, 2), (7, 0)] := by decide
lemma n_univ : kind univ = 7 := by decide
lemma n_single : ∀ i : Fin 6, kind {i} = 0 := by decide

lemma superadditive (r : Range a p b) : Superadditive (v a p b) := by
  have B := r.bounds
  obtain ⟨pa, ab, bp, s⟩ := r
  have key : ∀ t ∈ allowed, val a p b t.1 + val a p b t.2.1 ≤ val a p b t.2.2 := by
    intro t ht
    simp only [allowed, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [val] <;> linarith [B.1, B.2.1]
  exact fun S U h => key _ (n_sa S U h)

lemma constantSum : ConstantSum (v a p b) := fun S => by
  have h := n_cs S
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  unfold v
  rw [n_univ]
  rcases h with ⟨h1, h2⟩|⟨h1, h2⟩|⟨h1, h2⟩|⟨h1, h2⟩|⟨h1, h2⟩|⟨h1, h2⟩|⟨h1, h2⟩|⟨h1, h2⟩ <;>
    rw [h1, h2] <;> simp only [val] <;> ring

lemma zeroNormalised : ZeroNormalised (v a p b) := fun i => by unfold v; rw [n_single]; rfl

/-! ## The set `W` -/

/-- `m`. -/
noncomputable def mf (a X Y : ℝ) : ℝ := max (a / 2) (max (a - X) (a - Y))

/-- The surface. -/
def Surf (a p X v Y u : ℝ) : Prop :=
  0 ≤ X ∧ 0 ≤ Y ∧ a ≤ X + Y ∧
    let S := 1 - p - (X + Y)
    2 * mf a X Y ≤ S ∧
    let L := min a (S - 2 * mf a X Y)
    let δ := max (-L) (min L (X - Y))
    u = (S + δ) / 2 ∧ v = (S - δ) / 2

/-- Edges and corners; `B* = 1 - a/2 - b`, `h = b - p`. -/
def EC (a p b X Y u v : ℝ) : Prop :=
  X + Y = 1 - a / 2 - b ∧ u + v = a / 2 + (b - p) ∧
    ((((u = a / 2 ∧ v = b - p) ∨ (u = b - p ∧ v = a / 2)) ∧ a / 2 ≤ X ∧ a / 2 ≤ Y) ∨
      (a / 2 ≤ u ∧ 0 ≤ v ∧ a ≤ v + X ∧ a ≤ v + Y) ∨
      (a / 2 ≤ v ∧ 0 ≤ u ∧ a ≤ u + X ∧ a ≤ u + Y))

def InW (a p b X v Y u : ℝ) : Prop := Surf a p X v Y u ∨ EC a p b X Y u v

/-- `V` (and, with `X, Y` exchanged in the last argument, `U`) as a median. -/
noncomputable def med (a p X Y t : ℝ) : ℝ :=
  max (max ((1 - p - (X + Y) - a) / 2) (mf a X Y))
    (min (min ((1 - p - (X + Y) + a) / 2) (1 - p - (X + Y) - mf a X Y)) t)

lemma clip (S L d : ℝ) (L0 : 0 ≤ L) :
    (S - max (-L) (min L d)) / 2 = max ((S - L) / 2) (min ((S + L) / 2) ((S - d) / 2)) := by
  rcases min_cases L d with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] <;>
  rcases max_cases (-L) L with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
  rcases max_cases (-L) d with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;>
  rcases min_cases ((S + L) / 2) ((S - d) / 2) with ⟨h7, h8⟩ | ⟨h7, h8⟩ <;>
  (try rw [h3]) <;> (try rw [h5]) <;> rw [h7] <;>
  rcases max_cases ((S - L) / 2) ((S + L) / 2) with ⟨h9, h10⟩ | ⟨h9, h10⟩ <;>
  rcases max_cases ((S - L) / 2) ((S - d) / 2) with ⟨h11, h12⟩ | ⟨h11, h12⟩ <;>
  (try rw [h9]) <;> (try rw [h11]) <;> linarith

lemma surf_med (a0 : 0 ≤ a) {X v Y u : ℝ} (h : Surf a p X v Y u) :
    v = med a p X Y (1 - p) * 0 + med a p X Y ((1 - p) / 2 - X) ∧
      u = med a p X Y ((1 - p) / 2 - Y) := by
  obtain ⟨-, -, -, S2, hu, hv⟩ := h
  set S := 1 - p - (X + Y) with hS
  set m := mf a X Y with hm
  set L := min a (S - 2 * m) with hL
  have L0 : 0 ≤ L := le_min a0 (by linarith)
  have lo : (S - L) / 2 = max ((S - a) / 2) m := by
    rcases min_cases a (S - 2 * m) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [hL, h1]
    · rw [max_eq_left (by linarith)]
    · rw [max_eq_right (by linarith)]; ring
  have hi : (S + L) / 2 = min ((S + a) / 2) (S - m) := by
    rcases min_cases a (S - 2 * m) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [hL, h1]
    · rw [min_eq_left (by linarith)]
    · rw [min_eq_right (by linarith)]; ring
  constructor
  · rw [mul_zero, zero_add, hv, clip S L _ L0, lo, hi]
    unfold med; rw [← hS, ← hm]
    congr 2; rw [hS]; ring
  · have e : (S + max (-L) (min L (X - Y))) / 2 = (S - max (-L) (min L (Y - X))) / 2 := by
      have : max (-L) (min L (Y - X)) = - max (-L) (min L (X - Y)) := by
        rcases le_total (X - Y) (-L) with h1 | h1
        · rw [min_eq_right (by linarith : X - Y ≤ L), max_eq_left h1,
            min_eq_left (by linarith : L ≤ Y - X), max_eq_right (by linarith : -L ≤ L)]; ring
        rcases le_total (X - Y) L with h2 | h2
        · rw [min_eq_right h2, max_eq_right h1, min_eq_right (by linarith : Y - X ≤ L),
            max_eq_right (by linarith : -L ≤ Y - X)]; ring
        · rw [min_eq_left h2, max_eq_right (by linarith : -L ≤ L),
            min_eq_right (by linarith : Y - X ≤ L), max_eq_left (by linarith : Y - X ≤ -L)]
      rw [this]; ring
    rw [hu, e, clip S L _ L0, lo, hi]
    unfold med; rw [← hS, ← hm]
    congr 2; rw [hS]; ring

lemma med_mono {X Y X' Y' t t' : ℝ} (hX : X ≤ X') (hY : Y ≤ Y') (ht : t' ≤ t) :
    med a p X' Y' t' ≤ med a p X Y t := by
  have m1 : mf a X' Y' ≤ mf a X Y :=
    max_le_max le_rfl (max_le_max (by linarith) (by linarith))
  have m2 : mf a X Y ≤ (X' + Y') - (X + Y) + mf a X' Y' := by
    have h1 : a / 2 ≤ mf a X' Y' := le_max_left _ _
    have h2 : a - X' ≤ mf a X' Y' := (le_max_left _ _).trans (le_max_right _ _)
    have h3 : a - Y' ≤ mf a X' Y' := (le_max_right _ _).trans (le_max_right _ _)
    exact max_le (by linarith) (max_le (by linarith) (by linarith))
  exact max_le_max (max_le_max (by linarith) m1)
    (min_le_min (min_le_min (by linarith) (by linarith)) ht)

/-- What is used about a surface point. -/
lemma surf_facts (r : Range a p b) {X v Y u : ℝ} (h : Surf a p X v Y u) :
    a / 2 ≤ u ∧ a / 2 ≤ v ∧ a ≤ X + v ∧ a ≤ X + u ∧ a ≤ Y + v ∧ a ≤ Y + u ∧ a ≤ X + Y ∧
      X + Y ≤ 1 - p - a ∧ X + v + Y + u = 1 - p ∧ 0 ≤ X ∧ 0 ≤ Y ∧
      mf a X Y ≤ u ∧ mf a X Y ≤ v := by
  have B := r.bounds
  obtain ⟨X0, Y0, XY, S2, hu, hv⟩ := h
  set S := 1 - p - (X + Y) with hS
  set m := mf a X Y with hm
  set L := min a (S - 2 * m) with hL
  set δ := max (-L) (min L (X - Y)) with hδ
  have L0 : 0 ≤ L := le_min B.1.le (by linarith)
  have d1 : -L ≤ δ := le_max_left _ _
  have d2 : δ ≤ L := max_le (by linarith) (min_le_left _ _)
  have L2 : L ≤ S - 2 * m := min_le_right _ _
  have m1 : a / 2 ≤ m := le_max_left _ _
  have m2 : a - X ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have m3 : a - Y ≤ m := (le_max_right _ _).trans (le_max_right _ _)
  have mu : m ≤ u := by linarith
  have mv : m ≤ v := by linarith
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, XY,
    by linarith, by linarith, X0, Y0, mu, mv⟩

lemma ec_facts (r : Range a p b) {X Y u v : ℝ} (h : EC a p b X Y u v) :
    0 ≤ u ∧ 0 ≤ v ∧ a / 2 ≤ X ∧ a / 2 ≤ Y ∧ a ≤ X + Y ∧ X + v + Y + u = 1 - p := by
  have B := r.bounds
  have ab := r.ab
  have s := r.sum
  have bp := r.bp
  obtain ⟨hB, huv, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩⟩ := h
  · have : 0 ≤ u ∧ 0 ≤ v := by
      rcases h1 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> constructor <;> linarith
    exact ⟨this.1, this.2, h2, h3, by linarith, by linarith⟩
  · exact ⟨by linarith, h2, by linarith, by linarith, by linarith, by linarith⟩
  · exact ⟨h2, by linarith, by linarith, by linarith, by linarith, by linarith⟩

lemma EC.swapXY {X Y u v : ℝ} (h : EC a p b X Y u v) : EC a p b Y X u v := by
  obtain ⟨hB, huv, h | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩⟩ := h
  · exact ⟨by linarith, huv, Or.inl ⟨h.1, h.2.2, h.2.1⟩⟩
  · exact ⟨by linarith, huv, Or.inr (Or.inl ⟨h1, h2, h4, h3⟩)⟩
  · exact ⟨by linarith, huv, Or.inr (Or.inr ⟨h1, h2, h4, h3⟩)⟩

lemma EC.swapuv {X Y u v : ℝ} (h : EC a p b X Y u v) : EC a p b X Y v u := by
  obtain ⟨hB, huv, h | h | h⟩ := h
  · refine ⟨hB, by linarith, Or.inl ⟨?_, h.2⟩⟩
    rcases h.1 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    exacts [Or.inr ⟨e2, e1⟩, Or.inl ⟨e2, e1⟩]
  · exact ⟨hB, by linarith, Or.inr (Or.inr h)⟩
  · exact ⟨hB, by linarith, Or.inr (Or.inl h)⟩

/-- The symmetry `(X, u) ↔ (Y, v)`. -/
lemma InW.swap (a0 : 0 ≤ a) {X v Y u : ℝ} (h : InW a p b X v Y u) : InW a p b Y u X v := by
  rcases h with h | h
  · left
    obtain ⟨X0, Y0, XY, S2, hu, hv⟩ := h
    have es : 1 - p - (Y + X) = 1 - p - (X + Y) := by ring
    have em : mf a Y X = mf a X Y := by unfold mf; rw [max_comm (a - Y)]
    refine ⟨Y0, X0, by linarith, ?_⟩
    simp only [es, em]
    set S := 1 - p - (X + Y) with hS
    set L := min a (S - 2 * mf a X Y) with hL
    have L0 : 0 ≤ L := le_min a0 (by linarith)
    have e : max (-L) (min L (Y - X)) = - max (-L) (min L (X - Y)) := by
      rcases le_total (X - Y) (-L) with h1 | h1
      · rw [min_eq_right (by linarith : X - Y ≤ L), max_eq_left h1,
          min_eq_left (by linarith : L ≤ Y - X), max_eq_right (by linarith : -L ≤ L)]; ring
      rcases le_total (X - Y) L with h2 | h2
      · rw [min_eq_right h2, max_eq_right h1, min_eq_right (by linarith : Y - X ≤ L),
          max_eq_right (by linarith : -L ≤ Y - X)]; ring
      · rw [min_eq_left h2, max_eq_right (by linarith : -L ≤ L),
          min_eq_right (by linarith : Y - X ≤ L), max_eq_left (by linarith : Y - X ≤ -L)]
    refine ⟨S2, ?_, ?_⟩
    · rw [e, hv]; ring
    · rw [e, hu]; ring
  · exact Or.inr h.swapXY.swapuv

/-! ## Dominance on `T` -/

/-- `x` dominates `z` through a pair or a triple of `T`. -/
def Dom4 (a p b X v Y u z0 z2 z3 z4 : ℝ) : Prop :=
  (z0 < X ∧ z3 < Y ∧ X + Y ≤ a) ∨ (z0 < X ∧ z2 < v ∧ X + v ≤ a) ∨
  (z0 < X ∧ z4 < u ∧ X + u ≤ a) ∨ (z3 < Y ∧ z2 < v ∧ Y + v ≤ a) ∨
  (z3 < Y ∧ z4 < u ∧ Y + u ≤ a) ∨ (z4 < u ∧ z2 < v ∧ u + v ≤ a) ∨
  (z0 < X ∧ z2 < v ∧ z3 < Y ∧ X + v + Y ≤ 1 - b) ∨
  (z0 < X ∧ z3 < Y ∧ z4 < u ∧ X + Y + u ≤ 1 - b) ∨
  (z2 < v ∧ z3 < Y ∧ z4 < u ∧ v + Y + u ≤ b) ∨
  (z0 < X ∧ z2 < v ∧ z4 < u ∧ X + v + u ≤ b)

lemma Dom4.swap {X v Y u z0 z2 z3 z4 : ℝ} (h : Dom4 a p b X v Y u z0 z2 z3 z4) :
    Dom4 a p b Y u X v z3 z4 z0 z2 := by
  unfold Dom4 at h ⊢
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
    ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · exact Or.inl ⟨h2, h1, by linarith⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩)))
  · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩))
  · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1, by linarith⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨h3, h1, h2, by linarith⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h3, h1, by linarith⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨h2, h3, h1, by linarith⟩))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨h3, h1, h2, by linarith⟩))))))))

/-! ### Internal stability -/

/-- A pair with one of `X, Y` and one of `u, v`, against an edge or corner point. -/
lemma int_mix (r : Range a p b) {X Y u v X' Y' u' v' : ℝ} (hy : EC a p b X' Y' u' v')
    (hx : a / 2 ≤ v ∨ EC a p b X Y u v) (h1 : X' < X) (h2 : v' < v) (h3 : X + v ≤ a) : False := by
  have B := r.bounds
  have Fy := ec_facts r hy
  have s : X' + v' < a := by linarith
  have ey : v' = b - p ∧ a / 2 ≤ X' := by
    obtain ⟨hB, huv, ⟨k1, k2, k3⟩ | ⟨k1, k2, k3, k4⟩ | ⟨k1, k2, k3, k4⟩⟩ := hy
    · rcases k1 with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact ⟨e2, k2⟩
      · linarith
    · linarith
    · linarith
  obtain ⟨ev, ex⟩ := ey
  rcases hx with hx | hx
  · linarith
  obtain ⟨hB, huv, ⟨k1, k2, k3⟩ | ⟨k1, k2, k3, k4⟩ | ⟨k1, k2, k3, k4⟩⟩ := hx
  · rcases k1 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> linarith
  · linarith
  · linarith

lemma int_uv (r : Range a p b) {X v Y u X' v' Y' u' : ℝ} (hx : InW a p b X v Y u)
    (hy : InW a p b X' v' Y' u') (h1 : u' < u) (h2 : v' < v) (h3 : u + v ≤ a) : False := by
  have B := r.bounds
  rcases hy with hy | hy
  · have F := surf_facts r hy
    linarith [F.1, F.2.1]
  have sy := hy.2.1
  rcases hx with hx | hx
  · have F := surf_facts r hx
    have eu : u = a / 2 := by linarith [F.1, F.2.1]
    have ev : v = a / 2 := by linarith [F.1, F.2.1]
    obtain ⟨-, -, ⟨k1, -⟩ | ⟨k1, -⟩ | ⟨k1, -⟩⟩ := hy
    · rcases k1 with ⟨e1, -⟩ | ⟨-, e2⟩ <;> linarith
    · linarith
    · linarith
  · have := hx.2.1
    linarith

/-- The strong triple `{0,2,3}`. -/
lemma int_strong (r : Range a p b) {X v Y u X' v' Y' u' : ℝ} (hx : InW a p b X v Y u)
    (hy : InW a p b X' v' Y' u') (h0 : X' < X) (h2 : v' < v) (h3 : Y' < Y)
    (le : X + v + Y ≤ 1 - b) : False := by
  have B := r.bounds
  have tot : X + v + Y + u = 1 - p := by
    rcases hx with h | h
    · exact (surf_facts r h).2.2.2.2.2.2.2.2.1
    · exact (ec_facts r h).2.2.2.2.2
  have uh : b - p ≤ u := by linarith
  rcases hy with hy | hy
  · have F := surf_facts r hy
    rcases hx with hx | hx
    · have e1 := (surf_med B.1.le hx).1
      have e2 := (surf_med B.1.le hy).1
      rw [mul_zero, zero_add] at e1 e2
      have := med_mono (a := a) (p := p) (t := (1 - p) / 2 - X') (t' := (1 - p) / 2 - X)
        h0.le h3.le (by linarith)
      rw [← e1, ← e2] at this
      linarith
    · have vv : a / 2 < v := lt_of_le_of_lt F.2.1 h2
      obtain ⟨-, huv, ⟨k1, -⟩ | ⟨k1, -⟩ | ⟨k1, -⟩⟩ := hx
      · rcases k1 with ⟨-, e2⟩ | ⟨-, e2⟩ <;> linarith
      · linarith
      · linarith
  · rcases hx with hx | hx
    · have F := surf_facts r hx
      have := hy.1
      linarith [F.2.2.2.2.2.2.2.1]
    · have := hx.1
      have := hy.1
      linarith

/-- The weak triple `{2,3,4}`. -/
lemma int_weak (r : Range a p b) {X v Y u X' v' Y' u' : ℝ} (hx : InW a p b X v Y u)
    (hy : InW a p b X' v' Y' u') (h2 : v' < v) (h3 : Y' < Y) (h4 : u' < u)
    (le : v + Y + u ≤ b) : False := by
  have B := r.bounds
  have s := r.sum
  have ab := r.ab
  have tot : X + v + Y + u = 1 - p := by
    rcases hx with h | h
    · exact (surf_facts r h).2.2.2.2.2.2.2.2.1
    · exact (ec_facts r h).2.2.2.2.2
  have tot' : X' + v' + Y' + u' = 1 - p := by
    rcases hy with h | h
    · exact (surf_facts r h).2.2.2.2.2.2.2.2.1
    · exact (ec_facts r h).2.2.2.2.2
  have XX : X < X' := by linarith
  rcases hx with hx | hx
  · have F := surf_facts r hx
    rcases hy with hy | hy
    · have e1 := (surf_med B.1.le hx).1
      rw [mul_zero, zero_add] at e1
      have G := surf_facts r hy
      have m0 : mf a X Y = max (a / 2) (a - Y) := by
        unfold mf
        rcases le_total (a - X) (a - Y) with h | h
        · rw [max_eq_right h]
        · rw [max_eq_left h, max_eq_left (by linarith : a - X ≤ a / 2),
            max_eq_left (by linarith : a - Y ≤ a / 2)]
      have small : v = max (a / 2) (a - Y) := by
        obtain ⟨-, -, -, S2, -, hv⟩ := hx
        rw [m0] at S2 hv
        set S := 1 - p - (X + Y) with hS
        have m1 : a / 2 ≤ max (a / 2) (a - Y) := le_max_left _ _
        have Sb : S ≤ b - Y := by linarith
        have L : min a (S - 2 * max (a / 2) (a - Y)) = S - 2 * max (a / 2) (a - Y) :=
          min_eq_right (by linarith [F.2.2.2.2.2.2.2.2.2.2.1])
        rw [L] at hv
        have XY : S - 2 * max (a / 2) (a - Y) ≤ X - Y := by linarith
        rw [min_eq_left XY, max_eq_right (by linarith)] at hv
        rw [hv]; ring
      have : max (a / 2) (a - Y') ≤ v' := by
        refine le_trans ?_ G.2.2.2.2.2.2.2.2.2.2.2.2
        exact max_le_max le_rfl (le_max_right _ _)
      have : max (a / 2) (a - Y) ≤ max (a / 2) (a - Y') := max_le_max le_rfl (by linarith)
      linarith
    · linarith [(ec_facts r hy).2.2.2.1, F.1, F.2.1]
  · have sx := hx.2.1
    rcases hy with hy | hy
    · have G := surf_facts r hy
      linarith [G.1, G.2.1]
    · have := hy.2.1
      linarith

/-- `W` is internally stable in coordinates. -/
theorem int4 (r : Range a p b) {X v Y u X' v' Y' u' : ℝ} (hx : InW a p b X v Y u)
    (hy : InW a p b X' v' Y' u') : ¬ Dom4 a p b X v Y u X' v' Y' u' := by
  have B := r.bounds
  have low : ∀ {X v Y u : ℝ}, InW a p b X v Y u → a ≤ X + Y := fun h => by
    rcases h with h | h
    · exact (surf_facts r h).2.2.2.2.2.2.1
    · exact (ec_facts r h).2.2.2.2.1
  -- a pair with one of `X, Y` and one of `u, v`
  have mix : ∀ {s t s' t' : ℝ}, s' < s → t' < t → s + t ≤ a →
      (a ≤ s' + t' ∨ ∃ Z w Z' w', EC a p b s' Z' w' t' ∧ (a / 2 ≤ t ∨ EC a p b s Z w t)) → False := by
    intro s t s' t' h1 h2 h3 h
    rcases h with h | ⟨Z, w, Z', w', ey, ex⟩
    · linarith
    · exact int_mix r ey ex h1 h2 h3
  intro h
  unfold Dom4 at h
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
    ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · linarith [low hy]
  · refine mix h1 h2 h3 ?_
    rcases hy with hy | hy
    · exact Or.inl (surf_facts r hy).2.2.1
    · refine Or.inr ⟨Y, u, Y', u', hy, ?_⟩
      rcases hx with hx | hx
      exacts [Or.inl (surf_facts r hx).2.1, Or.inr hx]
  · refine mix h1 h2 h3 ?_
    rcases hy with hy | hy
    · exact Or.inl (surf_facts r hy).2.2.2.1
    · refine Or.inr ⟨Y, v, Y', v', hy.swapuv, ?_⟩
      rcases hx with hx | hx
      exacts [Or.inl (surf_facts r hx).1, Or.inr hx.swapuv]
  · refine mix h1 h2 h3 ?_
    rcases hy with hy | hy
    · exact Or.inl (surf_facts r hy).2.2.2.2.1
    · refine Or.inr ⟨X, u, X', u', hy.swapXY, ?_⟩
      rcases hx with hx | hx
      exacts [Or.inl (surf_facts r hx).2.1, Or.inr hx.swapXY]
  · refine mix h1 h2 h3 ?_
    rcases hy with hy | hy
    · exact Or.inl (surf_facts r hy).2.2.2.2.2.1
    · refine Or.inr ⟨X, v, X', v', hy.swapXY.swapuv, ?_⟩
      rcases hx with hx | hx
      exacts [Or.inl (surf_facts r hx).1, Or.inr hx.swapXY.swapuv]
  · exact int_uv r hx hy h1 h2 h3
  · exact int_strong r hx hy h1 h2 h3 h4
  · exact int_strong r (hx.swap B.1.le) (hy.swap B.1.le) h2 h3 h1 (by linarith)
  · exact int_weak r hx hy h1 h2 h3 h4
  · exact int_weak r (hx.swap B.1.le) (hy.swap B.1.le) h3 h1 h2 (by linarith)

/-! ### External stability -/

/-- Some point of `W` dominates `(z0, z2, z3, z4)`. -/
def Hit (a p b z0 z2 z3 z4 : ℝ) : Prop :=
  ∃ X v Y u, InW a p b X v Y u ∧ Dom4 a p b X v Y u z0 z2 z3 z4

lemma Hit.swap (a0 : 0 ≤ a) {z0 z2 z3 z4 : ℝ} (h : Hit a p b z0 z2 z3 z4) :
    Hit a p b z3 z4 z0 z2 := by
  obtain ⟨X, v, Y, u, hx, hd⟩ := h
  exact ⟨Y, u, X, v, hx.swap a0, hd.swap⟩

lemma surf_point (X Y : ℝ) (X0 : 0 ≤ X) (Y0 : 0 ≤ Y) (XY : a ≤ X + Y)
    (S : 2 * mf a X Y ≤ 1 - p - (X + Y)) : ∃ v u, Surf a p X v Y u :=
  ⟨_, _, X0, Y0, XY, S, rfl, rfl⟩

/-- A surface point with `S = 2m`: `u = v = m`. -/
lemma surf_tip (a0 : 0 ≤ a) (X Y w : ℝ) (X0 : 0 ≤ X) (Y0 : 0 ≤ Y) (XY : a ≤ X + Y)
    (m : mf a X Y = w) (S : 1 - p - (X + Y) = 2 * w) : Surf a p X w Y w := by
  refine ⟨X0, Y0, XY, by rw [m, S], ?_⟩
  have L : min a (1 - p - (X + Y) - 2 * mf a X Y) = 0 := by
    rw [m, S, sub_self]; exact min_eq_right a0
  have δ : ∀ d : ℝ, max (-(0:ℝ)) (min 0 d) = 0 := fun d => by
    rw [neg_zero]; exact max_eq_left (min_le_left _ _)
  intro L' δ'
  have e : δ' = 0 := by
    show max (-L') (min L' (X - Y)) = 0
    rw [show L' = 0 from L, δ]
  rw [e, S]
  constructor <;> ring

lemma face (r : Range a p b) {z0 z2 z3 z4 : ℝ} (h0 : 0 ≤ z0) (h3 : 0 ≤ z3) (s : z0 + z3 < a) :
    ∃ X v Y u, InW a p b X v Y u ∧ z0 < X ∧ z3 < Y ∧ X + Y ≤ a := by
  have B := r.bounds
  set X := z0 + (a - z0 - z3) / 2 with hX
  have m : mf a X (a - X) ≤ a :=
    max_le (by linarith) (max_le (by linarith) (by linarith))
  obtain ⟨v, u, h⟩ := surf_point (a := a) (p := p) X (a - X) (by linarith) (by linarith)
    (by linarith) (by linarith [B.2.2.2.2.2])
  exact ⟨X, v, a - X, u, Or.inl h, by linarith, by linarith, by linarith⟩

lemma med_lip (X Y t e : ℝ) (e0 : 0 ≤ e) :
    med a p X Y t - 2 * e ≤ med a p (X + e) (Y + e) (t - e) := by
  have m1 : mf a X Y - e ≤ mf a (X + e) (Y + e) := by
    have h1 : a / 2 ≤ mf a (X + e) (Y + e) := le_max_left _ _
    have h2 : a - (X + e) ≤ mf a (X + e) (Y + e) := (le_max_left _ _).trans (le_max_right _ _)
    have h3 : a - (Y + e) ≤ mf a (X + e) (Y + e) := (le_max_right _ _).trans (le_max_right _ _)
    have : mf a X Y ≤ mf a (X + e) (Y + e) + e :=
      max_le (by linarith) (max_le (by linarith) (by linarith))
    linarith
  have m2 : mf a (X + e) (Y + e) ≤ mf a X Y :=
    max_le_max le_rfl (max_le_max (by linarith) (by linarith))
  unfold med
  rw [sub_le_iff_le_add]
  refine max_le (max_le ?_ ?_) ?_
  · have := (le_max_left ((1 - p - (X + e + (Y + e)) - a) / 2) (mf a (X + e) (Y + e))).trans
      (le_max_left _ (min (min ((1 - p - (X + e + (Y + e)) + a) / 2)
        (1 - p - (X + e + (Y + e)) - mf a (X + e) (Y + e))) (t - e)))
    linarith
  · have := (le_max_right ((1 - p - (X + e + (Y + e)) - a) / 2) (mf a (X + e) (Y + e))).trans
      (le_max_left _ (min (min ((1 - p - (X + e + (Y + e)) + a) / 2)
        (1 - p - (X + e + (Y + e)) - mf a (X + e) (Y + e))) (t - e)))
    linarith
  · have key : min (min ((1 - p - (X + Y) + a) / 2) (1 - p - (X + Y) - mf a X Y)) t - 2 * e ≤
        min (min ((1 - p - (X + e + (Y + e)) + a) / 2)
          (1 - p - (X + e + (Y + e)) - mf a (X + e) (Y + e))) (t - e) := by
      refine le_min (le_min ?_ ?_) ?_
      · have := (min_le_left (min ((1 - p - (X + Y) + a) / 2) (1 - p - (X + Y) - mf a X Y)) t).trans
          (min_le_left _ _)
        linarith
      · have := (min_le_left (min ((1 - p - (X + Y) + a) / 2) (1 - p - (X + Y) - mf a X Y)) t).trans
          (min_le_right _ _)
        linarith
      · have := min_le_right (min ((1 - p - (X + Y) + a) / 2) (1 - p - (X + Y) - mf a X Y)) t
        linarith
    have := key.trans (le_max_right (max ((1 - p - (X + e + (Y + e)) - a) / 2)
      (mf a (X + e) (Y + e))) _)
    linarith

/-- External stability when one of `z0, z3` is below `a/2`. -/
lemma extA (r : Range a p b) {z0 z2 z3 z4 : ℝ} (h0 : 0 ≤ z0) (h2 : 0 ≤ z2) (h4 : 0 ≤ z4)
    (le : z0 ≤ z3) (small : z0 < a / 2) (S : z2 + z4 ≤ 2 * (a - z0))
    (tot : z0 + z2 + z3 + z4 = 1 - p) (Bz : a ≤ z0 + z3) (out : ¬ InW a p b z0 z2 z3 z4) :
    Hit a p b z0 z2 z3 z4 := by
  have B := r.bounds
  have q3 := B.2.2.2.2.2
  have twin : ∀ X, 0 ≤ X → X ≤ a / 2 → InW a p b X (a - X) (1 - p - 2 * a + X) (a - X) := by
    intro X X0 Xa
    refine Or.inl (surf_tip B.1.le X _ (a - X) X0 (by linarith) (by linarith) ?_ (by ring))
    unfold mf
    rw [max_eq_left (by linarith : a - (1 - p - 2 * a + X) ≤ a - X),
      max_eq_right (by linarith : a / 2 ≤ a - X)]
  have pick : ∀ z, z < a - z0 → ∃ X, z0 < X ∧ 0 ≤ X ∧ X ≤ a / 2 ∧ z < a - X := by
    intro z hz
    have h1 : z0 < min (a / 2) (a - z) := lt_min small (by linarith)
    have h2 := min_le_left (a / 2) (a - z)
    have h3 := min_le_right (a / 2) (a - z)
    exact ⟨(z0 + min (a / 2) (a - z)) / 2, by linarith, by linarith, by linarith, by linarith⟩
  by_cases c2 : z2 < a - z0
  · obtain ⟨X, x0, X0, Xa, xz⟩ := pick z2 c2
    exact ⟨_, _, _, _, twin X X0 Xa, Or.inr (Or.inl ⟨x0, xz, by linarith⟩)⟩
  by_cases c4 : z4 < a - z0
  · obtain ⟨X, x0, X0, Xa, xz⟩ := pick z4 c4
    exact ⟨_, _, _, _, twin X X0 Xa, Or.inr (Or.inr (Or.inl ⟨x0, xz, by linarith⟩))⟩
  refine absurd (Or.inl ?_) out
  have e2 : z2 = a - z0 := by linarith
  have e4 : z4 = a - z0 := by linarith
  rw [e2, e4]
  refine surf_tip B.1.le z0 z3 (a - z0) h0 (by linarith) Bz ?_ (by linarith)
  unfold mf
  rw [max_eq_left (by linarith : a - z3 ≤ a - z0), max_eq_right (by linarith : a / 2 ≤ a - z0)]

/-- External stability when `z0, z3 ≥ a/2` and `z2 < a/2 ≤ z4`. -/
lemma extB (r : Range a p b) {z0 z2 z3 z4 : ℝ} (h2 : 0 ≤ z2) (z0a : a / 2 ≤ z0)
    (z3a : a / 2 ≤ z3) (c2 : z2 < a / 2) (c4 : a / 2 ≤ z4) (S : z2 + z4 ≤ a)
    (tot : z0 + z2 + z3 + z4 = 1 - p) (out : ¬ InW a p b z0 z2 z3 z4) : Hit a p b z0 z2 z3 z4 := by
  have B := r.bounds
  have q3 := B.2.2.2.2.2
  have ab := r.ab
  have s := r.sum
  have Bs : 2 * a ≤ 1 - a / 2 - b := by linarith [B.2.1]
  by_cases c : z0 + z3 < 1 - a / 2 - b
  · set X := z0 + (1 - a / 2 - b - z0 - z3) / 2 with hX
    have e : EC a p b X (1 - a / 2 - b - X) (b - p) (a / 2) :=
      ⟨by ring, by ring, Or.inl ⟨Or.inr ⟨rfl, rfl⟩, by linarith, by linarith⟩⟩
    refine ⟨X, a / 2, 1 - a / 2 - b - X, b - p, Or.inr e, ?_⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨by linarith, c2, by linarith, by linarith⟩))))))
  by_cases c' : z2 + z4 < a / 2 + (b - p)
  · have m1 : z2 < min (b - p) (a / 2 + (b - p) - z4) := lt_min (by linarith) (by linarith)
    have m2 := min_le_left (b - p) (a / 2 + (b - p) - z4)
    have m3 := min_le_right (b - p) (a / 2 + (b - p) - z4)
    set w := (z2 + min (b - p) (a / 2 + (b - p) - z4)) / 2 with hw
    have e : EC a p b ((1 - a / 2 - b) / 2) ((1 - a / 2 - b) / 2) (a / 2 + (b - p) - w) w :=
      ⟨by ring, by ring, Or.inr (Or.inl ⟨by linarith, by linarith, by linarith, by linarith⟩)⟩
    refine ⟨_, w, _, _, Or.inr e, ?_⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨by linarith, by linarith, by linarith [B.2.2.2.1]⟩)))))
  have eS : z2 + z4 = a / 2 + (b - p) := by linarith
  have eB : z0 + z3 = 1 - a / 2 - b := by linarith
  have z2h : z2 ≤ b - p := by linarith
  rcases z2h.eq_or_lt with e | lt
  · refine absurd (Or.inr ⟨eB, by linarith, Or.inl ⟨Or.inl ⟨by linarith, e⟩, z0a, z3a⟩⟩) out
  have one : z0 + z2 < a ∨ z3 + z2 < a := by
    by_contra h
    rw [not_or, not_lt, not_lt] at h
    exact out (Or.inr ⟨eB, by linarith,
      Or.inr (Or.inl ⟨c4, h2, by linarith [h.1], by linarith [h.2]⟩)⟩)
  have pick : ∀ z, z + z2 < a → ∃ w, z2 < w ∧ w ≤ b - p ∧ w < a - z := by
    intro z hz
    have m1 : z2 < min (b - p) (a - z) := lt_min lt (by linarith)
    have m2 := min_le_left (b - p) (a - z)
    have m3 := min_le_right (b - p) (a - z)
    exact ⟨(z2 + min (b - p) (a - z)) / 2, by linarith, by linarith, by linarith⟩
  have h_lt := B.2.2.2.1
  rcases one with o | o
  · obtain ⟨w, w2, wh, wz⟩ := pick z0 o
    have e : EC a p b (a - w) (1 - a / 2 - b - (a - w)) (a / 2 + (b - p) - w) w :=
      ⟨by ring, by ring, Or.inr (Or.inl ⟨by linarith, by linarith, by linarith, by linarith⟩)⟩
    exact ⟨_, w, _, _, Or.inr e, Or.inr (Or.inl ⟨by linarith, w2, by linarith⟩)⟩
  · obtain ⟨w, w2, wh, wz⟩ := pick z3 o
    have e : EC a p b (1 - a / 2 - b - (a - w)) (a - w) (a / 2 + (b - p) - w) w :=
      ⟨by ring, by ring, Or.inr (Or.inl ⟨by linarith, by linarith, by linarith, by linarith⟩)⟩
    exact ⟨_, w, _, _, Or.inr e,
      Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, w2, by linarith⟩)))⟩

/-- **External stability** of `W` for the reduced game, in coordinates. -/
theorem ext4 (r : Range a p b) {z0 z2 z3 z4 : ℝ} (h0 : 0 ≤ z0) (h2 : 0 ≤ z2) (h3 : 0 ≤ z3)
    (h4 : 0 ≤ z4) (tot : z0 + z2 + z3 + z4 = 1 - p) (out : ¬ InW a p b z0 z2 z3 z4) :
    Hit a p b z0 z2 z3 z4 := by
  have B := r.bounds
  have a0 := B.1.le
  have q3 := B.2.2.2.2.2
  have out' : ¬ InW a p b z3 z4 z0 z2 := fun h => out (h.swap a0)
  by_cases f : z0 + z3 < a
  · obtain ⟨X, v, Y, u, hx, k1, k2, k3⟩ := face (z2 := z2) (z4 := z4) r h0 h3 f
    exact ⟨X, v, Y, u, hx, Or.inl ⟨k1, k2, k3⟩⟩
  have Bz : a ≤ z0 + z3 := not_lt.1 f
  have m1 : a / 2 ≤ mf a z0 z3 := le_max_left _ _
  have m2 : a - z0 ≤ mf a z0 z3 := (le_max_left _ _).trans (le_max_right _ _)
  have m3 : a - z3 ≤ mf a z0 z3 := (le_max_right _ _).trans (le_max_right _ _)
  by_cases c : 2 * mf a z0 z3 < z2 + z4
  · have eS : 1 - p - (z0 + z3) = z2 + z4 := by linarith
    obtain ⟨V, U, h⟩ := surf_point (a := a) (p := p) z0 z3 h0 h3 Bz (by rw [eS]; exact c.le)
    have F := surf_facts r h
    have VU : V + U = z2 + z4 := by linarith [F.2.2.2.2.2.2.2.2.1]
    have eV := (surf_med a0 h).1
    rw [mul_zero, zero_add] at eV
    have eU := (surf_med a0 h).2
    have ne : z2 < V ∨ z4 < U := by
      by_contra k
      rw [not_or, not_lt, not_lt] at k
      have e2 : z2 = V := by linarith
      have e4 : z4 = U := by linarith
      exact out (Or.inl (e2 ▸ e4 ▸ h))
    have move : ∀ g, 0 < g → ∃ e, 0 < e ∧ 3 * e ≤ g ∧ ∃ V' U',
        Surf a p (z0 + e) V' (z3 + e) U' := by
      intro g g0
      have e0 : 0 < min (g / 3) ((z2 + z4 - 2 * mf a z0 z3) / 3) :=
        lt_min (by linarith) (by linarith)
      have e1 := min_le_left (g / 3) ((z2 + z4 - 2 * mf a z0 z3) / 3)
      have e2 := min_le_right (g / 3) ((z2 + z4 - 2 * mf a z0 z3) / 3)
      set e := min (g / 3) ((z2 + z4 - 2 * mf a z0 z3) / 3)
      have mm : mf a (z0 + e) (z3 + e) ≤ mf a z0 z3 :=
        max_le_max le_rfl (max_le_max (by linarith) (by linarith))
      exact ⟨e, e0, by linarith, surf_point _ _ (by linarith) (by linarith) (by linarith)
        (by linarith)⟩
    have h_lt := B.2.2.2.1
    rcases ne with k | k
    · obtain ⟨e, e0, eg, V', U', h'⟩ := move (V - z2) (by linarith)
      have G := surf_facts r h'
      have eV' := (surf_med a0 h').1
      rw [mul_zero, zero_add] at eV'
      have L := med_lip (a := a) (p := p) z0 z3 ((1 - p) / 2 - z0) e e0.le
      rw [show (1 - p) / 2 - z0 - e = (1 - p) / 2 - (z0 + e) by ring, ← eV, ← eV'] at L
      refine ⟨_, _, _, _, Or.inl h', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by linarith, by linarith, by linarith, ?_⟩))))))⟩
      linarith [G.1, G.2.2.2.2.2.2.2.2.1]
    · obtain ⟨e, e0, eg, V', U', h'⟩ := move (U - z4) (by linarith)
      have G := surf_facts r h'
      have eU' := (surf_med a0 h').2
      have L := med_lip (a := a) (p := p) z0 z3 ((1 - p) / 2 - z3) e e0.le
      rw [show (1 - p) / 2 - z3 - e = (1 - p) / 2 - (z3 + e) by ring, ← eU, ← eU'] at L
      refine ⟨_, _, _, _, Or.inl h', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by linarith, by linarith, by linarith, ?_⟩)))))))⟩
      linarith [G.2.1, G.2.2.2.2.2.2.2.2.1]
  have Sm : z2 + z4 ≤ 2 * mf a z0 z3 := not_lt.1 c
  by_cases d : z0 < a / 2 ∨ z3 < a / 2
  · rcases le_total z0 z3 with le | le
    · have s0 : z0 < a / 2 := by rcases d with d | d <;> linarith
      have m : mf a z0 z3 = a - z0 := by
        unfold mf
        rw [max_eq_left (by linarith : a - z3 ≤ a - z0),
          max_eq_right (by linarith : a / 2 ≤ a - z0)]
      exact extA r h0 h2 h4 le s0 (by rw [← m]; exact Sm) tot Bz out
    · have s3 : z3 < a / 2 := by rcases d with d | d <;> linarith
      have m : mf a z0 z3 = a - z3 := by
        unfold mf
        rw [max_eq_right (by linarith : a - z0 ≤ a - z3),
          max_eq_right (by linarith : a / 2 ≤ a - z3)]
      exact (extA r h3 h4 h2 le s3 (by rw [← m, add_comm]; exact Sm) (by linarith) (by linarith)
        out').swap a0
  rw [not_or, not_lt, not_lt] at d
  have m : mf a z0 z3 = a / 2 := by
    unfold mf
    exact max_eq_left (max_le (by linarith) (by linarith))
  have Sa : z2 + z4 ≤ a := by linarith
  by_cases c2 : z2 < a / 2
  · by_cases c4 : z4 < a / 2
    · have h : Surf a p ((1 - p - a) / 2) (a / 2) ((1 - p - a) / 2) (a / 2) := by
        refine surf_tip a0 _ _ _ (by linarith) (by linarith) (by linarith) ?_ (by ring)
        unfold mf
        exact max_eq_left (max_le (by linarith) (by linarith))
      exact ⟨_, _, _, _, Or.inl h, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨c4, c2, by linarith⟩)))))⟩
    · exact extB r h2 d.1 d.2 c2 (not_lt.1 c4) Sa tot out
  · by_cases c4 : z4 < a / 2
    · exact (extB r h4 d.2 d.1 c4 (not_lt.1 c2) (by linarith) (by linarith) out').swap a0
    · have e2 : z2 = a / 2 := by linarith
      have e4 : z4 = a / 2 := by linarith
      refine absurd (Or.inl ?_) out
      rw [e2, e4]
      exact surf_tip a0 _ _ _ h0 h3 Bz m (by linarith)

/-! ### Underpaid points -/

/-- What beats an imputation underpaying player `1`. -/
def Under4 (a p b X v Y u z0 z2 z3 z4 : ℝ) : Prop :=
  (z0 < X ∧ z3 < Y ∧ X + Y ≤ a) ∨ (z0 < X ∧ z4 < u ∧ X + u ≤ 1 - p - b) ∨
  (z3 < Y ∧ z2 < v ∧ Y + v ≤ 1 - p - b)

/-- The curve `Y = 0` of the surface. -/
lemma curve (r : Range a p b) {z0 z4 : ℝ} (k1 : z0 < 1 - p - a - 2 * b) (k2 : z4 < (1 - p) / 2)
    (k3 : z0 + 2 * z4 < 1 - p + a) :
    ∃ X v u, InW a p b X v 0 u ∧ z0 < X ∧ z4 < u ∧ X + u ≤ 1 - p - b := by
  have B := r.bounds
  have ab := r.ab
  have s := r.sum
  have h1 : a ≤ 1 - p - a - 2 * b := by linarith [B.2.1]
  have lo : max z0 a ≤ min (1 - p - a - 2 * b) (1 - p + a - 2 * z4) :=
    max_le (le_min k1.le (by linarith)) (le_min h1 (by linarith))
  have lo' : max z0 a < 1 - p + a - 2 * z4 := max_lt (by linarith) (by linarith)
  have m1 := min_le_left (1 - p - a - 2 * b) (1 - p + a - 2 * z4)
  have m2 := min_le_right (1 - p - a - 2 * b) (1 - p + a - 2 * z4)
  have n1 := le_max_left z0 a
  have n2 := le_max_right z0 a
  set X := (max z0 a + min (1 - p - a - 2 * b) (1 - p + a - 2 * z4)) / 2 with hX
  have Xa : a ≤ X := by linarith
  have Xq : X ≤ 1 - p - a - 2 * b := by linarith
  have zX : z0 < X := by
    rcases lt_or_ge z0 a with h | h
    · linarith
    · have : max z0 a = z0 := max_eq_left h
      have : z0 < min (1 - p - a - 2 * b) (1 - p + a - 2 * z4) := lt_min k1 (by linarith)
      linarith
  have m : mf a X 0 = a := by
    unfold mf
    rw [sub_zero, max_eq_right (by linarith : a - X ≤ a), max_eq_right (by linarith : a / 2 ≤ a)]
  have h : Surf a p X ((1 - p - X - a) / 2) 0 ((1 - p - X + a) / 2) := by
    refine ⟨by linarith, le_rfl, by linarith, by rw [m]; linarith, ?_⟩
    have L : min a (1 - p - (X + 0) - 2 * mf a X 0) = a := by
      rw [m]; exact min_eq_left (by linarith [B.2.2.2.2.1])
    have δ : max (-a) (min a (X - 0)) = a := by
      rw [sub_zero, min_eq_left Xa, max_eq_right (by linarith : -a ≤ a)]
    simp only [L, δ]
    constructor <;> ring
  exact ⟨X, _, _, Or.inl h, zX, by linarith, by linarith⟩

theorem under4 (r : Range a p b) {z0 z2 z3 z4 : ℝ} (h0 : 0 ≤ z0) (h2 : 0 ≤ z2) (h3 : 0 ≤ z3)
    (h4 : 0 ≤ z4) (lo : 1 - p < z0 + z2 + z3 + z4) (hi : z0 + z2 + z3 + z4 ≤ 1) :
    ∃ X v Y u, InW a p b X v Y u ∧ Under4 a p b X v Y u z0 z2 z3 z4 := by
  have B := r.bounds
  have pa := r.pa
  have ab := r.ab
  have s := r.sum
  by_cases f : z0 + z3 < a
  · obtain ⟨X, v, Y, u, hx, k1, k2, k3⟩ := face (z2 := z2) (z4 := z4) r h0 h3 f
    exact ⟨X, v, Y, u, hx, Or.inl ⟨k1, k2, k3⟩⟩
  have Bz : a ≤ z0 + z3 := not_lt.1 f
  by_cases c0 : z0 < 1 - p - a - 2 * b ∧ z4 < (1 - p) / 2 ∧ z0 + 2 * z4 < 1 - p + a
  · obtain ⟨X, v, u, hx, k1, k2, k3⟩ := curve r c0.1 c0.2.1 c0.2.2
    exact ⟨X, v, 0, u, hx, Or.inr (Or.inl ⟨k1, k2, k3⟩)⟩
  by_cases c3 : z3 < 1 - p - a - 2 * b ∧ z2 < (1 - p) / 2 ∧ z3 + 2 * z2 < 1 - p + a
  · obtain ⟨Y, u, v, hx, k1, k2, k3⟩ := curve r c3.1 c3.2.1 c3.2.2
    exact ⟨0, v, Y, u, hx.swap B.1.le, Or.inr (Or.inr ⟨k1, k2, k3⟩)⟩
  have n0 : 1 - p - a - 2 * b ≤ z0 ∨ (1 - p) / 2 ≤ z4 ∨ 1 - p + a ≤ z0 + 2 * z4 := by
    by_contra h
    simp only [not_or, not_le] at h
    exact c0 h
  have n3 : 1 - p - a - 2 * b ≤ z3 ∨ (1 - p) / 2 ≤ z2 ∨ 1 - p + a ≤ z3 + 2 * z2 := by
    by_contra h
    simp only [not_or, not_le] at h
    exact c3 h
  exfalso
  rcases n0 with k | k | k <;> rcases n3 with l | l | l <;> linarith [B.1, B.2.1]

/-! ## The game, `w`, and Theorem 5 -/

abbrev T : Finset (Fin 6) := {0, 2, 3, 4}

def t0 : T := ⟨0, by decide⟩
def t2 : T := ⟨2, by decide⟩
def t3 : T := ⟨3, by decide⟩
def t4 : T := ⟨4, by decide⟩

def c (p : ℝ) : Fin 6 → ℝ := fun i => if i = 1 then p else 0

noncomputable abbrev w (a p b : ℝ) : Finset T → ℝ := restrict (v a p b) T

/-- `W`. -/
def WW (a p b : ℝ) : Set (T → ℝ) := {x | InW a p b (x t0) (x t2) (x t3) (x t4)}

def pack (X v Y u : ℝ) : T → ℝ :=
  fun i => if i.1 = 0 then X else if i.1 = 2 then v else if i.1 = 3 then Y else u

lemma pack0 (X v Y u : ℝ) : pack X v Y u t0 = X := rfl
lemma pack2 (X v Y u : ℝ) : pack X v Y u t2 = v := rfl
lemma pack3 (X v Y u : ℝ) : pack X v Y u t3 = Y := rfl
lemma pack4 (X v Y u : ℝ) : pack X v Y u t4 = u := rfl

lemma pack_mem {X v Y u : ℝ} (h : InW a p b X v Y u) : pack X v Y u ∈ WW a p b := h

lemma univT : (univ : Finset T) = {t0, t2, t3, t4} := by decide

lemma sumT (x : T → ℝ) : ∑ i, x i = x t0 + x t2 + x t3 + x t4 := by
  rw [univT, sum_insert (by decide), sum_insert (by decide), sum_pair (by decide)]
  ring

lemma allT : ∀ S : Finset T, S = ∅ ∨ S = {t0} ∨ S = {t2} ∨ S = {t3} ∨ S = {t4} ∨
    S = {t0, t3} ∨ S = {t0, t2} ∨ S = {t0, t4} ∨ S = {t3, t2} ∨ S = {t3, t4} ∨ S = {t4, t2} ∨
    S = {t0, t2, t3} ∨ S = {t0, t3, t4} ∨ S = {t2, t3, t4} ∨ S = {t0, t2, t4} ∨ S = univ := by
  decide

lemma wv (S : Finset T) (n : ℕ) (h : kind (S.map (Function.Embedding.subtype _)) = n) :
    w a p b S = val a p b n := by unfold w restrict v; rw [h]

lemma w_univ : w a p b univ = 1 - p := wv _ 6 (by decide)
lemma w_single (i : T) : w a p b {i} = 0 := by
  unfold w restrict; rw [map_singleton]; exact zeroNormalised _

lemma InW.imp (r : Range a p b) {X v Y u : ℝ} (h : InW a p b X v Y u) :
    0 ≤ X ∧ 0 ≤ v ∧ 0 ≤ Y ∧ 0 ≤ u ∧ X + v + Y + u = 1 - p := by
  have B := r.bounds
  rcases h with h | h
  · have F := surf_facts r h
    exact ⟨F.2.2.2.2.2.2.2.2.2.1, by linarith [F.2.1], F.2.2.2.2.2.2.2.2.2.2.1,
      by linarith [F.1], F.2.2.2.2.2.2.2.2.1⟩
  · have F := ec_facts r h
    exact ⟨by linarith [F.2.2.1], F.2.1, by linarith [F.2.2.2.1], F.1, F.2.2.2.2.2⟩

lemma imp_iff (z : T → ℝ) : z ∈ imputations (w a p b) ↔
    z t0 + z t2 + z t3 + z t4 = 1 - p ∧ ∀ i, 0 ≤ z i := by
  unfold imputations
  rw [Set.mem_setOf_eq, sumT, w_univ]
  simp only [w_single]

/-- **`W` is stable for the reduced game.** -/
theorem W_stable (r : Range a p b) : IsStable (w a p b) (WW a p b) := by
  refine isStable_of (fun x hx => ?_) (fun x hx y hy => ?_) (fun z hz out => ?_)
  · have h := InW.imp r hx
    refine (imp_iff x).2 ⟨h.2.2.2.2, fun i => ?_⟩
    have : i ∈ (univ : Finset T) := mem_univ i
    rw [univT] at this
    simp only [mem_insert, mem_singleton] at this
    rcases this with rfl | rfl | rfl | rfl
    exacts [h.1, h.2.1, h.2.2.1, h.2.2.2.1]
  · rintro ⟨S, ne, le, lt⟩
    have hX := InW.imp r hx
    have hY := InW.imp r hy
    have I := int4 r hx hy
    unfold Dom4 at I
    simp only [not_or] at I
    obtain ⟨I1, I2, I3, I4, I5, I6, I7, I8, I9, I10⟩ := I
    rcases allT S with e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e <;> subst e
    · exact not_nonempty_empty ne
    · rw [w_single, sum_singleton] at le
      linarith [lt t0 (mem_singleton_self _), hY.1]
    · rw [w_single, sum_singleton] at le
      linarith [lt t2 (mem_singleton_self _), hY.2.1]
    · rw [w_single, sum_singleton] at le
      linarith [lt t3 (mem_singleton_self _), hY.2.2.1]
    · rw [w_single, sum_singleton] at le
      linarith [lt t4 (mem_singleton_self _), hY.2.2.2.1]
    · rw [sum_pair (by decide), wv _ 1 (by decide)] at le
      exact I1 ⟨lt t0 (by decide), lt t3 (by decide), le⟩
    · rw [sum_pair (by decide), wv _ 1 (by decide)] at le
      exact I2 ⟨lt t0 (by decide), lt t2 (by decide), le⟩
    · rw [sum_pair (by decide), wv _ 1 (by decide)] at le
      exact I3 ⟨lt t0 (by decide), lt t4 (by decide), le⟩
    · rw [sum_pair (by decide), wv _ 1 (by decide)] at le
      exact I4 ⟨lt t3 (by decide), lt t2 (by decide), le⟩
    · rw [sum_pair (by decide), wv _ 1 (by decide)] at le
      exact I5 ⟨lt t3 (by decide), lt t4 (by decide), le⟩
    · rw [sum_pair (by decide), wv _ 1 (by decide)] at le
      exact I6 ⟨lt t4 (by decide), lt t2 (by decide), le⟩
    · rw [sum_insert (by decide), sum_pair (by decide), wv _ 4 (by decide), ← add_assoc] at le
      exact I7 ⟨lt t0 (by decide), lt t2 (by decide), lt t3 (by decide), le⟩
    · rw [sum_insert (by decide), sum_pair (by decide), wv _ 4 (by decide), ← add_assoc] at le
      exact I8 ⟨lt t0 (by decide), lt t3 (by decide), lt t4 (by decide), le⟩
    · rw [sum_insert (by decide), sum_pair (by decide), wv _ 3 (by decide), ← add_assoc] at le
      exact I9 ⟨lt t2 (by decide), lt t3 (by decide), lt t4 (by decide), le⟩
    · rw [sum_insert (by decide), sum_pair (by decide), wv _ 3 (by decide), ← add_assoc] at le
      exact I10 ⟨lt t0 (by decide), lt t2 (by decide), lt t4 (by decide), le⟩
    · rw [sumT, w_univ] at le
      have m : ∀ i : T, y i < x i := fun i => lt i (mem_univ i)
      linarith [m t0, m t2, m t3, m t4, hY.2.2.2.2]
  · obtain ⟨tot, z0⟩ := (imp_iff z).1 hz
    obtain ⟨X, v, Y, u, hx, hd⟩ := ext4 r (z0 t0) (z0 t2) (z0 t3) (z0 t4) tot out
    refine ⟨pack X v Y u, pack_mem hx, ?_⟩
    have two : ∀ s t : T, s ≠ t → z s < pack X v Y u s → z t < pack X v Y u t →
        pack X v Y u s + pack X v Y u t ≤ a → kind (({s, t} : Finset T).map
          (Function.Embedding.subtype _)) = 1 → Dominates (w a p b) (pack X v Y u) z := by
      intro s t st h1 h2 le k
      refine ⟨{s, t}, insert_nonempty _ _, ?_, fun i hi => ?_⟩
      · rw [sum_pair st, wv _ 1 k]; exact le
      · rcases mem_insert.1 hi with rfl | hi
        · exact h1
        · rw [mem_singleton.1 hi]; exact h2
    have three : ∀ s t o : T, s ≠ t → s ≠ o → t ≠ o → z s < pack X v Y u s →
        z t < pack X v Y u t → z o < pack X v Y u o → ∀ n,
        pack X v Y u s + pack X v Y u t + pack X v Y u o ≤ val a p b n →
        kind (({s, t, o} : Finset T).map (Function.Embedding.subtype _)) = n →
        Dominates (w a p b) (pack X v Y u) z := by
      intro s t o st so ot h1 h2 h3 n le k
      refine ⟨{s, t, o}, insert_nonempty _ _, ?_, fun i hi => ?_⟩
      · rw [sum_insert (by simp [st, so]), sum_pair ot, wv _ n k, ← add_assoc]; exact le
      · rcases mem_insert.1 hi with rfl | hi
        · exact h1
        rcases mem_insert.1 hi with rfl | hi
        · exact h2
        · rw [mem_singleton.1 hi]; exact h3
    unfold Dom4 at hd
    rcases hd with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
      ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · exact two t0 t3 (by decide) h1 h2 h3 (by decide)
    · exact two t0 t2 (by decide) h1 h2 h3 (by decide)
    · exact two t0 t4 (by decide) h1 h2 h3 (by decide)
    · exact two t3 t2 (by decide) h1 h2 h3 (by decide)
    · exact two t3 t4 (by decide) h1 h2 h3 (by decide)
    · exact two t4 t2 (by decide) h1 h2 h3 (by decide)
    · exact three t0 t2 t3 (by decide) (by decide) (by decide) h1 h2 h3 4 h4 (by decide)
    · exact three t0 t3 t4 (by decide) (by decide) (by decide) h1 h2 h3 4 h4 (by decide)
    · exact three t2 t3 t4 (by decide) (by decide) (by decide) h1 h2 h3 3 h4 (by decide)
    · exact three t0 t2 t4 (by decide) (by decide) (by decide) h1 h2 h3 3 h4 (by decide)

/-- **Theorem 5**: `{x_1 = p, x_5 = 0} × W` is stable. -/
theorem theorem5 (r : Range a p b) :
    IsStable (v a p b) (Product.lifted T (c p) (WW a p b)) := by
  have B := r.bounds
  have p0 : 0 ≤ p := by linarith [B.1, B.2.1]
  have compl : (T)ᶜ = ({1, 5} : Finset (Fin 6)) := by decide
  have vuniv : v a p b univ = 1 := by unfold v; rw [n_univ]; rfl
  have qT : Product.q (v a p b) T (c p) = 1 - p := by
    unfold Product.q
    rw [vuniv, compl, sum_pair (by decide)]
    simp [c, show (5 : Fin 6) ≠ 1 by decide]
  have vT : v a p b T = 1 - p := by
    unfold v; rw [show kind T = 6 by decide]; rfl
  have mapT : (univ : Finset T).map (Function.Embedding.subtype _) = T := by decide
  have subw : Product.sub (v a p b) T (c p) = w a p b := by
    funext P
    unfold Product.sub
    split_ifs with h
    · rw [qT, h, w_univ]
    · rfl
  refine Trap.stable_of_dominating (v a p b) T (c p) zeroNormalised ⟨0, by decide⟩
    (fun d _ => by unfold c; split_ifs; exacts [p0, le_rfl])
    (by rw [qT]; linarith [B.2.2.2.2.2, B.1]) (by rw [qT, vT]) (WW a p b)
    (by rw [subw]; exact W_stable r) ?_
  intro y hy une zq zle
  have y0 : ∀ i, 0 ≤ y i := fun i => by
    have := hy.2 i; rwa [zeroNormalised] at this
  have under_eq : CoreAlone.under T (c p) y = {1} := by
    have sub1 : CoreAlone.under T (c p) y ⊆ {1} := fun i hi => by
      rw [CoreAlone.under, mem_filter, compl, mem_insert, mem_singleton] at hi
      rcases hi with ⟨rfl | rfl, lt⟩
      · exact mem_singleton_self _
      · simp [c, show (5 : Fin 6) ≠ 1 by decide] at lt
        exact absurd lt (not_lt.2 (y0 _))
    exact (subset_singleton_iff.1 sub1).resolve_left une.ne_empty
  have y1 : y 1 < p := by
    have : (1 : Fin 6) ∈ CoreAlone.under T (c p) y := under_eq ▸ mem_singleton_self _
    rw [CoreAlone.under, mem_filter] at this
    simpa [c] using this.2
  have sy : ∑ i ∈ T, y i = y 0 + y 2 + y 3 + y 4 := by
    rw [show T = ({0, 2, 3, 4} : Finset (Fin 6)) from rfl, sum_insert (by decide),
      sum_insert (by decide), sum_pair (by decide)]
    ring
  rw [qT, sy] at zq
  rw [qT, sy, under_eq, sum_singleton, show c p 1 = p from rfl] at zle
  obtain ⟨X, v', Y, u, hx, hd⟩ := under4 r (y0 0) (y0 2) (y0 3) (y0 4) zq (by linarith)
  refine ⟨pack X v' Y u, pack_mem hx, ?_⟩
  set x := CoreAlone.point T (c p) (pack X v' Y u) with hxp
  have x0 : x 0 = X := rfl
  have x1 : x 1 = p := rfl
  have x2 : x 2 = v' := rfl
  have x3 : x 3 = Y := rfl
  have x4 : x 4 = u := rfl
  have val1 : v a p b {0, 3} = a := by
    unfold v; rw [show kind ({0, 3} : Finset (Fin 6)) = 1 by decide]; rfl
  have val4 : v a p b {1, 0, 4} = 1 - b := by
    unfold v; rw [show kind ({1, 0, 4} : Finset (Fin 6)) = 4 by decide]; rfl
  have val3 : v a p b {1, 3, 2} = 1 - b := by
    unfold v; rw [show kind ({1, 3, 2} : Finset (Fin 6)) = 4 by decide]; rfl
  rcases hd with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · refine ⟨{0, 3}, insert_nonempty _ _, ?_, fun i hi => ?_⟩
    · rw [sum_pair (by decide), x0, x3, val1]; exact h3
    · rcases mem_insert.1 hi with rfl | hi
      · rwa [x0]
      · rw [mem_singleton.1 hi, x3]; exact h2
  · refine ⟨{1, 0, 4}, insert_nonempty _ _, ?_, fun i hi => ?_⟩
    · rw [sum_insert (by decide), sum_pair (by decide), x0, x1, x4, val4]; linarith
    · rcases mem_insert.1 hi with rfl | hi
      · rwa [x1]
      rcases mem_insert.1 hi with rfl | hi
      · rwa [x0]
      · rw [mem_singleton.1 hi, x4]; exact h2
  · refine ⟨{1, 3, 2}, insert_nonempty _ _, ?_, fun i hi => ?_⟩
    · rw [sum_insert (by decide), sum_pair (by decide), x1, x2, x3, val3]; linarith
    · rcases mem_insert.1 hi with rfl | hi
      · rwa [x1]
      rcases mem_insert.1 hi with rfl | hi
      · rwa [x3]
      · rw [mem_singleton.1 hi, x2]; exact h2

/-- The family: superadditive, constant-sum, zero-normalised, solvable. -/
theorem solvable (r : Range a p b) : Superadditive (v a p b) ∧ ConstantSum (v a p b) ∧
    ZeroNormalised (v a p b) ∧ Solvable (v a p b) :=
  ⟨superadditive r, constantSum, zeroNormalised, _, theorem5 r⟩

/-- The numerical member. -/
theorem member : Range (1 / 10) (96 / 1000) (115 / 1000) ∧
    Solvable (v (1 / 10) (96 / 1000) (115 / 1000)) := by
  have r : Range (1 / 10) (96 / 1000) (115 / 1000) := by
    constructor <;> norm_num
  exact ⟨r, (solvable r).2.2.2⟩

end VNM.NearEqual

#print axioms VNM.NearEqual.W_stable
#print axioms VNM.NearEqual.theorem5
#print axioms VNM.NearEqual.solvable
#print axioms VNM.NearEqual.member
