import StableSets

/-!
THEOREM-E.md: an explicit stable set for four-player games with one violated inequality and a wide
margin `κ ≥ δ`. Players `0,1,2,3` here are `1,2,3,4` of the text; the violated pair is `{0,1}` at
player `0`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Finset

namespace VNM.TheoremE

variable (v : Finset (Fin 4) → ℝ)

/-- `m i = v N - v (N - i)`. -/
def m (i : Fin 4) : ℝ := v univ - v (univ.erase i)

def δ : ℝ := v {0, 1} - m v 0

def κ : ℝ := v univ - m v 2 - m v 3 - v {0, 1}

/-- The hypotheses of Theorem E. -/
structure Hyp : Prop where
  zero : ∀ i, v {i} = 0
  sa : Superadditive v
  e : v univ ≤ m v 0 + m v 1 + m v 2 + m v 3
  a : ∀ k l, k ≠ l → ¬ (k = 0 ∧ l = 1) → v {k, l} ≤ m v k
  δpos : 0 < δ v
  wide : δ v ≤ κ v

/-- Payoffs. -/
def Imp (x : Fin 4 → ℝ) : Prop := (∀ i, 0 ≤ x i) ∧ x 0 + x 1 + x 2 + x 3 = v univ

def Pairs (x : Fin 4 → ℝ) : Prop :=
  v {0, 1} ≤ x 0 + x 1 ∧ v {0, 2} ≤ x 0 + x 2 ∧ v {0, 3} ≤ x 0 + x 3 ∧
  v {1, 2} ≤ x 1 + x 2 ∧ v {1, 3} ≤ x 1 + x 3 ∧ v {2, 3} ≤ x 2 + x 3

/-- The core. -/
def C (x : Fin 4 → ℝ) : Prop :=
  Imp v x ∧ (x 0 ≤ m v 0 ∧ x 1 ≤ m v 1 ∧ x 2 ≤ m v 2 ∧ x 3 ≤ m v 3) ∧ Pairs v x

/-- The equal-excess pieces. -/
def Pi (x : Fin 4 → ℝ) : Prop :=
  Imp v x ∧ Pairs v x ∧ ∃ i j k l : Fin 4, i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l ∧
    x i - m v i = x j - m v j ∧ 0 ≤ x i - m v i ∧ x k ≤ m v k ∧ x l ≤ m v l

/-- The extra segment. -/
def G (x : Fin 4 → ℝ) : Prop :=
  Imp v x ∧ ∃ α, 0 ≤ α ∧ 2 * α ≤ κ v + δ v ∧ x 0 = m v 0 ∧ x 1 = κ v + δ v - 2 * α ∧
    x 2 = m v 2 + α ∧ x 3 = m v 3 + α

/-- The set of Theorem E. -/
def W : Set (Fin 4 → ℝ) := {x | C v x ∨ Pi v x ∨ G v x}

/-- Domination through a pair or a triple. -/
def Dom (x y : Fin 4 → ℝ) : Prop :=
  (y 0 < x 0 ∧ y 1 < x 1 ∧ x 0 + x 1 ≤ v {0, 1}) ∨
  (y 0 < x 0 ∧ y 2 < x 2 ∧ x 0 + x 2 ≤ v {0, 2}) ∨
  (y 0 < x 0 ∧ y 3 < x 3 ∧ x 0 + x 3 ≤ v {0, 3}) ∨
  (y 1 < x 1 ∧ y 2 < x 2 ∧ x 1 + x 2 ≤ v {1, 2}) ∨
  (y 1 < x 1 ∧ y 3 < x 3 ∧ x 1 + x 3 ≤ v {1, 3}) ∨
  (y 2 < x 2 ∧ y 3 < x 3 ∧ x 2 + x 3 ≤ v {2, 3}) ∨
  (m v 0 ≤ x 0 ∧ x 0 < y 0 ∧ y 1 < x 1 ∧ y 2 < x 2 ∧ y 3 < x 3) ∨
  (m v 1 ≤ x 1 ∧ x 1 < y 1 ∧ y 0 < x 0 ∧ y 2 < x 2 ∧ y 3 < x 3) ∨
  (m v 2 ≤ x 2 ∧ x 2 < y 2 ∧ y 0 < x 0 ∧ y 1 < x 1 ∧ y 3 < x 3) ∨
  (m v 3 ≤ x 3 ∧ x 3 < y 3 ∧ y 0 < x 0 ∧ y 1 < x 1 ∧ y 2 < x 2)

variable {v}

lemma sum_four (x : Fin 4 → ℝ) : ∑ i, x i = x 0 + x 1 + x 2 + x 3 := Fin.sum_univ_four x

lemma Imp.total (x : Fin 4 → ℝ) (h : Imp v x) : ∑ i, x i = v univ := by
  rw [sum_four]; exact h.2

/-- What superadditivity and the hypotheses give. -/
structure Facts (v : Finset (Fin 4) → ℝ) : Prop where
  m0 : 0 ≤ m v 0
  m1 : 0 ≤ m v 1
  m2 : 0 ≤ m v 2
  m3 : 0 ≤ m v 3
  n01 : 0 ≤ v {0, 1}
  n02 : 0 ≤ v {0, 2}
  n03 : 0 ≤ v {0, 3}
  n12 : 0 ≤ v {1, 2}
  n13 : 0 ≤ v {1, 3}
  n23 : 0 ≤ v {2, 3}
  a02 : v {0, 2} ≤ m v 0 ∧ v {0, 2} ≤ m v 2
  a03 : v {0, 3} ≤ m v 0 ∧ v {0, 3} ≤ m v 3
  a12 : v {1, 2} ≤ m v 1 ∧ v {1, 2} ≤ m v 2
  a13 : v {1, 3} ≤ m v 1 ∧ v {1, 3} ≤ m v 3
  a23 : v {2, 3} ≤ m v 2 ∧ v {2, 3} ≤ m v 3
  a01 : v {0, 1} ≤ m v 1
  c1 : v {0, 1} + v {2, 3} ≤ v univ
  c2 : v {0, 2} + v {1, 3} ≤ v univ
  c3 : v {0, 3} + v {1, 2} ≤ v univ
  t01 : v {0, 1} + m v 2 ≤ v univ
  t01' : v {0, 1} + m v 3 ≤ v univ
  δ0 : 0 < δ v
  wide : δ v ≤ κ v
  e : v univ ≤ m v 0 + m v 1 + m v 2 + m v 3
  dd : δ v = v {0, 1} - m v 0
  kd : κ v = v univ - m v 2 - m v 3 - v {0, 1}

lemma Hyp.facts (H : Hyp v) : Facts v := by
  have join : ∀ (S U V : Finset (Fin 4)), Disjoint S U → S ∪ U = V → v S + v U ≤ v V :=
    fun S U V d e => e ▸ H.sa S U d
  have nn : ∀ i j : Fin 4, i ≠ j → 0 ≤ v {i, j} := fun i j ij => by
    have := join {i} {j} {i, j} (disjoint_singleton.2 ij) rfl
    rwa [H.zero, H.zero, add_zero] at this
  have m0 : ∀ i : Fin 4, 0 ≤ m v i := fun i => by
    have := join (univ.erase i) {i} univ
      (disjoint_singleton_right.2 (notMem_erase i _))
      (by rw [union_comm, ← insert_eq, insert_erase (mem_univ i)])
    rw [H.zero, add_zero] at this
    unfold m; linarith
  have a : ∀ k l : Fin 4, k ≠ l → ¬ (k = 0 ∧ l = 1) → ¬ (l = 0 ∧ k = 1) →
      v {k, l} ≤ m v k ∧ v {k, l} ≤ m v l := fun k l kl h1 h2 =>
    ⟨H.a k l kl h1, by rw [pair_comm]; exact H.a l k kl.symm h2⟩
  have a10 : v {0, 1} ≤ m v 1 := by
    rw [pair_comm]; exact H.a 1 0 (by decide) (by decide)
  have mono : ∀ r : Fin 4, ({0, 1} : Finset (Fin 4)) ⊆ univ.erase r →
      ∀ U, Disjoint ({0, 1} : Finset (Fin 4)) U → {0, 1} ∪ U = univ.erase r → 0 ≤ v U →
      v {0, 1} + m v r ≤ v univ := by
    intro r _ U d e u
    have := join _ U _ d e
    unfold m; linarith
  have single : ∀ i : Fin 4, 0 ≤ v {i} := fun i => (H.zero i).ge
  exact ⟨m0 0, m0 1, m0 2, m0 3, nn 0 1 (by decide), nn 0 2 (by decide), nn 0 3 (by decide),
    nn 1 2 (by decide), nn 1 3 (by decide), nn 2 3 (by decide),
    a 0 2 (by decide) (by decide) (by decide), a 0 3 (by decide) (by decide) (by decide),
    a 1 2 (by decide) (by decide) (by decide), a 1 3 (by decide) (by decide) (by decide),
    a 2 3 (by decide) (by decide) (by decide), a10,
    join _ _ _ (by decide) (by decide), join _ _ _ (by decide) (by decide),
    join _ _ _ (by decide) (by decide),
    mono 2 (by decide) {3} (by decide) (by decide) (single 3),
    mono 3 (by decide) {2} (by decide) (by decide) (single 2), H.δpos, H.wide, H.e, rfl, rfl⟩

/-- Puts all the facts in the context. -/
macro "facts " F:ident : tactic => `(tactic|
  (have := ($F).m0; have := ($F).m1; have := ($F).m2; have := ($F).m3; have := ($F).n01;
   have := ($F).n02; have := ($F).n03; have := ($F).n12; have := ($F).n13; have := ($F).n23;
   have := ($F).a02; have := ($F).a03; have := ($F).a12; have := ($F).a13; have := ($F).a23;
   have := ($F).a01; have := ($F).c1; have := ($F).c2; have := ($F).c3; have := ($F).t01;
   have := ($F).t01'; have := ($F).δ0; have := ($F).wide; have := ($F).e; have := ($F).dd;
   have := ($F).kd))

/-- The six pieces written out. -/
lemma Pi.cases {x : Fin 4 → ℝ} (h : Pi v x) :
    (x 0 - m v 0 = x 1 - m v 1 ∧ 0 ≤ x 0 - m v 0 ∧ x 2 ≤ m v 2 ∧ x 3 ≤ m v 3) ∨
    (x 0 - m v 0 = x 2 - m v 2 ∧ 0 ≤ x 0 - m v 0 ∧ x 1 ≤ m v 1 ∧ x 3 ≤ m v 3) ∨
    (x 0 - m v 0 = x 3 - m v 3 ∧ 0 ≤ x 0 - m v 0 ∧ x 1 ≤ m v 1 ∧ x 2 ≤ m v 2) ∨
    (x 1 - m v 1 = x 2 - m v 2 ∧ 0 ≤ x 1 - m v 1 ∧ x 0 ≤ m v 0 ∧ x 3 ≤ m v 3) ∨
    (x 1 - m v 1 = x 3 - m v 3 ∧ 0 ≤ x 1 - m v 1 ∧ x 0 ≤ m v 0 ∧ x 2 ≤ m v 2) ∨
    (x 2 - m v 2 = x 3 - m v 3 ∧ 0 ≤ x 2 - m v 2 ∧ x 0 ≤ m v 0 ∧ x 1 ≤ m v 1) := by
  obtain ⟨-, -, i, j, k, l, ij, ik, il, jk, jl, kl, eq, ex, xk, xl⟩ := h
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl ij
    | (fin_cases k <;> first
        | exact absurd rfl ik
        | exact absurd rfl jk
        | (fin_cases l <;> first
            | exact absurd rfl il
            | exact absurd rfl jl
            | exact absurd rfl kl
            | (dsimp at eq ex xk xl
               first
                 | exact Or.inl ⟨by linarith, by linarith, by linarith, by linarith⟩
                 | exact Or.inr (Or.inl ⟨by linarith, by linarith, by linarith, by linarith⟩)
                 | exact Or.inr (Or.inr (Or.inl
                     ⟨by linarith, by linarith, by linarith, by linarith⟩))
                 | exact Or.inr (Or.inr (Or.inr (Or.inl
                     ⟨by linarith, by linarith, by linarith, by linarith⟩)))
                 | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                     ⟨by linarith, by linarith, by linarith, by linarith⟩))))
                 | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                     ⟨by linarith, by linarith, by linarith, by linarith⟩)))))))

/-! ## Internal stability -/

/-- A point of `G` with `α ≤ κ/2` lies in the piece `u_2 = u_3`; the others have `α > κ/2`. -/
def G' (v : Finset (Fin 4) → ℝ) (x : Fin 4 → ℝ) : Prop :=
  Imp v x ∧ ∃ α, κ v < 2 * α ∧ 2 * α ≤ κ v + δ v ∧ x 0 = m v 0 ∧ x 1 = κ v + δ v - 2 * α ∧
    x 2 = m v 2 + α ∧ x 3 = m v 3 + α

lemma W_split (F : Facts v) {x : Fin 4 → ℝ} (h : x ∈ W v) : (C v x ∨ Pi v x) ∨ G' v x := by
  facts F
  rcases h with h | h | ⟨hi, α, α0, α1, e0, e1, e2, e3⟩
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  by_cases k : 2 * α ≤ κ v
  swap
  · exact Or.inr ⟨hi, α, not_le.1 k, α1, e0, e1, e2, e3⟩
  refine Or.inl (Or.inr ⟨hi, ?_, 2, 3, 0, 1, by decide, by decide, by decide, by decide,
    by decide, by decide, by linarith, by linarith, by linarith, by linarith⟩)
  unfold Pairs
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem internal (F : Facts v) {x y : Fin 4 → ℝ} (hx : x ∈ W v) (hy : y ∈ W v)
    (d : Dom v x y) : False := by
  facts F
  rcases W_split F hx with xM | ⟨xi, α, αl, αu, x0, x1, x2, x3⟩ <;>
    rcases W_split F hy with yM | ⟨yi, β, βl, βu, y0, y1, y2, y3⟩
  · -- two points of `M`
    have px : Pairs v x := xM.elim (fun h => h.2.2) (fun h => h.2.1)
    have py : Pairs v y := yM.elim (fun h => h.2.2) (fun h => h.2.1)
    have xi : Imp v x := xM.elim (fun h => h.1) (fun h => h.1)
    have yi : Imp v y := yM.elim (fun h => h.1) (fun h => h.1)
    have sx := xi.2
    have sy := yi.2
    obtain ⟨p1, p2, p3, p4, p5, p6⟩ := py
    rcases d with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ |
      ⟨r, s, a, b, c⟩ | ⟨r, s, a, b, c⟩ | ⟨r, s, a, b, c⟩ | ⟨r, s, a, b, c⟩
    iterate 6 linarith
    all_goals
      rcases xM with ⟨-, ⟨u0, u1, u2, u3⟩, -⟩ | xP <;>
        rcases yM with ⟨-, ⟨w0, w1, w2, w3⟩, -⟩ | yP
      · linarith
      · rcases yP.cases with ⟨q1, q2, q3, q4⟩ | ⟨q1, q2, q3, q4⟩ | ⟨q1, q2, q3, q4⟩ |
          ⟨q1, q2, q3, q4⟩ | ⟨q1, q2, q3, q4⟩ | ⟨q1, q2, q3, q4⟩ <;> linarith
      · linarith
      · rcases xP.cases with ⟨o1, o2, o3, o4⟩ | ⟨o1, o2, o3, o4⟩ | ⟨o1, o2, o3, o4⟩ |
          ⟨o1, o2, o3, o4⟩ | ⟨o1, o2, o3, o4⟩ | ⟨o1, o2, o3, o4⟩ <;>
        rcases yP.cases with ⟨q1, q2, q3, q4⟩ | ⟨q1, q2, q3, q4⟩ | ⟨q1, q2, q3, q4⟩ |
          ⟨q1, q2, q3, q4⟩ | ⟨q1, q2, q3, q4⟩ | ⟨q1, q2, q3, q4⟩ <;> linarith
  · -- `x` in `M` dominates `y` in `G'`
    have sx : Imp v x := xM.elim (fun h => h.1) (fun h => h.1)
    have := sx.2
    have := sx.1 0
    have := sx.1 1
    have := yi.2
    rcases d with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ |
      ⟨r, s, a, b, c⟩ | ⟨r, s, a, b, c⟩ | ⟨r, s, a, b, c⟩ | ⟨r, s, a, b, c⟩
    rotate_left
    iterate 5 linarith
    all_goals
      rcases xM with ⟨-, ⟨u0, u1, u2, u3⟩, -⟩ | xP
      · linarith
      · rcases xP.cases with ⟨o1, o2, o3, o4⟩ | ⟨o1, o2, o3, o4⟩ | ⟨o1, o2, o3, o4⟩ |
          ⟨o1, o2, o3, o4⟩ | ⟨o1, o2, o3, o4⟩ | ⟨o1, o2, o3, o4⟩ <;> linarith
  · -- `x` in `G'` dominates `y` in `M`
    have py : Pairs v y := yM.elim (fun h => h.2.2) (fun h => h.2.1)
    have sy : Imp v y := yM.elim (fun h => h.1) (fun h => h.1)
    have := sy.2
    have := sy.1 1
    have := xi.2
    obtain ⟨p1, p2, p3, p4, p5, p6⟩ := py
    rcases d with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ |
      ⟨r, s, a, b, c⟩ | ⟨r, s, a, b, c⟩ | ⟨r, s, a, b, c⟩ | ⟨r, s, a, b, c⟩
    iterate 6 linarith
    all_goals
      rcases yM with ⟨-, ⟨w0, w1, w2, w3⟩, -⟩ | yP
      · linarith
      · rcases yP.cases with ⟨q1, q2, q3, q4⟩ | ⟨q1, q2, q3, q4⟩ | ⟨q1, q2, q3, q4⟩ |
          ⟨q1, q2, q3, q4⟩ | ⟨q1, q2, q3, q4⟩ | ⟨q1, q2, q3, q4⟩ <;> linarith
  · -- two points of `G'`
    rcases d with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ |
      ⟨r, s, a, b, c⟩ | ⟨r, s, a, b, c⟩ | ⟨r, s, a, b, c⟩ | ⟨r, s, a, b, c⟩ <;> linarith

/-! ## Filling -/

lemma fill2 {a A b B s : ℝ} (ha : a ≤ A) (hb : b ≤ B) (h1 : a + b ≤ s) (h2 : s ≤ A + B) :
    ∃ x z, a ≤ x ∧ x ≤ A ∧ b ≤ z ∧ z ≤ B ∧ x + z = s := by
  refine ⟨min A (s - b), s - min A (s - b), le_min ha (by linarith), min_le_left _ _, ?_, ?_,
    by ring⟩
  · have := min_le_right A (s - b); linarith
  · rcases min_cases A (s - b) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith

/-- Strictly above `a, b`, at most `A, B`, with total `s`. -/
lemma fill2s {a A b B s : ℝ} (ha : a < A) (hb : b < B) (h1 : a + b < s) (h2 : s ≤ A + B) :
    ∃ x z, a < x ∧ x ≤ A ∧ b < z ∧ z ≤ B ∧ x + z = s := by
  set t := min (min (A - a) (B - b)) ((s - a - b) / 2) with ht
  have t0 : 0 < t := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
  have t1 : t ≤ A - a := (min_le_left _ _).trans (min_le_left _ _)
  have t2 : t ≤ B - b := (min_le_left _ _).trans (min_le_right _ _)
  have t3 : t ≤ (s - a - b) / 2 := min_le_right _ _
  obtain ⟨x, z, x1, x2, z1, z2, e⟩ := fill2 (a := a + t) (A := A) (b := b + t) (B := B) (s := s)
    (by linarith) (by linarith) (by linarith) h2
  exact ⟨x, z, by linarith, x2, by linarith, z2, e⟩

lemma fill3s {a A b B c' C' s : ℝ} (ha : a < A) (hb : b < B) (hc : c' < C')
    (h1 : a + b + c' < s) (h2 : s ≤ A + B + C') :
    ∃ x z w, a < x ∧ x ≤ A ∧ b < z ∧ z ≤ B ∧ c' < w ∧ w ≤ C' ∧ x + z + w = s := by
  set t := min (C' - c') ((s - a - b - c') / 2) with ht
  have t0 : 0 < t := lt_min (by linarith) (by linarith)
  have t1 : t ≤ C' - c' := min_le_left _ _
  have t2 : t ≤ (s - a - b - c') / 2 := min_le_right _ _
  set w := max (c' + t) (s - A - B) with hw
  have w1 : c' + t ≤ w := le_max_left _ _
  have w2 : w ≤ C' := max_le (by linarith) (by linarith)
  have w3 : a + b < s - w := by
    have : w < s - a - b := max_lt (by linarith) (by linarith)
    linarith
  have w4 : s - w ≤ A + B := by
    have := le_max_right (c' + t) (s - A - B); linarith
  obtain ⟨x, z, x1, x2, z1, z2, e⟩ := fill2s ha hb w3 w4
  exact ⟨x, z, w, x1, x2, z1, z2, by linarith, w2, by linarith⟩

/-! ## External stability: `y` violates a pair -/

/-- A point with given coordinates. -/
def pt (a b c' d : ℝ) : Fin 4 → ℝ := ![a, b, c', d]

/-- There is a dominator in `W`. -/
def Beaten (v : Finset (Fin 4) → ℝ) (y : Fin 4 → ℝ) : Prop := ∃ x ∈ W v, Dom v x y

lemma mkC {a b c' d : ℝ} (n : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c' ∧ 0 ≤ d) (t : a + b + c' + d = v univ)
    (le : a ≤ m v 0 ∧ b ≤ m v 1 ∧ c' ≤ m v 2 ∧ d ≤ m v 3) (p : Pairs v (pt a b c' d)) :
    pt a b c' d ∈ W v := by
  refine Or.inl ⟨⟨fun i => ?_, t⟩, le, p⟩
  fin_cases i
  exacts [n.1, n.2.1, n.2.2.1, n.2.2.2]

lemma mkPi {x : Fin 4 → ℝ} (n : ∀ i, 0 ≤ x i) (t : x 0 + x 1 + x 2 + x 3 = v univ)
    (p : Pairs v x) (i j k l : Fin 4) (d : i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l)
    (eq : x i - m v i = x j - m v j) (ex : 0 ≤ x i - m v i) (xk : x k ≤ m v k)
    (xl : x l ≤ m v l) : x ∈ W v :=
  Or.inr (Or.inl ⟨⟨n, t⟩, p, i, j, k, l, d.1, d.2.1, d.2.2.1, d.2.2.2.1, d.2.2.2.2.1,
    d.2.2.2.2.2, eq, ex, xk, xl⟩)

lemma mkG {x : Fin 4 → ℝ} (n : ∀ i, 0 ≤ x i) (t : x 0 + x 1 + x 2 + x 3 = v univ) (α : ℝ)
    (α0 : 0 ≤ α) (α1 : 2 * α ≤ κ v + δ v) (e0 : x 0 = m v 0) (e1 : x 1 = κ v + δ v - 2 * α)
    (e2 : x 2 = m v 2 + α) (e3 : x 3 = m v 3 + α) : x ∈ W v :=
  Or.inr (Or.inr ⟨⟨n, t⟩, α, α0, α1, e0, e1, e2, e3⟩)

lemma nn4 {a b c' d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c') (hd : 0 ≤ d) :
    ∀ i, 0 ≤ pt a b c' d i := fun i => by
  fin_cases i
  exacts [ha, hb, hc, hd]

/-! Domination by a point of `W`, by the coalition used. -/

lemma by01 {x y : Fin 4 → ℝ} (w : x ∈ W v) (a : y 0 < x 0) (b : y 1 < x 1)
    (c : x 0 + x 1 ≤ v {0, 1}) : Beaten v y := ⟨x, w, Or.inl ⟨a, b, c⟩⟩

lemma by02 {x y : Fin 4 → ℝ} (w : x ∈ W v) (a : y 0 < x 0) (b : y 2 < x 2)
    (c : x 0 + x 2 ≤ v {0, 2}) : Beaten v y := ⟨x, w, Or.inr (Or.inl ⟨a, b, c⟩)⟩

lemma by03 {x y : Fin 4 → ℝ} (w : x ∈ W v) (a : y 0 < x 0) (b : y 3 < x 3)
    (c : x 0 + x 3 ≤ v {0, 3}) : Beaten v y := ⟨x, w, Or.inr (Or.inr (Or.inl ⟨a, b, c⟩))⟩

lemma by12 {x y : Fin 4 → ℝ} (w : x ∈ W v) (a : y 1 < x 1) (b : y 2 < x 2)
    (c : x 1 + x 2 ≤ v {1, 2}) : Beaten v y := ⟨x, w, Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, c⟩)))⟩

lemma by13 {x y : Fin 4 → ℝ} (w : x ∈ W v) (a : y 1 < x 1) (b : y 3 < x 3)
    (c : x 1 + x 3 ≤ v {1, 3}) : Beaten v y :=
  ⟨x, w, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, c⟩))))⟩

lemma by23 {x y : Fin 4 → ℝ} (w : x ∈ W v) (a : y 2 < x 2) (b : y 3 < x 3)
    (c : x 2 + x 3 ≤ v {2, 3}) : Beaten v y :=
  ⟨x, w, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, c⟩)))))⟩

/-- Domination through `N - r`. -/
lemma byT {x y : Fin 4 → ℝ} (w : x ∈ W v) (xt : x 0 + x 1 + x 2 + x 3 = v univ)
    (yt : y 0 + y 1 + y 2 + y 3 = v univ) (r : Fin 4) (le : m v r ≤ x r)
    (lt : ∀ t, t ≠ r → y t < x t) : Beaten v y := by
  refine ⟨x, w, ?_⟩
  unfold Dom
  iterate 6 refine Or.inr ?_
  fin_cases r
  · have h1 := lt 1 (by decide); have h2 := lt 2 (by decide); have h3 := lt 3 (by decide)
    exact Or.inl ⟨le, by linarith, h1, h2, h3⟩
  · have h1 := lt 0 (by decide); have h2 := lt 2 (by decide); have h3 := lt 3 (by decide)
    exact Or.inr (Or.inl ⟨le, by linarith, h1, h2, h3⟩)
  · have h1 := lt 0 (by decide); have h2 := lt 1 (by decide); have h3 := lt 3 (by decide)
    exact Or.inr (Or.inr (Or.inl ⟨le, by linarith, h1, h2, h3⟩))
  · have h1 := lt 0 (by decide); have h2 := lt 1 (by decide); have h3 := lt 2 (by decide)
    exact Or.inr (Or.inr (Or.inr ⟨le, by linarith, h1, h2, h3⟩))

lemma beat01 (F : Facts v) {y : Fin 4 → ℝ} (hy : Imp v y) (viol : y 0 + y 1 < v {0, 1})
    (out : y ∉ W v) : Beaten v y := by
  facts F
  have y0 := hy.1 0
  have y1 := hy.1 1
  have y2 := hy.1 2
  have y3 := hy.1 3
  have tot := hy.2
  by_cases c : y 0 < m v 0
  · set a := (y 0 + min (m v 0) (v {0, 1} - y 1)) / 2 with ha
    have l : y 0 < min (m v 0) (v {0, 1} - y 1) := lt_min c (by linarith)
    have m1 := min_le_left (m v 0) (v {0, 1} - y 1)
    have m2 := min_le_right (m v 0) (v {0, 1} - y 1)
    have a1 : y 0 < a := by linarith
    have a2 : a ≤ m v 0 := by linarith
    have a3 : a < v {0, 1} - y 1 := by linarith
    refine by01 (x := pt a (v {0, 1} - a) (m v 2 + κ v / 2) (m v 3 + κ v / 2)) ?_ a1
      (show y 1 < v {0, 1} - a by linarith) (show a + (v {0, 1} - a) ≤ v {0, 1} by linarith)
    refine mkPi (nn4 (by linarith) (by linarith) (by linarith) (by linarith)) ?_ ?_ 2 3 0 1
      (by decide) ?_ ?_ ?_ ?_
    · show a + (v {0, 1} - a) + (m v 2 + κ v / 2) + (m v 3 + κ v / 2) = v univ
      linarith
    · show v {0, 1} ≤ a + (v {0, 1} - a) ∧ v {0, 2} ≤ a + (m v 2 + κ v / 2) ∧
        v {0, 3} ≤ a + (m v 3 + κ v / 2) ∧
        v {1, 2} ≤ (v {0, 1} - a) + (m v 2 + κ v / 2) ∧
        v {1, 3} ≤ (v {0, 1} - a) + (m v 3 + κ v / 2) ∧
        v {2, 3} ≤ (m v 2 + κ v / 2) + (m v 3 + κ v / 2)
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · show m v 2 + κ v / 2 - m v 2 = m v 3 + κ v / 2 - m v 3
      ring
    · show 0 ≤ m v 2 + κ v / 2 - m v 2
      linarith
    · show a ≤ m v 0
      exact a2
    · show v {0, 1} - a ≤ m v 1
      linarith
  rw [not_lt] at c
  obtain ⟨b, hb⟩ : ∃ b, b = y 0 - m v 0 := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, h = (κ v + δ v - y 1) / 2 := ⟨_, rfl⟩
  obtain ⟨u2, hu2⟩ : ∃ u, u = y 2 - m v 2 := ⟨_, rfl⟩
  obtain ⟨u3, hu3⟩ : ∃ u, u = y 3 - m v 3 := ⟨_, rfl⟩
  have b0 : 0 ≤ b := by linarith
  have y1b : y 1 < δ v - b := by linarith
  have hb' : b < h := by linarith
  have hk : h ≤ κ v := by linarith
  have hs : 2 * h ≤ κ v + δ v := by linarith
  have uu : u2 + u3 = 2 * h - b := by linarith
  by_cases c2 : u2 < h
  · by_cases c3 : u3 < h
    · -- (i): a point of `G`
      have mx : max 0 (max u2 u3) < h := max_lt (by linarith) (max_lt c2 c3)
      obtain ⟨α, hα⟩ : ∃ α, α = (max 0 (max u2 u3) + h) / 2 := ⟨_, rfl⟩
      have g0 : 0 ≤ max 0 (max u2 u3) := le_max_left _ _
      have g2 : u2 ≤ max 0 (max u2 u3) := (le_max_left _ _).trans (le_max_right _ _)
      have g3 : u3 ≤ max 0 (max u2 u3) := (le_max_right _ _).trans (le_max_right _ _)
      have w : pt (m v 0) (κ v + δ v - 2 * α) (m v 2 + α) (m v 3 + α) ∈ W v :=
        mkG (nn4 (by linarith) (by linarith) (by linarith) (by linarith))
          (show m v 0 + (κ v + δ v - 2 * α) + (m v 2 + α) + (m v 3 + α) = v univ by linarith)
          α (by linarith) (by linarith) rfl rfl rfl rfl
      refine byT w (show m v 0 + (κ v + δ v - 2 * α) + (m v 2 + α) + (m v 3 + α) = v univ by
        linarith) tot 0 (show m v 0 ≤ m v 0 from le_rfl) fun t ht => ?_
      fin_cases t
      · exact absurd rfl ht
      · show y 1 < κ v + δ v - 2 * α
        linarith
      · show y 2 < m v 2 + α
        linarith
      · show y 3 < m v 3 + α
        linarith
    · rw [not_lt] at c3
      have mx : max 0 (max b u2) < h := max_lt (by linarith) (max_lt hb' c2)
      obtain ⟨g, hg⟩ : ∃ g, g = (max 0 (max b u2) + h) / 2 := ⟨_, rfl⟩
      have g0 : 0 ≤ max 0 (max b u2) := le_max_left _ _
      have gb : b ≤ max 0 (max b u2) := (le_max_left _ _).trans (le_max_right _ _)
      have g2 : u2 ≤ max 0 (max b u2) := (le_max_right _ _).trans (le_max_right _ _)
      have tx : m v 0 + g + (κ v + δ v - 2 * g) + (m v 2 + g) + m v 3 = v univ := by linarith
      have w : pt (m v 0 + g) (κ v + δ v - 2 * g) (m v 2 + g) (m v 3) ∈ W v := by
        refine mkPi (nn4 (by linarith) (by linarith) (by linarith) (by linarith)) tx ?_ 0 2 1 3
          (by decide) ?_ ?_ ?_ ?_
        · show v {0, 1} ≤ (m v 0 + g) + (κ v + δ v - 2 * g) ∧
            v {0, 2} ≤ (m v 0 + g) + (m v 2 + g) ∧ v {0, 3} ≤ (m v 0 + g) + m v 3 ∧
            v {1, 2} ≤ (κ v + δ v - 2 * g) + (m v 2 + g) ∧
            v {1, 3} ≤ (κ v + δ v - 2 * g) + m v 3 ∧ v {2, 3} ≤ (m v 2 + g) + m v 3
          exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
        · show m v 0 + g - m v 0 = m v 2 + g - m v 2
          ring
        · show 0 ≤ m v 0 + g - m v 0
          linarith
        · show κ v + δ v - 2 * g ≤ m v 1
          linarith
        · show m v 3 ≤ m v 3
          exact le_rfl
      refine byT w tx tot 3 (show m v 3 ≤ m v 3 from le_rfl) fun t ht => ?_
      fin_cases t
      · show y 0 < m v 0 + g
        linarith
      · show y 1 < κ v + δ v - 2 * g
        linarith
      · show y 2 < m v 2 + g
        linarith
      · exact absurd rfl ht
  · rw [not_lt] at c2
    by_cases c3 : u3 = h
    · have b00 : b = 0 := by linarith
      exact absurd (mkG (x := y) hy.1 tot h (by linarith) hs (by linarith) (by linarith)
        (by linarith) (by linarith)) out
    have c3' : u3 < h := lt_of_le_of_ne (by linarith) c3
    have mx : max 0 (max b u3) < h := max_lt (by linarith) (max_lt hb' c3')
    obtain ⟨g, hg⟩ : ∃ g, g = (max 0 (max b u3) + h) / 2 := ⟨_, rfl⟩
    have g0 : 0 ≤ max 0 (max b u3) := le_max_left _ _
    have gb : b ≤ max 0 (max b u3) := (le_max_left _ _).trans (le_max_right _ _)
    have g3 : u3 ≤ max 0 (max b u3) := (le_max_right _ _).trans (le_max_right _ _)
    have tx : m v 0 + g + (κ v + δ v - 2 * g) + m v 2 + (m v 3 + g) = v univ := by linarith
    have w : pt (m v 0 + g) (κ v + δ v - 2 * g) (m v 2) (m v 3 + g) ∈ W v := by
      refine mkPi (nn4 (by linarith) (by linarith) (by linarith) (by linarith)) tx ?_ 0 3 1 2
        (by decide) ?_ ?_ ?_ ?_
      · show v {0, 1} ≤ (m v 0 + g) + (κ v + δ v - 2 * g) ∧ v {0, 2} ≤ (m v 0 + g) + m v 2 ∧
          v {0, 3} ≤ (m v 0 + g) + (m v 3 + g) ∧ v {1, 2} ≤ (κ v + δ v - 2 * g) + m v 2 ∧
          v {1, 3} ≤ (κ v + δ v - 2 * g) + (m v 3 + g) ∧ v {2, 3} ≤ m v 2 + (m v 3 + g)
        exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
      · show m v 0 + g - m v 0 = m v 3 + g - m v 3
        ring
      · show 0 ≤ m v 0 + g - m v 0
        linarith
      · show κ v + δ v - 2 * g ≤ m v 1
        linarith
      · show m v 2 ≤ m v 2
        exact le_rfl
    refine byT w tx tot 2 (show m v 2 ≤ m v 2 from le_rfl) fun t ht => ?_
    fin_cases t
    · show y 0 < m v 0 + g
      linarith
    · show y 1 < κ v + δ v - 2 * g
      linarith
    · exact absurd rfl ht
    · show y 3 < m v 3 + g
      linarith

lemma beat23 (F : Facts v) {y : Fin 4 → ℝ} (hy : Imp v y) (viol : y 2 + y 3 < v {2, 3}) :
    Beaten v y := by
  facts F
  have y0 := hy.1 0
  have y1 := hy.1 1
  have y2 := hy.1 2
  have y3 := hy.1 3
  have tot := hy.2
  obtain ⟨a, ha⟩ : ∃ a, a = y 2 + (v {2, 3} - y 2 - y 3) / 2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = v {2, 3} - a := ⟨_, rfl⟩
  have a1 : y 2 < a := by linarith
  have b1 : y 3 < b := by linarith
  have f3 : v {0, 2} + v {1, 2} + v {2, 3} < v univ := by linarith
  have f4 : v {0, 3} + v {1, 3} + v {2, 3} < v univ := by linarith
  have key : ∀ p q : ℝ, pt p q a b ∈ W v → Beaten v y := fun p q w =>
    by23 w a1 b1 (show a + b ≤ v {2, 3} by linarith)
  by_cases S : v {2, 3} ≤ v univ - m v 0 - m v 1
  · obtain ⟨β, hβ⟩ : ∃ β, β = (v univ - m v 0 - m v 1 - v {2, 3}) / 2 := ⟨_, rfl⟩
    refine key (m v 0 + β) (m v 1 + β) (mkPi
      (nn4 (by linarith) (by linarith) (by linarith) (by linarith)) ?_ ?_ 0 1 2 3
      (by decide) ?_ ?_ ?_ ?_)
    · show m v 0 + β + (m v 1 + β) + a + b = v univ
      linarith
    · show v {0, 1} ≤ (m v 0 + β) + (m v 1 + β) ∧ v {0, 2} ≤ (m v 0 + β) + a ∧
        v {0, 3} ≤ (m v 0 + β) + b ∧ v {1, 2} ≤ (m v 1 + β) + a ∧
        v {1, 3} ≤ (m v 1 + β) + b ∧ v {2, 3} ≤ a + b
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · show m v 0 + β - m v 0 = m v 1 + β - m v 1
      ring
    · show 0 ≤ m v 0 + β - m v 0
      linarith
    · show a ≤ m v 2
      linarith
    · show b ≤ m v 3
      linarith
  · rw [not_le] at S
    obtain ⟨p, q, p1, p2, q1, q2, e⟩ := fill2 (a := max 0 (max (v {0, 2} - a) (v {0, 3} - b)))
      (A := m v 0) (b := max 0 (max (v {1, 2} - a) (v {1, 3} - b))) (B := m v 1)
      (s := v univ - v {2, 3}) (max_le (by linarith) (max_le (by linarith) (by linarith)))
      (max_le (by linarith) (max_le (by linarith) (by linarith))) (by
        rcases max_cases 0 (max (v {0, 2} - a) (v {0, 3} - b)) with ⟨e1, -⟩ | ⟨e1, -⟩ <;>
        rcases max_cases 0 (max (v {1, 2} - a) (v {1, 3} - b)) with ⟨e2, -⟩ | ⟨e2, -⟩ <;>
        rcases max_cases (v {0, 2} - a) (v {0, 3} - b) with ⟨e3, -⟩ | ⟨e3, -⟩ <;>
        rcases max_cases (v {1, 2} - a) (v {1, 3} - b) with ⟨e4, -⟩ | ⟨e4, -⟩ <;>
        rw [e1, e2] <;> linarith) (by linarith)
    have pl : 0 ≤ p ∧ v {0, 2} - a ≤ p ∧ v {0, 3} - b ≤ p :=
      ⟨(le_max_left _ _).trans p1, ((le_max_left _ _).trans (le_max_right _ _)).trans p1,
        ((le_max_right _ _).trans (le_max_right _ _)).trans p1⟩
    have ql : 0 ≤ q ∧ v {1, 2} - a ≤ q ∧ v {1, 3} - b ≤ q :=
      ⟨(le_max_left _ _).trans q1, ((le_max_left _ _).trans (le_max_right _ _)).trans q1,
        ((le_max_right _ _).trans (le_max_right _ _)).trans q1⟩
    refine key p q (mkC ⟨pl.1, ql.1, by linarith, by linarith⟩ (by linarith)
      ⟨p2, q2, by linarith, by linarith⟩ ?_)
    show v {0, 1} ≤ p + q ∧ v {0, 2} ≤ p + a ∧ v {0, 3} ≤ p + b ∧ v {1, 2} ≤ q + a ∧
      v {1, 3} ≤ q + b ∧ v {2, 3} ≤ a + b
    exact ⟨by linarith, by linarith [pl.2.1], by linarith [pl.2.2], by linarith [ql.2.1],
      by linarith [ql.2.2], by linarith⟩

lemma beat02 (F : Facts v) {y : Fin 4 → ℝ} (hy : Imp v y) (viol : y 0 + y 2 < v {0, 2}) :
    Beaten v y := by
  facts F
  have y0 := hy.1 0
  have y1 := hy.1 1
  have y2 := hy.1 2
  have y3 := hy.1 3
  have tot := hy.2
  obtain ⟨a, ha⟩ : ∃ a, a = y 0 + (v {0, 2} - y 0 - y 2) / 2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = v {0, 2} - a := ⟨_, rfl⟩
  have a1 : y 0 < a := by linarith
  have b1 : y 2 < b := by linarith
  have f1 : v {0, 1} + v {0, 2} + v {0, 3} < v univ := by linarith
  have f3 : v {0, 2} + v {1, 2} + v {2, 3} < v univ := by linarith
  have key : ∀ p q : ℝ, pt a p b q ∈ W v → Beaten v y := fun p q w =>
    by02 w a1 b1 (show a + b ≤ v {0, 2} by linarith)
  by_cases S : v {0, 2} ≤ v univ - m v 1 - m v 3
  · obtain ⟨β, hβ⟩ : ∃ β, β = (v univ - m v 1 - m v 3 - v {0, 2}) / 2 := ⟨_, rfl⟩
    refine key (m v 1 + β) (m v 3 + β) (mkPi
      (nn4 (by linarith) (by linarith) (by linarith) (by linarith)) ?_ ?_ 1 3 0 2
      (by decide) ?_ ?_ ?_ ?_)
    · show a + (m v 1 + β) + b + (m v 3 + β) = v univ
      linarith
    · show v {0, 1} ≤ a + (m v 1 + β) ∧ v {0, 2} ≤ a + b ∧ v {0, 3} ≤ a + (m v 3 + β) ∧
        v {1, 2} ≤ (m v 1 + β) + b ∧ v {1, 3} ≤ (m v 1 + β) + (m v 3 + β) ∧
        v {2, 3} ≤ b + (m v 3 + β)
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · show m v 1 + β - m v 1 = m v 3 + β - m v 3
      ring
    · show 0 ≤ m v 1 + β - m v 1
      linarith
    · show a ≤ m v 0
      linarith
    · show b ≤ m v 2
      linarith
  · rw [not_le] at S
    obtain ⟨p, q, p1, p2, q1, q2, e⟩ := fill2 (a := max 0 (max (v {0, 1} - a) (v {1, 2} - b)))
      (A := m v 1) (b := max 0 (max (v {0, 3} - a) (v {2, 3} - b))) (B := m v 3)
      (s := v univ - v {0, 2}) (max_le (by linarith) (max_le (by linarith) (by linarith)))
      (max_le (by linarith) (max_le (by linarith) (by linarith))) (by
        rcases max_cases 0 (max (v {0, 1} - a) (v {1, 2} - b)) with ⟨e1, -⟩ | ⟨e1, -⟩ <;>
        rcases max_cases 0 (max (v {0, 3} - a) (v {2, 3} - b)) with ⟨e2, -⟩ | ⟨e2, -⟩ <;>
        rcases max_cases (v {0, 1} - a) (v {1, 2} - b) with ⟨e3, -⟩ | ⟨e3, -⟩ <;>
        rcases max_cases (v {0, 3} - a) (v {2, 3} - b) with ⟨e4, -⟩ | ⟨e4, -⟩ <;>
        rw [e1, e2] <;> linarith) (by linarith)
    have pl : 0 ≤ p ∧ v {0, 1} - a ≤ p ∧ v {1, 2} - b ≤ p :=
      ⟨(le_max_left _ _).trans p1, ((le_max_left _ _).trans (le_max_right _ _)).trans p1,
        ((le_max_right _ _).trans (le_max_right _ _)).trans p1⟩
    have ql : 0 ≤ q ∧ v {0, 3} - a ≤ q ∧ v {2, 3} - b ≤ q :=
      ⟨(le_max_left _ _).trans q1, ((le_max_left _ _).trans (le_max_right _ _)).trans q1,
        ((le_max_right _ _).trans (le_max_right _ _)).trans q1⟩
    refine key p q (mkC ⟨by linarith, pl.1, by linarith, ql.1⟩ (by linarith)
      ⟨by linarith, p2, by linarith, q2⟩ ?_)
    show v {0, 1} ≤ a + p ∧ v {0, 2} ≤ a + b ∧ v {0, 3} ≤ a + q ∧ v {1, 2} ≤ p + b ∧
      v {1, 3} ≤ p + q ∧ v {2, 3} ≤ b + q
    exact ⟨by linarith [pl.2.1], by linarith, by linarith [ql.2.1], by linarith [pl.2.2],
      by linarith, by linarith [ql.2.2]⟩

lemma beat03 (F : Facts v) {y : Fin 4 → ℝ} (hy : Imp v y) (viol : y 0 + y 3 < v {0, 3}) :
    Beaten v y := by
  facts F
  have y0 := hy.1 0
  have y1 := hy.1 1
  have y2 := hy.1 2
  have y3 := hy.1 3
  have tot := hy.2
  obtain ⟨a, ha⟩ : ∃ a, a = y 0 + (v {0, 3} - y 0 - y 3) / 2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = v {0, 3} - a := ⟨_, rfl⟩
  have a1 : y 0 < a := by linarith
  have b1 : y 3 < b := by linarith
  have f1 : v {0, 1} + v {0, 2} + v {0, 3} < v univ := by linarith
  have f4 : v {0, 3} + v {1, 3} + v {2, 3} < v univ := by linarith
  have key : ∀ p q : ℝ, pt a p q b ∈ W v → Beaten v y := fun p q w =>
    by03 w a1 b1 (show a + b ≤ v {0, 3} by linarith)
  by_cases S : v {0, 3} ≤ v univ - m v 1 - m v 2
  · obtain ⟨β, hβ⟩ : ∃ β, β = (v univ - m v 1 - m v 2 - v {0, 3}) / 2 := ⟨_, rfl⟩
    refine key (m v 1 + β) (m v 2 + β) (mkPi
      (nn4 (by linarith) (by linarith) (by linarith) (by linarith)) ?_ ?_ 1 2 0 3
      (by decide) ?_ ?_ ?_ ?_)
    · show a + (m v 1 + β) + (m v 2 + β) + b = v univ
      linarith
    · show v {0, 1} ≤ a + (m v 1 + β) ∧ v {0, 2} ≤ a + (m v 2 + β) ∧ v {0, 3} ≤ a + b ∧
        v {1, 2} ≤ (m v 1 + β) + (m v 2 + β) ∧ v {1, 3} ≤ (m v 1 + β) + b ∧
        v {2, 3} ≤ (m v 2 + β) + b
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · show m v 1 + β - m v 1 = m v 2 + β - m v 2
      ring
    · show 0 ≤ m v 1 + β - m v 1
      linarith
    · show a ≤ m v 0
      linarith
    · show b ≤ m v 3
      linarith
  · rw [not_le] at S
    obtain ⟨p, q, p1, p2, q1, q2, e⟩ := fill2 (a := max 0 (max (v {0, 1} - a) (v {1, 3} - b)))
      (A := m v 1) (b := max 0 (max (v {0, 2} - a) (v {2, 3} - b))) (B := m v 2)
      (s := v univ - v {0, 3}) (max_le (by linarith) (max_le (by linarith) (by linarith)))
      (max_le (by linarith) (max_le (by linarith) (by linarith))) (by
        rcases max_cases 0 (max (v {0, 1} - a) (v {1, 3} - b)) with ⟨e1, -⟩ | ⟨e1, -⟩ <;>
        rcases max_cases 0 (max (v {0, 2} - a) (v {2, 3} - b)) with ⟨e2, -⟩ | ⟨e2, -⟩ <;>
        rcases max_cases (v {0, 1} - a) (v {1, 3} - b) with ⟨e3, -⟩ | ⟨e3, -⟩ <;>
        rcases max_cases (v {0, 2} - a) (v {2, 3} - b) with ⟨e4, -⟩ | ⟨e4, -⟩ <;>
        rw [e1, e2] <;> linarith) (by linarith)
    have pl : 0 ≤ p ∧ v {0, 1} - a ≤ p ∧ v {1, 3} - b ≤ p :=
      ⟨(le_max_left _ _).trans p1, ((le_max_left _ _).trans (le_max_right _ _)).trans p1,
        ((le_max_right _ _).trans (le_max_right _ _)).trans p1⟩
    have ql : 0 ≤ q ∧ v {0, 2} - a ≤ q ∧ v {2, 3} - b ≤ q :=
      ⟨(le_max_left _ _).trans q1, ((le_max_left _ _).trans (le_max_right _ _)).trans q1,
        ((le_max_right _ _).trans (le_max_right _ _)).trans q1⟩
    refine key p q (mkC ⟨by linarith, pl.1, ql.1, by linarith⟩ (by linarith)
      ⟨by linarith, p2, q2, by linarith⟩ ?_)
    show v {0, 1} ≤ a + p ∧ v {0, 2} ≤ a + q ∧ v {0, 3} ≤ a + b ∧ v {1, 2} ≤ p + q ∧
      v {1, 3} ≤ p + b ∧ v {2, 3} ≤ q + b
    exact ⟨by linarith [pl.2.1], by linarith [ql.2.1], by linarith, by linarith,
      by linarith [pl.2.2], by linarith [ql.2.2]⟩

lemma beat12 (F : Facts v) {y : Fin 4 → ℝ} (hy : Imp v y) (viol : y 1 + y 2 < v {1, 2}) :
    Beaten v y := by
  facts F
  have y1 := hy.1 1
  have y2 := hy.1 2
  have tot := hy.2
  obtain ⟨a, ha⟩ : ∃ a, a = y 1 + (v {1, 2} - y 1 - y 2) / 2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = v {1, 2} - a := ⟨_, rfl⟩
  have a1 : y 1 < a := by linarith
  have b1 : y 2 < b := by linarith
  obtain ⟨β, hβ⟩ : ∃ β, β = (v univ - m v 0 - m v 3 - v {1, 2}) / 2 := ⟨_, rfl⟩
  have βδ : δ v ≤ β := by linarith
  have w : pt (m v 0 + β) a b (m v 3 + β) ∈ W v := by
    refine mkPi (nn4 (by linarith) (by linarith) (by linarith) (by linarith)) ?_ ?_ 0 3 1 2
      (by decide) ?_ ?_ ?_ ?_
    · show m v 0 + β + a + b + (m v 3 + β) = v univ
      linarith
    · show v {0, 1} ≤ (m v 0 + β) + a ∧ v {0, 2} ≤ (m v 0 + β) + b ∧
        v {0, 3} ≤ (m v 0 + β) + (m v 3 + β) ∧ v {1, 2} ≤ a + b ∧
        v {1, 3} ≤ a + (m v 3 + β) ∧ v {2, 3} ≤ b + (m v 3 + β)
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · show m v 0 + β - m v 0 = m v 3 + β - m v 3
      ring
    · show 0 ≤ m v 0 + β - m v 0
      linarith
    · show a ≤ m v 1
      linarith
    · show b ≤ m v 2
      linarith
  exact by12 w a1 b1 (show a + b ≤ v {1, 2} by linarith)

lemma beat13 (F : Facts v) {y : Fin 4 → ℝ} (hy : Imp v y) (viol : y 1 + y 3 < v {1, 3}) :
    Beaten v y := by
  facts F
  have y1 := hy.1 1
  have y3 := hy.1 3
  have tot := hy.2
  obtain ⟨a, ha⟩ : ∃ a, a = y 1 + (v {1, 3} - y 1 - y 3) / 2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = v {1, 3} - a := ⟨_, rfl⟩
  have a1 : y 1 < a := by linarith
  have b1 : y 3 < b := by linarith
  obtain ⟨β, hβ⟩ : ∃ β, β = (v univ - m v 0 - m v 2 - v {1, 3}) / 2 := ⟨_, rfl⟩
  have βδ : δ v ≤ β := by linarith
  have w : pt (m v 0 + β) a (m v 2 + β) b ∈ W v := by
    refine mkPi (nn4 (by linarith) (by linarith) (by linarith) (by linarith)) ?_ ?_ 0 2 1 3
      (by decide) ?_ ?_ ?_ ?_
    · show m v 0 + β + a + (m v 2 + β) + b = v univ
      linarith
    · show v {0, 1} ≤ (m v 0 + β) + a ∧ v {0, 2} ≤ (m v 0 + β) + (m v 2 + β) ∧
        v {0, 3} ≤ (m v 0 + β) + b ∧ v {1, 2} ≤ a + (m v 2 + β) ∧
        v {1, 3} ≤ a + b ∧ v {2, 3} ≤ (m v 2 + β) + b
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · show m v 0 + β - m v 0 = m v 2 + β - m v 2
      ring
    · show 0 ≤ m v 0 + β - m v 0
      linarith
    · show a ≤ m v 1
      linarith
    · show b ≤ m v 3
      linarith
  exact by13 w a1 b1 (show a + b ≤ v {1, 3} by linarith)

/-! ## External stability: `y` satisfies all pairs -/

lemma sorted4 (g : Fin 4 → ℝ) : ∃ i j k l : Fin 4, i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧
    k ≠ l ∧ g j ≤ g i ∧ g k ≤ g j ∧ g l ≤ g k := by
  obtain ⟨i, -, hi⟩ := exists_max_image univ g ⟨0, mem_univ _⟩
  have c3 : (univ.erase i).card = 3 := by simp [card_erase_of_mem]
  obtain ⟨j, hj, hjm⟩ := exists_max_image (univ.erase i) g (card_pos.1 (by rw [c3]; norm_num))
  have c2 : ((univ.erase i).erase j).card = 2 := by rw [card_erase_of_mem hj, c3]
  obtain ⟨k, hk, hkm⟩ := exists_max_image ((univ.erase i).erase j) g
    (card_pos.1 (by rw [c2]; norm_num))
  have c1 : (((univ.erase i).erase j).erase k).card = 1 := by rw [card_erase_of_mem hk, c2]
  obtain ⟨l, hl⟩ := card_eq_one.1 c1
  have ml : l ∈ ((univ.erase i).erase j).erase k := hl ▸ mem_singleton_self _
  obtain ⟨lk, ml⟩ := mem_erase.1 ml
  obtain ⟨lj, ml'⟩ := mem_erase.1 ml
  have li := (mem_erase.1 ml').1
  obtain ⟨kj, mk⟩ := mem_erase.1 hk
  have ki := (mem_erase.1 mk).1
  have ji := (mem_erase.1 hj).1
  exact ⟨i, j, k, l, ji.symm, ki.symm, li.symm, kj.symm, lj.symm, lk.symm, hi j (mem_univ _),
    hjm k mk, hkm l ml⟩

variable {i j k l : Fin 4}

lemma sum_ijkl (d : i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l) (x : Fin 4 → ℝ) :
    x i + x j + x k + x l = x 0 + x 1 + x 2 + x 3 := by
  obtain ⟨ij, ik, il, jk, jl, kl⟩ := d
  have u : (univ : Finset (Fin 4)) = {i, j, k, l} := by
    refine (eq_univ_of_card _ ?_).symm
    rw [card_insert_of_notMem (by simp [ij, ik, il]), card_insert_of_notMem (by simp [jk, jl]),
      card_pair kl]
    rfl
  rw [← sum_four, u, sum_insert (by simp [ij, ik, il]), sum_insert (by simp [jk, jl]),
    sum_pair kl]
  ring

lemma vec (d : i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l) (a b c' e : ℝ) :
    ∃ x : Fin 4 → ℝ, x i = a ∧ x j = b ∧ x k = c' ∧ x l = e := by
  obtain ⟨ij, ik, il, jk, jl, kl⟩ := d
  refine ⟨fun t => if t = i then a else if t = j then b else if t = k then c' else e, by simp,
    by simp [ij.symm], by simp [ik.symm, jk.symm], by simp [il.symm, jl.symm, kl.symm]⟩

lemma mem_ijkl (d : i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l) (t : Fin 4) :
    t = i ∨ t = j ∨ t = k ∨ t = l := by
  obtain ⟨ij, ik, il, jk, jl, kl⟩ := d
  revert ij ik il jk jl kl
  revert i j k l t
  decide

/-- A point that beats `y` on `N - r` satisfies all pairs, the pair `01` only to be checked for
`r = 0`. -/
lemma pairs_of (F : Facts v) (H : Hyp v) {x y : Fin 4 → ℝ} (hy : Imp v y) (py : Pairs v y)
    (n : ∀ t, 0 ≤ x t) (r : Fin 4) (le : m v r ≤ x r) (lt : ∀ t, t ≠ r → y t < x t)
    (h01 : r = 0 → v {0, 1} ≤ x 0 + x 1) : Pairs v x := by
  facts F
  have key : ∀ s t : Fin 4, s ≠ t → ¬ (s = 0 ∧ t = 1) → ¬ (t = 0 ∧ s = 1) →
      v {s, t} ≤ y s + y t → v {s, t} ≤ x s + x t := by
    intro s t st h1 h2 le'
    by_cases e1 : s = r
    · have := H.a s t st h1
      rw [e1] at this ⊢
      linarith [n t]
    by_cases e2 : t = r
    · have := H.a t s st.symm h2
      rw [e2, pair_comm] at this
      rw [e2]
      linarith [n s]
    linarith [lt s e1, lt t e2]
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := py
  refine ⟨?_, key 0 2 (by decide) (by decide) (by decide) p2,
    key 0 3 (by decide) (by decide) (by decide) p3, key 1 2 (by decide) (by decide) (by decide) p4,
    key 1 3 (by decide) (by decide) (by decide) p5, key 2 3 (by decide) (by decide) (by decide) p6⟩
  by_cases e0 : r = 0
  · exact h01 e0
  by_cases e1 : r = 1
  · rw [e1] at le
    linarith [n 0]
  linarith [lt 0 (Ne.symm e0), lt 1 (Ne.symm e1)]

lemma beatII (H : Hyp v) {y : Fin 4 → ℝ} (hy : Imp v y) (py : Pairs v y) (out : y ∉ W v) :
    Beaten v y := by
  have F := H.facts
  facts F
  have tot := hy.2
  obtain ⟨i, j, k, l, ij, ik, il, jk, jl, kl, o1, o2, o3⟩ := sorted4 (fun t => y t - m v t)
  have d : i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l := ⟨ij, ik, il, jk, jl, kl⟩
  have sy := sum_ijkl d y
  have sm := sum_ijkl d (m v)
  have yi := hy.1 i
  have yj := hy.1 j
  have yk := hy.1 k
  have yl := hy.1 l
  have mnn : ∀ t : Fin 4, 0 ≤ m v t := fun t => by
    fin_cases t
    exacts [F.m0, F.m1, F.m2, F.m3]
  have mi := mnn i
  have mj := mnn j
  have mk := mnn k
  have ml := mnn l
  obtain ⟨E, hE⟩ : ∃ E, E = v univ - m v 0 - m v 1 - m v 2 - m v 3 := ⟨_, rfl⟩
  have E0 : E ≤ 0 := by linarith
  obtain ⟨b, hb⟩ : ∃ b, b = y i - m v i := ⟨_, rfl⟩
  obtain ⟨uj, huj⟩ : ∃ b, b = y j - m v j := ⟨_, rfl⟩
  obtain ⟨uk, huk⟩ : ∃ b, b = y k - m v k := ⟨_, rfl⟩
  obtain ⟨ul, hul⟩ : ∃ b, b = y l - m v l := ⟨_, rfl⟩
  have su : b + uj + uk + ul = E := by linarith
  have o1' : uj ≤ b := by linarith
  have o2' : uk ≤ uj := by linarith
  have o3' : ul ≤ uk := by linarith
  -- no positive excess: the core
  by_cases b0 : b ≤ 0
  · have le : ∀ t : Fin 4, y t ≤ m v t := fun t => by
      rcases mem_ijkl d t with e | e | e | e <;> rw [e] <;> linarith
    exact absurd (Or.inl ⟨hy, ⟨le 0, le 1, le 2, le 3⟩, py⟩ : y ∈ W v) out
  rw [not_le] at b0
  -- finishing: a vector with given coordinates that beats `y` outside `i`
  have finish : ∀ x : Fin 4 → ℝ, x ∈ W v → x i + x j + x k + x l = v univ → m v i ≤ x i →
      y j < x j → y k < x k → y l < x l → Beaten v y := by
    intro x w t le h1 h2 h3
    refine byT w (by rw [← sum_ijkl d]; exact t) tot i le fun s si => ?_
    rcases mem_ijkl d s with e | e | e | e
    · exact absurd e si
    all_goals rw [e]; assumption
  have inPi : ∀ x : Fin 4 → ℝ, x i + x j + x k + x l = v univ → m v i ≤ x i →
      y j < x j → y k < x k → y l < x l → (i = 0 → v {0, 1} ≤ x 0 + x 1) →
      ∀ p q r s : Fin 4, p ≠ q ∧ p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s ∧ r ≠ s →
      x p - m v p = x q - m v q → 0 ≤ x p - m v p → x r ≤ m v r → x s ≤ m v s →
      Beaten v y := by
    intro x t le h1 h2 h3 h01 p q r s dd eq ex xr xs
    have lt : ∀ s, s ≠ i → y s < x s := fun s si => by
      rcases mem_ijkl d s with e | e | e | e
      · exact absurd e si
      all_goals rw [e]; assumption
    have n : ∀ s, 0 ≤ x s := fun s => by
      by_cases c : s = i
      · rw [c]; linarith
      · linarith [lt s c, hy.1 s]
    have t' : x 0 + x 1 + x 2 + x 3 = v univ := by rw [← sum_ijkl d]; exact t
    exact finish x (mkPi n t' (pairs_of F H hy py n i le lt h01) p q r s dd eq ex xr xs) t le h1
      h2 h3
  have inG : ∀ x : Fin 4 → ℝ, x i + x j + x k + x l = v univ → m v i ≤ x i →
      y j < x j → y k < x k → y l < x l → ∀ α, 0 ≤ α → x 0 = m v 0 → 0 ≤ x 1 →
      x 1 = κ v + δ v - 2 * α → x 2 = m v 2 + α → x 3 = m v 3 + α → Beaten v y := by
    intro x t le h1 h2 h3 α α0 e0 n1 e1 e2 e3
    refine finish x (mkG (fun s => ?_) (by rw [← sum_ijkl d]; exact t) α α0 (by linarith) e0 e1
      e2 e3) t le h1 h2 h3
    fin_cases s
    · show 0 ≤ x 0; rw [e0]; exact F.m0
    · exact n1
    · show 0 ≤ x 2; rw [e2]; linarith
    · show 0 ≤ x 3; rw [e3]; linarith
  -- `x_1 ≥ m_1` gives the pair `01`
  have h01m : ∀ x : Fin 4 → ℝ, 0 ≤ x 0 → m v 1 ≤ x 1 → v {0, 1} ≤ x 0 + x 1 :=
    fun x a b => by linarith
  -- the shape "0 at `i`, `γ` at `j`, `k`, `E - 2γ` at `l`"
  have shape : ∀ γ : ℝ, 0 < γ → uj < γ → uk < γ → ul < E - 2 * γ → Beaten v y := by
    intro γ γ0 gj gk gl
    obtain ⟨x, xi, xj, xk, xl⟩ := vec d (m v i) (m v j + γ) (m v k + γ) (m v l + (E - 2 * γ))
    have t : x i + x j + x k + x l = v univ := by rw [xi, xj, xk, xl]; linarith
    have h1 : y j < x j := by rw [xj]; linarith
    have h2 : y k < x k := by rw [xk]; linarith
    have h3 : y l < x l := by rw [xl]; linarith
    have le : m v i ≤ x i := xi.ge
    have viaPi : (i = 0 → v {0, 1} ≤ x 0 + x 1) → Beaten v y := fun h =>
      inPi x t le h1 h2 h3 h j k i l ⟨jk, ij.symm, jl, ik.symm, kl, il⟩
        (by rw [xj, xk]; ring) (by rw [xj]; linarith) xi.le (by rw [xl]; linarith)
    by_cases i0 : i = 0
    swap
    · exact viaPi fun h => absurd h i0
    have x0 : x 0 = m v 0 := by rw [← i0, xi]
    by_cases j1 : j = 1
    · exact viaPi fun _ => h01m x (by rw [x0]; exact F.m0) (by rw [← j1, xj]; linarith)
    by_cases k1 : k = 1
    · exact viaPi fun _ => h01m x (by rw [x0]; exact F.m0) (by rw [← k1, xk]; linarith)
    have l1 : l = 1 := by
      rcases mem_ijkl d 1 with e | e | e | e
      · rw [i0] at e; exact absurd e (by decide)
      · exact absurd e.symm j1
      · exact absurd e.symm k1
      · exact e.symm
    have both : x 2 = m v 2 + γ ∧ x 3 = m v 3 + γ := by
      have h2' : (2 : Fin 4) = j ∨ (2 : Fin 4) = k := by
        rcases mem_ijkl d 2 with e | e | e | e
        · rw [i0] at e; exact absurd e (by decide)
        · exact Or.inl e
        · exact Or.inr e
        · rw [l1] at e; exact absurd e (by decide)
      have h3' : (3 : Fin 4) = j ∨ (3 : Fin 4) = k := by
        rcases mem_ijkl d 3 with e | e | e | e
        · rw [i0] at e; exact absurd e (by decide)
        · exact Or.inl e
        · exact Or.inr e
        · rw [l1] at e; exact absurd e (by decide)
      refine ⟨?_, ?_⟩
      · rcases h2' with e | e <;> rw [e] <;> assumption
      · rcases h3' with e | e <;> rw [e] <;> assumption
    have x1 : x 1 = m v 1 + (E - 2 * γ) := by rw [← l1, xl]
    have y1 := hy.1 1
    have h13 : y 1 < x 1 := by rw [← l1]; exact h3
    exact inG x t le h1 h2 h3 γ γ0.le x0 (by linarith) (by linarith) both.1 both.2
  by_cases j0 : 0 < uj
  · by_cases k0 : 0 < uk
    · -- three positive excesses
      have mx : uj < (b + uj + uk) / 2 := by linarith
      obtain ⟨α, hα⟩ : ∃ α, α = (uj + (b + uj + uk) / 2) / 2 := ⟨_, rfl⟩
      have l0 : ul ≤ 0 := by linarith
      obtain ⟨x, xi, xj, xk, xl⟩ := vec d (m v i) (m v j + α) (m v k + α) (m v l + (E - 2 * α))
      have t : x i + x j + x k + x l = v univ := by rw [xi, xj, xk, xl]; linarith
      have h1 : y j < x j := by rw [xj]; linarith
      have h2 : y k < x k := by rw [xk]; linarith
      have h3 : y l < x l := by rw [xl]; linarith
      have le : m v i ≤ x i := xi.ge
      have viaPi : (i = 0 → v {0, 1} ≤ x 0 + x 1) → Beaten v y := fun h =>
        inPi x t le h1 h2 h3 h j k i l ⟨jk, ij.symm, jl, ik.symm, kl, il⟩
          (by rw [xj, xk]; ring) (by rw [xj]; linarith) xi.le (by rw [xl]; linarith)
      by_cases i0 : i = 0
      swap
      · exact viaPi fun h => absurd h i0
      have x0 : x 0 = m v 0 := by rw [← i0, xi]
      by_cases j1 : j = 1
      · exact viaPi fun _ => h01m x (by rw [x0]; exact F.m0) (by rw [← j1, xj]; linarith)
      by_cases k1 : k = 1
      · exact viaPi fun _ => h01m x (by rw [x0]; exact F.m0) (by rw [← k1, xk]; linarith)
      have l1 : l = 1 := by
        rcases mem_ijkl d 1 with e | e | e | e
        · rw [i0] at e; exact absurd e (by decide)
        · exact absurd e.symm j1
        · exact absurd e.symm k1
        · exact e.symm
      have both : x 2 = m v 2 + α ∧ x 3 = m v 3 + α := by
        have h2' : (2 : Fin 4) = j ∨ (2 : Fin 4) = k := by
          rcases mem_ijkl d 2 with e | e | e | e
          · rw [i0] at e; exact absurd e (by decide)
          · exact Or.inl e
          · exact Or.inr e
          · rw [l1] at e; exact absurd e (by decide)
        have h3' : (3 : Fin 4) = j ∨ (3 : Fin 4) = k := by
          rcases mem_ijkl d 3 with e | e | e | e
          · rw [i0] at e; exact absurd e (by decide)
          · exact Or.inl e
          · exact Or.inr e
          · rw [l1] at e; exact absurd e (by decide)
        refine ⟨?_, ?_⟩
        · rcases h2' with e | e <;> rw [e] <;> assumption
        · rcases h3' with e | e <;> rw [e] <;> assumption
      have x1 : x 1 = m v 1 + (E - 2 * α) := by rw [← l1, xl]
      have y1 := hy.1 1
      have h13 : y 1 < x 1 := by rw [← l1]; exact h3
      exact inG x t le h1 h2 h3 α (by linarith) x0 (by linarith) (by linarith) both.1 both.2
    rw [not_lt] at k0
    -- two positive excesses
    by_cases bj : b = uj
    · have t' : y 0 + y 1 + y 2 + y 3 = v univ := tot
      refine absurd (mkPi hy.1 t' py i j k l d (by linarith) (by linarith) (by linarith)
        (by linarith)) out
    have bj' : uj < b := lt_of_le_of_ne o1' (Ne.symm bj)
    by_cases kz : uk < 0
    swap
    · have kz' : uk = 0 := le_antisymm k0 (not_lt.1 kz)
      have lz : ul < 0 := by linarith
      obtain ⟨γ, hγ⟩ : ∃ γ, γ = (uj + (b + uj) / 2) / 2 := ⟨_, rfl⟩
      exact shape γ (by linarith) (by linarith) (by linarith) (by linarith)
    have lz : ul < 0 := by linarith
    -- both others negative
    have main : ∀ γ : ℝ, uj < γ → 2 * γ < b + uj → E ≤ 2 * γ →
        ∀ xk xl : ℝ, y k < xk → xk ≤ m v k → y l < xl → xl ≤ m v l →
        xk + xl = m v k + m v l + E - 2 * γ → ∀ x : Fin 4 → ℝ, x i = m v i + γ →
        x j = m v j + γ → x k = xk → x l = xl → (i = 0 → v {0, 1} ≤ x 0 + x 1) → Beaten v y := by
      intro γ g1 g2 g3 xk xl k1 k2 l1 l2 sk x xi xj ek el h
      refine inPi x (by rw [xi, xj, ek, el]; linarith) (by rw [xi]; linarith)
        (by rw [xj]; linarith) (by rw [ek]; exact k1) (by rw [el]; exact l1) h i j k l d
        (by rw [xi, xj]; ring) (by rw [xi]; linarith) (by rw [ek]; exact k2)
        (by rw [el]; exact l2)
    have simple : (i = 0 → j = 1) → Beaten v y := by
      intro hij
      obtain ⟨γ, hγ⟩ : ∃ γ, γ = (uj + (b + uj) / 2) / 2 := ⟨_, rfl⟩
      obtain ⟨xk, xl, k1, k2, l1, l2, e⟩ := fill2s (a := y k) (A := m v k) (b := y l)
        (B := m v l) (s := m v k + m v l + E - 2 * γ) (by linarith) (by linarith) (by linarith)
        (by linarith)
      obtain ⟨x, xi, xj, ek, el⟩ := vec d (m v i + γ) (m v j + γ) xk xl
      refine main γ (by linarith) (by linarith) (by linarith) xk xl k1 k2 l1 l2 e x xi xj ek el
        fun i0 => ?_
      have x0 : x 0 = m v 0 + γ := by rw [← i0, xi]
      exact h01m x (by rw [x0]; linarith [F.m0]) (by rw [← hij i0, xj]; linarith)
    by_cases i0 : i = 0
    swap
    · exact simple fun h => absurd h i0
    by_cases j1 : j = 1
    · exact simple fun _ => j1
    -- `i = 0`, `j` is `2` or `3`; player `1` is `k` or `l`
    have special : ∀ o p : Fin 4, o ≠ p → i ≠ o → i ≠ p → j ≠ o → j ≠ p → o = 1 →
        y o - m v o < 0 → y p - m v p < 0 → y o - m v o + (y p - m v p) = E - b - uj →
        Beaten v y := by
      intro o p op io ip jo jp o1e no np sum
      have dd : i ≠ j ∧ i ≠ o ∧ i ≠ p ∧ j ≠ o ∧ j ≠ p ∧ o ≠ p := ⟨ij, io, ip, jo, jp, op⟩
      have yo := hy.1 o
      have yp := hy.1 p
      have mo := mnn o
      have mp := mnn p
      have mi0 : m v i = m v 0 := by rw [i0]
      have mo1 : m v o = m v 1 := by rw [o1e]
      have yo1 : y o = y 1 := by rw [o1e]
      -- `y_1 + b > δ`
      have key : δ v < y o + b := by
        by_contra c
        rw [not_lt] at c
        have : κ v ≤ (y p - m v p) + uj - uj := by
          have mjp : m v j + m v p = m v 2 + m v 3 := by
            have := sum_ijkl dd (m v)
            rw [mi0, mo1] at this
            linarith
          linarith
        have : y p - m v p + uj < uj := by linarith
        linarith [F.wide, F.δ0]
      have low : uj < min ((b + uj) / 2) (uj + (y o + b - δ v)) :=
        lt_min (by linarith) (by linarith)
      obtain ⟨γ, hγ⟩ : ∃ γ, γ = (uj + min ((b + uj) / 2) (uj + (y o + b - δ v))) / 2 := ⟨_, rfl⟩
      have c1 := min_le_left ((b + uj) / 2) (uj + (y o + b - δ v))
      have c2 := min_le_right ((b + uj) / 2) (uj + (y o + b - δ v))
      have g1 : uj < γ := by linarith
      have g2 : 2 * γ < b + uj := by linarith
      have g3 : γ < uj + (y o + b - δ v) := by linarith
      have smp := sum_ijkl dd (m v)
      have syp := sum_ijkl dd y
      have o0 : y o < m v o := by linarith
      have p0 : y p < m v p := by linarith
      have dm : δ v - γ < m v o := by
        have := F.a01
        have := F.dd
        linarith [F.m0]
      obtain ⟨xo, xp, a1, a2, b1, b2, e⟩ := fill2s (a := max (y o) (δ v - γ)) (A := m v o)
        (b := y p) (B := m v p) (s := m v o + m v p + E - 2 * γ) (max_lt o0 dm) p0 (by
          rcases max_cases (y o) (δ v - γ) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith)
        (by linarith)
      obtain ⟨x, xi, xj, eo, ep⟩ := vec dd (m v i + γ) (m v j + γ) xo xp
      have h1 : y o < x o := by rw [eo]; exact lt_of_le_of_lt (le_max_left _ _) a1
      have h01 : i = 0 → v {0, 1} ≤ x 0 + x 1 := fun _ => by
        have x0 : x 0 = m v 0 + γ := by rw [← i0, xi, mi0]
        have x1 : x 1 = xo := by rw [← o1e, eo]
        have := F.dd
        linarith [le_max_right (y o) (δ v - γ)]
      have t : x i + x j + x o + x p = v univ := by rw [xi, xj, eo, ep]; linarith
      have lt : ∀ s, s ≠ i → y s < x s := fun s si => by
        rcases mem_ijkl dd s with e' | e' | e' | e'
        · exact absurd e' si
        · rw [e', xj]; linarith
        · rw [e']; exact h1
        · rw [e', ep]; exact b1
      have n : ∀ s, 0 ≤ x s := fun s => by
        by_cases c : s = i
        · rw [c, xi]; linarith
        · linarith [lt s c, hy.1 s]
      have le : m v i ≤ x i := by rw [xi]; linarith
      have t' : x 0 + x 1 + x 2 + x 3 = v univ := by rw [← sum_ijkl dd]; exact t
      refine byT (mkPi n t' (pairs_of F H hy py n i le lt h01) i j o p dd (by rw [xi, xj]; ring)
        (by rw [xi]; linarith) (by rw [eo]; exact a2) (by rw [ep]; exact b2)) t' tot i le lt
    rcases mem_ijkl d 1 with e | e | e | e
    · rw [i0] at e; exact absurd e (by decide)
    · exact absurd e.symm j1
    · exact special k l kl ik il jk jl e.symm (by linarith) (by linarith) (by linarith)
    · exact special l k kl.symm il ik jl jk e.symm (by linarith) (by linarith) (by linarith)
  -- one positive excess
  rw [not_lt] at j0
  by_cases jz : uj < 0
  swap
  · have jz' : uj = 0 := le_antisymm j0 (not_lt.1 jz)
    by_cases kz : uk < 0
    swap
    · have kz' : uk = 0 := le_antisymm (by linarith) (not_lt.1 kz)
      have lz : ul < 0 := by linarith
      exact shape (b / 4) (by linarith) (by linarith) (by linarith) (by linarith)
    have lz : ul < 0 := by linarith
    -- exactly one zero
    have main : ∀ γ : ℝ, 0 < γ → 2 * γ < b → ∀ xk xl : ℝ, y k < xk → xk ≤ m v k → y l < xl →
        xl ≤ m v l → xk + xl = m v k + m v l + E - 2 * γ → ∀ x : Fin 4 → ℝ, x i = m v i + γ →
        x j = m v j + γ → x k = xk → x l = xl → (i = 0 → v {0, 1} ≤ x 0 + x 1) → Beaten v y := by
      intro γ g1 g2 xk xl k1 k2 l1 l2 sk x xi xj ek el h
      refine inPi x (by rw [xi, xj, ek, el]; linarith) (by rw [xi]; linarith)
        (by rw [xj]; linarith) (by rw [ek]; exact k1) (by rw [el]; exact l1) h i j k l d
        (by rw [xi, xj]; ring) (by rw [xi]; linarith) (by rw [ek]; exact k2)
        (by rw [el]; exact l2)
    have simple : (i = 0 → j = 1) → Beaten v y := by
      intro hij
      obtain ⟨γ, hγ⟩ : ∃ γ, γ = b / 4 := ⟨_, rfl⟩
      obtain ⟨xk, xl, k1, k2, l1, l2, e⟩ := fill2s (a := y k) (A := m v k) (b := y l)
        (B := m v l) (s := m v k + m v l + E - 2 * γ) (by linarith) (by linarith) (by linarith)
        (by linarith)
      obtain ⟨x, xi, xj, ek, el⟩ := vec d (m v i + γ) (m v j + γ) xk xl
      refine main γ (by linarith) (by linarith) xk xl k1 k2 l1 l2 e x xi xj ek el fun i0 => ?_
      have x0 : x 0 = m v 0 + γ := by rw [← i0, xi]
      exact h01m x (by rw [x0]; linarith [F.m0]) (by rw [← hij i0, xj]; linarith)
    by_cases i0 : i = 0
    swap
    · exact simple fun h => absurd h i0
    by_cases j1 : j = 1
    · exact simple fun _ => j1
    have special : ∀ o p : Fin 4, o ≠ p → i ≠ o → i ≠ p → j ≠ o → j ≠ p → o = 1 →
        y o - m v o < 0 → y p - m v p < 0 → y o - m v o + (y p - m v p) = E - b →
        Beaten v y := by
      intro o p op io ip jo jp o1e no np sum
      have dd : i ≠ j ∧ i ≠ o ∧ i ≠ p ∧ j ≠ o ∧ j ≠ p ∧ o ≠ p := ⟨ij, io, ip, jo, jp, op⟩
      have yo := hy.1 o
      have yp := hy.1 p
      have mo := mnn o
      have mp := mnn p
      have mi0 : m v i = m v 0 := by rw [i0]
      have mo1 : m v o = m v 1 := by rw [o1e]
      have κ0 : 0 < κ v := lt_of_lt_of_le F.δ0 F.wide
      obtain ⟨γ, hγ⟩ : ∃ γ, γ = min (b / 2) (κ v) / 2 := ⟨_, rfl⟩
      have c1 := min_le_left (b / 2) (κ v)
      have c2 := min_le_right (b / 2) (κ v)
      have g0 : 0 < γ := by
        have : 0 < min (b / 2) (κ v) := lt_min (by linarith) κ0
        linarith
      have g1 : γ < κ v := by linarith
      have g2 : 2 * γ < b := by linarith
      have smp := sum_ijkl dd (m v)
      have mjp : m v j + m v p = m v 2 + m v 3 := by
        rw [mi0, mo1] at smp; linarith
      have o0 : y o < m v o := by linarith
      have p0 : y p < m v p := by linarith
      have dm : δ v - γ < m v o := by
        have := F.a01
        have := F.dd
        linarith [F.m0]
      obtain ⟨xo, xp, a1, a2, b1, b2, e⟩ := fill2s (a := max (y o) (δ v - γ)) (A := m v o)
        (b := y p) (B := m v p) (s := m v o + m v p + E - 2 * γ) (max_lt o0 dm) p0 (by
          rcases max_cases (y o) (δ v - γ) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith)
        (by linarith)
      obtain ⟨x, xi, xj, eo, ep⟩ := vec dd (m v i + γ) (m v j + γ) xo xp
      have h1 : y o < x o := by rw [eo]; exact lt_of_le_of_lt (le_max_left _ _) a1
      have h01 : i = 0 → v {0, 1} ≤ x 0 + x 1 := fun _ => by
        have x0 : x 0 = m v 0 + γ := by rw [← i0, xi, mi0]
        have x1 : x 1 = xo := by rw [← o1e, eo]
        have := F.dd
        linarith [le_max_right (y o) (δ v - γ)]
      have t : x i + x j + x o + x p = v univ := by rw [xi, xj, eo, ep]; linarith
      have lt : ∀ s, s ≠ i → y s < x s := fun s si => by
        rcases mem_ijkl dd s with e' | e' | e' | e'
        · exact absurd e' si
        · rw [e', xj]; linarith
        · rw [e']; exact h1
        · rw [e', ep]; exact b1
      have n : ∀ s, 0 ≤ x s := fun s => by
        by_cases c : s = i
        · rw [c, xi]; linarith
        · linarith [lt s c, hy.1 s]
      have le : m v i ≤ x i := by rw [xi]; linarith
      have t' : x 0 + x 1 + x 2 + x 3 = v univ := by rw [← sum_ijkl dd]; exact t
      refine byT (mkPi n t' (pairs_of F H hy py n i le lt h01) i j o p dd (by rw [xi, xj]; ring)
        (by rw [xi]; linarith) (by rw [eo]; exact a2) (by rw [ep]; exact b2)) t' tot i le lt
    rcases mem_ijkl d 1 with e | e | e | e
    · rw [i0] at e; exact absurd e (by decide)
    · exact absurd e.symm j1
    · exact special k l kl ik il jk jl e.symm (by linarith) (by linarith) (by linarith)
    · exact special l k kl.symm il ik jl jk e.symm (by linarith) (by linarith) (by linarith)
  -- no other excess is zero: a core point
  have kz : uk < 0 := by linarith
  have lz : ul < 0 := by linarith
  have finC : ∀ x : Fin 4 → ℝ, x i = m v i → y j < x j → x j ≤ m v j → y k < x k → x k ≤ m v k →
      y l < x l → x l ≤ m v l → x i + x j + x k + x l = v univ →
      (i = 0 → v {0, 1} ≤ x 0 + x 1) → Beaten v y := by
    intro x xi j1 j2 k1 k2 l1 l2 t h01
    have lt : ∀ s, s ≠ i → y s < x s := fun s si => by
      rcases mem_ijkl d s with e | e | e | e
      · exact absurd e si
      all_goals rw [e]; assumption
    have n : ∀ s, 0 ≤ x s := fun s => by
      by_cases c : s = i
      · rw [c, xi]; exact mi
      · linarith [lt s c, hy.1 s]
    have le : ∀ s, x s ≤ m v s := fun s => by
      rcases mem_ijkl d s with e | e | e | e <;> rw [e]
      exacts [xi.le, j2, k2, l2]
    have t' : x 0 + x 1 + x 2 + x 3 = v univ := by rw [← sum_ijkl d]; exact t
    exact finish x (Or.inl ⟨⟨n, t'⟩, ⟨le 0, le 1, le 2, le 3⟩,
      pairs_of F H hy py n i xi.ge lt h01⟩) t xi.ge j1 k1 l1
  by_cases i0 : i = 0
  swap
  · obtain ⟨xj, xk, xl, a1, a2, b1, b2, c1, c2, e⟩ := fill3s (a := y j) (A := m v j)
      (b := y k) (B := m v k) (c' := y l) (C' := m v l) (s := v univ - m v i) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
    obtain ⟨x, xi, ej, ek, el⟩ := vec d (m v i) xj xk xl
    exact finC x xi (ej.symm ▸ a1) (ej.symm ▸ a2) (ek.symm ▸ b1) (ek.symm ▸ b2)
      (el.symm ▸ c1) (el.symm ▸ c2) (by rw [xi, ej, ek, el]; linarith) fun h => absurd h i0
  have special : ∀ o p q : Fin 4, i ≠ o ∧ i ≠ p ∧ i ≠ q ∧ o ≠ p ∧ o ≠ q ∧ p ≠ q → o = 1 →
      y o - m v o < 0 → y p - m v p < 0 → y q - m v q < 0 →
      y o - m v o + (y p - m v p) + (y q - m v q) = E - b → Beaten v y := by
    intro o p q dd o1e no np nq sum
    have yo := hy.1 o
    have yp := hy.1 p
    have yq := hy.1 q
    have mo := mnn o
    have mi0 : m v i = m v 0 := by rw [i0]
    have mo1 : m v o = m v 1 := by rw [o1e]
    have κ0 : 0 < κ v := lt_of_lt_of_le F.δ0 F.wide
    have smp := sum_ijkl dd (m v)
    have mpq : m v p + m v q = m v 2 + m v 3 := by
      rw [mi0, mo1] at smp; linarith
    have dm : δ v ≤ m v o := by
      have := F.a01
      have := F.dd
      linarith [F.m0]
    have o0 : y o < m v o := by linarith
    have p0 : y p < m v p := by linarith
    have q0 : y q < m v q := by linarith
    have dm' : max (y o) (δ v - b / 2) < m v o := max_lt o0 (by linarith)
    obtain ⟨xo, xp, xq, a1, a2, b1, b2, c1, c2, e⟩ := fill3s (a := max (y o) (δ v - b / 2))
      (A := m v o) (b := y p) (B := m v p) (c' := y q) (C' := m v q) (s := v univ - m v i)
      dm' p0 q0 (by
        have := F.dd
        have := F.kd
        rcases max_cases (y o) (δ v - b / 2) with ⟨h, -⟩ | ⟨h, -⟩
        · rw [h]
          linarith
        · rw [h]
          linarith)
      (by
        have := sum_ijkl dd (m v)
        linarith)
    obtain ⟨x, xi, eo, ep, eq⟩ := vec dd (m v i) xo xp xq
    have h1 : y o < x o := by rw [eo]; exact lt_of_le_of_lt (le_max_left _ _) a1
    have lt : ∀ s, s ≠ i → y s < x s := fun s si => by
      rcases mem_ijkl dd s with e' | e' | e' | e'
      · exact absurd e' si
      · rw [e']; exact h1
      · rw [e', ep]; exact b1
      · rw [e', eq]; exact c1
    have n : ∀ s, 0 ≤ x s := fun s => by
      by_cases c : s = i
      · rw [c, xi]; exact mi
      · linarith [lt s c, hy.1 s]
    have h01 : i = 0 → v {0, 1} ≤ x 0 + x 1 := fun _ => by
      have x0 : x 0 = m v 0 := by rw [← i0, xi]
      have x1 : x 1 = xo := by rw [← o1e, eo]
      have := F.dd
      linarith [le_max_right (y o) (δ v - b / 2)]
    have le : ∀ s, x s ≤ m v s := fun s => by
      rcases mem_ijkl dd s with e' | e' | e' | e' <;> rw [e']
      exacts [xi.le, eo ▸ a2, ep ▸ b2, eq ▸ c2]
    have t : x i + x o + x p + x q = v univ := by rw [xi, eo, ep, eq]; linarith
    have t' : x 0 + x 1 + x 2 + x 3 = v univ := by rw [← sum_ijkl dd]; exact t
    exact byT (Or.inl ⟨⟨n, t'⟩, ⟨le 0, le 1, le 2, le 3⟩, pairs_of F H hy py n i xi.ge lt h01⟩)
      t' tot i xi.ge lt
  rcases mem_ijkl d 1 with e | e | e | e
  · rw [i0] at e; exact absurd e (by decide)
  · exact special j k l ⟨ij, ik, il, jk, jl, kl⟩ e.symm (by linarith) (by linarith) (by linarith)
      (by linarith)
  · exact special k j l ⟨ik, ij, il, jk.symm, kl, jl⟩ e.symm (by linarith) (by linarith)
      (by linarith) (by linarith)
  · exact special l j k ⟨il, ij, ik, jl.symm, kl.symm, jk⟩ e.symm (by linarith) (by linarith)
      (by linarith) (by linarith)

/-! ## The theorem -/

/-- **Theorem E**. -/
theorem theoremE (H : Hyp v) : IsStable v (W v) := by
  have F := H.facts
  have imp : ∀ x : Fin 4 → ℝ, x ∈ imputations v ↔ Imp v x := fun x => by
    unfold imputations Imp
    rw [Set.mem_setOf_eq, sum_four, and_comm]
    exact and_congr_left fun _ => forall_congr' fun i => by rw [H.zero]
  have sub : W v ⊆ imputations v := fun x hx => (imp x).2 (by
    rcases hx with h | h | h
    exacts [h.1, h.1, h.1])
  refine isStable_of sub (fun x hx y hy dom => ?_) (fun y hy out => ?_)
  · have xi := (imp x).1 (sub hx)
    have yi := (imp y).1 (sub hy)
    refine internal F hx hy ?_
    obtain ⟨S, ne, le, lt⟩ := dom
    have cases : ∀ S : Finset (Fin 4), S = ∅ ∨ (∃ a, S = {a}) ∨
        S = {0, 1} ∨ S = {0, 2} ∨ S = {0, 3} ∨ S = {1, 2} ∨ S = {1, 3} ∨ S = {2, 3} ∨
        (∃ r, S = univ.erase r) ∨ S = univ := by decide
    rcases cases S with e | ⟨a, e⟩ | e | e | e | e | e | e | ⟨r, e⟩ | e <;> subst e
    · exact absurd ne not_nonempty_empty
    · rw [sum_singleton, H.zero] at le
      linarith [lt a (mem_singleton_self _), yi.1 a]
    iterate 6
      rw [sum_pair (by decide)] at le
      unfold Dom
      first
        | exact Or.inl ⟨lt 0 (by decide), lt 1 (by decide), le⟩
        | exact Or.inr (Or.inl ⟨lt 0 (by decide), lt 2 (by decide), le⟩)
        | exact Or.inr (Or.inr (Or.inl ⟨lt 0 (by decide), lt 3 (by decide), le⟩))
        | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨lt 1 (by decide), lt 2 (by decide), le⟩)))
        | exact Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl ⟨lt 1 (by decide), lt 3 (by decide), le⟩))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl ⟨lt 2 (by decide), lt 3 (by decide), le⟩)))))
    · have s1 := sum_erase_add univ x (mem_univ r)
      have s2 := sum_lt_sum_of_nonempty ne lt
      have s3 := sum_erase_add univ y (mem_univ r)
      rw [xi.total] at s1
      rw [yi.total] at s3
      have xr : m v r ≤ x r := by unfold m; linarith
      obtain ⟨x', w, d⟩ : Beaten v y := byT hx xi.2 yi.2 r xr fun t tr =>
        lt t (mem_erase.2 ⟨tr, mem_univ _⟩)
      have : x r < y r := by linarith
      unfold Dom
      iterate 6 refine Or.inr ?_
      have h : ∀ t, t ≠ r → y t < x t := fun t tr => lt t (mem_erase.2 ⟨tr, mem_univ _⟩)
      fin_cases r
      · exact Or.inl ⟨xr, this, h 1 (by decide), h 2 (by decide), h 3 (by decide)⟩
      · exact Or.inr (Or.inl ⟨xr, this, h 0 (by decide), h 2 (by decide), h 3 (by decide)⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨xr, this, h 0 (by decide), h 1 (by decide),
          h 3 (by decide)⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨xr, this, h 0 (by decide), h 1 (by decide),
          h 2 (by decide)⟩))
    · have s := sum_lt_sum_of_nonempty ne lt
      rw [xi.total, yi.total] at s
      exact absurd s (lt_irrefl _)
  · have yi := (imp y).1 hy
    have finish : Beaten v y → ∃ x ∈ W v, Dominates v x y := by
      rintro ⟨x, w, d⟩
      refine ⟨x, w, ?_⟩
      have xi := (imp x).1 (sub w)
      have two : ∀ a b : Fin 4, a ≠ b → y a < x a → y b < x b → x a + x b ≤ v {a, b} →
          Dominates v x y := fun a b ab h1 h2 h3 =>
        ⟨{a, b}, insert_nonempty _ _, by rw [sum_pair ab]; exact h3, fun t ht => by
          rcases mem_insert.1 ht with e | ht
          · rw [e]; exact h1
          · rw [mem_singleton.1 ht]; exact h2⟩
      have three : ∀ r : Fin 4, m v r ≤ x r → (∀ t, t ≠ r → y t < x t) → Dominates v x y := by
        intro r h1 h2
        refine ⟨univ.erase r, ?_, ?_, fun t ht => h2 t (mem_erase.1 ht).1⟩
        · exact card_pos.1 (by rw [card_erase_of_mem (mem_univ _)]; decide)
        · have s := sum_erase_add univ x (mem_univ r)
          rw [xi.total] at s
          unfold m at h1
          linarith
      unfold Dom at d
      rcases d with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ |
        ⟨r, -, a, b, c⟩ | ⟨r, -, a, b, c⟩ | ⟨r, -, a, b, c⟩ | ⟨r, -, a, b, c⟩
      · exact two 0 1 (by decide) a b c
      · exact two 0 2 (by decide) a b c
      · exact two 0 3 (by decide) a b c
      · exact two 1 2 (by decide) a b c
      · exact two 1 3 (by decide) a b c
      · exact two 2 3 (by decide) a b c
      · refine three 0 r fun t ht => ?_
        fin_cases t
        exacts [absurd rfl ht, a, b, c]
      · refine three 1 r fun t ht => ?_
        fin_cases t
        exacts [a, absurd rfl ht, b, c]
      · refine three 2 r fun t ht => ?_
        fin_cases t
        exacts [a, b, absurd rfl ht, c]
      · refine three 3 r fun t ht => ?_
        fin_cases t
        exacts [a, b, c, absurd rfl ht]
    refine finish ?_
    by_cases p01 : y 0 + y 1 < v {0, 1}
    · exact beat01 F yi p01 out
    by_cases p23 : y 2 + y 3 < v {2, 3}
    · exact beat23 F yi p23
    by_cases p02 : y 0 + y 2 < v {0, 2}
    · exact beat02 F yi p02
    by_cases p03 : y 0 + y 3 < v {0, 3}
    · exact beat03 F yi p03
    by_cases p12 : y 1 + y 2 < v {1, 2}
    · exact beat12 F yi p12
    by_cases p13 : y 1 + y 3 < v {1, 3}
    · exact beat13 F yi p13
    exact beatII H yi ⟨not_lt.1 p01, not_lt.1 p02, not_lt.1 p03, not_lt.1 p12, not_lt.1 p13,
      not_lt.1 p23⟩ out

/-! ## A member -/

/-- Worths in tenths: the pair `{0,1}` is `2`, the other pairs `1`, `N - 0` is `9`, `N - 1` is
`3`, the other triples `7`. -/
def tenths (S : Finset (Fin 4)) : ℕ :=
  if S.card ≤ 1 then 0
  else if S.card = 2 then (if S = {0, 1} then 2 else 1)
  else if S.card = 3 then (if 0 ∉ S then 9 else if 1 ∉ S then 3 else 7)
  else 10

noncomputable def member : Finset (Fin 4) → ℝ := fun S => (tenths S : ℝ) / 10

set_option maxRecDepth 100000 in
lemma tenths_add : ∀ S U : Finset (Fin 4), Disjoint S U → tenths S + tenths U ≤ tenths (S ∪ U) := by
  decide

lemma member_hyp : Hyp member := by
  have val : ∀ (S : Finset (Fin 4)) (n : ℕ), tenths S = n → member S = n / 10 :=
    fun S n h => by unfold member; rw [h]
  have m0 : m member 0 = 1 / 10 := by
    unfold m; rw [val univ 10 (by decide), val (univ.erase 0) 9 (by decide)]; norm_num
  have m1 : m member 1 = 7 / 10 := by
    unfold m; rw [val univ 10 (by decide), val (univ.erase 1) 3 (by decide)]; norm_num
  have m2 : m member 2 = 3 / 10 := by
    unfold m; rw [val univ 10 (by decide), val (univ.erase 2) 7 (by decide)]; norm_num
  have m3 : m member 3 = 3 / 10 := by
    unfold m; rw [val univ 10 (by decide), val (univ.erase 3) 7 (by decide)]; norm_num
  have p01 : member {0, 1} = 2 / 10 := by rw [val _ 2 (by decide)]; norm_num
  have nU : member univ = 1 := by rw [val univ 10 (by decide)]; norm_num
  refine ⟨fun i => ?_, fun S U d => ?_, ?_, fun k l kl n => ?_, ?_, ?_⟩
  · rw [val _ 0 (by unfold tenths; rw [if_pos (by rw [card_singleton])])]; norm_num
  · unfold member
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast tenths_add S U d) (by norm_num)
  · rw [nU, m0, m1, m2, m3]; norm_num
  · have h : ∀ k l : Fin 4, k ≠ l → ({k, l} : Finset (Fin 4)) ≠ {0, 1} → tenths {k, l} = 1 := by
      decide
    by_cases e : ({k, l} : Finset (Fin 4)) = {0, 1}
    · have : ∀ k l : Fin 4, k ≠ l → ({k, l} : Finset (Fin 4)) = {0, 1} → ¬ (k = 0 ∧ l = 1) →
          k = 1 := by decide
      rw [e, p01, this k l kl e n, m1]; norm_num
    · rw [val _ 1 (h k l kl e)]
      fin_cases k <;> simp [m0, m1, m2, m3] <;> norm_num
  · unfold δ; rw [p01, m0]; norm_num
  · unfold δ κ; rw [p01, m0, m2, m3, nU]; norm_num

/-- The member has a stable set. -/
theorem member_solvable : Solvable member := ⟨_, theoremE member_hyp⟩

end VNM.TheoremE

#print axioms VNM.TheoremE.theoremE
#print axioms VNM.TheoremE.member_solvable
