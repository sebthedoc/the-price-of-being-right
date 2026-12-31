import StableSets

/-!
The set of EXISTENCE §17.2 / §18.2 (core, raised surface, two strips, slivers) for four players
with **general** worths (v46, sha256 543eea34…).  Players `0,1,2,3` are `X, v, Y, u`.
`internal`: internal stability for unequal worths, under the hypotheses the proof uses.
`stable17`: external stability as well, for equal pairs (§17.2).
External stability for unequal worths is false in general (the walls of Appendix J) and is not
claimed.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Finset

namespace VNM.Shape

/-- `v N`, the six pairs, the caps `h1` of `v` and `h2` of `u`, and `r0 = v(vYu)`, `r3 = v(Xvu)`. -/
structure P where
  q : ℝ
  axv : ℝ
  axy : ℝ
  axu : ℝ
  avy : ℝ
  avu : ℝ
  ayu : ℝ
  h1 : ℝ
  h2 : ℝ
  r0 : ℝ
  r3 : ℝ

variable (p : P)

/-- The smallest mixed pair. -/
noncomputable def om : ℝ := min (min p.axv p.axu) (min p.avy p.ayu)

noncomputable def lu (x : Fin 4 → ℝ) : ℝ := max (max (p.axu - x 0) (p.ayu - x 2)) p.h2
noncomputable def lv (x : Fin 4 → ℝ) : ℝ := max (max (p.axv - x 0) (p.avy - x 2)) p.h1
noncomputable def cl (x : Fin 4 → ℝ) : ℝ := max (-om p) (min (x 0 - x 2) (om p))

/-- What `u` gets on the raised surface. -/
noncomputable def su (x : Fin 4 → ℝ) : ℝ :=
  max (lu p x) (min ((p.q - x 0 - x 2 + cl p x) / 2) (p.q - x 0 - x 2 - lv p x))

def Pay (x : Fin 4 → ℝ) : Prop := (∀ i, 0 ≤ x i) ∧ x 0 + x 1 + x 2 + x 3 = p.q

def Pairs (x : Fin 4 → ℝ) : Prop :=
  p.axv ≤ x 0 + x 1 ∧ p.axy ≤ x 0 + x 2 ∧ p.axu ≤ x 0 + x 3 ∧ p.avy ≤ x 1 + x 2 ∧
    p.avu ≤ x 1 + x 3 ∧ p.ayu ≤ x 2 + x 3

def Core (x : Fin 4 → ℝ) : Prop :=
  x 3 ≤ p.h2 ∧ x 1 ≤ p.h1 ∧ x 0 ≤ p.q - p.r0 ∧ x 2 ≤ p.q - p.r3 ∧ Pairs p x

def Surf (x : Fin 4 → ℝ) : Prop :=
  p.axy ≤ x 0 + x 2 ∧ lu p x + lv p x ≤ p.q - x 0 - x 2 ∧ x 3 = su p x

def Strip (x : Fin 4 → ℝ) : Prop :=
  x 1 + x 3 = p.avu ∧ ((p.h2 ≤ x 3 ∧ p.axv ≤ x 1 + x 0 ∧ p.avy ≤ x 1 + x 2) ∨
    (p.h1 ≤ x 1 ∧ p.axu ≤ x 3 + x 0 ∧ p.ayu ≤ x 3 + x 2))

def SlXu (x : Fin 4 → ℝ) : Prop :=
  p.axv - p.h1 ≤ x 0 ∧ x 0 ≤ p.axu - p.h2 ∧ x 0 + x 3 = p.axu ∧ p.avu - x 3 ≤ x 1 ∧
    p.axv - x 0 ≤ x 1 ∧ x 1 ≤ p.h1

def SlXv (x : Fin 4 → ℝ) : Prop :=
  p.axu - p.h2 ≤ x 0 ∧ x 0 ≤ p.axv - p.h1 ∧ x 0 + x 1 = p.axv ∧ p.avu - x 1 ≤ x 3 ∧
    p.axu - x 0 ≤ x 3 ∧ x 3 ≤ p.h2

def SlYu (x : Fin 4 → ℝ) : Prop :=
  p.avy - p.h1 ≤ x 2 ∧ x 2 ≤ p.ayu - p.h2 ∧ x 2 + x 3 = p.ayu ∧ p.avu - x 3 ≤ x 1 ∧
    p.avy - x 2 ≤ x 1 ∧ x 1 ≤ p.h1

def SlYv (x : Fin 4 → ℝ) : Prop :=
  p.ayu - p.h2 ≤ x 2 ∧ x 2 ≤ p.avy - p.h1 ∧ x 2 + x 1 = p.avy ∧ p.avu - x 1 ≤ x 3 ∧
    p.ayu - x 2 ≤ x 3 ∧ x 3 ≤ p.h2

/-- The set. -/
def W : Set (Fin 4 → ℝ) :=
  {x | Pay p x ∧ (Core p x ∨ Surf p x ∨ Strip p x ∨ SlXu p x ∨ SlXv p x ∨ SlYu p x ∨ SlYv p x)}

/-- The game. -/
structure Game (w : Finset (Fin 4) → ℝ) : Prop where
  single : ∀ i, w {i} = 0
  all : w univ = p.q
  xv : w {0, 1} = p.axv
  xy : w {0, 2} = p.axy
  xu : w {0, 3} = p.axu
  vy : w {1, 2} = p.avy
  vu : w {1, 3} = p.avu
  yu : w {2, 3} = p.ayu
  tu : w {0, 1, 2} = p.q - p.h2
  tv : w {0, 2, 3} = p.q - p.h1
  tx : w {1, 2, 3} = p.r0
  ty : w {0, 1, 3} = p.r3

/-- What internal stability uses.  No XY-face condition (K3) and no (K6). -/
structure Int : Prop where
  om0 : 0 ≤ om p
  k1a : p.axu + p.avu - p.axv ≤ 2 * p.h2
  k1b : p.ayu + p.avu - p.avy ≤ 2 * p.h2
  k1c : p.axu + p.ayu - p.axy ≤ 2 * p.h2
  k1d : p.axv + p.avu - p.axu ≤ 2 * p.h1
  k1e : p.avy + p.avu - p.ayu ≤ 2 * p.h1
  k1f : p.axv + p.avy - p.axy ≤ 2 * p.h1
  k2a : p.r0 ≤ p.ayu + p.h1
  k2b : p.r0 ≤ p.avy + p.h2
  k2c : p.r3 ≤ p.axv + p.h2
  k2d : p.r3 ≤ p.axu + p.h1
  k4a : 2 * p.r0 + om p ≤ p.q + p.h1 + p.h2
  k4b : 2 * p.r3 + om p ≤ p.q + p.h1 + p.h2
  k5a : p.r0 ≤ om p + p.h1 + p.avy
  k5b : p.r0 ≤ p.avy - p.avu + p.h1 + 2 * p.h2
  k5c : p.r0 ≤ p.ayu - p.avu + p.h2 + 2 * p.h1
  k5d : p.r3 ≤ om p + p.h2 + p.axu
  k5e : p.r3 ≤ p.axu - p.avu + p.h2 + 2 * p.h1
  k5f : p.r3 ≤ p.axv - p.avu + p.h1 + 2 * p.h2
  s1 : p.r0 + p.axv ≤ p.q + p.h1
  s2 : p.r3 + p.ayu ≤ p.q + p.h2
  s3 : p.r0 + (p.axu - p.h2) < p.q
  s4 : p.r0 + (p.axv - p.h1) < p.q
  s5 : p.r3 + (p.avy - p.h1) < p.q
  s6 : p.r3 + (p.ayu - p.h2) < p.q
  d1 : p.avu + p.axy ≤ p.q
  d2 : p.axu + p.avy ≤ p.q
  d3 : p.axv + p.ayu ≤ p.q
  g1 : p.axy + p.axu + p.h1 ≤ p.q
  g2 : p.axy + p.avy + p.h2 ≤ p.q
  g3 : p.axy + p.axv + p.h2 ≤ p.q
  g4 : p.axy + p.ayu + p.h1 ≤ p.q
  g5 : p.axu + p.ayu + p.h1 ≤ p.q + p.h2
  g6 : p.axv + p.avy + p.h2 ≤ p.q + p.h1

/-! ## The symmetry `X ↔ Y`, `u ↔ v` -/

def sw : P :=
  ⟨p.q, p.ayu, p.axy, p.avy, p.axu, p.avu, p.axv, p.h2, p.h1, p.r3, p.r0⟩

def sg : Fin 4 → Fin 4 := ![2, 3, 0, 1]

lemma sg_sg (i : Fin 4) : sg (sg i) = i := by fin_cases i <;> rfl

lemma om_sw : om (sw p) = om p := by
  unfold om sw
  dsimp only
  rw [min_comm p.ayu p.avy, min_comm p.axu p.axv, min_comm (min p.avy p.ayu)]

variable {p}

lemma Int.sw (H : Int p) : Int (sw p) := by
  have e := om_sw p
  exact
    { om0 := e ▸ H.om0
      k1a := H.k1e
      k1b := H.k1d
      k1c := by show p.avy + p.axv - p.axy ≤ 2 * p.h1; linarith [H.k1f]
      k1d := H.k1b
      k1e := H.k1a
      k1f := by show p.ayu + p.axu - p.axy ≤ 2 * p.h2; linarith [H.k1c]
      k2a := H.k2c
      k2b := H.k2d
      k2c := H.k2a
      k2d := H.k2b
      k4a := by rw [e]; show 2 * p.r3 + om p ≤ p.q + p.h2 + p.h1; linarith [H.k4b]
      k4b := by rw [e]; show 2 * p.r0 + om p ≤ p.q + p.h2 + p.h1; linarith [H.k4a]
      k5a := by rw [e]; exact H.k5d
      k5b := H.k5e
      k5c := H.k5f
      k5d := by rw [e]; exact H.k5a
      k5e := H.k5b
      k5f := H.k5c
      s1 := H.s2
      s2 := H.s1
      s3 := H.s5
      s4 := H.s6
      s5 := H.s3
      s6 := H.s4
      d1 := H.d1
      d2 := by show p.avy + p.axu ≤ p.q; linarith [H.d2]
      d3 := by show p.ayu + p.axv ≤ p.q; linarith [H.d3]
      g1 := H.g2
      g2 := H.g1
      g3 := H.g4
      g4 := H.g3
      g5 := by show p.avy + p.axv + p.h2 ≤ p.q + p.h1; linarith [H.g6]
      g6 := by show p.ayu + p.axu + p.h1 ≤ p.q + p.h2; linarith [H.g5] }

lemma flip_clip {R l k m : ℝ} (h : l + k ≤ R) :
    R - max l (min m (R - k)) = max k (min (R - m) (R - l)) := by
  rcases le_total m (R - k) with a | a <;> rcases le_total l m with b | b <;>
    rcases le_total (R - m) (R - l) with c | c <;> rcases le_total k (R - m) with d | d <;>
    simp only [min_def, max_def] <;> split_ifs <;> linarith

lemma W_sw (om0 : 0 ≤ om p) {x : Fin 4 → ℝ} (hx : x ∈ W p) : (x ∘ sg) ∈ W (sw p) := by
  obtain ⟨⟨x0, tot⟩, cases⟩ := hx
  have e0 : (x ∘ sg) 0 = x 2 := rfl
  have e1 : (x ∘ sg) 1 = x 3 := rfl
  have e2 : (x ∘ sg) 2 = x 0 := rfl
  have e3 : (x ∘ sg) 3 = x 1 := rfl
  refine ⟨⟨fun i => x0 _, by rw [e0, e1, e2, e3]; show _ = p.q; linarith⟩, ?_⟩
  rcases cases with c | c | c | c | c | c | c
  · obtain ⟨c1, c2, c3, c4, q1, q2, q3, q4, q5, q6⟩ := c
    refine Or.inl ⟨c2, c1, c4, c3, ?_⟩
    unfold Pairs sw
    simp only [e0, e1, e2, e3]
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · obtain ⟨c1, c2, c3⟩ := c
    have elu : lu (sw p) (x ∘ sg) = lv p x := by
      unfold lu lv sw
      simp only [e0, e2]
      rw [max_comm (p.avy - x 2)]
    have elv : lv (sw p) (x ∘ sg) = lu p x := by
      unfold lu lv sw
      simp only [e0, e2]
      rw [max_comm (p.ayu - x 2)]
    have ecl : cl (sw p) (x ∘ sg) = -cl p x := by
      unfold cl
      rw [om_sw, e0, e2]
      rcases le_total (x 0 - x 2) (om p) with a | a <;>
        rcases le_total (-om p) (x 0 - x 2) with b | b <;>
        simp only [min_def, max_def] <;> split_ifs <;> linarith
    refine Or.inr (Or.inl ⟨?_, ?_, ?_⟩)
    · rw [e0, e2]; show p.axy ≤ _; linarith
    · rw [elu, elv, e0, e2]; show _ ≤ p.q - x 2 - x 0; linarith
    · rw [e3]
      unfold su
      rw [elu, elv, ecl, e0, e2]
      have h1 : x 1 = (p.q - x 0 - x 2) - su p x := by rw [← c3]; linarith
      unfold su at h1
      rw [flip_clip c2] at h1
      rw [h1]
      show _ = max (lv p x) (min ((p.q - x 2 - x 0 + -cl p x) / 2) (p.q - x 2 - x 0 - lu p x))
      have a : p.q - x 0 - x 2 - (p.q - x 0 - x 2 + cl p x) / 2 =
          (p.q - x 2 - x 0 + -cl p x) / 2 := by ring
      have b : p.q - x 0 - x 2 - lu p x = p.q - x 2 - x 0 - lu p x := by ring
      rw [a, b]
  · obtain ⟨c1, c2⟩ := c
    refine Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩))
    · rw [e1, e3]; show _ = p.avu; linarith
    · unfold sw
      simp only [e0, e1, e2, e3]
      rcases c2 with ⟨a, b, d⟩ | ⟨a, b, d⟩
      · exact Or.inr ⟨a, by linarith, by linarith⟩
      · exact Or.inl ⟨a, by linarith, by linarith⟩
  · obtain ⟨a, b, c', d, e, f⟩ := c
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a, b, c', d, e, f⟩)))))
  · obtain ⟨a, b, c', d, e, f⟩ := c
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, c', d, e, f⟩)))))
  · obtain ⟨a, b, c', d, e, f⟩ := c
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, c', d, e, f⟩))))
  · obtain ⟨a, b, c', d, e, f⟩ := c
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, c', d, e, f⟩)))

/-! ## Every point satisfies every pair -/

lemma su_bounds {x : Fin 4 → ℝ} (h : lu p x + lv p x ≤ p.q - x 0 - x 2) :
    lu p x ≤ su p x ∧ su p x ≤ p.q - x 0 - x 2 - lv p x :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

/-- The bounds of a surface point. -/
lemma surf_bounds {x : Fin 4 → ℝ} (pay : Pay p x) (c : Surf p x) :
    p.axu - x 0 ≤ x 3 ∧ p.ayu - x 2 ≤ x 3 ∧ p.h2 ≤ x 3 ∧
      p.axv - x 0 ≤ x 1 ∧ p.avy - x 2 ≤ x 1 ∧ p.h1 ≤ x 1 := by
  obtain ⟨c1, c2, c3⟩ := c
  have b := su_bounds c2
  rw [← c3] at b
  have t := pay.2
  have l1 : p.axu - x 0 ≤ lu p x := (le_max_left _ _).trans (le_max_left _ _)
  have l2 : p.ayu - x 2 ≤ lu p x := (le_max_right _ _).trans (le_max_left _ _)
  have l3 : p.h2 ≤ lu p x := le_max_right _ _
  have m1 : p.axv - x 0 ≤ lv p x := (le_max_left _ _).trans (le_max_left _ _)
  have m2 : p.avy - x 2 ≤ lv p x := (le_max_right _ _).trans (le_max_left _ _)
  have m3 : p.h1 ≤ lv p x := le_max_right _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith [b.1, b.2]

lemma pairs_of (H : Int p) {x : Fin 4 → ℝ} (hx : x ∈ W p) : Pairs p x := by
  -- first the pieces that are not images under the symmetry
  have main : ∀ (p : P), Int p → ∀ x : Fin 4 → ℝ, Pay p x →
      (Surf p x ∨ Strip p x ∨ SlXu p x ∨ SlXv p x) → Pairs p x := by
    intro p H x pay c
    have t := pay.2
    have n0 := pay.1 0
    have n1 := pay.1 1
    have n2 := pay.1 2
    have n3 := pay.1 3
    unfold Pairs
    rcases c with c | c | c | c
    · have b := surf_bounds pay c
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := b
      have c1 := c.1
      have := H.k1a
      have := H.k1d
      exact ⟨by linarith, c1, by linarith, by linarith, by linarith, by linarith⟩
    · obtain ⟨c1, c2⟩ := c
      have := H.d1
      rcases c2 with ⟨a, b, d⟩ | ⟨a, b, d⟩
      · have := H.k1a
        have := H.k1b
        exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
      · have := H.k1d
        have := H.k1e
        exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · obtain ⟨a, b, c', d, e, f⟩ := c
      have := H.g1
      have := H.g5
      have := H.d2
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · obtain ⟨a, b, c', d, e, f⟩ := c
      have := H.g3
      have := H.g6
      have := H.d3
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have pay := hx.1
  rcases hx.2 with c | c | c | c | c | c | c
  · exact c.2.2.2.2
  · exact main p H x pay (Or.inl c)
  · exact main p H x pay (Or.inr (Or.inl c))
  · exact main p H x pay (Or.inr (Or.inr (Or.inl c)))
  · exact main p H x pay (Or.inr (Or.inr (Or.inr c)))
  all_goals
    have t := pay.2
    have n := pay.1
    have y : (x ∘ sg) ∈ W (sw p) := W_sw H.om0 hx
    have e0 : (x ∘ sg) 0 = x 2 := rfl
    have e1 : (x ∘ sg) 1 = x 3 := rfl
    have e2 : (x ∘ sg) 2 = x 0 := rfl
    have e3 : (x ∘ sg) 3 = x 1 := rfl
    have key : SlXv (sw p) (x ∘ sg) ∨ SlXu (sw p) (x ∘ sg) := by
      first
        | exact Or.inl (by
            obtain ⟨a, b, c', d, e, f⟩ := c
            exact ⟨a, b, c', d, e, f⟩)
        | exact Or.inr (by
            obtain ⟨a, b, c', d, e, f⟩ := c
            exact ⟨a, b, c', d, e, f⟩)
    have r := main (sw p) H.sw (x ∘ sg) y.1 (by
      rcases key with k | k
      exacts [Or.inr (Or.inr (Or.inr k)), Or.inr (Or.inr (Or.inl k))])
    unfold Pairs sw at r
    simp only [e0, e1, e2, e3] at r
    obtain ⟨r1, r2, r3, r4, r5, r6⟩ := r
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-! ## The two kinds of triple -/

/-- No domination through `{X, v, Y}`. -/
lemma Tu (H : Int p) {x y : Fin 4 → ℝ} (hx : x ∈ W p) (hy : y ∈ W p) (h3 : p.h2 ≤ x 3)
    (l0 : y 0 < x 0) (l1 : y 1 < x 1) (l2 : y 2 < x 2) : False := by
  have px := pairs_of H hx
  have py := pairs_of H hy
  obtain ⟨x01, x02, x03, x12, x13, x23⟩ := px
  obtain ⟨y01, y02, y03, y12, y13, y23⟩ := py
  have tx := hx.1.2
  have ty := hy.1.2
  have u : x 3 < y 3 := by linarith
  have hu : p.h2 < y 3 := lt_of_le_of_lt h3 u
  rcases hy.2 with c | c | c | c | c | c | c
  · exact absurd c.1 (not_le.2 hu)
  · have by' := surf_bounds hy.1 c
    rcases hx.2 with d | d | d | d | d | d | d
    · linarith [d.2.1, by'.2.2.2.2.2]
    · -- both on the surface: `v` does not increase with `X` and `Y`
      have bx := su_bounds d.2.1
      have cy := su_bounds c.2.1
      have ex : x 1 = p.q - x 0 - x 2 - su p x := by rw [← d.2.2]; linarith
      have ey : y 1 = p.q - y 0 - y 2 - su p y := by rw [← c.2.2]; linarith
      unfold su at ex ey
      rw [flip_clip d.2.1] at ex
      rw [flip_clip c.2.1] at ey
      have m1 : lv p x ≤ lv p y :=
        max_le_max (max_le_max (by linarith) (by linarith)) le_rfl
      have m2 : p.q - x 0 - x 2 - (p.q - x 0 - x 2 + cl p x) / 2 ≤
          p.q - y 0 - y 2 - (p.q - y 0 - y 2 + cl p y) / 2 := by
        have lip : cl p y - cl p x ≤ (x 0 - y 0) + (x 2 - y 2) := by
          unfold cl
          have om0 := H.om0
          rcases le_total (x 0 - x 2) (om p) with a | a <;>
            rcases le_total (-om p) (x 0 - x 2) with b | b <;>
            rcases le_total (y 0 - y 2) (om p) with a' | a' <;>
            rcases le_total (-om p) (y 0 - y 2) with b' | b' <;>
            simp only [min_def, max_def] <;> split_ifs <;> linarith
        linarith
      have m3 : p.q - x 0 - x 2 - lu p x ≤ p.q - y 0 - y 2 - lu p y := by
        have : lu p y ≤ lu p x + (x 0 - y 0) + (x 2 - y 2) := by
          refine max_le (max_le ?_ ?_) ?_
          · have := (le_max_left (p.axu - x 0) (p.ayu - x 2)).trans (le_max_left _ p.h2)
            unfold lu; linarith
          · have := (le_max_right (p.axu - x 0) (p.ayu - x 2)).trans (le_max_left _ p.h2)
            unfold lu; linarith
          · have := le_max_right (max (p.axu - x 0) (p.ayu - x 2)) p.h2
            unfold lu; linarith
        linarith
      have : x 1 ≤ y 1 := by
        rw [ex, ey]
        exact max_le_max m1 (min_le_min m2 m3)
      linarith
    · have := H.k1a
      have := H.k1d
      linarith [d.1, by'.2.2.2.2.2]
    · linarith [d.2.2.2.2.2, by'.2.2.2.2.2]
    · linarith [d.2.2.1]
    · linarith [d.2.2.2.2.2, by'.2.2.2.2.2]
    · linarith [d.2.2.1]
  · linarith [c.1]
  · linarith [c.2.2.1]
  · exact absurd c.2.2.2.2.2 (not_le.2 hu)
  · linarith [c.2.2.1]
  · exact absurd c.2.2.2.2.2 (not_le.2 hu)

/-- No domination through `{v, Y, u}`. -/
lemma TX (H : Int p) {x y : Fin 4 → ℝ} (hx : x ∈ W p) (hy : y ∈ W p) (h0 : p.q - p.r0 ≤ x 0)
    (l1 : y 1 < x 1) (l2 : y 2 < x 2) (l3 : y 3 < x 3) : False := by
  obtain ⟨x01, x02, x03, x12, x13, x23⟩ := pairs_of H hx
  obtain ⟨y01, y02, y03, y12, y13, y23⟩ := pairs_of H hy
  have tx := hx.1.2
  have ty := hy.1.2
  have n2 := hy.1.1 2
  have X : x 0 < y 0 := by linarith
  -- the floor of `y`
  have fl : y ∈ W p → Surf p y ∨ Strip p y ∨ SlYu p y ∨ SlYv p y →
      p.h2 ≤ y 3 ∨ p.h1 ≤ y 1 := by
    intro _ c
    rcases c with c | c | c | c
    · exact Or.inl (surf_bounds hy.1 c).2.2.1
    · rcases c.2 with d | d
      exacts [Or.inl d.1, Or.inr d.1]
    · exact Or.inl (by linarith [c.2.1, c.2.2.1])
    · exact Or.inr (by linarith [c.2.1, c.2.2.1])
  have ycase : Surf p y ∨ Strip p y ∨ SlYu p y ∨ SlYv p y := by
    rcases hy.2 with c | c | c | c | c | c | c
    · linarith [c.2.2.1]
    · exact Or.inl c
    · exact Or.inr (Or.inl c)
    · linarith [c.2.2.1]
    · linarith [c.2.2.1]
    · exact Or.inr (Or.inr (Or.inl c))
    · exact Or.inr (Or.inr (Or.inr c))
  rcases hx.2 with d | d | d | d | d | d | d
  · rcases fl hy ycase with f | f
    · linarith [d.1]
    · linarith [d.2.1]
  swap
  · linarith [d.1]
  swap
  · linarith [d.2.1, H.s3]
  swap
  · linarith [d.2.1, H.s4]
  swap
  · linarith [d.2.2.1]
  swap
  · linarith [d.2.2.1]
  have bx := surf_bounds hx.1 d
  rcases ycase with c | c | c | c
  · have by' := surf_bounds hy.1 c
    have om0 := H.om0
    have x2le : om p ≤ x 0 - x 2 := by linarith [H.k4a, bx.2.2.1, bx.2.2.2.2.2]
    have ecl : cl p x = om p := by
      unfold cl
      rw [min_eq_right x2le, max_eq_right (by linarith)]
    have elv : lv p x ≤ lv p y := by
      refine max_le (max_le ?_ ?_) (le_max_right _ _)
      · exact (show p.axv - x 0 ≤ p.h1 by linarith [H.s1]).trans (le_max_right _ _)
      · exact (show p.avy - x 2 ≤ p.avy - y 2 by linarith).trans
          ((le_max_right _ _).trans (le_max_left _ _))
    have lvy : lv p y ≤ y 1 := max_le (max_le by'.2.2.2.1 by'.2.2.2.2.1) by'.2.2.2.2.2
    have gt : lv p x < x 1 := by linarith
    have ex : x 1 = p.q - x 0 - x 2 - su p x := by rw [← d.2.2]; linarith
    unfold su at ex
    rw [flip_clip d.2.1, ecl] at ex
    have le : x 1 ≤ p.q - x 0 - x 2 - (p.q - x 0 - x 2 + om p) / 2 := by
      rcases le_total (lv p x) (min (p.q - x 0 - x 2 - (p.q - x 0 - x 2 + om p) / 2)
          (p.q - x 0 - x 2 - lu p x)) with h | h
      · rw [ex, max_eq_right h]; exact min_le_left _ _
      · rw [max_eq_left h] at ex; linarith
    linarith [H.k5a, by'.2.2.2.2.1, by'.2.2.2.2.2]
  · obtain ⟨c1, c2⟩ := c
    rcases c2 with ⟨a, b, e⟩ | ⟨a, b, e⟩
    · linarith [H.k5b, bx.2.2.2.2.2]
    · linarith [H.k5c, bx.2.2.1]
  · linarith [H.k2a, bx.2.2.2.2.2, c.2.2.1]
  · linarith [H.k2b, bx.2.2.1, c.2.2.1]

/-! ## Internal stability -/

lemma imp_of {w : Finset (Fin 4) → ℝ} (G : Game p w) {x : Fin 4 → ℝ} (pay : Pay p x) :
    x ∈ imputations w := by
  refine ⟨?_, fun i => ?_⟩
  · rw [Fin.sum_univ_four, G.all]; exact pay.2
  · rw [G.single]; exact pay.1 i

/-- **Internal stability**, unequal worths. -/
theorem internal {w : Finset (Fin 4) → ℝ} (G : Game p w) (H : Int p) {x y : Fin 4 → ℝ}
    (hx : x ∈ W p) (hy : y ∈ W p) : ¬ Dominates w x y := by
  rintro ⟨S, ne, le, lt⟩
  obtain ⟨x01, x02, x03, x12, x13, x23⟩ := pairs_of H hx
  obtain ⟨y01, y02, y03, y12, y13, y23⟩ := pairs_of H hy
  have tx := hx.1.2
  have ty := hy.1.2
  have all : ∀ S : Finset (Fin 4), S = ∅ ∨ (∃ i, S = {i}) ∨ S = {0, 1} ∨ S = {0, 2} ∨ S = {0, 3} ∨
      S = {1, 2} ∨ S = {1, 3} ∨ S = {2, 3} ∨ S = {0, 1, 2} ∨ S = {0, 2, 3} ∨ S = {1, 2, 3} ∨
      S = {0, 1, 3} ∨ S = univ := by decide
  have m : ∀ {a : Fin 4}, a ∈ S → y a < x a := fun h => lt _ h
  have two : ∀ i j : Fin 4, i ≠ j → S = {i, j} → x i + x j ≤ w {i, j} ∧ y i < x i ∧ y j < x j := by
    intro i j ij e
    rw [e, sum_pair ij] at le
    exact ⟨le, m (by rw [e]; simp), m (by rw [e]; simp)⟩
  have three : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k → S = {i, j, k} →
      x i + x j + x k ≤ w {i, j, k} ∧ y i < x i ∧ y j < x j ∧ y k < x k := by
    intro i j k ij ik jk e
    rw [e, sum_insert (by simp [ij, ik]), sum_pair jk, ← add_assoc] at le
    exact ⟨le, m (by rw [e]; simp), m (by rw [e]; simp), m (by rw [e]; simp)⟩
  rcases all S with e | ⟨i, e⟩ | e | e | e | e | e | e | e | e | e | e | e
  · rw [e] at ne; exact not_nonempty_empty ne
  · rw [e, sum_singleton, G.single] at le
    have := m (a := i) (by rw [e]; simp)
    linarith [hy.1.1 i]
  · obtain ⟨s, a, b⟩ := two 0 1 (by decide) e
    rw [G.xv] at s; linarith
  · obtain ⟨s, a, b⟩ := two 0 2 (by decide) e
    rw [G.xy] at s; linarith
  · obtain ⟨s, a, b⟩ := two 0 3 (by decide) e
    rw [G.xu] at s; linarith
  · obtain ⟨s, a, b⟩ := two 1 2 (by decide) e
    rw [G.vy] at s; linarith
  · obtain ⟨s, a, b⟩ := two 1 3 (by decide) e
    rw [G.vu] at s; linarith
  · obtain ⟨s, a, b⟩ := two 2 3 (by decide) e
    rw [G.yu] at s; linarith
  · obtain ⟨s, a, b, c⟩ := three 0 1 2 (by decide) (by decide) (by decide) e
    rw [G.tu] at s
    exact Tu H hx hy (by linarith) a b c
  · obtain ⟨s, a, b, c⟩ := three 0 2 3 (by decide) (by decide) (by decide) e
    rw [G.tv] at s
    exact Tu H.sw (W_sw H.om0 hx) (W_sw H.om0 hy) (show p.h1 ≤ x 1 by linarith) b c a
  · obtain ⟨s, a, b, c⟩ := three 1 2 3 (by decide) (by decide) (by decide) e
    rw [G.tx] at s
    exact TX H hx hy (by linarith) a b c
  · obtain ⟨s, a, b, c⟩ := three 0 1 3 (by decide) (by decide) (by decide) e
    rw [G.ty] at s
    exact TX H.sw (W_sw H.om0 hx) (W_sw H.om0 hy) (show p.q - p.r3 ≤ x 2 by linarith) c a b
  · rw [e, G.all, Fin.sum_univ_four] at le
    have l0 := m (a := 0) (by rw [e]; simp)
    have l1 := m (a := 1) (by rw [e]; simp)
    have l2 := m (a := 2) (by rw [e]; simp)
    have l3 := m (a := 3) (by rw [e]; simp)
    linarith

/-! ## Equal pairs: §17.2 -/

/-- Equal pairs `a`, `d` paid `c`, caps `b - c`, `v(vYu) = v(Xvu) = b`. -/
def eqP (a b c : ℝ) : P := ⟨1 - c, a, a, a, a, a, a, b - c, b - c, b, b⟩

/-- The hypotheses of §17.2 (with the referee's `3a + c ≤ 1`). -/
structure Eq17 (a b c : ℝ) : Prop where
  c0 : 0 ≤ c
  ca : c ≤ a
  ah : a / 2 ≤ b - c
  s3c : 3 * c + a ≤ 1
  b2 : 2 * b ≤ 1 + c - a
  s3a : 3 * a + c ≤ 1

lemma om_eq (a b c : ℝ) : om (eqP a b c) = a := by
  unfold om eqP; simp

lemma eq_int {a b c : ℝ} (E : Eq17 a b c) : Int (eqP a b c) := by
  obtain ⟨c0, ca, ah, s3c, b2, s3a⟩ := E
  have a0 : 0 ≤ a := c0.trans ca
  have strict : a + 2 * c < 1 := by
    rcases c0.lt_or_eq with h | h
    · linarith
    · subst h; linarith
  have e := om_eq a b c
  constructor <;> (try rw [e]) <;> (try simp only [eqP]) <;> linarith

lemma eq_sw (a b c : ℝ) : sw (eqP a b c) = eqP a b c := rfl

section External

variable {a b c : ℝ} (E : Eq17 a b c)
include E

/-- The raised surface at `(X, Y)`. -/
lemma surface (X Y : ℝ) (X0 : 0 ≤ X) (Y0 : 0 ≤ Y) (XY : a ≤ X + Y)
    (room : lu (eqP a b c) ![X, 0, Y, 0] + lv (eqP a b c) ![X, 0, Y, 0] ≤ 1 - c - X - Y) :
    ∃ x ∈ W (eqP a b c), x 0 = X ∧ x 2 = Y ∧ x 3 = su (eqP a b c) ![X, 0, Y, 0] ∧
      x 1 = 1 - c - X - Y - su (eqP a b c) ![X, 0, Y, 0] := by
  set U := su (eqP a b c) ![X, 0, Y, 0] with hU
  set x : Fin 4 → ℝ := ![X, 1 - c - X - Y - U, Y, U] with hx
  have b' := su_bounds (p := eqP a b c) (x := ![X, 0, Y, 0]) (by simpa [eqP] using room)
  rw [← hU] at b'
  have h0 : 0 ≤ b - c := by linarith [E.ah, E.c0, E.ca]
  have l0 : 0 ≤ lu (eqP a b c) ![X, 0, Y, 0] := h0.trans (le_max_right _ _)
  have m0 : 0 ≤ lv (eqP a b c) ![X, 0, Y, 0] := h0.trans (le_max_right _ _)
  have b2 : U ≤ 1 - c - X - Y - lv (eqP a b c) ![X, 0, Y, 0] := by simpa [eqP] using b'.2
  refine ⟨x, ⟨⟨fun i => ?_, ?_⟩, Or.inr (Or.inl ⟨XY, ?_, ?_⟩)⟩, rfl, rfl, rfl, rfl⟩
  · fin_cases i
    exacts [X0, show 0 ≤ 1 - c - X - Y - U by linarith, Y0, show 0 ≤ U from l0.trans b'.1]
  · show X + (1 - c - X - Y - U) + Y + U = 1 - c
    ring
  · exact room
  · rfl

omit E in
lemma dom {w : Finset (Fin 4) → ℝ} {x z : Fin 4 → ℝ} (hx : x ∈ W (eqP a b c)) (S : Finset (Fin 4))
    (ne : S.Nonempty) (le : ∑ i ∈ S, x i ≤ w S) (lt : ∀ i ∈ S, z i < x i) :
    ∃ x ∈ W (eqP a b c), Dominates w x z := ⟨x, hx, S, ne, le, lt⟩

/-- A pair of `X` with one of `u`, `v` violated. -/
lemma mixed {z : Fin 4 → ℝ} (z0 : ∀ i, 0 ≤ z i) (k l : Fin 4) (kl : (k = 1 ∧ l = 3) ∨ (k = 3 ∧ l = 1))
    (viol : z 0 + z k < a) :
    ∃ x ∈ W (eqP a b c), z 0 < x 0 ∧ z k < x k ∧ x 0 + x k = a := by
  obtain ⟨c0, ca, ah, s3c, b2, s3a⟩ := E
  have a0 : 0 ≤ a := c0.trans ca
  set h := b - c with hh
  have q3 : 3 * a ≤ 1 - c := by linarith
  have q2 : a + 2 * h ≤ 1 - c := by linarith
  have h0 : 0 ≤ h := by linarith
  have zz := z0 0
  have zk := z0 k
  by_cases c1 : z 0 < a - h
  · -- surface
    obtain ⟨t, t1, t2⟩ : ∃ t, z 0 < t ∧ t < min (a - z k) (a - h) :=
      exists_between (lt_min (by linarith) c1)
    have t3 := lt_of_lt_of_le t2 (min_le_left _ _)
    have t4 := lt_of_lt_of_le t2 (min_le_right _ _)
    set x : Fin 4 → ℝ := ![t, a - t, 1 - c - 2 * a + t, a - t] with hx
    have l1 : lu (eqP a b c) x = a - t := by
      show max (max (a - t) (a - (1 - c - 2 * a + t))) (b - c) = a - t
      rw [max_eq_left (by linarith : a - (1 - c - 2 * a + t) ≤ a - t),
        max_eq_left (by linarith)]
    have l2 : lv (eqP a b c) x = a - t := l1
    have mem : x ∈ W (eqP a b c) := by
      refine ⟨⟨fun i => ?_, ?_⟩, Or.inr (Or.inl ⟨?_, ?_, ?_⟩)⟩
      · fin_cases i
        exacts [show 0 ≤ t by linarith, show 0 ≤ a - t by linarith,
          show 0 ≤ 1 - c - 2 * a + t by linarith, show 0 ≤ a - t by linarith]
      · show t + (a - t) + (1 - c - 2 * a + t) + (a - t) = 1 - c
        ring
      · show a ≤ t + (1 - c - 2 * a + t)
        linarith
      · rw [l1, l2]
        show a - t + (a - t) ≤ 1 - c - t - (1 - c - 2 * a + t)
        linarith
      · show a - t = su (eqP a b c) x
        unfold su
        rw [l1, l2]
        have e : (eqP a b c).q - x 0 - x 2 - (a - t) = a - t := by
          show 1 - c - t - (1 - c - 2 * a + t) - (a - t) = a - t
          ring
        rw [e, max_eq_left (min_le_right _ _)]
    refine ⟨x, mem, t1, ?_, ?_⟩
    · rcases kl with ⟨rfl, -⟩ | ⟨rfl, -⟩
      exacts [show z 1 < a - t by linarith, show z 3 < a - t by linarith]
    · rcases kl with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> show t + (a - t) = a <;> ring
  rw [not_lt] at c1
  by_cases c2 : z 0 < h
  · -- core
    obtain ⟨t, t1, t2⟩ : ∃ t, z 0 < t ∧ t < min (a - z k) h :=
      exists_between (lt_min (by linarith) c2)
    have t3 := lt_of_lt_of_le t2 (min_le_left _ _)
    have t4 := lt_of_lt_of_le t2 (min_le_right _ _)
    rcases kl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · set x : Fin 4 → ℝ := ![t, a - t, 1 - c - a - h, h] with hx
      have mem : x ∈ W (eqP a b c) := by
        refine ⟨⟨fun i => ?_, ?_⟩, Or.inl ⟨?_, ?_, ?_, ?_, ?_⟩⟩
        · fin_cases i
          exacts [show 0 ≤ t by linarith, show 0 ≤ a - t by linarith,
            show 0 ≤ 1 - c - a - h by linarith, h0]
        · show t + (a - t) + (1 - c - a - h) + h = 1 - c
          ring
        · exact le_rfl
        · show a - t ≤ b - c
          linarith
        · show t ≤ 1 - c - b
          linarith
        · show 1 - c - a - h ≤ 1 - c - b
          linarith
        · show a ≤ t + (a - t) ∧ a ≤ t + (1 - c - a - h) ∧ a ≤ t + h ∧
            a ≤ (a - t) + (1 - c - a - h) ∧ a ≤ (a - t) + h ∧ a ≤ (1 - c - a - h) + h
          exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
      exact ⟨x, mem, t1, show z 1 < a - t by linarith, show t + (a - t) = a by ring⟩
    · set x : Fin 4 → ℝ := ![t, h, 1 - c - a - h, a - t] with hx
      have mem : x ∈ W (eqP a b c) := by
        refine ⟨⟨fun i => ?_, ?_⟩, Or.inl ⟨?_, ?_, ?_, ?_, ?_⟩⟩
        · fin_cases i
          exacts [show 0 ≤ t by linarith, h0, show 0 ≤ 1 - c - a - h by linarith,
            show 0 ≤ a - t by linarith]
        · show t + h + (1 - c - a - h) + (a - t) = 1 - c
          ring
        · show a - t ≤ b - c
          linarith
        · exact le_rfl
        · show t ≤ 1 - c - b
          linarith
        · show 1 - c - a - h ≤ 1 - c - b
          linarith
        · show a ≤ t + h ∧ a ≤ t + (1 - c - a - h) ∧ a ≤ t + (a - t) ∧
            a ≤ h + (1 - c - a - h) ∧ a ≤ h + (a - t) ∧ a ≤ (1 - c - a - h) + (a - t)
          exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
      exact ⟨x, mem, t1, show z 3 < a - t by linarith, show t + (a - t) = a by ring⟩
  · -- strip
    rw [not_lt] at c2
    obtain ⟨t, t1, t2⟩ : ∃ t, z 0 < t ∧ t < a - z k := exists_between (by linarith)
    rcases kl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · set x : Fin 4 → ℝ := ![t, a - t, 1 - c - a - t, t] with hx
      have mem : x ∈ W (eqP a b c) := by
        refine ⟨⟨fun i => ?_, ?_⟩, Or.inr (Or.inr (Or.inl ⟨?_, Or.inl ⟨?_, ?_, ?_⟩⟩))⟩
        · fin_cases i
          exacts [show 0 ≤ t by linarith, show 0 ≤ a - t by linarith,
            show 0 ≤ 1 - c - a - t by linarith, show 0 ≤ t by linarith]
        · show t + (a - t) + (1 - c - a - t) + t = 1 - c
          ring
        · show a - t + t = a
          ring
        · show b - c ≤ t
          linarith
        · show a ≤ a - t + t
          linarith
        · show a ≤ a - t + (1 - c - a - t)
          linarith
      exact ⟨x, mem, t1, show z 1 < a - t by linarith, show t + (a - t) = a by ring⟩
    · set x : Fin 4 → ℝ := ![t, t, 1 - c - a - t, a - t] with hx
      have mem : x ∈ W (eqP a b c) := by
        refine ⟨⟨fun i => ?_, ?_⟩, Or.inr (Or.inr (Or.inl ⟨?_, Or.inr ⟨?_, ?_, ?_⟩⟩))⟩
        · fin_cases i
          exacts [show 0 ≤ t by linarith, show 0 ≤ t by linarith,
            show 0 ≤ 1 - c - a - t by linarith, show 0 ≤ a - t by linarith]
        · show t + t + (1 - c - a - t) + (a - t) = 1 - c
          ring
        · show t + (a - t) = a
          ring
        · show b - c ≤ t
          linarith
        · show a ≤ a - t + t
          linarith
        · show a ≤ a - t + (1 - c - a - t)
          linarith
      exact ⟨x, mem, t1, show z 3 < a - t by linarith, show t + (a - t) = a by ring⟩

/-- A point of the set above `z` on a coalition that it can afford. -/
def Good (p : P) (z : Fin 4 → ℝ) (S : Finset (Fin 4)) (worth : ℝ) : Prop :=
  ∃ x ∈ W p, (∀ i ∈ S, z i < x i) ∧ ∑ i ∈ S, x i ≤ worth

omit E in
lemma s012 (x : Fin 4 → ℝ) : ∑ i ∈ ({0, 1, 2} : Finset (Fin 4)), x i = x 0 + x 1 + x 2 := by
  rw [sum_insert (by decide), sum_pair (by decide), add_assoc]

omit E in
lemma s023 (x : Fin 4 → ℝ) : ∑ i ∈ ({0, 2, 3} : Finset (Fin 4)), x i = x 0 + x 2 + x 3 := by
  rw [sum_insert (by decide), sum_pair (by decide), add_assoc]

omit E in
lemma s123 (x : Fin 4 → ℝ) : ∑ i ∈ ({1, 2, 3} : Finset (Fin 4)), x i = x 1 + x 2 + x 3 := by
  rw [sum_insert (by decide), sum_pair (by decide), add_assoc]

omit E in
lemma s013 (x : Fin 4 → ℝ) : ∑ i ∈ ({0, 1, 3} : Finset (Fin 4)), x i = x 0 + x 1 + x 3 := by
  rw [sum_insert (by decide), sum_pair (by decide), add_assoc]

/-- All pairs hold and both `u`, `v` are at least the cap. -/
lemma high {z : Fin 4 → ℝ} (pay : Pay (eqP a b c) z) (pz : Pairs (eqP a b c) z) (zv : b - c ≤ z 1)
    (zu : b - c ≤ z 3) (out : z ∉ W (eqP a b c)) :
    Good (eqP a b c) z {0, 2, 3} (1 - c - (b - c)) ∨
      Good (eqP a b c) z {0, 1, 2} (1 - c - (b - c)) := by
  obtain ⟨p01, p02, p03, p12, p13, p23⟩ := pz
  simp only [eqP] at p01 p02 p03 p12 p13 p23
  have tot : z 0 + z 1 + z 2 + z 3 = 1 - c := pay.2
  have z0 := pay.1
  have h0 : 0 ≤ b - c := by linarith [E.ah, E.c0, E.ca]
  have om0 : om (eqP a b c) = a := om_eq a b c
  set s : Fin 4 → ℝ := ![z 0, 0, z 2, 0] with hs
  have s0 : s 0 = z 0 := rfl
  have s2 : s 2 = z 2 := rfl
  have lus : lu (eqP a b c) s ≤ z 3 := by
    show max (max (a - z 0) (a - z 2)) (b - c) ≤ z 3
    exact max_le (max_le (by linarith) (by linarith)) zu
  have lvs : lv (eqP a b c) s ≤ z 1 := by
    show max (max (a - z 0) (a - z 2)) (b - c) ≤ z 1
    exact max_le (max_le (by linarith) (by linarith)) zv
  have room : lu (eqP a b c) s + lv (eqP a b c) s ≤ 1 - c - z 0 - z 2 := by linarith
  obtain ⟨y, yW, y0, y2, y3, y1⟩ := surface E (z 0) (z 2) (z0 0) (z0 2) p02 room
  rw [← hs] at y3 y1
  set U := su (eqP a b c) s with hU
  set R := 1 - c - z 0 - z 2 with hR
  set m := (R + cl (eqP a b c) s) / 2 with hm
  have Ue : U = max (lu (eqP a b c) s) (min m (R - lv (eqP a b c) s)) := rfl
  have ne3 : U ≠ z 3 := fun e => by
    have : y = z := by
      funext i
      fin_cases i
      exacts [y0, show y 1 = z 1 by rw [y1]; linarith, y2, show y 3 = z 3 by rw [y3, e]]
    exact out (this ▸ yW)
  -- the surface point at `(z 0 + δ, z 2 + δ)`
  have shift : ∀ δ : ℝ, 0 < δ → lu (eqP a b c) s + lv (eqP a b c) s + 2 * δ ≤ R →
      ∃ x ∈ W (eqP a b c), x 0 = z 0 + δ ∧ x 2 = z 2 + δ ∧ x 1 = R - 2 * δ - x 3 ∧
        ∃ l k : ℝ, l ≤ lu (eqP a b c) s ∧ k ≤ lv (eqP a b c) s ∧ b - c ≤ l ∧ b - c ≤ k ∧
          x 3 = max l (min (m - δ) (R - 2 * δ - k)) ∧ l + k ≤ R - 2 * δ := by
    intro δ δ0 hδ
    set t : Fin 4 → ℝ := ![z 0 + δ, 0, z 2 + δ, 0] with ht
    have lt' : lu (eqP a b c) t ≤ lu (eqP a b c) s := by
      show max (max (a - (z 0 + δ)) (a - (z 2 + δ))) (b - c) ≤
        max (max (a - z 0) (a - z 2)) (b - c)
      exact max_le_max (max_le_max (by linarith) (by linarith)) le_rfl
    have lv' : lv (eqP a b c) t ≤ lv (eqP a b c) s := lt'
    have room' : lu (eqP a b c) t + lv (eqP a b c) t ≤ 1 - c - (z 0 + δ) - (z 2 + δ) := by
      rw [hR] at hδ; linarith
    obtain ⟨x, xW, x0, x2, x3, x1⟩ := surface E (z 0 + δ) (z 2 + δ) (by linarith [z0 0])
      (by linarith [z0 2]) (by linarith) room'
    rw [← ht] at x3 x1
    have ce : cl (eqP a b c) t = cl (eqP a b c) s := by
      unfold cl
      rw [show t 0 - t 2 = s 0 - s 2 by
        show z 0 + δ - (z 2 + δ) = z 0 - z 2
        ring]
    have x3' : x 3 = max (lu (eqP a b c) t) (min (m - δ) (R - 2 * δ - lv (eqP a b c) t)) := by
      rw [x3]
      unfold su
      have e1 : ((eqP a b c).q - t 0 - t 2 + cl (eqP a b c) t) / 2 = m - δ := by
        rw [ce, hm, hR]
        show (1 - c - (z 0 + δ) - (z 2 + δ) + cl (eqP a b c) s) / 2 = _
        ring
      have e2 : (eqP a b c).q - t 0 - t 2 = R - 2 * δ := by
        rw [hR]
        show 1 - c - (z 0 + δ) - (z 2 + δ) = _
        ring
      rw [e1, e2]
    refine ⟨x, xW, x0, x2, by rw [x1, x3, hR]; ring, lu (eqP a b c) t, lv (eqP a b c) t, lt', lv',
      le_max_right _ _, le_max_right _ _, x3', by rw [hR]; linarith⟩
  have lu0 : b - c ≤ lu (eqP a b c) s := le_max_right _ _
  have lv0 : b - c ≤ lv (eqP a b c) s := le_max_right _ _
  have Ub := su_bounds (p := eqP a b c) (x := s) (by simpa [eqP, hs] using room)
  have Ub2 : U ≤ R - lv (eqP a b c) s := Ub.2
  rcases lt_or_gt_of_ne ne3 with less | more
  · -- `u` gets too little on the surface, so `v` gets more than `z 1`
    right
    have V : R - U = max (lv (eqP a b c) s) (min (R - m) (R - lu (eqP a b c) s)) := by
      rw [Ue]; exact flip_clip room
    have Vz : z 1 < R - U := by linarith
    have Vmin : R - U ≤ min (R - m) (R - lu (eqP a b c) s) := by
      rcases max_choice (lv (eqP a b c) s) (min (R - m) (R - lu (eqP a b c) s)) with h | h
      · rw [h] at V; linarith
      · rw [h] at V; exact V.le
    obtain ⟨g, hg⟩ : ∃ g, g = R - U - z 1 := ⟨_, rfl⟩
    have g0 : 0 < g := by linarith
    have Ul : lu (eqP a b c) s ≤ U := Ub.1
    obtain ⟨x, xW, x0, x2, x1, l, k, ll, kk, hl, hk, x3, lk⟩ := shift (g / 4) (by linarith)
      (by linarith)
    have V' : x 1 = max k (min (R - 2 * (g / 4) - (m - g / 4)) (R - 2 * (g / 4) - l)) := by
      rw [x1, x3]; exact flip_clip lk
    have big : z 1 < x 1 := by
      rw [V']
      refine lt_of_lt_of_le (lt_min ?_ ?_) (le_max_right _ _)
      · linarith [Vmin.trans (min_le_left _ _)]
      · linarith [Vmin.trans (min_le_right _ _)]
    have x3l : b - c ≤ x 3 := by rw [x3]; exact hl.trans (le_max_left _ _)
    have tx := xW.1.2
    have tx' : x 0 + x 1 + x 2 + x 3 = 1 - c := tx
    refine ⟨x, xW, fun i hi => ?_, by rw [s012]; linarith⟩
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    exacts [by linarith, big, by linarith]
  · -- `u` gets more than `z 3`
    left
    have Umin : U ≤ min m (R - lv (eqP a b c) s) := by
      rcases max_choice (lu (eqP a b c) s) (min m (R - lv (eqP a b c) s)) with h | h
      · rw [h] at Ue; linarith
      · rw [h] at Ue; exact Ue.le
    obtain ⟨g, hg⟩ : ∃ g, g = U - z 3 := ⟨_, rfl⟩
    have g0 : 0 < g := by linarith
    obtain ⟨x, xW, x0, x2, x1, l, k, ll, kk, hl, hk, x3, lk⟩ := shift (g / 4) (by linarith)
      (by linarith)
    have big : z 3 < x 3 := by
      rw [x3]
      refine lt_of_lt_of_le (lt_min ?_ ?_) (le_max_right _ _)
      · linarith [Umin.trans (min_le_left _ _)]
      · linarith [Umin.trans (min_le_right _ _)]
    have x1k : k ≤ x 1 := by
      have : x 3 ≤ R - 2 * (g / 4) - k := by
        rw [x3]; exact max_le (by linarith) (min_le_right _ _)
      linarith
    have tx' : x 0 + x 1 + x 2 + x 3 = 1 - c := xW.1.2
    refine ⟨x, xW, fun i hi => ?_, by rw [s023]; linarith⟩
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    exacts [by linarith, by linarith, big]

/-- All pairs hold, `u` and `v` at most the cap, and `X` too big for the core. -/
lemma low {z : Fin 4 → ℝ} (pay : Pay (eqP a b c) z) (pz : Pairs (eqP a b c) z) (zv : z 1 ≤ b - c)
    (zu : z 3 ≤ b - c) (big : 1 - c - b < z 0) : Good (eqP a b c) z {1, 2, 3} b := by
  obtain ⟨p01, p02, p03, p12, p13, p23⟩ := pz
  simp only [eqP] at p01 p02 p03 p12 p13 p23
  have tot : z 0 + z 1 + z 2 + z 3 = 1 - c := pay.2
  have z0 := pay.1
  have z1n := z0 1
  have z2n := z0 2
  have z3n := z0 3
  obtain ⟨c0, ca, ah, s3c, b2, s3a⟩ := E
  have h0 : 0 ≤ b - c := by linarith
  have v1 : z 1 < b - c := lt_of_le_of_ne zv fun e => by linarith
  have u1 : z 3 < b - c := lt_of_le_of_ne zu fun e => by linarith
  obtain ⟨δ, δ0, d1, d2, d3⟩ : ∃ δ : ℝ, 0 < δ ∧ 4 * δ ≤ z 0 - (1 - c - b) ∧ δ ≤ b - c - z 1 ∧
      δ ≤ b - c - z 3 := by
    refine ⟨min ((z 0 - (1 - c - b)) / 4) (min (b - c - z 1) (b - c - z 3)),
      lt_min (by linarith) (lt_min (by linarith) (by linarith)), ?_,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
    have := min_le_left ((z 0 - (1 - c - b)) / 4) (min (b - c - z 1) (b - c - z 3))
    linarith
  set x : Fin 4 → ℝ := ![1 - c - b, z 1 + δ, b - (z 1 + δ) - (z 3 + δ), z 3 + δ] with hx
  have mem : x ∈ W (eqP a b c) := by
    refine ⟨⟨fun i => ?_, ?_⟩, Or.inl ⟨?_, ?_, ?_, ?_, ?_⟩⟩
    · fin_cases i
      exacts [show 0 ≤ 1 - c - b by linarith, show 0 ≤ z 1 + δ by linarith,
        show 0 ≤ b - (z 1 + δ) - (z 3 + δ) by linarith, show 0 ≤ z 3 + δ by linarith]
    · show 1 - c - b + (z 1 + δ) + (b - (z 1 + δ) - (z 3 + δ)) + (z 3 + δ) = 1 - c
      ring
    · show z 3 + δ ≤ b - c
      linarith
    · show z 1 + δ ≤ b - c
      linarith
    · show 1 - c - b ≤ 1 - c - b
      exact le_rfl
    · show b - (z 1 + δ) - (z 3 + δ) ≤ 1 - c - b
      linarith
    · show a ≤ 1 - c - b + (z 1 + δ) ∧ a ≤ 1 - c - b + (b - (z 1 + δ) - (z 3 + δ)) ∧
        a ≤ 1 - c - b + (z 3 + δ) ∧ a ≤ (z 1 + δ) + (b - (z 1 + δ) - (z 3 + δ)) ∧
        a ≤ (z 1 + δ) + (z 3 + δ) ∧ a ≤ (b - (z 1 + δ) - (z 3 + δ)) + (z 3 + δ)
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  refine ⟨x, mem, fun i hi => ?_, ?_⟩
  · simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    exacts [show z 1 < z 1 + δ by linarith,
      show z 2 < b - (z 1 + δ) - (z 3 + δ) by linarith, show z 3 < z 3 + δ by linarith]
  · rw [s123]
    show z 1 + δ + (b - (z 1 + δ) - (z 3 + δ)) + (z 3 + δ) ≤ b
    linarith

/-- All pairs hold, `u` above the cap and `v` below it. -/
lemma split {z : Fin 4 → ℝ} (pay : Pay (eqP a b c) z) (pz : Pairs (eqP a b c) z)
    (zv : z 1 < b - c) (zu : b - c < z 3) (out : z ∉ W (eqP a b c)) :
    Good (eqP a b c) z {0, 1, 2} (1 - c - (b - c)) := by
  obtain ⟨p01, p02, p03, p12, p13, p23⟩ := pz
  simp only [eqP] at p01 p02 p03 p12 p13 p23
  have tot : z 0 + z 1 + z 2 + z 3 = 1 - c := pay.2
  have z0 := pay.1
  have z0n := z0 0
  have z1n := z0 1
  have z2n := z0 2
  obtain ⟨c0, ca, ah, s3c, b2, s3a⟩ := E
  have h0 : 0 ≤ b - c := by linarith
  have more : a < z 1 + z 3 := by
    refine lt_of_le_of_ne p13 fun e => out ⟨pay, Or.inr (Or.inr (Or.inl ⟨e.symm,
      Or.inl ⟨zu.le, ?_, p12⟩⟩))⟩
    show a ≤ z 1 + z 0
    linarith
  obtain ⟨δ, δ0, d1, d2⟩ : ∃ δ : ℝ, 0 < δ ∧ 2 * δ ≤ z 3 - (b - c) ∧ 2 * δ ≤ b - c - z 1 := by
    refine ⟨min ((z 3 - (b - c)) / 2) ((b - c - z 1) / 2), lt_min (by linarith) (by linarith),
      ?_, ?_⟩
    · have := min_le_left ((z 3 - (b - c)) / 2) ((b - c - z 1) / 2)
      linarith
    · have := min_le_right ((z 3 - (b - c)) / 2) ((b - c - z 1) / 2)
      linarith
  obtain ⟨v, hv⟩ : ∃ v, v = max (z 1 + δ) (a - (b - c)) := ⟨_, rfl⟩
  have v1 : z 1 < v := by rw [hv]; linarith [le_max_left (z 1 + δ) (a - (b - c))]
  have v2 : a - (b - c) ≤ v := hv ▸ le_max_right _ _
  have v3 : v ≤ b - c := hv ▸ max_le (by linarith) (by linarith)
  obtain ⟨s, hs⟩ : ∃ s, s = z 1 + z 3 - (b - c) - v := ⟨_, rfl⟩
  have s0 : 0 < s := by
    rcases max_choice (z 1 + δ) (a - (b - c)) with h | h <;> rw [h] at hv <;> linarith
  set x : Fin 4 → ℝ := ![z 0 + s / 2, v, z 2 + s / 2, b - c] with hx
  have tot' : z 0 + s / 2 + v + (z 2 + s / 2) + (b - c) = 1 - c := by linarith
  have mem : x ∈ W (eqP a b c) := by
    refine ⟨⟨fun i => ?_, tot'⟩, Or.inl ⟨?_, ?_, ?_, ?_, ?_⟩⟩
    · fin_cases i
      exacts [show 0 ≤ z 0 + s / 2 by linarith, show 0 ≤ v by linarith,
        show 0 ≤ z 2 + s / 2 by linarith, h0]
    · show b - c ≤ b - c
      exact le_rfl
    · exact v3
    · show z 0 + s / 2 ≤ 1 - c - b
      linarith
    · show z 2 + s / 2 ≤ 1 - c - b
      linarith
    · show a ≤ z 0 + s / 2 + v ∧ a ≤ z 0 + s / 2 + (z 2 + s / 2) ∧ a ≤ z 0 + s / 2 + (b - c) ∧
        a ≤ v + (z 2 + s / 2) ∧ a ≤ v + (b - c) ∧ a ≤ z 2 + s / 2 + (b - c)
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  refine ⟨x, mem, fun i hi => ?_, ?_⟩
  · simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    exacts [show z 0 < z 0 + s / 2 by linarith, v1, show z 2 < z 2 + s / 2 by linarith]
  · rw [s012]
    show z 0 + s / 2 + v + (z 2 + s / 2) ≤ 1 - c - (b - c)
    linarith

/-- `X + Y` too small. -/
lemma pairXY {z : Fin 4 → ℝ} (z0 : ∀ i, 0 ≤ z i) (viol : z 0 + z 2 < a) :
    ∃ x ∈ W (eqP a b c), z 0 < x 0 ∧ z 2 < x 2 ∧ x 0 + x 2 = a := by
  have h0 : 0 ≤ b - c := by linarith [E.ah, E.c0, E.ca]
  have a0 : 0 ≤ a := E.c0.trans E.ca
  have z0n := z0 0
  have z2n := z0 2
  obtain ⟨X, hX⟩ : ∃ X, X = z 0 + (a - z 0 - z 2) / 2 := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = z 2 + (a - z 0 - z 2) / 2 := ⟨_, rfl⟩
  have XY : X + Y = a := by rw [hX, hY]; ring
  have X0 : z 0 < X := by linarith
  have Y0 : z 2 < Y := by linarith
  have bound : lu (eqP a b c) ![X, 0, Y, 0] ≤ max a (b - c) := by
    show max (max (a - X) (a - Y)) (b - c) ≤ max a (b - c)
    exact max_le_max (max_le (by linarith) (by linarith)) le_rfl
  have bound' : lv (eqP a b c) ![X, 0, Y, 0] ≤ max a (b - c) := bound
  have two : max a (b - c) + max a (b - c) ≤ 1 - c - a := by
    rcases max_choice a (b - c) with h | h <;> rw [h] <;> linarith [E.s3a, E.b2]
  obtain ⟨x, xW, x0, x2, -, -⟩ := surface E X Y (by linarith) (by linarith) XY.ge
    (by linarith)
  exact ⟨x, xW, by linarith, by linarith, by rw [x0, x2, XY]⟩

/-- `v + u` too small. -/
lemma pairvu {z : Fin 4 → ℝ} (z0 : ∀ i, 0 ≤ z i) (viol : z 1 + z 3 < a) :
    ∃ x ∈ W (eqP a b c), z 1 < x 1 ∧ z 3 < x 3 ∧ x 1 + x 3 = a := by
  obtain ⟨c0, ca, ah, s3c, b2, s3a⟩ := E
  have a0 : 0 ≤ a := c0.trans ca
  have h0 : 0 ≤ b - c := by linarith
  have z1n := z0 1
  have z3n := z0 3
  obtain ⟨X, hX⟩ : ∃ X, X = (1 - c - a) / 2 := ⟨_, rfl⟩
  have X0 : 0 ≤ X := by linarith
  have XX : X + a + X = 1 - c := by rw [hX]; ring
  by_cases low : z 1 < b - c ∧ z 3 < b - c
  · obtain ⟨u, z3u, ua, uh, z1v⟩ : ∃ u, z 3 < u ∧ a - (b - c) ≤ u ∧ u ≤ b - c ∧ z 1 < a - u := by
      refine ⟨max (min ((z 3 + a - z 1) / 2) (b - c)) (a - (b - c)), ?_, le_max_right _ _,
        max_le (min_le_right _ _) (by linarith), ?_⟩
      · exact lt_of_lt_of_le (lt_min (by linarith) low.2) (le_max_left _ _)
      · have : max (min ((z 3 + a - z 1) / 2) (b - c)) (a - (b - c)) < a - z 1 :=
          max_lt (lt_of_le_of_lt (min_le_left _ _) (by linarith)) (by linarith [low.1])
        linarith
    set x : Fin 4 → ℝ := ![X, a - u, X, u] with hx
    have mem : x ∈ W (eqP a b c) := by
      refine ⟨⟨fun i => ?_, ?_⟩, Or.inl ⟨uh, ?_, ?_, ?_, ?_⟩⟩
      · fin_cases i
        exacts [X0, show 0 ≤ a - u by linarith, X0, show 0 ≤ u by linarith]
      · show X + (a - u) + X + u = 1 - c
        linarith
      · show a - u ≤ b - c
        linarith
      · show X ≤ 1 - c - b
        linarith
      · show X ≤ 1 - c - b
        linarith
      · show a ≤ X + (a - u) ∧ a ≤ X + X ∧ a ≤ X + u ∧ a ≤ (a - u) + X ∧ a ≤ (a - u) + u ∧
          a ≤ X + u
        exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    exact ⟨x, mem, z1v, z3u, show a - u + u = a by ring⟩
  · obtain ⟨v, hv⟩ : ∃ v, v = z 1 + (a - z 1 - z 3) / 2 := ⟨_, rfl⟩
    obtain ⟨u, hu⟩ : ∃ u, u = z 3 + (a - z 1 - z 3) / 2 := ⟨_, rfl⟩
    have vu : v + u = a := by rw [hv, hu]; ring
    have v1 : z 1 < v := by linarith
    have u1 : z 3 < u := by linarith
    set x : Fin 4 → ℝ := ![X, v, X, u] with hx
    have mem : x ∈ W (eqP a b c) := by
      refine ⟨⟨fun i => ?_, ?_⟩, Or.inr (Or.inr (Or.inl ⟨vu, ?_⟩))⟩
      · fin_cases i
        exacts [X0, show 0 ≤ v by linarith, X0, show 0 ≤ u by linarith]
      · show X + v + X + u = 1 - c
        linarith
      rw [not_and_or, not_lt, not_lt] at low
      rcases low with h | h
      · refine Or.inr ⟨show b - c ≤ v by linarith, show a ≤ u + X by linarith,
          show a ≤ u + X by linarith⟩
      · refine Or.inl ⟨show b - c ≤ u by linarith, show a ≤ v + X by linarith,
          show a ≤ v + X by linarith⟩
    exact ⟨x, mem, v1, u1, vu⟩

end External

/-- **§17.2**: equal pairs; the set is stable. -/
theorem stable17 {w : Finset (Fin 4) → ℝ} {a b c : ℝ} (G : Game (eqP a b c) w) (E : Eq17 a b c) :
    IsStable w (W (eqP a b c)) := by
  have H := eq_int E
  refine ⟨fun x hx => imp_of G hx.1, fun z hz => ?_⟩
  have pay : Pay (eqP a b c) z := by
    refine ⟨fun i => ?_, ?_⟩
    · have := hz.2 i
      rwa [G.single] at this
    · have := hz.1
      rwa [Fin.sum_univ_four, G.all] at this
  constructor
  · rintro zW ⟨x, xW, d⟩
    exact internal G H xW zW d
  intro no
  by_contra out
  apply no
  have z0 := pay.1
  have tot : z 0 + z 1 + z 2 + z 3 = 1 - c := pay.2
  -- turning named points into domination
  have two : ∀ i j : Fin 4, i ≠ j → w {i, j} = a →
      (∃ x ∈ W (eqP a b c), z i < x i ∧ z j < x j ∧ x i + x j = a) →
      ∃ x ∈ W (eqP a b c), Dominates w x z := by
    rintro i j ij e ⟨x, xW, l1, l2, s⟩
    refine ⟨x, xW, {i, j}, insert_nonempty _ _, by rw [sum_pair ij, e, s], fun k hk => ?_⟩
    rcases mem_insert.1 hk with h | h
    · rw [h]; exact l1
    · rw [mem_singleton.1 h]; exact l2
  have three : ∀ S : Finset (Fin 4), S.Nonempty → ∀ t : ℝ, Good (eqP a b c) z S t → t = w S →
      ∃ x ∈ W (eqP a b c), Dominates w x z := by
    rintro S ne t ⟨x, xW, l, s⟩ e
    exact ⟨x, xW, S, ne, e ▸ s, l⟩
  -- the images under the symmetry
  set z' : Fin 4 → ℝ := z ∘ sg with hz'
  have z'0 : ∀ i, 0 ≤ z' i := fun i => z0 _
  have back : ∀ x ∈ W (eqP a b c), (x ∘ sg) ∈ W (eqP a b c) := fun x hx =>
    eq_sw a b c ▸ W_sw H.om0 hx
  have e0 : z' 0 = z 2 := rfl
  have e1 : z' 1 = z 3 := rfl
  have e2 : z' 2 = z 0 := rfl
  have e3 : z' 3 = z 1 := rfl
  by_cases v02 : z 0 + z 2 < a
  · exact two 0 2 (by decide) G.xy (pairXY E z0 v02)
  by_cases v13 : z 1 + z 3 < a
  · exact two 1 3 (by decide) G.vu (pairvu E z0 v13)
  by_cases v01 : z 0 + z 1 < a
  · exact two 0 1 (by decide) G.xv (mixed E z0 1 3 (Or.inl ⟨rfl, rfl⟩) v01)
  by_cases v03 : z 0 + z 3 < a
  · exact two 0 3 (by decide) G.xu (mixed E z0 3 1 (Or.inr ⟨rfl, rfl⟩) v03)
  by_cases v23 : z 2 + z 3 < a
  · obtain ⟨x, xW, l1, l2, s⟩ := mixed E z'0 1 3 (Or.inl ⟨rfl, rfl⟩) (by rw [e0, e1]; exact v23)
    exact two 2 3 (by decide) G.yu ⟨x ∘ sg, back x xW, l1, l2, s⟩
  by_cases v12 : z 1 + z 2 < a
  · obtain ⟨x, xW, l1, l2, s⟩ := mixed E z'0 3 1 (Or.inr ⟨rfl, rfl⟩)
      (by rw [e0, e3, add_comm]; exact v12)
    exact two 1 2 (by decide) G.vy ⟨x ∘ sg, back x xW, l2, l1, by
      show x 3 + x 0 = a
      rw [add_comm]; exact s⟩
  have pz : Pairs (eqP a b c) z := by
    unfold Pairs
    simp only [eqP]
    exact ⟨not_lt.1 v01, not_lt.1 v02, not_lt.1 v03, not_lt.1 v12, not_lt.1 v13, not_lt.1 v23⟩
  have pz' : Pairs (eqP a b c) z' := by
    unfold Pairs
    simp only [eqP, e0, e1, e2, e3]
    exact ⟨by linarith [not_lt.1 v23], by linarith [not_lt.1 v02], by linarith [not_lt.1 v12],
      by linarith [not_lt.1 v03], by linarith [not_lt.1 v13], by linarith [not_lt.1 v01]⟩
  have pay' : Pay (eqP a b c) z' := by
    refine ⟨z'0, ?_⟩
    rw [e0, e1, e2, e3]
    show _ = 1 - c
    linarith
  have out' : z' ∉ W (eqP a b c) := fun h => by
    have := back z' h
    have e : z' ∘ sg = z := by
      funext i
      show z (sg (sg i)) = z i
      rw [sg_sg]
    exact out (e ▸ this)
  have tu : w {0, 1, 2} = 1 - c - (b - c) := G.tu
  have tv : w {0, 2, 3} = 1 - c - (b - c) := G.tv
  have tx : w {1, 2, 3} = b := G.tx
  have ty : w {0, 1, 3} = b := G.ty
  by_cases high' : b - c ≤ z 1 ∧ b - c ≤ z 3
  · rcases high E pay pz high'.1 high'.2 out with g | g
    exacts [three _ (insert_nonempty _ _) _ g tv.symm, three _ (insert_nonempty _ _) _ g tu.symm]
  by_cases low' : z 1 ≤ b - c ∧ z 3 ≤ b - c
  · have big : 1 - c - b < z 0 ∨ 1 - c - b < z 2 := by
      by_contra h
      rw [not_or, not_lt, not_lt] at h
      exact out ⟨pay, Or.inl ⟨low'.2, low'.1, h.1, h.2, pz⟩⟩
    rcases big with h | h
    · exact three _ (insert_nonempty _ _) _ (low E pay pz low'.1 low'.2 h) tx.symm
    · obtain ⟨x, xW, l, s⟩ := low E pay' pz' (by rw [e1]; exact low'.2) (by rw [e3]; exact low'.1)
        (by rw [e0]; exact h)
      refine three {0, 1, 3} (insert_nonempty _ _) b ⟨x ∘ sg, back x xW, fun i hi => ?_, ?_⟩
        ty.symm
      · simp only [mem_insert, mem_singleton] at hi
        rcases hi with rfl | rfl | rfl
        exacts [l 2 (by simp), l 3 (by simp), l 1 (by simp)]
      · rw [s013]
        rw [s123] at s
        show x 2 + x 3 + x 1 ≤ b
        linarith
  have cases : (z 1 < b - c ∧ b - c < z 3) ∨ (z 3 < b - c ∧ b - c < z 1) := by
    rcases lt_or_ge (z 1) (b - c) with h1 | h1
    · exact Or.inl ⟨h1, not_le.1 fun h3 => low' ⟨h1.le, h3⟩⟩
    · have h3 : z 3 < b - c := not_le.1 fun h3 => high' ⟨h1, h3⟩
      exact Or.inr ⟨h3, not_le.1 fun h => low' ⟨h, h3.le⟩⟩
  rcases cases with ⟨h1, h3⟩ | ⟨h3, h1⟩
  · exact three _ (insert_nonempty _ _) _ (split E pay pz h1 h3 out) tu.symm
  · obtain ⟨x, xW, l, s⟩ := split E pay' pz' (by rw [e1]; exact h3) (by rw [e3]; exact h1) out'
    refine three {0, 2, 3} (insert_nonempty _ _) _ ⟨x ∘ sg, back x xW, fun i hi => ?_, ?_⟩ tv.symm
    · simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      exacts [l 2 (by simp), l 0 (by simp), l 1 (by simp)]
    · rw [s023]
      rw [s012] at s
      show x 2 + x 0 + x 1 ≤ 1 - c - (b - c)
      linarith

/-! ## A member -/

/-- The game with the worths of `p` (zero on coalitions of fewer than two players). -/
noncomputable def game (p : P) (S : Finset (Fin 4)) : ℝ :=
  if S = univ then p.q
  else if S = {0, 1} then p.axv else if S = {0, 2} then p.axy else if S = {0, 3} then p.axu
  else if S = {1, 2} then p.avy else if S = {1, 3} then p.avu else if S = {2, 3} then p.ayu
  else if S = {0, 1, 2} then p.q - p.h2 else if S = {0, 2, 3} then p.q - p.h1
  else if S = {1, 2, 3} then p.r0 else if S = {0, 1, 3} then p.r3 else 0

lemma game_is (p : P) : Game p (game p) := by
  constructor
  case single =>
    intro i
    have n : ∀ T : Finset (Fin 4), T.card ≠ 1 → ({i} : Finset (Fin 4)) ≠ T := fun T h e =>
      h (e ▸ card_singleton i)
    unfold game
    iterate 11 rw [if_neg (n _ (by decide))]
  all_goals
    (unfold game
     repeat' first
       | rw [if_pos rfl]
       | rw [if_neg (by decide)])

/-- `a = 1/10`, `b = 17/100`, `c = 9/100`: `3a/2 < b < 2a`, caps `b - c < a`. -/
theorem member : Solvable (game (eqP (1 / 10) (17 / 100) (9 / 100))) :=
  ⟨_, stable17 (game_is _) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num⟩⟩

end VNM.Shape

#print axioms VNM.Shape.internal
#print axioms VNM.Shape.stable17
#print axioms VNM.Shape.member
