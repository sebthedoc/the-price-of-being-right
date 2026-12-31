import Shape

/-!
Internal stability of the set of §18.2 **with the walls** (SHAPE13-frozen-v2 §7, Theorem I,
sha256 96d25551…), for general worths under (C1)–(C4).  Players `0,1,2,3` are `X, v, Y, u`.
External stability is not claimed.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Finset

namespace VNM.Walls

open VNM.Shape

variable {p : P}

/-- (C1)–(C4). -/
structure Conds (p : P) : Prop where
  k1a : p.axu + p.avu - p.axv ≤ 2 * p.h2
  k1b : p.ayu + p.avu - p.avy ≤ 2 * p.h2
  k1c : p.axu + p.ayu - p.axy ≤ 2 * p.h2
  k1d : p.axv + p.avu - p.axu ≤ 2 * p.h1
  k1e : p.avy + p.avu - p.ayu ≤ 2 * p.h1
  k1f : p.axv + p.avy - p.axy ≤ 2 * p.h1
  c2 : p.avu ≤ p.h1 + p.h2
  c2E1 : p.avu + (p.r0 - p.avy - p.h2) ≤ p.h1 + p.h2
  c2E4 : p.avu + (p.r3 - p.axu - p.h1) ≤ p.h1 + p.h2
  c3a : p.r3 ≤ p.axu - p.avu + 2 * p.h1 + p.h2
  c3b : p.r0 ≤ p.avy - p.avu + p.h1 + 2 * p.h2
  c4a : 2 * p.r3 + om p ≤ p.q
  c4b : 2 * p.r0 + om p ≤ p.q
  c4c : p.r3 ≤ 2 * p.h2 + om p
  c4d : p.r0 ≤ 2 * p.h1 + om p
  om0 : 0 < om p
  xy : p.axy + p.avu ≤ p.q
  mvy : p.avy < p.h1 + (p.q - p.r3)
  myu : p.ayu < p.h2 + (p.q - p.r3)
  mxv : p.axv < p.h1 + (p.q - p.r0)
  mxu : p.axu < p.h2 + (p.q - p.r0)

lemma Conds.sw (H : Conds p) : Conds (sw p) := by
  have e := om_sw p
  exact
    { k1a := H.k1e
      k1b := H.k1d
      k1c := by show p.avy + p.axv - p.axy ≤ 2 * p.h1; linarith [H.k1f]
      k1d := H.k1b
      k1e := H.k1a
      k1f := by show p.ayu + p.axu - p.axy ≤ 2 * p.h2; linarith [H.k1c]
      c2 := by show p.avu ≤ p.h2 + p.h1; linarith [H.c2]
      c2E1 := by show p.avu + (p.r3 - p.axu - p.h1) ≤ p.h2 + p.h1; linarith [H.c2E4]
      c2E4 := by show p.avu + (p.r0 - p.avy - p.h2) ≤ p.h2 + p.h1; linarith [H.c2E1]
      c3a := by show p.r0 ≤ p.avy - p.avu + 2 * p.h2 + p.h1; linarith [H.c3b]
      c3b := by show p.r3 ≤ p.axu - p.avu + p.h2 + 2 * p.h1; linarith [H.c3a]
      c4a := by rw [e]; exact H.c4b
      c4b := by rw [e]; exact H.c4a
      c4c := by rw [e]; exact H.c4d
      c4d := by rw [e]; exact H.c4c
      om0 := e.symm ▸ H.om0
      xy := H.xy
      mvy := H.mxu
      myu := H.mxv
      mxv := H.myu
      mxu := H.mvy }

/-- The walls on the `Y` side: `Wu`, `Wv` and the bent wall `B`. -/
def WallY (p : P) (x : Fin 4 → ℝ) : Prop :=
  (x 3 = p.h2 ∧ x 1 ≤ p.h1 ∧ p.q - p.r3 ≤ x 2) ∨
  (x 1 = p.h1 ∧ x 3 ≤ p.h2 ∧ p.q - p.r3 ≤ x 2 ∧ p.r3 - p.h1 - p.h2 ≤ x 0) ∨
  (x 0 + x 1 = p.r3 - p.h2 ∧ p.r3 - p.h1 - p.h2 - (x 2 - (p.q - p.r3)) ≤ x 0 ∧
    x 0 ≤ p.r3 - p.h1 - p.h2 ∧ p.q - p.r3 ≤ x 2)

/-- The walls on the `X` side: `Wv'`, `Wu'` and the bent wall `B'`. -/
def WallX (p : P) (x : Fin 4 → ℝ) : Prop :=
  (x 1 = p.h1 ∧ x 3 ≤ p.h2 ∧ p.q - p.r0 ≤ x 0) ∨
  (x 3 = p.h2 ∧ x 1 ≤ p.h1 ∧ p.q - p.r0 ≤ x 0 ∧ p.r0 - p.h1 - p.h2 ≤ x 2) ∨
  (x 2 + x 3 = p.r0 - p.h1 ∧ p.r0 - p.h1 - p.h2 - (x 0 - (p.q - p.r0)) ≤ x 2 ∧
    x 2 ≤ p.r0 - p.h1 - p.h2 ∧ p.q - p.r0 ≤ x 0)

/-- Slivers and walls; each is taken together with all six pairs.  The `X`-`v` sliver only if
`E3 ≤ 0`, the `Y`-`u` sliver only if `E2 ≤ 0`. -/
def Extra (p : P) (x : Fin 4 → ℝ) : Prop :=
  SlXu p x ∨ SlYv p x ∨ (p.r3 - p.axv - p.h2 ≤ 0 ∧ SlXv p x) ∨
    (p.r0 - p.ayu - p.h1 ≤ 0 ∧ SlYu p x) ∨ WallY p x ∨ WallX p x

/-- The set `W*`. -/
def Wstar (p : P) : Set (Fin 4 → ℝ) :=
  {x | Pay p x ∧ (Core p x ∨ Surf p x ∨ Strip p x ∨ (Pairs p x ∧ Extra p x))}

/-! ## The mirror `X ↔ Y`, `v ↔ u` -/

lemma surf_sw (om0 : 0 ≤ om p) {x : Fin 4 → ℝ} (pay : Pay p x) (c : Surf p x) :
    Surf (sw p) (x ∘ sg) := by
  obtain ⟨c1, c2, c3⟩ := c
  have tot := pay.2
  have e0 : (x ∘ sg) 0 = x 2 := rfl
  have e1 : (x ∘ sg) 1 = x 3 := rfl
  have e2 : (x ∘ sg) 2 = x 0 := rfl
  have e3 : (x ∘ sg) 3 = x 1 := rfl
  have elu : lu (sw p) (x ∘ sg) = lv p x := by
    unfold lu lv VNM.Shape.sw
    simp only [e0, e2]
    rw [max_comm (p.avy - x 2)]
  have elv : lv (sw p) (x ∘ sg) = lu p x := by
    unfold lu lv VNM.Shape.sw
    simp only [e0, e2]
    rw [max_comm (p.ayu - x 2)]
  have ecl : cl (sw p) (x ∘ sg) = -cl p x := by
    unfold cl
    rw [om_sw, e0, e2]
    rcases le_total (x 0 - x 2) (om p) with a | a <;>
      rcases le_total (-om p) (x 0 - x 2) with b | b <;>
      simp only [min_def, max_def] <;> split_ifs <;> linarith
  refine ⟨?_, ?_, ?_⟩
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

lemma pairs_sw {x : Fin 4 → ℝ} (h : Pairs p x) : Pairs (sw p) (x ∘ sg) := by
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := h
  have e0 : (x ∘ sg) 0 = x 2 := rfl
  have e1 : (x ∘ sg) 1 = x 3 := rfl
  have e2 : (x ∘ sg) 2 = x 0 := rfl
  have e3 : (x ∘ sg) 3 = x 1 := rfl
  unfold Pairs VNM.Shape.sw
  simp only [e0, e1, e2, e3]
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

lemma extra_sw {x : Fin 4 → ℝ} (h : Extra p x) : Extra (sw p) (x ∘ sg) := by
  have e0 : (x ∘ sg) 0 = x 2 := rfl
  have e1 : (x ∘ sg) 1 = x 3 := rfl
  have e2 : (x ∘ sg) 2 = x 0 := rfl
  have e3 : (x ∘ sg) 3 = x 1 := rfl
  have flip : p.r0 - p.h2 - p.h1 = p.r0 - p.h1 - p.h2 := by ring
  have flip' : p.r3 - p.h2 - p.h1 = p.r3 - p.h1 - p.h2 := by ring
  rcases h with c | c | ⟨E, c⟩ | ⟨E, c⟩ | c | c
  · exact Or.inr (Or.inl c)
  · exact Or.inl c
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨E, c⟩)))
  · exact Or.inr (Or.inr (Or.inl ⟨E, c⟩))
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))
    unfold WallX VNM.Shape.sw
    simp only [e0, e1, e2, e3, flip']
    exact c
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
    unfold WallY VNM.Shape.sw
    simp only [e0, e1, e2, e3, flip]
    exact c

lemma Wstar_sw (om0 : 0 ≤ om p) {x : Fin 4 → ℝ} (hx : x ∈ Wstar p) :
    (x ∘ sg) ∈ Wstar (sw p) := by
  obtain ⟨pay, cases⟩ := hx
  have e0 : (x ∘ sg) 0 = x 2 := rfl
  have e1 : (x ∘ sg) 1 = x 3 := rfl
  have e2 : (x ∘ sg) 2 = x 0 := rfl
  have e3 : (x ∘ sg) 3 = x 1 := rfl
  have tot := pay.2
  refine ⟨⟨fun i => pay.1 _, by rw [e0, e1, e2, e3]; show _ = p.q; linarith⟩, ?_⟩
  rcases cases with c | c | c | ⟨c, d⟩
  · obtain ⟨c1, c2, c3, c4, q⟩ := c
    exact Or.inl ⟨c2, c1, c4, c3, pairs_sw q⟩
  · exact Or.inr (Or.inl (surf_sw om0 pay c))
  · obtain ⟨c1, c2⟩ := c
    refine Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩))
    · rw [e1, e3]; show _ = p.avu; linarith
    · unfold VNM.Shape.sw
      simp only [e0, e1, e2, e3]
      rcases c2 with ⟨a, b, d⟩ | ⟨a, b, d⟩
      · exact Or.inr ⟨a, by linarith, by linarith⟩
      · exact Or.inl ⟨a, by linarith, by linarith⟩
  · exact Or.inr (Or.inr (Or.inr ⟨pairs_sw c, extra_sw d⟩))

/-! ## Every point satisfies every pair -/

lemma pairs_of (H : Conds p) {x : Fin 4 → ℝ} (hx : x ∈ Wstar p) : Pairs p x := by
  obtain ⟨pay, c | c | c | c⟩ := hx
  · exact c.2.2.2.2
  · obtain ⟨b1, b2, b3, b4, b5, b6⟩ := surf_bounds pay c
    exact ⟨by linarith, c.1, by linarith, by linarith, by linarith [H.c2], by linarith⟩
  · obtain ⟨c1, c2⟩ := c
    have t := pay.2
    have := H.xy
    rcases c2 with ⟨a, b, d⟩ | ⟨a, b, d⟩
    · have := H.k1a
      have := H.k1b
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · have := H.k1d
      have := H.k1e
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · exact c.1

/-! ## The surface -/

/-- (M): `v` does not increase when `X` and `Y` increase. -/
lemma surf_mono (om0 : 0 ≤ om p) {x y : Fin 4 → ℝ} (px : Pay p x) (py : Pay p y)
    (d : Surf p x) (c : Surf p y) (l0 : y 0 ≤ x 0) (l2 : y 2 ≤ x 2) : x 1 ≤ y 1 := by
  have tx := px.2
  have ty := py.2
  have bx := su_bounds d.2.1
  have cy := su_bounds c.2.1
  have ex : x 1 = p.q - x 0 - x 2 - su p x := by rw [← d.2.2]; linarith
  have ey : y 1 = p.q - y 0 - y 2 - su p y := by rw [← c.2.2]; linarith
  unfold su at ex ey
  rw [flip_clip d.2.1] at ex
  rw [flip_clip c.2.1] at ey
  have m1 : lv p x ≤ lv p y := max_le_max (max_le_max (by linarith) (by linarith)) le_rfl
  have m2 : p.q - x 0 - x 2 - (p.q - x 0 - x 2 + cl p x) / 2 ≤
      p.q - y 0 - y 2 - (p.q - y 0 - y 2 + cl p y) / 2 := by
    have lip : cl p y - cl p x ≤ (x 0 - y 0) + (x 2 - y 2) := by
      unfold cl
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
  rw [ex, ey]
  exact max_le_max m1 (min_le_min m2 m3)

/-- (O): a surface point with `x_Y ≥ m_Y` and the pair `Xu` slack has `x_u = h2`. -/
lemma surf_face (H : Conds p) {x : Fin 4 → ℝ} (pay : Pay p x) (c : Surf p x)
    (big : p.q - p.r3 ≤ x 2) (slack : p.axu < x 0 + x 3) : x 3 = p.h2 := by
  have t := pay.2
  have n0 := pay.1 0
  have n1 := pay.1 1
  have n3 := pay.1 3
  have om0 := H.om0
  have x0r : x 0 ≤ p.r3 := by linarith
  have ecl : cl p x = -om p := by
    unfold cl
    have : x 0 - x 2 ≤ -om p := by linarith [H.c4a]
    rw [max_eq_left ((min_le_left _ _).trans this)]
  have half : (p.q - x 0 - x 2 + cl p x) / 2 ≤ lu p x := by
    have : p.h2 ≤ lu p x := le_max_right _ _
    rw [ecl]
    linarith [H.c4c]
  have eu : x 3 = lu p x := by
    have := c.2.2
    unfold su at this
    rw [this]
    exact max_eq_left ((min_le_left _ _).trans half)
  have elu : lu p x = max (p.axu - x 0) p.h2 := by
    unfold lu
    refine le_antisymm (max_le (max_le (le_max_left _ _) ?_) (le_max_right _ _))
      (max_le_max (le_max_left _ _) le_rfl)
    exact (show p.ayu - x 2 ≤ p.h2 by linarith [H.myu]).trans (le_max_right _ _)
  rw [eu, elu]
  apply max_eq_right
  by_contra h
  rw [eu, elu, max_eq_left (le_of_not_ge h)] at slack
  linarith

/-! ## The two cases -/

/-- No domination through `{X, v, u}` (the triple without `Y`). -/
lemma noY (H : Conds p) {x y : Fin 4 → ℝ} (hx : x ∈ Wstar p) (hy : y ∈ Wstar p)
    (big : p.q - p.r3 ≤ x 2) (l0 : y 0 < x 0) (l1 : y 1 < x 1) (l3 : y 3 < x 3) : False := by
  obtain ⟨x01, x02, x03, x12, x13, x23⟩ := pairs_of H hx
  obtain ⟨y01, y02, y03, y12, y13, y23⟩ := pairs_of H hy
  have tx := hx.1.2
  have ty := hy.1.2
  have om0 := H.om0
  have y2 : p.q - p.r3 < y 2 := by linarith
  have s01 : p.axv < x 0 + x 1 := by linarith
  have s03 : p.axu < x 0 + x 3 := by linarith
  have s13 : p.avu < x 1 + x 3 := by linarith
  have rr : p.r0 < p.q - p.r3 := by linarith [H.c4a, H.c4b]
  -- the `X`-side walls lie below `x_Y = m_Y`
  have noX : ∀ z : Fin 4 → ℝ, Pay p z → WallX p z → z 2 < p.q - p.r3 := by
    intro z pz c
    have t := pz.2
    have n1 := pz.1 1
    have n3 := pz.1 3
    have h : p.q - p.r0 ≤ z 0 := by
      rcases c with ⟨_, _, h⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, h⟩ <;> exact h
    linarith
  -- `x` is below `u`'s cap, and if `v` is above its cap then `x_X + x_v ≤ r3 - h2`
  have X : x 3 ≤ p.h2 ∧ (p.h1 < x 1 → x 0 + x 1 ≤ p.r3 - p.h2) := by
    rcases hx.2 with c | c | c | ⟨_, c⟩
    · exact ⟨c.1, fun h => absurd c.2.1 (not_le.2 h)⟩
    · have := surf_face H hx.1 c big s03
      exact ⟨this.le, fun _ => by linarith⟩
    · linarith [c.1]
    · rcases c with c | c | ⟨_, c⟩ | ⟨_, c⟩ | c | c
      · linarith [c.2.2.1]
      · linarith [c.2.1, H.mvy]
      · linarith [c.2.2.1]
      · linarith [c.2.1, H.myu]
      · rcases c with ⟨a, b, _⟩ | ⟨a, b, _⟩ | ⟨a, b, c', d⟩
        · exact ⟨a.le, fun h => absurd b (not_le.2 h)⟩
        · exact ⟨b, fun h => absurd a.le (not_le.2 h)⟩
        · exact ⟨by linarith, fun _ => a.le⟩
      · linarith [noX x hx.1 c]
  have y3 : y 3 < p.h2 := lt_of_lt_of_le l3 X.1
  -- the pieces that `y` can lie in
  have Y : (y 1 = p.avu - y 3 ∧ p.h1 ≤ y 1 ∧ p.axu ≤ y 3 + y 0) ∨
      (y 1 = p.h1 ∧ p.r3 - p.h1 - p.h2 ≤ y 0) ∨
      (y 0 + y 1 = p.r3 - p.h2 ∧ p.h1 ≤ y 1) ∨
      (y 0 + y 1 = p.axv ∧ p.h1 ≤ y 1 ∧ p.r3 - p.axv - p.h2 ≤ 0) := by
    rcases hy.2 with c | c | c | ⟨_, c⟩
    · linarith [c.2.2.2.1]
    · linarith [(surf_bounds hy.1 c).2.2.1]
    · obtain ⟨c1, ⟨a, _⟩ | ⟨a, b, _⟩⟩ := c
      · linarith
      · exact Or.inl ⟨by linarith, a, b⟩
    · rcases c with c | c | ⟨E, c⟩ | ⟨_, c⟩ | c | c
      · linarith [c.2.1, c.2.2.1]
      · linarith [c.2.1, H.mvy]
      · exact Or.inr (Or.inr (Or.inr ⟨c.2.2.1, by linarith [c.2.1, c.2.2.1], E⟩))
      · linarith [c.2.1, H.myu]
      · rcases c with ⟨a, _⟩ | ⟨a, _, _, d⟩ | ⟨a, b, c', d⟩
        · linarith
        · exact Or.inr (Or.inl ⟨a, d⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨a, by linarith⟩))
      · linarith [noX y hy.1 c]
  have y1 : p.h1 ≤ y 1 := by
    rcases Y with c | c | c | c
    exacts [c.2.1, c.1.ge, c.2, c.2.1]
  have s := X.2 (lt_of_le_of_lt y1 l1)
  rcases Y with ⟨a, b, c⟩ | ⟨a, b⟩ | ⟨a, _⟩ | ⟨a, _, E⟩
  · linarith [H.c3a]
  · linarith
  · linarith
  · linarith

/-- No domination through `{X, v, Y}` (the triple without `u`). -/
lemma noU (H : Conds p) {x y : Fin 4 → ℝ} (hx : x ∈ Wstar p) (hy : y ∈ Wstar p)
    (h3 : p.h2 ≤ x 3) (l0 : y 0 < x 0) (l1 : y 1 < x 1) (l2 : y 2 < x 2) : False := by
  obtain ⟨x01, x02, x03, x12, x13, x23⟩ := pairs_of H hx
  obtain ⟨y01, y02, y03, y12, y13, y23⟩ := pairs_of H hy
  have tx := hx.1.2
  have ty := hy.1.2
  have om0 := H.om0
  have y3 : p.h2 < y 3 := by linarith
  have s03 : p.axu < y 0 + y 3 := by linarith
  have s13 : p.avu < y 1 + y 3 := by linarith
  have s23 : p.ayu < y 2 + y 3 := by linarith
  have Y : Surf p y ∨ (y 2 + y 3 = p.r0 - p.h1 ∧
      p.r0 - p.h1 - p.h2 - (y 0 - (p.q - p.r0)) ≤ y 2 ∧ y 2 ≤ p.r0 - p.h1 - p.h2 ∧
      p.q - p.r0 ≤ y 0) := by
    rcases hy.2 with c | c | c | ⟨_, c⟩
    · linarith [c.1]
    · exact Or.inl c
    · linarith [c.1]
    · rcases c with c | c | ⟨_, c⟩ | ⟨_, c⟩ | c | c
      · linarith [c.2.2.1]
      · linarith [c.2.2.2.2.2]
      · linarith [c.2.2.2.2.2]
      · linarith [c.2.2.1]
      · rcases c with ⟨a, _⟩ | ⟨_, a, _⟩ | ⟨a, b, c', d⟩
        · linarith
        · linarith
        · linarith
      · rcases c with ⟨_, a, _⟩ | ⟨a, _⟩ | c
        · linarith
        · linarith
        · exact Or.inr c
  rcases Y with c | ⟨b1, b2, b3, b4⟩
  · -- `y` on the surface: `x_v ≤ y_v`
    have by' := surf_bounds hy.1 c
    have key : x 1 ≤ p.h1 → False := fun h => by linarith [by'.2.2.2.2.2]
    rcases hx.2 with d | d | d | ⟨_, d⟩
    · exact key d.2.1
    · linarith [surf_mono H.om0.le hx.1 hy.1 d c l0.le l2.le]
    · exact key (by linarith [d.1, H.c2])
    · rcases d with d | d | ⟨_, d⟩ | ⟨_, d⟩ | d | d
      · exact key d.2.2.2.2.2
      · linarith [d.2.2.1, by'.2.2.2.2.1]
      · linarith [d.2.2.1, by'.2.2.2.1]
      · exact key d.2.2.2.2.2
      · rcases d with ⟨_, a, _⟩ | ⟨a, _⟩ | ⟨a, b, c', e⟩
        · exact key a
        · exact key a.le
        · exact key (by linarith)
      · rcases d with ⟨a, _⟩ | ⟨_, a, _⟩ | ⟨a, b, c', e⟩
        · exact key a.le
        · exact key a
        · exact key (by linarith)
  · -- `y` on the bent wall `B'`
    have E1 : p.avy ≤ y 1 + y 2 := y12
    have tau : 0 < p.r0 - p.h1 - p.h2 - y 2 := by linarith
    have x0 : p.q - p.r0 < x 0 := lt_of_le_of_lt b4 l0
    have rr : p.r3 < p.q - p.r0 := by linarith [H.c4a, H.c4b]
    have noY : ∀ z : Fin 4 → ℝ, Pay p z → WallY p z → z 0 < p.q - p.r0 := by
      intro z pz d
      have t := pz.2
      have n1 := pz.1 1
      have n3 := pz.1 3
      have h : p.q - p.r3 ≤ z 2 := by
        rcases d with ⟨_, _, h⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, h⟩ <;> exact h
      linarith
    have key : p.h1 ≤ x 1 → False := fun h => by linarith
    rcases hx.2 with d | d | d | ⟨_, d⟩
    · linarith [d.2.2.1]
    · exact key (surf_bounds hx.1 d).2.2.2.2.2
    · obtain ⟨d1, ⟨a, _⟩ | ⟨a, _⟩⟩ := d
      · linarith [H.c2E1]
      · exact key a
    · rcases d with d | d | ⟨_, d⟩ | ⟨E, d⟩ | d | d
      · linarith [d.2.1, H.mxu]
      · exact key (by linarith [d.2.1, d.2.2.1])
      · linarith [d.2.1, H.mxv]
      · linarith [d.2.2.1]
      · linarith [noY x hx.1 d]
      · rcases d with ⟨a, _⟩ | ⟨a, _, b, c'⟩ | ⟨a, b, c', e⟩
        · exact key a.ge
        · linarith
        · linarith

/-! ## Internal stability -/

/-- **Internal stability of the set with the walls** (Theorem I). -/
theorem internal {w : Finset (Fin 4) → ℝ} (G : Game p w) (H : Conds p) {x y : Fin 4 → ℝ}
    (hx : x ∈ Wstar p) (hy : y ∈ Wstar p) : ¬ Dominates w x y := by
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
  have om0 := H.om0.le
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
    exact noU H hx hy (by linarith) a b c
  · obtain ⟨s, a, b, c⟩ := three 0 2 3 (by decide) (by decide) (by decide) e
    rw [G.tv] at s
    exact noU H.sw (Wstar_sw om0 hx) (Wstar_sw om0 hy) (show p.h1 ≤ x 1 by linarith) b c a
  · obtain ⟨s, a, b, c⟩ := three 1 2 3 (by decide) (by decide) (by decide) e
    rw [G.tx] at s
    exact noY H.sw (Wstar_sw om0 hx) (Wstar_sw om0 hy) (show p.q - p.r0 ≤ x 0 by linarith) b c a
  · obtain ⟨s, a, b, c⟩ := three 0 1 3 (by decide) (by decide) (by decide) e
    rw [G.ty] at s
    exact noY H hx hy (by linarith) a b c
  · rw [e, G.all, Fin.sum_univ_four] at le
    have l0 := m (a := 0) (by rw [e]; simp)
    have l1 := m (a := 1) (by rw [e]; simp)
    have l2 := m (a := 2) (by rw [e]; simp)
    have l3 := m (a := 3) (by rw [e]; simp)
    linarith

/-! ## A member with a non-empty wall -/

/-- `a = 1/20`, `b = 7/80`, `v(de) = a`, moved by `e = a/25` so that `E3 = E4 = 3e > 0`. -/
noncomputable def mem : P :=
  ⟨19 / 20, 6 / 125, 1 / 20, 6 / 125, 1 / 20, 1 / 20, 1 / 20, 71 / 2000, 71 / 2000, 7 / 80,
    179 / 2000⟩

lemma mem_om : om mem = 6 / 125 := by
  unfold om mem
  norm_num [min_def]

lemma mem_conds : Conds mem := by
  have e := mem_om
  constructor <;> (try rw [e]) <;> norm_num [mem]

/-- A point of the wall `Wu` above `Y`'s cap, so the walls are not contained in the core. -/
theorem mem_wall : ∃ x ∈ Wstar mem, x 3 = mem.h2 ∧ mem.q - mem.r3 < x 2 ∧ ¬ Core mem x := by
  refine ⟨![1 / 80, 71 / 2000, 1733 / 2000, 71 / 2000], ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨fun i => ?_, ?_⟩, Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩))⟩
    · fin_cases i <;> norm_num
    · norm_num [mem]
    · unfold Pairs
      norm_num [mem]
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ?_)))))
      norm_num [mem]
  · norm_num [mem]
  · norm_num [mem]
  · intro c
    have := c.2.2.2.1
    norm_num [mem] at this

theorem mem_internal (w : Finset (Fin 4) → ℝ) (G : Game mem w) :
    ∀ x ∈ Wstar mem, ∀ y ∈ Wstar mem, ¬ Dominates w x y :=
  fun _ hx _ hy => internal G mem_conds hx hy

end VNM.Walls

#print axioms VNM.Walls.internal
#print axioms VNM.Walls.mem_wall
#print axioms VNM.Walls.mem_internal
