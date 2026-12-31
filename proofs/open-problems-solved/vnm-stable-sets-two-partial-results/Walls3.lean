import Walls

/-!
The set `W**` of EXISTENCE v50, Appendix J §§10–11 (sha256 05c04f12…): trimmed strips, tilted
surface, walls by orientation.  Theorem I' (internal) and Theorem II (external at `x(T) = q`) under
G1–G6, hence `W**` is a stable set of the four-player game.  Players `0,1,2,3` are `X, v, Y, u`.

The surface takes any 1-Lipschitz `φ` with the two face values; this class is closed under the swaps
`u ↔ v` and `X ↔ Y`, which give the other orientations.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Finset

namespace VNM.Walls3

open VNM.Shape VNM.Walls

variable {p : P} {D0 wd : ℝ} {φ : ℝ → ℝ} {α β : Bool}

def E1 (p : P) : ℝ := p.r0 - p.avy - p.h2
def E2 (p : P) : ℝ := p.r0 - p.ayu - p.h1
def E3 (p : P) : ℝ := p.r3 - p.axv - p.h2
def E4 (p : P) : ℝ := p.r3 - p.axu - p.h1

/-! ## The two swaps -/

/-- `u ↔ v`. -/
def suv (p : P) : P :=
  ⟨p.q, p.axu, p.axy, p.axv, p.ayu, p.avu, p.avy, p.h2, p.h1, p.r0, p.r3⟩

/-- `X ↔ Y`. -/
def sxy (p : P) : P :=
  ⟨p.q, p.avy, p.axy, p.ayu, p.axv, p.avu, p.axu, p.h1, p.h2, p.r3, p.r0⟩

def τ : Fin 4 → Fin 4 := ![0, 3, 2, 1]
def ρ : Fin 4 → Fin 4 := ![2, 1, 0, 3]

lemma ττ (x : Fin 4 → ℝ) : (x ∘ τ) ∘ τ = x := by
  funext i; fin_cases i <;> rfl
lemma ρρ (x : Fin 4 → ℝ) : (x ∘ ρ) ∘ ρ = x := by
  funext i; fin_cases i <;> rfl

/-! ## The set -/

/-- The tilted surface. -/
def Surf2 (p : P) (φ : ℝ → ℝ) (x : Fin 4 → ℝ) : Prop :=
  p.axy ≤ x 0 + x 2 ∧ lu p x + lv p x ≤ p.q - x 0 - x 2 ∧
    x 3 = max (lu p x) (min ((p.q - x 0 - x 2 + φ (x 0 - x 2)) / 2) (p.q - x 0 - x 2 - lv p x))

/-- Walls on the `Y` side, by orientation. -/
def YW (p : P) (α : Bool) (x : Fin 4 → ℝ) : Prop :=
  if α then WallY (suv p) (x ∘ τ) else WallY p x

/-- Walls on the `X` side, by orientation. -/
def XW (p : P) (β : Bool) (x : Fin 4 → ℝ) : Prop :=
  if β then WallX p x else WallX (suv p) (x ∘ τ)

/-- Slivers (with the dropping rule) and walls. -/
def Extra2 (p : P) (α β : Bool) (x : Fin 4 → ℝ) : Prop :=
  (¬ (α = true ∧ 0 < E4 p) ∧ SlXu p x) ∨ (¬ (α = false ∧ 0 < E3 p) ∧ SlXv p x) ∨
  (¬ (β = false ∧ 0 < E1 p) ∧ SlYv p x) ∨ (¬ (β = true ∧ 0 < E2 p) ∧ SlYu p x) ∨
  YW p α x ∨ XW p β x

/-- The set `W**`; `α = true` is `alpha = +1`, `β = true` is `beta = +1`. -/
def V (p : P) (φ : ℝ → ℝ) (α β : Bool) : Set (Fin 4 → ℝ) :=
  {x | Pay p x ∧ (Core p x ∨ Surf2 p φ x ∨ (Strip p x ∧ Pairs p x) ∨
    (Pairs p x ∧ Extra2 p α β x))}

/-- What is used of `φ`. -/
structure Phi (p : P) (D0 wd : ℝ) (φ : ℝ → ℝ) (α β : Bool) : Prop where
  lip : ∀ s t, φ s - φ t ≤ |s - t|
  faceY : ∀ D, D ≤ -D0 - 2 * wd → φ D = if α then wd else -wd
  faceX : ∀ D, D0 + 2 * wd ≤ D → φ D = if β then wd else -wd

/-- G1–G6 without the `E`-parts of G1 and without G2. -/
structure G0 (p : P) (D0 wd : ℝ) : Prop where
  h10 : 0 ≤ p.h1
  h20 : 0 ≤ p.h2
  wd0 : 0 < wd
  gwD : wd ≤ D0
  gwq : wd ≤ p.q / 4
  g1 : p.avu ≤ p.h1 + p.h2
  g3a : p.axv ≤ p.q / 4
  g3b : p.axy ≤ p.q / 4
  g3c : p.axu ≤ p.q / 4
  g3d : p.avy ≤ p.q / 4
  g3e : p.avu ≤ p.q / 4
  g3f : p.ayu ≤ p.q / 4
  g3g : p.h1 ≤ p.q / 4
  g3h : p.h2 ≤ p.q / 4
  g4a : |p.axv - p.axu| ≤ wd
  g4b : |p.avy - p.ayu| ≤ wd
  g4c : |p.h1 - p.h2| ≤ wd
  g5a : p.r0 ≤ 2 * p.h1 + wd
  g5b : p.r0 ≤ 2 * p.h2 + wd
  g5c : p.r3 ≤ 2 * p.h1 + wd
  g5d : p.r3 ≤ 2 * p.h2 + wd
  g6a : p.axv ≤ D0
  g6b : p.axy ≤ D0
  g6c : p.axu ≤ D0
  g6d : p.avy ≤ D0
  g6e : p.avu ≤ D0
  g6f : p.ayu ≤ D0
  g6g : D0 ≤ p.q - 2 * p.r0 - 2 * wd
  g6h : D0 ≤ p.q - 2 * p.r3 - 2 * wd

/-- G1–G6. -/
structure G (p : P) (D0 wd : ℝ) : Prop extends G0 p D0 wd where
  g1a : p.avu + E1 p ≤ p.h1 + p.h2
  g1b : p.avu + E2 p ≤ p.h1 + p.h2
  g1c : p.avu + E3 p ≤ p.h1 + p.h2
  g1d : p.avu + E4 p ≤ p.h1 + p.h2
  g2a : p.r3 ≤ p.axu - p.avu + 2 * p.h1 + p.h2
  g2b : p.r3 ≤ p.axv - p.avu + 2 * p.h2 + p.h1
  g2c : p.r0 ≤ p.avy - p.avu + p.h1 + 2 * p.h2
  g2d : p.r0 ≤ p.ayu - p.avu + p.h2 + 2 * p.h1

/-- What internal stability uses of the `E`-parts of G1 and of G2: only the one for each
orientation. -/
structure Int4 (p : P) (α β : Bool) : Prop where
  ia : α = false → p.avu + E4 p ≤ p.h1 + p.h2
  ib : α = true → p.avu + E3 p ≤ p.h1 + p.h2
  ic : β = true → p.avu + E1 p ≤ p.h1 + p.h2
  id : β = false → p.avu + E2 p ≤ p.h1 + p.h2

/-- Orientation as §10 chooses it. -/
structure Or4 (p : P) (α β : Bool) : Prop where
  a : α = false → 0 < E4 p → E4 p ≤ E3 p
  b : α = true → 0 < E3 p → E3 p ≤ E4 p
  c : β = true → 0 < E1 p → E1 p ≤ E2 p
  d : β = false → 0 < E2 p → E2 p ≤ E1 p

/-- Consequences: (C4) of Theorem I. -/
lemma G0.facts (H : G0 p D0 wd) : 0 < p.q ∧ 2 * p.r0 + 3 * wd ≤ p.q ∧ 2 * p.r3 + 3 * wd ≤ p.q := by
  have o0 := H.wd0
  have a := H.gwD
  have a' := H.gwq
  exact ⟨by linarith, by linarith [H.g6g], by linarith [H.g6h]⟩

lemma G0.uv (H : G0 p D0 wd) : G0 (suv p) D0 wd := by
  have e1 : E1 (suv p) = E2 p := rfl
  have e2 : E2 (suv p) = E1 p := rfl
  have e3 : E3 (suv p) = E4 p := rfl
  have e4 : E4 (suv p) = E3 p := rfl
  have c : p.h2 + p.h1 = p.h1 + p.h2 := add_comm _ _
  exact
    { h10 := H.h20, h20 := H.h10, wd0 := H.wd0, gwD := H.gwD, gwq := H.gwq
      g1 := show p.avu ≤ p.h2 + p.h1 by rw [c]; exact H.g1
      g3a := H.g3c, g3b := H.g3b, g3c := H.g3a, g3d := H.g3f, g3e := H.g3e, g3f := H.g3d
      g3g := H.g3h, g3h := H.g3g
      g4a := by rw [abs_sub_comm]; exact H.g4a
      g4b := by rw [abs_sub_comm]; exact H.g4b
      g4c := by rw [abs_sub_comm]; exact H.g4c
      g5a := H.g5b
      g5b := H.g5a
      g5c := H.g5d
      g5d := H.g5c
      g6a := H.g6c, g6b := H.g6b, g6c := H.g6a, g6d := H.g6f, g6e := H.g6e, g6f := H.g6d
      g6g := H.g6g
      g6h := H.g6h }

lemma G0.xy (H : G0 p D0 wd) : G0 (sxy p) D0 wd := by
  have e1 : E1 (sxy p) = E3 p := rfl
  have e2 : E2 (sxy p) = E4 p := rfl
  have e3 : E3 (sxy p) = E1 p := rfl
  have e4 : E4 (sxy p) = E2 p := rfl
  exact
    { h10 := H.h10, h20 := H.h20, wd0 := H.wd0, gwD := H.gwD, gwq := H.gwq
      g1 := H.g1,
      g3a := H.g3d, g3b := H.g3b, g3c := H.g3f, g3d := H.g3a, g3e := H.g3e, g3f := H.g3c
      g3g := H.g3g, g3h := H.g3h
      g4a := H.g4b
      g4b := H.g4a
      g4c := H.g4c
      g5a := H.g5c
      g5b := H.g5d
      g5c := H.g5a
      g5d := H.g5b
      g6a := H.g6d, g6b := H.g6b, g6c := H.g6f, g6d := H.g6a, g6e := H.g6e, g6f := H.g6c
      g6g := H.g6h
      g6h := H.g6g }

lemma Int4.uv (I : Int4 p α β) : Int4 (suv p) (!α) (!β) := by
  have e1 : E1 (suv p) = E2 p := by unfold E1 E2 suv; rfl
  have e2 : E2 (suv p) = E1 p := by unfold E1 E2 suv; rfl
  have e3 : E3 (suv p) = E4 p := by unfold E3 E4 suv; rfl
  have e4 : E4 (suv p) = E3 p := by unfold E3 E4 suv; rfl
  have h : (suv p).h1 + (suv p).h2 = p.h1 + p.h2 := add_comm _ _
  have v : (suv p).avu = p.avu := rfl
  refine ⟨fun o => ?_, fun o => ?_, fun o => ?_, fun o => ?_⟩ <;> rw [h, v]
  · rw [e4]; exact I.ib (by simpa using o)
  · rw [e3]; exact I.ia (by simpa using o)
  · rw [e1]; exact I.id (by simpa using o)
  · rw [e2]; exact I.ic (by simpa using o)

lemma Int4.xy (I : Int4 p α β) : Int4 (sxy p) β α := by
  have e1 : E1 (sxy p) = E3 p := rfl
  have e2 : E2 (sxy p) = E4 p := rfl
  have e3 : E3 (sxy p) = E1 p := rfl
  have e4 : E4 (sxy p) = E2 p := rfl
  have h : (sxy p).h1 + (sxy p).h2 = p.h1 + p.h2 := rfl
  have v : (sxy p).avu = p.avu := rfl
  exact ⟨fun o => by rw [e4, h, v]; exact I.id o, fun o => by rw [e3, h, v]; exact I.ic o,
    fun o => by rw [e1, h, v]; exact I.ib o, fun o => by rw [e2, h, v]; exact I.ia o⟩

lemma G.int4 (H : G p D0 wd) : Int4 p α β :=
  ⟨fun _ => H.g1d, fun _ => H.g1c, fun _ => H.g1a, fun _ => H.g1b⟩

lemma Phi.uv (F : Phi p D0 wd φ α β) : Phi (suv p) D0 wd (fun t => -φ t) (!α) (!β) := by
  refine ⟨fun s t => ?_, fun D h => ?_, fun D h => ?_⟩
  · have := F.lip t s
    rw [abs_sub_comm] at this
    linarith
  · rw [F.faceY D h]; cases α <;> simp
  · rw [F.faceX D h]; cases β <;> simp

lemma Phi.xy (F : Phi p D0 wd φ α β) : Phi (sxy p) D0 wd (fun t => φ (-t)) β α := by
  refine ⟨fun s t => ?_, fun D h => ?_, fun D h => ?_⟩
  · have := F.lip (-s) (-t)
    rwa [show -s - -t = -(s - t) by ring, abs_neg] at this
  · exact F.faceX (-D) (by linarith)
  · exact F.faceY (-D) (by linarith)

lemma Or4.uv (O : Or4 p α β) : Or4 (suv p) (!α) (!β) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact O.b (by simpa using h)
  · exact O.a (by simpa using h)
  · exact O.d (by simpa using h)
  · exact O.c (by simpa using h)

lemma Or4.xy (O : Or4 p α β) : Or4 (sxy p) β α :=
  ⟨O.d, O.c, O.b, O.a⟩

/-- Orientation together with `Int4`. -/
structure OI (p : P) (α β : Bool) : Prop extends Or4 p α β, Int4 p α β

lemma OI.uv (O : OI p α β) : OI (suv p) (!α) (!β) :=
  { toOr4 := O.toOr4.uv, toInt4 := O.toInt4.uv }

lemma OI.xy (O : OI p α β) : OI (sxy p) β α :=
  { toOr4 := O.toOr4.xy, toInt4 := O.toInt4.xy }

/-- `W*`'s two wall systems are mirror images. -/
lemma wall_mirror (p : P) (x : Fin 4 → ℝ) : WallX (VNM.Shape.sw p) (x ∘ sg) ↔ WallY p x := by
  have c : p.r3 - p.h2 - p.h1 = p.r3 - p.h1 - p.h2 := by ring
  have e0 : (x ∘ sg) 0 = x 2 := rfl
  have e1 : (x ∘ sg) 1 = x 3 := rfl
  have e2 : (x ∘ sg) 2 = x 0 := rfl
  have e3 : (x ∘ sg) 3 = x 1 := rfl
  unfold WallX WallY VNM.Shape.sw
  simp only [e0, e1, e2, e3, c]

lemma wall_mirror' (p : P) (x : Fin 4 → ℝ) : WallY (VNM.Shape.sw p) (x ∘ sg) ↔ WallX p x := by
  have e : (x ∘ sg) ∘ sg = x := by
    funext i; show x (sg (sg i)) = x i; rw [sg_sg]
  have := wall_mirror (VNM.Shape.sw p) (x ∘ sg)
  rw [e] at this
  exact this.symm

lemma XW_xy (p : P) (α : Bool) (x : Fin 4 → ℝ) : XW (sxy p) α (x ∘ ρ) ↔ YW p α x := by
  have a : (x ∘ ρ) ∘ τ = x ∘ sg := by funext i; fin_cases i <;> rfl
  have b : (x ∘ τ) ∘ sg = x ∘ ρ := by funext i; fin_cases i <;> rfl
  cases α
  · show WallX (suv (sxy p)) ((x ∘ ρ) ∘ τ) ↔ WallY p x
    rw [a]; exact wall_mirror p x
  · show WallX (sxy p) (x ∘ ρ) ↔ WallY (suv p) (x ∘ τ)
    rw [← b]; exact wall_mirror (suv p) (x ∘ τ)

lemma YW_xy (p : P) (β : Bool) (x : Fin 4 → ℝ) : YW (sxy p) β (x ∘ ρ) ↔ XW p β x := by
  have := XW_xy (sxy p) β (x ∘ ρ)
  rw [ρρ] at this
  exact this.symm

lemma V_uv {x : Fin 4 → ℝ} (hx : x ∈ V p φ α β) :
    (x ∘ τ) ∈ V (suv p) (fun t => -φ t) (!α) (!β) := by
  obtain ⟨pay, c⟩ := hx
  have e0 : (x ∘ τ) 0 = x 0 := rfl
  have e1 : (x ∘ τ) 1 = x 3 := rfl
  have e2 : (x ∘ τ) 2 = x 2 := rfl
  have e3 : (x ∘ τ) 3 = x 1 := rfl
  have tot := pay.2
  have prs : Pairs p x → Pairs (suv p) (x ∘ τ) := by
    rintro ⟨q1, q2, q3, q4, q5, q6⟩
    unfold Pairs suv
    simp only [e0, e1, e2, e3]
    exact ⟨q3, q2, q1, by linarith, by linarith, by linarith⟩
  refine ⟨⟨fun i => pay.1 _, by rw [e0, e1, e2, e3]; show _ = p.q; linarith⟩, ?_⟩
  rcases c with c | c | ⟨c, q⟩ | ⟨q, c⟩
  · obtain ⟨c1, c2, c3, c4, q⟩ := c
    exact Or.inl ⟨c2, c1, c3, c4, prs q⟩
  · obtain ⟨c1, c2, c3⟩ := c
    refine Or.inr (Or.inl ⟨c1, ?_, ?_⟩)
    · show lv p x + lu p x ≤ p.q - x 0 - x 2
      linarith
    · show x 1 = max (lv p x) (min ((p.q - x 0 - x 2 + -φ (x 0 - x 2)) / 2)
        (p.q - x 0 - x 2 - lu p x))
      have h1 : x 1 = (p.q - x 0 - x 2) - x 3 := by linarith
      rw [c3, flip_clip c2] at h1
      rw [h1]
      congr 2
      ring
  · refine Or.inr (Or.inr (Or.inl ⟨⟨?_, ?_⟩, prs q⟩))
    · show x 3 + x 1 = p.avu
      linarith [c.1]
    · rcases c.2 with ⟨a, b, d⟩ | ⟨a, b, d⟩
      · exact Or.inr ⟨a, b, d⟩
      · exact Or.inl ⟨a, b, d⟩
  · refine Or.inr (Or.inr (Or.inr ⟨prs q, ?_⟩))
    rcases c with ⟨n, c⟩ | ⟨n, c⟩ | ⟨n, c⟩ | ⟨n, c⟩ | c | c
    · exact Or.inr (Or.inl ⟨fun h => n ⟨by simpa using h.1, h.2⟩, c⟩)
    · exact Or.inl ⟨fun h => n ⟨by simpa using h.1, h.2⟩, c⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨fun h => n ⟨by simpa using h.1, h.2⟩, c⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨fun h => n ⟨by simpa using h.1, h.2⟩, c⟩))
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
      unfold YW at c ⊢
      cases α
      · show WallY (suv (suv p)) ((x ∘ τ) ∘ τ)
        rw [ττ]; exact c
      · exact c
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))
      unfold XW at c ⊢
      cases β
      · exact c
      · show WallX (suv (suv p)) ((x ∘ τ) ∘ τ)
        rw [ττ]; exact c

lemma V_xy {x : Fin 4 → ℝ} (hx : x ∈ V p φ α β) :
    (x ∘ ρ) ∈ V (sxy p) (fun t => φ (-t)) β α := by
  obtain ⟨pay, c⟩ := hx
  have e0 : (x ∘ ρ) 0 = x 2 := rfl
  have e1 : (x ∘ ρ) 1 = x 1 := rfl
  have e2 : (x ∘ ρ) 2 = x 0 := rfl
  have e3 : (x ∘ ρ) 3 = x 3 := rfl
  have tot := pay.2
  have prs : Pairs p x → Pairs (sxy p) (x ∘ ρ) := by
    rintro ⟨q1, q2, q3, q4, q5, q6⟩
    unfold Pairs sxy
    simp only [e0, e1, e2, e3]
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  refine ⟨⟨fun i => pay.1 _, by rw [e0, e1, e2, e3]; show _ = p.q; linarith⟩, ?_⟩
  rcases c with c | c | ⟨c, q⟩ | ⟨q, c⟩
  · obtain ⟨c1, c2, c3, c4, q⟩ := c
    exact Or.inl ⟨c1, c2, c4, c3, prs q⟩
  · obtain ⟨c1, c2, c3⟩ := c
    have elu : lu (sxy p) (x ∘ ρ) = lu p x := by
      unfold lu sxy; simp only [e0, e2]; rw [max_comm (p.ayu - x 2)]
    have elv : lv (sxy p) (x ∘ ρ) = lv p x := by
      unfold lv sxy; simp only [e0, e2]; rw [max_comm (p.avy - x 2)]
    have R : (sxy p).q - (x ∘ ρ) 0 - (x ∘ ρ) 2 = p.q - x 0 - x 2 := by
      rw [e0, e2]; show p.q - x 2 - x 0 = _; ring
    refine Or.inr (Or.inl ⟨?_, ?_, ?_⟩)
    · rw [e0, e2]; show p.axy ≤ _; linarith
    · rw [elu, elv, R]; exact c2
    · rw [elu, elv, R, e3]
      have d : -((x ∘ ρ) 0 - (x ∘ ρ) 2) = x 0 - x 2 := by rw [e0, e2]; ring
      show x 3 = max (lu p x) (min ((p.q - x 0 - x 2 + φ (-((x ∘ ρ) 0 - (x ∘ ρ) 2))) / 2)
        (p.q - x 0 - x 2 - lv p x))
      rw [d]; exact c3
  · refine Or.inr (Or.inr (Or.inl ⟨⟨c.1, ?_⟩, prs q⟩))
    rcases c.2 with ⟨a, b, d⟩ | ⟨a, b, d⟩
    · exact Or.inl ⟨a, d, b⟩
    · exact Or.inr ⟨a, d, b⟩
  · refine Or.inr (Or.inr (Or.inr ⟨prs q, ?_⟩))
    rcases c with ⟨n, c⟩ | ⟨n, c⟩ | ⟨n, c⟩ | ⟨n, c⟩ | c | c
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨n, c⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨n, c⟩))
    · exact Or.inr (Or.inl ⟨n, c⟩)
    · exact Or.inl ⟨n, c⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((XW_xy p α x).2 c)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((YW_xy p β x).2 c)))))

/-! ## Basic facts -/

lemma surf2_bounds {x : Fin 4 → ℝ} (pay : Pay p x) (c : Surf2 p φ x) :
    lu p x ≤ x 3 ∧ lv p x ≤ x 1 := by
  obtain ⟨c1, c2, c3⟩ := c
  have t := pay.2
  have a : lu p x ≤ x 3 := c3 ▸ le_max_left _ _
  have b : x 3 ≤ p.q - x 0 - x 2 - lv p x := c3 ▸ max_le (by linarith) (min_le_right _ _)
  exact ⟨a, by linarith⟩

lemma lu_ge (x : Fin 4 → ℝ) : p.axu - x 0 ≤ lu p x ∧ p.ayu - x 2 ≤ lu p x ∧ p.h2 ≤ lu p x :=
  ⟨(le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
    le_max_right _ _⟩

lemma lv_ge (x : Fin 4 → ℝ) : p.axv - x 0 ≤ lv p x ∧ p.avy - x 2 ≤ lv p x ∧ p.h1 ≤ lv p x :=
  ⟨(le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
    le_max_right _ _⟩

lemma pairs_of (H : G0 p D0 wd) {x : Fin 4 → ℝ} (hx : x ∈ V p φ α β) : Pairs p x := by
  obtain ⟨pay, c | c | c | c⟩ := hx
  · exact c.2.2.2.2
  · have b := surf2_bounds pay c
    have u := lu_ge (p := p) x
    have v := lv_ge (p := p) x
    exact ⟨by linarith, c.1, by linarith, by linarith, by linarith [H.g1], by linarith⟩
  · exact c.2
  · exact c.1

/-- **(G6): the whole `Y`-cap lies where `φ = α·wd`.** -/
lemma cap (H : G0 p D0 wd) (F : Phi p D0 wd φ α β) {x : Fin 4 → ℝ} (pay : Pay p x)
    (big : p.q - p.r3 ≤ x 2) : φ (x 0 - x 2) = if α then wd else -wd := by
  have t := pay.2
  refine F.faceY _ ?_
  linarith [pay.1 1, pay.1 3, H.g6h]

/-- `v` does not increase on the surface when `X` and `Y` increase. -/
lemma surf_mono (F : Phi p D0 wd φ α β) {x y : Fin 4 → ℝ} (px : Pay p x) (py : Pay p y)
    (d : Surf2 p φ x) (c : Surf2 p φ y) (l0 : y 0 ≤ x 0) (l2 : y 2 ≤ x 2) : x 1 ≤ y 1 := by
  have tx := px.2
  have ty := py.2
  have ex : x 1 = p.q - x 0 - x 2 - x 3 := by linarith
  have ey : y 1 = p.q - y 0 - y 2 - y 3 := by linarith
  rw [d.2.2, flip_clip d.2.1] at ex
  rw [c.2.2, flip_clip c.2.1] at ey
  rw [ex, ey]
  have m1 : lv p x ≤ lv p y := max_le_max (max_le_max (by linarith) (by linarith)) le_rfl
  have m2 : p.q - x 0 - x 2 - (p.q - x 0 - x 2 + φ (x 0 - x 2)) / 2 ≤
      p.q - y 0 - y 2 - (p.q - y 0 - y 2 + φ (y 0 - y 2)) / 2 := by
    have l := F.lip (y 0 - y 2) (x 0 - x 2)
    have a : |y 0 - y 2 - (x 0 - x 2)| ≤ (x 0 - y 0) + (x 2 - y 2) := by
      rw [abs_le]; constructor <;> linarith
    linarith
  have m3 : p.q - x 0 - x 2 - lu p x ≤ p.q - y 0 - y 2 - lu p y := by
    have u := lu_ge (p := p) x
    have : lu p y ≤ lu p x + (x 0 - y 0) + (x 2 - y 2) := by
      refine max_le (max_le ?_ ?_) ?_ <;> linarith [u.1, u.2.1, u.2.2]
    linarith
  exact max_le_max m1 (min_le_min m2 m3)

lemma XW_x0 {x : Fin 4 → ℝ} (c : XW p β x) : p.q - p.r0 ≤ x 0 := by
  unfold XW at c
  cases β
  · rcases c with ⟨_, _, h⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, h⟩ <;> exact h
  · rcases c with ⟨_, _, h⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, h⟩ <;> exact h

lemma YW_x2 {x : Fin 4 → ℝ} (c : YW p α x) : p.q - p.r3 ≤ x 2 := by
  unfold YW at c
  cases α
  · rcases c with ⟨_, _, h⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, h⟩ <;> exact h
  · rcases c with ⟨_, _, h⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, h⟩ <;> exact h

/-- A wall point with `u ≥ h2` has `v ≤ h1`. -/
lemma wall_v {x : Fin 4 → ℝ} (pay : Pay p x) (c : YW p α x ∨ XW p β x) (h : p.h2 ≤ x 3) :
    x 1 ≤ p.h1 := by
  have t := pay.2
  have e0 : (x ∘ τ) 0 = x 0 := rfl
  have e1 : (x ∘ τ) 1 = x 3 := rfl
  have e2 : (x ∘ τ) 2 = x 2 := rfl
  have e3 : (x ∘ τ) 3 = x 1 := rfl
  rcases c with c | c
  · unfold YW at c
    cases α
    · change WallY p x at c
      rcases c with ⟨_, a, _⟩ | ⟨a, _⟩ | ⟨a, b, d, e⟩
      · exact a
      · exact a.le
      · linarith
    · change WallY (suv p) (x ∘ τ) at c
      unfold WallY suv at c
      simp only [e0, e1, e2, e3] at c
      rcases c with ⟨a, _, _⟩ | ⟨_, a, _⟩ | ⟨a, b, d, e⟩
      · exact a.le
      · exact a
      · linarith
  · unfold XW at c
    cases β
    · change WallX (suv p) (x ∘ τ) at c
      unfold WallX suv at c
      simp only [e0, e1, e2, e3] at c
      rcases c with ⟨_, a, _⟩ | ⟨a, _⟩ | ⟨a, b, d, e⟩
      · exact a
      · exact a.le
      · linarith
    · change WallX p x at c
      rcases c with ⟨a, _⟩ | ⟨_, a, _⟩ | ⟨a, b, d, e⟩
      · exact a.le
      · exact a
      · linarith

/-! ## Theorem I' (internal) -/

/-- No domination through `{X, v, u}`, orientation `alpha = -1`. -/
lemma noY0 (H : G0 p D0 wd) (g2a : p.r3 ≤ p.axu - p.avu + 2 * p.h1 + p.h2)
    (F : Phi p D0 wd φ false β) {x y : Fin 4 → ℝ} (hx : x ∈ V p φ false β)
    (hy : y ∈ V p φ false β) (big : p.q - p.r3 ≤ x 2) (l0 : y 0 < x 0) (l1 : y 1 < x 1)
    (l3 : y 3 < x 3) : False := by
  obtain ⟨x01, x02, x03, x12, x13, x23⟩ := pairs_of H hx
  obtain ⟨y01, y02, y03, y12, y13, y23⟩ := pairs_of H hy
  have tx := hx.1.2
  have ty := hy.1.2
  have om0 := H.wd0
  obtain ⟨q0, f0, f3⟩ := H.facts
  have y2 : p.q - p.r3 < y 2 := by linarith
  have s01 : p.axv < x 0 + x 1 := by linarith
  have s03 : p.axu < x 0 + x 3 := by linarith
  have s13 : p.avu < x 1 + x 3 := by linarith
  have rr : p.r0 < p.q - p.r3 := by linarith
  have mvy : p.avy < p.h1 + (p.q - p.r3) := by linarith [H.g3d, H.h10]
  have myu : p.ayu < p.h2 + (p.q - p.r3) := by linarith [H.g3f, H.h20]
  have noX : ∀ z : Fin 4 → ℝ, Pay p z → XW p β z → z 2 < p.q - p.r3 := by
    intro z pz c
    have := XW_x0 c
    linarith [pz.2, pz.1 1, pz.1 3]
  have X : x 3 ≤ p.h2 ∧ (p.h1 < x 1 → x 0 + x 1 ≤ p.r3 - p.h2) := by
    rcases hx.2 with c | c | ⟨c, _⟩ | ⟨_, c⟩
    · exact ⟨c.1, fun h => absurd c.2.1 (not_le.2 h)⟩
    · have phi := cap H F hx.1 big
      have r : p.q - x 0 - x 2 ≤ p.r3 := by linarith [hx.1.1 0]
      have half : (p.q - x 0 - x 2 + φ (x 0 - x 2)) / 2 ≤ lu p x := by
        have := (lu_ge (p := p) x).2.2
        rw [phi]; simp only [Bool.false_eq_true, if_false]
        linarith [H.g5d]
      have eu : x 3 = lu p x := by
        rw [c.2.2]; exact max_eq_left ((min_le_left _ _).trans half)
      have elu : lu p x = max (p.axu - x 0) p.h2 := by
        unfold lu
        refine le_antisymm (max_le (max_le (le_max_left _ _) ?_) (le_max_right _ _))
          (max_le_max (le_max_left _ _) le_rfl)
        exact (show p.ayu - x 2 ≤ p.h2 by linarith).trans (le_max_right _ _)
      have : x 3 = p.h2 := by
        rw [eu, elu]
        apply max_eq_right
        by_contra h
        rw [eu, elu, max_eq_left (le_of_not_ge h)] at s03
        linarith
      exact ⟨this.le, fun _ => by linarith⟩
    · linarith [c.1]
    · rcases c with ⟨_, c⟩ | ⟨_, c⟩ | ⟨_, c⟩ | ⟨_, c⟩ | c | c
      · linarith [c.2.2.1]
      · linarith [c.2.2.1]
      · linarith [c.2.1]
      · linarith [c.2.1]
      · change WallY p x at c
        rcases c with ⟨a, b, _⟩ | ⟨a, b, _⟩ | ⟨a, b, c', d⟩
        · exact ⟨a.le, fun h => absurd b (not_le.2 h)⟩
        · exact ⟨b, fun h => absurd a.le (not_le.2 h)⟩
        · exact ⟨by linarith, fun _ => a.le⟩
      · linarith [noX x hx.1 c]
  have y3 : y 3 < p.h2 := lt_of_lt_of_le l3 X.1
  have Y : (y 1 = p.avu - y 3 ∧ p.h1 ≤ y 1 ∧ p.axu ≤ y 3 + y 0) ∨
      (y 1 = p.h1 ∧ p.r3 - p.h1 - p.h2 ≤ y 0) ∨
      (y 0 + y 1 = p.r3 - p.h2 ∧ p.h1 ≤ y 1) ∨
      (y 0 + y 1 = p.axv ∧ p.h1 ≤ y 1 ∧ E3 p ≤ 0) := by
    rcases hy.2 with c | c | ⟨c, _⟩ | ⟨_, c⟩
    · linarith [c.2.2.2.1]
    · linarith [(surf2_bounds hy.1 c).1, (lu_ge (p := p) y).2.2]
    · obtain ⟨c1, ⟨a, _⟩ | ⟨a, b, _⟩⟩ := c
      · linarith
      · exact Or.inl ⟨by linarith, a, b⟩
    · rcases c with ⟨_, c⟩ | ⟨n, c⟩ | ⟨_, c⟩ | ⟨_, c⟩ | c | c
      · linarith [c.2.1, c.2.2.1]
      · exact Or.inr (Or.inr (Or.inr ⟨c.2.2.1, by linarith [c.2.1, c.2.2.1],
          not_lt.1 fun h => n ⟨rfl, h⟩⟩))
      · linarith [c.2.1]
      · linarith [c.2.1]
      · change WallY p y at c
        rcases c with ⟨a, _⟩ | ⟨a, _, _, d⟩ | ⟨a, b, c', d⟩
        · linarith
        · exact Or.inr (Or.inl ⟨a, d⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨a, by linarith⟩))
      · linarith [noX y hy.1 c]
  have y1 : p.h1 ≤ y 1 := by
    rcases Y with c | c | c | c
    exacts [c.2.1, c.1.ge, c.2, c.2.1]
  have s := X.2 (lt_of_le_of_lt y1 l1)
  rcases Y with ⟨a, b, c⟩ | ⟨a, b⟩ | ⟨a, _⟩ | ⟨a, _, E⟩
  · linarith [g2a]
  · linarith
  · linarith
  · unfold E3 at E; linarith

/-- No domination through `{X, v, u}`. -/
lemma noY (H : G0 p D0 wd) (I : Int4 p α β) (F : Phi p D0 wd φ α β) {x y : Fin 4 → ℝ} (hx : x ∈ V p φ α β)
    (hy : y ∈ V p φ α β) (big : p.q - p.r3 ≤ x 2) (l0 : y 0 < x 0) (l1 : y 1 < x 1)
    (l3 : y 3 < x 3) : False := by
  cases α
  · have g : p.r3 ≤ p.axu - p.avu + 2 * p.h1 + p.h2 := by
      have := I.ia rfl; unfold E4 at this; linarith
    exact noY0 H g F hx hy big l0 l1 l3
  · have g : (suv p).r3 ≤ (suv p).axu - (suv p).avu + 2 * (suv p).h1 + (suv p).h2 := by
      have := I.ib rfl; unfold E3 at this
      show p.r3 ≤ p.axv - p.avu + 2 * p.h2 + p.h1
      linarith
    exact noY0 H.uv g F.uv (V_uv hx) (V_uv hy) (show p.q - p.r3 ≤ x 2 from big) l0 l3 l1

/-- No domination by a point of `W**` of a point of the `u`-bent wall `B'`. -/
lemma noUB (H : G0 p D0 wd) (g1a : p.avu + E1 p ≤ p.h1 + p.h2) {x y : Fin 4 → ℝ} (hx : x ∈ V p φ α true) (py : Pay p y)
    (pys : Pairs p y) (b1 : y 2 + y 3 = p.r0 - p.h1)
    (b2 : p.r0 - p.h1 - p.h2 - (y 0 - (p.q - p.r0)) ≤ y 2) (b3 : y 2 ≤ p.r0 - p.h1 - p.h2)
    (b4 : p.q - p.r0 ≤ y 0) (y3 : p.h2 < y 3) (h3 : p.h2 ≤ x 3) (l0 : y 0 < x 0)
    (l1 : y 1 < x 1) (l2 : y 2 < x 2) : False := by
  obtain ⟨x01, x02, x03, x12, x13, x23⟩ := pairs_of H hx
  obtain ⟨y01, y02, y03, y12, y13, y23⟩ := pys
  have tx := hx.1.2
  have ty := py.2
  have om0 := H.wd0
  obtain ⟨q0, f0, f3⟩ := H.facts
  have tau : 0 < p.r0 - p.h1 - p.h2 - y 2 := by linarith
  have x0 : p.q - p.r0 < x 0 := lt_of_le_of_lt b4 l0
  have rr : p.r3 < p.q - p.r0 := by linarith
  have mxu : p.axu < p.h2 + (p.q - p.r0) := by linarith [H.g3c, H.h20]
  have mxv : p.axv < p.h1 + (p.q - p.r0) := by linarith [H.g3a, H.h10]
  have G1 : p.avu + (p.r0 - p.avy - p.h2) ≤ p.h1 + p.h2 := g1a
  have key : p.h1 ≤ x 1 → False := fun h => by linarith
  rcases hx.2 with d | d | ⟨d, _⟩ | ⟨_, d⟩
  · linarith [d.2.2.1]
  · exact key ((lv_ge (p := p) x).2.2.trans (surf2_bounds hx.1 d).2)
  · obtain ⟨d1, ⟨a, _⟩ | ⟨a, _⟩⟩ := d
    · linarith
    · exact key a
  · rcases d with ⟨_, d⟩ | ⟨_, d⟩ | ⟨_, d⟩ | ⟨n, d⟩ | d | d
    · linarith [d.2.1]
    · linarith [d.2.1]
    · exact key (by linarith [d.2.1, d.2.2.1])
    · have E : E2 p ≤ 0 := not_lt.1 fun h => n ⟨rfl, h⟩
      unfold E2 at E
      linarith [d.2.2.1]
    · have := YW_x2 d
      linarith [hx.1.1 1, hx.1.1 3]
    · change WallX p x at d
      rcases d with ⟨a, _⟩ | ⟨a, _, b, c'⟩ | ⟨a, b, c', e⟩
      · exact key a.ge
      · linarith
      · linarith

/-- No domination through `{X, v, Y}`. -/
lemma noU (H : G0 p D0 wd) (I : Int4 p α β) (F : Phi p D0 wd φ α β) {x y : Fin 4 → ℝ} (hx : x ∈ V p φ α β)
    (hy : y ∈ V p φ α β) (h3 : p.h2 ≤ x 3) (l0 : y 0 < x 0) (l1 : y 1 < x 1) (l2 : y 2 < x 2) :
    False := by
  obtain ⟨x01, x02, x03, x12, x13, x23⟩ := pairs_of H hx
  have pys := pairs_of H hy
  obtain ⟨y01, y02, y03, y12, y13, y23⟩ := pys
  have tx := hx.1.2
  have ty := hy.1.2
  have y3 : p.h2 < y 3 := by linarith
  have s03 : p.axu < y 0 + y 3 := by linarith
  have s13 : p.avu < y 1 + y 3 := by linarith
  have s23 : p.ayu < y 2 + y 3 := by linarith
  have e0 : (y ∘ τ) 0 = y 0 := rfl
  have e1 : (y ∘ τ) 1 = y 3 := rfl
  have e2 : (y ∘ τ) 2 = y 2 := rfl
  have e3 : (y ∘ τ) 3 = y 1 := rfl
  -- `y` is on the surface or on a `u`-bent wall
  have Y : Surf2 p φ y ∨ (β = true ∧ y 2 + y 3 = p.r0 - p.h1 ∧
        p.r0 - p.h1 - p.h2 - (y 0 - (p.q - p.r0)) ≤ y 2 ∧ y 2 ≤ p.r0 - p.h1 - p.h2 ∧
        p.q - p.r0 ≤ y 0) ∨ (α = true ∧ y 0 + y 3 = p.r3 - p.h1 ∧
        p.r3 - p.h2 - p.h1 - (y 2 - (p.q - p.r3)) ≤ y 0 ∧ y 0 ≤ p.r3 - p.h2 - p.h1 ∧
        p.q - p.r3 ≤ y 2) := by
    rcases hy.2 with c | c | ⟨c, _⟩ | ⟨_, c⟩
    · linarith [c.1]
    · exact Or.inl c
    · linarith [c.1]
    · rcases c with ⟨_, c⟩ | ⟨_, c⟩ | ⟨_, c⟩ | ⟨_, c⟩ | c | c
      · linarith [c.2.2.1]
      · linarith [c.2.2.2.2.2]
      · linarith [c.2.2.2.2.2]
      · linarith [c.2.2.1]
      · unfold YW at c
        cases α
        · change WallY p y at c
          rcases c with ⟨a, _⟩ | ⟨_, a, _⟩ | ⟨a, b, c', d⟩ <;> linarith
        · change WallY (suv p) (y ∘ τ) at c
          unfold WallY suv at c
          simp only [e0, e1, e2, e3] at c
          rcases c with ⟨a, b, _⟩ | ⟨a, b, _⟩ | c
          · linarith
          · linarith
          · exact Or.inr (Or.inr ⟨rfl, c⟩)
      · unfold XW at c
        cases β
        · change WallX (suv p) (y ∘ τ) at c
          unfold WallX suv at c
          simp only [e0, e1, e2, e3] at c
          rcases c with ⟨a, _⟩ | ⟨_, a, _⟩ | ⟨a, b, c', d⟩ <;> linarith
        · change WallX p y at c
          rcases c with ⟨_, a, _⟩ | ⟨a, _⟩ | c
          · linarith
          · linarith
          · exact Or.inr (Or.inl ⟨rfl, c⟩)
  rcases Y with c | ⟨rfl, b1, b2, b3, b4⟩ | ⟨rfl, b1, b2, b3, b4⟩
  · have by' := surf2_bounds hy.1 c
    have v := lv_ge (p := p) y
    have key : x 1 ≤ p.h1 → False := fun h => by linarith [v.2.2, by'.2]
    rcases hx.2 with d | d | ⟨d, _⟩ | ⟨_, d⟩
    · exact key d.2.1
    · linarith [surf_mono F hx.1 hy.1 d c l0.le l2.le]
    · exact key (by linarith [d.1, H.g1])
    · rcases d with ⟨_, d⟩ | ⟨_, d⟩ | ⟨_, d⟩ | ⟨_, d⟩ | d | d
      · exact key d.2.2.2.2.2
      · linarith [d.2.2.1, v.1, by'.2]
      · linarith [d.2.2.1, v.2.1, by'.2]
      · exact key d.2.2.2.2.2
      · exact key (wall_v (α := α) (β := β) hx.1 (Or.inl d) h3)
      · exact key (wall_v (α := α) (β := β) hx.1 (Or.inr d) h3)
  · exact noUB H (I.ic rfl) hx hy.1 (pairs_of H hy) b1 b2 b3 b4 y3 h3 l0 l1 l2
  · have q : Pairs (sxy p) (y ∘ ρ) := by
      obtain ⟨q1, q2, q3, q4, q5, q6⟩ := pairs_of H hy
      exact ⟨show p.avy ≤ y 2 + y 1 by linarith, show p.axy ≤ y 2 + y 0 by linarith,
        show p.ayu ≤ y 2 + y 3 by linarith, show p.axv ≤ y 1 + y 0 by linarith,
        show p.avu ≤ y 1 + y 3 by linarith, show p.axu ≤ y 0 + y 3 by linarith⟩
    exact noUB H.xy (I.xy.ic rfl) (V_xy hx) (V_xy hy).1 q (show y 0 + y 3 = p.r3 - p.h1 from b1)
      (show p.r3 - p.h1 - p.h2 - (y 2 - (p.q - p.r3)) ≤ y 0 by linarith)
      (show y 0 ≤ p.r3 - p.h1 - p.h2 by linarith) (show p.q - p.r3 ≤ y 2 from b4) y3 h3 l2 l1 l0

/-- **Theorem I'.** -/
theorem internal0 {w : Finset (Fin 4) → ℝ} (W : Game p w) (H : G0 p D0 wd) (I : Int4 p α β) (F : Phi p D0 wd φ α β)
    {x y : Fin 4 → ℝ} (hx : x ∈ V p φ α β) (hy : y ∈ V p φ α β) : ¬ Dominates w x y := by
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
  · rw [e, sum_singleton, W.single] at le
    have := m (a := i) (by rw [e]; simp)
    linarith [hy.1.1 i]
  · obtain ⟨s, a, b⟩ := two 0 1 (by decide) e
    rw [W.xv] at s; linarith
  · obtain ⟨s, a, b⟩ := two 0 2 (by decide) e
    rw [W.xy] at s; linarith
  · obtain ⟨s, a, b⟩ := two 0 3 (by decide) e
    rw [W.xu] at s; linarith
  · obtain ⟨s, a, b⟩ := two 1 2 (by decide) e
    rw [W.vy] at s; linarith
  · obtain ⟨s, a, b⟩ := two 1 3 (by decide) e
    rw [W.vu] at s; linarith
  · obtain ⟨s, a, b⟩ := two 2 3 (by decide) e
    rw [W.yu] at s; linarith
  · obtain ⟨s, a, b, c⟩ := three 0 1 2 (by decide) (by decide) (by decide) e
    rw [W.tu] at s
    exact noU H I F hx hy (by linarith) a b c
  · obtain ⟨s, a, b, c⟩ := three 0 2 3 (by decide) (by decide) (by decide) e
    rw [W.tv] at s
    exact noU H.uv I.uv F.uv (V_uv hx) (V_uv hy) (show p.h1 ≤ x 1 by linarith) a c b
  · obtain ⟨s, a, b, c⟩ := three 1 2 3 (by decide) (by decide) (by decide) e
    rw [W.tx] at s
    exact noY H.xy I.xy F.xy (V_xy hx) (V_xy hy) (show p.q - p.r0 ≤ x 0 by linarith) b a c
  · obtain ⟨s, a, b, c⟩ := three 0 1 3 (by decide) (by decide) (by decide) e
    rw [W.ty] at s
    exact noY H I F hx hy (by linarith) a b c
  · rw [e, W.all, Fin.sum_univ_four] at le
    have l0 := m (a := 0) (by rw [e]; simp)
    have l1 := m (a := 1) (by rw [e]; simp)
    have l2 := m (a := 2) (by rw [e]; simp)
    have l3 := m (a := 3) (by rw [e]; simp)
    linarith

/-! ## Theorem II (external) -/

/-- `z` is dominated by a point of `W**`. -/
def Dm (p : P) (φ : ℝ → ℝ) (α β : Bool) (w : Finset (Fin 4) → ℝ) (z : Fin 4 → ℝ) : Prop :=
  ∃ y ∈ V p φ α β, Dominates w y z

variable {w : Finset (Fin 4) → ℝ}

lemma by2 {y z : Fin 4 → ℝ} (hy : y ∈ V p φ α β) (i j : Fin 4) (ij : i ≠ j) (a : z i < y i)
    (b : z j < y j) (le : y i + y j ≤ w {i, j}) : Dm p φ α β w z := by
  refine ⟨y, hy, {i, j}, insert_nonempty _ _, by rw [sum_pair ij]; exact le, fun k hk => ?_⟩
  rcases mem_insert.1 hk with h | h
  · rw [h]; exact a
  · rw [mem_singleton.1 h]; exact b

lemma by3 {y z : Fin 4 → ℝ} (hy : y ∈ V p φ α β) (i j k : Fin 4) (ij : i ≠ j) (ik : i ≠ k)
    (jk : j ≠ k) (a : z i < y i) (b : z j < y j) (c : z k < y k)
    (le : y i + y j + y k ≤ w {i, j, k}) : Dm p φ α β w z := by
  refine ⟨y, hy, {i, j, k}, insert_nonempty _ _,
    by rw [sum_insert (by simp [ij, ik]), sum_pair jk, ← add_assoc]; exact le, fun l hl => ?_⟩
  rcases mem_insert.1 hl with h | h
  · rw [h]; exact a
  rcases mem_insert.1 h with h | h
  · rw [h]; exact b
  · rw [mem_singleton.1 h]; exact c

/-- Transport along `u ↔ v`. -/
lemma Dm_uv (W : Game p w) {z : Fin 4 → ℝ}
    (h : ∀ w' : Finset (Fin 4) → ℝ, Game (suv p) w' →
      Dm (suv p) (fun t => -φ t) (!α) (!β) w' (z ∘ τ) ∨
        (z ∘ τ) ∈ V (suv p) (fun t => -φ t) (!α) (!β)) :
    Dm p φ α β w z ∨ z ∈ V p φ α β := by
  set w' : Finset (Fin 4) → ℝ := fun S => w (S.image τ) with hw'
  have W' : Game (suv p) w' := by
    have im : ∀ S T : Finset (Fin 4), S.image τ = T → w' S = w T := fun S T e => by
      simp only [hw', e]
    constructor
    case single =>
      intro i
      rw [im {i} {τ i} (image_singleton _ _)]; exact W.single _
    case all => rw [im univ univ (by decide)]; exact W.all
    case xv => rw [im {0, 1} {0, 3} (by decide)]; exact W.xu
    case xy => rw [im {0, 2} {0, 2} (by decide)]; exact W.xy
    case xu => rw [im {0, 3} {0, 1} (by decide)]; exact W.xv
    case vy => rw [im {1, 2} {2, 3} (by decide)]; exact W.yu
    case vu => rw [im {1, 3} {1, 3} (by decide)]; exact W.vu
    case yu => rw [im {2, 3} {1, 2} (by decide)]; exact W.vy
    case tu => rw [im {0, 1, 2} {0, 2, 3} (by decide)]; exact W.tv
    case tv => rw [im {0, 2, 3} {0, 1, 2} (by decide)]; exact W.tu
    case tx => rw [im {1, 2, 3} {1, 2, 3} (by decide)]; exact W.tx
    case ty => rw [im {0, 1, 3} {0, 1, 3} (by decide)]; exact W.ty
  have back : ∀ y : Fin 4 → ℝ, y ∈ V (suv p) (fun t => -φ t) (!α) (!β) → (y ∘ τ) ∈ V p φ α β := by
    intro y hy
    have := V_uv hy
    simp only [neg_neg, Bool.not_not] at this
    exact this
  rcases h w' W' with ⟨y, hy, S, ne, le, lt⟩ | m
  · refine Or.inl ⟨y ∘ τ, back y hy, S.image τ, ne.image _, ?_, fun i hi => ?_⟩
    · have inj : Set.InjOn τ S := fun a _ b _ e => by
        have i : Function.Injective τ := by decide
        exact i e
      have tt : ∀ i, τ (τ i) = i := by decide
      rw [sum_image inj]
      simp only [Function.comp, tt]
      exact le
    · obtain ⟨j, hj, rfl⟩ := mem_image.1 hi
      have tt : ∀ i, τ (τ i) = i := by decide
      have := lt j hj
      show z (τ j) < y (τ (τ j))
      rw [tt]; exact this
  · have := back _ m
    rw [ττ] at this
    exact Or.inr this

/-- Transport along `X ↔ Y`. -/
lemma Dm_xy (W : Game p w) {z : Fin 4 → ℝ}
    (h : ∀ w' : Finset (Fin 4) → ℝ, Game (sxy p) w' →
      Dm (sxy p) (fun t => φ (-t)) β α w' (z ∘ ρ) ∨
        (z ∘ ρ) ∈ V (sxy p) (fun t => φ (-t)) β α) :
    Dm p φ α β w z ∨ z ∈ V p φ α β := by
  set w' : Finset (Fin 4) → ℝ := fun S => w (S.image ρ) with hw'
  have W' : Game (sxy p) w' := by
    have im : ∀ S T : Finset (Fin 4), S.image ρ = T → w' S = w T := fun S T e => by
      simp only [hw', e]
    constructor
    case single =>
      intro i
      rw [im {i} {ρ i} (image_singleton _ _)]; exact W.single _
    case all => rw [im univ univ (by decide)]; exact W.all
    case xv => rw [im {0, 1} {1, 2} (by decide)]; exact W.vy
    case xy => rw [im {0, 2} {0, 2} (by decide)]; exact W.xy
    case xu => rw [im {0, 3} {2, 3} (by decide)]; exact W.yu
    case vy => rw [im {1, 2} {0, 1} (by decide)]; exact W.xv
    case vu => rw [im {1, 3} {1, 3} (by decide)]; exact W.vu
    case yu => rw [im {2, 3} {0, 3} (by decide)]; exact W.xu
    case tu => rw [im {0, 1, 2} {0, 1, 2} (by decide)]; exact W.tu
    case tv => rw [im {0, 2, 3} {0, 2, 3} (by decide)]; exact W.tv
    case tx => rw [im {1, 2, 3} {0, 1, 3} (by decide)]; exact W.ty
    case ty => rw [im {0, 1, 3} {1, 2, 3} (by decide)]; exact W.tx
  have back : ∀ y : Fin 4 → ℝ, y ∈ V (sxy p) (fun t => φ (-t)) β α → (y ∘ ρ) ∈ V p φ α β := by
    intro y hy
    have := V_xy hy
    simp only [neg_neg] at this
    exact this
  rcases h w' W' with ⟨y, hy, S, ne, le, lt⟩ | m
  · refine Or.inl ⟨y ∘ ρ, back y hy, S.image ρ, ne.image _, ?_, fun i hi => ?_⟩
    · have inj : Set.InjOn ρ S := fun a _ b _ e => by
        have i : Function.Injective ρ := by decide
        exact i e
      have tt : ∀ i, ρ (ρ i) = i := by decide
      rw [sum_image inj]
      simp only [Function.comp, tt]
      exact le
    · obtain ⟨j, hj, rfl⟩ := mem_image.1 hi
      have tt : ∀ i, ρ (ρ i) = i := by decide
      have := lt j hj
      show z (ρ j) < y (ρ (ρ j))
      rw [tt]; exact this
  · have := back _ m
    rw [ρρ] at this
    exact Or.inr this

/-! ### Points of the set -/

lemma mk_pay (a b c d : ℝ) (a0 : 0 ≤ a) (b0 : 0 ≤ b) (c0 : 0 ≤ c) (d0 : 0 ≤ d)
    (s : a + b + c + d = p.q) : Pay p ![a, b, c, d] := by
  refine ⟨fun i => ?_, s⟩
  fin_cases i
  exacts [a0, b0, c0, d0]

lemma mk_pairs (a b c d : ℝ) (h1 : p.axv ≤ a + b) (h2 : p.axy ≤ a + c) (h3 : p.axu ≤ a + d)
    (h4 : p.avy ≤ b + c) (h5 : p.avu ≤ b + d) (h6 : p.ayu ≤ c + d) : Pairs p ![a, b, c, d] :=
  ⟨h1, h2, h3, h4, h5, h6⟩

/-- A surface point where `v` and `u` are both at their floors. -/
lemma surfFloor (H : G0 p D0 wd) (X Y u v : ℝ) (X0 : 0 ≤ X) (Y0 : 0 ≤ Y) (xy : p.axy ≤ X + Y)
    (eu : u = max (max (p.axu - X) (p.ayu - Y)) p.h2)
    (ev : v = max (max (p.axv - X) (p.avy - Y)) p.h1) (s : X + v + Y + u = p.q) :
    ![X, v, Y, u] ∈ V p φ α β := by
  have u0 : 0 ≤ u := eu ▸ H.h20.trans (le_max_right _ _)
  have v0 : 0 ≤ v := ev ▸ H.h10.trans (le_max_right _ _)
  have l : lu p ![X, v, Y, u] = u := eu.symm
  have m : lv p ![X, v, Y, u] = v := ev.symm
  have R : p.q - (![X, v, Y, u] : Fin 4 → ℝ) 0 - (![X, v, Y, u] : Fin 4 → ℝ) 2 = v + u := by
    show p.q - X - Y = v + u; linarith
  refine ⟨mk_pay _ _ _ _ X0 v0 Y0 u0 s, Or.inr (Or.inl ⟨xy, ?_, ?_⟩)⟩
  · rw [l, m, R, add_comm]
  · rw [l, m, R]
    show u = _
    rw [show v + u - v = u by ring]
    exact (max_eq_left (min_le_right _ _)).symm

/-- A surface point over the `Y`-cap with `u = h2` (orientation `alpha = -1`). -/
lemma surfCap (H : G0 p D0 wd) (F : Phi p D0 wd φ false β) (X v Y : ℝ) (X0 : 0 ≤ X)
    (cap' : p.q - p.r3 ≤ Y) (hv : p.h1 ≤ v) (xu : p.axu ≤ X + p.h2) (xv : p.axv ≤ X + p.h1)
    (s : X + v + Y + p.h2 = p.q) : ![X, v, Y, p.h2] ∈ V p φ false β := by
  obtain ⟨q0, f0, f3⟩ := H.facts
  have om0 := H.wd0
  have Y0 : 0 ≤ Y := by linarith
  have v0 : 0 ≤ v := H.h10.trans hv
  have pay := mk_pay (p := p) X v Y p.h2 X0 v0 Y0 H.h20 s
  have l : lu p ![X, v, Y, p.h2] = p.h2 := by
    show max (max (p.axu - X) (p.ayu - Y)) p.h2 = p.h2
    exact max_eq_right (max_le (by linarith) (by linarith [H.g3f, H.h20]))
  have m : lv p ![X, v, Y, p.h2] = p.h1 := by
    show max (max (p.axv - X) (p.avy - Y)) p.h1 = p.h1
    exact max_eq_right (max_le (by linarith) (by linarith [H.g3d, H.h10]))
  have R : p.q - (![X, v, Y, p.h2] : Fin 4 → ℝ) 0 - (![X, v, Y, p.h2] : Fin 4 → ℝ) 2 =
      v + p.h2 := by
    show p.q - X - Y = v + p.h2; linarith
  have phi := cap H F pay (show p.q - p.r3 ≤ Y from cap')
  refine ⟨pay, Or.inr (Or.inl ⟨?_, ?_, ?_⟩)⟩
  · show p.axy ≤ X + Y
    linarith [H.g3b]
  · rw [l, m, R]; linarith
  · rw [l, m, R, phi]
    show p.h2 = _
    simp only [Bool.false_eq_true, if_false]
    refine (max_eq_left ((min_le_left _ _).trans ?_)).symm
    linarith [H.g5d]

/-- A surface point over any `(X, Y)` with room. -/
lemma surfAt (H : G0 p D0 wd) (X Y L M : ℝ) (X0 : 0 ≤ X) (Y0 : 0 ≤ Y) (xy : p.axy ≤ X + Y)
    (hL : L = max (max (p.axu - X) (p.ayu - Y)) p.h2)
    (hM : M = max (max (p.axv - X) (p.avy - Y)) p.h1) (room : L + M ≤ p.q - X - Y) :
    ∃ u, u = max L (min ((p.q - X - Y + φ (X - Y)) / 2) (p.q - X - Y - M)) ∧ L ≤ u ∧
      u ≤ p.q - X - Y - M ∧ ![X, p.q - X - Y - u, Y, u] ∈ V p φ α β := by
  set u := max L (min ((p.q - X - Y + φ (X - Y)) / 2) (p.q - X - Y - M)) with hu
  have a : L ≤ u := le_max_left _ _
  have b : u ≤ p.q - X - Y - M := max_le (by linarith) (min_le_right _ _)
  have L0 : 0 ≤ L := hL ▸ H.h20.trans (le_max_right _ _)
  have M0 : 0 ≤ M := hM ▸ H.h10.trans (le_max_right _ _)
  have l : lu p ![X, p.q - X - Y - u, Y, u] = L := hL.symm
  have m : lv p ![X, p.q - X - Y - u, Y, u] = M := hM.symm
  have R : p.q - (![X, p.q - X - Y - u, Y, u] : Fin 4 → ℝ) 0 -
      (![X, p.q - X - Y - u, Y, u] : Fin 4 → ℝ) 2 = p.q - X - Y := rfl
  refine ⟨u, rfl, a, b, mk_pay _ _ _ _ X0 (by linarith) Y0 (by linarith) (by ring),
    Or.inr (Or.inl ⟨xy, ?_, ?_⟩)⟩
  · rw [l, m, R]; exact room
  · rw [l, m, R]; exact hu

lemma mem_core {a b c d : ℝ} (pay : Pay p ![a, b, c, d]) (hd : d ≤ p.h2) (hb : b ≤ p.h1)
    (ha : a ≤ p.q - p.r0) (hc : c ≤ p.q - p.r3) (pr : Pairs p ![a, b, c, d]) :
    ![a, b, c, d] ∈ V p φ α β := ⟨pay, Or.inl ⟨hd, hb, ha, hc, pr⟩⟩

lemma mem_stripU {a b c d : ℝ} (pay : Pay p ![a, b, c, d]) (s : b + d = p.avu) (hd : p.h2 ≤ d)
    (ab : p.axv ≤ b + a) (bc : p.avy ≤ b + c) (pr : Pairs p ![a, b, c, d]) :
    ![a, b, c, d] ∈ V p φ α β :=
  ⟨pay, Or.inr (Or.inr (Or.inl ⟨⟨s, Or.inl ⟨hd, ab, bc⟩⟩, pr⟩))⟩

lemma mem_stripV {a b c d : ℝ} (pay : Pay p ![a, b, c, d]) (s : b + d = p.avu) (hb : p.h1 ≤ b)
    (ad : p.axu ≤ d + a) (cd : p.ayu ≤ d + c) (pr : Pairs p ![a, b, c, d]) :
    ![a, b, c, d] ∈ V p φ α β :=
  ⟨pay, Or.inr (Or.inr (Or.inl ⟨⟨s, Or.inr ⟨hb, ad, cd⟩⟩, pr⟩))⟩

lemma mem_extra {y : Fin 4 → ℝ} (pay : Pay p y) (pr : Pairs p y) (e : Extra2 p α β y) :
    y ∈ V p φ α β := ⟨pay, Or.inr (Or.inr (Or.inr ⟨pr, e⟩))⟩

lemma mem_YW {y : Fin 4 → ℝ} (pay : Pay p y) (pr : Pairs p y) (w : WallY p y) :
    y ∈ V p φ false β :=
  mem_extra pay pr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl w)))))

/-- `z` lies in `W**` or is dominated by it. -/
def Cl (p : P) (φ : ℝ → ℝ) (α β : Bool) (w : Finset (Fin 4) → ℝ) (z : Fin 4 → ℝ) : Prop :=
  Dm p φ α β w z ∨ z ∈ V p φ α β

/-! ### 11.1, violated pairs -/

lemma pXY (W : Game p w) (H : G0 p D0 wd) {z : Fin 4 → ℝ} (z0 : ∀ i, 0 ≤ z i)
    (viol : z 0 + z 2 < p.axy) : Dm p φ α β w z := by
  obtain ⟨q0, f0, f3⟩ := H.facts
  have n0 := z0 0
  have n2 := z0 2
  set δ := (p.axy - z 0 - z 2) / 2 with hδ
  have δ0 : 0 < δ := by rw [hδ]; linarith
  set X := z 0 + δ with hX
  set Y := z 2 + δ with hY
  have XY : X + Y = p.axy := by rw [hX, hY, hδ]; ring
  set L := max (max (p.axu - X) (p.ayu - Y)) p.h2 with hL
  set M := max (max (p.axv - X) (p.avy - Y)) p.h1 with hM
  have Lq : L ≤ p.q / 4 :=
    max_le (max_le (by linarith [H.g3c]) (by linarith [H.g3f])) H.g3h
  have Mq : M ≤ p.q / 4 :=
    max_le (max_le (by linarith [H.g3a]) (by linarith [H.g3d])) H.g3g
  obtain ⟨u, _, _, _, mem⟩ := surfAt (φ := φ) (α := α) (β := β) H X Y L M (by linarith)
    (by linarith) XY.ge hL hM (by linarith [H.g3b])
  exact by2 mem 0 2 (by decide) (show z 0 < X by linarith) (show z 2 < Y by linarith)
    (by rw [W.xy]; exact XY.le)

lemma pvu (W : Game p w) (H : G0 p D0 wd) {z : Fin 4 → ℝ} (z0 : ∀ i, 0 ≤ z i)
    (viol : z 1 + z 3 < p.avu) : Dm p φ α β w z := by
  obtain ⟨q0, f0, f3⟩ := H.facts
  have om0 := H.wd0
  have n1 := z0 1
  have n3 := z0 3
  set δ := (p.avu - z 1 - z 3) / 2 with hδ
  have δ0 : 0 < δ := by rw [hδ]; linarith
  set v := z 1 + δ with hv
  set u := z 3 + δ with hu
  have vu : v + u = p.avu := by rw [hv, hu, hδ]; ring
  set T := (p.q - p.avu) / 2 with hT
  have av := H.g3e
  have big : p.q / 4 ≤ T := by rw [hT]; linarith
  have a1 := H.g3a
  have a2 := H.g3b
  have a3 := H.g3c
  have a4 := H.g3d
  have a6 := H.g3f
  have v0 : 0 ≤ v := by linarith
  have u0 : 0 ≤ u := by linarith
  have pay : Pay p ![T, v, T, u] := mk_pay _ _ _ _ (by linarith) v0 (by linarith) u0
    (by rw [hT]; linarith)
  have pr : Pairs p ![T, v, T, u] := mk_pairs _ _ _ _ (by linarith)
    (by rw [hT]; linarith) (by linarith) (by linarith) vu.ge (by linarith)
  have mem : ![T, v, T, u] ∈ V p φ α β := by
    by_cases c : p.h2 ≤ u
    · exact mem_stripU pay vu c (by linarith) (by linarith) pr
    by_cases c' : p.h1 ≤ v
    · exact mem_stripV pay vu c' (by linarith) (by linarith) pr
    have : T ≤ p.q - p.r0 ∧ T ≤ p.q - p.r3 := by
      have : 0 ≤ p.avu := by linarith
      rw [hT]; constructor <;> linarith
    exact mem_core pay (not_le.1 c).le (not_le.1 c').le this.1 this.2 pr
  exact by2 mem 1 3 (by decide) (show z 1 < v by linarith) (show z 3 < u by linarith)
    (by rw [W.vu]; exact vu.le)

/-- The pair `{X, v}`, orientation `alpha = -1`. -/
lemma pXv0 (W : Game p w) (H : G0 p D0 wd) {z : Fin 4 → ℝ} (z0 : ∀ i, 0 ≤ z i)
    (viol : z 0 + z 1 < p.axv) : Dm p φ false β w z := by
  obtain ⟨q0, f0, f3⟩ := H.facts
  have om0 := H.wd0
  have n0 := z0 0
  have n1 := z0 1
  have a1 := H.g3a
  have a2 := H.g3b
  have a3 := H.g3c
  have a4 := H.g3d
  have a5 := H.g3e
  have a6 := H.g3f
  have k1 := H.g3g
  have k2 := H.g3h
  have h10 := H.h10
  have h20 := H.h20
  have fin : ∀ t y2 y3 : ℝ, z 0 < t → t < p.axv - z 1 → ![t, p.axv - t, y2, y3] ∈ V p φ false β →
      Dm p φ false β w z := by
    intro t y2 y3 t0 t1 mem
    exact by2 mem 0 1 (by decide) (show z 0 < t from t0) (show z 1 < p.axv - t by linarith)
      (by rw [W.xv]; show t + (p.axv - t) ≤ _; linarith)
  by_cases ca : z 0 < p.axv - p.h1
  · obtain ⟨t, t0, t2⟩ : ∃ t, z 0 < t ∧ t < min (p.axv - z 1) (p.axv - p.h1) :=
      exists_between (lt_min (by linarith) ca)
    have t1 := lt_of_lt_of_le t2 (min_le_left _ _)
    have t3 := lt_of_lt_of_le t2 (min_le_right _ _)
    set u := max (p.axu - t) p.h2 with hu
    have uq : u ≤ p.q / 4 := max_le (by linarith) k2
    have u0 : 0 ≤ u := h20.trans (le_max_right _ _)
    set Y := p.q - p.axv - u with hY
    have Yb : p.q / 2 ≤ Y := by rw [hY]; linarith
    refine fin t Y u t0 t1 (surfFloor H t Y u (p.axv - t) (by linarith) (by linarith)
      (by linarith) ?_ ?_ (by rw [hY]; ring))
    · have : max (p.axu - t) (p.ayu - Y) ≤ u :=
        max_le (le_max_left _ _) (by linarith)
      exact le_antisymm (max_le_max (le_max_left _ _) le_rfl) (max_le this (le_max_right _ _))
    · rw [max_eq_left (by linarith : p.avy - Y ≤ p.axv - t),
        max_eq_left (by linarith : p.h1 ≤ p.axv - t)]
  rw [not_lt] at ca
  by_cases cb : z 0 < p.axu - p.h2
  · obtain ⟨t, t0, t2⟩ : ∃ t, z 0 < t ∧ t < min (p.axv - z 1) (p.axu - p.h2) :=
      exists_between (lt_min (by linarith) cb)
    have t1 := lt_of_lt_of_le t2 (min_le_left _ _)
    have t3 := lt_of_lt_of_le t2 (min_le_right _ _)
    by_cases cv : p.avu - p.axv + t ≤ p.axu - t
    · set u := p.axu - t with hu
      set v := p.axv - t with hv
      set Y := p.q - p.axv - u with hY
      have Yb : p.q / 2 ≤ Y := by rw [hY, hu]; linarith
      have pay : Pay p ![t, v, Y, u] := mk_pay _ _ _ _ (by linarith) (by linarith) (by linarith)
        (by linarith) (by rw [hY, hv]; ring)
      have pr : Pairs p ![t, v, Y, u] := mk_pairs _ _ _ _ (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith)
      refine fin t Y u t0 t1 (mem_extra pay pr (Or.inl ⟨by simp, ?_⟩))
      refine ⟨show p.axv - p.h1 ≤ t by linarith, show t ≤ p.axu - p.h2 by linarith,
        show t + u = p.axu by linarith, show p.avu - u ≤ v by linarith,
        show p.axv - t ≤ v by linarith, show v ≤ p.h1 by linarith⟩
    · rw [not_le] at cv
      set u := p.avu - p.axv + t with hu
      set v := p.axv - t with hv
      set Y := p.q - p.avu - t with hY
      have Yb : p.q / 2 ≤ Y := by rw [hY]; linarith
      have pay : Pay p ![t, v, Y, u] := mk_pay _ _ _ _ (by linarith) (by linarith) (by linarith)
        (by linarith) (by rw [hY, hv, hu]; ring)
      have pr : Pairs p ![t, v, Y, u] := mk_pairs _ _ _ _ (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith)
      exact fin t Y u t0 t1 (mem_stripU pay (by linarith) (by linarith) (by linarith)
        (by linarith) pr)
  rw [not_lt] at cb
  obtain ⟨t, t0, t1⟩ : ∃ t, z 0 < t ∧ t < p.axv - z 1 := exists_between (by linarith)
  set v := p.axv - t with hv
  have v0 : 0 ≤ v := by linarith
  by_cases cv : p.avu ≤ v + p.h2
  · set Y := p.q - p.axv - p.h2 with hY
    have Yb : p.q / 2 ≤ Y := by rw [hY]; linarith
    have pay : Pay p ![t, v, Y, p.h2] := mk_pay _ _ _ _ (by linarith) v0 (by linarith) h20
      (by rw [hY, hv]; ring)
    have pr : Pairs p ![t, v, Y, p.h2] := mk_pairs _ _ _ _ (by linarith) (by linarith)
      (by linarith) (by linarith) cv (by linarith)
    refine fin t Y p.h2 t0 t1 ?_
    by_cases e : p.r3 ≤ p.axv + p.h2
    · exact mem_core pay le_rfl (by linarith) (by linarith) (by linarith) pr
    · rw [not_le] at e
      exact mem_YW pay pr (Or.inl ⟨rfl, show v ≤ p.h1 by linarith,
        show p.q - p.r3 ≤ Y by linarith⟩)
  · rw [not_le] at cv
    set u := p.avu - v with hu
    set Y := p.q - p.avu - t with hY
    have Yb : p.q / 2 ≤ Y := by rw [hY]; linarith
    have pay : Pay p ![t, v, Y, u] := mk_pay _ _ _ _ (by linarith) v0 (by linarith)
      (by linarith) (by rw [hY, hu]; ring)
    have pr : Pairs p ![t, v, Y, u] := mk_pairs _ _ _ _ (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
    exact fin t Y u t0 t1 (mem_stripU pay (by linarith) (by linarith) (by linarith)
      (by linarith) pr)

/-! ### The rows of the two tables (orientation `alpha = -1`), in the coordinates
`z = (X0+k-g-σ, h1+g, q-r3+σ, h2-k)` with `X0 = r3-h1-h2` -/

/-- Row `σ < k`, `g > 0`: a point of the wall `Wv`, through `XYu`. -/
lemma rowWv (W : Game p w) (H : G0 p D0 wd) (g1d : p.avu + E4 p ≤ p.h1 + p.h2) {z : Fin 4 → ℝ} (pay : Pay p z) (pr : Pairs p z)
    (g s k : ℝ) (e0 : z 0 = p.r3 - p.h1 - p.h2 + k - g - s) (e1 : z 1 = p.h1 + g)
    (e2 : z 2 = p.q - p.r3 + s) (e3 : z 3 = p.h2 - k) (g0 : 0 < g) (s0 : 0 ≤ s) (sk : s < k)
    (sE : s < E4 p) (E34 : E4 p ≤ E3 p) : Cl p φ false β w z := by
  obtain ⟨q0, f0, f3⟩ := H.facts
  have om0 := H.wd0
  have n3 := pay.1 3
  have tot := pay.2
  have h10 := H.h10
  have h20 := H.h20
  obtain ⟨p01, p02, p03, p12, p13, p23⟩ := pr
  have G4' : p.avu + (p.r3 - p.axu - p.h1) ≤ p.h1 + p.h2 := g1d
  have E4v : E4 p = p.r3 - p.axu - p.h1 := rfl
  have E3v : E3 p = p.r3 - p.axv - p.h2 := rfl
  rcases eq_or_lt_of_le p13 with eq | gt
  · -- `z` is on the `v`-strip
    have e : (![z 0, z 1, z 2, z 3] : Fin 4 → ℝ) = z := by funext i; fin_cases i <;> rfl
    have m : ![z 0, z 1, z 2, z 3] ∈ V p φ false β :=
      mem_stripV (e.symm ▸ pay) eq.symm (by linarith) (by linarith) (by linarith)
        (e.symm ▸ ⟨p01, p02, p03, p12, p13, p23⟩)
    exact Or.inr (e ▸ m)
  set u0 := max (z 3) (p.avu - p.h1) with hu0
  have u0a : z 3 ≤ u0 := le_max_left _ _
  have u0b : p.avu - p.h1 ≤ u0 := le_max_right _ _
  have u0c : u0 < z 3 + g := max_lt (by linarith) (by linarith)
  have u0d : u0 + s < p.h2 := by
    have : u0 < p.h2 - s := max_lt (by linarith) (by linarith)
    linarith
  set ε := min (min (k - s) (E4 p - s)) (min (z 3 + g - u0) (p.h2 - u0 - s)) / 3 with hε
  have ε0 : 0 < ε := by
    rw [hε]
    exact div_pos (lt_min (lt_min (by linarith) (by linarith))
      (lt_min (by linarith) (by linarith))) (by norm_num)
  have m1 : 3 * ε ≤ k - s := by
    have := (min_le_left (min (k - s) (E4 p - s)) (min (z 3 + g - u0) (p.h2 - u0 - s))).trans
      (min_le_left _ _)
    rw [hε]; linarith
  have m2 : 3 * ε ≤ E4 p - s := by
    have := (min_le_left (min (k - s) (E4 p - s)) (min (z 3 + g - u0) (p.h2 - u0 - s))).trans
      (min_le_right _ _)
    rw [hε]; linarith
  have m3 : 3 * ε ≤ z 3 + g - u0 := by
    have := (min_le_right (min (k - s) (E4 p - s)) (min (z 3 + g - u0) (p.h2 - u0 - s))).trans
      (min_le_left _ _)
    rw [hε]; linarith
  have m4 : 3 * ε ≤ p.h2 - u0 - s := by
    have := (min_le_right (min (k - s) (E4 p - s)) (min (z 3 + g - u0) (p.h2 - u0 - s))).trans
      (min_le_right _ _)
    rw [hε]; linarith
  set s' := s + ε with hs'
  set u := u0 + ε with hu
  set X := p.r3 - p.h1 - p.h2 + p.h2 - s' - u with hX
  set Y := p.q - p.r3 + s' with hY
  have X0' : p.r3 - p.h1 - p.h2 ≤ X := by rw [hX]; linarith
  have z0n := pay.1 0
  have Xz : z 0 < X := by rw [hX, e0]; linarith
  have Yb : p.q / 2 ≤ Y := by rw [hY]; linarith
  have a2 := H.g3b
  have a4 := H.g3d
  have a6 := H.g3f
  have payy : Pay p ![X, p.h1, Y, u] := mk_pay _ _ _ _ (by linarith) h10 (by linarith)
    (by linarith) (by rw [hX, hY]; ring)
  have pry : Pairs p ![X, p.h1, Y, u] := mk_pairs _ _ _ _ (by linarith) (by linarith)
    (by rw [hX]; linarith) (by linarith [H.g3g]) (by linarith) (by linarith [H.g3h])
  have mem : ![X, p.h1, Y, u] ∈ V p φ false β :=
    mem_YW payy pry (Or.inr (Or.inl ⟨rfl, show u ≤ p.h2 by linarith,
      show p.q - p.r3 ≤ Y by linarith, X0'⟩))
  refine Or.inl (by3 mem 0 2 3 (by decide) (by decide) (by decide) (show z 0 < X from Xz)
    (show z 2 < Y by rw [hY, e2]; linarith) (show z 3 < u by linarith) ?_)
  rw [W.tv]
  show X + Y + u ≤ p.q - p.h1
  rw [hX, hY]; linarith

/-- Row `σ > k`: a surface point over the cap, through `Xvu`. -/
lemma rowTau (W : Game p w) (H : G0 p D0 wd) (F : Phi p D0 wd φ false β) {z : Fin 4 → ℝ}
    (pay : Pay p z) (g s k : ℝ) (e0 : z 0 = p.r3 - p.h1 - p.h2 + k - g - s)
    (e1 : z 1 = p.h1 + g) (e3 : z 3 = p.h2 - k) (g0 : 0 ≤ g) (k0 : 0 < k) (sk : k < s)
    (gE : g < E4 p) (E34 : E4 p ≤ E3 p) : Cl p φ false β w z := by
  obtain ⟨t, t0, t2⟩ : ∃ t, g < t ∧ t < min (g + s - k) (E4 p) :=
    exists_between (lt_min (by linarith) gE)
  have t1 := lt_of_lt_of_le t2 (min_le_left _ _)
  have t3 := lt_of_lt_of_le t2 (min_le_right _ _)
  have E4v : E4 p = p.r3 - p.axu - p.h1 := rfl
  have E3v : E3 p = p.r3 - p.axv - p.h2 := rfl
  have n0 := pay.1 0
  set X := p.r3 - p.h1 - p.h2 - t with hX
  have Xz : z 0 < X := by rw [hX, e0]; linarith
  have mem : ![X, p.h1 + t, p.q - p.r3, p.h2] ∈ V p φ false β :=
    surfCap H F X (p.h1 + t) (p.q - p.r3) (by linarith) le_rfl (by linarith)
      (by rw [hX]; linarith) (by rw [hX]; linarith) (by rw [hX]; ring)
  refine Or.inl (by3 mem 0 1 3 (by decide) (by decide) (by decide) (show z 0 < X from Xz)
    (show z 1 < p.h1 + t by linarith) (show z 3 < p.h2 by linarith) ?_)
  rw [W.ty]
  show X + (p.h1 + t) + p.h2 ≤ p.r3
  rw [hX]; linarith

/-- Row `σ = k < g`: a surface point above the cap with `v = h1`, through `XYu`. -/
lemma rowK (W : Game p w) (H : G0 p D0 wd) (F : Phi p D0 wd φ false β) {z : Fin 4 → ℝ}
    (pay : Pay p z) (g k : ℝ) (e0 : z 0 = p.r3 - p.h1 - p.h2 - g)
    (e2 : z 2 = p.q - p.r3 + k) (e3 : z 3 = p.h2 - k) (k0 : 0 < k) (kg : k < g)
    (kE : k < E4 p) (E34 : E4 p ≤ E3 p) : Cl p φ false β w z := by
  obtain ⟨s, s0, s2⟩ : ∃ s, k < s ∧ s < min g (E4 p) := exists_between (lt_min kg kE)
  have s1 := lt_of_lt_of_le s2 (min_le_left _ _)
  have s3 := lt_of_lt_of_le s2 (min_le_right _ _)
  have E4v : E4 p = p.r3 - p.axu - p.h1 := rfl
  have E3v : E3 p = p.r3 - p.axv - p.h2 := rfl
  have n0 := pay.1 0
  set X := p.r3 - p.h1 - p.h2 - s with hX
  have Xz : z 0 < X := by rw [hX, e0]; linarith
  have mem : ![X, p.h1, p.q - p.r3 + s, p.h2] ∈ V p φ false β :=
    surfCap H F X p.h1 (p.q - p.r3 + s) (by linarith) (by linarith) le_rfl
      (by rw [hX]; linarith) (by rw [hX]; linarith) (by rw [hX]; ring)
  refine Or.inl (by3 mem 0 2 3 (by decide) (by decide) (by decide) (show z 0 < X from Xz)
    (show z 2 < p.q - p.r3 + s by linarith) (show z 3 < p.h2 by linarith) ?_)
  rw [W.tv]
  show X + (p.q - p.r3 + s) + p.h2 ≤ p.q - p.h1
  rw [hX]; linarith

/-- The pair `{X, u}`, orientation `alpha = -1`, outside the residual; no condition on `z(T)`. -/
lemma pXu0a (W : Game p w) (H : G0 p D0 wd) (F : Phi p D0 wd φ false β) (O : OI p false β)
    {z : Fin 4 → ℝ} (nz : ∀ i, 0 ≤ z i) (viol : z 0 + z 3 < p.axu)
    (nres : ¬ (0 < E4 p ∧ p.axu - p.h2 ≤ z 0 ∧
      p.axu - z 3 ≤ p.r3 - p.h1 - p.h2 - E4 p / 2)) : Cl p φ false β w z := by
  obtain ⟨q0, f0, f3⟩ := H.facts
  have om0 := H.wd0
  have n0 := nz 0
  have n3 := nz 3
  have a1 := H.g3a
  have a2 := H.g3b
  have a3 := H.g3c
  have a4 := H.g3d
  have a5 := H.g3e
  have a6 := H.g3f
  have k1 := H.g3g
  have k2 := H.g3h
  have h10 := H.h10
  have h20 := H.h20
  have E4v : E4 p = p.r3 - p.axu - p.h1 := rfl
  have E3v : E3 p = p.r3 - p.axv - p.h2 := rfl
  have fin : ∀ t y1 y2 : ℝ, z 0 < t → t < p.axu - z 3 → ![t, y1, y2, p.axu - t] ∈ V p φ false β →
      Cl p φ false β w z := by
    intro t y1 y2 t0 t1 mem
    exact Or.inl (by2 mem 0 3 (by decide) (show z 0 < t from t0)
      (show z 3 < p.axu - t by linarith) (by rw [W.xu]; show t + (p.axu - t) ≤ _; linarith))
  by_cases ca : z 0 < p.axu - p.h2
  · obtain ⟨t, t0, t2⟩ : ∃ t, z 0 < t ∧ t < min (p.axu - z 3) (p.axu - p.h2) :=
      exists_between (lt_min (by linarith) ca)
    have t1 := lt_of_lt_of_le t2 (min_le_left _ _)
    have t3 := lt_of_lt_of_le t2 (min_le_right _ _)
    set v := max (p.axv - t) p.h1 with hv
    have vq : v ≤ p.q / 4 := max_le (by linarith) k1
    have v0 : 0 ≤ v := h10.trans (le_max_right _ _)
    set Y := p.q - p.axu - v with hY
    have Yb : p.q / 2 ≤ Y := by rw [hY]; linarith
    refine fin t v Y t0 t1 (surfFloor H t Y (p.axu - t) v (by linarith) (by linarith)
      (by linarith) ?_ ?_ (by rw [hY]; ring))
    · rw [max_eq_left (by linarith : p.ayu - Y ≤ p.axu - t),
        max_eq_left (by linarith : p.h2 ≤ p.axu - t)]
    · have : max (p.axv - t) (p.avy - Y) ≤ v := max_le (le_max_left _ _) (by linarith)
      exact le_antisymm (max_le_max (le_max_left _ _) le_rfl) (max_le this (le_max_right _ _))
  rw [not_lt] at ca
  by_cases e4 : E4 p ≤ 0
  · obtain ⟨t, t0, t1⟩ : ∃ t, z 0 < t ∧ t < p.axu - z 3 := exists_between (by linarith)
    set u := p.axu - t with hu
    have u0 : 0 ≤ u := by linarith
    set v := max p.h1 (max (p.avu - u) (p.axv - t)) with hv
    have v1 : p.h1 ≤ v := le_max_left _ _
    have v2 : p.avu - u ≤ v := (le_max_left _ _).trans (le_max_right _ _)
    have v3 : p.axv - t ≤ v := (le_max_right _ _).trans (le_max_right _ _)
    have vq : v ≤ p.q / 4 := max_le k1 (max_le (by linarith) (by linarith))
    set Y := p.q - p.axu - v with hY
    have Yb : p.q / 2 ≤ Y := by rw [hY]; linarith
    have payy : Pay p ![t, v, Y, u] := mk_pay _ _ _ _ (by linarith) (by linarith) (by linarith)
      u0 (by rw [hY, hu]; ring)
    have pry : Pairs p ![t, v, Y, u] := mk_pairs _ _ _ _ (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
    refine fin t v Y t0 t1 ?_
    have cases : v = p.h1 ∨ v = p.avu - u ∨ v = p.axv - t := by
      rcases max_choice p.h1 (max (p.avu - u) (p.axv - t)) with h | h
      · exact Or.inl h
      rcases max_choice (p.avu - u) (p.axv - t) with h' | h'
      · exact Or.inr (Or.inl (h.trans h'))
      · exact Or.inr (Or.inr (h.trans h'))
    rcases cases with c | c | c
    · exact mem_core payy (by linarith) c.le (by linarith) (by rw [E4v] at e4; linarith) pry
    · exact mem_stripV payy (by linarith) v1 (by linarith) (by linarith) pry
    · refine mem_extra payy pry (Or.inr (Or.inl ⟨fun h => ?_, ?_⟩))
      · have := h.2
        rw [E3v] at this
        rw [E4v] at e4
        linarith
      · exact ⟨show p.axu - p.h2 ≤ t by linarith, show t ≤ p.axv - p.h1 by linarith,
          show t + v = p.axv by linarith, show p.avu - v ≤ u by linarith,
          show p.axu - t ≤ u by linarith, show u ≤ p.h2 by linarith⟩
  rw [not_le] at e4
  have E34 := O.a rfl e4
  have G4' : p.avu + (p.r3 - p.axu - p.h1) ≤ p.h1 + p.h2 := O.toInt4.ia rfl
  have rbig : p.q / 2 ≤ p.q - p.r3 := by linarith
  have res : p.r3 - p.h1 - p.h2 - E4 p / 2 < p.axu - z 3 :=
    not_le.1 fun c => nres ⟨e4, ca, c⟩
  obtain ⟨t, t2, t1⟩ : ∃ t, max (z 0) (p.r3 - p.h1 - p.h2 - E4 p / 2) < t ∧ t < p.axu - z 3 :=
    exists_between (max_lt (by linarith) res)
  have t0 := lt_of_le_of_lt (le_max_left _ _) t2
  have tm := lt_of_le_of_lt (le_max_right _ _) t2
  set u := p.axu - t with hu
  have u0 : 0 ≤ u := by linarith
  have uh : u ≤ p.h2 := by linarith
  by_cases tX : p.r3 - p.h1 - p.h2 ≤ t
  · by_cases cv : p.avu ≤ p.h1 + u
    · set Y := p.q - p.r3 + E4 p with hY
      have Yb : p.q / 2 ≤ Y := by rw [hY]; linarith
      have payy : Pay p ![t, p.h1, Y, u] := mk_pay _ _ _ _ (by linarith) h10 (by linarith)
        u0 (by rw [hY, hu, E4v]; ring)
      have pry : Pairs p ![t, p.h1, Y, u] := mk_pairs _ _ _ _ (by linarith) (by linarith)
        (by linarith) (by linarith) cv (by linarith)
      exact fin t p.h1 Y t0 t1 (mem_YW payy pry (Or.inr (Or.inl ⟨rfl, uh,
        show p.q - p.r3 ≤ Y by linarith, tX⟩)))
    · rw [not_le] at cv
      set v := p.avu - u with hv
      set Y := p.q - p.avu - t with hY
      have Yb : p.q / 2 ≤ Y := by rw [hY]; linarith
      have payy : Pay p ![t, v, Y, u] := mk_pay _ _ _ _ (by linarith) (by linarith)
        (by linarith) u0 (by rw [hY, hv]; ring)
      have pry : Pairs p ![t, v, Y, u] := mk_pairs _ _ _ _ (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith)
      exact fin t v Y t0 t1 (mem_stripV payy (by linarith) (by linarith) (by linarith)
        (by linarith) pry)
  · rw [not_le] at tX
    set τ' := p.r3 - p.h1 - p.h2 - t with hτ
    set s := E4 p - τ' with hs
    set Y := p.q - p.r3 + s with hY
    have Yb : p.q / 2 ≤ Y := by rw [hY]; linarith
    have payy : Pay p ![t, p.h1 + τ', Y, u] := mk_pay _ _ _ _ (by linarith) (by linarith)
      (by linarith) u0 (by rw [hY, hs, hτ, hu, E4v]; ring)
    have pry : Pairs p ![t, p.h1 + τ', Y, u] := mk_pairs _ _ _ _ (by linarith) (by linarith)
      (by linarith) (by linarith) (by rw [hu]; linarith) (by linarith)
    exact fin t (p.h1 + τ') Y t0 t1 (mem_YW payy pry (Or.inr (Or.inr
      ⟨show t + (p.h1 + τ') = p.r3 - p.h2 by rw [hτ]; ring,
        show p.r3 - p.h1 - p.h2 - (Y - (p.q - p.r3)) ≤ t by linarith,
        tX.le, show p.q - p.r3 ≤ Y by linarith⟩)))

/-- The pair `{X, u}`, orientation `alpha = -1`. -/
lemma pXu0 (W : Game p w) (H : G0 p D0 wd) (F : Phi p D0 wd φ false β) (O : OI p false β)
    {z : Fin 4 → ℝ} (pay : Pay p z)
    (viol : z 0 + z 3 < p.axu) : Cl p φ false β w z := by
  obtain ⟨q0, f0, f3⟩ := H.facts
  have om0 := H.wd0
  have n0 := pay.1 0
  have n1 := pay.1 1
  have n2 := pay.1 2
  have n3 := pay.1 3
  have tot := pay.2
  have a1 := H.g3a
  have a2 := H.g3b
  have a3 := H.g3c
  have a4 := H.g3d
  have a5 := H.g3e
  have a6 := H.g3f
  have k1 := H.g3g
  have k2 := H.g3h
  have h10 := H.h10
  have h20 := H.h20
  have E4v : E4 p = p.r3 - p.axu - p.h1 := rfl
  have E3v : E3 p = p.r3 - p.axv - p.h2 := rfl
  by_cases res : 0 < E4 p ∧ p.axu - p.h2 ≤ z 0 ∧
      p.axu - z 3 ≤ p.r3 - p.h1 - p.h2 - E4 p / 2
  swap
  · exact pXu0a W H F O pay.1 viol res
  obtain ⟨e4, cb, res⟩ := res
  have E34 := O.a rfl e4
  have G4' : p.avu + (p.r3 - p.axu - p.h1) ≤ p.h1 + p.h2 := O.toInt4.ia rfl
  have rbig : p.q / 2 ≤ p.q - p.r3 := by linarith
  -- the residual, through a triple
  set k := p.h2 - z 3 with hk
  set s := z 2 - (p.q - p.r3) with hs
  set g := z 1 - p.h1 with hg
  have k0 : 0 < k := by linarith
  have kE : k ≤ E4 p / 2 := by linarith
  have e0 : z 0 = p.r3 - p.h1 - p.h2 + k - g - s := by rw [hk, hs, hg]; linarith
  have e1 : z 1 = p.h1 + g := by rw [hg]; ring
  have e2 : z 2 = p.q - p.r3 + s := by rw [hs]; ring
  have e3 : z 3 = p.h2 - k := by rw [hk]; ring
  have low : g + s ≤ E4 p + k := by linarith
  have high : E4 p < g + s := by linarith
  have core : ∀ u : ℝ, z 3 < u → u < p.h2 →
      ![p.r3 - p.h1 - u, p.h1, p.q - p.r3, u] ∈ V p φ false β := by
    intro u u1 u2
    refine mem_core (mk_pay _ _ _ _ (by linarith) h10 (by linarith) (by linarith) (by ring))
      u2.le le_rfl (by linarith) le_rfl (mk_pairs _ _ _ _ (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith))
  obtain ⟨u, u1, u2⟩ : ∃ u, z 3 < u ∧ u < p.h2 := exists_between (by linarith)
  have X : z 0 < p.r3 - p.h1 - u := by linarith
  rcases lt_trichotomy g 0 with gneg | gz | gpos
  · refine Or.inl (by3 (core u u1 u2) 0 1 3 (by decide) (by decide) (by decide)
      (show z 0 < p.r3 - p.h1 - u from X) (show z 1 < p.h1 by linarith) (show z 3 < u from u1) ?_)
    rw [W.ty]
    show p.r3 - p.h1 - u + p.h1 + u ≤ p.r3
    linarith
  · exact rowTau W H F pay g s k e0 e1 e3 gz.ge k0 (by linarith) (by linarith) E34
  · rcases lt_or_ge s 0 with sneg | s0
    · refine Or.inl (by3 (core u u1 u2) 0 2 3 (by decide) (by decide) (by decide)
        (show z 0 < p.r3 - p.h1 - u from X) (show z 2 < p.q - p.r3 by linarith)
        (show z 3 < u from u1) ?_)
      rw [W.tv]
      show p.r3 - p.h1 - u + (p.q - p.r3) + u ≤ p.q - p.h1
      linarith
    rcases lt_trichotomy s k with sk | sk | sk
    · have z0n := pay.1 0
      obtain ⟨s', s1, s2⟩ : ∃ s', s < s' ∧ s' < k := exists_between sk
      have E3E : E4 p ≤ E3 p := E34
      have mem : ![p.r3 - p.h1 - p.h2, p.h1, p.q - p.r3 + s', p.h2 - s'] ∈ V p φ false β := by
        refine mem_YW (mk_pay _ _ _ _ (by linarith) h10 (by linarith) (by linarith) (by ring))
          (mk_pairs _ _ _ _ (by linarith) (by linarith) (by linarith) (by linarith)
            (by linarith) (by linarith))
          (Or.inr (Or.inl ⟨rfl, show p.h2 - s' ≤ p.h2 by linarith,
            show p.q - p.r3 ≤ p.q - p.r3 + s' by linarith, le_rfl⟩))
      refine Or.inl (by3 mem 0 2 3 (by decide) (by decide) (by decide)
        (show z 0 < p.r3 - p.h1 - p.h2 by linarith) (show z 2 < p.q - p.r3 + s' by linarith)
        (show z 3 < p.h2 - s' by linarith) ?_)
      rw [W.tv]
      show p.r3 - p.h1 - p.h2 + (p.q - p.r3 + s') + (p.h2 - s') ≤ p.q - p.h1
      linarith
    · exact rowK W H F pay g k (by rw [e0, sk]; ring) (by rw [e2, sk]) e3 k0 (by linarith)
        (by linarith) E34
    · exact rowTau W H F pay g s k e0 e1 e3 gpos.le k0 sk (by linarith) E34

/-! ### All four violated-pair families, any orientation -/

lemma pay_tau {z : Fin 4 → ℝ} (pay : Pay p z) : Pay (suv p) (z ∘ τ) := by
  refine ⟨fun i => pay.1 _, ?_⟩
  show z 0 + z 3 + z 2 + z 1 = p.q
  linarith [pay.2]

lemma pay_rho {z : Fin 4 → ℝ} (pay : Pay p z) : Pay (sxy p) (z ∘ ρ) := by
  refine ⟨fun i => pay.1 _, ?_⟩
  show z 2 + z 1 + z 0 + z 3 = p.q
  linarith [pay.2]

lemma pXv (W : Game p w) (H : G0 p D0 wd) (F : Phi p D0 wd φ α β) (O : OI p α β)
    {z : Fin 4 → ℝ} (pay : Pay p z) (viol : z 0 + z 1 < p.axv) : Cl p φ α β w z := by
  cases α
  · exact Or.inl (pXv0 W H pay.1 viol)
  · refine Dm_uv W (fun w' W' => ?_)
    exact pXu0 W' H.uv F.uv O.uv (pay_tau pay) viol

lemma pXu (W : Game p w) (H : G0 p D0 wd) (F : Phi p D0 wd φ α β) (O : OI p α β)
    {z : Fin 4 → ℝ} (pay : Pay p z) (viol : z 0 + z 3 < p.axu) : Cl p φ α β w z := by
  cases α
  · exact pXu0 W H F O pay viol
  · refine Dm_uv W (fun w' W' => Or.inl ?_)
    exact pXv0 W' H.uv (pay_tau pay).1 viol

lemma violated (W : Game p w) (H : G0 p D0 wd) (F : Phi p D0 wd φ α β) (O : OI p α β)
    {z : Fin 4 → ℝ} (pay : Pay p z) (viol : ¬ Pairs p z) : Cl p φ α β w z := by
  by_cases h01 : z 0 + z 1 < p.axv
  · exact pXv W H F O pay h01
  by_cases h02 : z 0 + z 2 < p.axy
  · exact Or.inl (pXY W H pay.1 h02)
  by_cases h03 : z 0 + z 3 < p.axu
  · exact pXu W H F O pay h03
  by_cases h13 : z 1 + z 3 < p.avu
  · exact Or.inl (pvu W H pay.1 h13)
  by_cases h12 : z 1 + z 2 < p.avy
  · refine Dm_xy W (fun w' W' => ?_)
    refine pXv W' H.xy F.xy O.xy (pay_rho pay) ?_
    show z 2 + z 1 < p.avy
    linarith
  by_cases h23 : z 2 + z 3 < p.ayu
  · refine Dm_xy W (fun w' W' => ?_)
    exact pXu W' H.xy F.xy O.xy (pay_rho pay) h23
  exact (viol ⟨not_lt.1 h01, not_lt.1 h02, not_lt.1 h03, not_lt.1 h12, not_lt.1 h13,
    not_lt.1 h23⟩).elim

/-! ## 11.2: `z` satisfies all pairs -/

/-- Both `u` and `v` of `z` are at least the caps: move over the surface. -/
lemma above (W : Game p w) (H : G0 p D0 wd) {z : Fin 4 → ℝ} (pay : Pay p z) (pr : Pairs p z)
    (c3 : p.h2 ≤ z 3) (c1 : p.h1 ≤ z 1) : Cl p φ α β w z := by
  obtain ⟨p01, p02, p03, p12, p13, p23⟩ := pr
  have n0 := pay.1 0
  have n2 := pay.1 2
  have tot := pay.2
  set L := max (max (p.axu - z 0) (p.ayu - z 2)) p.h2 with hL
  set M := max (max (p.axv - z 0) (p.avy - z 2)) p.h1 with hM
  have Lz : L ≤ z 3 := max_le (max_le (by linarith) (by linarith)) c3
  have Mz : M ≤ z 1 := max_le (max_le (by linarith) (by linarith)) c1
  obtain ⟨u, eu, a, b, mem⟩ := surfAt (φ := φ) (α := α) (β := β) H (z 0) (z 2) L M n0 n2 p02
    hL hM (by linarith)
  set R := p.q - z 0 - z 2 with hR
  have Rz : R = z 1 + z 3 := by rw [hR]; linarith
  rcases lt_trichotomy u (z 3) with lt | eq | gt
  · set δ := (R - u - z 1) / 3 with hδ
    have δ0 : 0 < δ := by rw [hδ]; linarith
    set L' := max (max (p.axu - (z 0 + δ)) (p.ayu - (z 2 + δ))) p.h2 with hL'
    set M' := max (max (p.axv - (z 0 + δ)) (p.avy - (z 2 + δ))) p.h1 with hM'
    have LL : L' ≤ L := max_le_max (max_le_max (by linarith) (by linarith)) le_rfl
    have MM : M' ≤ M := max_le_max (max_le_max (by linarith) (by linarith)) le_rfl
    have MM' : M ≤ M' + δ := by
      refine max_le (max_le ?_ ?_) ?_
      · have : p.axv - (z 0 + δ) ≤ M' := (le_max_left _ _).trans (le_max_left _ _)
        linarith
      · have : p.avy - (z 2 + δ) ≤ M' := (le_max_right _ _).trans (le_max_left _ _)
        linarith
      · have : p.h1 ≤ M' := le_max_right _ _
        linarith
    have R' : p.q - (z 0 + δ) - (z 2 + δ) = R - 2 * δ := by rw [hR]; ring
    obtain ⟨u', eu', a', b', mem'⟩ := surfAt (φ := φ) (α := α) (β := β) H (z 0 + δ) (z 2 + δ)
      L' M' (by linarith) (by linarith) (by linarith) hL' hM' (by rw [R']; linarith)
    have D : z 0 + δ - (z 2 + δ) = z 0 - z 2 := by ring
    have le : u' ≤ u := by
      rw [eu', eu, R', D]
      exact max_le_max LL (min_le_min (by linarith) (by linarith))
    have h2u : p.h2 ≤ u' := le_trans (le_max_right _ _) a'
    refine Or.inl (by3 mem' 0 1 2 (by decide) (by decide) (by decide)
      (show z 0 < z 0 + δ by linarith)
      (show z 1 < p.q - (z 0 + δ) - (z 2 + δ) - u' by rw [R']; linarith)
      (show z 2 < z 2 + δ by linarith) ?_)
    rw [W.tu]
    show z 0 + δ + (p.q - (z 0 + δ) - (z 2 + δ) - u') + (z 2 + δ) ≤ p.q - p.h2
    linarith
  · have e : (![z 0, R - u, z 2, u] : Fin 4 → ℝ) = z := by
      funext i
      fin_cases i
      exacts [rfl, show R - u = z 1 by linarith, rfl, eq]
    exact Or.inr (e ▸ mem)
  · set δ := (u - z 3) / 3 with hδ
    have δ0 : 0 < δ := by rw [hδ]; linarith
    set L' := max (max (p.axu - (z 0 + δ)) (p.ayu - (z 2 + δ))) p.h2 with hL'
    set M' := max (max (p.axv - (z 0 + δ)) (p.avy - (z 2 + δ))) p.h1 with hM'
    have LL : L' ≤ L := max_le_max (max_le_max (by linarith) (by linarith)) le_rfl
    have MM : M' ≤ M := max_le_max (max_le_max (by linarith) (by linarith)) le_rfl
    have LL' : L ≤ L' + δ := by
      refine max_le (max_le ?_ ?_) ?_
      · have : p.axu - (z 0 + δ) ≤ L' := (le_max_left _ _).trans (le_max_left _ _)
        linarith
      · have : p.ayu - (z 2 + δ) ≤ L' := (le_max_right _ _).trans (le_max_left _ _)
        linarith
      · have : p.h2 ≤ L' := le_max_right _ _
        linarith
    have R' : p.q - (z 0 + δ) - (z 2 + δ) = R - 2 * δ := by rw [hR]; ring
    obtain ⟨u', eu', a', b', mem'⟩ := surfAt (φ := φ) (α := α) (β := β) H (z 0 + δ) (z 2 + δ)
      L' M' (by linarith) (by linarith) (by linarith) hL' hM' (by rw [R']; linarith)
    have D : z 0 + δ - (z 2 + δ) = z 0 - z 2 := by ring
    have ge : u - 2 * δ ≤ u' := by
      have key : u ≤ u' + 2 * δ := by
        rw [eu', eu, R', D]
        refine max_le ?_ ?_
        · have := le_max_left L' (min ((R - 2 * δ + φ (z 0 - z 2)) / 2) (R - 2 * δ - M'))
          linarith
        · have h1 := le_max_right L' (min ((R - 2 * δ + φ (z 0 - z 2)) / 2) (R - 2 * δ - M'))
          have h2 : min ((R + φ (z 0 - z 2)) / 2) (R - M) - 2 * δ ≤
              min ((R - 2 * δ + φ (z 0 - z 2)) / 2) (R - 2 * δ - M') := by
            refine le_min ?_ ?_
            · have := min_le_left ((R + φ (z 0 - z 2)) / 2) (R - M)
              linarith
            · have := min_le_right ((R + φ (z 0 - z 2)) / 2) (R - M)
              linarith
          linarith
      linarith
    have h1v : p.h1 ≤ p.q - (z 0 + δ) - (z 2 + δ) - u' := by
      have : p.h1 ≤ M' := le_max_right _ _
      linarith
    refine Or.inl (by3 mem' 0 2 3 (by decide) (by decide) (by decide)
      (show z 0 < z 0 + δ by linarith) (show z 2 < z 2 + δ by linarith)
      (show z 3 < u' by linarith) ?_)
    rw [W.tv]
    show z 0 + δ + (z 2 + δ) + u' ≤ p.q - p.h1
    linarith

/-- Both below, `z_Y` above its cap: a core point through `Xvu`. -/
lemma lowlow (W : Game p w) (H : G0 p D0 wd) {z : Fin 4 → ℝ} (pay : Pay p z) (pr : Pairs p z)
    (c3 : z 3 < p.h2) (c1 : z 1 < p.h1) (c2 : p.q - p.r3 < z 2) : Dm p φ α β w z := by
  obtain ⟨p01, p02, p03, p12, p13, p23⟩ := pr
  obtain ⟨q0, f0, f3⟩ := H.facts
  have om0 := H.wd0
  have n0 := pay.1 0
  have n1 := pay.1 1
  have n3 := pay.1 3
  have tot := pay.2
  have a2 := H.g3b
  have a4 := H.g3d
  have a6 := H.g3f
  have k1 := H.g3g
  have k2 := H.g3h
  set δ := min (min ((p.h1 - z 1) / 2) ((p.h2 - z 3) / 2)) ((z 2 - (p.q - p.r3)) / 3) with hδ
  have δ0 : 0 < δ := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
  have d1 : δ ≤ (p.h1 - z 1) / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have d2 : δ ≤ (p.h2 - z 3) / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have d3 : δ ≤ (z 2 - (p.q - p.r3)) / 3 := min_le_right _ _
  set v := z 1 + δ with hv
  set u := z 3 + δ with hu
  set X := p.r3 - v - u with hX
  have Xz : z 0 < X := by rw [hX, hv, hu]; linarith
  have payy : Pay p ![X, v, p.q - p.r3, u] := mk_pay _ _ _ _ (by linarith) (by linarith)
    (by linarith) (by linarith) (by rw [hX]; ring)
  have pry : Pairs p ![X, v, p.q - p.r3, u] := mk_pairs _ _ _ _ (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have mem : ![X, v, p.q - p.r3, u] ∈ V p φ α β :=
    mem_core payy (by linarith) (by linarith) (by linarith) le_rfl pry
  refine by3 mem 0 1 3 (by decide) (by decide) (by decide) (show z 0 < X from Xz)
    (show z 1 < v by linarith) (show z 3 < u by linarith) ?_
  rw [W.ty]
  show X + v + u ≤ p.r3
  rw [hX]; linarith

/-- L1: `u` above its cap, `v` below `a_vu - h2`: a `u`-strip point through `XvY`. -/
lemma L1 (W : Game p w) (H : G0 p D0 wd) (O : OI p α β) {z : Fin 4 → ℝ} (pay : Pay p z)
    (pr : Pairs p z) (c3 : p.h2 < z 3) (c1 : z 1 < p.h1) (cs : z 1 < p.avu - p.h2) :
    Cl p φ α β w z := by
  have pr' := pr
  obtain ⟨p01, p02, p03, p12, p13, p23⟩ := pr'
  obtain ⟨q0, f0, f3⟩ := H.facts
  have n0 := pay.1 0
  have n1 := pay.1 1
  have n2 := pay.1 2
  have tot := pay.2
  have a1 := H.g3a
  have a2 := H.g3b
  have a3 := H.g3c
  have a4 := H.g3d
  have a5 := H.g3e
  have a6 := H.g3f
  have h20 := H.h20
  rcases eq_or_lt_of_le p13 with e13 | g13
  · refine Or.inr ⟨pay, Or.inr (Or.inr (Or.inl ⟨⟨e13.symm, Or.inl ⟨c3.le, ?_, p12⟩⟩, pr⟩))⟩
    rw [add_comm]; exact p01
  rcases eq_or_lt_of_le p03 with e03 | g03
  · refine Or.inr (mem_extra pay pr (Or.inl ⟨fun h => ?_, ?_⟩))
    · have h3 : E4 p < E3 p := by unfold E3 E4; linarith
      have := O.b h.1 (h.2.trans h3)
      linarith
    · exact ⟨by linarith, by linarith, e03.symm, by linarith, by linarith, c1.le⟩
  rcases eq_or_lt_of_le p23 with e23 | g23
  · refine Or.inr (mem_extra pay pr (Or.inr (Or.inr (Or.inr (Or.inl ⟨fun h => ?_, ?_⟩)))))
    · have h1 : E2 p < E1 p := by unfold E1 E2; linarith
      have := O.c h.1 (h.2.trans h1)
      linarith
    · exact ⟨by linarith, by linarith, e23.symm, by linarith, by linarith, c1.le⟩
  obtain ⟨δ, δ0, δm⟩ : ∃ δ, 0 < δ ∧ δ < min (min (p.avu - p.h2 - z 1) (z 0 + z 3 - p.axu))
      (z 2 + z 3 - p.ayu) := by
    have : 0 < min (min (p.avu - p.h2 - z 1) (z 0 + z 3 - p.axu)) (z 2 + z 3 - p.ayu) :=
      lt_min (lt_min (by linarith) (by linarith)) (by linarith)
    exact exists_between this
  have d1 := lt_of_lt_of_le δm ((min_le_left _ _).trans (min_le_left _ _))
  have d2 := lt_of_lt_of_le δm ((min_le_left _ _).trans (min_le_right _ _))
  have d3 := lt_of_lt_of_le δm (min_le_right _ _)
  set v := z 1 + δ with hv
  set u := p.avu - v with hu
  have uh : p.h2 ≤ u := by linarith
  have room : max (z 0) (p.axu - u) + max (z 2) (p.ayu - u) < p.q - p.avu := by
    rcases max_cases (z 0) (p.axu - u) with ⟨e, _⟩ | ⟨e, _⟩ <;>
    rcases max_cases (z 2) (p.ayu - u) with ⟨e', _⟩ | ⟨e', _⟩ <;> rw [e, e'] <;> linarith
  set fX := max (z 0) (p.axu - u) with hfX
  set fY := max (z 2) (p.ayu - u) with hfY
  have x1 : z 0 ≤ fX := le_max_left _ _
  have x2 : p.axu - u ≤ fX := le_max_right _ _
  have y1 : z 2 ≤ fY := le_max_left _ _
  have y2 : p.ayu - u ≤ fY := le_max_right _ _
  set X := fX + (p.q - p.avu - fX - fY) / 2 with hX
  set Y := fY + (p.q - p.avu - fX - fY) / 2 with hY
  have Xz : z 0 < X := by rw [hX]; linarith
  have Yz : z 2 < Y := by rw [hY]; linarith
  have XY : X + Y = p.q - p.avu := by rw [hX, hY]; ring
  have Xf : p.axu - u ≤ X := by rw [hX]; linarith
  have Yf : p.ayu - u ≤ Y := by rw [hY]; linarith
  have payy : Pay p ![X, v, Y, u] := mk_pay _ _ _ _ (by linarith) (by linarith) (by linarith)
    (by linarith) (by rw [hu]; linarith)
  have pry : Pairs p ![X, v, Y, u] := mk_pairs _ _ _ _ (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith)
  have mem : ![X, v, Y, u] ∈ V p φ α β :=
    mem_stripU payy (by linarith) uh (by linarith) (by linarith) pry
  refine Or.inl (by3 mem 0 1 2 (by decide) (by decide) (by decide) (show z 0 < X from Xz)
    (show z 1 < v by linarith) (show z 2 < Y from Yz) ?_)
  rw [W.tu]
  show X + v + Y ≤ p.q - p.h2
  linarith

/-- Exactly `v` below, neither `X` nor `Y` above its cap. -/
lemma Acase (W : Game p w) (H : G0 p D0 wd) (O : OI p α β) {z : Fin 4 → ℝ} (pay : Pay p z)
    (pr : Pairs p z) (c3 : p.h2 ≤ z 3) (c1 : z 1 < p.h1) (c0 : z 0 < p.q - p.r0)
    (c2 : z 2 < p.q - p.r3) : Cl p φ α β w z := by
  have pr' := pr
  obtain ⟨p01, p02, p03, p12, p13, p23⟩ := pr'
  rcases eq_or_lt_of_le c3 with e3 | c3'
  · have e : (![z 0, z 1, z 2, z 3] : Fin 4 → ℝ) = z := by funext i; fin_cases i <;> rfl
    have : ![z 0, z 1, z 2, z 3] ∈ V p φ α β :=
      mem_core (e.symm ▸ pay) e3.ge c1.le c0.le c2.le (e.symm ▸ pr)
    exact Or.inr (e ▸ this)
  by_cases cs : z 1 < p.avu - p.h2
  · exact L1 W H O pay pr c3' c1 cs
  rw [not_lt] at cs
  obtain ⟨q0, f0, f3⟩ := H.facts
  have om0 := H.wd0
  have n0 := pay.1 0
  have n1 := pay.1 1
  have n2 := pay.1 2
  have tot := pay.2
  have a1 := H.g3a
  have a2 := H.g3b
  have a3 := H.g3c
  have a4 := H.g3d
  have a5 := H.g3e
  have a6 := H.g3f
  have k1 := H.g3g
  have k2 := H.g3h
  have h20 := H.h20
  rcases eq_or_lt_of_le p03 with e03 | g03
  · refine Or.inr (mem_extra pay pr (Or.inl ⟨fun h => ?_, ?_⟩))
    · have h3 : E4 p < E3 p := by unfold E3 E4; linarith
      have := O.b h.1 (h.2.trans h3)
      linarith
    · exact ⟨by linarith, by linarith, e03.symm, by linarith, by linarith, c1.le⟩
  rcases eq_or_lt_of_le p23 with e23 | g23
  · refine Or.inr (mem_extra pay pr (Or.inr (Or.inr (Or.inr (Or.inl ⟨fun h => ?_, ?_⟩)))))
    · have h1 : E2 p < E1 p := by unfold E1 E2; linarith
      have := O.c h.1 (h.2.trans h1)
      linarith
    · exact ⟨by linarith, by linarith, e23.symm, by linarith, by linarith, c1.le⟩
  obtain ⟨δ, δ0, δm⟩ : ∃ δ, 0 < δ ∧ δ < min (min (p.h1 - z 1) (z 3 - p.h2))
      (min (z 0 + z 3 - p.axu) (z 2 + z 3 - p.ayu)) := by
    have : 0 < min (min (p.h1 - z 1) (z 3 - p.h2))
        (min (z 0 + z 3 - p.axu) (z 2 + z 3 - p.ayu)) :=
      lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))
    exact exists_between this
  have d1 := lt_of_lt_of_le δm ((min_le_left _ _).trans (min_le_left _ _))
  have d2 := lt_of_lt_of_le δm ((min_le_left _ _).trans (min_le_right _ _))
  have d3 := lt_of_lt_of_le δm ((min_le_right _ _).trans (min_le_left _ _))
  have d4 := lt_of_lt_of_le δm ((min_le_right _ _).trans (min_le_right _ _))
  set v := z 1 + δ with hv
  set S := p.q - p.h2 - v with hS
  set fX := max (z 0) (p.axu - p.h2) with hfX
  set fY := max (z 2) (p.ayu - p.h2) with hfY
  have x1 : z 0 ≤ fX := le_max_left _ _
  have x2 : p.axu - p.h2 ≤ fX := le_max_right _ _
  have y1 : z 2 ≤ fY := le_max_left _ _
  have y2 : p.ayu - p.h2 ≤ fY := le_max_right _ _
  have room : fX + fY < S := by
    rcases max_cases (z 0) (p.axu - p.h2) with ⟨e, _⟩ | ⟨e, _⟩ <;>
    rcases max_cases (z 2) (p.ayu - p.h2) with ⟨e', _⟩ | ⟨e', _⟩ <;>
    rw [hfX, hfY, e, e'] <;> linarith
  have mX : fX < p.q - p.r0 := max_lt c0 (by linarith)
  have mY : fY < p.q - p.r3 := max_lt c2 (by linarith)
  obtain ⟨ε, ε0, εm⟩ : ∃ ε, 0 < ε ∧ ε < min (min (S - fX - fY) (p.q - p.r0 - fX))
      (p.q - p.r3 - fY) := by
    have : 0 < min (min (S - fX - fY) (p.q - p.r0 - fX)) (p.q - p.r3 - fY) :=
      lt_min (lt_min (by linarith) (by linarith)) (by linarith)
    exact exists_between this
  have e1 := lt_of_lt_of_le εm ((min_le_left _ _).trans (min_le_left _ _))
  have e2 := lt_of_lt_of_le εm ((min_le_left _ _).trans (min_le_right _ _))
  have e3 := lt_of_lt_of_le εm (min_le_right _ _)
  set X := max (fX + ε) (S - (p.q - p.r3)) with hX
  have X1 : fX + ε ≤ X := le_max_left _ _
  have X2 : S - (p.q - p.r3) ≤ X := le_max_right _ _
  have X3 : X ≤ p.q - p.r0 := max_le (by linarith) (by rw [hS]; linarith)
  have X4 : X < S - fY := max_lt (by linarith) (by linarith)
  set Y := S - X with hY
  have Xz : z 0 < X := by linarith
  have Yz : z 2 < Y := by linarith
  have payy : Pay p ![X, v, Y, p.h2] := mk_pay _ _ _ _ (by linarith) (by linarith)
    (by linarith) h20 (by rw [hY, hS]; ring)
  have pry : Pairs p ![X, v, Y, p.h2] := mk_pairs _ _ _ _ (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith)
  have mem : ![X, v, Y, p.h2] ∈ V p φ α β :=
    mem_core payy le_rfl (by linarith) X3 (by linarith) pry
  refine Or.inl (by3 mem 0 1 2 (by decide) (by decide) (by decide) (show z 0 < X from Xz)
    (show z 1 < v by linarith) (show z 2 < Y from Yz) ?_)
  rw [W.tu]
  show X + v + Y ≤ p.q - p.h2
  rw [hY, hS]; linarith

/-- (Y1): `alpha = -1`, `z_Y` above its cap, `v` below. -/
lemma Y1 (W : Game p w) (H : G0 p D0 wd) (O : OI p false β) {z : Fin 4 → ℝ} (pay : Pay p z)
    (pr : Pairs p z) (c3 : p.h2 ≤ z 3) (c1 : z 1 < p.h1) (c2 : p.q - p.r3 ≤ z 2) :
    Cl p φ false β w z := by
  have pr' := pr
  obtain ⟨p01, p02, p03, p12, p13, p23⟩ := pr'
  rcases eq_or_lt_of_le c3 with e3 | c3'
  · exact Or.inr (mem_YW pay pr (Or.inl ⟨e3.symm, c1.le, c2⟩))
  by_cases cs : z 1 < p.avu - p.h2
  · exact L1 W H O pay pr c3' c1 cs
  rw [not_lt] at cs
  obtain ⟨q0, f0, f3⟩ := H.facts
  have om0 := H.wd0
  have n0 := pay.1 0
  have n1 := pay.1 1
  have tot := pay.2
  have a6 := H.g3f
  have h20 := H.h20
  have E4v : E4 p = p.r3 - p.axu - p.h1 := rfl
  have E3v : E3 p = p.r3 - p.axv - p.h2 := rfl
  rcases eq_or_lt_of_le p03 with e03 | g03
  · refine Or.inr (mem_extra pay pr (Or.inl ⟨by simp, ?_⟩))
    exact ⟨by linarith, by linarith, e03.symm, by linarith, by linarith, c1.le⟩
  set σ := z 2 - (p.q - p.r3) with hσ
  set M := min (σ + (z 3 - p.h2)) (E4 p + p.h1 - z 1) with hM
  have σM : σ < M := lt_min (by linarith) (by linarith)
  have M1 : M ≤ σ + (z 3 - p.h2) := min_le_left _ _
  have M2 : M ≤ E4 p + p.h1 - z 1 := min_le_right _ _
  set s := (σ + M) / 2 with hs
  obtain ⟨ε, ε0, εm⟩ : ∃ ε, 0 < ε ∧ ε < min ((M - σ) / 4) (p.h1 - z 1) := by
    have : 0 < min ((M - σ) / 4) (p.h1 - z 1) := lt_min (by linarith) (by linarith)
    exact exists_between this
  have e1 := lt_of_lt_of_le εm (min_le_left _ _)
  have e2 := lt_of_lt_of_le εm (min_le_right _ _)
  set v := z 1 + ε with hv
  set X := p.r3 - p.h2 - s - v with hX
  set Y := p.q - p.r3 + s with hY
  have Xz : z 0 < X := by rw [hX, hv, hs]; linarith
  have Yz : z 2 < Y := by rw [hY, hs]; linarith
  have payy : Pay p ![X, v, Y, p.h2] := mk_pay _ _ _ _ (by linarith) (by linarith)
    (by linarith) h20 (by rw [hX, hY]; ring)
  have pry : Pairs p ![X, v, Y, p.h2] := mk_pairs _ _ _ _ (by linarith) (by linarith)
    (by rw [hX, hv, hs]; linarith) (by linarith) (by linarith) (by rw [hY, hs]; linarith)
  have mem : ![X, v, Y, p.h2] ∈ V p φ false β :=
    mem_YW payy pry (Or.inl ⟨rfl, show v ≤ p.h1 by linarith,
      show p.q - p.r3 ≤ Y by rw [hY, hs]; linarith⟩)
  refine Or.inl (by3 mem 0 1 2 (by decide) (by decide) (by decide) (show z 0 < X from Xz)
    (show z 1 < v by linarith) (show z 2 < Y from Yz) ?_)
  rw [W.tu]
  show X + v + Y ≤ p.q - p.h2
  rw [hX, hY]; linarith

/-- (Y2): `alpha = -1`, `z_Y` above its cap, `u` below. -/
lemma Y2 (W : Game p w) (H : G0 p D0 wd) (F : Phi p D0 wd φ false β) (O : OI p false β)
    {z : Fin 4 → ℝ} (pay : Pay p z) (pr : Pairs p z) (c3 : z 3 < p.h2) (c1 : p.h1 ≤ z 1)
    (c2 : p.q - p.r3 ≤ z 2) : Cl p φ false β w z := by
  have pr' := pr
  obtain ⟨p01, p02, p03, p12, p13, p23⟩ := pr'
  have tot := pay.2
  have E4v : E4 p = p.r3 - p.axu - p.h1 := rfl
  have E3v : E3 p = p.r3 - p.axv - p.h2 := rfl
  set σ := z 2 - (p.q - p.r3) with hσ
  set g := z 1 - p.h1 with hg
  set k := p.h2 - z 3 with hk
  have σ0 : 0 ≤ σ := by linarith
  have g0 : 0 ≤ g := by linarith
  have k0 : 0 < k := by linarith
  have e0 : z 0 = p.r3 - p.h1 - p.h2 + k - g - σ := by rw [hk, hg, hσ]; linarith
  have e1 : z 1 = p.h1 + g := by rw [hg]; ring
  have e2 : z 2 = p.q - p.r3 + σ := by rw [hσ]; ring
  have e3 : z 3 = p.h2 - k := by rw [hk]; ring
  have i2 : g + σ ≤ E4 p := by linarith
  by_cases wv : g = 0 ∧ σ ≤ k
  · refine Or.inr (mem_YW pay pr (Or.inr (Or.inl ⟨?_, c3.le, c2, ?_⟩)))
    · rw [e1, wv.1, add_zero]
    · rw [e0, wv.1]; linarith [wv.2]
  have pos : 0 < g + σ := by
    rcases eq_or_lt_of_le g0 with gz | gp
    · have : k < σ := by
        by_contra h
        exact wv ⟨gz.symm, not_lt.1 h⟩
      linarith
    · linarith
  have E4pos : 0 < E4 p := lt_of_lt_of_le pos i2
  have E34 := O.a rfl E4pos
  rcases lt_trichotomy σ k with sk | sk | sk
  · have gp : 0 < g := by
      rcases eq_or_lt_of_le g0 with gz | gp
      · exact (wv ⟨gz.symm, sk.le⟩).elim
      · exact gp
    exact rowWv W H (O.toInt4.ia rfl) pay pr g σ k e0 e1 e2 e3 gp σ0 sk (by linarith) E34
  · by_cases gs : g ≤ σ
    · refine Or.inr (mem_YW pay pr (Or.inr (Or.inr ⟨?_, ?_, ?_, c2⟩)))
      · rw [e0, e1, sk]; ring
      · rw [e0, sk]
        have : z 2 - (p.q - p.r3) = k := by rw [← sk]
        linarith
      · rw [e0, sk]; linarith
    · rw [not_le] at gs
      exact rowK W H F pay g k (by rw [e0, sk]; ring) (by rw [e2, sk]) e3 k0 (by linarith)
        (by linarith) E34
  · exact rowTau W H F pay g σ k e0 e1 e3 g0 k0 sk (by linarith) E34

/-- `z_Y` above its cap and exactly one of `u`, `v` below, any orientation. -/
lemma Ymain (W : Game p w) (H : G0 p D0 wd) (F : Phi p D0 wd φ α β) (O : OI p α β)
    {z : Fin 4 → ℝ} (pay : Pay p z) (pr : Pairs p z) (c2 : p.q - p.r3 ≤ z 2)
    (one : (p.h2 ≤ z 3 ∧ z 1 < p.h1) ∨ (z 3 < p.h2 ∧ p.h1 ≤ z 1)) : Cl p φ α β w z := by
  have pr' := pr
  obtain ⟨p01, p02, p03, p12, p13, p23⟩ := pr'
  cases α
  · rcases one with ⟨a, b⟩ | ⟨a, b⟩
    · exact Y1 W H O pay pr a b c2
    · exact Y2 W H F O pay pr a b c2
  · refine Dm_uv W (fun w' W' => ?_)
    have pr2 : Pairs (suv p) (z ∘ τ) := by
      refine ⟨p03, p02, p01, ?_, ?_, ?_⟩
      · show p.ayu ≤ z 3 + z 2
        linarith
      · show p.avu ≤ z 3 + z 1
        linarith
      · show p.avy ≤ z 2 + z 1
        linarith
    rcases one with ⟨a, b⟩ | ⟨a, b⟩
    · exact Y2 W' H.uv F.uv O.uv (pay_tau pay) pr2 b a c2
    · exact Y1 W' H.uv O.uv (pay_tau pay) pr2 b a c2

lemma Cl_xy (W : Game p w) {z : Fin 4 → ℝ}
    (h : ∀ w' : Finset (Fin 4) → ℝ, Game (sxy p) w' →
      Cl (sxy p) (fun t => φ (-t)) β α w' (z ∘ ρ)) : Cl p φ α β w z := Dm_xy W h

lemma Cl_uv (W : Game p w) {z : Fin 4 → ℝ}
    (h : ∀ w' : Finset (Fin 4) → ℝ, Game (suv p) w' →
      Cl (suv p) (fun t => -φ t) (!α) (!β) w' (z ∘ τ)) : Cl p φ α β w z := Dm_uv W h

lemma pairs_rho {z : Fin 4 → ℝ} (pr : Pairs p z) : Pairs (sxy p) (z ∘ ρ) := by
  obtain ⟨p01, p02, p03, p12, p13, p23⟩ := pr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show p.avy ≤ z 2 + z 1
    linarith
  · show p.axy ≤ z 2 + z 0
    linarith
  · exact p23
  · show p.axv ≤ z 1 + z 0
    linarith
  · exact p13
  · exact p03

lemma pairs_tau {z : Fin 4 → ℝ} (pr : Pairs p z) : Pairs (suv p) (z ∘ τ) := by
  obtain ⟨p01, p02, p03, p12, p13, p23⟩ := pr
  refine ⟨p03, p02, p01, ?_, ?_, ?_⟩
  · show p.ayu ≤ z 3 + z 2
    linarith
  · show p.avu ≤ z 3 + z 1
    linarith
  · show p.avy ≤ z 2 + z 1
    linarith

lemma satisfied (W : Game p w) (H : G0 p D0 wd) (F : Phi p D0 wd φ α β) (O : OI p α β)
    {z : Fin 4 → ℝ} (pay : Pay p z) (pr : Pairs p z) : Cl p φ α β w z := by
  have one : ∀ (p : P) (φ : ℝ → ℝ) (α β : Bool) (w : Finset (Fin 4) → ℝ) (z : Fin 4 → ℝ),
      Game p w → G0 p D0 wd → Phi p D0 wd φ α β → OI p α β → Pay p z → Pairs p z →
      p.h2 ≤ z 3 → z 1 < p.h1 → Cl p φ α β w z := by
    intro p φ α β w z W H F O pay pr c3 c1
    by_cases c2 : p.q - p.r3 ≤ z 2
    · exact Ymain W H F O pay pr c2 (Or.inl ⟨c3, c1⟩)
    by_cases c0 : p.q - p.r0 ≤ z 0
    · refine Cl_xy W (fun w' W' => ?_)
      exact Ymain W' H.xy F.xy O.xy (pay_rho pay) (pairs_rho pr) c0 (Or.inl ⟨c3, c1⟩)
    exact Acase W H O pay pr c3 c1 (not_le.1 c0) (not_le.1 c2)
  by_cases c3 : p.h2 ≤ z 3
  · by_cases c1 : p.h1 ≤ z 1
    · exact above W H pay pr c3 c1
    · exact one p φ α β w z W H F O pay pr c3 (not_le.1 c1)
  rw [not_le] at c3
  by_cases c1 : p.h1 ≤ z 1
  · refine Cl_uv W (fun w' W' => ?_)
    exact one (suv p) _ _ _ w' (z ∘ τ) W' H.uv F.uv O.uv (pay_tau pay) (pairs_tau pr) c1 c3
  rw [not_le] at c1
  by_cases c2 : p.q - p.r3 < z 2
  · exact Or.inl (lowlow W H pay pr c3 c1 c2)
  by_cases c0 : p.q - p.r0 < z 0
  · refine Cl_xy W (fun w' W' => Or.inl ?_)
    exact lowlow W' H.xy (pay_rho pay) (pairs_rho pr) c3 c1 c0
  have e : (![z 0, z 1, z 2, z 3] : Fin 4 → ℝ) = z := by funext i; fin_cases i <;> rfl
  have : ![z 0, z 1, z 2, z 3] ∈ V p φ α β :=
    mem_core (e.symm ▸ pay) c3.le c1.le (not_lt.1 c0) (not_lt.1 c2) (e.symm ▸ pr)
  exact Or.inr (e ▸ this)

/-- **Theorem II.** Every `z ≥ 0` with `z(T) = q` outside `W**` is dominated by `W**`. -/
theorem external0 (W : Game p w) (H : G0 p D0 wd) (F : Phi p D0 wd φ α β) (O : OI p α β)
    {z : Fin 4 → ℝ} (pay : Pay p z) (out : z ∉ V p φ α β) :
    ∃ y ∈ V p φ α β, Dominates w y z := by
  have : Cl p φ α β w z := by
    by_cases pr : Pairs p z
    · exact satisfied W H F O pay pr
    · exact violated W H F O pay pr
  exact this.resolve_right out

/-- **`W**` is a stable set** of the four-player game. -/
theorem stable0 (W : Game p w) (H : G0 p D0 wd) (I : Int4 p α β) (F : Phi p D0 wd φ α β) (O : Or4 p α β) :
    IsStable w (V p φ α β) := by
  have imp : imputations w = {x | Pay p x} := by
    ext x
    simp only [imputations, Set.mem_setOf_eq, Pay, Fin.sum_univ_four, W.single, W.all]
    exact and_comm
  refine ⟨fun x hx => by rw [imp]; exact hx.1, fun y hy => ?_⟩
  rw [imp] at hy
  constructor
  · rintro hyv ⟨x, hx, d⟩
    exact internal0 W H I F hx hyv d
  · intro h
    by_contra out
    exact h (external0 W H F ⟨O, I⟩ hy out)

/-- Theorem I'. -/
theorem internal {w : Finset (Fin 4) → ℝ} (W : Game p w) (H : G p D0 wd) (F : Phi p D0 wd φ α β)
    {x y : Fin 4 → ℝ} (hx : x ∈ V p φ α β) (hy : y ∈ V p φ α β) : ¬ Dominates w x y :=
  internal0 W H.toG0 H.int4 F hx hy

/-- Theorem II. -/
theorem external (W : Game p w) (H : G p D0 wd) (F : Phi p D0 wd φ α β) (O : Or4 p α β)
    {z : Fin 4 → ℝ} (pay : Pay p z) (out : z ∉ V p φ α β) :
    ∃ y ∈ V p φ α β, Dominates w y z :=
  external0 W H.toG0 F ⟨O, H.int4⟩ pay out

theorem stable (W : Game p w) (H : G p D0 wd) (F : Phi p D0 wd φ α β) (O : Or4 p α β) :
    IsStable w (V p φ α β) :=
  stable0 W H.toG0 H.int4 F O

/-! ## A concrete surface and orientation -/

def clip (wd t : ℝ) : ℝ := max (-wd) (min t wd)

/-- `phi` of §10. -/
def phi (D0 wd : ℝ) (α β : Bool) (D : ℝ) : ℝ :=
  min (max (clip wd D) (if α then clip wd (-D - D0 - wd) else -wd))
    (if β then wd else clip wd (D0 + wd - D))

lemma lip_max {f g : ℝ → ℝ} (hf : ∀ s t, f s - f t ≤ |s - t|)
    (hg : ∀ s t, g s - g t ≤ |s - t|) (s t : ℝ) :
    max (f s) (g s) - max (f t) (g t) ≤ |s - t| := by
  have : max (f s) (g s) ≤ max (f t) (g t) + |s - t| :=
    max_le (by linarith [hf s t, le_max_left (f t) (g t)])
      (by linarith [hg s t, le_max_right (f t) (g t)])
  linarith

lemma lip_min {f g : ℝ → ℝ} (hf : ∀ s t, f s - f t ≤ |s - t|)
    (hg : ∀ s t, g s - g t ≤ |s - t|) (s t : ℝ) :
    min (f s) (g s) - min (f t) (g t) ≤ |s - t| := by
  have : min (f s) (g s) - |s - t| ≤ min (f t) (g t) :=
    le_min (by linarith [hf s t, min_le_left (f s) (g s)])
      (by linarith [hg s t, min_le_right (f s) (g s)])
  linarith

lemma lip_const (c s t : ℝ) : c - c ≤ |s - t| := by
  rw [sub_self]; exact abs_nonneg _

lemma lip_clip {f : ℝ → ℝ} (hf : ∀ s t, f s - f t ≤ |s - t|) (wd s t : ℝ) :
    clip wd (f s) - clip wd (f t) ≤ |s - t| :=
  lip_max (f := fun _ => -wd) (g := fun x => min (f x) wd) (lip_const _)
    (lip_min (g := fun _ => wd) hf (lip_const _)) s t

lemma phi_ok (p : P) (D0 wd : ℝ) (α β : Bool) (w0 : 0 < wd) (wD : wd ≤ D0) :
    Phi p D0 wd (phi D0 wd α β) α β := by
  have cl : ∀ t, clip wd t ≤ wd ∧ -wd ≤ clip wd t := fun t =>
    ⟨max_le (by linarith) (min_le_right _ _), le_max_left _ _⟩
  have hi : ∀ t, wd ≤ t → clip wd t = wd := fun t h => by
    rw [clip, min_eq_right h, max_eq_right (by linarith)]
  have lo : ∀ t, t ≤ -wd → clip wd t = -wd := fun t h => by
    rw [clip, min_eq_left (by linarith), max_eq_left h]
  refine ⟨fun s t => ?_, fun D h => ?_, fun D h => ?_⟩
  · have i : ∀ s t : ℝ, id s - id t ≤ |s - t| := fun s t => le_abs_self _
    have m : ∀ s t : ℝ, (-s - D0 - wd) - (-t - D0 - wd) ≤ |s - t| := fun s t => by
      have := neg_le_abs (s - t)
      linarith
    have n : ∀ s t : ℝ, (D0 + wd - s) - (D0 + wd - t) ≤ |s - t| := fun s t => by
      have := neg_le_abs (s - t)
      linarith
    have a : ∀ s t : ℝ, (fun D => if α then clip wd (-D - D0 - wd) else -wd) s -
        (fun D => if α then clip wd (-D - D0 - wd) else -wd) t ≤ |s - t| := by
      intro s t
      cases α
      · exact lip_const _ _ _
      · exact lip_clip m wd s t
    have b : ∀ s t : ℝ, (fun D => if β then wd else clip wd (D0 + wd - D)) s -
        (fun D => if β then wd else clip wd (D0 + wd - D)) t ≤ |s - t| := by
      intro s t
      cases β
      · exact lip_clip n wd s t
      · exact lip_const _ _ _
    exact lip_min (lip_max (lip_clip i wd) a) b s t
  · have e1 : clip wd D = -wd := lo D (by linarith)
    have e2 : clip wd (-D - D0 - wd) = wd := hi _ (by linarith)
    have e3 : clip wd (D0 + wd - D) = wd := hi _ (by linarith)
    unfold phi
    rw [e1, e2, e3]
    cases α <;> cases β <;> simp [w0.le, neg_le_self w0.le]
  · have e1 : clip wd D = wd := hi D (by linarith)
    have e2 : clip wd (-D - D0 - wd) = -wd := lo _ (by linarith)
    have e3 : clip wd (D0 + wd - D) = -wd := lo _ (by linarith)
    unfold phi
    rw [e1, e2, e3]
    cases α <;> cases β <;> simp [w0.le, neg_le_self w0.le]

/-- `alpha = +1` iff `E4 > E3` and `E4 > 0`. -/
noncomputable def alpha (p : P) : Bool := decide (E3 p < E4 p ∧ 0 < E4 p)
/-- `beta = -1` iff `E1 > E2` and `E1 > 0`. -/
noncomputable def beta (p : P) : Bool := !decide (E2 p < E1 p ∧ 0 < E1 p)

lemma or4 (p : P) : Or4 p (alpha p) (beta p) := by
  unfold alpha beta
  refine ⟨fun h e => ?_, fun h e => ?_, fun h e => ?_, fun h e => ?_⟩
  · rw [decide_eq_false_iff_not] at h
    exact not_lt.1 fun c => h ⟨c, e⟩
  · exact (of_decide_eq_true h).1.le
  · rw [Bool.not_eq_true', decide_eq_false_iff_not] at h
    exact not_lt.1 fun c => h ⟨c, e⟩
  · rw [Bool.not_eq_false', decide_eq_true_iff] at h
    exact h.1.le

/-- `W**` with the concrete surface and orientations. -/
noncomputable def W2 (p : P) (D0 wd : ℝ) : Set (Fin 4 → ℝ) :=
  V p (phi D0 wd (alpha p) (beta p)) (alpha p) (beta p)

theorem stableW2 (W : Game p w) (H : G p D0 wd) : IsStable w (W2 p D0 wd) :=
  stable W H (phi_ok p D0 wd _ _ H.wd0 H.gwD) (or4 p)

/-! ## Near-equal type 13 -/

/-- The near-equal hypotheses; `c = v(de)`, `e` the perturbation. -/
structure Near (p : P) (a b c e wd : ℝ) : Prop where
  a0 : 0 < a
  a1 : a ≤ 1 / 15
  e0 : 0 ≤ e
  e1 : e ≤ a / 25
  b0 : 3 * a / 2 + 5 * e ≤ b
  b1 : b ≤ 1 / 4
  q : p.q = 1 - c
  cc : |c - a| ≤ e
  xv : |p.axv - a| ≤ e
  xy : |p.axy - a| ≤ e
  xu : |p.axu - a| ≤ e
  vy : |p.avy - a| ≤ e
  vu : |p.avu - a| ≤ e
  yu : |p.ayu - a| ≤ e
  h1 : |p.h1 - (b - c)| ≤ e
  h2 : |p.h2 - (b - c)| ≤ e
  r0 : |p.r0 - b| ≤ e
  r3 : |p.r3 - b| ≤ e
  w0 : c ≤ wd
  w1 : wd ≤ 27 * a / 25

theorem near_G {a b c e wd : ℝ} (N : Near p a b c e wd) : G p (1 / 4) wd := by
  obtain ⟨a0, a1, e0, e1, b0, b1, q, cc, xv, xy, xu, vy, vu, yu, h1, h2, r0, r3, w0, w1⟩ := N
  rw [abs_le] at cc xv xy xu vy vu yu h1 h2 r0 r3
  have g4a : |p.axv - p.axu| ≤ wd := by rw [abs_le]; constructor <;> linarith
  have g4b : |p.avy - p.ayu| ≤ wd := by rw [abs_le]; constructor <;> linarith
  have g4c : |p.h1 - p.h2| ≤ wd := by rw [abs_le]; constructor <;> linarith
  refine
    { h10 := by linarith, h20 := by linarith, wd0 := by linarith, gwD := by linarith,
      gwq := by linarith, g1 := by linarith
      g1a := by unfold E1; linarith
      g1b := by unfold E2; linarith
      g1c := by unfold E3; linarith
      g1d := by unfold E4; linarith
      g2a := by linarith, g2b := by linarith, g2c := by linarith, g2d := by linarith
      g3a := by linarith, g3b := by linarith, g3c := by linarith, g3d := by linarith
      g3e := by linarith, g3f := by linarith, g3g := by linarith, g3h := by linarith
      g4a := g4a, g4b := g4b, g4c := g4c
      g5a := by linarith, g5b := by linarith, g5c := by linarith, g5d := by linarith
      g6a := by linarith, g6b := by linarith, g6c := by linarith, g6d := by linarith
      g6e := by linarith, g6f := by linarith, g6g := by linarith, g6h := by linarith }

/-! ### A member with a wall -/

lemma mem_near : Near VNM.Walls.mem (1 / 20) (7 / 80) (1 / 20) (1 / 500) (1 / 20) := by
  constructor <;> norm_num [VNM.Walls.mem, abs_le]

theorem mem_stable2 : IsStable (VNM.Shape.game VNM.Walls.mem) (W2 VNM.Walls.mem (1 / 4) (1 / 20)) :=
  stableW2 (VNM.Shape.game_is _) (near_G mem_near)

theorem mem_wall2 : (![1 / 80, 71 / 2000, 1733 / 2000, 71 / 2000] : Fin 4 → ℝ) ∈
    W2 VNM.Walls.mem (1 / 4) (1 / 20) ∧
    ¬ Core VNM.Walls.mem ![1 / 80, 71 / 2000, 1733 / 2000, 71 / 2000] := by
  have al : alpha VNM.Walls.mem = false := by
    unfold alpha E3 E4
    rw [decide_eq_false_iff_not]
    norm_num [VNM.Walls.mem]
  refine ⟨?_, fun h => ?_⟩
  · unfold W2
    rw [al]
    refine mem_YW (mk_pay _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [VNM.Walls.mem]))
      (mk_pairs _ _ _ _ (by norm_num [VNM.Walls.mem]) (by norm_num [VNM.Walls.mem])
        (by norm_num [VNM.Walls.mem]) (by norm_num [VNM.Walls.mem])
        (by norm_num [VNM.Walls.mem]) (by norm_num [VNM.Walls.mem])) (Or.inl ⟨?_, ?_, ?_⟩)
    · show (71 / 2000 : ℝ) = VNM.Walls.mem.h2
      norm_num [VNM.Walls.mem]
    · show (71 / 2000 : ℝ) ≤ VNM.Walls.mem.h1
      norm_num [VNM.Walls.mem]
    · show VNM.Walls.mem.q - VNM.Walls.mem.r3 ≤ (1733 / 2000 : ℝ)
      norm_num [VNM.Walls.mem]
  · have : (1733 / 2000 : ℝ) ≤ VNM.Walls.mem.q - VNM.Walls.mem.r3 := h.2.2.2.1
    norm_num [VNM.Walls.mem] at this

end VNM.Walls3

#print axioms VNM.Walls3.internal
#print axioms VNM.Walls3.external
#print axioms VNM.Walls3.stable
#print axioms VNM.Walls3.stableW2
#print axioms VNM.Walls3.near_G
#print axioms VNM.Walls3.mem_stable2
#print axioms VNM.Walls3.mem_wall2
