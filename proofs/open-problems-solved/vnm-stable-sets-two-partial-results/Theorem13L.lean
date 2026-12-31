import Walls2
import Theorem13

/-!
EXISTENCE v51, Appendix J §13 (sha256 62929d50…), Theorem III: near-equal games of type 13, any pair
`{d,e}` of smallest worth, `d` gets `c = v{d,e}`, `e` gets `0`; `K ∪ L` is a stable set.

Two points differ from the text.
* The width may be any `wd` with `c < wd ≤ 27a/25` (the text's `wd ≤ a + 2ε` leaves no `wd` at `ε = 0`).
* §13.4 adds the slack `1 - z(T)` to `z_v`; if that lands on a point of the form of `L`, it is added
  to `z_u` instead (the text's "the new point is not in L" fails for `z_v < q/2`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

open Finset
open scoped Classical

namespace VNM.Type13L

open VNM.Shape VNM.Walls VNM.Walls2

variable {p : P} {a b c ε wd : ℝ} {φ : ℝ → ℝ} {α β : Bool}
variable {w H : Finset (Fin 4) → ℝ}

/-! ## The surface function -/

/-- What §13 uses of `φ` besides `Phi`. -/
structure Phi13 (φ : ℝ → ℝ) (wd : ℝ) : Prop where
  bd : ∀ D, -wd ≤ φ D ∧ φ D ≤ wd
  zero : φ 0 = 0
  hi : ∀ D, wd ≤ D → D ≤ 1 / 4 → φ D = wd
  lo : ∀ D, -(1 / 4) ≤ D → D ≤ -wd → φ D = -wd

lemma Phi13.sg (F : Phi13 φ wd) : Phi13 (fun t => -φ (-t)) wd := by
  refine ⟨fun D => ?_, by simp [F.zero], fun D h h' => ?_, fun D h h' => ?_⟩
  · have := F.bd (-D)
    constructor <;> linarith [this.1, this.2]
  · show -φ (-D) = wd
    rw [F.lo (-D) (by linarith) (by linarith), neg_neg]
  · show -φ (-D) = -wd
    rw [F.hi (-D) (by linarith) (by linarith)]

lemma phi13 (w0 : 0 < wd) (wD : wd ≤ 1 / 4) (α β : Bool) : Phi13 (phi (1 / 4) wd α β) wd := by
  have cl : ∀ t, -wd ≤ clip wd t ∧ clip wd t ≤ wd := fun t =>
    ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hi : ∀ t, wd ≤ t → clip wd t = wd := fun t h => by
    rw [clip, min_eq_right h, max_eq_right (by linarith)]
  have lo : ∀ t, t ≤ -wd → clip wd t = -wd := fun t h => by
    rw [clip, min_eq_left (by linarith), max_eq_left h]
  have mid : clip wd 0 = 0 := by
    rw [clip, min_eq_left w0.le, max_eq_right (by linarith)]
  have low : ∀ D, -wd ≤ (if α then clip wd (-D - 1 / 4 - wd) else -wd) ∧
      (if α then clip wd (-D - 1 / 4 - wd) else -wd) ≤ wd := fun D => by
    cases α
    · exact ⟨le_rfl, by simp; linarith⟩
    · exact cl _
  have up : ∀ D, -wd ≤ (if β then wd else clip wd (1 / 4 + wd - D)) ∧
      (if β then wd else clip wd (1 / 4 + wd - D)) ≤ wd := fun D => by
    cases β
    · exact cl _
    · exact ⟨by simp; linarith, le_rfl⟩
  refine ⟨fun D => ⟨?_, ?_⟩, ?_, fun D h h' => ?_, fun D h h' => ?_⟩
  · exact le_min ((cl D).1.trans (le_max_left _ _)) (up D).1
  · exact (min_le_right _ _).trans (up D).2
  · have e1 : (if α then clip wd (-0 - 1 / 4 - wd) else -wd) = -wd := by
      cases α
      · rfl
      · exact lo _ (by linarith)
    have e2 : (if β then wd else clip wd (1 / 4 + wd - 0)) = wd := by
      cases β
      · exact hi _ (by linarith)
      · rfl
    unfold phi
    rw [e1, e2, mid, max_eq_left (by linarith), min_eq_left w0.le]
  · have e2 : (if β then wd else clip wd (1 / 4 + wd - D)) = wd := by
      cases β
      · exact hi _ (by linarith)
      · rfl
    unfold phi
    rw [e2, hi D h, max_eq_left (low D).2, min_self]
  · have e1 : (if α then clip wd (-D - 1 / 4 - wd) else -wd) = -wd := by
      cases α
      · rfl
      · exact lo _ (by linarith)
    unfold phi
    rw [e1, lo D h', max_self, min_eq_left (up D).1]

lemma abs_phi (F : Phi p (1 / 4) wd φ α β) (F' : Phi13 φ wd) (D : ℝ) :
    -|D| ≤ φ D ∧ φ D ≤ |D| := by
  have h1 := F.lip D 0
  have h2 := F.lip 0 D
  rw [F'.zero, sub_zero] at h1
  rw [F'.zero, zero_sub, zero_sub, abs_neg] at h2
  rw [sub_zero] at h1
  constructor <;> linarith

lemma cont_phi (F : Phi p (1 / 4) wd φ α β) : Continuous φ := by
  have : LipschitzWith 1 φ := by
    refine LipschitzWith.of_le_add (fun s t => ?_)
    have := F.lip s t
    rw [Real.dist_eq]
    linarith
  exact this.continuous

/-! ## Numbers and bounds -/

/-- The worth condition B at payment `c`: `h1 + h2 ≥ a_vu + max (0, E1, E2, E3, E4)`. -/
def WorthB (p : P) : Prop :=
  p.avu + max 0 (max (max (E1 p) (E2 p)) (max (E3 p) (E4 p))) ≤ p.h1 + p.h2

/-- `Walls2.Near` with the lower bound `b ≥ 3a/2 + 5e` replaced by condition B. -/
structure NearB (p : P) (a b c e wd : ℝ) : Prop where
  a0 : 0 < a
  a1 : a ≤ 1 / 15
  e0 : 0 ≤ e
  e1 : e ≤ a / 25
  wB : WorthB p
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

lemma WorthB.le {p : P} (B : WorthB p) : p.avu ≤ p.h1 + p.h2 ∧ p.avu + E1 p ≤ p.h1 + p.h2 ∧
    p.avu + E2 p ≤ p.h1 + p.h2 ∧ p.avu + E3 p ≤ p.h1 + p.h2 ∧ p.avu + E4 p ≤ p.h1 + p.h2 := by
  unfold WorthB at B
  set m := max 0 (max (max (E1 p) (E2 p)) (max (E3 p) (E4 p))) with hm
  have m0 : 0 ≤ m := le_max_left _ _
  have m' : max (max (E1 p) (E2 p)) (max (E3 p) (E4 p)) ≤ m := le_max_right _ _
  simp only [max_le_iff] at m'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith [m'.1.1, m'.1.2, m'.2.1, m'.2.2]

/-- Condition B gives lower bounds on the caps and on `b`. -/
lemma NearB.low {p : P} {a b c e wd : ℝ} (N : NearB p a b c e wd) :
    a / 2 - 3 * e / 2 ≤ p.h1 ∧ a / 2 - 3 * e / 2 ≤ p.h2 ∧ 3 * a / 2 - 7 * e / 2 ≤ b := by
  have B := N.wB.le.1
  have cc := abs_le.1 N.cc
  have vu := abs_le.1 N.vu
  have h1 := abs_le.1 N.h1
  have h2 := abs_le.1 N.h2
  refine ⟨by linarith, by linarith, by linarith⟩

/-- G1–G6 of §10 from condition B. -/
theorem near_GB {p : P} {a b c e wd : ℝ} (N : NearB p a b c e wd) : Walls2.G p (1 / 4) wd := by
  obtain ⟨g1, g1a, g1b, g1c, g1d⟩ := N.wB.le
  obtain ⟨l1, l2, lb⟩ := N.low
  obtain ⟨a0, a1, e0, e1, _, b1, q, cc, xv, xy, xu, vy, vu, yu, h1, h2, r0, r3, w0, w1⟩ := N
  rw [abs_le] at cc xv xy xu vy vu yu h1 h2 r0 r3
  have g4a : |p.axv - p.axu| ≤ wd := by rw [abs_le]; constructor <;> linarith
  have g4b : |p.avy - p.ayu| ≤ wd := by rw [abs_le]; constructor <;> linarith
  have g4c : |p.h1 - p.h2| ≤ wd := by rw [abs_le]; constructor <;> linarith
  have E3' : E3 p = p.r3 - p.axv - p.h2 := rfl
  have E4' : E4 p = p.r3 - p.axu - p.h1 := rfl
  have E1' : E1 p = p.r0 - p.avy - p.h2 := rfl
  have E2' : E2 p = p.r0 - p.ayu - p.h1 := rfl
  exact
    { h10 := by linarith, h20 := by linarith, wd0 := by linarith, gwD := by linarith,
      gwq := by linarith, g1 := g1, g1a := g1a, g1b := g1b, g1c := g1c, g1d := g1d,
      g2a := by linarith, g2b := by linarith, g2c := by linarith, g2d := by linarith,
      g3a := by linarith, g3b := by linarith, g3c := by linarith, g3d := by linarith,
      g3e := by linarith, g3f := by linarith, g3g := by linarith, g3h := by linarith,
      g4a := g4a, g4b := g4b, g4c := g4c,
      g5a := by linarith, g5b := by linarith, g5c := by linarith, g5d := by linarith,
      g6a := by linarith, g6b := by linarith, g6c := by linarith, g6d := by linarith,
      g6e := by linarith, g6f := by linarith, g6g := by linarith, g6h := by linarith }

/-- The old bound `b ≥ 3a/2 + 5e` implies condition B (so the old theorems are special cases). -/
lemma worthB_of_bound {p : P} {a b c e wd : ℝ} (N : Walls2.Near p a b c e wd) : WorthB p := by
  obtain ⟨a0, a1, e0, e1, b0, b1, q, cc, xv, xy, xu, vy, vu, yu, h1, h2, r0, r3, w0, w1⟩ := N
  rw [abs_le] at cc xv xy xu vy vu yu h1 h2 r0 r3
  unfold WorthB E1 E2 E3 E4
  have : max 0 (max (max (p.r0 - p.avy - p.h2) (p.r0 - p.ayu - p.h1))
      (max (p.r3 - p.axv - p.h2) (p.r3 - p.axu - p.h1))) ≤ p.h1 + p.h2 - p.avu := by
    simp only [max_le_iff]
    refine ⟨by linarith, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  linarith

/-- Near equality, condition B, `c ≤ a_XY` and `c < wd`. -/
structure Num (p : P) (a b c ε wd : ℝ) : Prop extends NearB p a b c ε wd where
  cw : c < wd
  cxy : c ≤ p.axy

/-- Bounds on `H(P)`, the most that `P` can give, alone or with the help of `d`. -/
structure Bnd (p : P) (a b ε : ℝ) (w H : Finset (Fin 4) → ℝ) : Prop where
  ge : ∀ S, w S ≤ H S
  s03 : p.q - (b + ε) ≤ H {0, 3}
  s12 : p.q - (b + ε) ≤ H {1, 2}
  s13 : p.q - (b + ε) ≤ H {1, 3}
  t013 : p.q - (a + ε) ≤ H {0, 1, 3}
  t123 : p.q - (a + ε) ≤ H {1, 2, 3}

def M (a b ε : ℝ) : ℝ := max (a + ε) (b - a + 2 * ε)

/-- Plain linear facts. -/
structure Facts (p : P) (a b c ε wd : ℝ) : Prop where
  a0 : 0 < a
  a1 : a ≤ 1 / 15
  e0 : 0 ≤ ε
  e1 : ε ≤ a / 25
  b0 : 3 * a / 2 - 7 * ε / 2 ≤ b
  hl1 : a / 2 - 3 * ε / 2 ≤ p.h1
  hl2 : a / 2 - 3 * ε / 2 ≤ p.h2
  b1 : b ≤ 1 / 4
  q : p.q = 1 - c
  cl : a - ε ≤ c
  cu : c ≤ a + ε
  xv : a - ε ≤ p.axv ∧ p.axv ≤ a + ε
  xy : a - ε ≤ p.axy ∧ p.axy ≤ a + ε
  xu : a - ε ≤ p.axu ∧ p.axu ≤ a + ε
  vy : a - ε ≤ p.avy ∧ p.avy ≤ a + ε
  vu : a - ε ≤ p.avu ∧ p.avu ≤ a + ε
  yu : a - ε ≤ p.ayu ∧ p.ayu ≤ a + ε
  h1 : b - c - ε ≤ p.h1 ∧ p.h1 ≤ b - c + ε
  h2 : b - c - ε ≤ p.h2 ∧ p.h2 ≤ b - c + ε
  r0 : b - ε ≤ p.r0 ∧ p.r0 ≤ b + ε
  r3 : b - ε ≤ p.r3 ∧ p.r3 ≤ b + ε
  cw : c < wd
  w1 : wd ≤ 27 * a / 25
  cxy : c ≤ p.axy

lemma Num.facts (N : Num p a b c ε wd) : Facts p a b c ε wd := by
  have i : ∀ x y : ℝ, |x - y| ≤ ε → y - ε ≤ x ∧ x ≤ y + ε := fun x y h => by
    rw [abs_le] at h
    constructor <;> linarith [h.1, h.2]
  exact ⟨N.a0, N.a1, N.e0, N.e1, N.low.2.2, N.low.1, N.low.2.1, N.b1, N.q, (i _ _ N.cc).1, (i _ _ N.cc).2, i _ _ N.xv,
    i _ _ N.xy, i _ _ N.xu, i _ _ N.vy, i _ _ N.vu, i _ _ N.yu, i _ _ N.h1, i _ _ N.h2,
    i _ _ N.r0, i _ _ N.r3, N.cw, N.w1, N.cxy⟩

/-! ## The symmetry `X ↔ Y`, `u ↔ v` -/

lemma V_sg {x : Fin 4 → ℝ} (hx : x ∈ V p φ α β) :
    (x ∘ sg) ∈ V (VNM.Shape.sw p) (fun t => -φ (-t)) (!β) (!α) := by
  have h := V_xy (V_uv hx)
  have e : (x ∘ τ) ∘ ρ = x ∘ sg := by funext i; fin_cases i <;> rfl
  rw [e] at h
  exact h

lemma Num.sg (N : Num p a b c ε wd) : Num (VNM.Shape.sw p) a b c ε wd :=
  { a0 := N.a0, a1 := N.a1, e0 := N.e0, e1 := N.e1, wB := by
      have B := N.wB
      unfold WorthB at B ⊢
      have e : max (max (E1 (VNM.Shape.sw p)) (E2 (VNM.Shape.sw p)))
          (max (E3 (VNM.Shape.sw p)) (E4 (VNM.Shape.sw p)))
          = max (max (E1 p) (E2 p)) (max (E3 p) (E4 p)) := by
        have h1 : E1 (VNM.Shape.sw p) = E4 p := rfl
        have h2 : E2 (VNM.Shape.sw p) = E3 p := rfl
        have h3 : E3 (VNM.Shape.sw p) = E2 p := rfl
        have h4 : E4 (VNM.Shape.sw p) = E1 p := rfl
        rw [h1, h2, h3, h4, max_comm (E4 p), max_comm (E2 p), max_comm (max (E3 p) (E4 p))]
      rw [e]
      show p.avu + _ ≤ p.h2 + p.h1
      linarith
    b1 := N.b1, q := N.q, cc := N.cc,
    xv := N.yu, xy := N.xy, xu := N.vy, vy := N.xu, vu := N.vu, yu := N.xv, h1 := N.h2,
    h2 := N.h1, r0 := N.r3, r3 := N.r0, w0 := N.w0, w1 := N.w1, cw := N.cw, cxy := N.cxy }

lemma Game_sg (W : Game p w) : Game (VNM.Shape.sw p) (fun S => w (S.image sg)) := by
  have im : ∀ S T : Finset (Fin 4), S.image sg = T → w (S.image sg) = w T := fun S T e => by
    rw [e]
  constructor
  case single =>
    intro i
    show w (({i} : Finset (Fin 4)).image sg) = 0
    rw [image_singleton]; exact W.single _
  case all => show w (univ.image sg) = p.q; rw [im univ univ (by decide)]; exact W.all
  case xv => show w (({0, 1} : Finset (Fin 4)).image sg) = p.ayu; rw [im _ {2, 3} (by decide)]; exact W.yu
  case xy => show w (({0, 2} : Finset (Fin 4)).image sg) = p.axy; rw [im _ {0, 2} (by decide)]; exact W.xy
  case xu => show w (({0, 3} : Finset (Fin 4)).image sg) = p.avy; rw [im _ {1, 2} (by decide)]; exact W.vy
  case vy => show w (({1, 2} : Finset (Fin 4)).image sg) = p.axu; rw [im _ {0, 3} (by decide)]; exact W.xu
  case vu => show w (({1, 3} : Finset (Fin 4)).image sg) = p.avu; rw [im _ {1, 3} (by decide)]; exact W.vu
  case yu => show w (({2, 3} : Finset (Fin 4)).image sg) = p.axv; rw [im _ {0, 1} (by decide)]; exact W.xv
  case tu => show w (({0, 1, 2} : Finset (Fin 4)).image sg) = p.q - p.h1; rw [im _ {0, 2, 3} (by decide)]; exact W.tv
  case tv => show w (({0, 2, 3} : Finset (Fin 4)).image sg) = p.q - p.h2; rw [im _ {0, 1, 2} (by decide)]; exact W.tu
  case tx => show w (({1, 2, 3} : Finset (Fin 4)).image sg) = p.r3; rw [im _ {0, 1, 3} (by decide)]; exact W.ty
  case ty => show w (({0, 1, 3} : Finset (Fin 4)).image sg) = p.r0; rw [im _ {1, 2, 3} (by decide)]; exact W.tx

lemma Bnd.sg (B : Bnd p a b ε w H) :
    Bnd (VNM.Shape.sw p) a b ε (fun S => w (S.image VNM.Shape.sg)) (fun S => H (S.image VNM.Shape.sg)) := by
  have im : ∀ S T : Finset (Fin 4), S.image VNM.Shape.sg = T → H (S.image VNM.Shape.sg) = H T := fun S T e => by
    rw [e]
  refine ⟨fun S => B.ge _, ?_, ?_, ?_, ?_, ?_⟩
  · show p.q - (b + ε) ≤ H (({0, 3} : Finset (Fin 4)).image VNM.Shape.sg)
    rw [im _ {1, 2} (by decide)]; exact B.s12
  · show p.q - (b + ε) ≤ H (({1, 2} : Finset (Fin 4)).image VNM.Shape.sg)
    rw [im _ {0, 3} (by decide)]; exact B.s03
  · show p.q - (b + ε) ≤ H (({1, 3} : Finset (Fin 4)).image VNM.Shape.sg)
    rw [im _ {1, 3} (by decide)]; exact B.s13
  · show p.q - (a + ε) ≤ H (({0, 1, 3} : Finset (Fin 4)).image VNM.Shape.sg)
    rw [im _ {1, 2, 3} (by decide)]; exact B.t123
  · show p.q - (a + ε) ≤ H (({1, 2, 3} : Finset (Fin 4)).image VNM.Shape.sg)
    rw [im _ {0, 1, 3} (by decide)]; exact B.t013

/-! ## Domination with help -/

/-- Some point of `W**` beats `z` on a set `P` within `H P`. -/
def Good (p : P) (φ : ℝ → ℝ) (α β : Bool) (H : Finset (Fin 4) → ℝ) (z : Fin 4 → ℝ) : Prop :=
  ∃ y ∈ V p φ α β, ∃ P : Finset (Fin 4), P.Nonempty ∧ (∀ i ∈ P, z i < y i) ∧ ∑ i ∈ P, y i ≤ H P

lemma good1 {y z : Fin 4 → ℝ} (hy : y ∈ V p φ α β) (i : Fin 4) (h : z i < y i)
    (le : y i ≤ H {i}) : Good p φ α β H z :=
  ⟨y, hy, {i}, singleton_nonempty _, fun k hk => by rw [mem_singleton.1 hk]; exact h,
    by rw [sum_singleton]; exact le⟩

lemma good2 {y z : Fin 4 → ℝ} (hy : y ∈ V p φ α β) (i j : Fin 4) (ij : i ≠ j) (h : z i < y i)
    (h' : z j < y j) (le : y i + y j ≤ H {i, j}) : Good p φ α β H z := by
  refine ⟨y, hy, {i, j}, insert_nonempty _ _, fun k hk => ?_, by rw [sum_pair ij]; exact le⟩
  rcases mem_insert.1 hk with e | e
  · rw [e]; exact h
  · rw [mem_singleton.1 e]; exact h'

lemma good_dm (B : Bnd p a b ε w H) {z : Fin 4 → ℝ} (d : Dm p φ α β w z) : Good p φ α β H z := by
  obtain ⟨y, hy, S, ne, le, lt⟩ := d
  exact ⟨y, hy, S, ne, lt, le.trans (B.ge S)⟩

lemma good_cl (B : Bnd p a b ε w H) {z : Fin 4 → ℝ} (d : Cl p φ α β w z) (np : ¬ Pairs p z)
    (G : Walls2.G p (1 / 4) wd) : Good p φ α β H z := by
  rcases d with d | d
  · exact good_dm B d
  · exact (np (pairs_of G d)).elim

lemma good_sg {z : Fin 4 → ℝ}
    (h : Good (VNM.Shape.sw p) (fun t => -φ (-t)) (!β) (!α) (fun S => H (S.image sg)) (z ∘ sg)) :
    Good p φ α β H z := by
  obtain ⟨y, hy, P, ne, lt, le⟩ := h
  have back : (y ∘ sg) ∈ V p φ α β := by
    have := V_sg hy
    simp only [neg_neg, Bool.not_not] at this
    exact this
  have tt : ∀ i, sg (sg i) = i := by decide
  refine ⟨y ∘ sg, back, P.image sg, ne.image _, fun i hi => ?_, ?_⟩
  · obtain ⟨j, hj, rfl⟩ := mem_image.1 hi
    show z (sg j) < y (sg (sg j))
    rw [tt]; exact lt j hj
  · have inj : Set.InjOn sg P := fun a _ b _ e => by
      have i : Function.Injective sg := by decide
      exact i e
    rw [sum_image inj]
    simp only [Function.comp, tt]
    exact le

lemma good_mono {z z' : Fin 4 → ℝ} (h : ∀ i, z i ≤ z' i) (g : Good p φ α β H z') :
    Good p φ α β H z := by
  obtain ⟨y, hy, P, ne, lt, le⟩ := g
  exact ⟨y, hy, P, ne, fun i hi => (h i).trans_lt (lt i hi), le⟩

/-! ## Violated pairs -/

/-- The point `(A, q/2 - A, A, q/2 - A)` with `A = 27a/25`. -/
lemma center (N : Num p a b c ε wd) (G : Walls2.G p (1 / 4) wd) (F' : Phi13 φ wd) :
    ![27 * a / 25, p.q / 2 - 27 * a / 25, 27 * a / 25, p.q / 2 - 27 * a / 25] ∈ V p φ α β := by
  have f := N.facts
  obtain ⟨a0, a1, e0, e1, b0, hl1, hl2, b1, q, cl, cu, xv, xy, xu, vy, vu, yu, h1, h2, r0, r3, cw, w1,
    cxy⟩ := f
  set A := 27 * a / 25 with hA
  obtain ⟨u, eu, l, r, mem⟩ := surfAt (φ := φ) (α := α) (β := β) G A A
    (max (max (p.axu - A) (p.ayu - A)) p.h2) (max (max (p.axv - A) (p.avy - A)) p.h1)
    (by linarith) (by linarith) (by linarith [xy.2]) rfl rfl (by
      have m1 : max (max (p.axu - A) (p.ayu - A)) p.h2 ≤ p.q / 4 :=
        max_le (max_le (by linarith [G.g3c]) (by linarith [G.g3f])) G.g3h
      have m2 : max (max (p.axv - A) (p.avy - A)) p.h1 ≤ p.q / 4 :=
        max_le (max_le (by linarith [G.g3a]) (by linarith [G.g3d])) G.g3g
      linarith)
  have eu' : u = p.q / 2 - A := by
    rw [eu, sub_self, F'.zero, add_zero]
    have m1 : max (max (p.axu - A) (p.ayu - A)) p.h2 ≤ p.q / 2 - A :=
      max_le (max_le (by linarith [xu.2]) (by linarith [yu.2])) (by linarith [h2.2])
    have m2 : max (max (p.axv - A) (p.avy - A)) p.h1 ≤ p.q / 2 - A :=
      max_le (max_le (by linarith [xv.2]) (by linarith [vy.2])) (by linarith [h1.2])
    rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    ring
  have ev : p.q - A - A - u = p.q / 2 - A := by rw [eu']; ring
  rw [ev, eu'] at mem
  exact mem

lemma violXv (N : Num p a b c ε wd) (W : Game p w) (B : Bnd p a b ε w H)
    (G : Walls2.G p (1 / 4) wd) (F : Phi p (1 / 4) wd φ α β) (F' : Phi13 φ wd) (O : Or4 p α β)
    {z : Fin 4 → ℝ} (nz : ∀ i, 0 ≤ z i) (tot : z 0 + z 1 + z 2 + z 3 = 1)
    (viol : z 0 + z 1 < p.axv) : Good p φ α β H z := by
  cases α
  · exact good_dm B (pXv0 W G nz viol)
  have nzt : ∀ i, 0 ≤ (z ∘ τ) i := fun i => nz _
  have npz : ¬ Pairs p z := fun h => by linarith [h.1]
  by_cases res : 0 < E4 (suv p) ∧ (suv p).axu - (suv p).h2 ≤ (z ∘ τ) 0 ∧
      (suv p).axu - (z ∘ τ) 3 ≤
        (suv p).r3 - (suv p).h1 - (suv p).h2 - E4 (suv p) / 2
  swap
  · refine good_cl B (Cl_uv W (fun w' W' => ?_)) npz G
    exact pXu0a W' G.uv F.uv O.uv nzt viol res
  have e1 : (0 : ℝ) < E3 p := res.1
  have e2 : p.axv - p.h1 ≤ z 0 := res.2.1
  have e3 : p.axv - z 1 ≤ p.r3 - p.h2 - p.h1 - E3 p / 2 := res.2.2
  have E3v : E3 p = p.r3 - p.axv - p.h2 := rfl
  have f := N.facts
  obtain ⟨a0, a1, e0, ee, b0, hl1, hl2, b1, q, cl, cu, xv, xy, xu, vy, vu, yu, h1, h2, r0, r3, cw, w1,
    cxy⟩ := f
  have n0 := nz 0
  have n1 := nz 1
  have n2 := nz 2
  have n3 := nz 3
  set A := 27 * a / 25 with hA
  by_cases low : z 2 < p.q - p.h1 - p.h2 - A
  · obtain ⟨Y, y1, y2⟩ : ∃ Y, max (z 2) A < Y ∧ Y < p.q - p.h1 - p.h2 :=
      exists_between (max_lt (by linarith [h1.2, h2.2]) (by linarith [h1.2, h2.2]))
    obtain ⟨Y', y3, y4⟩ : ∃ Y', max (z 2) A < Y' ∧ Y' < p.q - p.h1 - p.h2 - A := by
      refine exists_between (max_lt low ?_)
      linarith [h1.2, h2.2]
    have yz := lt_of_le_of_lt (le_max_left _ _) y3
    have yA := lt_of_le_of_lt (le_max_right _ _) y3
    set X := p.q - p.h1 - p.h2 - Y' with hX
    have XA : A < X := by rw [hX]; linarith
    have pay : Pay p ![X, p.h1, Y', p.h2] := mk_pay _ _ _ _ (by linarith) G.h10 (by linarith)
      G.h20 (by rw [hX]; ring)
    have pr : Pairs p ![X, p.h1, Y', p.h2] := mk_pairs _ _ _ _ (by linarith [xv.2, G.h10])
      (by linarith [xy.2]) (by linarith [xu.2, G.h20]) (by linarith [vy.2, G.h10])
      (by linarith [G.g1]) (by linarith [yu.2, G.h20])
    have mem : ![X, p.h1, Y', p.h2] ∈ V p φ true β :=
      mem_core pay le_rfl le_rfl (by rw [hX]; linarith [r0.2, h1.1, h2.1])
        (by linarith [h1.1, h2.1, r3.2]) pr
    have z1h : z 1 < p.h1 := by linarith
    refine good_dm B (by3 mem 0 1 2 (by decide) (by decide) (by decide)
      (show z 0 < X by linarith [xv.2]) (show z 1 < p.h1 from z1h) (show z 2 < Y' from yz) ?_)
    rw [W.tu]
    show X + p.h1 + Y' ≤ p.q - p.h2
    rw [hX]; linarith
  rw [not_lt] at low
  have z1lo : p.h1 - E3 p / 2 ≤ z 1 := by rw [E3v] at e3 ⊢; linarith
  have z3hi : z 3 ≤ c + p.h2 + A + E3 p / 2 := by linarith
  have E3le : E3 p ≤ 4 * ε := by rw [E3v]; linarith [r3.2, xv.1, h2.1]
  obtain ⟨x, x1, x2⟩ : ∃ x, z 0 < x ∧ x < p.axv - z 1 := exists_between (by linarith)
  have xa : x ≤ a + ε := by linarith [xv.2]
  have x0 : 0 ≤ x := by linarith
  have phib := F'.bd (x - A)
  obtain ⟨u, eu, l, r, mem⟩ := surfAt (φ := φ) (α := true) (β := β) G x A
    (max (max (p.axu - x) (p.ayu - A)) p.h2) (max (max (p.axv - x) (p.avy - A)) p.h1)
    x0 (by linarith) (by linarith [xy.2]) rfl rfl (by
      have m1 : max (max (p.axu - x) (p.ayu - A)) p.h2 ≤ p.q / 4 :=
        max_le (max_le (by linarith [G.g3c]) (by linarith [G.g3f])) G.g3h
      have m2 : max (max (p.axv - x) (p.avy - A)) p.h1 ≤ p.q / 4 :=
        max_le (max_le (by linarith [G.g3a]) (by linarith [G.g3d])) G.g3g
      linarith)
  set R := p.q - x - A with hR
  have m1 : max (max (p.axu - x) (p.ayu - A)) p.h2 ≤ (R - wd) / 2 :=
    max_le (max_le (by linarith [xu.2]) (by linarith [yu.2])) (by linarith [h2.2])
  have m2 : max (max (p.axv - x) (p.avy - A)) p.h1 ≤ (R - wd) / 2 :=
    max_le (max_le (by linarith [xv.2]) (by linarith [vy.2])) (by linarith [h1.2])
  have eu' : u = (R + φ (x - A)) / 2 := by
    rw [eu, min_eq_left (by linarith [phib.2]), max_eq_right (by linarith [phib.1])]
  have big3 : z 3 < u := by rw [eu']; linarith [phib.1, h2.2]
  have big1 : z 1 < R - u := by
    have : z 1 ≤ p.h1 := by linarith
    rw [eu']; linarith [phib.2, h1.2]
  refine ⟨_, mem, {0, 1, 3}, insert_nonempty _ _, fun k hk => ?_, ?_⟩
  · rcases mem_insert.1 hk with e | hk
    · rw [e]; exact x1
    rcases mem_insert.1 hk with e | hk
    · rw [e]; exact big1
    · rw [mem_singleton.1 hk]; exact big3
  · rw [sum_insert (by decide), sum_pair (by decide)]
    refine le_trans ?_ B.t013
    show x + ((R - u) + u) ≤ p.q - (a + ε)
    linarith

lemma violated (N : Num p a b c ε wd) (W : Game p w) (B : Bnd p a b ε w H)
    (G : Walls2.G p (1 / 4) wd) (F : Phi p (1 / 4) wd φ α β) (F' : Phi13 φ wd) (O : Or4 p α β)
    {z : Fin 4 → ℝ} (nz : ∀ i, 0 ≤ z i) (tot : z 0 + z 1 + z 2 + z 3 = 1)
    (viol : ¬ Pairs p z) : Good p φ α β H z := by
  have f := N.facts
  obtain ⟨a0, a1, e0, e1, b0, hl1, hl2, b1, q, cl, cu, xv, xy, xu, vy, vu, yu, h1, h2, r0, r3, cw, w1,
    cxy⟩ := f
  have n0 := nz 0
  have n1 := nz 1
  have n2 := nz 2
  have n3 := nz 3
  by_cases h01 : z 0 + z 1 < p.axv
  · exact violXv N W B G F F' O nz tot h01
  by_cases h23 : z 2 + z 3 < p.ayu
  · refine good_sg (violXv N.sg (Game_sg W) B.sg G.uv.xy F.uv.xy F'.sg O.uv.xy
      (z := z ∘ sg) (fun i => nz _) ?_ h23)
    show z 2 + z 3 + z 0 + z 1 = 1
    linarith
  by_cases h02 : z 0 + z 2 < p.axy
  · exact good_dm B (pXY W G nz h02)
  by_cases h13 : z 1 + z 3 < p.avu
  · exact good_dm B (pvu W G nz h13)
  have mem := center (α := α) (β := β) N G F'
  by_cases h03 : z 0 + z 3 < p.axu
  · refine good2 mem 0 3 (by decide) (show z 0 < 27 * a / 25 by linarith [xu.2])
      (show z 3 < p.q / 2 - 27 * a / 25 by linarith [xu.2]) (le_trans ?_ B.s03)
    show 27 * a / 25 + (p.q / 2 - 27 * a / 25) ≤ p.q - (b + ε)
    linarith
  by_cases h12 : z 1 + z 2 < p.avy
  · refine good2 mem 1 2 (by decide) (show z 1 < p.q / 2 - 27 * a / 25 by linarith [vy.2])
      (show z 2 < 27 * a / 25 by linarith [vy.2]) (le_trans ?_ B.s12)
    show p.q / 2 - 27 * a / 25 + 27 * a / 25 ≤ p.q - (b + ε)
    linarith
  exact (viol ⟨not_lt.1 h01, not_lt.1 h02, not_lt.1 h03, not_lt.1 h12, not_lt.1 h13,
    not_lt.1 h23⟩).elim

/-! ## All pairs hold -/

/-- The point through `d ∪ Xu`. -/
lemma ptXu (N : Num p a b c ε wd) (W : Game p w) (B : Bnd p a b ε w H)
    (G : Walls2.G p (1 / 4) wd) (F : Phi p (1 / 4) wd φ α β) (F' : Phi13 φ wd)
    {z : Fin 4 → ℝ} (X0 T : ℝ) (zX : z 0 ≤ X0) (mX : p.axy ≤ X0) (wX : wd ≤ X0)
    (zT : z 3 ≤ T) (MT : M a b ε ≤ T) (al : X0 + T < p.q - (b + ε))
    (be : T < (p.q - X0 + φ X0) / 2) : Good p φ α β H z := by
  have f := N.facts
  obtain ⟨a0, a1, e0, e1, b0, hl1, hl2, b1, q, cl, cu, xv, xy, xu, vy, vu, yu, h1, h2, r0, r3, cw, w1,
    cxy⟩ := f
  have M1 : a + ε ≤ M a b ε := le_max_left _ _
  have M2 : b - a + 2 * ε ≤ M a b ε := le_max_right _ _
  have Mb : M a b ε ≤ b + ε := max_le (by linarith) (by linarith)
  -- a point `x` just above `X0`
  obtain ⟨δ, δ0, d1, d2⟩ : ∃ δ, 0 < δ ∧ δ < p.q - (b + ε) - X0 - T ∧
      δ < (p.q - X0 + φ X0) / 2 - T := by
    obtain ⟨δ, h, h'⟩ := exists_between (show (0 : ℝ) <
        min (p.q - (b + ε) - X0 - T) ((p.q - X0 + φ X0) / 2 - T) from
      lt_min (by linarith) (by linarith))
    exact ⟨δ, h, h'.trans_le (min_le_left _ _), h'.trans_le (min_le_right _ _)⟩
  set x := X0 + δ / 4 with hx
  have x0 : 0 ≤ x := by rw [hx]; linarith [G.wd0]
  have g0 : T + δ / 2 < (p.q - x + φ x) / 2 := by
    have := F.lip X0 x
    rw [show X0 - x = -(δ / 4) by rw [hx]; ring, abs_neg, abs_of_pos (by linarith)] at this
    rw [hx] at this ⊢
    linarith
  obtain ⟨t, t1, t2⟩ : ∃ t, T < t ∧ t < T + δ / 2 := exists_between (by linarith)
  set L : ℝ → ℝ := fun Y => max (max (p.axu - x) (p.ayu - Y)) p.h2 with hL
  set K : ℝ → ℝ := fun Y => max (max (p.axv - x) (p.avy - Y)) p.h1 with hK
  set U : ℝ → ℝ := fun Y => max (L Y) (min ((p.q - x - Y + φ (x - Y)) / 2) (p.q - x - Y - K Y))
    with hU
  have Lt : ∀ Y, 0 ≤ Y → L Y ≤ M a b ε := fun Y Y0 =>
    max_le (max_le (by linarith [xu.2]) (by linarith [yu.2])) (by linarith [h2.2])
  have Kt : ∀ Y, 0 ≤ Y → K Y ≤ M a b ε := fun Y Y0 =>
    max_le (max_le (by linarith [xv.2]) (by linarith [vy.2])) (by linarith [h1.2])
  have cont : Continuous U := by
    have c := cont_phi F
    have cL : Continuous L :=
      (continuous_const.max (continuous_const.sub continuous_id)).max continuous_const
    have cK : Continuous K :=
      (continuous_const.max (continuous_const.sub continuous_id)).max continuous_const
    exact cL.max ((((continuous_const.sub continuous_id).add
      (c.comp (continuous_const.sub continuous_id))).div_const 2).min
      ((continuous_const.sub continuous_id).sub cK))
  have U0 : t < U 0 := by
    have k := Kt 0 le_rfl
    refine lt_of_lt_of_le (lt_min ?_ ?_) (le_max_right _ _)
    · rw [sub_zero, sub_zero]; linarith
    · rw [sub_zero]
      have : M a b ε ≤ T := MT
      rw [hx]; linarith
  have U1 : U p.q < t := by
    have q0 : 0 ≤ p.q := by linarith
    have l := Lt p.q q0
    have k : 0 ≤ K p.q := G.h10.trans (le_max_right _ _)
    refine max_lt (by linarith) (lt_of_le_of_lt (min_le_right _ _) ?_)
    have : 0 ≤ M a b ε := by linarith
    linarith
  have q0 : (0 : ℝ) ≤ p.q := by linarith
  obtain ⟨Y, Yi, UY⟩ := intermediate_value_Icc' q0 cont.continuousOn ⟨U1.le, U0.le⟩
  have Y0 : 0 ≤ Y := Yi.1
  have tL : L Y < t := by linarith [Lt Y Y0]
  have tm : t = min ((p.q - x - Y + φ (x - Y)) / 2) (p.q - x - Y - K Y) := by
    have e : max (L Y) (min ((p.q - x - Y + φ (x - Y)) / 2) (p.q - x - Y - K Y)) = t := UY
    rcases max_choice (L Y) (min ((p.q - x - Y + φ (x - Y)) / 2) (p.q - x - Y - K Y)) with
      h | h
    · rw [h] at e; linarith
    · rw [h] at e; exact e.symm
  have room : L Y + K Y ≤ p.q - x - Y := by
    have := tm.le.trans (min_le_right _ _)
    linarith
  obtain ⟨u, eu, l, r, mem⟩ := surfAt (φ := φ) (α := α) (β := β) G x Y (L Y) (K Y) x0 Y0
    (by rw [hx]; linarith) rfl rfl room
  have ut : u = t := eu.trans UY
  refine good2 mem 0 3 (by decide) (show z 0 < x by rw [hx]; linarith)
    (show z 3 < u by rw [ut]; linarith) (le_trans ?_ B.s03)
  show x + u ≤ p.q - (b + ε)
  rw [ut, hx]; linarith

/-- The points of the form of `L`. -/
def LForm (p : P) (c : ℝ) (H : Finset (Fin 4) → ℝ) (z : Fin 4 → ℝ) : Prop :=
  p.axy = c ∧ H {0, 2} ≤ c ∧ H {0} ≤ z 0 ∧ H {2} ≤ z 2 ∧ z 1 = p.q / 2 ∧ z 3 = p.q / 2 ∧
    z 0 + z 2 = c

/-- §13.4 (7). -/
lemma seven (N : Num p a b c ε wd) (G : Walls2.G p (1 / 4) wd) {z : Fin 4 → ℝ}
    (nz : ∀ i, 0 ≤ z i) (xyc : p.axy = c) (z1 : z 1 = p.q / 2) (z3 : z 3 = p.q / 2)
    (s : z 0 + z 2 = c) (nl : ¬ LForm p c H z) : Good p φ α β H z := by
  have f := N.facts
  obtain ⟨a0, a1, e0, e1, b0, hl1, hl2, b1, q, cl, cu, xv, xy, xu, vy, vu, yu, h1, h2, r0, r3, cw, w1,
    cxy⟩ := f
  have n0 := nz 0
  have n2 := nz 2
  have pt : ∀ δ1 δ2 : ℝ, 0 ≤ δ1 → 0 ≤ δ2 → δ1 ≤ 1 / 100 → δ2 ≤ 1 / 100 →
      ∃ y ∈ V p φ α β, y 0 = z 0 + δ1 ∧ y 2 = z 2 + δ2 := by
    intro δ1 δ2 d1 d2 m1 m2
    obtain ⟨u, _, _, _, mem⟩ := surfAt (φ := φ) (α := α) (β := β) G (z 0 + δ1) (z 2 + δ2)
      (max (max (p.axu - (z 0 + δ1)) (p.ayu - (z 2 + δ2))) p.h2)
      (max (max (p.axv - (z 0 + δ1)) (p.avy - (z 2 + δ2))) p.h1)
      (by linarith) (by linarith) (by linarith) rfl rfl (by
        have a1' : max (max (p.axu - (z 0 + δ1)) (p.ayu - (z 2 + δ2))) p.h2 ≤ p.q / 4 :=
          max_le (max_le (by linarith [G.g3c]) (by linarith [G.g3f])) G.g3h
        have a2' : max (max (p.axv - (z 0 + δ1)) (p.avy - (z 2 + δ2))) p.h1 ≤ p.q / 4 :=
          max_le (max_le (by linarith [G.g3a]) (by linarith [G.g3d])) G.g3g
        linarith)
    exact ⟨_, mem, rfl, rfl⟩
  by_cases c1 : c < H {0, 2}
  · obtain ⟨δ, δ0, δm⟩ : ∃ δ, 0 < δ ∧ δ < min ((H {0, 2} - c) / 2) (1 / 100) :=
      exists_between (lt_min (by linarith) (by norm_num))
    have d1 := δm.trans_le (min_le_left _ _)
    have d2 := δm.trans_le (min_le_right _ _)
    obtain ⟨y, hy, y0, y2⟩ := pt δ δ δ0.le δ0.le d2.le d2.le
    refine good2 hy 0 2 (by decide) (by rw [y0]; linarith) (by rw [y2]; linarith) ?_
    rw [y0, y2]; linarith
  by_cases c2 : z 0 < H {0}
  · obtain ⟨δ, δ0, δm⟩ : ∃ δ, 0 < δ ∧ δ < min (H {0} - z 0) (1 / 100) :=
      exists_between (lt_min (by linarith) (by norm_num))
    have d1 := δm.trans_le (min_le_left _ _)
    have d2 := δm.trans_le (min_le_right _ _)
    obtain ⟨y, hy, y0, y2⟩ := pt δ 0 δ0.le le_rfl d2.le (by norm_num)
    refine good1 hy 0 (by rw [y0]; linarith) ?_
    rw [y0]; linarith
  by_cases c3 : z 2 < H {2}
  · obtain ⟨δ, δ0, δm⟩ : ∃ δ, 0 < δ ∧ δ < min (H {2} - z 2) (1 / 100) :=
      exists_between (lt_min (by linarith) (by norm_num))
    have d1 := δm.trans_le (min_le_left _ _)
    have d2 := δm.trans_le (min_le_right _ _)
    obtain ⟨y, hy, y0, y2⟩ := pt 0 δ le_rfl δ0.le (by norm_num) d2.le
    refine good1 hy 2 (by rw [y2]; linarith) ?_
    rw [y2]; linarith
  exact (nl ⟨xyc, not_lt.1 c1, not_lt.1 c2, not_lt.1 c3, z1, z3, s⟩).elim

/-- §13.4 (3)–(7): all pairs hold and `u` is the larger of `u`, `v`, above `M`. -/
lemma larger (N : Num p a b c ε wd) (W : Game p w) (B : Bnd p a b ε w H)
    (G : Walls2.G p (1 / 4) wd) (F : Phi p (1 / 4) wd φ α β) (F' : Phi13 φ wd)
    {z : Fin 4 → ℝ} (nz : ∀ i, 0 ≤ z i) (tot : z 0 + z 1 + z 2 + z 3 = 1) (pr : Pairs p z)
    (z31 : z 1 ≤ z 3) (z3M : M a b ε < z 3) (nl : ¬ LForm p c H z) : Good p φ α β H z := by
  have f := N.facts
  obtain ⟨a0, a1, e0, e1, b0, hl1, hl2, b1, q, cl, cu, xv, xy, xu, vy, vu, yu, h1, h2, r0, r3, cw, w1,
    cxy⟩ := f
  have pr' := pr
  obtain ⟨p01, p02, p03, p12, p13, p23⟩ := pr'
  have n0 := nz 0
  have n1 := nz 1
  have n2 := nz 2
  have n3 := nz 3
  have w0 : 0 < wd := G.wd0
  set m := max p.axy wd with hm
  have m1 : p.axy ≤ m := le_max_left _ _
  have m2 : wd ≤ m := le_max_right _ _
  have m3 : m ≤ 27 * a / 25 := max_le (by linarith [xy.2]) w1
  set X0 := max (z 0) m with hX0
  by_cases first : X0 + z 3 < p.q - (b + ε) ∧ z 3 < (p.q - X0 + φ X0) / 2
  · exact ptXu N W B G F F' X0 (z 3) (le_max_left _ _) (m1.trans (le_max_right _ _))
      (m2.trans (le_max_right _ _)) le_rfl z3M.le first.1 first.2
  set Y0 := max (z 2) m with hY0
  set Z := max (z 1) (M a b ε) with hZ
  have Yv : Y0 + Z < p.q - (b + ε) → Z < (p.q - Y0 - φ (-Y0)) / 2 → Good p φ α β H z := by
    intro al be
    refine good_sg (ptXu N.sg (Game_sg W) B.sg G.uv.xy F.uv.xy F'.sg (z := z ∘ sg) Y0 Z
      (le_max_left _ _) (m1.trans (le_max_right _ _)) (m2.trans (le_max_right _ _))
      (le_max_left _ _) (le_max_right _ _) al ?_)
    show Z < (p.q - Y0 + -φ (-Y0)) / 2
    linarith
  have Ym : wd ≤ Y0 := m2.trans (le_max_right _ _)
  have low : Y0 ≤ 1 / 4 → φ (-Y0) = -wd := fun h => F'.lo _ (by linarith) (by linarith)
  have any := (F'.bd (-Y0)).2
  -- it is enough to bound `2Z + Y0`
  have fin : Y0 + Z < p.q - (b + ε) → (Y0 ≤ 1 / 4 → 2 * Z + Y0 < p.q + wd) →
      (1 / 4 < Y0 → 2 * Z + Y0 + wd < p.q) → Good p φ α β H z := by
    intro al s t
    refine Yv al ?_
    by_cases h : Y0 ≤ 1 / 4
    · have := s h
      rw [low h]; linarith
    · have := t (not_le.1 h)
      linarith
  have X0c : X0 = z 0 ∧ m ≤ z 0 ∨ X0 = m ∧ z 0 < m := by
    rcases le_or_gt m (z 0) with h | h
    · exact Or.inl ⟨max_eq_left h, h⟩
    · exact Or.inr ⟨max_eq_right h.le, h⟩
  have Y0c : Y0 = z 2 ∧ m ≤ z 2 ∨ Y0 = m ∧ z 2 < m := by
    rcases le_or_gt m (z 2) with h | h
    · exact Or.inl ⟨max_eq_left h, h⟩
    · exact Or.inr ⟨max_eq_right h.le, h⟩
  have Zc : Z = z 1 ∧ M a b ε ≤ z 1 ∨ Z = M a b ε ∧ z 1 < M a b ε := by
    rcases le_or_gt (M a b ε) (z 1) with h | h
    · exact Or.inl ⟨max_eq_left h, h⟩
    · exact Or.inr ⟨max_eq_right h.le, h⟩
  have Mc : M a b ε = a + ε ∧ b - a + 2 * ε ≤ a + ε ∨ M a b ε = b - a + 2 * ε ∧
      a + ε < b - a + 2 * ε := by
    rcases le_or_gt (b - a + 2 * ε) (a + ε) with h | h
    · exact Or.inl ⟨max_eq_left h, h⟩
    · exact Or.inr ⟨max_eq_right h.le, h⟩
  by_cases al : X0 + z 3 < p.q - (b + ε)
  swap
  · -- (4)
    rw [not_lt] at al
    have s : z 1 + z 2 ≤ c + (b + ε) + 27 * a / 25 := by
      rcases X0c with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at al <;> linarith
    refine fin ?_ (fun _ => ?_) (fun _ => ?_)
    all_goals
      rcases Y0c with ⟨eY, _⟩ | ⟨eY, _⟩ <;> rcases Zc with ⟨eZ, _⟩ | ⟨eZ, _⟩ <;>
        rcases Mc with ⟨eM, _⟩ | ⟨eM, _⟩ <;> rw [eY, eZ] <;> (try rw [eM]) <;> linarith
  have be : (p.q - X0 + φ X0) / 2 ≤ z 3 := not_lt.1 fun h => first ⟨al, h⟩
  by_cases big : 1 / 4 < X0
  · -- (5)
    have e : X0 = z 0 := by
      rcases X0c with ⟨e, _⟩ | ⟨e, h⟩
      · exact e
      · linarith
    have low3 : (p.q - wd - z 0) / 2 ≤ z 3 := by
      have := (F'.bd X0).1
      rw [e] at this be
      linarith
    rw [e] at big
    have s : z 1 + z 2 ≤ 1 - (p.q - wd + 1 / 4) / 2 := by linarith
    refine fin ?_ (fun _ => ?_) (fun _ => ?_)
    all_goals
      rcases Y0c with ⟨eY, _⟩ | ⟨eY, _⟩ <;> rcases Zc with ⟨eZ, _⟩ | ⟨eZ, _⟩ <;>
        rcases Mc with ⟨eM, _⟩ | ⟨eM, _⟩ <;> rw [eY, eZ] <;> (try rw [eM]) <;> linarith
  -- (6)
  rw [not_lt] at big
  have X0w : wd ≤ X0 := m2.trans (le_max_right _ _)
  have low3 : (p.q + wd - X0) / 2 ≤ z 3 := by
    have := F'.hi X0 X0w big
    rw [this] at be
    linarith
  have X0m : X0 - 2 * z 0 ≤ m := by
    rcases X0c with ⟨e, h⟩ | ⟨e, h⟩ <;> rw [e] <;> linarith
  have X0s : X0 < p.q - 2 * (b + ε) - wd := by linarith
  have z3big : b + ε + wd < z 3 := by linarith
  by_cases v1 : z 1 < p.h1
  · -- the core point
    obtain ⟨δ, δ0, δm⟩ : ∃ δ, 0 < δ ∧ δ < p.h1 - z 1 ∧ True := by
      obtain ⟨δ, h, h'⟩ := exists_between (show (0 : ℝ) < p.h1 - z 1 by linarith)
      exact ⟨δ, h, h', trivial⟩
    have Mz : M a b ε + c < z 3 := by
      rcases Mc with ⟨eM, _⟩ | ⟨eM, _⟩ <;> rw [eM] <;> linarith
    obtain ⟨d, d0, dd1, dd2⟩ : ∃ d, 0 < d ∧ d < p.h1 - z 1 ∧ d < z 3 - M a b ε - c := by
      obtain ⟨d, h, h'⟩ := exists_between (show (0 : ℝ) < min (p.h1 - z 1) (z 3 - M a b ε - c)
        from lt_min (by linarith) (by linarith))
      exact ⟨d, h, h'.trans_le (min_le_left _ _), h'.trans_le (min_le_right _ _)⟩
    set x1 := max (z 1 + d) (p.avu - p.h2) with hx1
    have x1a : z 1 + d ≤ x1 := le_max_left _ _
    have x1b : p.avu - p.h2 ≤ x1 := le_max_right _ _
    have x1h : x1 ≤ p.h1 := max_le (by linarith) (by linarith [G.g1])
    have x1M : x1 ≤ z 1 + d ∨ x1 ≤ a + ε - p.h2 := by
      rcases max_choice (z 1 + d) (p.avu - p.h2) with h | h
      · exact Or.inl h.le
      · exact Or.inr (by rw [hx1, h]; linarith [vu.2])
    set l0 := max (z 0) (p.axu - p.h2) with hl0
    set l2 := max (z 2) (p.ayu - p.h2) with hl2
    have l0a : z 0 ≤ l0 := le_max_left _ _
    have l0b : p.axu - p.h2 ≤ l0 := le_max_right _ _
    have l2a : z 2 ≤ l2 := le_max_left _ _
    have l2b : p.ayu - p.h2 ≤ l2 := le_max_right _ _
    have z0s : z 0 ≤ 1 - z 3 := by linarith
    have z2s : z 2 ≤ 1 - z 3 := by linarith
    have cap0 : l0 < p.q - p.r0 := max_lt
      (by linarith [r0.2]) (by linarith [r0.2, xu.2, h2.1])
    have cap2 : l2 < p.q - p.r3 := max_lt
      (by linarith [r3.2]) (by linarith [r3.2, yu.2, h2.1])
    have room : l0 + l2 < p.q - p.h2 - x1 := by
      have c0 : l0 = z 0 ∨ l0 = p.axu - p.h2 := max_choice _ _
      have c2 : l2 = z 2 ∨ l2 = p.ayu - p.h2 := max_choice _ _
      rcases c0 with e | e <;> rcases c2 with e' | e' <;> rw [e, e'] <;>
        rcases x1M with k | k <;>
        rcases Mc with ⟨eM, _⟩ | ⟨eM, _⟩ <;>
        linarith [xu.2, yu.2, h2.1, h2.2]
    set S := p.q - p.h2 - x1 with hS
    have Sle : S ≤ (p.q - p.r0) + (p.q - p.r3) := by
      linarith [r0.2, r3.2, G.h20]
    obtain ⟨e, e0', em⟩ : ∃ e, 0 < e ∧ e < min (min (S - l0 - l2) (p.q - p.r0 - l0))
        (p.q - p.r3 - l2) :=
      exists_between (lt_min (lt_min (by linarith) (by linarith)) (by linarith))
    have f1 := em.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have f2 := em.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have f3 := em.trans_le (min_le_right _ _)
    set X := max (l0 + e) (S - (p.q - p.r3)) with hX
    have X1 : l0 + e ≤ X := le_max_left _ _
    have X2 : S - (p.q - p.r3) ≤ X := le_max_right _ _
    have X3 : X ≤ p.q - p.r0 := max_le (by linarith) (by linarith)
    have X4 : X < S - l2 := max_lt (by linarith) (by linarith)
    set Y := S - X with hY
    have Xz : z 0 < X := by linarith
    have Yz : z 2 < Y := by linarith
    have payy : Pay p ![X, x1, Y, p.h2] := mk_pay _ _ _ _ (by linarith) (by linarith)
      (by linarith) G.h20 (by rw [hY, hS]; ring)
    have pry : Pairs p ![X, x1, Y, p.h2] := mk_pairs _ _ _ _ (by linarith)
      (by linarith [xy.2, G.g3b]) (by linarith) (by linarith) (by linarith) (by linarith)
    have mem : ![X, x1, Y, p.h2] ∈ V p φ α β :=
      mem_core payy le_rfl x1h X3 (by linarith) pry
    refine good_dm B (by3 mem 0 1 2 (by decide) (by decide) (by decide) (show z 0 < X from Xz)
      (show z 1 < x1 by linarith) (show z 2 < Y from Yz) ?_)
    rw [W.tu]
    show X + x1 + Y ≤ p.q - p.h2
    rw [hY, hS]; linarith
  rw [not_lt] at v1
  have star : 2 * z 1 + 2 * z 2 ≤ 1 + c - wd + (X0 - 2 * z 0) := by linarith
  have al' : z 1 + z 2 ≤ (1 + 27 * a / 25) / 2 := by linarith
  have A1 : Y0 + Z < p.q - (b + ε) := by
    rcases Y0c with ⟨eY, _⟩ | ⟨eY, _⟩ <;> rcases Zc with ⟨eZ, _⟩ | ⟨eZ, _⟩ <;>
      rcases Mc with ⟨eM, _⟩ | ⟨eM, _⟩ <;> rw [eY, eZ] <;> (try rw [eM]) <;>
      linarith [h1.1]
  by_cases sm : Y0 ≤ 1 / 4
  swap
  · refine fin A1 (fun h => absurd h sm) (fun _ => ?_)
    rcases Y0c with ⟨eY, _⟩ | ⟨eY, _⟩
    swap
    · rw [eY] at sm; exact absurd (by linarith : m ≤ 1 / 4) sm
    rw [eY] at sm
    rcases Zc with ⟨eZ, _⟩ | ⟨eZ, _⟩
    · rw [eY, eZ]; linarith
    · rcases Mc with ⟨eM, _⟩ | ⟨eM, _⟩ <;> rw [eM] at eZ <;> rw [eY, eZ] <;> linarith [h1.1]
  by_cases key : 2 * Z + Y0 < p.q + wd
  · exact fin A1 (fun _ => key) (fun h => absurd sm (not_le.2 h))
  rw [not_lt] at key
  -- only the segment remains
  have eZ : Z = z 1 := by
    rcases Zc with ⟨e, _⟩ | ⟨e, _⟩
    · exact e
    · exfalso
      rcases Y0c with ⟨eY, _⟩ | ⟨eY, _⟩ <;> rcases Mc with ⟨eM, _⟩ | ⟨eM, _⟩ <;>
        rw [eM] at e <;> rw [e] at key <;> rw [eY] at key sm <;> linarith
  have eY : Y0 = m ∧ z 2 < m := by
    rcases Y0c with ⟨e, _⟩ | h
    · exfalso
      rw [eZ, e] at key
      linarith
    · exact h
  have eX : X0 = m ∧ z 0 < m := by
    rcases X0c with ⟨e, _⟩ | h
    · exfalso
      rw [eZ, eY.1] at key
      rw [e] at star
      linarith
    · exact h
  rw [eZ, eY.1] at key
  rw [eX.1] at star low3
  have mc : m = p.axy ∨ m = wd ∧ p.axy < wd := by
    rcases le_or_gt wd p.axy with h | h
    · exact Or.inl (max_eq_left h)
    · exact Or.inr ⟨max_eq_right h.le, h⟩
  have xyc : p.axy = c := by
    refine le_antisymm (not_lt.1 fun h => ?_) cxy
    rcases mc with e | ⟨e, _⟩ <;> linarith
  have mw : m = wd := by
    rcases mc with e | ⟨e, _⟩
    · linarith
    · exact e
  have s02 : z 0 + z 2 = c := by linarith
  have z1q : z 1 = p.q / 2 := by linarith
  have z3q : z 3 = p.q / 2 := by linarith
  exact seven N G nz xyc z1q z3q s02 nl

/-- §13.4: every `z ≥ 0` with `z(T) = 1` not of the form of `L` is beaten. -/
lemma full (N : Num p a b c ε wd) (W : Game p w) (B : Bnd p a b ε w H)
    (G : Walls2.G p (1 / 4) wd) (F : Phi p (1 / 4) wd φ α β) (F' : Phi13 φ wd) (O : Or4 p α β)
    {z : Fin 4 → ℝ} (nz : ∀ i, 0 ≤ z i) (tot : z 0 + z 1 + z 2 + z 3 = 1)
    (nl : ¬ LForm p c H z) : Good p φ α β H z := by
  have f := N.facts
  obtain ⟨a0, a1, e0, e1, b0, hl1, hl2, b1, q, cl, cu, xv, xy, xu, vy, vu, yu, h1, h2, r0, r3, cw, w1,
    cxy⟩ := f
  by_cases pr : Pairs p z
  swap
  · exact violated N W B G F F' O nz tot pr
  have M1 : a + ε ≤ M a b ε := le_max_left _ _
  have Mb : M a b ε ≤ b + ε := max_le (by linarith) (by linarith)
  by_cases small : z 1 ≤ M a b ε ∧ z 3 ≤ M a b ε
  · obtain ⟨t, t1, t2⟩ : ∃ t, M a b ε < t ∧ t < (p.q - (b + ε)) / 2 :=
      exists_between (by linarith)
    set X := p.q / 2 - t with hX
    have Xa : p.axy ≤ X + X := by rw [hX]; linarith [xy.2]
    have X0 : 0 ≤ X := by rw [hX]; linarith
    have L : max (max (p.axu - X) (p.ayu - X)) p.h2 ≤ t :=
      max_le (max_le (by linarith [xu.2]) (by linarith [yu.2]))
        (by
          have : b - a + 2 * ε ≤ M a b ε := le_max_right _ _
          linarith [h2.2])
    have K : max (max (p.axv - X) (p.avy - X)) p.h1 ≤ t :=
      max_le (max_le (by linarith [xv.2]) (by linarith [vy.2]))
        (by
          have : b - a + 2 * ε ≤ M a b ε := le_max_right _ _
          linarith [h1.2])
    have R : p.q - X - X = 2 * t := by rw [hX]; ring
    obtain ⟨u, eu, l, r, mem⟩ := surfAt (φ := φ) (α := α) (β := β) G X X _ _ X0 X0 Xa rfl rfl
      (by rw [R]; linarith)
    have ut : u = t := by
      rw [eu, R, sub_self, F'.zero, add_zero, min_eq_left (by linarith), max_eq_right
        (by linarith)]
      ring
    rw [R, ut] at mem
    refine good2 mem 1 3 (by decide) (show z 1 < 2 * t - t by linarith [small.1])
      (show z 3 < t by linarith [small.2]) (le_trans ?_ B.s13)
    show 2 * t - t + t ≤ p.q - (b + ε)
    linarith
  rcases le_total (z 1) (z 3) with h | h
  · refine larger N W B G F F' nz tot pr h (not_le.1 fun c3 => small ⟨h.trans c3, c3⟩) nl
  · have h3 : M a b ε < z 1 := not_le.1 fun c1 => small ⟨c1, h.trans c1⟩
    refine good_sg (larger N.sg (Game_sg W) B.sg G.uv.xy F.uv.xy F'.sg (z := z ∘ sg)
      (fun i => nz _) ?_ (pairs_tau_rho pr) h h3 ?_)
    · show z 2 + z 3 + z 0 + z 1 = 1
      linarith
    · rintro ⟨k1, k2, k3, k4, k5, k6, k7⟩
      have im : ∀ S T : Finset (Fin 4), S.image sg = T → H (S.image sg) = H T := fun S T e => by
        rw [e]
      have k2' : H (({0, 2} : Finset (Fin 4)).image sg) ≤ c := k2
      have k3' : H (({0} : Finset (Fin 4)).image sg) ≤ z 2 := k3
      have k4' : H (({2} : Finset (Fin 4)).image sg) ≤ z 0 := k4
      rw [im _ {0, 2} (by decide)] at k2'
      rw [im _ {2} (by decide)] at k3'
      rw [im _ {0} (by decide)] at k4'
      have k5' : z 3 = p.q / 2 := k5
      have k6' : z 1 = p.q / 2 := k6
      have k7' : z 2 + z 0 = c := k7
      exact nl ⟨k1, k2', k4', k3', k6', k5', by linarith⟩
where
  pairs_tau_rho {p : P} {z : Fin 4 → ℝ} (pr : Pairs p z) : Pairs (VNM.Shape.sw p) (z ∘ sg) := by
    have h := pairs_rho (pairs_tau pr)
    have e : (z ∘ τ) ∘ ρ = z ∘ sg := by funext i; fin_cases i <;> rfl
    rw [e] at h
    exact h

/-- §13.4 with `z(T) ≤ 1`; the slack goes to `v`, or to `u` if `v` would land on `L`. -/
lemma under (N : Num p a b c ε wd) (W : Game p w) (B : Bnd p a b ε w H)
    (G : Walls2.G p (1 / 4) wd) (F : Phi p (1 / 4) wd φ α β) (F' : Phi13 φ wd) (O : Or4 p α β)
    {z : Fin 4 → ℝ} (nz : ∀ i, 0 ≤ z i) (tot : z 0 + z 1 + z 2 + z 3 ≤ 1)
    (nl : z 0 + z 1 + z 2 + z 3 = 1 → ¬ LForm p c H z) : Good p φ α β H z := by
  rcases eq_or_lt_of_le tot with e | lt
  · exact full N W B G F F' O nz e (nl e)
  set s := 1 - (z 0 + z 1 + z 2 + z 3) with hs
  have s0 : 0 < s := by linarith
  have bump : ∀ k : Fin 4, k = 1 ∨ k = 3 →
      ¬ LForm p c H (Function.update z k (z k + s)) → Good p φ α β H z := by
    intro k hk nl'
    set z' := Function.update z k (z k + s) with hz'
    have le : ∀ i, z i ≤ z' i := by
      intro i
      rw [hz', Function.update_apply]
      split_ifs with h
      · rw [h]; linarith
      · exact le_rfl
    have tot' : z' 0 + z' 1 + z' 2 + z' 3 = 1 := by
      rcases hk with h | h <;> rw [hz', h] <;>
        simp [Function.update_apply] <;> linarith
    exact good_mono le (full N W B G F F' O (fun i => (nz i).trans (le i)) tot' nl')
  by_cases one : LForm p c H (Function.update z 1 (z 1 + s))
  swap
  · exact bump 1 (Or.inl rfl) one
  refine bump 3 (Or.inr rfl) (fun two => ?_)
  have h1 := one.2.2.2.2.1
  have h2 := two.2.2.2.2.1
  rw [Function.update_self] at h1
  rw [Function.update_of_ne (by decide)] at h2
  linarith

/-- Points of `W**` give `u` and `v` at most `q/2`. -/
lemma half (N : Num p a b c ε wd) (G : Walls2.G p (1 / 4) wd) (F : Phi p (1 / 4) wd φ α β)
    (F' : Phi13 φ wd) {x : Fin 4 → ℝ} (hx : x ∈ V p φ α β) : x 1 ≤ p.q / 2 ∧ x 3 ≤ p.q / 2 := by
  have f := N.facts
  obtain ⟨a0, a1, e0, e1, b0, hl1, hl2, b1, q, cl, cu, xv, xy, xu, vy, vu, yu, h1, h2, r0, r3, cw, w1,
    cxy⟩ := f
  obtain ⟨pay, k⟩ := hx
  have t := pay.2
  have n0 := pay.1 0
  have n1 := pay.1 1
  have n2 := pay.1 2
  have n3 := pay.1 3
  have small : ∀ y : ℝ, y ≤ b + 2 * ε + a → y ≤ p.q / 2 := fun y h => by linarith
  rcases k with k | k | ⟨k, _⟩ | ⟨_, k⟩
  · exact ⟨small _ (by linarith [k.2.1, h1.2]), small _ (by linarith [k.1, h2.2])⟩
  · have lq : lu p x ≤ p.q / 4 :=
      max_le (max_le (by linarith [G.g3c]) (by linarith [G.g3f])) G.g3h
    have kq : lv p x ≤ p.q / 4 :=
      max_le (max_le (by linarith [G.g3a]) (by linarith [G.g3d])) G.g3g
    have q0 : 0 ≤ p.q := by linarith
    obtain ⟨k1, k2, k3⟩ := k
    have ph := abs_phi F F' (x 0 - x 2)
    have ab : |x 0 - x 2| ≤ x 0 + x 2 := by rw [abs_le]; constructor <;> linarith
    set R := p.q - x 0 - x 2 with hR
    have e1' : x 1 = R - x 3 := by rw [hR]; linarith
    constructor
    · rw [e1']
      have : min ((R + φ (x 0 - x 2)) / 2) (R - lv p x) ≤ x 3 := k3 ▸ le_max_right _ _
      rcases min_choice ((R + φ (x 0 - x 2)) / 2) (R - lv p x) with h | h <;> rw [h] at this
      · linarith [ph.1]
      · linarith
    · rw [k3]
      refine max_le (by linarith) ((min_le_left _ _).trans ?_)
      linarith [ph.2]
  · have s := k.1
    exact ⟨small _ (by linarith [vu.2]), small _ (by linarith [vu.2])⟩
  · have wallY : ∀ (p' : P) (y : Fin 4 → ℝ), Pay p' y → WallY p' y →
        (y 1 ≤ p'.h1 ∨ y 1 ≤ p'.r3 - p'.h2) ∧ y 3 ≤ p'.h2 := by
      intro p' y py hw
      have t' := py.2
      have m0 := py.1 0
      have m1 := py.1 1
      rcases hw with ⟨e, h, _⟩ | ⟨e, h, _⟩ | ⟨e, _, _, h⟩
      · exact ⟨Or.inl h, e.le⟩
      · exact ⟨Or.inl e.le, h⟩
      · exact ⟨Or.inr (by linarith), by linarith⟩
    have wallX : ∀ (p' : P) (y : Fin 4 → ℝ), Pay p' y → WallX p' y →
        y 1 ≤ p'.h1 ∧ (y 3 ≤ p'.h2 ∨ y 3 ≤ p'.r0 - p'.h1) := by
      intro p' y py hw
      have t' := py.2
      have m2 := py.1 2
      have m3 := py.1 3
      rcases hw with ⟨e, h, _⟩ | ⟨e, h, _⟩ | ⟨e, _, _, h⟩
      · exact ⟨e.le, Or.inl h⟩
      · exact ⟨h, Or.inl e.le⟩
      · exact ⟨by linarith, Or.inr (by linarith)⟩
    have sh1 : p.h1 ≤ b + 2 * ε + a := by linarith [h1.2]
    have sh2 : p.h2 ≤ b + 2 * ε + a := by linarith [h2.2]
    have d1 : p.r3 - p.h2 ≤ b + 2 * ε + a := by linarith [r3.2, h2.1]
    have d2 : p.r3 - p.h1 ≤ b + 2 * ε + a := by linarith [r3.2, h1.1]
    have d3 : p.r0 - p.h1 ≤ b + 2 * ε + a := by linarith [r0.2, h1.1]
    have d4 : p.r0 - p.h2 ≤ b + 2 * ε + a := by linarith [r0.2, h2.1]
    rcases k with ⟨_, k⟩ | ⟨_, k⟩ | ⟨_, k⟩ | ⟨_, k⟩ | k | k
    · exact ⟨small _ (by linarith [k.2.2.2.2.2]), small _ (by linarith [k.2.2.1, xu.2])⟩
    · exact ⟨small _ (by linarith [k.2.2.1, xv.2]), small _ (by linarith [k.2.2.2.2.2])⟩
    · exact ⟨small _ (by linarith [k.2.2.1, vy.2]), small _ (by linarith [k.2.2.2.2.2])⟩
    · exact ⟨small _ (by linarith [k.2.2.2.2.2]), small _ (by linarith [k.2.2.1, yu.2])⟩
    · unfold YW at k
      cases α
      · have w := wallY p x pay k
        refine ⟨?_, small _ (w.2.trans sh2)⟩
        rcases w.1 with h | h
        · exact small _ (h.trans sh1)
        · exact small _ (h.trans d1)
      · have w := wallY (suv p) (x ∘ τ) (pay_tau pay) k
        have a3 : x 3 ≤ p.h2 ∨ x 3 ≤ p.r3 - p.h1 := w.1
        have a4 : x 1 ≤ p.h1 := w.2
        refine ⟨small _ (a4.trans sh1), ?_⟩
        rcases a3 with h | h
        · exact small _ (h.trans sh2)
        · exact small _ (h.trans d2)
    · unfold XW at k
      cases β
      · have w := wallX (suv p) (x ∘ τ) (pay_tau pay) k
        have a3 : x 3 ≤ p.h2 := w.1
        have a4 : x 1 ≤ p.h1 ∨ x 1 ≤ p.r0 - p.h2 := w.2
        refine ⟨?_, small _ (a3.trans sh2)⟩
        rcases a4 with h | h
        · exact small _ (h.trans sh1)
        · exact small _ (h.trans d4)
      · have w := wallX p x pay k
        refine ⟨small _ (w.1.trans sh1), ?_⟩
        rcases w.2 with h | h
        · exact small _ (h.trans sh2)
        · exact small _ (h.trans d3)

/-! ## The six players -/

variable {v : Finset (Fin 6) → ℝ}

structure Game13B (v : Finset (Fin 6) → ℝ) (a b ε : ℝ) : Prop extends
    VNM.LargeNear.Setting v a b ε where
  a15 : a ≤ 1 / 15
  ε25 : ε ≤ a / 25
  b1 : b ≤ 1 / 4

/-- `Game13B` with the old lower bound on `b`. -/
structure Game13 (v : Finset (Fin 6) → ℝ) (a b ε : ℝ) : Prop extends Game13B v a b ε where
  b0 : 3 * a / 2 + 5 * ε ≤ b

def lab4 (X V Y U : Fin 6) : Fin 4 → Fin 6 := ![X, V, Y, U]

/-- The reduced four-player numbers. -/
def red4 (v : Finset (Fin 6) → ℝ) (d e X V Y U : Fin 6) : P :=
  ⟨1 - v {d, e}, v {X, V}, v {X, Y}, v {X, U}, v {V, Y}, v {V, U}, v {Y, U},
    1 - v {d, e} - v {X, Y, U}, 1 - v {d, e} - v {X, V, Y}, v {V, Y, U}, v {X, V, U}⟩

def K (v : Finset (Fin 6) → ℝ) (d e X V Y U : Fin 6) (wd : ℝ) : Set (Fin 6 → ℝ) :=
  {x | x d = v {d, e} ∧ x e = 0 ∧ x ∘ lab4 X V Y U ∈ W2 (red4 v d e X V Y U) (1 / 4) wd}

/-- The segment; empty unless `v{X,Y} = c` and `v{d,X,Y} ≤ 2c`. -/
def L (v : Finset (Fin 6) → ℝ) (d e X V Y U : Fin 6) : Set (Fin 6 → ℝ) :=
  {x | x d = 0 ∧ x e = 0 ∧ v {X, Y} = v {d, e} ∧ v {d, X, Y} ≤ 2 * v {d, e} ∧
    0 ≤ x X ∧ 0 ≤ x Y ∧ x X + x Y = v {d, e} ∧ v {d, X} - v {d, e} ≤ x X ∧
    v {d, Y} - v {d, e} ≤ x Y ∧ x V = (1 - v {d, e}) / 2 ∧ x U = (1 - v {d, e}) / 2}

/-- The four triples of the reduced game are complements of the triples through `{d, e}`. -/
lemma compl4 (S : VNM.LargeNear.Setting v a b ε) {d e X V Y U : Fin 6}
    (ne : d ≠ e ∧ X ≠ V ∧ X ≠ Y ∧ X ≠ U ∧ V ≠ Y ∧ V ≠ U ∧ Y ≠ U)
    (out : X ≠ d ∧ X ≠ e ∧ V ≠ d ∧ V ≠ e ∧ Y ≠ d ∧ Y ≠ e ∧ U ≠ d ∧ U ≠ e) :
    v {V, Y, U} = 1 - v {d, e, X} ∧ v {X, Y, U} = 1 - v {d, e, V} ∧
      v {X, V, U} = 1 - v {d, e, Y} ∧ v {X, V, Y} = 1 - v {d, e, U} := by
  obtain ⟨de, XV, XY, XU, VY, VU, YU⟩ := ne
  obtain ⟨Xd, Xe, Vd, Ve, Yd, Ye, Ud, Ue⟩ := out
  have comp : ∀ R : Finset (Fin 6), v Rᶜ = 1 - v R := fun R => by
    have := S.cs R
    rw [S.one] at this
    linarith
  have co : ∀ i j k r : Fin 6, i ≠ j → i ≠ k → j ≠ k →
      (r ≠ d ∧ r ≠ e) → (i ≠ d ∧ i ≠ e ∧ j ≠ d ∧ j ≠ e ∧ k ≠ d ∧ k ≠ e) →
      (r ≠ i ∧ r ≠ j ∧ r ≠ k) → v {i, j, k} = 1 - v {d, e, r} := by
    intro i j k r ij ik jk rn inn rk
    have : ({d, e, r} : Finset (Fin 6))ᶜ = {i, j, k} := by
      refine (eq_of_subset_of_card_le (fun t ht => ?_) ?_).symm
      · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := inn
        rw [mem_compl]
        simp only [mem_insert, mem_singleton] at ht ⊢
        rcases ht with rfl | rfl | rfl
        · simp [h1, h2, rk.1.symm]
        · simp [h3, h4, rk.2.1.symm]
        · simp [h5, h6, rk.2.2.symm]
      · rw [card_compl, VNM.Type13.card3 de rn.1.symm rn.2.symm, VNM.Type13.card3 ij ik jk]
        rfl
    rw [← this, comp]
  have cX : v {V, Y, U} = 1 - v {d, e, X} := co V Y U X VY VU YU ⟨Xd, Xe⟩
    ⟨Vd, Ve, Yd, Ye, Ud, Ue⟩ ⟨XV, XY, XU⟩
  have cV : v {X, Y, U} = 1 - v {d, e, V} := co X Y U V XY XU YU ⟨Vd, Ve⟩
    ⟨Xd, Xe, Yd, Ye, Ud, Ue⟩ ⟨XV.symm, VY, VU⟩
  have cY : v {X, V, U} = 1 - v {d, e, Y} := co X V U Y XV XU VU ⟨Yd, Ye⟩
    ⟨Xd, Xe, Vd, Ve, Ud, Ue⟩ ⟨XY.symm, VY.symm, YU⟩
  have cU : v {X, V, Y} = 1 - v {d, e, U} := co X V Y U XV XY VY ⟨Ud, Ue⟩
    ⟨Xd, Xe, Vd, Ve, Yd, Ye⟩ ⟨XU.symm, VU.symm, YU.symm⟩
  exact ⟨cX, cV, cY, cU⟩

/-- **Theorem III under condition B** (EXISTENCE v54 §14): no lower bound on `b`. -/
theorem stableB {d e X V Y U : Fin 6} (N : Game13B v a b ε)
    (Lb : VNM.Type13.Lab v d e X V Y U) (small : v {d, e} ≤ v {X, Y}) {wd : ℝ}
    (hB : WorthB (red4 v d e X V Y U)) (cw : v {d, e} < wd) (w1 : wd ≤ 27 * a / 25) :
    IsStable v (K v d e X V Y U wd ∪ L v d e X V Y U) := by
  obtain ⟨⟨de, XV, XY, XU, VY, VU, YU⟩, ⟨Xd, Xe, Vd, Ve, Yd, Ye, Ud, Ue⟩, eX, eY, eU, eV, XUs,
    YVs, UVs, XYw⟩ := Lb
  have S := N.toSetting
  have a0 := S.a0
  have ε0 := S.ε0
  have a15 := N.a15
  have ε25 := N.ε25
  set f := lab4 X V Y U with hf
  set c := v {d, e} with hc
  set p := red4 v d e X V Y U with hp
  set w : Finset (Fin 4) → ℝ := fun T => v (T.image f) with hw
  set H : Finset (Fin 4) → ℝ := fun T => max (w T) (v (insert d (T.image f)) - c) with hH
  have pc := S.pair d e de
  rw [← hc] at pc
  have inj : Function.Injective f := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      first
        | rfl
        | (simp only [hf, lab4] at h
           exact absurd h (by simp [XV, XY, XU, VY, VU, YU, XV.symm, XY.symm, XU.symm, VY.symm,
             VU.symm, YU.symm]))
  have fd : ∀ i, f i ≠ d := fun i => by
    fin_cases i
    exacts [Xd, Vd, Yd, Ud]
  have fe : ∀ i, f i ≠ e := fun i => by
    fin_cases i
    exacts [Xe, Ve, Ye, Ue]
  have im1 : ∀ i : Fin 4, ({i} : Finset (Fin 4)).image f = {f i} := fun i => image_singleton _ _
  have im2 : ∀ i j : Fin 4, ({i, j} : Finset (Fin 4)).image f = {f i, f j} := fun i j => by
    rw [image_insert, image_singleton]
  have im3 : ∀ i j k : Fin 4, ({i, j, k} : Finset (Fin 4)).image f = {f i, f j, f k} :=
    fun i j k => by rw [image_insert, im2]
  have imu : (univ : Finset (Fin 4)).image f = {d, e}ᶜ := by
    refine eq_of_subset_of_card_le (fun i hi => ?_) ?_
    · obtain ⟨j, _, rfl⟩ := mem_image.1 hi
      rw [mem_compl, mem_insert, mem_singleton, not_or]
      exact ⟨fd j, fe j⟩
    · rw [card_image_of_injective _ inj, card_compl, card_pair de]
      rfl
  have comp : ∀ R : Finset (Fin 6), v Rᶜ = 1 - v R := fun R => by
    have := S.cs R
    rw [S.one] at this
    linarith
  have vT : v ((univ : Finset (Fin 4)).image f) = 1 - c := by rw [imu, comp]
  have W : Game p w := by
    constructor
    case single => intro i; show v (({i} : Finset (Fin 4)).image f) = 0; rw [im1]; exact S.zero _
    case all => exact vT
    case xv => show v (({0, 1} : Finset (Fin 4)).image f) = v {X, V}; rw [im2]; rfl
    case xy => show v (({0, 2} : Finset (Fin 4)).image f) = v {X, Y}; rw [im2]; rfl
    case xu => show v (({0, 3} : Finset (Fin 4)).image f) = v {X, U}; rw [im2]; rfl
    case vy => show v (({1, 2} : Finset (Fin 4)).image f) = v {V, Y}; rw [im2]; rfl
    case vu => show v (({1, 3} : Finset (Fin 4)).image f) = v {V, U}; rw [im2]; rfl
    case yu => show v (({2, 3} : Finset (Fin 4)).image f) = v {Y, U}; rw [im2]; rfl
    case tu =>
      show v (({0, 1, 2} : Finset (Fin 4)).image f) = 1 - c - (1 - c - v {X, V, Y})
      rw [im3, sub_sub_cancel]; rfl
    case tv =>
      show v (({0, 2, 3} : Finset (Fin 4)).image f) = 1 - c - (1 - c - v {X, Y, U})
      rw [im3, sub_sub_cancel]; rfl
    case tx => show v (({1, 2, 3} : Finset (Fin 4)).image f) = v {V, Y, U}; rw [im3]; rfl
    case ty => show v (({0, 1, 3} : Finset (Fin 4)).image f) = v {X, V, U}; rw [im3]; rfl
  -- complements of the triples through `e`
  obtain ⟨cX, cV, cY, cU⟩ := compl4 S (d := d) (e := e) (X := X) (V := V) (Y := Y) (U := U)
    ⟨de, XV, XY, XU, VY, VU, YU⟩ ⟨Xd, Xe, Vd, Ve, Yd, Ye, Ud, Ue⟩
  have k3 : ∀ r : Fin 6, r ≠ d → r ≠ e → ({d, e, r} : Finset (Fin 6)).card = 3 := fun r h h' =>
    VNM.Type13.card3 de h.symm h'.symm
  have sX := S.strong _ (k3 X Xd Xe) eX
  have sY := S.strong _ (k3 Y Yd Ye) eY
  have wU := S.weak _ (k3 U Ud Ue) eU
  have wV := S.weak _ (k3 V Vd Ve) eV
  have near : ∀ i j : Fin 6, i ≠ j → |v {i, j} - a| ≤ ε := fun i j ij => by
    have := S.pair i j ij
    rw [abs_le]; constructor <;> linarith [this.1, this.2]
  have Nm : Num p a b c ε wd := by
    refine
      { a0 := a0, a1 := a15, e0 := ε0, e1 := ε25, wB := hB, b1 := N.b1, q := rfl,
        cc := near d e de, xv := near X V XV, xy := near X Y XY, xu := near X U XU,
        vy := near V Y VY, vu := near V U VU, yu := near Y U YU,
        h1 := ?_, h2 := ?_, r0 := ?_, r3 := ?_, w0 := cw.le, w1 := w1, cw := cw, cxy := small }
    · show |1 - c - v {X, Y, U} - (b - c)| ≤ ε
      rw [cV, abs_le]; constructor <;> linarith [wV.1, wV.2]
    · show |1 - c - v {X, V, Y} - (b - c)| ≤ ε
      rw [cU, abs_le]; constructor <;> linarith [wU.1, wU.2]
    · show |v {V, Y, U} - b| ≤ ε
      rw [cX, abs_le]; constructor <;> linarith [sX.1, sX.2]
    · show |v {X, V, U} - b| ≤ ε
      rw [cY, abs_le]; constructor <;> linarith [sY.1, sY.2]
  have G : Walls2.G p (1 / 4) wd := near_GB Nm.toNearB
  have F := phi_ok p (1 / 4) wd (alpha p) (beta p) G.wd0 G.gwD
  have F' := phi13 G.wd0 G.gwD (alpha p) (beta p)
  have O := or4 p
  have W2s := stableW2 W G
  -- the bounds `H`
  have str : ∀ (i j : Fin 6), d ≠ i → d ≠ j → i ≠ j → VNM.LargeNear.St v {d, i, j} →
      1 - b - ε ≤ v {d, i, j} := fun i j h h' ij s =>
    (S.strong _ (VNM.Type13.card3 h h' ij) s).1
  have B : Bnd p a b ε w H := by
    refine ⟨fun T => le_max_left _ _, ?_, ?_, ?_, ?_, ?_⟩
    · refine le_trans ?_ (le_max_right _ _)
      rw [im2]
      show 1 - c - (b + ε) ≤ v {d, X, U} - c
      linarith [str X U Xd.symm Ud.symm XU XUs]
    · refine le_trans ?_ (le_max_right _ _)
      rw [im2]
      show 1 - c - (b + ε) ≤ v {d, V, Y} - c
      have := str Y V Yd.symm Vd.symm VY.symm YVs
      rw [show ({d, Y, V} : Finset (Fin 6)) = {d, V, Y} by rw [pair_comm]] at this
      linarith
    · refine le_trans ?_ (le_max_right _ _)
      rw [im2]
      show 1 - c - (b + ε) ≤ v {d, V, U} - c
      have := str U V Ud.symm Vd.symm VU.symm UVs
      rw [show ({d, U, V} : Finset (Fin 6)) = {d, V, U} by rw [pair_comm]] at this
      linarith
    · refine le_trans ?_ (le_max_right _ _)
      rw [im3]
      show 1 - c - (a + ε) ≤ v (insert d {X, V, U}) - c
      have : (insert d {X, V, U} : Finset (Fin 6)) = {e, Y}ᶜ := by
        refine eq_of_subset_of_card_le (fun t ht => ?_) ?_
        · rw [mem_compl]
          simp only [mem_insert, mem_singleton] at ht ⊢
          rcases ht with rfl | rfl | rfl | rfl
          · simp [de, Yd.symm]
          · simp [Xe, XY]
          · simp [Ve, VY]
          · simp [Ue, YU.symm]
        · rw [card_compl, card_pair Ye.symm, card_insert_of_notMem
            (by simp [Xd.symm, Vd.symm, Ud.symm]), VNM.Type13.card3 XV XU VU]
          rfl
      rw [this, comp]
      linarith [(S.pair e Y Ye.symm).2]
    · refine le_trans ?_ (le_max_right _ _)
      rw [im3]
      show 1 - c - (a + ε) ≤ v (insert d {V, Y, U}) - c
      have : (insert d {V, Y, U} : Finset (Fin 6)) = {e, X}ᶜ := by
        refine eq_of_subset_of_card_le (fun t ht => ?_) ?_
        · rw [mem_compl]
          simp only [mem_insert, mem_singleton] at ht ⊢
          rcases ht with rfl | rfl | rfl | rfl
          · simp [de, Xd.symm]
          · simp [Ve, XV.symm]
          · simp [Ye, XY.symm]
          · simp [Ue, XU.symm]
        · rw [card_compl, card_pair Xe.symm, card_insert_of_notMem
            (by simp [Vd.symm, Yd.symm, Ud.symm]), VNM.Type13.card3 VY VU YU]
          rfl
      rw [this, comp]
      linarith [(S.pair e X Xe.symm).2]
  -- sums and reindexing
  have split : ∀ x : Fin 6 → ℝ, ∑ i, x i = x d + x e + ∑ j, x (f j) := fun x => by
    have s := sum_add_sum_compl {d, e} x
    rw [← imu, sum_image inj.injOn, sum_pair de] at s
    exact s.symm
  have four : ∀ x : Fin 6 → ℝ, ∑ j, x (f j) = x X + x V + x Y + x U := fun x => by
    rw [Fin.sum_univ_four]; rfl
  set T' : Finset (Fin 6) → Finset (Fin 4) := fun R => univ.filter fun j => f j ∈ R with hT'
  have back : ∀ R : Finset (Fin 6), d ∉ R → e ∉ R → (T' R).image f = R := by
    intro R hd he
    ext i
    simp only [hT', mem_image, mem_filter, mem_univ, true_and]
    refine ⟨fun ⟨j, h, k⟩ => k ▸ h, fun h => ?_⟩
    have : i ∈ (univ : Finset (Fin 4)).image f := by
      rw [imu, mem_compl, mem_insert, mem_singleton, not_or]
      exact ⟨fun k => hd (k ▸ h), fun k => he (k ▸ h)⟩
    obtain ⟨j, _, k⟩ := mem_image.1 this
    exact ⟨j, k ▸ h, k⟩
  have backd : ∀ R : Finset (Fin 6), d ∈ R → e ∉ R → insert d ((T' R).image f) = R := by
    intro R hd he
    have h := back (R.erase d) (notMem_erase _ _) (fun k => he (mem_of_mem_erase k))
    have t : T' (R.erase d) = T' R := by
      ext j
      simp only [hT', mem_filter, mem_univ, true_and, mem_erase]
      exact ⟨fun k => k.2, fun k => ⟨fd j, k⟩⟩
    rw [t] at h
    rw [h, insert_erase hd]
  have sumT : ∀ (x : Fin 6 → ℝ) (P' : Finset (Fin 4)),
      ∑ i ∈ P'.image f, x i = ∑ j ∈ P', x (f j) := fun x P' => sum_image inj.injOn
  have memK : ∀ x ∈ K v d e X V Y U wd, (∀ j, 0 ≤ x (f j)) ∧ ∑ j, x (f j) = 1 - c := by
    intro x hx
    have := hx.2.2.1
    refine ⟨this.1, ?_⟩
    rw [Fin.sum_univ_four]
    exact this.2
  have imp : imputations v = {x | ∑ i, x i = 1 ∧ ∀ i, 0 ≤ x i} := by
    ext x
    simp only [imputations, Set.mem_setOf_eq, S.one, S.zero]
  have c0 : 0 < c := by linarith [pc.1, S.ε5]
  have Kimp : ∀ x ∈ K v d e X V Y U wd, x ∈ imputations v := by
    intro x hx
    have m := memK x hx
    rw [imp]
    refine ⟨by rw [split, hx.1, hx.2.1, m.2]; show c + 0 + _ = _; ring, fun i => ?_⟩
    by_cases id : i = d
    · rw [id, hx.1]; exact c0.le
    by_cases ie : i = e
    · rw [ie, hx.2.1]
    have : i ∈ (univ : Finset (Fin 4)).image f := by
      rw [imu, mem_compl, mem_insert, mem_singleton, not_or]
      exact ⟨id, ie⟩
    obtain ⟨j, _, k⟩ := mem_image.1 this
    rw [← k]; exact m.1 j
  have Limp : ∀ x ∈ L v d e X V Y U, x ∈ imputations v ∧ (∀ i, 0 ≤ x i) ∧
      LForm p c H (x ∘ f) := by
    rintro x ⟨xd, xe, xy, dxy, xX, xY, s, lX, lY, xV, xU⟩
    have nn : ∀ i, 0 ≤ x i := by
      intro i
      by_cases id : i = d
      · rw [id, xd]
      by_cases ie : i = e
      · rw [ie, xe]
      have : i ∈ (univ : Finset (Fin 4)).image f := by
        rw [imu, mem_compl, mem_insert, mem_singleton, not_or]
        exact ⟨id, ie⟩
      obtain ⟨j, _, k⟩ := mem_image.1 this
      rw [← k]
      have h2 : 0 ≤ (1 - c) / 2 := by linarith [pc.2, a15]
      fin_cases j
      exacts [xX, xV.symm ▸ h2, xY, xU.symm ▸ h2]
    refine ⟨?_, nn, xy, ?_, ?_, ?_, xV, xU, s⟩
    · rw [imp]
      refine ⟨?_, nn⟩
      rw [split, four, xd, xe, xV, xU]
      linarith
    · show max (v (({0, 2} : Finset (Fin 4)).image f))
        (v (insert d (({0, 2} : Finset (Fin 4)).image f)) - c) ≤ c
      rw [im2]
      show max (v {X, Y}) (v {d, X, Y} - c) ≤ c
      exact max_le xy.le (by linarith)
    · show max (v (({0} : Finset (Fin 4)).image f))
        (v (insert d (({0} : Finset (Fin 4)).image f)) - c) ≤ x X
      rw [im1]
      show max (v {X}) (v {d, X} - c) ≤ x X
      rw [S.zero]
      exact max_le xX lX
    · show max (v (({2} : Finset (Fin 4)).image f))
        (v (insert d (({2} : Finset (Fin 4)).image f)) - c) ≤ x Y
      rw [im1]
      show max (v {Y}) (v {d, Y} - c) ≤ x Y
      rw [S.zero]
      exact max_le xY lY
  -- internal stability
  have internal : ∀ x ∈ K v d e X V Y U wd ∪ L v d e X V Y U,
      ∀ y ∈ K v d e X V Y U wd ∪ L v d e X V Y U, ¬ Dominates v x y := by
    rintro x hx y hy ⟨R, ne, le, lt⟩
    have nn : ∀ z ∈ K v d e X V Y U wd ∪ L v d e X V Y U, ∀ i, 0 ≤ z i := by
      intro z hz i
      have : z ∈ imputations v := by
        rcases hz with hz | hz
        exacts [Kimp z hz, (Limp z hz).1]
      rw [imp] at this
      exact this.2 i
    have eR : e ∉ R := fun h => by
      have h1 := lt e h
      have xe : x e = 0 := by
        rcases hx with hx | hx
        exacts [hx.2.1, hx.2.1]
      rw [xe] at h1
      exact absurd (nn y hy e) (not_le.2 h1)
    have ltT : ∀ j ∈ T' R, y (f j) < x (f j) := fun j hj => lt _ (mem_filter.1 hj).2
    rcases hx with hx | hx
    · rcases hy with hy | hy
      · -- `K` against `K`
        have dR : d ∉ R := fun h => by
          have h1 := lt d h
          rw [hx.1, hy.1] at h1
          exact lt_irrefl _ h1
        have im := back R dR eR
        have ne' : (T' R).Nonempty := by
          rw [← image_nonempty (f := f), im]; exact ne
        have le' : ∑ j ∈ T' R, x (f j) ≤ w (T' R) := by
          rw [← sumT]
          show ∑ i ∈ (T' R).image f, x i ≤ v ((T' R).image f)
          rw [im]; exact le
        have d4 : Dominates w (x ∘ f) (y ∘ f) := ⟨T' R, ne', le', ltT⟩
        exact ((W2s.2 _ (W2s.1 hy.2.2)).1 hy.2.2) ⟨_, hx.2.2, d4⟩
      · -- `K` does not dominate `L`
        obtain ⟨_, _, LF⟩ := Limp y hy
        obtain ⟨_, l02, l0, l2, l1, l3, ls⟩ := LF
        have h := half Nm G F F' hx.2.2
        have le' : ∑ j ∈ T' R, x (f j) ≤ H (T' R) := by
          rw [← sumT]
          by_cases dR : d ∈ R
          · have im := backd R dR eR
            refine le_trans ?_ (le_max_right _ _)
            have dn : d ∉ (T' R).image f := fun k => by
              obtain ⟨j, _, k⟩ := mem_image.1 k
              exact fd j k
            have s := le
            rw [← im, sum_insert dn, hx.1] at s
            linarith
          · have im := back R dR eR
            refine le_trans ?_ (le_max_left _ _)
            show _ ≤ v ((T' R).image f)
            rw [im]; exact le
        have n13 : (1 : Fin 4) ∉ T' R ∧ (3 : Fin 4) ∉ T' R := by
          constructor
          · intro k
            have h1 : (y ∘ f) 1 < x (f 1) := ltT 1 k
            rw [l1] at h1
            exact absurd h.1 (not_le.2 h1)
          · intro k
            have h1 : (y ∘ f) 3 < x (f 3) := ltT 3 k
            rw [l3] at h1
            exact absurd h.2 (not_le.2 h1)
        have sub : T' R = ∅ ∨ T' R = {0} ∨ T' R = {2} ∨ T' R = {0, 2} := by
          have : ∀ s : Finset (Fin 4), (1 : Fin 4) ∉ s → (3 : Fin 4) ∉ s →
              s = ∅ ∨ s = {0} ∨ s = {2} ∨ s = {0, 2} := by decide
          exact this _ n13.1 n13.2
        rcases sub with s | s | s | s
        · have dR : d ∈ R := by
            by_contra dR
            have := back R dR eR
            rw [s, image_empty] at this
            exact ne.ne_empty this.symm
          have im := backd R dR eR
          rw [s, image_empty, insert_empty_eq] at im
          rw [← im, sum_singleton, hx.1, S.zero] at le
          linarith
        · rw [s, sum_singleton] at le'
          have : y (f 0) < x (f 0) := ltT 0 (by rw [s]; simp)
          have l0' : H {0} ≤ y (f 0) := l0
          linarith
        · rw [s, sum_singleton] at le'
          have : y (f 2) < x (f 2) := ltT 2 (by rw [s]; simp)
          have l2' : H {2} ≤ y (f 2) := l2
          linarith
        · rw [s, sum_pair (by decide)] at le'
          have u : y (f 0) < x (f 0) := ltT 0 (by rw [s]; simp)
          have u' : y (f 2) < x (f 2) := ltT 2 (by rw [s]; simp)
          have ls' : y (f 0) + y (f 2) = c := ls
          linarith
    · -- `L` dominates nothing
      obtain ⟨_, xnn, LF⟩ := Limp x hx
      obtain ⟨axyc, _, _, _, l1, l3, ls⟩ := LF
      have dR : d ∉ R := fun h => by
        have h1 := lt d h
        rw [hx.1] at h1
        exact absurd (nn y hy d) (not_le.2 h1)
      have im := back R dR eR
      have le' : ∑ j ∈ T' R, x (f j) ≤ w (T' R) := by
        rw [← sumT]
        show _ ≤ v ((T' R).image f)
        rw [im]; exact le
      have ne' : (T' R).Nonempty := by
        rw [← image_nonempty (f := f), im]; exact ne
      have single : ∀ j, T' R = {j} → False := fun j s => by
        rw [s, sum_singleton, W.single] at le'
        have h1 := ltT j (by rw [s]; simp)
        have h2 : 0 ≤ y (f j) := nn y hy _
        linarith
      have q0 : p.q = 1 - c := rfl
      have x1 : x (f 1) = p.q / 2 := l1
      have x3 : x (f 3) = p.q / 2 := l3
      have x02 : x (f 0) + x (f 2) = c := ls
      have x0n : 0 ≤ x (f 0) := xnn _
      have x2n : 0 ≤ x (f 2) := xnn _
      rcases hy with hy | hy
      · have py := pairs_of G hy.2.2
        have h02 : ¬ ((0 : Fin 4) ∈ T' R ∧ (2 : Fin 4) ∈ T' R) := fun h => by
          have u : y (f 0) < x (f 0) := ltT 0 h.1
          have u' : y (f 2) < x (f 2) := ltT 2 h.2
          have pr : p.axy ≤ y (f 0) + y (f 2) := py.2.1
          linarith
        have sub : ∀ s : Finset (Fin 4), s.Nonempty → ¬ ((0 : Fin 4) ∈ s ∧ (2 : Fin 4) ∈ s) →
            (∃ j, s = {j}) ∨ s = {0, 1} ∨ s = {0, 3} ∨ s = {1, 2} ∨ s = {2, 3} ∨ s = {1, 3} ∨
              s = {0, 1, 3} ∨ s = {1, 2, 3} := by decide
        have f' := Nm.facts
        rcases sub _ ne' h02 with ⟨j, s⟩ | s | s | s | s | s | s | s
        · exact single j s
        all_goals
          rw [s] at le'
          simp only [sum_insert, sum_singleton, mem_insert, mem_singleton, Fin.reduceEq,
            or_self, not_false_eq_true] at le'
        · rw [W.xv] at le'; linarith [f'.xv.2, f'.cu, f'.a1, f'.e1]
        · rw [W.xu] at le'; linarith [f'.xu.2, f'.cu, f'.a1, f'.e1]
        · rw [W.vy] at le'; linarith [f'.vy.2, f'.cu, f'.a1, f'.e1]
        · rw [W.yu] at le'; linarith [f'.yu.2, f'.cu, f'.a1, f'.e1]
        · rw [W.vu] at le'; linarith [f'.vu.2, f'.cu, f'.a1, f'.e1]
        · rw [W.ty] at le'; linarith [f'.r3.2, f'.cu, f'.a1, f'.e1, f'.b1]
        · rw [W.tx] at le'; linarith [f'.r0.2, f'.cu, f'.a1, f'.e1, f'.b1]
      · obtain ⟨_, ynn, LF⟩ := Limp y hy
        obtain ⟨_, _, _, _, m1, m3, ms⟩ := LF
        have y1 : y (f 1) = p.q / 2 := m1
        have y3 : y (f 3) = p.q / 2 := m3
        have y02 : y (f 0) + y (f 2) = c := ms
        have n13 : (1 : Fin 4) ∉ T' R ∧ (3 : Fin 4) ∉ T' R := by
          constructor
          · intro k
            have := ltT 1 k
            linarith
          · intro k
            have := ltT 3 k
            linarith
        have h02 : ¬ ((0 : Fin 4) ∈ T' R ∧ (2 : Fin 4) ∈ T' R) := fun h => by
          have u := ltT 0 h.1
          have u' := ltT 2 h.2
          linarith
        have sub : ∀ s : Finset (Fin 4), s.Nonempty → ¬ ((0 : Fin 4) ∈ s ∧ (2 : Fin 4) ∈ s) →
            (1 : Fin 4) ∉ s → (3 : Fin 4) ∉ s → ∃ j, s = {j} := by decide
        obtain ⟨j, s⟩ := sub _ ne' h02 n13.1 n13.2
        exact single j s
  -- external stability
  have external : ∀ z ∈ imputations v, z ∉ K v d e X V Y U wd ∪ L v d e X V Y U →
      ∃ x ∈ K v d e X V Y U wd ∪ L v d e X V Y U, Dominates v x z := by
    intro z hz out
    rw [imp] at hz
    obtain ⟨tot, nz⟩ := hz
    have lift : ∀ y ∈ W2 p (1 / 4) wd, ∃ x ∈ K v d e X V Y U wd, ∀ j, x (f j) = y j := by
      intro y hy
      refine ⟨Function.extend f y (fun i => if i = d then c else 0), ⟨?_, ?_, ?_⟩,
        fun j => inj.extend_apply _ _ _⟩
      · rw [Function.extend_apply' _ _ _ (fun ⟨j, h⟩ => fd j h), if_pos rfl]
      · rw [Function.extend_apply' _ _ _ (fun ⟨j, h⟩ => fe j h), if_neg de.symm]
      · have : Function.extend f y (fun i => if i = d then c else 0) ∘ f = y :=
          funext fun j => inj.extend_apply _ _ _
        rw [this]; exact hy
    have viaT : ∀ y ∈ W2 p (1 / 4) wd, ∀ P' : Finset (Fin 4), P'.Nonempty →
        (∀ j ∈ P', z (f j) < y j) → ∑ j ∈ P', y j ≤ w P' →
        ∃ x ∈ K v d e X V Y U wd ∪ L v d e X V Y U, Dominates v x z := by
      intro y hy P' ne lt le
      obtain ⟨x, xK, xf⟩ := lift y hy
      refine ⟨x, Or.inl xK, P'.image f, ne.image _, ?_, fun i hi => ?_⟩
      · rw [sumT]; simp only [xf]; exact le
      · obtain ⟨j, hj, rfl⟩ := mem_image.1 hi
        rw [xf]; exact lt j hj
    have zsum := split z
    rw [tot] at zsum
    have qv : p.q = 1 - c := rfl
    by_cases paid : c ≤ z d
    · have zle : ∑ j, z (f j) ≤ p.q := by linarith [nz e]
      set z' : Fin 4 → ℝ := fun j => z (f j) + (p.q - ∑ j, z (f j)) / 4 with hz'
      have ge : ∀ j, z (f j) ≤ z' j := fun j => by simp only [hz']; linarith
      have pay' : Pay p z' := by
        refine ⟨fun j => (nz _).trans (ge j), ?_⟩
        rw [Fin.sum_univ_four] at hz'
        simp only [hz']; ring
      by_cases mem : z' ∈ W2 p (1 / 4) wd
      · rcases eq_or_lt_of_le zle with eq | lt
        · exfalso
          have zz : z' = z ∘ f := funext fun j => by
            simp only [hz', Function.comp, eq]; ring
          have ze : z e = 0 := by linarith [nz e]
          have zd : z d = c := by linarith [nz e]
          exact out (Or.inl ⟨zd, ze, zz ▸ mem⟩)
        · have gt : ∀ j, z (f j) < z' j := fun j => by simp only [hz']; linarith
          refine viaT z' mem univ univ_nonempty (fun j _ => gt j) ?_
          rw [W.all, Fin.sum_univ_four]
          exact pay'.2.le
      · obtain ⟨y, hy, T, ne, le, lt⟩ := Walls2.external W G F O pay' mem
        exact viaT y hy T ne (fun j hj => (ge j).trans_lt (lt j hj)) le
    · rw [not_le] at paid
      have sum4 : z (f 0) + z (f 1) + z (f 2) + z (f 3) ≤ 1 := by
        rw [Fin.sum_univ_four] at zsum
        linarith [nz d, nz e]
      have nl : z (f 0) + z (f 1) + z (f 2) + z (f 3) = 1 → ¬ LForm p c H (z ∘ f) := by
        intro eq LF
        rw [Fin.sum_univ_four] at zsum
        have zd : z d = 0 := by linarith [nz d, nz e]
        have ze : z e = 0 := by linarith [nz d, nz e]
        obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := LF
        have k2' : max (v (({0, 2} : Finset (Fin 4)).image f))
            (v (insert d (({0, 2} : Finset (Fin 4)).image f)) - c) ≤ c := k2
        have k3' : max (v (({0} : Finset (Fin 4)).image f))
            (v (insert d (({0} : Finset (Fin 4)).image f)) - c) ≤ z (f 0) := k3
        have k4' : max (v (({2} : Finset (Fin 4)).image f))
            (v (insert d (({2} : Finset (Fin 4)).image f)) - c) ≤ z (f 2) := k4
        rw [im2] at k2'
        rw [im1] at k3' k4'
        have a2 : v {d, X, Y} - c ≤ c := (le_max_right _ _).trans k2'
        have a3 : v {d, X} - c ≤ z X := (le_max_right _ _).trans k3'
        have a4 : v {d, Y} - c ≤ z Y := (le_max_right _ _).trans k4'
        exact out (Or.inr ⟨zd, ze, k1, by linarith, nz X, nz Y, k7, a3, a4, k5, k6⟩)
      obtain ⟨y, hy, P', ne, lt, le⟩ := under Nm W B G F F' O (z := z ∘ f) (fun j => nz _) sum4 nl
      rcases le_max_iff.1 le with le | le
      · exact viaT y hy P' ne lt le
      · obtain ⟨x, xK, xf⟩ := lift y hy
        have dn : d ∉ P'.image f := fun k => by
          obtain ⟨j, _, k⟩ := mem_image.1 k
          exact fd j k
        refine ⟨x, Or.inl xK, insert d (P'.image f), insert_nonempty _ _, ?_, fun i hi => ?_⟩
        · rw [sum_insert dn, sumT, xK.1]
          simp only [xf]
          show c + _ ≤ _
          linarith
        · rcases mem_insert.1 hi with h | h
          · rw [h, xK.1]; exact paid
          · obtain ⟨j, hj, rfl⟩ := mem_image.1 h
            rw [xf]; exact lt j hj
  refine ⟨fun x hx => ?_, fun z hz => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rcases hx with hx | hx
    exacts [Kimp x hx, (Limp x hx).1]
  · rintro ⟨x, hx, d'⟩
    exact internal x hx z h d'
  · by_contra out
    exact h (external z hz out)

/-- The old bound implies condition B. -/
lemma worthB_game {d e X V Y U : Fin 6} (N : Game13 v a b ε)
    (Lb : VNM.Type13.Lab v d e X V Y U) : WorthB (red4 v d e X V Y U) := by
  have S := N.toSetting
  obtain ⟨cX, cV, cY, cU⟩ := compl4 S Lb.ne Lb.out
  obtain ⟨⟨de, XV, XY, XU, VY, VU, YU⟩, ⟨Xd, Xe, Vd, Ve, Yd, Ye, Ud, Ue⟩, eX, eY, eU, eV, XUs,
    YVs, UVs, XYw⟩ := Lb
  have k3 : ∀ r : Fin 6, r ≠ d → r ≠ e → ({d, e, r} : Finset (Fin 6)).card = 3 := fun r h h' =>
    VNM.Type13.card3 de h.symm h'.symm
  have sX := S.strong _ (k3 X Xd Xe) eX
  have sY := S.strong _ (k3 Y Yd Ye) eY
  have wU := S.weak _ (k3 U Ud Ue) eU
  have wV := S.weak _ (k3 V Vd Ve) eV
  have pr : ∀ i j : Fin 6, i ≠ j → a - ε ≤ v {i, j} ∧ v {i, j} ≤ a + ε := S.pair
  have c := pr d e de
  have xv := pr X V XV
  have xu := pr X U XU
  have vy := pr V Y VY
  have vu := pr V U VU
  have yu := pr Y U YU
  have a0 := S.a0
  have ε0 := S.ε0
  have ε25 := N.ε25
  have b0 := N.b0
  unfold WorthB E1 E2 E3 E4 red4
  dsimp only
  have key : max 0 (max (max (v {V, Y, U} - v {V, Y} - (1 - v {d, e} - v {X, V, Y}))
        (v {V, Y, U} - v {Y, U} - (1 - v {d, e} - v {X, Y, U})))
      (max (v {X, V, U} - v {X, V} - (1 - v {d, e} - v {X, V, Y}))
        (v {X, V, U} - v {X, U} - (1 - v {d, e} - v {X, Y, U})))) ≤ 4 * ε := by
    rw [cX, cY, cV, cU]
    simp only [max_le_iff]
    refine ⟨by linarith, ⟨by linarith [sX.1, wU.2], by linarith [sX.1, wV.2]⟩,
      by linarith [sY.1, wU.2], by linarith [sY.1, wV.2]⟩
  rw [cV, cU] at key ⊢
  linarith [wU.1, wV.1]

/-- **Theorem III** (old form). -/
theorem stable {d e X V Y U : Fin 6} (N : Game13 v a b ε)
    (Lb : VNM.Type13.Lab v d e X V Y U) (small : v {d, e} ≤ v {X, Y}) {wd : ℝ}
    (cw : v {d, e} < wd) (w1 : wd ≤ 27 * a / 25) :
    IsStable v (K v d e X V Y U wd ∪ L v d e X V Y U) :=
  stableB N.toGame13B Lb small (worthB_game N Lb) cw w1

/-- Type 13 is solvable if condition B holds for every smallest pair and labelling. -/
theorem solvableB (N : Game13B v a b ε) (Ds : VNM.LargeNear.Design v)
    (hB : ∀ d e X V Y U : Fin 6, VNM.Type13.Lab v d e X V Y U →
      (∀ i j : Fin 6, i ≠ j → v {d, e} ≤ v {i, j}) → WorthB (red4 v d e X V Y U)) :
    Solvable v := by
  obtain ⟨⟨d, e⟩, m, min⟩ := exists_min_image (univ.offDiag : Finset (Fin 6 × Fin 6))
    (fun i => v {i.1, i.2}) ⟨(0, 1), by simp⟩
  have de : d ≠ e := (mem_offDiag.1 m).2.2
  obtain ⟨X, V, Y, U, Lb, _⟩ := VNM.Type13.labelled N.toSetting Ds d e de
  have XY : X ≠ Y := Lb.ne.2.2.1
  have least : ∀ i j : Fin 6, i ≠ j → v {d, e} ≤ v {i, j} := fun i j ij =>
    min (i, j) (mem_offDiag.2 ⟨mem_univ _, mem_univ _, ij⟩)
  have pc := N.toSetting.pair d e de
  refine ⟨_, stableB N Lb (least X Y XY) (hB d e X V Y U Lb least) (wd := v {d, e} + a / 100) ?_ ?_⟩
  · linarith [N.toSetting.a0]
  · linarith [N.ε25, N.toSetting.a0, pc.2]

/-- **Corollary**: the lower bound `b ≥ 3a/2 + 7ε/2` suffices. -/
theorem solvable35 (N : Game13B v a b ε) (b0 : 3 * a / 2 + 7 * ε / 2 ≤ b)
    (Ds : VNM.LargeNear.Design v) : Solvable v := by
  refine solvableB N Ds fun d e X V Y U Lb least => ?_
  have S := N.toSetting
  obtain ⟨cX, cV, cY, cU⟩ := compl4 S Lb.ne Lb.out
  obtain ⟨⟨de, XV, XY, XU, VY, VU, YU⟩, ⟨Xd, Xe, Vd, Ve, Yd, Ye, Ud, Ue⟩, eX, eY, eU, eV, XUs,
    YVs, UVs, XYw⟩ := Lb
  have k3 : ∀ r : Fin 6, r ≠ d → r ≠ e → ({d, e, r} : Finset (Fin 6)).card = 3 := fun r h h' =>
    VNM.Type13.card3 de h.symm h'.symm
  have sX := S.strong _ (k3 X Xd Xe) eX
  have sY := S.strong _ (k3 Y Yd Ye) eY
  have wU := S.weak _ (k3 U Ud Ue) eU
  have wV := S.weak _ (k3 V Vd Ve) eV
  have c := S.pair d e de
  have vu := S.pair V U VU
  have l1 := least X V XV
  have l2 := least X U XU
  have l3 := least V Y VY
  have l4 := least Y U YU
  have a0 := S.a0
  have ε0 := S.ε0
  unfold WorthB E1 E2 E3 E4 red4
  dsimp only
  have key : max 0 (max (max (v {V, Y, U} - v {V, Y} - (1 - v {d, e} - v {X, V, Y}))
        (v {V, Y, U} - v {Y, U} - (1 - v {d, e} - v {X, Y, U})))
      (max (v {X, V, U} - v {X, V} - (1 - v {d, e} - v {X, V, Y}))
        (v {X, V, U} - v {X, U} - (1 - v {d, e} - v {X, Y, U})))) ≤ 2 * ε := by
    rw [cX, cY, cV, cU]
    simp only [max_le_iff]
    refine ⟨by linarith, ⟨by linarith [sX.1, wU.2], by linarith [sX.1, wV.2]⟩,
      by linarith [sY.1, wU.2], by linarith [sY.1, wV.2]⟩
  rw [cV, cU] at key ⊢
  linarith [wU.1, wV.1, c.2, vu.2]

/-- **Solvability of near-equal type 13**, `0 < a ≤ 1/15`, `ε ≤ a/25`, `3a/2 + 5ε ≤ b ≤ 1/4`. -/
theorem solvable (N : Game13 v a b ε) (Ds : VNM.LargeNear.Design v) : Solvable v := by
  obtain ⟨⟨d, e⟩, m, min⟩ := exists_min_image (univ.offDiag : Finset (Fin 6 × Fin 6))
    (fun i => v {i.1, i.2}) ⟨(0, 1), by simp⟩
  have de : d ≠ e := (mem_offDiag.1 m).2.2
  obtain ⟨X, V, Y, U, Lb, _⟩ := VNM.Type13.labelled N.toSetting Ds d e de
  have XY : X ≠ Y := Lb.ne.2.2.1
  have small : v {d, e} ≤ v {X, Y} :=
    min (X, Y) (mem_offDiag.2 ⟨mem_univ _, mem_univ _, XY⟩)
  have pc := N.toSetting.pair d e de
  refine ⟨_, stable N Lb small (wd := v {d, e} + a / 100) ?_ ?_⟩
  · linarith [N.toSetting.a0]
  · linarith [N.ε25, N.toSetting.a0, pc.2]

/-! ## A member below `b = 2a` -/

def tw (S : Finset (Fin 6)) : ℕ :=
  if S.card ≤ 1 then 0
  else if S.card = 2 then 4
  else if S.card = 3 then (if S ∈ VNM.LargeNear.blocks then 73 else 7)
  else if S.card = 4 then 76
  else 80

noncomputable def member : Finset (Fin 6) → ℝ := fun S => (tw S : ℝ) / 80

set_option maxRecDepth 100000 in
lemma tw_add : ∀ S U : Finset (Fin 6), Disjoint S U → tw S + tw U ≤ tw (S ∪ U) := by decide

set_option maxRecDepth 100000 in
lemma tw_compl : ∀ S : Finset (Fin 6), tw S + tw Sᶜ = tw univ := by decide

/-- `a = 1/20`, `b = 7/80`, between `3a/2` and `2a`. -/
lemma member_game : Game13 member (1 / 20) (7 / 80) 0 := by
  have val : ∀ (S : Finset (Fin 6)) (n : ℕ), tw S = n → member S = n / 80 :=
    fun S n h => by unfold member; rw [h]
  refine ⟨⟨⟨⟨fun i => ?_, fun S U dis => ?_, fun S => ?_, ?_, fun S k => ?_, fun S k => ?_⟩,
    by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩,
    by norm_num⟩
  · rw [val _ 0 (by unfold tw; rw [if_pos (by rw [card_singleton])])]; norm_num
  · unfold member
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast tw_add S U dis) (by norm_num)
  · unfold member
    rw [← add_div]
    congr 1
    exact_mod_cast tw_compl S
  · rw [val univ 80 (by decide)]; norm_num
  · rw [val S 4 (by unfold tw; rw [k]; rfl)]; norm_num
  · by_cases z : S ∈ VNM.LargeNear.blocks
    · rw [val S 73 (by unfold tw; rw [k, if_pos z]; rfl)]
      right; norm_num
    · rw [val S 7 (by unfold tw; rw [k, if_neg z]; rfl)]
      left; norm_num

lemma member_design : VNM.LargeNear.Design member := by
  intro d e de
  have s : ∀ S : Finset (Fin 6), S.card = 3 →
      (VNM.LargeNear.St member S ↔ S ∈ VNM.LargeNear.blocks) := fun S k => by
    have : tw S = if S ∈ VNM.LargeNear.blocks then 73 else 7 := by unfold tw; rw [k]; rfl
    unfold VNM.LargeNear.St member
    rw [this]
    split_ifs with c
    · exact iff_of_true (Or.inl (by norm_num)) c
    · refine iff_of_false (fun h => ?_) c
      rcases h with h | h
      · norm_num at h
      · norm_num at h
  have count : ∀ d e : Fin 6, d ≠ e →
      (univ.filter fun t => t ≠ d ∧ t ≠ e ∧
        ({d, e, t} : Finset (Fin 6)) ∈ VNM.LargeNear.blocks).card = 2 := by
    decide
  unfold VNM.LargeNear.sdeg
  rw [← count d e de]
  congr 1
  exact filter_congr fun t _ => and_congr_right fun td => and_congr_right fun te =>
    s _ (VNM.Type13.card3 de (Ne.symm td) (Ne.symm te))

theorem member_solvable : Solvable member := solvable member_game member_design

/-! ## A member outside the old bound -/

def pw (S : Finset (Fin 6)) : ℕ := if S = {0, 1} then 48 else if S = {2, 3} then 52 else 50

def tw2 (S : Finset (Fin 6)) : ℕ :=
  if S.card ≤ 1 then 0
  else if S.card = 2 then pw S
  else if S.card = 3 then (if S ∈ VNM.LargeNear.blocks then 925 else 75)
  else if S.card = 4 then 1000 - pw Sᶜ
  else 1000

/-- `a = 1/20`, `ε = a/25`, `b = 3a/2`; pairs 48, 50, 52 and triples 75, 925 (thousandths). -/
noncomputable def member2 : Finset (Fin 6) → ℝ := fun S => (tw2 S : ℝ) / 1000

set_option maxRecDepth 100000 in
lemma tw2_add : ∀ S U : Finset (Fin 6), Disjoint S U → tw2 S + tw2 U ≤ tw2 (S ∪ U) := by decide

set_option maxRecDepth 100000 in
lemma tw2_compl : ∀ S : Finset (Fin 6), tw2 S + tw2 Sᶜ = tw2 univ := by decide

lemma member2_val (S : Finset (Fin 6)) (n : ℕ) (h : tw2 S = n) : member2 S = n / 1000 := by
  unfold member2; rw [h]

lemma member2_pair (S : Finset (Fin 6)) (k : S.card = 2) : member2 S = pw S / 1000 :=
  member2_val S _ (by unfold tw2; rw [k]; rfl)

lemma member2_triple (S : Finset (Fin 6)) (k : S.card = 3) :
    member2 S = if S ∈ VNM.LargeNear.blocks then 925 / 1000 else 75 / 1000 := by
  split_ifs with z
  · rw [member2_val S 925 (by unfold tw2; rw [k, if_pos z]; rfl)]; norm_num
  · rw [member2_val S 75 (by unfold tw2; rw [k, if_neg z]; rfl)]; norm_num

lemma pw_range (S : Finset (Fin 6)) : (48 : ℝ) ≤ pw S ∧ (pw S : ℝ) ≤ 52 := by
  have : 48 ≤ pw S ∧ pw S ≤ 52 := by unfold pw; split_ifs <;> omega
  exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩

lemma member2_game : Game13B member2 (1 / 20) (3 / 40) (1 / 500) := by
  refine ⟨⟨⟨fun i => ?_, fun S U dis => ?_, fun S => ?_, ?_, fun S k => ?_, fun S k => ?_⟩,
    by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  · rw [member2_val _ 0 (by unfold tw2; rw [if_pos (by rw [card_singleton])])]; norm_num
  · unfold member2
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast tw2_add S U dis) (by norm_num)
  · unfold member2
    rw [← add_div]
    congr 1
    exact_mod_cast tw2_compl S
  · rw [member2_val univ 1000 (by decide)]; norm_num
  · have := pw_range S
    rw [member2_pair S k, abs_le]
    constructor <;> linarith
  · rw [member2_triple S k]
    split_ifs
    · right; norm_num
    · left; norm_num

lemma member2_St (S : Finset (Fin 6)) (k : S.card = 3) :
    VNM.LargeNear.St member2 S ↔ S ∈ VNM.LargeNear.blocks := by
  unfold VNM.LargeNear.St
  rw [member2_triple S k]
  split_ifs with c
  · exact iff_of_true (Or.inl (by norm_num)) c
  · refine iff_of_false (fun h => ?_) c
    rcases h with h | h
    · norm_num at h
    · norm_num at h

lemma member2_design : VNM.LargeNear.Design member2 := by
  intro d e de
  have count : ∀ d e : Fin 6, d ≠ e →
      (univ.filter fun t => t ≠ d ∧ t ≠ e ∧
        ({d, e, t} : Finset (Fin 6)) ∈ VNM.LargeNear.blocks).card = 2 := by
    decide
  unfold VNM.LargeNear.sdeg
  rw [← count d e de]
  congr 1
  exact filter_congr fun t _ => and_congr_right fun td => and_congr_right fun te =>
    member2_St _ (VNM.Type13.card3 de (Ne.symm td) (Ne.symm te))

/-- The member satisfies condition B at every smallest pair. -/
lemma member2_B (d e X V Y U : Fin 6) (Lb : VNM.Type13.Lab member2 d e X V Y U)
    (least : ∀ i j : Fin 6, i ≠ j → member2 {d, e} ≤ member2 {i, j}) :
    WorthB (red4 member2 d e X V Y U) := by
  obtain ⟨cX, cV, cY, cU⟩ := compl4 member2_game.toSetting Lb.ne Lb.out
  obtain ⟨⟨de, XV, XY, XU, VY, VU, YU⟩, ⟨Xd, Xe, Vd, Ve, Yd, Ye, Ud, Ue⟩, eX, eY, eU, eV, XUs,
    YVs, UVs, XYw⟩ := Lb
  have k3 : ∀ r : Fin 6, r ≠ d → r ≠ e → ({d, e, r} : Finset (Fin 6)).card = 3 := fun r h h' =>
    VNM.Type13.card3 de h.symm h'.symm
  have strong : ∀ r, r ≠ d → r ≠ e → VNM.LargeNear.St member2 {d, e, r} →
      member2 {d, e, r} = 925 / 1000 := fun r h h' s => by
    rw [member2_triple _ (k3 r h h'), if_pos ((member2_St _ (k3 r h h')).1 s)]
  have weak : ∀ r, r ≠ d → r ≠ e → ¬ VNM.LargeNear.St member2 {d, e, r} →
      member2 {d, e, r} = 75 / 1000 := fun r h h' s => by
    rw [member2_triple _ (k3 r h h'), if_neg (fun z => s ((member2_St _ (k3 r h h')).2 z))]
  have c48 : member2 {d, e} = 48 / 1000 := by
    refine le_antisymm ?_ ?_
    · have h := least 0 1 (by decide)
      rw [member2_pair {0, 1} (by decide)] at h
      have p : pw {0, 1} = 48 := by decide
      rw [p] at h
      exact_mod_cast h
    · rw [member2_pair _ (card_pair de)]
      exact div_le_div_of_nonneg_right (pw_range _).1 (by norm_num)
  have l1 := least X V XV
  have l2 := least X U XU
  have l3 := least V Y VY
  have l4 := least Y U YU
  have vu : member2 {V, U} ≤ 52 / 1000 := by
    rw [member2_pair _ (card_pair VU)]
    exact div_le_div_of_nonneg_right (pw_range _).2 (by norm_num)
  unfold WorthB E1 E2 E3 E4 red4
  dsimp only
  rw [cX, cY, cV, cU, strong X Xd Xe eX, strong Y Yd Ye eY, weak U Ud Ue eU, weak V Vd Ve eV]
  have z : max 0 (max (max (1 - 925 / 1000 - member2 {V, Y} -
          (1 - member2 {d, e} - (1 - 75 / 1000)))
        (1 - 925 / 1000 - member2 {Y, U} - (1 - member2 {d, e} - (1 - 75 / 1000))))
      (max (1 - 925 / 1000 - member2 {X, V} - (1 - member2 {d, e} - (1 - 75 / 1000)))
        (1 - 925 / 1000 - member2 {X, U} - (1 - member2 {d, e} - (1 - 75 / 1000))))) ≤ 0 := by
    simp only [max_le_iff]
    refine ⟨le_rfl, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  linarith

theorem member2_solvable : Solvable member2 :=
  solvableB member2_game member2_design member2_B

/-- The member is outside the old theorem for every choice of `a`, `b`, `ε`. -/
lemma member2_not_old (a b ε : ℝ) : ¬ Game13 member2 a b ε := by
  intro N
  have p1 := N.toSetting.pairs {0, 1} (by decide)
  have p2 := N.toSetting.pairs {2, 3} (by decide)
  rw [member2_pair {0, 1} (by decide), show pw {0, 1} = 48 by decide, abs_le] at p1
  rw [member2_pair {2, 3} (by decide), show pw {2, 3} = 52 by decide, abs_le] at p2
  push_cast at p1 p2
  have t : ∃ S : Finset (Fin 6), S.card = 3 ∧ S ∉ VNM.LargeNear.blocks := by decide
  obtain ⟨S, k, nb⟩ := t
  have tr := N.toSetting.triples S k
  rw [member2_triple S k, if_neg nb] at tr
  have b1 := N.b1
  have b0 := N.b0
  have a15 := N.a15
  have e25 := N.ε25
  rcases tr with h | h <;> rw [abs_le] at h <;> linarith [h.1, h.2, p1.1, p2.2]

end VNM.Type13L

#print axioms VNM.Type13L.stable
#print axioms VNM.Type13L.solvable
#print axioms VNM.Type13L.member_solvable
#print axioms VNM.Type13L.stableB
#print axioms VNM.Type13L.solvableB
#print axioms VNM.Type13L.solvable35
#print axioms VNM.Type13L.member2_solvable
#print axioms VNM.Type13L.member2_not_old
