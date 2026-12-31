import NearEqual
import FreePayment

/-!
EXISTENCE-v35, Appendix D s. 14: a stable set for unequal near-equal games under H1-H6.
Players `d = 1`, `e = 5`, `T = {0,2,3,4}`; coordinates `X = x_0`, `v = x_2`, `Y = x_3`, `u = x_4`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Finset

namespace VNM.NearEqualGeneral

/-- The worths that enter. `k1 = v{2,3,5}`, `k3 = v{0,4,5}`, `s1 = v{0,3,4}`, `s2 = v{0,2,3}`,
`r0 = v{2,3,4}`, `r3 = v{0,2,4}`, `p = v{1,5}`. -/
structure G where
  a02 : ℝ
  a03 : ℝ
  a04 : ℝ
  a23 : ℝ
  a24 : ℝ
  a34 : ℝ
  p : ℝ
  s1 : ℝ
  s2 : ℝ
  r0 : ℝ
  r3 : ℝ
  k1 : ℝ
  k3 : ℝ

namespace G

variable (g : G)

noncomputable def q : ℝ := 1 - g.p
noncomputable def h1 : ℝ := g.q - g.s1
noncomputable def h2 : ℝ := g.q - g.s2
noncomputable def f1 : ℝ := (g.a24 + g.s1 - g.s2) / 2
noncomputable def f2 : ℝ := g.a24 - g.f1
noncomputable def sg : ℝ := g.f1 + g.h1
noncomputable def Bs : ℝ := g.q - g.sg
noncomputable def kap : ℝ := g.a24 - g.sg
noncomputable def wm : ℝ := min (min g.a02 g.a04) (min g.a23 g.a34)
noncomputable def A : ℝ := max g.a02 (max g.a03 (max g.a04 (max g.a23 (max g.a24 g.a34))))
noncomputable def K : ℝ := max g.k1 g.k3
noncomputable def dX : ℝ := (g.a04 - g.f1) - (g.a02 - g.f2)
noncomputable def dY : ℝ := (g.a34 - g.f1) - (g.a23 - g.f2)
noncomputable def du : ℝ := max 0 (max g.dX g.dY)
noncomputable def dv : ℝ := max 0 (max (-g.dX) (-g.dY))
noncomputable def xi : ℝ := max (g.a04 - g.f1) (g.a02 - g.f2)
noncomputable def eta : ℝ := max (g.a34 - g.f1) (g.a23 - g.f2)

/-- The symmetry `(0 3)(2 4)`. -/
def tau : G := ⟨g.a34, g.a03, g.a23, g.a04, g.a24, g.a02, g.p, g.s2, g.s1, g.r3, g.r0, g.k3, g.k1⟩

/-- H1-H6. -/
structure Hyp : Prop where
  H1a : g.p < g.wm
  H1b : g.p < g.a03
  H2 : 0 < g.kap
  H3a : g.du < g.kap
  H3b : g.dv < g.kap
  H3c : g.du ≤ g.h1
  H3d : g.dv ≤ g.h2
  H4a : g.f1 < g.wm
  H4b : g.f2 < g.wm
  H4c : g.A < 2 * g.wm
  H5a : g.r0 < g.wm + 2 * g.f2
  H5b : g.r0 < g.a23 + g.h2
  H5c : g.r0 < g.a34 + g.h1
  H5d : g.r3 < g.wm + 2 * g.f1
  H5e : g.r3 < g.a04 + g.h1
  H5f : g.r3 < g.a02 + g.h2
  H6 : 3 * g.p + 2 * g.A + 4 * g.K < 1

/-- What parts (ii), (iii) and the choice of `W` use: H2-H5 and one consequence of H6 (of
`3p+6A<1` in Route N). -/
structure Core : Prop where
  H2 : 0 < g.kap
  H3a : g.du < g.kap
  H3b : g.dv < g.kap
  H3c : g.du ≤ g.h1
  H3d : g.dv ≤ g.h2
  H4a : g.f1 < g.wm
  H4b : g.f2 < g.wm
  H4c : g.A < 2 * g.wm
  H5a : g.r0 < g.wm + 2 * g.f2
  H5b : g.r0 < g.a23 + g.h2
  H5c : g.r0 < g.a34 + g.h1
  H5d : g.r3 < g.wm + 2 * g.f1
  H5e : g.r3 < g.a04 + g.h1
  H5f : g.r3 < g.a02 + g.h2
  H7 : 2 * g.A + 4 * g.wm < g.q

/-- What superadditivity gives. -/
structure Basic : Prop where
  p0 : 0 ≤ g.p
  h1 : 0 ≤ g.h1
  h2 : 0 ≤ g.h2
  k1 : g.a23 ≤ g.k1
  k3 : g.a04 ≤ g.k3

/-! ### The symmetry -/

lemma tau_f1 : g.tau.f1 = g.f2 := by unfold f2 f1 tau; ring
lemma tau_f2 : g.tau.f2 = g.f1 := by unfold f2 f1 tau; ring
lemma tau_h1 : g.tau.h1 = g.h2 := rfl
lemma tau_h2 : g.tau.h2 = g.h1 := rfl
lemma tau_q : g.tau.q = g.q := rfl
lemma tau_sg : g.tau.sg = g.sg := by unfold sg h1; rw [tau_f1]; unfold f2 f1 q tau; ring
lemma tau_Bs : g.tau.Bs = g.Bs := by unfold Bs; rw [tau_sg, tau_q]
lemma tau_kap : g.tau.kap = g.kap := by unfold kap; rw [tau_sg]; rfl
lemma tau_wm : g.tau.wm = g.wm := by
  show min (min g.a34 g.a23) (min g.a04 g.a02) = min (min g.a02 g.a04) (min g.a23 g.a34)
  rw [min_comm g.a34, min_comm g.a04, min_comm]
lemma tau_A : g.tau.A = g.A := by
  show max g.a34 (max g.a03 (max g.a23 (max g.a04 (max g.a24 g.a02)))) = g.A
  unfold A
  ac_rfl
lemma tau_K : g.tau.K = g.K := max_comm _ _
lemma tau_dX : g.tau.dX = -g.dY := by
  unfold dX dY; rw [tau_f1, tau_f2]; show g.a23 - g.f2 - (g.a34 - g.f1) = _; ring
lemma tau_dY : g.tau.dY = -g.dX := by
  unfold dX dY; rw [tau_f1, tau_f2]; show g.a02 - g.f2 - (g.a04 - g.f1) = _; ring
lemma tau_du : g.tau.du = g.dv := by unfold du dv; rw [tau_dX, tau_dY, max_comm (-g.dY)]
lemma tau_dv : g.tau.dv = g.du := by
  unfold du dv; rw [tau_dX, tau_dY, neg_neg, neg_neg, max_comm g.dY]
lemma tau_xi : g.tau.xi = g.eta := by
  unfold xi eta; rw [tau_f1, tau_f2]; exact max_comm _ _
lemma tau_eta : g.tau.eta = g.xi := by
  unfold xi eta; rw [tau_f1, tau_f2]; exact max_comm _ _

variable {g}

lemma Hyp.tau (H : g.Hyp) : g.tau.Hyp := by
  constructor
  all_goals try simp only [tau_wm, tau_kap, tau_du, tau_dv, tau_h1, tau_h2, tau_f1, tau_f2, tau_A, tau_K]
  exacts [H.H1a, H.H1b, H.H2, H.H3b, H.H3a, H.H3d, H.H3c, H.H4b, H.H4a, H.H4c, H.H5d, H.H5e,
    H.H5f, H.H5a, H.H5b, H.H5c, H.H6]

lemma Basic.tau (B : g.Basic) : g.tau.Basic := ⟨B.p0, B.h2, B.h1, B.k3, B.k1⟩

lemma Core.tau (H : g.Core) : g.tau.Core := by
  constructor
  all_goals try simp only [tau_wm, tau_kap, tau_du, tau_dv, tau_h1, tau_h2, tau_f1, tau_f2, tau_A, tau_q]
  exacts [H.H2, H.H3b, H.H3a, H.H3d, H.H3c, H.H4b, H.H4a, H.H4c, H.H5d, H.H5e,
    H.H5f, H.H5a, H.H5b, H.H5c, H.H7]

lemma Hyp.core (H : g.Hyp) (B : g.Basic) : g.Core := by
  have w4 : g.wm ≤ g.a04 := (min_le_left _ _).trans (min_le_right _ _)
  have K3 : g.k3 ≤ g.K := le_max_right _ _
  have wK : g.wm ≤ g.K := (w4.trans B.k3).trans K3
  refine ⟨H.H2, H.H3a, H.H3b, H.H3c, H.H3d, H.H4a, H.H4b, H.H4c, H.H5a, H.H5b, H.H5c, H.H5d,
    H.H5e, H.H5f, ?_⟩
  have := H.H6
  have := B.p0
  unfold q
  linarith

/-- The numerical consequences used everywhere. -/
lemma nums (B : g.Basic) (H : g.Core) :
    0 < g.wm ∧ g.wm ≤ g.a02 ∧ g.wm ≤ g.a04 ∧ g.wm ≤ g.a23 ∧ g.wm ≤ g.a34 ∧
    g.a02 ≤ g.A ∧ g.a03 ≤ g.A ∧ g.a04 ≤ g.A ∧ g.a23 ≤ g.A ∧ g.a24 ≤ g.A ∧ g.a34 ≤ g.A ∧
    g.wm ≤ g.K ∧ g.k1 ≤ g.K ∧ g.k3 ≤ g.K ∧ g.sg = g.f1 + g.h1 ∧ g.sg = g.f2 + g.h2 ∧
    g.Bs = g.q - g.sg ∧ g.kap = g.a24 - g.sg ∧ g.f2 = g.a24 - g.f1 ∧ g.q = 1 - g.p ∧
    0 ≤ g.du ∧ g.dX ≤ g.du ∧ g.dY ≤ g.du ∧ 0 ≤ g.dv ∧ -g.dX ≤ g.dv ∧ -g.dY ≤ g.dv ∧
    g.dX = (g.a04 - g.f1) - (g.a02 - g.f2) ∧ g.dY = (g.a34 - g.f1) - (g.a23 - g.f2) := by
  have w2 : g.wm ≤ g.a02 := (min_le_left _ _).trans (min_le_left _ _)
  have w4 : g.wm ≤ g.a04 := (min_le_left _ _).trans (min_le_right _ _)
  have w23 : g.wm ≤ g.a23 := (min_le_right _ _).trans (min_le_left _ _)
  have w34 : g.wm ≤ g.a34 := (min_le_right _ _).trans (min_le_right _ _)
  have A1 : g.a02 ≤ g.A := le_max_left _ _
  have A2 : g.a03 ≤ g.A := by unfold A; simp [le_max_iff]
  have A3 : g.a04 ≤ g.A := by unfold A; simp [le_max_iff]
  have A4 : g.a23 ≤ g.A := by unfold A; simp [le_max_iff]
  have A5 : g.a24 ≤ g.A := by unfold A; simp [le_max_iff]
  have A6 : g.a34 ≤ g.A := by unfold A; simp [le_max_iff]
  have K1 : g.k1 ≤ g.K := le_max_left _ _
  have K3 : g.k3 ≤ g.K := le_max_right _ _
  have s2 : g.sg = g.f2 + g.h2 := by unfold sg f2 f1 h1 h2; ring
  have w0 : 0 < g.wm := by
    have := H.H4c
    linarith
  exact ⟨w0, w2, w4, w23, w34, A1, A2, A3, A4, A5, A6,
    (w4.trans B.k3).trans K3, K1, K3, rfl, s2, rfl, rfl, rfl, rfl,
    le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _), le_max_left _ _,
    (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _), rfl, rfl⟩

end G

open G

variable {g : G}

set_option hygiene false in
/-- Puts all the numerical facts in the context. -/
macro "nums " B:ident H:ident : tactic => `(tactic|
  (have Hb := ($B).p0; have Hh1 := ($B).h1; have Hh2 := ($B).h2; have Hk1 := ($B).k1;
   have Hk3 := ($B).k3
   obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19,
     n20, n21, n22, n23, n24, n25, n26, n27, n28⟩ := G.nums $B $H
   have H2 := ($H).H2; have H3a := ($H).H3a
   have H3b := ($H).H3b; have H3c := ($H).H3c; have H3d := ($H).H3d; have H4a := ($H).H4a
   have H4b := ($H).H4b; have H4c := ($H).H4c; have H7 := ($H).H7))

/-! ## The set `W` -/

noncomputable def lu (g : G) (X Y : ℝ) : ℝ := max (g.a04 - X) (max (g.a34 - Y) g.f1)
noncomputable def lv (g : G) (X Y : ℝ) : ℝ := max (g.a02 - X) (max (g.a23 - Y) g.f2)

/-- 1. Surface. -/
def Surf (g : G) (X v Y u : ℝ) : Prop :=
  0 ≤ X ∧ 0 ≤ Y ∧ g.a03 ≤ X + Y ∧ lu g X Y + lv g X Y ≤ g.q - X - Y ∧
    u = max (lu g X Y) (min (g.q - X - Y - lv g X Y)
      ((g.q - X - Y + max (-g.wm) (min g.wm (X - Y))) / 2)) ∧
    v = g.q - X - Y - u

/-- 2. Edges. -/
def Edge (g : G) (X v Y u : ℝ) : Prop :=
  ((u = g.f1 ∧ v = g.h1) ∨ (u = g.h2 ∧ v = g.f2)) ∧ X + Y = g.Bs ∧ g.xi ≤ X ∧ g.eta ≤ Y

/-- 3. Slivers. -/
def Sliver (g : G) (X v Y u : ℝ) : Prop :=
  (0 < g.dX ∧ v = g.h1 ∧ u = g.a04 - X ∧ Y = g.q - g.a04 - g.h1 ∧ g.a02 - g.f2 ≤ X ∧
    X ≤ g.a04 - g.f1) ∨
  (g.dX < 0 ∧ u = g.h2 ∧ v = g.a02 - X ∧ Y = g.q - g.a02 - g.h2 ∧ g.a04 - g.f1 ≤ X ∧
    X ≤ g.a02 - g.f2) ∨
  (0 < g.dY ∧ v = g.h1 ∧ u = g.a34 - Y ∧ X = g.q - g.a34 - g.h1 ∧ g.a23 - g.f2 ≤ Y ∧
    Y ≤ g.a34 - g.f1) ∨
  (g.dY < 0 ∧ u = g.h2 ∧ v = g.a23 - Y ∧ X = g.q - g.a23 - g.h2 ∧ g.a34 - g.f1 ≤ Y ∧
    Y ≤ g.a23 - g.f2)

/-- 4. Corners. -/
def Corner (g : G) (X v Y u : ℝ) : Prop :=
  X + Y = g.Bs ∧ u + v = g.sg ∧
    ((g.f1 + g.du ≤ u ∧ 0 ≤ v ∧ g.a02 ≤ v + X ∧ g.a23 ≤ v + Y) ∨
     (g.f2 + g.dv ≤ v ∧ 0 ≤ u ∧ g.a04 ≤ u + X ∧ g.a34 ≤ u + Y))

/-- 5. Starts (`X + Y = B*` is the condition that the total is `q`). -/
def Start (g : G) (X v Y u : ℝ) : Prop :=
  X + Y = g.Bs ∧
    ((0 < g.du ∧ u = g.f1 + g.du ∧ v = g.h1 - g.du ∧ g.a02 - g.h1 ≤ X ∧ g.a23 - g.h1 ≤ Y) ∨
     (0 < g.dv ∧ v = g.f2 + g.dv ∧ u = g.h2 - g.dv ∧ g.a04 - g.h2 ≤ X ∧ g.a34 - g.h2 ≤ Y))

/-- `W`. -/
def InW (g : G) (X v Y u : ℝ) : Prop :=
  Surf g X v Y u ∨ Edge g X v Y u ∨ Sliver g X v Y u ∨ Corner g X v Y u ∨ Start g X v Y u

/-! ### Parts 2-5 split into type A and type B -/

/-- The type A points of parts 2-5. -/
def PA (g : G) (X v Y u : ℝ) : Prop :=
  (u = g.f1 ∧ v = g.h1 ∧ X + Y = g.Bs ∧ g.xi ≤ X ∧ g.eta ≤ Y) ∨
  (0 < g.dX ∧ v = g.h1 ∧ u = g.a04 - X ∧ Y = g.q - g.a04 - g.h1 ∧ g.a02 - g.f2 ≤ X ∧
    X ≤ g.a04 - g.f1) ∨
  (0 < g.dY ∧ v = g.h1 ∧ u = g.a34 - Y ∧ X = g.q - g.a34 - g.h1 ∧ g.a23 - g.f2 ≤ Y ∧
    Y ≤ g.a34 - g.f1) ∨
  (X + Y = g.Bs ∧ u + v = g.sg ∧ g.f1 + g.du ≤ u ∧ 0 ≤ v ∧ g.a02 ≤ v + X ∧ g.a23 ≤ v + Y) ∨
  (X + Y = g.Bs ∧ 0 < g.du ∧ u = g.f1 + g.du ∧ v = g.h1 - g.du ∧ g.a02 - g.h1 ≤ X ∧
    g.a23 - g.h1 ≤ Y)

/-- The type B points of parts 2-5 are the images of type A points. -/
def PB (g : G) (X v Y u : ℝ) : Prop := PA g.tau Y u X v

lemma PB_iff (X v Y u : ℝ) : PB g X v Y u ↔
    (u = g.h2 ∧ v = g.f2 ∧ X + Y = g.Bs ∧ g.xi ≤ X ∧ g.eta ≤ Y) ∨
    (g.dY < 0 ∧ u = g.h2 ∧ v = g.a23 - Y ∧ X = g.q - g.a23 - g.h2 ∧ g.a34 - g.f1 ≤ Y ∧
      Y ≤ g.a23 - g.f2) ∨
    (g.dX < 0 ∧ u = g.h2 ∧ v = g.a02 - X ∧ Y = g.q - g.a02 - g.h2 ∧ g.a04 - g.f1 ≤ X ∧
      X ≤ g.a02 - g.f2) ∨
    (X + Y = g.Bs ∧ u + v = g.sg ∧ g.f2 + g.dv ≤ v ∧ 0 ≤ u ∧ g.a04 ≤ u + X ∧ g.a34 ≤ u + Y) ∨
    (X + Y = g.Bs ∧ 0 < g.dv ∧ v = g.f2 + g.dv ∧ u = g.h2 - g.dv ∧ g.a04 - g.h2 ≤ X ∧
      g.a34 - g.h2 ≤ Y) := by
  unfold PB PA
  rw [tau_f1, tau_f2, tau_h1, tau_Bs, tau_xi, tau_eta, tau_dX, tau_dY, tau_du, tau_sg, tau_q]
  show (v = g.f2 ∧ u = g.h2 ∧ Y + X = g.Bs ∧ g.eta ≤ Y ∧ g.xi ≤ X) ∨
      (0 < -g.dY ∧ u = g.h2 ∧ v = g.a23 - Y ∧ X = g.q - g.a23 - g.h2 ∧ g.a34 - g.f1 ≤ Y ∧
        Y ≤ g.a23 - g.f2) ∨
      (0 < -g.dX ∧ u = g.h2 ∧ v = g.a02 - X ∧ Y = g.q - g.a02 - g.h2 ∧ g.a04 - g.f1 ≤ X ∧
        X ≤ g.a02 - g.f2) ∨
      (Y + X = g.Bs ∧ v + u = g.sg ∧ g.f2 + g.dv ≤ v ∧ 0 ≤ u ∧ g.a34 ≤ u + Y ∧ g.a04 ≤ u + X) ∨
      (Y + X = g.Bs ∧ 0 < g.dv ∧ v = g.f2 + g.dv ∧ u = g.h2 - g.dv ∧ g.a34 - g.h2 ≤ Y ∧
        g.a04 - g.h2 ≤ X) ↔ _
  rw [neg_pos, neg_pos, add_comm Y X, add_comm v u]
  constructor <;> intro h <;> rcases h with h | h | h | h | h
  all_goals first
    | exact Or.inl ⟨h.2.1, h.1, h.2.2.1, h.2.2.2.2, h.2.2.2.1⟩
    | exact Or.inr (Or.inl h)
    | exact Or.inr (Or.inr (Or.inl h))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2,
        h.2.2.2.2.1⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2,
        h.2.2.2.2.1⟩)))

/-- The parts of the text are the surface and the two types. -/
lemma inW_iff (X v Y u : ℝ) : InW g X v Y u ↔ Surf g X v Y u ∨ PA g X v Y u ∨ PB g X v Y u := by
  rw [PB_iff]
  unfold InW PA Edge Sliver Corner Start
  constructor
  · rintro (h | ⟨h | h, k⟩ | h | ⟨k1, k2, h | h⟩ | ⟨k, h | h⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl (Or.inl ⟨h.1, h.2, k⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨h.1, h.2, k⟩))
    · rcases h with h | h | h | h
      · exact Or.inr (Or.inl (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨k1, k2, h⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k1, k2, h⟩)))))
    · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨k, h⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨k, h⟩)))))
  · rintro (h | (⟨h1, h2, k⟩ | h | h | ⟨k1, k2, h⟩ | ⟨k, h⟩) |
      (⟨h1, h2, k⟩ | h | h | ⟨k1, k2, h⟩ | ⟨k, h⟩))
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨Or.inl ⟨h1, h2⟩, k⟩)
    · exact Or.inr (Or.inr (Or.inl (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k1, k2, Or.inl h⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k, Or.inl h⟩)))
    · exact Or.inr (Or.inl ⟨Or.inr ⟨h1, h2⟩, k⟩)
    · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr h)))))
    · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k1, k2, Or.inr h⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k, Or.inr h⟩)))

lemma clip_compl (lo hi R t : ℝ) (h : lo + hi ≤ R) :
    R - max lo (min (R - hi) t) = max hi (min (R - lo) (R - t)) := by
  rcases le_total t (R - hi) with h1 | h1
  · rw [min_eq_right h1]
    rcases le_total t lo with h2 | h2
    · rw [max_eq_left h2, min_eq_left (by linarith : R - lo ≤ R - t),
        max_eq_right (by linarith : hi ≤ R - lo)]
    · rw [max_eq_right h2, min_eq_right (by linarith : R - t ≤ R - lo),
        max_eq_right (by linarith : hi ≤ R - t)]
  · rw [min_eq_left h1, max_eq_right (by linarith : lo ≤ R - hi),
      max_eq_left (le_trans (min_le_right _ _) (by linarith))]
    ring

lemma clip_neg (w d : ℝ) (w0 : 0 ≤ w) : max (-w) (min w (-d)) = -max (-w) (min w d) := by
  rcases le_total d (-w) with h1 | h1
  · rw [min_eq_right (by linarith : d ≤ w), max_eq_left h1,
      min_eq_left (by linarith : w ≤ -d), max_eq_right (by linarith : -w ≤ w)]; ring
  rcases le_total d w with h2 | h2
  · rw [min_eq_right h2, max_eq_right h1, min_eq_right (by linarith : -d ≤ w),
      max_eq_right (by linarith : -w ≤ -d)]
  · rw [min_eq_left h2, max_eq_right (by linarith : -w ≤ w),
      min_eq_right (by linarith : -d ≤ w), max_eq_left (by linarith : -d ≤ -w)]

lemma Surf.tau (B : g.Basic) (H : g.Core) {X v Y u : ℝ} (h : Surf g X v Y u) :
    Surf g.tau Y u X v := by
  obtain ⟨X0, Y0, XY, le, hu, hv⟩ := h
  have w0 : 0 ≤ g.wm := (G.nums B H).1.le
  have e1 : lu g.tau Y X = lv g X Y := by
    unfold lu lv; rw [tau_f1]
    show max (g.a23 - Y) (max (g.a02 - X) g.f2) = _
    exact max_left_comm _ _ _
  have e2 : lv g.tau Y X = lu g X Y := by
    unfold lu lv; rw [tau_f2]
    show max (g.a34 - Y) (max (g.a04 - X) g.f1) = _
    exact max_left_comm _ _ _
  have eR : g.tau.q - Y - X = g.q - X - Y := by rw [tau_q]; ring
  refine ⟨Y0, X0, by show g.a03 ≤ Y + X; linarith, ?_, ?_, ?_⟩
  · rw [e1, e2, eR]; linarith
  · rw [e1, e2, eR, tau_wm, show Y - X = -(X - Y) by ring, clip_neg _ _ w0, hv, hu,
      clip_compl _ _ _ _ le]
    congr 2
    ring
  · rw [eR, hv]; ring

/-- The symmetry maps `W` of `g` to `W` of `g.tau`. -/
lemma InW.tau (B : g.Basic) (H : g.Core) {X v Y u : ℝ} (h : InW g X v Y u) :
    InW g.tau Y u X v := by
  rw [inW_iff] at h ⊢
  rcases h with h | h | h
  · exact Or.inl (h.tau B H)
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

/-! ### Facts about the points -/

lemma factsA (B : g.Basic) (H : g.Core) {X v Y u : ℝ} (h : PA g X v Y u) :
    g.f1 ≤ u ∧ 0 ≤ v ∧ v ≤ g.h1 ∧ g.sg ≤ u + v ∧ u + v ≤ g.sg + g.du ∧ X + v + Y + u = g.q ∧
      g.a04 ≤ X + u ∧ g.a34 ≤ Y + u ∧ g.a02 - g.f2 ≤ X ∧ g.a23 - g.f2 ≤ Y ∧ 0 ≤ X ∧ 0 ≤ Y := by
  nums B H
  have x1 : g.a04 - g.f1 ≤ g.xi := le_max_left _ _
  have x2 : g.a02 - g.f2 ≤ g.xi := le_max_right _ _
  have y1 : g.a34 - g.f1 ≤ g.eta := le_max_left _ _
  have y2 : g.a23 - g.f2 ≤ g.eta := le_max_right _ _
  rcases h with ⟨e1, e2, e3, e4, e5⟩ | ⟨d, e2, e1, e3, e4, e5⟩ | ⟨d, e2, e1, e3, e4, e5⟩ |
    ⟨e3, s, e1, e2, e4, e5⟩ | ⟨e3, d, e1, e2, e4, e5⟩ <;>
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

lemma factsB (B : g.Basic) (H : g.Core) {X v Y u : ℝ} (h : PB g X v Y u) :
    g.f2 ≤ v ∧ 0 ≤ u ∧ u ≤ g.h2 ∧ g.sg ≤ u + v ∧ u + v ≤ g.sg + g.dv ∧ X + v + Y + u = g.q ∧
      g.a23 ≤ Y + v ∧ g.a02 ≤ X + v ∧ g.a34 - g.f1 ≤ Y ∧ g.a04 - g.f1 ≤ X ∧ 0 ≤ Y ∧ 0 ≤ X := by
  have F := factsA B.tau H.tau h
  rw [tau_f1, tau_f2, tau_h1, tau_sg, tau_du, tau_q] at F
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12⟩ := F
  exact ⟨c1, c2, c3, by linarith, by linarith, by linarith, c7, c8, c9, c10, c11, c12⟩

lemma factsS (B : g.Basic) (H : g.Core) {X v Y u : ℝ} (h : Surf g X v Y u) :
    g.f1 ≤ u ∧ g.f2 ≤ v ∧ g.a04 ≤ X + u ∧ g.a34 ≤ Y + u ∧ g.a02 ≤ X + v ∧ g.a23 ≤ Y + v ∧
      g.a24 ≤ u + v ∧ g.a03 ≤ X + Y ∧ X + v + Y + u = g.q ∧ 0 ≤ X ∧ 0 ≤ Y := by
  nums B H
  obtain ⟨X0, Y0, XY, le, hu, hv⟩ := h
  have u1 : lu g X Y ≤ u := hu ▸ le_max_left _ _
  have u2 : u ≤ g.q - X - Y - lv g X Y := hu ▸ max_le (by linarith) (min_le_left _ _)
  have v1 : lv g X Y ≤ v := by rw [hv]; linarith
  have l1 : g.a04 - X ≤ lu g X Y := le_max_left _ _
  have l2 : g.a34 - Y ≤ lu g X Y := (le_max_left _ _).trans (le_max_right _ _)
  have l3 : g.f1 ≤ lu g X Y := (le_max_right _ _).trans (le_max_right _ _)
  have m1 : g.a02 - X ≤ lv g X Y := le_max_left _ _
  have m2 : g.a23 - Y ≤ lv g X Y := (le_max_left _ _).trans (le_max_right _ _)
  have m3 : g.f2 ≤ lv g X Y := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, XY, ?_, X0, Y0⟩ <;> linarith

lemma InW.imp (B : g.Basic) (H : g.Core) {X v Y u : ℝ} (h : InW g X v Y u) :
    0 ≤ X ∧ 0 ≤ v ∧ 0 ≤ Y ∧ 0 ≤ u ∧ X + v + Y + u = g.q ∧ g.a03 ≤ X + Y := by
  nums B H
  rcases (inW_iff _ _ _ _).1 h with h | h | h
  · obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ := factsS B H h
    exact ⟨c10, by linarith, c11, by linarith, c9, c8⟩
  · obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12⟩ := factsA B H h
    exact ⟨c11, c2, c12, by linarith, c6, by linarith⟩
  · obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12⟩ := factsB B H h
    exact ⟨c12, by linarith, c11, c2, c6, by linarith⟩

/-! ## Internal stability -/

/-- The pair `{2,4}`, against a type A point. -/
lemma int24 (B : g.Basic) (H : g.Core) {X v Y u X' v' Y' u' : ℝ} (hx : InW g X v Y u)
    (hy : PA g X' v' Y' u') (h1 : u' < u) (h2 : v' < v) (le : u + v ≤ g.a24) : False := by
  nums B H
  have Fy := factsA B H hy
  have shape : ∀ {X v Y u : ℝ}, PA g X v Y u →
      (v = g.h1 ∧ u ≤ g.f1 + g.du) ∨ (u + v = g.sg ∧ g.f1 + g.du ≤ u) := by
    rintro X v Y u (⟨e1, e2, -⟩ | ⟨d, e2, e1, e3, e4, e5⟩ | ⟨d, e2, e1, e3, e4, e5⟩ |
      ⟨e3, s, e1, -⟩ | ⟨e3, d, e1, e2, -⟩)
    · exact Or.inl ⟨e2, by linarith⟩
    · exact Or.inl ⟨e2, by linarith⟩
    · exact Or.inl ⟨e2, by linarith⟩
    · exact Or.inr ⟨s, e1⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  rcases (inW_iff _ _ _ _).1 hx with hx | hx | hx
  · obtain ⟨c1, c2, -⟩ := factsS B H hx
    linarith [Fy.1]
  · have Fx := factsA B H hx
    rcases shape hy with ⟨e, -⟩ | ⟨s, k⟩
    · linarith [Fx.2.2.1]
    · rcases shape hx with ⟨e, k'⟩ | ⟨s', -⟩ <;> linarith
  · have Fx := factsB B H hx
    linarith [Fx.2.2.1, Fy.1]

/-- The pairs `{0,2}` and `{2,3}`, against a type A point. -/
lemma int02 (B : g.Basic) (H : g.Core) {X v Y u X' v' Y' u' : ℝ} (hx : InW g X v Y u)
    (hy : PA g X' v' Y' u') (h2 : v' < v) :
    ¬ (X' < X ∧ X + v ≤ g.a02) ∧ ¬ (Y' < Y ∧ Y + v ≤ g.a23) := by
  nums B H
  have Fy := factsA B H hy
  have shape : ∀ {X v Y u : ℝ}, PA g X v Y u → v = g.h1 ∨ (v ≤ g.h1 - g.du ∧
      ((g.a02 ≤ v + X ∧ g.a23 ≤ v + Y) ∨
        (v = g.h1 - g.du ∧ g.a02 - g.h1 ≤ X ∧ g.a23 - g.h1 ≤ Y))) := by
    rintro X v Y u (⟨-, e2, -⟩ | ⟨-, e2, -⟩ | ⟨-, e2, -⟩ |
      ⟨e3, s, e1, e2, e4, e5⟩ | ⟨e3, d, e1, e2, e4, e5⟩)
    · exact Or.inl e2
    · exact Or.inl e2
    · exact Or.inl e2
    · exact Or.inr ⟨by linarith, Or.inl ⟨e4, e5⟩⟩
    · exact Or.inr ⟨e2.le, Or.inr ⟨e2, e4, e5⟩⟩
  rcases (inW_iff _ _ _ _).1 hx with hx | hx | hx
  · obtain ⟨c1, c2, c3, c4, c5, c6, -⟩ := factsS B H hx
    constructor <;> rintro ⟨h1, le⟩
    · linarith [Fy.2.2.2.2.2.2.2.2.1]
    · linarith [Fy.2.2.2.2.2.2.2.2.2.1]
  · have Fx := factsA B H hx
    constructor <;> rintro ⟨h1, le⟩
    all_goals
      rcases shape hy with e | ⟨k, ⟨y1, y2⟩ | ⟨e, y1, y2⟩⟩
      · linarith [Fx.2.2.1]
      · linarith
      · rcases shape hx with e' | ⟨k', -⟩ <;> linarith
  · have Fx := factsB B H hx
    constructor <;> rintro ⟨h1, le⟩
    · linarith [Fx.1, Fy.2.2.2.2.2.2.2.2.1]
    · linarith [Fx.1, Fy.2.2.2.2.2.2.2.2.2.1]

/-- `v` on the surface, as a median. -/
lemma surf_v (B : g.Basic) (H : g.Core) {X v Y u : ℝ} (h : Surf g X v Y u) :
    v = max (lv g X Y) (min (g.q - X - Y - lu g X Y)
      (max ((g.q - X - Y - g.wm) / 2) (min ((g.q - X - Y + g.wm) / 2) (g.q / 2 - X)))) := by
  have w0 : 0 ≤ g.wm := (G.nums B H).1.le
  obtain ⟨X0, Y0, XY, le, hu, hv⟩ := h
  have e : g.q - X - Y - (g.q - X - Y + max (-g.wm) (min g.wm (X - Y))) / 2 =
      max ((g.q - X - Y - g.wm) / 2) (min ((g.q - X - Y + g.wm) / 2) (g.q / 2 - X)) := by
    have := NearEqual.clip (g.q - X - Y) g.wm (X - Y) w0
    rw [show (g.q - X - Y - (X - Y)) / 2 = g.q / 2 - X by ring] at this
    rw [← this]; ring
  rw [hv, hu, clip_compl _ _ _ _ le, e]

/-- The strong triple `{0,2,3}`. -/
lemma int_strong (B : g.Basic) (H : g.Core) {X v Y u X' v' Y' u' : ℝ} (hx : InW g X v Y u)
    (hy : InW g X' v' Y' u') (h0 : X' < X) (h2 : v' < v) (h3 : Y' < Y)
    (le : X + v + Y ≤ g.s2) : False := by
  nums B H
  have uh : g.h2 ≤ u := by
    have := (hx.imp B H).2.2.2.2.1
    unfold G.h2; linarith
  rcases (inW_iff _ _ _ _).1 hy with hy | hy | hy
  · obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, -⟩ := factsS B H hy
    rcases (inW_iff _ _ _ _).1 hx with hx | hx | hx
    · have e1 := surf_v B H hx
      have e2 := surf_v B H hy
      have m1 : lv g X Y ≤ lv g X' Y' :=
        max_le_max (by linarith) (max_le_max (by linarith) le_rfl)
      have m2 : g.q - X - Y - lu g X Y ≤ g.q - X' - Y' - lu g X' Y' := by
        have : lu g X' Y' ≤ lu g X Y + ((X + Y) - (X' + Y')) := by
          have l1 : g.a04 - X ≤ lu g X Y := le_max_left _ _
          have l2 : g.a34 - Y ≤ lu g X Y := (le_max_left _ _).trans (le_max_right _ _)
          have l3 : g.f1 ≤ lu g X Y := (le_max_right _ _).trans (le_max_right _ _)
          exact max_le (by linarith) (max_le (by linarith) (by linarith))
        linarith
      have : v ≤ v' := by
        rw [e1, e2]
        exact max_le_max m1 (min_le_min m2 (max_le_max (by linarith)
          (min_le_min (by linarith) (by linarith))))
      linarith
    · linarith [(factsA B H hx).2.2.1]
    · have Fx := factsB B H hx
      have eu : u = g.h2 := le_antisymm Fx.2.2.1 uh
      rcases (PB_iff _ _ _ _).1 hx with ⟨-, e2, -⟩ | ⟨d, -, e2, -⟩ | ⟨d, -, e2, -⟩ |
        ⟨e3, s, e1, e2, e4, e5⟩ | ⟨e3, d, e1, e2, e4, e5⟩
      · linarith
      · linarith
      · linarith
      · linarith
      · linarith
  all_goals
    have sumy : g.sg ≤ u' + v' ∧ X' + v' + Y' + u' = g.q ∧ u' + v' ≤ g.sg + max g.du g.dv := by
      first
        | exact ⟨(factsA B H hy).2.2.2.1, (factsA B H hy).2.2.2.2.2.1,
            (factsA B H hy).2.2.2.2.1.trans (by linarith [le_max_left g.du g.dv])⟩
        | exact ⟨(factsB B H hy).2.2.2.1, (factsB B H hy).2.2.2.2.2.1,
            (factsB B H hy).2.2.2.2.1.trans (by linarith [le_max_right g.du g.dv])⟩
    have mk : max g.du g.dv < g.kap := max_lt H.H3a H.H3b
    rcases (inW_iff _ _ _ _).1 hx with hx | hx | hx
    · obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, -⟩ := factsS B H hx
      linarith [sumy.2.1, sumy.2.2]
  -- `y` of type A or B and `x` of type A or B
  all_goals
    have sx : g.sg ≤ u + v ∧ X + v + Y + u = g.q := by
      first
        | exact ⟨(factsA B H hx).2.2.2.1, (factsA B H hx).2.2.2.2.2.1⟩
        | exact ⟨(factsB B H hx).2.2.2.1, (factsB B H hx).2.2.2.2.2.1⟩
    have big : g.sg < u' + v' := by linarith [sx.1, sx.2, sumy.2.1]
    have slivers : (0 < g.dX ∧ v' = g.h1 ∧ Y' = g.q - g.a04 - g.h1 ∧ X' ≤ g.a04 - g.f1) ∨
        (0 < g.dY ∧ v' = g.h1 ∧ X' = g.q - g.a34 - g.h1 ∧ Y' ≤ g.a34 - g.f1) ∨
        (g.dX < 0 ∧ v' = g.a02 - X' ∧ Y' = g.q - g.a02 - g.h2 ∧ X' ≤ g.a02 - g.f2) ∨
        (g.dY < 0 ∧ v' = g.a23 - Y' ∧ X' = g.q - g.a23 - g.h2 ∧ Y' ≤ g.a23 - g.f2) := by
      first
        | rcases hy with ⟨e1, e2, -⟩ | ⟨d, e2, e1, e3, e4, e5⟩ | ⟨d, e2, e1, e3, e4, e5⟩ |
            ⟨e3, s, -⟩ | ⟨e3, d, e1, e2, -⟩
          · exfalso; linarith
          · exact Or.inl ⟨d, e2, e3, e5⟩
          · exact Or.inr (Or.inl ⟨d, e2, e3, e5⟩)
          · exfalso; linarith
          · exfalso; linarith
        | rcases (PB_iff _ _ _ _).1 hy with ⟨e1, e2, -⟩ | ⟨d, e1, e2, e3, e4, e5⟩ |
            ⟨d, e1, e2, e3, e4, e5⟩ | ⟨e3, s, -⟩ | ⟨e3, d, e1, e2, -⟩
          · exfalso; linarith
          · exact Or.inr (Or.inr (Or.inr ⟨d, e2, e3, e5⟩))
          · exact Or.inr (Or.inr (Or.inl ⟨d, e2, e3, e5⟩))
          · exfalso; linarith
          · exfalso; linarith
  all_goals
    first
    | have Fx := factsA B H hx
      rcases slivers with ⟨d, e, -⟩ | ⟨d, e, -⟩ | ⟨d, e, e', f⟩ | ⟨d, e, e', f⟩
      · linarith [Fx.2.2.1]
      · linarith [Fx.2.2.1]
      · linarith [Fx.2.2.1]
      · linarith [Fx.2.2.1]
    | have Fx := factsB B H hx
      have eu : u = g.h2 := le_antisymm Fx.2.2.1 uh
      have shx : (v = g.f2 ∧ X + Y = g.Bs ∧ g.a04 - g.f1 ≤ X ∧ g.a02 - g.f2 ≤ X ∧
            g.a34 - g.f1 ≤ Y ∧ g.a23 - g.f2 ≤ Y) ∨
          (g.dY < 0 ∧ v = g.a23 - Y ∧ X = g.q - g.a23 - g.h2 ∧ Y ≤ g.a23 - g.f2) ∨
          (g.dX < 0 ∧ v = g.a02 - X ∧ Y = g.q - g.a02 - g.h2 ∧ X ≤ g.a02 - g.f2) ∨
          (g.dv = 0 ∧ v = g.f2 ∧ X + Y = g.Bs ∧ g.a04 ≤ g.h2 + X ∧ g.a34 ≤ g.h2 + Y) := by
        rcases (PB_iff _ _ _ _).1 hx with ⟨e1, e2, e3, e4, e5⟩ | ⟨d, e1, e2, e3, e4, e5⟩ |
          ⟨d, e1, e2, e3, e4, e5⟩ | ⟨e3, s, e1, e2, e4, e5⟩ | ⟨e3, d, e1, e2, -⟩
        · exact Or.inl ⟨e2, e3, (le_max_left _ _).trans e4, (le_max_right _ _).trans e4,
            (le_max_left _ _).trans e5, (le_max_right _ _).trans e5⟩
        · exact Or.inr (Or.inl ⟨d, e2, e3, e5⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨d, e2, e3, e5⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith, e3, by linarith, by linarith⟩))
        · exfalso; linarith
      rcases slivers with ⟨d, e, e', f⟩ | ⟨d, e, e', f⟩ | ⟨d, e, e', f⟩ | ⟨d, e, e', f⟩ <;>
      rcases shx with ⟨k, k', k1, k2, k3, k4⟩ | ⟨k, k', k'', k1⟩ | ⟨k, k', k'', k1⟩ |
        ⟨k, k', k'', k1, k2⟩ <;>
      linarith

/-- The weak triple `{2,3,4}`. -/
lemma int_weak (B : g.Basic) (H : g.Core) {X v Y u X' v' Y' u' : ℝ} (hx : InW g X v Y u)
    (hy : InW g X' v' Y' u') (h2 : v' < v) (h3 : Y' < Y) (h4 : u' < u)
    (le : v + Y + u ≤ g.r0) : False := by
  nums B H
  have H5a := H.H5a; have H5b := H.H5b; have H5c := H.H5c
  have q1 := (hx.imp B H).2.2.2.2.1
  have q2 := (hy.imp B H).2.2.2.2.1
  have mk : max g.du g.dv < g.kap := max_lt H.H3a H.H3b
  -- `x` of type A or B
  have typed : ∀ {X v Y u : ℝ}, PA g X v Y u ∨ PB g X v Y u →
      g.sg ≤ u + v ∧ u + v < g.a24 ∧ (g.a23 - g.f2 ≤ Y ∨ g.a34 - g.f1 ≤ Y) := by
    rintro X v Y u (h | h)
    · have F := factsA B H h
      exact ⟨F.2.2.2.1, by linarith [F.2.2.2.2.1], Or.inl F.2.2.2.2.2.2.2.2.2.1⟩
    · have F := factsB B H h
      exact ⟨F.2.2.2.1, by linarith [F.2.2.2.2.1], Or.inr F.2.2.2.2.2.2.2.2.1⟩
  rcases (inW_iff _ _ _ _).1 hx with hx | hx
  · obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ := factsS B H hx
    rcases (inW_iff _ _ _ _).1 hy with hy | hy
    · obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11⟩ := factsS B H hy
      have XY : g.wm ≤ X - Y := by linarith
      have δ : max (-g.wm) (min g.wm (X - Y)) = g.wm := by
        rw [min_eq_left XY, max_eq_right (by linarith)]
      have ev : v = lv g X Y := by
        obtain ⟨-, -, -, le', hu, hv⟩ := hx
        have l3 : g.f2 ≤ lv g X Y := (le_max_right _ _).trans (le_max_right _ _)
        rw [hv, hu, clip_compl _ _ _ _ le', δ]
        refine max_eq_left (le_trans (min_le_right _ _) ?_)
        linarith
      have : lv g X Y ≤ lv g X' Y' := by
        have m2 : g.a23 - Y' ≤ lv g X' Y' := (le_max_left _ _).trans (le_max_right _ _)
        have m3 : g.f2 ≤ lv g X' Y' := (le_max_right _ _).trans (le_max_right _ _)
        exact max_le (by linarith) (max_le (by linarith) m3)
      have v1 : lv g X' Y' ≤ v' := by
        obtain ⟨-, -, -, le', hu, hv⟩ := hy
        have : u' ≤ g.q - X' - Y' - lv g X' Y' := hu ▸ max_le (by linarith) (min_le_left _ _)
        rw [hv]; linarith
      linarith
    · have F := typed hy
      rcases F.2.2 with k | k <;> linarith [F.1]
  · have F := typed hx
    rcases (inW_iff _ _ _ _).1 hy with hy | hy
    · have G := factsS B H hy
      linarith [G.2.2.2.2.2.2.1, F.2.1]
    · have G := typed hy
      rcases G.2.2 with k | k <;> linarith [F.1]

/-! ## Dominance -/

/-- `x` dominates `z` through a pair or a triple of `T`. -/
def Dom4 (g : G) (X v Y u z0 z2 z3 z4 : ℝ) : Prop :=
  (z0 < X ∧ z3 < Y ∧ X + Y ≤ g.a03) ∨ (z0 < X ∧ z2 < v ∧ X + v ≤ g.a02) ∨
  (z0 < X ∧ z4 < u ∧ X + u ≤ g.a04) ∨ (z3 < Y ∧ z2 < v ∧ Y + v ≤ g.a23) ∨
  (z3 < Y ∧ z4 < u ∧ Y + u ≤ g.a34) ∨ (z4 < u ∧ z2 < v ∧ u + v ≤ g.a24) ∨
  (z0 < X ∧ z2 < v ∧ z3 < Y ∧ X + v + Y ≤ g.s2) ∨
  (z0 < X ∧ z3 < Y ∧ z4 < u ∧ X + Y + u ≤ g.s1) ∨
  (z2 < v ∧ z3 < Y ∧ z4 < u ∧ v + Y + u ≤ g.r0) ∨
  (z0 < X ∧ z2 < v ∧ z4 < u ∧ X + v + u ≤ g.r3)

lemma Dom4.tau {X v Y u z0 z2 z3 z4 : ℝ} (h : Dom4 g.tau X v Y u z0 z2 z3 z4) :
    Dom4 g Y u X v z3 z4 z0 z2 := by
  unfold Dom4 at h ⊢
  change (z0 < X ∧ z3 < Y ∧ X + Y ≤ g.a03) ∨ (z0 < X ∧ z2 < v ∧ X + v ≤ g.a34) ∨
    (z0 < X ∧ z4 < u ∧ X + u ≤ g.a23) ∨ (z3 < Y ∧ z2 < v ∧ Y + v ≤ g.a04) ∨
    (z3 < Y ∧ z4 < u ∧ Y + u ≤ g.a02) ∨ (z4 < u ∧ z2 < v ∧ u + v ≤ g.a24) ∨
    (z0 < X ∧ z2 < v ∧ z3 < Y ∧ X + v + Y ≤ g.s1) ∨
    (z0 < X ∧ z3 < Y ∧ z4 < u ∧ X + Y + u ≤ g.s2) ∨
    (z2 < v ∧ z3 < Y ∧ z4 < u ∧ v + Y + u ≤ g.r3) ∨
    (z0 < X ∧ z2 < v ∧ z4 < u ∧ X + v + u ≤ g.r0) at h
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

/-- **Internal stability** of `W`. -/
theorem internal (B : g.Basic) (H : g.Core) {X v Y u X' v' Y' u' : ℝ} (hx : InW g X v Y u)
    (hy : InW g X' v' Y' u') : ¬ Dom4 g X v Y u X' v' Y' u' := by
  nums B H
  have mk : max g.du g.dv < g.kap := max_lt H.H3a H.H3b
  have low : ∀ {X v Y u : ℝ}, InW g X v Y u → g.a03 ≤ X + Y := fun h => (h.imp B H).2.2.2.2.2
  have hx' := hx.tau B H
  have hy' := hy.tau B H
  -- which points can violate which pairs
  have viol : ∀ {X v Y u : ℝ}, InW g X v Y u →
      (v + u < g.a24 ∨ X + v < g.a02 ∨ Y + v < g.a23 → PA g X v Y u ∨
        (v + u < g.a24 → PB g X v Y u)) := by
    intro X v Y u h k
    rcases (inW_iff _ _ _ _).1 h with h | h | h
    · have F := factsS B H h
      rcases k with k | k | k
      · linarith [F.2.2.2.2.2.2.1]
      · linarith [F.2.2.2.2.1]
      · linarith [F.2.2.2.2.2.1]
    · exact Or.inl h
    · exact Or.inr fun _ => h
  have typeA : ∀ {X v Y u : ℝ}, InW g X v Y u → X + v < g.a02 ∨ Y + v < g.a23 → PA g X v Y u := by
    intro X v Y u h k
    rcases (inW_iff _ _ _ _).1 h with h | h | h
    · have F := factsS B H h
      rcases k with k | k
      · linarith [F.2.2.2.2.1]
      · linarith [F.2.2.2.2.2.1]
    · exact h
    · have F := factsB B H h
      rcases k with k | k
      · linarith [F.2.2.2.2.2.2.2.1]
      · linarith [F.2.2.2.2.2.2.1]
  have typeB : ∀ {X v Y u : ℝ}, InW g X v Y u → X + u < g.a04 ∨ Y + u < g.a34 →
      PA g.tau Y u X v := by
    intro X v Y u h k
    rcases (inW_iff _ _ _ _).1 h with h | h | h
    · have F := factsS B H h
      rcases k with k | k
      · linarith [F.2.2.1]
      · linarith [F.2.2.2.1]
    · have F := factsA B H h
      rcases k with k | k
      · linarith [F.2.2.2.2.2.2.1]
      · linarith [F.2.2.2.2.2.2.2.1]
    · exact h
  intro h
  unfold Dom4 at h
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
    ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · linarith [low hy]
  · exact (int02 B H hx (typeA hy (Or.inl (by linarith))) h2).1 ⟨h1, h3⟩
  · -- `{0,4}` is `{2,3}` after the symmetry
    exact (int02 B.tau H.tau hx' (typeB hy (Or.inl (by linarith))) h2).2 ⟨h1, h3⟩
  · exact (int02 B H hx (typeA hy (Or.inr (by linarith))) h2).2 ⟨h1, h3⟩
  · exact (int02 B.tau H.tau hx' (typeB hy (Or.inr (by linarith))) h2).1 ⟨h1, h3⟩
  · rcases (inW_iff _ _ _ _).1 hy with hy | hy | hy
    · have F := factsS B H hy
      linarith [F.2.2.2.2.2.2.1]
    · exact int24 B H hx hy h1 h2 h3
    · exact int24 B.tau H.tau hx' hy h2 h1 (by show v + u ≤ g.a24; linarith)
  · exact int_strong B H hx hy h1 h2 h3 h4
  · exact int_strong B.tau H.tau hx' hy' h2 h3 h1 (by show Y + u + X ≤ g.s1; linarith)
  · exact int_weak B H hx hy h1 h2 h3 h4
  · exact int_weak B.tau H.tau hx' hy' h3 h1 h2 (by show u + X + v ≤ g.r3; linarith)

/-! ## External stability -/

/-- Some point of `W` dominates `(z0, z2, z3, z4)`. -/
def Hit (g : G) (z0 z2 z3 z4 : ℝ) : Prop :=
  ∃ X v Y u, InW g X v Y u ∧ Dom4 g X v Y u z0 z2 z3 z4

lemma Hit.of_tau (B : g.Basic) (H : g.Core) {z0 z2 z3 z4 : ℝ} (h : Hit g.tau z3 z4 z0 z2) :
    Hit g z0 z2 z3 z4 := by
  obtain ⟨X, v, Y, u, hx, hd⟩ := h
  have := hx.tau B.tau H.tau
  exact ⟨Y, u, X, v, this, hd.tau⟩

lemma surf_point (X Y : ℝ) (X0 : 0 ≤ X) (Y0 : 0 ≤ Y) (XY : g.a03 ≤ X + Y)
    (S : lu g X Y + lv g X Y ≤ g.q - X - Y) : ∃ v u, Surf g X v Y u :=
  ⟨_, _, X0, Y0, XY, S, rfl, rfl⟩

/-- A surface point with `u + v = lu + lv`. -/
lemma surf_tight (X v Y u : ℝ) (X0 : 0 ≤ X) (Y0 : 0 ≤ Y) (XY : g.a03 ≤ X + Y)
    (eu : lu g X Y = u) (ev : lv g X Y = v) (s : X + v + Y + u = g.q) : Surf g X v Y u := by
  have e : g.q - X - Y = u + v := by linarith
  refine ⟨X0, Y0, XY, by rw [eu, ev, e], ?_, by rw [e]; ring⟩
  rw [eu, ev, e, add_sub_cancel_right]
  exact (max_eq_left (min_le_left _ _)).symm

lemma face (B : g.Basic) (H : g.Core) {z0 z3 : ℝ} (h0 : 0 ≤ z0) (h3 : 0 ≤ z3)
    (s : z0 + z3 < g.a03) :
    ∃ X v Y u, InW g X v Y u ∧ z0 < X ∧ z3 < Y ∧ X + Y ≤ g.a03 := by
  nums B H
  set X := z0 + (g.a03 - z0 - z3) / 2 with hX
  have Xa : X ≤ g.a03 := by linarith
  have X0 : 0 ≤ X := by linarith
  have Y0 : 0 ≤ g.a03 - X := by linarith
  have l1 : lu g X (g.a03 - X) ≤ g.A := max_le (by linarith) (max_le (by linarith) (by linarith))
  have l2 : lv g X (g.a03 - X) ≤ g.A := max_le (by linarith) (max_le (by linarith) (by linarith))
  obtain ⟨v, u, h⟩ := surf_point (g := g) X (g.a03 - X) X0 Y0 (by linarith) (by linarith)
  exact ⟨X, v, g.a03 - X, u, Or.inl h, by linarith, by linarith, by linarith⟩

/-- The curve `Y = 0` of the surface. -/
lemma curve (B : g.Basic) (H0 : g.Hyp) {z0 z4 : ℝ} (b : z0 < g.q - g.wm - 2 * g.k1)
    (c : z4 < (g.q - max g.a03 g.wm + g.wm) / 2) (a : z0 + 2 * z4 < g.q + g.wm) :
    ∃ X v u, InW g X v 0 u ∧ z0 < X ∧ z4 < u ∧ X + u ≤ g.q - g.k1 := by
  have H := H0.core B
  have H1a := H0.H1a; have H1b := H0.H1b; have H6 := H0.H6
  nums B H
  set x0 := max g.a03 g.wm with hx0
  have x1 : g.a03 ≤ x0 := le_max_left _ _
  have x2 : g.wm ≤ x0 := le_max_right _ _
  have xA : x0 ≤ g.A := max_le n7 (n2.trans n6)
  have ne : x0 ≤ g.q - g.wm - 2 * g.k1 := by linarith
  have lo : max z0 x0 ≤ min (g.q - g.wm - 2 * g.k1) (g.q + g.wm - 2 * z4) :=
    max_le (le_min b.le (by linarith)) (le_min ne (by linarith))
  have lo' : max z0 x0 < g.q + g.wm - 2 * z4 := max_lt (by linarith) (by linarith)
  have m1 := min_le_left (g.q - g.wm - 2 * g.k1) (g.q + g.wm - 2 * z4)
  have m2 := min_le_right (g.q - g.wm - 2 * g.k1) (g.q + g.wm - 2 * z4)
  have r1 := le_max_left z0 x0
  have r2 := le_max_right z0 x0
  set X := (max z0 x0 + min (g.q - g.wm - 2 * g.k1) (g.q + g.wm - 2 * z4)) / 2 with hX
  have Xx : x0 ≤ X := by linarith
  have Xq : X ≤ g.q - g.wm - 2 * g.k1 := by linarith
  have zX : z0 < X := by
    rcases lt_or_ge z0 x0 with h | h
    · linarith
    · have : max z0 x0 = z0 := max_eq_left h
      have : z0 < min (g.q - g.wm - 2 * g.k1) (g.q + g.wm - 2 * z4) := lt_min b (by linarith)
      linarith
  have l1 : lu g X 0 ≤ (g.q - X + g.wm) / 2 :=
    max_le (by linarith) (max_le (by linarith) (by linarith))
  have l2 : lv g X 0 ≤ (g.q - X - g.wm) / 2 :=
    max_le (by linarith) (max_le (by linarith) (by linarith))
  have h : Surf g X ((g.q - X - g.wm) / 2) 0 ((g.q - X + g.wm) / 2) := by
    refine ⟨by linarith, le_rfl, by linarith, by linarith, ?_, by ring⟩
    have δ : max (-g.wm) (min g.wm (X - 0)) = g.wm := by
      rw [sub_zero, min_eq_left (by linarith), max_eq_right (by linarith)]
    rw [δ, sub_zero, min_eq_right (by linarith), max_eq_right l1]
  exact ⟨X, _, _, Or.inl h, zX, by linarith, by linarith⟩

/-- What beats an imputation underpaying player `1`. -/
def Under4 (g : G) (X v Y u z0 z2 z3 z4 : ℝ) : Prop :=
  (z0 < X ∧ z3 < Y ∧ X + Y ≤ g.a03) ∨ (z0 < X ∧ z4 < u ∧ X + u ≤ g.q - g.k1) ∨
  (z3 < Y ∧ z2 < v ∧ Y + v ≤ g.q - g.k3)

/-- **(i)** Underpaid points. -/
theorem under4 (B : g.Basic) (H0 : g.Hyp) {z0 z2 z3 z4 : ℝ} (h0 : 0 ≤ z0) (h2 : 0 ≤ z2)
    (h3 : 0 ≤ z3) (h4 : 0 ≤ z4) (lo : g.q < z0 + z2 + z3 + z4) (hi : z0 + z2 + z3 + z4 ≤ 1) :
    ∃ X v Y u, InW g X v Y u ∧ Under4 g X v Y u z0 z2 z3 z4 := by
  have H := H0.core B
  have H1a := H0.H1a; have H1b := H0.H1b; have H6 := H0.H6
  nums B H
  by_cases f : z0 + z3 < g.a03
  · obtain ⟨X, v, Y, u, hx, k1, k2, k3⟩ := face B H h0 h3 f
    exact ⟨X, v, Y, u, hx, Or.inl ⟨k1, k2, k3⟩⟩
  have Bz : g.a03 ≤ z0 + z3 := not_lt.1 f
  set x0 := max g.a03 g.wm with hx0
  have xA : x0 ≤ g.A := max_le n7 (n2.trans n6)
  have wA : g.wm ≤ g.A := n2.trans n6
  have xx : x0 = g.a03 ∨ x0 = g.wm := max_choice _ _
  by_cases c0 : z0 < g.q - g.wm - 2 * g.k1 ∧ z4 < (g.q - x0 + g.wm) / 2 ∧
      z0 + 2 * z4 < g.q + g.wm
  · obtain ⟨X, v, u, hx, k1, k2, k3⟩ := curve B H0 c0.1 c0.2.1 c0.2.2
    exact ⟨X, v, 0, u, hx, Or.inr (Or.inl ⟨k1, k2, k3⟩)⟩
  by_cases c3 : z3 < g.q - g.wm - 2 * g.k3 ∧ z2 < (g.q - x0 + g.wm) / 2 ∧
      z3 + 2 * z2 < g.q + g.wm
  · obtain ⟨Y, u, v, hx, k1, k2, k3⟩ := curve B.tau H0.tau (z0 := z3) (z4 := z2)
      (by rw [tau_wm, tau_q]; exact c3.1) (by rw [tau_wm, tau_q]; exact c3.2.1)
      (by rw [tau_wm, tau_q]; exact c3.2.2)
    have := hx.tau B.tau H.tau
    exact ⟨0, v, Y, u, this, Or.inr (Or.inr ⟨k1, k2, k3⟩)⟩
  have m0 : g.q - g.wm - 2 * g.k1 ≤ z0 ∨ (g.q - x0 + g.wm) / 2 ≤ z4 ∨
      g.q + g.wm ≤ z0 + 2 * z4 := by
    by_contra h
    simp only [not_or, not_le] at h
    exact c0 h
  have m3 : g.q - g.wm - 2 * g.k3 ≤ z3 ∨ (g.q - x0 + g.wm) / 2 ≤ z2 ∨
      g.q + g.wm ≤ z3 + 2 * z2 := by
    by_contra h
    simp only [not_or, not_le] at h
    exact c3 h
  exfalso
  rcases m0 with k | k | k <;> rcases m3 with l | l | l
  · linarith
  · linarith
  · linarith
  · linarith
  · -- γγ
    rcases xx with x | x <;> linarith
  · -- γα
    by_cases z : (g.q - x0 + g.wm) / 2 ≤ z2
    · rcases xx with x | x <;> linarith
    · linarith
  · linarith
  · -- αγ
    by_cases z : (g.q - x0 + g.wm) / 2 ≤ z4
    · rcases xx with x | x <;> linarith
    · linarith
  · linarith

/-- (3a) for the pair `{0,4}`. -/
lemma pair04 (B : g.Basic) (H : g.Core) {z0 z2 z3 z4 : ℝ} (h0 : 0 ≤ z0) (h4 : 0 ≤ z4)
    (c : z0 < g.a04 - g.f1) (s : z0 + z4 < g.a04) : Hit g z0 z2 z3 z4 := by
  nums B H
  have m1 : z0 < min (g.a04 - g.f1) (g.a04 - z4) := lt_min c (by linarith)
  have m2 := min_le_left (g.a04 - g.f1) (g.a04 - z4)
  have m3 := min_le_right (g.a04 - g.f1) (g.a04 - z4)
  set X := (z0 + min (g.a04 - g.f1) (g.a04 - z4)) / 2 with hX
  have zX : z0 < X := by linarith
  have Xf : X < g.a04 - g.f1 := by linarith
  have Xz : X < g.a04 - z4 := by linarith
  set m := max (g.a02 - X) g.f2 with hm
  have mA : m ≤ g.A := max_le (by linarith) (by linarith)
  have mf : g.f2 ≤ m := le_max_right _ _
  set Y := g.q - g.a04 - m with hY
  have Ya : g.a23 ≤ Y := by linarith
  have Ya' : g.a34 ≤ Y := by linarith
  have eu : lu g X Y = g.a04 - X := by
    unfold lu
    exact max_eq_left (max_le (by linarith) (by linarith))
  have ev : lv g X Y = m := by
    unfold lv
    rw [max_eq_right (by linarith : g.a23 - Y ≤ g.f2)]
  have h := surf_tight (g := g) X m Y (g.a04 - X) (by linarith) (by linarith) (by linarith) eu ev
    (by linarith)
  exact ⟨_, _, _, _, Or.inl h, Or.inr (Or.inr (Or.inl ⟨zX, by linarith, by linarith⟩))⟩

/-- (3a) for the pair `{3,4}`. -/
lemma pair34 (B : g.Basic) (H : g.Core) {z0 z2 z3 z4 : ℝ} (h3 : 0 ≤ z3) (h4 : 0 ≤ z4)
    (c : z3 < g.a34 - g.f1) (s : z3 + z4 < g.a34) : Hit g z0 z2 z3 z4 := by
  nums B H
  have m1 : z3 < min (g.a34 - g.f1) (g.a34 - z4) := lt_min c (by linarith)
  have m2 := min_le_left (g.a34 - g.f1) (g.a34 - z4)
  have m3 := min_le_right (g.a34 - g.f1) (g.a34 - z4)
  set Y := (z3 + min (g.a34 - g.f1) (g.a34 - z4)) / 2 with hY
  have zY : z3 < Y := by linarith
  have Yf : Y < g.a34 - g.f1 := by linarith
  have Yz : Y < g.a34 - z4 := by linarith
  set m := max (g.a23 - Y) g.f2 with hm
  have mA : m ≤ g.A := max_le (by linarith) (by linarith)
  have mf : g.f2 ≤ m := le_max_right _ _
  set X := g.q - g.a34 - m with hX
  have Xa : g.a02 ≤ X := by linarith
  have Xa' : g.a04 ≤ X := by linarith
  have eu : lu g X Y = g.a34 - Y := by
    unfold lu
    rw [max_eq_left (by linarith : g.f1 ≤ g.a34 - Y), max_eq_right (by linarith)]
  have ev : lv g X Y = m := by
    unfold lv
    exact max_eq_right (by linarith)
  have h := surf_tight (g := g) X m Y (g.a34 - Y) (by linarith) (by linarith) (by linarith) eu ev
    (by linarith)
  exact ⟨_, _, _, _, Or.inl h,
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨zY, by linarith, by linarith⟩))))⟩

/-- (3d): `z4 ≥ f1`, `z2 < f2`, the pairs `04, 34` hold and `z0 ≥ a02 - f2`, `z3 ≥ a23 - f2`. -/
lemma extD (B : g.Basic) (H : g.Core) {z0 z2 z3 z4 : ℝ} (h0 : 0 ≤ z0) (h2 : 0 ≤ z2)
    (h3 : 0 ≤ z3) (c4 : g.f1 ≤ z4) (c2 : z2 < g.f2) (p04 : g.a04 ≤ z0 + z4)
    (p34 : g.a34 ≤ z3 + z4) (z0l : g.a02 - g.f2 ≤ z0) (z3l : g.a23 - g.f2 ≤ z3)
    (tot : z0 + z2 + z3 + z4 = g.q) (out : ¬ InW g z0 z2 z3 z4) : Hit g z0 z2 z3 z4 := by
  nums B H
  have x1 : g.a04 - g.f1 ≤ g.xi := le_max_left _ _
  have x2 : g.a02 - g.f2 ≤ g.xi := le_max_right _ _
  have y1 : g.a34 - g.f1 ≤ g.eta := le_max_left _ _
  have y2 : g.a23 - g.f2 ≤ g.eta := le_max_right _ _
  have xA : g.xi < g.A := max_lt (by linarith) (by linarith)
  have yA : g.eta < g.A := max_lt (by linarith) (by linarith)
  have big : g.A + g.A + g.A < g.Bs := by linarith
  by_cases b1 : max z0 g.xi + max z3 g.eta < g.Bs
  · have m1 := le_max_left z0 g.xi
    have m2 := le_max_right z0 g.xi
    have m3 := le_max_left z3 g.eta
    have m4 := le_max_right z3 g.eta
    set X := max z0 g.xi + (g.Bs - max z0 g.xi - max z3 g.eta) / 2 with hX
    have e : Edge g X g.f2 (g.Bs - X) g.h2 :=
      ⟨Or.inr ⟨rfl, rfl⟩, by ring, by linarith, by linarith⟩
    refine ⟨_, _, _, _, Or.inr (Or.inl e), ?_⟩
    have : X + g.f2 + (g.Bs - X) ≤ g.s2 := by unfold G.h2 at n16; linarith
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨by linarith, c2, by linarith, this⟩))))))
  by_cases b2 : z0 + z3 < g.Bs
  · by_cases z0x : z0 < g.xi
    · have exi : g.xi = g.a04 - g.f1 := by
        unfold G.xi
        rcases max_cases (g.a04 - g.f1) (g.a02 - g.f2) with ⟨e, -⟩ | ⟨e, -⟩
        · exact e
        · exfalso; unfold G.xi at z0x; rw [e] at z0x; linarith
      have dXp : 0 < g.dX := by linarith
      have z3e : max z3 g.eta = z3 := by
        refine max_eq_left ?_
        by_contra k
        rw [not_le] at k
        rw [max_eq_right z0x.le, max_eq_right k.le] at b1
        exact b1 (by linarith)
      rw [max_eq_right z0x.le, z3e] at b1
      have z2h : z2 ≤ g.h1 := by linarith
      rcases z2h.eq_or_lt with e | lt
      · refine absurd (Or.inr (Or.inr (Or.inl (Or.inl ⟨dXp, e, ?_, ?_, z0l, ?_⟩)))) out
        all_goals linarith
      have s : Sliver g g.xi g.h1 (g.q - g.a04 - g.h1) (g.a04 - g.xi) :=
        Or.inl ⟨dXp, rfl, rfl, rfl, x2, exi.le⟩
      refine ⟨_, _, _, _, Or.inr (Or.inr (Or.inl s)),
        Or.inr (Or.inl ⟨z0x, lt, ?_⟩)⟩
      linarith
    · have z3y : z3 < g.eta := by
        by_contra k
        rw [not_lt] at z0x k
        rw [max_eq_left z0x, max_eq_left k] at b1
        exact b1 b2
      have eeta : g.eta = g.a34 - g.f1 := by
        unfold G.eta
        rcases max_cases (g.a34 - g.f1) (g.a23 - g.f2) with ⟨e, -⟩ | ⟨e, -⟩
        · exact e
        · exfalso; unfold G.eta at z3y; rw [e] at z3y; linarith
      have dYp : 0 < g.dY := by linarith
      rw [not_lt] at z0x
      rw [max_eq_left z0x, max_eq_right z3y.le] at b1
      have z2h : z2 ≤ g.h1 := by linarith
      rcases z2h.eq_or_lt with e | lt
      · refine absurd (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl
          ⟨dYp, e, ?_, ?_, z3l, ?_⟩)))))) out
        all_goals linarith
      have s : Sliver g (g.q - g.a34 - g.h1) g.h1 g.eta (g.a34 - g.eta) :=
        Or.inr (Or.inr (Or.inl ⟨dYp, rfl, rfl, rfl, y2, eeta.le⟩))
      refine ⟨_, _, _, _, Or.inr (Or.inr (Or.inl s)),
        Or.inr (Or.inr (Or.inr (Or.inl ⟨z3y, lt, ?_⟩)))⟩
      linarith
  rw [not_lt] at b2
  have Ssg : z2 + z4 ≤ g.sg := by linarith
  have z2h : z2 ≤ g.h1 := by linarith
  rcases z2h.eq_or_lt with e | lt
  · have e4 : z4 = g.f1 := by linarith
    have z0a : g.a04 - g.f1 ≤ z0 := by linarith
    have z3a : g.a34 - g.f1 ≤ z3 := by linarith
    exact absurd (Or.inr (Or.inl ⟨Or.inl ⟨e4, e⟩, by linarith, max_le z0a z0l,
      max_le z3a z3l⟩)) out
  by_cases d : z4 < g.f1 + g.du
  · have dup : 0 < g.du := by linarith
    have which : g.du = g.dX ∨ g.du = g.dY := by
      unfold G.du at dup ⊢
      rcases max_cases 0 (max g.dX g.dY) with ⟨e, -⟩ | ⟨e, -⟩
      · exfalso; rw [e] at dup; exact lt_irrefl _ dup
      · rw [e]; exact max_choice _ _
    have c24 : g.f1 + g.du + g.h1 ≤ g.a24 := by linarith
    rcases which with w | w
    · have s : Sliver g (g.a04 - (g.f1 + g.du)) g.h1 (g.q - g.a04 - g.h1) (g.f1 + g.du) :=
        Or.inl ⟨by linarith, rfl, by ring, rfl, by linarith, by linarith⟩
      exact ⟨_, _, _, _, Or.inr (Or.inr (Or.inl s)),
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d, lt, c24⟩)))))⟩
    · have s : Sliver g (g.q - g.a34 - g.h1) g.h1 (g.a34 - (g.f1 + g.du)) (g.f1 + g.du) :=
        Or.inr (Or.inr (Or.inl ⟨by linarith, rfl, by ring, rfl, by linarith, by linarith⟩))
      exact ⟨_, _, _, _, Or.inr (Or.inr (Or.inl s)),
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d, lt, c24⟩)))))⟩
  rw [not_lt] at d
  have z2d : z2 ≤ g.h1 - g.du := by linarith
  have c24 : g.sg ≤ g.a24 := by linarith
  -- a corner of type A
  have cornerA : ∀ X v, z2 < v → v ≤ g.h1 - g.du → g.a02 ≤ v + X → g.a23 ≤ v + (g.Bs - X) →
      InW g X v (g.Bs - X) (g.sg - v) := fun X v v1 v2 a b =>
    Or.inr (Or.inr (Or.inr (Or.inl ⟨by ring, by ring,
      Or.inl ⟨by linarith, by linarith, a, b⟩⟩)))
  rcases z2d.eq_or_lt with e | lt'
  · have dup : 0 < g.du := by linarith
    have e4 : z4 = g.f1 + g.du := by linarith
    have B' : z0 + z3 = g.Bs := by linarith
    by_cases st : g.a02 - g.h1 ≤ z0 ∧ g.a23 - g.h1 ≤ z3
    · exact absurd (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨B', Or.inl ⟨dup, e4, e, st.1, st.2⟩⟩)))) out
    -- the edge `(f1, h1)`
    have x3 : g.xi < g.a02 - g.h1 := max_lt (by linarith) (by linarith)
    have y3 : g.eta < g.a23 - g.h1 := max_lt (by linarith) (by linarith)
    rw [not_and_or, not_le, not_le] at st
    rcases st with st | st
    · have ed : Edge g (g.a02 - g.h1) g.h1 (g.Bs - (g.a02 - g.h1)) g.f1 :=
        ⟨Or.inl ⟨rfl, rfl⟩, by ring, x3.le, by linarith⟩
      exact ⟨_, _, _, _, Or.inr (Or.inl ed), Or.inr (Or.inl ⟨st, lt, by linarith⟩)⟩
    · have ed : Edge g (g.Bs - (g.a23 - g.h1)) g.h1 (g.a23 - g.h1) g.f1 :=
        ⟨Or.inl ⟨rfl, rfl⟩, by ring, by linarith, y3.le⟩
      exact ⟨_, _, _, _, Or.inr (Or.inl ed),
        Or.inr (Or.inr (Or.inr (Or.inl ⟨st, lt, by linarith⟩)))⟩
  by_cases S : z2 + z4 < g.sg
  · have m1 : max z4 (g.f1 + g.du) < g.sg - z2 := max_lt (by linarith) (by linarith)
    have m2 := le_max_left z4 (g.f1 + g.du)
    have m3 := le_max_right z4 (g.f1 + g.du)
    set t := (max z4 (g.f1 + g.du) + (g.sg - z2)) / 2 with ht
    have h := cornerA (g.Bs / 2) (g.sg - t) (by linarith) (by linarith) (by linarith)
      (by linarith)
    exact ⟨_, _, _, _, h, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨by linarith, by linarith, by linarith⟩)))))⟩
  have eS : z2 + z4 = g.sg := by linarith
  have B' : z0 + z3 = g.Bs := by linarith
  by_cases a : z0 + z2 < g.a02
  · have m1 : z2 < min (g.h1 - g.du) (g.a02 - z0) := lt_min lt' (by linarith)
    have m2 := min_le_left (g.h1 - g.du) (g.a02 - z0)
    have m3 := min_le_right (g.h1 - g.du) (g.a02 - z0)
    set t := (z2 + min (g.h1 - g.du) (g.a02 - z0)) / 2 with ht
    have h := cornerA (g.a02 - t) t (by linarith) (by linarith) (by linarith) (by linarith)
    exact ⟨_, _, _, _, h, Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩)⟩
  by_cases a' : z3 + z2 < g.a23
  · have m1 : z2 < min (g.h1 - g.du) (g.a23 - z3) := lt_min lt' (by linarith)
    have m2 := min_le_left (g.h1 - g.du) (g.a23 - z3)
    have m3 := min_le_right (g.h1 - g.du) (g.a23 - z3)
    set t := (z2 + min (g.h1 - g.du) (g.a23 - z3)) / 2 with ht
    have h := cornerA (g.Bs - (g.a23 - t)) t (by linarith) (by linarith) (by linarith)
      (by linarith)
    exact ⟨_, _, _, _, h,
      Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩)))⟩
  rw [not_lt] at a a'
  exact absurd (Or.inr (Or.inr (Or.inr (Or.inl ⟨B', by linarith,
    Or.inl ⟨d, h2, by linarith, by linarith⟩⟩)))) out

/-- **(ii)** External stability of `W` for the reduced game, in coordinates. -/
theorem external (B : g.Basic) (H : g.Core) {z0 z2 z3 z4 : ℝ} (h0 : 0 ≤ z0) (h2 : 0 ≤ z2)
    (h3 : 0 ≤ z3) (h4 : 0 ≤ z4) (tot : z0 + z2 + z3 + z4 = g.q) (out : ¬ InW g z0 z2 z3 z4) :
    Hit g z0 z2 z3 z4 := by
  nums B H
  -- (1)
  by_cases f : z0 + z3 < g.a03
  · obtain ⟨X, v, Y, u, hx, k1, k2, k3⟩ := face B H h0 h3 f
    exact ⟨X, v, Y, u, hx, Or.inl ⟨k1, k2, k3⟩⟩
  have Bz : g.a03 ≤ z0 + z3 := not_lt.1 f
  -- (2)
  by_cases c : lu g z0 z3 + lv g z0 z3 < z2 + z4
  · obtain ⟨V, U, h⟩ := surf_point (g := g) z0 z3 h0 h3 Bz (by linarith)
    have F := factsS B H h
    have VU : V + U = z2 + z4 := by linarith [F.2.2.2.2.2.2.2.2.1]
    have ne : z2 < V ∨ z4 < U := by
      by_contra k
      rw [not_or, not_lt, not_lt] at k
      have e2 : z2 = V := by linarith
      have e4 : z4 = U := by linarith
      exact out (Or.inl (e2 ▸ e4 ▸ h))
    obtain ⟨-, -, -, le, hu, hv⟩ := h
    have hv' : V = max (lv g z0 z3) (min (g.q - z0 - z3 - lu g z0 z3)
        (g.q - z0 - z3 - (g.q - z0 - z3 + max (-g.wm) (min g.wm (z0 - z3))) / 2)) := by
      rw [hv, hu, clip_compl _ _ _ _ le]
    have move : ∀ gap, 0 < gap → ∃ e, 0 < e ∧ 3 * e ≤ gap ∧ ∃ V' U',
        Surf g (z0 + e) V' (z3 + e) U' ∧ U - 2 * e ≤ U' ∧ V - 2 * e ≤ V' := by
      intro gap g0
      set S := g.q - z0 - z3 - (lu g z0 z3 + lv g z0 z3) with hS
      have S0 : 0 < S := by linarith
      have e0 : 0 < min (gap / 3) (S / 3) := lt_min (by linarith) (by linarith)
      have e1 := min_le_left (gap / 3) (S / 3)
      have e2 := min_le_right (gap / 3) (S / 3)
      set e := min (gap / 3) (S / 3) with he
      have l1 : lu g (z0 + e) (z3 + e) ≤ lu g z0 z3 :=
        max_le_max (by linarith) (max_le_max (by linarith) le_rfl)
      have l2 : lv g (z0 + e) (z3 + e) ≤ lv g z0 z3 :=
        max_le_max (by linarith) (max_le_max (by linarith) le_rfl)
      have l3 : lu g z0 z3 - e ≤ lu g (z0 + e) (z3 + e) := by
        have a1 : g.a04 - (z0 + e) ≤ lu g (z0 + e) (z3 + e) := le_max_left _ _
        have a2 : g.a34 - (z3 + e) ≤ lu g (z0 + e) (z3 + e) :=
          (le_max_left _ _).trans (le_max_right _ _)
        have a3 : g.f1 ≤ lu g (z0 + e) (z3 + e) := (le_max_right _ _).trans (le_max_right _ _)
        have : lu g z0 z3 ≤ lu g (z0 + e) (z3 + e) + e :=
          max_le (by linarith) (max_le (by linarith) (by linarith))
        linarith
      have l4 : lv g z0 z3 - e ≤ lv g (z0 + e) (z3 + e) := by
        have a1 : g.a02 - (z0 + e) ≤ lv g (z0 + e) (z3 + e) := le_max_left _ _
        have a2 : g.a23 - (z3 + e) ≤ lv g (z0 + e) (z3 + e) :=
          (le_max_left _ _).trans (le_max_right _ _)
        have a3 : g.f2 ≤ lv g (z0 + e) (z3 + e) := (le_max_right _ _).trans (le_max_right _ _)
        have : lv g z0 z3 ≤ lv g (z0 + e) (z3 + e) + e :=
          max_le (by linarith) (max_le (by linarith) (by linarith))
        linarith
      have le' : lu g (z0 + e) (z3 + e) + lv g (z0 + e) (z3 + e) ≤ g.q - (z0 + e) - (z3 + e) := by
        linarith
      obtain ⟨V', U', h'⟩ := surf_point (g := g) (z0 + e) (z3 + e) (by linarith) (by linarith)
        (by linarith) le'
      refine ⟨e, e0, by linarith, V', U', h', ?_, ?_⟩
      all_goals
        obtain ⟨-, -, -, -, hu', hv''⟩ := h'
        rw [show z0 + e - (z3 + e) = z0 - z3 by ring] at hu'
      · rw [hu, hu', sub_le_iff_le_add]
        refine max_le ?_ ?_
        · linarith [le_max_left (lu g (z0 + e) (z3 + e)) (min (g.q - (z0 + e) - (z3 + e) -
            lv g (z0 + e) (z3 + e)) ((g.q - (z0 + e) - (z3 + e) +
            max (-g.wm) (min g.wm (z0 - z3))) / 2))]
        · have k : min (g.q - z0 - z3 - lv g z0 z3)
              ((g.q - z0 - z3 + max (-g.wm) (min g.wm (z0 - z3))) / 2) - 2 * e ≤
              min (g.q - (z0 + e) - (z3 + e) - lv g (z0 + e) (z3 + e))
              ((g.q - (z0 + e) - (z3 + e) + max (-g.wm) (min g.wm (z0 - z3))) / 2) := by
            refine le_min ?_ ?_
            · have := min_le_left (g.q - z0 - z3 - lv g z0 z3)
                ((g.q - z0 - z3 + max (-g.wm) (min g.wm (z0 - z3))) / 2)
              linarith
            · have := min_le_right (g.q - z0 - z3 - lv g z0 z3)
                ((g.q - z0 - z3 + max (-g.wm) (min g.wm (z0 - z3))) / 2)
              linarith
          have := k.trans (le_max_right (lu g (z0 + e) (z3 + e)) _)
          linarith
      · rw [hv', hv'', hu', clip_compl _ _ _ _ le', sub_le_iff_le_add]
        refine max_le ?_ ?_
        · linarith [le_max_left (lv g (z0 + e) (z3 + e)) (min (g.q - (z0 + e) - (z3 + e) -
            lu g (z0 + e) (z3 + e)) (g.q - (z0 + e) - (z3 + e) - (g.q - (z0 + e) - (z3 + e) +
            max (-g.wm) (min g.wm (z0 - z3))) / 2))]
        · have k : min (g.q - z0 - z3 - lu g z0 z3)
              (g.q - z0 - z3 - (g.q - z0 - z3 + max (-g.wm) (min g.wm (z0 - z3))) / 2) - 2 * e ≤
              min (g.q - (z0 + e) - (z3 + e) - lu g (z0 + e) (z3 + e))
              (g.q - (z0 + e) - (z3 + e) - (g.q - (z0 + e) - (z3 + e) +
                max (-g.wm) (min g.wm (z0 - z3))) / 2) := by
            refine le_min ?_ ?_
            · have := min_le_left (g.q - z0 - z3 - lu g z0 z3)
                (g.q - z0 - z3 - (g.q - z0 - z3 + max (-g.wm) (min g.wm (z0 - z3))) / 2)
              linarith
            · have := min_le_right (g.q - z0 - z3 - lu g z0 z3)
                (g.q - z0 - z3 - (g.q - z0 - z3 + max (-g.wm) (min g.wm (z0 - z3))) / 2)
              linarith
          have := k.trans (le_max_right (lv g (z0 + e) (z3 + e)) _)
          linarith
    rcases ne with k | k
    · obtain ⟨e, e0, eg, V', U', h', -, hV⟩ := move (V - z2) (by linarith)
      have F' := factsS B H h'
      refine ⟨_, _, _, _, Or.inl h', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by linarith, by linarith, by linarith, ?_⟩))))))⟩
      have := F'.2.2.2.2.2.2.2.2.1
      have h2U : g.h2 ≤ U' := by linarith [F'.1]
      unfold G.h2 at h2U; linarith
    · obtain ⟨e, e0, eg, V', U', h', hU, -⟩ := move (U - z4) (by linarith)
      have F' := factsS B H h'
      refine ⟨_, _, _, _, Or.inl h', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by linarith, by linarith, by linarith, ?_⟩)))))))⟩
      have := F'.2.2.2.2.2.2.2.2.1
      have h1V : g.h1 ≤ V' := by linarith [F'.2.1]
      unfold G.h1 at h1V; linarith
  have Sm : z2 + z4 ≤ lu g z0 z3 + lv g z0 z3 := not_lt.1 c
  -- (3a)
  by_cases p04 : z0 < g.a04 - g.f1 ∧ z0 + z4 < g.a04
  · exact pair04 B H h0 h4 p04.1 p04.2
  by_cases p34 : z3 < g.a34 - g.f1 ∧ z3 + z4 < g.a34
  · exact pair34 B H h3 h4 p34.1 p34.2
  by_cases p23 : z3 < g.a23 - g.f2 ∧ z3 + z2 < g.a23
  · refine Hit.of_tau B H (pair04 B.tau H.tau h3 h2 ?_ p23.2)
    rw [tau_f1]; exact p23.1
  by_cases p02 : z0 < g.a02 - g.f2 ∧ z0 + z2 < g.a02
  · refine Hit.of_tau B H (pair34 B.tau H.tau h0 h2 ?_ p02.2)
    rw [tau_f1]; exact p02.1
  rw [not_and, not_lt] at p04 p34 p23 p02
  by_cases c2 : z2 < g.f2
  · by_cases c4 : z4 < g.f1
    · -- (3b)
      have x1 : g.a04 - g.f1 ≤ g.xi := le_max_left _ _
      have x2 : g.a02 - g.f2 ≤ g.xi := le_max_right _ _
      have y1 : g.a34 - g.f1 ≤ g.eta := le_max_left _ _
      have y2 : g.a23 - g.f2 ≤ g.eta := le_max_right _ _
      have xA : g.xi < g.A := max_lt (by linarith) (by linarith)
      have yA : g.eta < g.A := max_lt (by linarith) (by linarith)
      set X := g.xi + (g.q - g.a24 - g.xi - g.eta) / 2 with hX
      set Y := g.q - g.a24 - X with hY
      have Xx : g.xi ≤ X := by linarith
      have Yy : g.eta ≤ Y := by linarith
      have eu : lu g X Y = g.f1 := by
        unfold lu
        rw [max_eq_right (by linarith : g.a34 - Y ≤ g.f1),
          max_eq_right (by linarith : g.a04 - X ≤ g.f1)]
      have ev : lv g X Y = g.f2 := by
        unfold lv
        rw [max_eq_right (by linarith : g.a23 - Y ≤ g.f2),
          max_eq_right (by linarith : g.a02 - X ≤ g.f2)]
      have h := surf_tight (g := g) X g.f2 Y g.f1 (by linarith) (by linarith) (by linarith) eu ev
        (by linarith)
      exact ⟨_, _, _, _, Or.inl h, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨c4, c2, by linarith⟩)))))⟩
    -- (3d)
    rw [not_lt] at c4
    have a4 : g.a04 ≤ z0 + z4 := by
      by_cases k : z0 < g.a04 - g.f1
      · exact p04 k
      · linarith
    have a34 : g.a34 ≤ z3 + z4 := by
      by_cases k : z3 < g.a34 - g.f1
      · exact p34 k
      · linarith
    have a0 : g.a02 - g.f2 ≤ z0 := by
      by_contra k
      rw [not_le] at k
      linarith [p02 k]
    have a3 : g.a23 - g.f2 ≤ z3 := by
      by_contra k
      rw [not_le] at k
      linarith [p23 k]
    exact extD B H h0 h2 h3 c4 c2 a4 a34 a0 a3 tot out
  rw [not_lt] at c2
  by_cases c4 : z4 < g.f1
  · -- the exchanged case of (3d)
    have a23 : g.a23 ≤ z3 + z2 := by
      by_cases k : z3 < g.a23 - g.f2
      · exact p23 k
      · linarith
    have a02 : g.a02 ≤ z0 + z2 := by
      by_cases k : z0 < g.a02 - g.f2
      · exact p02 k
      · linarith
    have a3 : g.a34 - g.f1 ≤ z3 := by
      by_contra k
      rw [not_le] at k
      linarith [p34 k]
    have a0 : g.a04 - g.f1 ≤ z0 := by
      by_contra k
      rw [not_le] at k
      linarith [p04 k]
    refine Hit.of_tau B H (extD (g := g.tau) B.tau H.tau h3 h4 h0 (by rw [tau_f1]; exact c2)
      (by rw [tau_f2]; exact c4) a23 a02 (by rw [tau_f2]; exact a3) (by rw [tau_f2]; exact a0)
      (by rw [tau_q]; linarith) (fun k => out ?_))
    exact k.tau B.tau H.tau
  -- (3c)
  rw [not_lt] at c4
  have l1 : lu g z0 z3 ≤ z4 := by
    refine max_le ?_ (max_le ?_ c4)
    · by_cases k : z0 < g.a04 - g.f1
      · linarith [p04 k]
      · linarith
    · by_cases k : z3 < g.a34 - g.f1
      · linarith [p34 k]
      · linarith
  have l2 : lv g z0 z3 ≤ z2 := by
    refine max_le ?_ (max_le ?_ c2)
    · by_cases k : z0 < g.a02 - g.f2
      · linarith [p02 k]
      · linarith
    · by_cases k : z3 < g.a23 - g.f2
      · linarith [p23 k]
      · linarith
  have e4 : lu g z0 z3 = z4 := by linarith
  have e2 : lv g z0 z3 = z2 := by linarith
  exact absurd (Or.inl (surf_tight z0 z2 z3 z4 h0 h3 Bz e4 e2 tot)) out

/-! ## The game -/

open VNM.NearEqual (T t0 t2 t3 t4 c pack univT sumT allT)

/-- The worths of a game on six players that enter, with the payment `c` to player `1`
in the place of `p`. -/
def parc (v : Finset (Fin 6) → ℝ) (p : ℝ) : G :=
  ⟨v {0, 2}, v {0, 3}, v {0, 4}, v {2, 3}, v {2, 4}, v {3, 4}, p, v {0, 3, 4}, v {0, 2, 3},
    v {2, 3, 4}, v {0, 2, 4}, v {2, 3, 5}, v {0, 4, 5}⟩

/-- The case `p = v{1,5}` of s. 14. -/
def par (v : Finset (Fin 6) → ℝ) : G := parc v (v {1, 5})

/-- `W`. -/
def WW (g : G) : Set (T → ℝ) := {x | InW g (x t0) (x t2) (x t3) (x t4)}

variable {v : Finset (Fin 6) → ℝ}

lemma vT (cs : ConstantSum v) (one : v univ = 1) : v T = (par v).q := by
  have := cs T
  rw [show (T)ᶜ = ({1, 5} : Finset (Fin 6)) by decide, one] at this
  show v T = 1 - v {1, 5}
  linarith

lemma basic (sa : Superadditive v) (z : ZeroNormalised v) (cs : ConstantSum v)
    (one : v univ = 1) : (par v).Basic := by
  have two : ∀ (S : Finset (Fin 6)) (i : Fin 6) (U : Finset (Fin 6)), Disjoint S {i} →
      S ∪ {i} = U → v S ≤ v U := fun S i U d e => by
    have := sa S {i} d
    rw [z, add_zero, e] at this; exact this
  have pos : 0 ≤ v {1, 5} := by
    have := two {1} 5 {1, 5} (by decide) (by decide)
    rwa [z] at this
  refine ⟨pos, ?_, ?_, two {2, 3} 5 {2, 3, 5} (by decide) (by decide),
    two {0, 4} 5 {0, 4, 5} (by decide) (by decide)⟩
  · have := two {0, 3, 4} 2 T (by decide) (by decide)
    rw [vT cs one] at this
    exact sub_nonneg.2 this
  · have := two {0, 2, 3} 4 T (by decide) (by decide)
    rw [vT cs one] at this
    exact sub_nonneg.2 this

lemma wv (S : Finset T) (U : Finset (Fin 6))
    (h : S.map (Function.Embedding.subtype _) = U) : restrict v T S = v U := by
  unfold restrict; rw [h]

/-- The total left for `T` when `1` gets `p`. -/
lemma qT (one : v univ = 1) (p : ℝ) : Product.q v T (c p) = 1 - p := by
  unfold Product.q
  rw [one, show (T)ᶜ = ({1, 5} : Finset (Fin 6)) by decide, sum_pair (by decide)]
  show 1 - (p + c p 5) = 1 - p
  simp [c, show (5 : Fin 6) ≠ 1 by decide]

lemma sub_univ (one : v univ = 1) (p : ℝ) : Product.sub v T (c p) univ = (parc v p).q := by
  have : Product.sub v T (c p) univ = Product.q v T (c p) := ite_eq_left rfl
  rw [this, qT one]
  rfl

lemma sub_proper (p : ℝ) (S : Finset T) (U : Finset (Fin 6)) (hS : S ≠ univ)
    (h : S.map (Function.Embedding.subtype _) = U) : Product.sub v T (c p) S = v U := by
  have : Product.sub v T (c p) S = v (S.map (Function.Embedding.subtype _)) := ite_eq_right hS
  rw [this, h]

/-- **`W` is stable for the reduced game** at total `1 - p`. -/
theorem W_stable (z : ZeroNormalised v) (one : v univ = 1) (p : ℝ)
    (B : (parc v p).Basic) (H : (parc v p).Core) :
    IsStable (Product.sub v T (c p)) (WW (parc v p)) := by
  have wu := sub_univ (v := v) one p
  have ws : ∀ i : T, Product.sub v T (c p) {i} = 0 := fun i => by
    have ne : ({i} : Finset T) ≠ univ := fun h => by
      have k := congrArg Finset.card h
      rw [card_singleton, card_univ, show Fintype.card T = 4 by decide] at k
      exact absurd k (by decide)
    rw [sub_proper p {i} {i.1} ne (map_singleton _ _)]; exact z _
  have imp_iff : ∀ x : T → ℝ, x ∈ imputations (Product.sub v T (c p)) ↔
      x t0 + x t2 + x t3 + x t4 = (parc v p).q ∧ ∀ i, 0 ≤ x i := by
    intro x
    unfold imputations
    rw [Set.mem_setOf_eq, sumT, wu]
    simp only [ws]
  refine isStable_of (fun x hx => ?_) (fun x hx y hy => ?_) (fun y hy out => ?_)
  · have h := InW.imp B H hx
    refine (imp_iff x).2 ⟨h.2.2.2.2.1, fun i => ?_⟩
    have : i ∈ (univ : Finset T) := mem_univ i
    rw [univT] at this
    simp only [mem_insert, mem_singleton] at this
    rcases this with rfl | rfl | rfl | rfl
    exacts [h.1, h.2.1, h.2.2.1, h.2.2.2.1]
  · rintro ⟨S, ne, le, lt⟩
    have hX := InW.imp B H hx
    have hY := InW.imp B H hy
    have I := internal B H hx hy
    unfold Dom4 at I
    simp only [not_or] at I
    obtain ⟨I1, I2, I3, I4, I5, I6, I7, I8, I9, I10⟩ := I
    rcases allT S with e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e <;> subst e
    · exact not_nonempty_empty ne
    · rw [ws, sum_singleton] at le
      linarith [lt t0 (mem_singleton_self _), hY.1]
    · rw [ws, sum_singleton] at le
      linarith [lt t2 (mem_singleton_self _), hY.2.1]
    · rw [ws, sum_singleton] at le
      linarith [lt t3 (mem_singleton_self _), hY.2.2.1]
    · rw [ws, sum_singleton] at le
      linarith [lt t4 (mem_singleton_self _), hY.2.2.2.1]
    · rw [sum_pair (by decide), sub_proper p _ {0, 3} (by decide) (by decide)] at le
      exact I1 ⟨lt t0 (by decide), lt t3 (by decide), le⟩
    · rw [sum_pair (by decide), sub_proper p _ {0, 2} (by decide) (by decide)] at le
      exact I2 ⟨lt t0 (by decide), lt t2 (by decide), le⟩
    · rw [sum_pair (by decide), sub_proper p _ {0, 4} (by decide) (by decide)] at le
      exact I3 ⟨lt t0 (by decide), lt t4 (by decide), le⟩
    · rw [sum_pair (by decide), sub_proper p _ {2, 3} (by decide) (by decide)] at le
      exact I4 ⟨lt t3 (by decide), lt t2 (by decide), le⟩
    · rw [sum_pair (by decide), sub_proper p _ {3, 4} (by decide) (by decide)] at le
      exact I5 ⟨lt t3 (by decide), lt t4 (by decide), le⟩
    · rw [sum_pair (by decide), sub_proper p _ {2, 4} (by decide) (by decide)] at le
      exact I6 ⟨lt t4 (by decide), lt t2 (by decide), le⟩
    · rw [sum_insert (by decide), sum_pair (by decide), sub_proper p _ {0, 2, 3} (by decide) (by decide),
        ← add_assoc] at le
      exact I7 ⟨lt t0 (by decide), lt t2 (by decide), lt t3 (by decide), le⟩
    · rw [sum_insert (by decide), sum_pair (by decide), sub_proper p _ {0, 3, 4} (by decide) (by decide),
        ← add_assoc] at le
      exact I8 ⟨lt t0 (by decide), lt t3 (by decide), lt t4 (by decide), le⟩
    · rw [sum_insert (by decide), sum_pair (by decide), sub_proper p _ {2, 3, 4} (by decide) (by decide),
        ← add_assoc] at le
      exact I9 ⟨lt t2 (by decide), lt t3 (by decide), lt t4 (by decide), le⟩
    · rw [sum_insert (by decide), sum_pair (by decide), sub_proper p _ {0, 2, 4} (by decide) (by decide),
        ← add_assoc] at le
      exact I10 ⟨lt t0 (by decide), lt t2 (by decide), lt t4 (by decide), le⟩
    · rw [sumT, wu] at le
      have m : ∀ i : T, y i < x i := fun i => lt i (mem_univ i)
      linarith [m t0, m t2, m t3, m t4, hY.2.2.2.2.1]
  · obtain ⟨tot, y0⟩ := (imp_iff y).1 hy
    obtain ⟨X, v', Y, u, hx, hd⟩ := external B H (y0 t0) (y0 t2) (y0 t3) (y0 t4) tot out
    refine ⟨pack X v' Y u, hx, ?_⟩
    have two : ∀ s t : T, s ≠ t → y s < pack X v' Y u s → y t < pack X v' Y u t →
        ({s, t} : Finset T) ≠ univ →
        ∀ U, (({s, t} : Finset T).map (Function.Embedding.subtype _)) = U →
        pack X v' Y u s + pack X v' Y u t ≤ v U →
        Dominates (Product.sub v T (c p)) (pack X v' Y u) y := by
      intro s t st h1 h2 ne U k le
      refine ⟨{s, t}, insert_nonempty _ _, ?_, fun i hi => ?_⟩
      · rw [sum_pair st, sub_proper p _ U ne k]; exact le
      · rcases mem_insert.1 hi with rfl | hi
        · exact h1
        · rw [mem_singleton.1 hi]; exact h2
    have three : ∀ s t o : T, s ≠ t → s ≠ o → t ≠ o → y s < pack X v' Y u s →
        y t < pack X v' Y u t → y o < pack X v' Y u o → ∀ U,
        ({s, t, o} : Finset T) ≠ univ →
        (({s, t, o} : Finset T).map (Function.Embedding.subtype _)) = U →
        pack X v' Y u s + pack X v' Y u t + pack X v' Y u o ≤ v U →
        Dominates (Product.sub v T (c p)) (pack X v' Y u) y := by
      intro s t o st so ot h1 h2 h3 U ne k le
      refine ⟨{s, t, o}, insert_nonempty _ _, ?_, fun i hi => ?_⟩
      · rw [sum_insert (by simp [st, so]), sum_pair ot, sub_proper p _ U ne k, ← add_assoc]; exact le
      · rcases mem_insert.1 hi with rfl | hi
        · exact h1
        rcases mem_insert.1 hi with rfl | hi
        · exact h2
        · rw [mem_singleton.1 hi]; exact h3
    unfold Dom4 at hd
    rcases hd with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
      ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · exact two t0 t3 (by decide) h1 h2 (by decide) {0, 3} (by decide) h3
    · exact two t0 t2 (by decide) h1 h2 (by decide) {0, 2} (by decide) h3
    · exact two t0 t4 (by decide) h1 h2 (by decide) {0, 4} (by decide) h3
    · exact two t3 t2 (by decide) h1 h2 (by decide) {2, 3} (by decide) h3
    · exact two t3 t4 (by decide) h1 h2 (by decide) {3, 4} (by decide) h3
    · exact two t4 t2 (by decide) h1 h2 (by decide) {2, 4} (by decide) h3
    · exact three t0 t2 t3 (by decide) (by decide) (by decide) h1 h2 h3 {0, 2, 3} (by decide) (by decide) h4
    · exact three t0 t3 t4 (by decide) (by decide) (by decide) h1 h2 h3 {0, 3, 4} (by decide) (by decide) h4
    · exact three t2 t3 t4 (by decide) (by decide) (by decide) h1 h2 h3 {2, 3, 4} (by decide) (by decide) h4
    · exact three t0 t2 t4 (by decide) (by decide) (by decide) h1 h2 h3 {0, 2, 4} (by decide) (by decide) h4

/-- The core of the reduced game is empty, by H2. -/
lemma core_empty (one : v univ = 1) (p : ℝ) (H : (parc v p).Core) :
    core (Product.sub v T (c p)) = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨⟨tot, -⟩, le⟩ := hx
  rw [sumT, sub_univ one] at tot
  have l24 := le {t4, t2}
  have l034 := le {t0, t3, t4}
  have l023 := le {t0, t2, t3}
  rw [sum_pair (by decide), sub_proper p _ {2, 4} (by decide) (by decide)] at l24
  rw [sum_insert (by decide), sum_pair (by decide),
    sub_proper p _ {0, 3, 4} (by decide) (by decide)] at l034
  rw [sum_insert (by decide), sum_pair (by decide),
    sub_proper p _ {0, 2, 3} (by decide) (by decide)] at l023
  have k := H.H2
  unfold G.kap G.sg G.f1 G.h1 at k
  change v {2, 4} ≤ x t4 + x t2 at l24
  change v {0, 3, 4} ≤ x t0 + (x t3 + x t4) at l034
  change v {0, 2, 3} ≤ x t0 + (x t2 + x t3) at l023
  change 0 < v {2, 4} - ((v {2, 4} + v {0, 3, 4} - v {0, 2, 3}) / 2 + ((parc v p).q - v {0, 3, 4})) at k
  linarith

/-- **The theorem with a free payment `p`**: `{x_1 = p, x_5 = 0} × W` is stable, H1-H6 read
with `p`. `p` need not be `v{1,5}`. -/
theorem stable_c (sa : Superadditive v) (z : ZeroNormalised v) (cs : ConstantSum v)
    (one : v univ = 1) (p : ℝ) (p0 : 0 ≤ p) (H : (parc v p).Hyp) :
    IsStable v (Product.lifted T (c p) (WW (parc v p))) := by
  have two : ∀ (S : Finset (Fin 6)) (i : Fin 6) (U : Finset (Fin 6)), Disjoint S {i} →
      S ∪ {i} = U → v S ≤ v U := fun S i U d e => by
    have := sa S {i} d
    rw [z, add_zero, e] at this; exact this
  have du0 : 0 ≤ (parc v p).du := le_max_left _ _
  have dv0 : 0 ≤ (parc v p).dv := le_max_left _ _
  have B : (parc v p).Basic := ⟨p0, du0.trans H.H3c, dv0.trans H.H3d,
    two {2, 3} 5 {2, 3, 5} (by decide) (by decide),
    two {0, 4} 5 {0, 4, 5} (by decide) (by decide)⟩
  have K := H.core B
  set g := parc v p with hg
  have gq : g.q = 1 - p := rfl
  have M : v (univ.erase 5) = v univ := by
    have := cs {5}
    rw [z, zero_add, show ({5} : Finset (Fin 6))ᶜ = univ.erase 5 by decide] at this
    exact this
  refine FreePayment.free_payment v T z sa (by rw [one]; exact zero_le_one) 1 5 (by decide)
    (by decide) M p p0 (c p) rfl (core_empty one p K) (WW g) (W_stable z one p B K) ?_
  intro y y0 lo hi
  rw [one, sumT] at lo hi
  obtain ⟨X, v', Y, u, hx, hd⟩ := under4 B H (y0 t0) (y0 t2) (y0 t3) (y0 t4) (by rw [gq]; exact lo) hi
  refine ⟨pack X v' Y u, hx, ?_⟩
  have val4 : v {1, 0, 4} = 1 - g.k1 := by
    have := cs {2, 3, 5}
    rw [show ({2, 3, 5} : Finset (Fin 6))ᶜ = {1, 0, 4} by decide, one] at this
    show v {1, 0, 4} = 1 - v {2, 3, 5}
    linarith
  have val3 : v {1, 3, 2} = 1 - g.k3 := by
    have := cs {0, 4, 5}
    rw [show ({0, 4, 5} : Finset (Fin 6))ᶜ = {1, 3, 2} by decide, one] at this
    show v {1, 3, 2} = 1 - v {0, 4, 5}
    linarith
  rcases hd with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · refine ⟨{t0, t3}, insert_nonempty _ _, fun i hi => ?_, le_max_of_le_left ?_⟩
    · rcases mem_insert.1 hi with rfl | hi
      · exact h1
      · rw [mem_singleton.1 hi]; exact h2
    · rw [sum_pair (by decide), sub_proper p _ {0, 3} (by decide) (by decide)]; exact h3
  · refine ⟨{t0, t4}, insert_nonempty _ _, fun i hi => ?_, le_max_of_le_right ?_⟩
    · rcases mem_insert.1 hi with rfl | hi
      · exact h1
      · rw [mem_singleton.1 hi]; exact h2
    · rw [sum_pair (by decide), show insert (1 : Fin 6)
        (({t0, t4} : Finset T).map (Function.Embedding.subtype _)) = {1, 0, 4} by decide, val4]
      show X + u ≤ 1 - g.k1 - p
      linarith
  · refine ⟨{t3, t2}, insert_nonempty _ _, fun i hi => ?_, le_max_of_le_right ?_⟩
    · rcases mem_insert.1 hi with rfl | hi
      · exact h1
      · rw [mem_singleton.1 hi]; exact h2
    · rw [sum_pair (by decide), show insert (1 : Fin 6)
        (({t3, t2} : Finset T).map (Function.Embedding.subtype _)) = {1, 3, 2} by decide, val3]
      show Y + v' ≤ 1 - g.k3 - p
      linarith

/-- **The theorem of s. 14**, the case `p = v{1,5}`. -/
theorem stable (sa : Superadditive v) (z : ZeroNormalised v) (cs : ConstantSum v)
    (one : v univ = 1) (H : (par v).Hyp) :
    IsStable v (Product.lifted T (c (v {1, 5})) (WW (par v))) :=
  stable_c sa z cs one _ (basic sa z cs one).p0 H

theorem solvable (sa : Superadditive v) (z : ZeroNormalised v) (cs : ConstantSum v)
    (one : v univ = 1) (H : (par v).Hyp) : Solvable v :=
  ⟨_, stable sa z cs one H⟩

end VNM.NearEqualGeneral

#print axioms VNM.NearEqualGeneral.internal
#print axioms VNM.NearEqualGeneral.external
#print axioms VNM.NearEqualGeneral.stable
#print axioms VNM.NearEqualGeneral.stable_c
#print axioms VNM.NearEqualGeneral.solvable
