import SwSides
import SwGen
import Switch
import Assembly
import K_y1L
import K_y1R

/-! # The stretch around the change of type y1 (T1c to T1b) -/

open IA Cert Hotelling MeasureTheory Set
set_option maxRecDepth 100000

namespace Sw1

lemma a_le' {u w : Int} (h : u ≤ w) : (u : ℝ) / S ≤ (w : ℝ) / S :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) S_pos.le

attribute [local irreducible] IA.evalAt IA.rrun IA.J

/-- Where the gap closes, the solution of type T1c solves the equations of type T1b. -/
lemma ident (v : Fin 6 → ℝ) (y x : ℝ) (heq : ∀ i, evalAt (Cert.T1c.progs 1).eq ((Cert.T1c.progs 1).eqOut i) v y x = 0)
    (hq : v 2 - (1 - y - x) = v 0 + (1 - y - x))
    (f2 : Side x y (1 - y - x) (v 5) (v 0) ((v 3) - (1 - y - x)) ((v 1) + (1 - y - x)) (v 2)) :
    Fv (Cert.T1b.progs 1) ![v 0, v 1, v 3, v 4, v 5] y x = 0 ∧
    evalAt (Cert.T1b.progs 1).cond 78 ![v 0, v 1, v 3, v 4, v 5] y x = 0 := by
  have e0 := (Cert.T1c.eq0 v y x).symm.trans (heq 0)
  have e1 := (Cert.T1c.eq1 v y x).symm.trans (heq 1)
  have e2 := (Cert.T1c.eq2 v y x).symm.trans (heq 2)
  have e3 := (Cert.T1c.eq3 v y x).symm.trans (heq 3)
  have e4 := (Cert.T1c.eq4 v y x).symm.trans (heq 4)
  have hb : v 2 = v 0 + 2 * (1 - y - x) := by linarith
  have atom := f2.atom_zero hb
  have fb : FbJ y (1 - y - x) (v 5) (sJ x (1 - y - x) (v 5) (v 0) ((v 3) - (1 - y - x)))
      ((v 1) + (1 - y - x)) (v 0 + 2 * (1 - y - x)) - 1 = 0 := by
    rw [← hb, FbJ, fJ_eq, sJ_eq]
    unfold UD sD at atom
    linarith
  rw [hq] at e0 e1 e2
  constructor
  · funext k
    show evalAt (Cert.T1b.progs 0).eq ((Cert.T1b.progs 0).eqOut k) ![v 0, v 1, v 3, v 4, v 5] y x = 0
    fin_cases k
    · show evalAt (Cert.T1b.progs 0).eq ((Cert.T1b.progs 0).eqOut 0) _ y x = 0
      rw [Cert.T1b.eq0]; exact e1
    · show evalAt (Cert.T1b.progs 0).eq ((Cert.T1b.progs 0).eqOut 1) _ y x = 0
      rw [Cert.T1b.eq1]; exact e2
    · show evalAt (Cert.T1b.progs 0).eq ((Cert.T1b.progs 0).eqOut 2) _ y x = 0
      rw [Cert.T1b.eq2]; exact e3
    · show evalAt (Cert.T1b.progs 0).eq ((Cert.T1b.progs 0).eqOut 3) _ y x = 0
      rw [Cert.T1b.eq3]; exact fb
    · show evalAt (Cert.T1b.progs 0).eq ((Cert.T1b.progs 0).eqOut 4) _ y x = 0
      rw [Cert.T1b.eq4]; exact e4
  · show evalAt (Cert.T1b.progs 0).cond 78 ![v 0, v 1, v 3, v 4, v 5] y x = 0
    refine (Cert.T1b.c13 _ y x).trans ?_
    show 2 * (v 4) - sJ y (1 - y - x) (v 4) (v 1) ((v 0) + (1 - y - x))
      * (((v 0) + (1 - y - x) + (1 - y - x)) * ((v 0) + (1 - y - x) + (1 - y - x))) = 0
    linarith

def BL : BoxData 6 := half (n := 6) K_y1L.box
/-- The right-hand box with twice the radius, so that it holds the left-hand solution. -/
def BR : BoxData 5 :=
  { half (n := 5) K_y1R.box with r := fun i => 2 * (half (n := 5) K_y1R.box).r i }
def E : BoxData 6 :=
  { BL with y0 := BL.y0 - BL.hy, hy := 0, v0 := fun i => BL.v0 i + BL.sl i * (-BL.hy) / S,
            r := fun i => BL.r i + 1 }
def proj : BoxData 5 where
  v0 := fun i => BL.v0 (![0, 1, 3, 4, 5] i)
  sl := fun i => BL.sl (![0, 1, 3, 4, 5] i)
  r := fun i => BL.r (![0, 1, 3, 4, 5] i)
  C := fun _ _ => 0
  y0 := BL.y0
  hy := BL.hy
  x0 := BL.x0
  hx := BL.hx
def mL : Fin 6 → Int := fun i => K_y1L.m (Fin.castAdd 6 i)
def rL : Fin 6 → Int := fun i => K_y1L.rho (Fin.castAdd 6 i)
def mR : Fin 5 → Int := fun i => K_y1R.m (Fin.castAdd 5 i)
def rR : Fin 5 → Int := fun i => 2 * K_y1R.rho (Fin.castAdd 5 i)
def PL : Progs 6 := { Cert.T1c.progs 1 with condOut := (Cert.T1c.progs 1).condOut.filter (fun o => o ∉ ([60, 135] : List Nat)), subs := 12 }
def PR : Progs 5 := { Cert.T1b.progs 1 with condOut := (Cert.T1b.progs 1).condOut.filter (fun o => o ∉ ([78] : List Nat)), subs := 12 }

theorem eL : eqOK (Cert.T1c.progs 1) BL = true := K_y1L.eq1
theorem eR : eqOK (Cert.T1b.progs 1) BR = true := by decide +kernel
theorem sL : sec1 (Cert.T1c.progs 1) BL mL rL = true := by decide +kernel
theorem sR : sec1 (Cert.T1b.progs 1) BR mR rR = true := by decide +kernel
theorem qL : qOK (Cert.T1c.progs 1) BL mL rL 60 true = true := by decide +kernel
theorem qR : qOK (Cert.T1b.progs 1) BR mR rR 78 false = true := by decide +kernel
theorem cL : condOK PL BL = true := by decide +kernel
theorem iL : iiiOK PL BL = true := by decide +kernel
theorem cR : condOK PR BR = true := by decide +kernel
theorem iR : iiiOK PR BR = true := by decide +kernel
theorem pos : posOK (Cert.T1c.progs 1) E 60 = true := by decide +kernel
theorem inE : inclOK BL E (BL.y0 - BL.hy) E.y0 = true := by decide +kernel
theorem in1 : inclOK proj BR (BL.y0 - BL.hy) (BL.y0 - BL.hy) = true := by decide +kernel
theorem in2 : inclOK proj BR (BL.y0 + BL.hy) (BL.y0 + BL.hy) = true := by decide +kernel

theorem good (x y : ℝ) (hx : InX BL x) (hy : InY BL y) : Good y x := by
  refine switch_good (PL := (Cert.T1c.progs 1)) (BL := BL) (PR := (Cert.T1b.progs 1)) (BR := BR) (E := E) (qo := 60) (ro := 78)
    (mL := mL) (ρL := rL) (mR := mR) (ρR := rR) eL eR sL sR qL qR
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    inE (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) pos
    (by decide +kernel) x hx (fun y => Good y x) ?gL ?gR ?ident y hy
  case gL =>
    intro y hy v t f q0
    have c := conds_of_tube cL iL hx hy t
    have e : ∀ o ∈ ([60, 135] : List Nat), 0 ≤ evalAt (Cert.T1c.progs 1).cond o v y x := by
      have e' : ∀ o ∈ ([60, 135] : List Nat), evalAt (Cert.T1c.progs 1).cond o v y x = evalAt (Cert.T1c.progs 1).cond 60 v y x := by
        intro o ho
        have a := Cert.T1c.c7 v y x
        have b := Cert.T1c.c22 v y x
        change evalAt (Cert.T1c.progs 1).cond 60 v y x = _ at a
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl
        · first | rfl | (refine b.trans (Eq.trans ?_ a.symm); ring)
        · first | rfl | (refine b.trans (Eq.trans ?_ a.symm); ring)
      intro o ho; rw [e' o ho]; exact q0
    have sd := Cert.T1c.sidesL1 v y x (fun i => congrFun f i)
      (fun o ho hn => c.1 o (List.mem_filter.2 ⟨ho, by simpa using hn⟩)) e c.2
    exact good_of_sides sd.1 sd.2.1 (by ring) (by ring) sd.2.2
  case gR =>
    intro y hy v t f r0
    have hxR : InX BR x := hx
    have c := conds_of_tube cR iR hxR hy t
    have sd := Cert.T1b.sidesR1 v y x (fun i => congrFun f i)
      (fun o ho hn => c.1 o (List.mem_filter.2 ⟨ho, by simpa using hn⟩))
      (fun o ho => by rw [List.mem_singleton.1 ho]; exact r0.le) c.2
    exact good_of_sides sd.1 sd.2.1 (by ring) (by ring) sd.2.2
  case ident =>
    intro y hy v t f q0
    have c := conds_of_tube cL iL hx hy t
    have a := Cert.T1c.c7 v y x
    change evalAt (Cert.T1c.progs 1).cond 60 v y x = _ at a
    have hq : v 2 - (1 - y - x) = v 0 + (1 - y - x) := by
      have := a.symm.trans q0
      linarith
    have e : ∀ o ∈ ([60, 135] : List Nat), 0 ≤ evalAt (Cert.T1c.progs 1).cond o v y x := by
      intro o ho
      have b := Cert.T1c.c22 v y x
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl
      · first | exact q0.ge | (refine le_of_le_of_eq (le_of_eq ?_) b.symm; linarith)
      · first | exact q0.ge | (refine le_of_le_of_eq (le_of_eq ?_) b.symm; linarith)
    have sd := Cert.T1c.sidesL1 v y x (fun i => congrFun f i)
      (fun o ho hn => c.1 o (List.mem_filter.2 ⟨ho, by simpa using hn⟩)) e c.2
    have id := ident v y x (fun i => congrFun f i) hq sd.2.1
    refine ⟨![v 0, v 1, v 3, v 4, v 5], ?_, id.1, id.2⟩
    have yr : y ∈ Icc (((BL.y0 - BL.hy : Int) : ℝ) / S) (((BL.y0 + BL.hy : Int) : ℝ) / S) := by
      have := (InY_iff _ _).1 hy
      unfold yLo yHi at this
      push_cast; exact this
    have tp : Tube proj y (![v 0, v 1, v 3, v 4, v 5]) := by
      intro i
      have := t (![0, 1, 3, 4, 5] i)
      have e : (![v 0, v 1, v 3, v 4, v 5] : Fin 5 → ℝ) i = v (![0, 1, 3, 4, 5] i) := by fin_cases i <;> rfl
      rw [e]; exact this
    exact inclOK_range2 in1 in2 yr tp

theorem covered : ∀ x ∈ Icc (269460244208 / 10 ^ 12 : ℝ) (269460246208 / 10 ^ 12),
    Run.Covered 126537309404510 126539240322846 x estar := by
  intro x hx y h1 h2
  have hS := S_pos
  have hxb : InX BL x := by
    have a := hx.1; have b := hx.2
    have e1 : BL.x0 = 75846316244369 := by decide +kernel
    have e2 : BL.hx = 284290 := by decide +kernel
    have hS' : (S : ℝ) = 281474976710656 := by norm_num [S]
    unfold InX; rw [e1, e2, hS', abs_le]; push_cast
    constructor <;> (norm_num at a b ⊢; linarith)
  have hyb : InY BL y := by
    rw [InY_iff]
    have e1 : BL.y0 - BL.hy ≤ 126537309404510 := by decide +kernel
    have e2 : 126539240322846 ≤ BL.y0 + BL.hy := by decide +kernel
    unfold yLo yHi
    rw [← Int.cast_sub, ← Int.cast_add]
    exact ⟨le_trans (a_le' e1) h1, le_trans h2 (a_le' e2)⟩
  have hyx : y + x ≤ 1 := by
    have a : ((126539240322846 : Int) : ℝ) / S ≤ 6 / 10 := by norm_num [S]
    have b := hx.2; norm_num at b; linarith
  obtain ⟨μ1, μ2, he, hv⟩ := good x y hxb hyb
  obtain ⟨q1, q2⟩ := Run.subgame_of_priceEq hyx he
  exact ⟨μ1, μ2, q1, q2.trans_le hv⟩

end Sw1

#print axioms Sw1.covered
