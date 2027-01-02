import SwT2
import P_T1cs
import SwGen
import WY0Data
import Assembly
import K_y0L

/-! # The stretch around the change of type y0 (T2 to T1c) -/

open IA Cert Hotelling MeasureTheory Set
set_option maxRecDepth 100000

namespace Sw0
open Cert.T1cs (sJs sJs_eq KAJs KBJs intUJs)

attribute [local irreducible] IA.evalAt IA.rrun IA.J

/-- The unknowns of type T1c at a solution of type T2. -/
noncomputable def W (w : Fin 3 → ℝ) (y x : ℝ) : Fin 6 → ℝ :=
  ![w 0 * w 0 / 2, w 0 - (1 - y - x), w 0, w 1 + (1 - y - x), w 0 * w 0 / 2, w 2]

/-- Where `cond_h` vanishes, the solution of type T2 solves the equations of type T1c. -/
lemma ident (w : Fin 3 → ℝ) (y x : ℝ)
    (heq : ∀ i, evalAt (Cert.T2.progs 1).eq ((Cert.T2.progs 1).eqOut i) w y x = 0)
    (hh : evalAt (Cert.T2.progs 1).cond 86 w y x = 0)
    (f : Facts2w x y (1 - y - x) (w 0) (w 1) (w 2)) (hw : 0 < w 0 - (1 - y - x)) :
    Fv (Cert.T1cs.progs 1) (W w y x) y x = 0 ∧
    evalAt (Cert.T1cs.progs 1).cond 24 (W w y x) y x = 0 := by
  set z : ℝ := 1 - y - x with hz
  have W0 : W w y x 0 = w 0 * w 0 / 2 := rfl
  have W1 : W w y x 1 = w 0 - z := rfl
  have W2 : W w y x 2 = w 0 := rfl
  have W3 : W w y x 3 = w 1 + z := rfl
  have W4 : W w y x 4 = w 0 * w 0 / 2 := rfl
  have W5 : W w y x 5 = w 2 := rfl
  have e0 := (Cert.T2.eq0 w y x).symm.trans (heq 0)
  have e1 := (Cert.T2.eq1 w y x).symm.trans (heq 1)
  have h13 := (Cert.T2.c13 w y x).symm.trans hh
  rw [← hz] at e0 e1 h13
  have t := f.t2
  have a1 : w 0 * w 0 / 2 = w 0 ^ 2 / 2 := by ring
  have hsD : sD x (w 2) z (w 0 ^ 2 / 2) (w 1) = T2sJ x z (w 0) (w 1) (w 2) := by
    unfold sD T2sJ; rw [sJ_eq, a1]
  have hx0 : x ≠ 0 := t.hx.ne'
  have hy0 : y ≠ 0 := t.hy.ne'
  -- the shifted integral of side 1 has length zero
  have c1 : 0 < w 0 - z + z := by
    have := t.hb1; linarith
  have s1 : sJs y z (w 0 * w 0 / 2) (w 0 - z) (w 0 - z) = 1 := by
    rw [sJs_eq c1 (by linarith)]
    unfold sJ J
    simp
  have e2v : W w y x 2 - z = W w y x 1 := by rw [W1, W2]
  constructor
  swap
  · refine (Cert.T1cs.c6 _ y x).trans ?_
    rw [← hz, W1, W2]
    ring
  funext k
  show evalAt (Cert.T1cs.progs 0).eq ((Cert.T1cs.progs 0).eqOut k) (W w y x) y x = 0
  fin_cases k
  · show evalAt (Cert.T1cs.progs 0).eq ((Cert.T1cs.progs 0).eqOut 0) (W w y x) y x = 0
    rw [Cert.T1cs.eq0, ← hz, e2v, W1, W4, s1]
    ring_nf
  · show evalAt (Cert.T1cs.progs 0).eq ((Cert.T1cs.progs 0).eqOut 1) (W w y x) y x = 0
    rw [Cert.T1cs.eq1, ← hz, e2v, W0, W1, W4]
    unfold KAJs
    rw [s1]
    have : y = 1 - x - z := by rw [hz]; ring
    rw [this]
    ring
  · show evalAt (Cert.T1cs.progs 0).eq ((Cert.T1cs.progs 0).eqOut 2) (W w y x) y x = 0
    rw [Cert.T1cs.eq2, ← hz, e2v, W0, W1, W3, W4]
    unfold KBJs intUJs
    rw [s1]
    have i2 : T2intS2 x z (w 0) (w 1)
        = (w 1 + z - (w 0 * w 0 / 2 + z))
          - (2 * (w 0 * w 0 / 2) * (1 / (w 0 * w 0 / 2) - 1 / w 1)
            - 2 * x * T2Fb x z (w 0) (w 1)) := rfl
    have fb : FbJ x z (w 0 * w 0 / 2) 1 (w 0 * w 0 / 2 + z) (w 1 + z) - (1 - 1)
        = T2Fb x z (w 0) (w 1) := by
      unfold FbJ T2Fb
      rw [sub_self, sub_zero,
        show w 1 + z - (w 0 * w 0 / 2 + z) = w 1 - w 0 * w 0 / 2 by ring]
    rw [fb, show w 0 * w 0 / 2 + z - z = w 0 * w 0 / 2 by ring, show w 1 + z - z = w 1 by ring,
      show w 0 - z + z = w 0 by ring]
    have key : y + (w 0 * w 0 / 2 + z - (w 0 - z) + T2intS2 x z (w 0) (w 1)) / 2 = w 0 / 2 := by
      have h := e1
      have hxz : x = 1 - y - z := by rw [hz]; ring
      linear_combination (-1 : ℝ) * h + (0 : ℝ) * hxz
    rw [i2] at key
    linear_combination (w 0) * key
  · show evalAt (Cert.T1cs.progs 0).eq ((Cert.T1cs.progs 0).eqOut 3) (W w y x) y x = 0
    rw [Cert.T1cs.eq3, ← hz, W0, W3, W5, show w 1 + z - z = w 1 by ring]
    exact e0
  · show evalAt (Cert.T1cs.progs 0).eq ((Cert.T1cs.progs 0).eqOut 4) (W w y x) y x = 0
    rw [Cert.T1cs.eq4, ← hz, W0, W1, W3, W5, show w 1 + z - z = w 1 by ring,
      show w 0 - z + z = w 0 by ring]
    unfold KAJ
    change (w 0 - z) * (x + y * T2sJ x z (w 0) (w 1) (w 2) + ((w 0 * w 0 / 2 - w 0 + 2 * z)
      + (2 * x * (T2sJ x z (w 0) (w 1) (w 2) - 1)
        + 2 * w 2 * (1 / (w 0 * w 0 / 2 + z) - 1 / (w 1 + z)))
      + T2sJ x z (w 0) (w 1) (w 2) * (w 0 - w 1)) / 2) - w 2 = 0
    unfold T2intS1 at h13
    linear_combination (-1 : ℝ) * h13
  · show evalAt (Cert.T1cs.progs 0).eq ((Cert.T1cs.progs 0).eqOut 5) (W w y x) y x = 0
    rw [Cert.T1cs.eq5, ← hz, W0, W1, W2, W3, W5]
    have hcz : w 1 + z - z = w 1 := by ring
    have U : intUJ x y z (w 2) (w 0 * w 0 / 2) (w 1) (w 0 - z + z) (w 0) = 0 := by
      unfold intUJ FbJ fJ J
      rw [show w 0 - z + z = w 0 by ring]
      simp
    have hb2 : 0 < w 0 - z := hw
    rw [Cert.T1cs.KBJt_eq (by linarith) (by rw [show w 0 - z + z - z = w 0 - z by ring]; exact hb2)]
    unfold KBJ
    rw [hcz, U]
    -- the rival's profit at its highest price `c + z`, from Lemma T2
    have p := t.firm2_supp (p := w 1 + z)
      ⟨by have := t.hac; linarith, le_rfl⟩
    have o := t.firm2_outer (p := w 1 + z) (by have := t.hac; linarith)
      (by have := t.hcb; linarith)
    rw [o, hcz] at p
    rw [t.G1_cb le_rfl t.hcb.le, t.Gi1_cb t.hcb.le le_rfl, hsD] at p
    rw [show w 0 - z + z = w 0 by ring]
    change (w 1 + z) * (x * T2sJ x z (w 0) (w 1) (w 2)
      + (T2sJ x z (w 0) (w 1) (w 2) * (w 0 - w 1) + 0) / 2) - w 2 = 0
    rw [add_zero]
    linear_combination p

def BL : BoxData 3 := half (n := 3) K_y0L.box
def E : BoxData 3 :=
  { BL with y0 := BL.y0 - BL.hy, hy := 0, v0 := fun i => BL.v0 i + BL.sl i * (-BL.hy) / S,
            r := fun i => BL.r i + 1 }
def mL : Fin 3 → Int := fun i => K_y0L.m (Fin.castAdd 3 i)
def rL : Fin 3 → Int := fun i => K_y0L.rho (Fin.castAdd 3 i)
def PL : Progs 3 := { Cert.T2.progs 1 with condOut := (Cert.T2.progs 1).condOut.filter (fun o => o ∉ ([86] : List Nat)), subs := 12 }
def PR : Progs 6 := { Cert.T1cs.progs 1 with condOut := (Cert.T1cs.progs 1).condOut.filter (fun o => o ∉ ([24, 108] : List Nat)), subs := 12 }

/-- Enclosures of `W - cen BR` with the `y`-dependence collected into one coefficient. -/
def Dy : Iv := ivPm BL.hy
def Dx : Iv := ivPm BL.hx
def E0 (j : Fin 3) : Iv := ivPm (BL.r j)
def A (j : Fin 3) : Iv := Iv.pt (BL.v0 j)
def Sl (j : Fin 3) : Iv := Iv.pt (BL.sl j)
def AR (i : Fin 6) : Iv := Iv.pt (WY0.BR.v0 i)
def SR (i : Fin 6) : Iv := Iv.pt (WY0.BR.sl i)
def one : Iv := Iv.pt S
def hf : Iv := Iv.pt (S / 2)
def dsq (i : Fin 6) : Iv :=
  (((((A 0).mul (A 0)).mul hf).sub (AR i)).add ((((A 0).mul (Sl 0)).sub (SR i)).mul Dy)).add
    (((A 0).mul (E0 0)).add (((((Sl 0).mul Dy).add (E0 0)).mul (((Sl 0).mul Dy).add (E0 0))).mul hf))
def DI : Fin 6 → Iv :=
  ![dsq 0,
    (((((A 0).sub one).add (Iv.pt BL.y0)).add (Iv.pt BL.x0)).sub (AR 1)).add
      (((((Sl 0).add one).sub (SR 1)).mul Dy).add ((E0 0).add Dx)),
    ((A 0).sub (AR 2)).add ((((Sl 0).sub (SR 2)).mul Dy).add (E0 0)),
    (((((A 1).add one).sub (Iv.pt BL.y0)).sub (Iv.pt BL.x0)).sub (AR 3)).add
      (((((Sl 1).sub one).sub (SR 3)).mul Dy).add ((E0 1).sub Dx)),
    dsq 4,
    ((A 2).sub (AR 5)).add ((((Sl 2).sub (SR 5)).mul Dy).add (E0 2))]
def inTube : Bool :=
  (List.ofFn fun i : Fin 6 => decide ((DI i).mag ≤ WY0.BR.r i)).all id

theorem eL : eqOK (Cert.T2.progs 1) BL = true := K_y0L.eq1
theorem eR : eqOK (Cert.T1cs.progs 1) WY0.BR = true := by decide +kernel
theorem sL : sec1 (Cert.T2.progs 1) BL mL rL = true := by decide +kernel
theorem sR : sec1 (Cert.T1cs.progs 1) WY0.BR WY0.mR WY0.rR = true := by decide +kernel
theorem qL : qOK (Cert.T2.progs 1) BL mL rL 86 true = true := by decide +kernel
theorem qR : qOK (Cert.T1cs.progs 1) WY0.BR WY0.mR WY0.rR 24 false = true := by decide +kernel
theorem cL : condOK PL BL = true := by decide +kernel
theorem iL : iiiOK PL BL = true := by decide +kernel
theorem cR : condOK PR WY0.BR = true := by decide +kernel
theorem iR : iiiOK PR WY0.BR = true := by decide +kernel
theorem pos : posOK (Cert.T2.progs 1) E 86 = true := by decide +kernel
theorem inE : inclOK BL E (BL.y0 - BL.hy) E.y0 = true := by decide +kernel
theorem inW : inTube = true := by decide +kernel

lemma Has_one : one.Has 1 := by
  have := Has_pt S
  rwa [div_self (ne_of_gt S_pos)] at this

lemma Has_hf : hf.Has (1 / 2 : ℝ) := by
  have := Has_pt (S / 2)
  have e : (((S / 2 : Int)) : ℝ) / S = 1 / 2 := by
    have h2 : (S / 2 : Int) * 2 = S := by decide
    have h : (((S / 2 : Int)) : ℝ) * 2 = (S : ℝ) := by exact_mod_cast h2
    have hS := S_pos
    field_simp
    linarith
  rwa [e] at this

lemma tube_W {x y : ℝ} (hx : InX BL x) (hy : InY BL y) {v : Fin 3 → ℝ} (t : Tube BL y v) :
    Tube WY0.BR y (W v y x) := by
  intro i
  have hS := S_pos
  set dy : ℝ := y - (BL.y0 : ℝ) / S with hdy
  set dx : ℝ := x - (BL.x0 : ℝ) / S with hdx
  set e : Fin 3 → ℝ := fun j => v j - cen BL y j with he
  have HDy : Dy.Has dy := Has_ivPm hy
  have HDx : Dx.Has dx := Has_ivPm hx
  have He : ∀ j, (E0 j).Has (e j) := fun j => Has_ivPm (t j)
  have HA : ∀ j, (A j).Has ((BL.v0 j : ℝ) / S) := fun j => Has_pt _
  have HSl : ∀ j, (Sl j).Has ((BL.sl j : ℝ) / S) := fun j => Has_pt _
  have HAR : ∀ i, (AR i).Has ((WY0.BR.v0 i : ℝ) / S) := fun i => Has_pt _
  have HSR : ∀ i, (SR i).Has ((WY0.BR.sl i : ℝ) / S) := fun i => Has_pt _
  have Hy0 : (Iv.pt BL.y0).Has ((BL.y0 : ℝ) / S) := Has_pt _
  have Hx0 : (Iv.pt BL.x0).Has ((BL.x0 : ℝ) / S) := Has_pt _
  have ey : WY0.BR.y0 = BL.y0 := by decide +kernel
  have vv : ∀ j, v j = (BL.v0 j : ℝ) / S + (BL.sl j : ℝ) / S * dy + e j := fun j => by
    simp only [he, cen, hdy]; ring
  have yy : y = (BL.y0 : ℝ) / S + dy := by rw [hdy]; ring
  have xx : x = (BL.x0 : ℝ) / S + dx := by rw [hdx]; ring
  have main : (DI i).Has (W v y x i - cen WY0.BR y i) := by
    have c : cen WY0.BR y i = (WY0.BR.v0 i : ℝ) / S + (WY0.BR.sl i : ℝ) / S * dy := by
      unfold cen; rw [ey]
    rw [c]
    have sq : ∀ i, (dsq i).Has (v 0 * v 0 / 2
        - ((WY0.BR.v0 i : ℝ) / S + (WY0.BR.sl i : ℝ) / S * dy)) := by
      intro i
      have q := Has_add (Has_mul (HSl 0) HDy) (He 0)
      have := Has_add
        (Has_add (Has_sub (Has_mul (Has_mul (HA 0) (HA 0)) Has_hf) (HAR i))
          (Has_mul (Has_sub (Has_mul (HA 0) (HSl 0)) (HSR i)) HDy))
        (Has_add (Has_mul (HA 0) (He 0)) (Has_mul (Has_mul q q) Has_hf))
      unfold dsq
      refine (congrArg _ ?_).mp this
      rw [vv 0]; ring
    fin_cases i
    all_goals simp only [Fin.reduceFinMk]
    · exact sq 0
    · have := Has_add
        (Has_sub (Has_add (Has_add (Has_sub (HA 0) Has_one) Hy0) Hx0) (HAR 1))
        (Has_add (Has_mul (Has_sub (Has_add (HSl 0) Has_one) (HSR 1)) HDy) (Has_add (He 0) HDx))
      refine (congrArg _ ?_).mp this
      show _ = v 0 - (1 - y - x) - _
      rw [vv 0, yy, xx]; ring
    · have := Has_add (Has_sub (HA 0) (HAR 2))
        (Has_add (Has_mul (Has_sub (HSl 0) (HSR 2)) HDy) (He 0))
      refine (congrArg _ ?_).mp this
      show _ = v 0 - _
      rw [vv 0]; ring
    · have := Has_add
        (Has_sub (Has_sub (Has_sub (Has_add (HA 1) Has_one) Hy0) Hx0) (HAR 3))
        (Has_add (Has_mul (Has_sub (Has_sub (HSl 1) Has_one) (HSR 3)) HDy) (Has_sub (He 1) HDx))
      refine (congrArg _ ?_).mp this
      show _ = v 1 + (1 - y - x) - _
      rw [vv 1, yy, xx]; ring
    · exact sq 4
    · have := Has_add (Has_sub (HA 2) (HAR 5))
        (Has_add (Has_mul (Has_sub (HSl 2) (HSR 5)) HDy) (He 2))
      refine (congrArg _ ?_).mp this
      show _ = v 2 - _
      rw [vv 2]; ring
  refine le_trans (Has_mag main) ?_
  unfold rad
  refine div_le_div_of_nonneg_right ?_ hS.le
  have h := List.all_eq_true.1 inW _ (List.mem_ofFn.2 ⟨i, rfl⟩)
  simp only [id_eq, decide_eq_true_eq] at h
  exact_mod_cast h

theorem good (x y : ℝ) (hx : InX BL x) (hy : InY BL y) : Good y x := by
  refine switch_good (PL := (Cert.T2.progs 1)) (BL := BL) (PR := (Cert.T1cs.progs 1)) (BR := WY0.BR) (E := E)
    (qo := 86) (ro := 24) (mL := mL) (ρL := rL) (mR := WY0.mR) (ρR := WY0.rR) eL eR sL sR qL qR
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    inE (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) pos
    (by decide +kernel) x hx (fun y => Good y x) ?gL ?gR ?ident y hy
  case gL =>
    intro y hy v t f q0
    have c := conds_of_tube cL iL hx hy t
    have sd := Cert.T2.factsY0 v y x (fun i => congrFun f i)
      (fun o ho hn => c.1 o (List.mem_filter.2 ⟨ho, by simpa using hn⟩)) q0 c.2
    obtain ⟨μ1, μ2, h, h1, -⟩ := lemma_T2 sd.1.t2
    refine ⟨μ1, μ2, h, ?_⟩
    rw [h1]
    have e : v 0 * v 0 / 2 = v 0 ^ 2 / 2 := by ring
    have := sd.2
    linarith
  case gR =>
    intro y hy v t f r0
    have hxR : InX WY0.BR x := by
      have e1 : BL.x0 = WY0.BR.x0 := by decide +kernel
      have e2 : BL.hx = WY0.BR.hx := by decide +kernel
      unfold InX at hx ⊢; rw [← e1, ← e2]; exact hx
    have c := conds_of_tube cR iR hxR hy t
    have sd := Cert.T1cs.sidesY0 v y x (fun i => congrFun f i)
      (fun o ho hn => c.1 o (List.mem_filter.2 ⟨ho, by simpa using hn⟩)) r0 c.2
    exact good_of_sides sd.1 sd.2.1 (by ring) (by ring) sd.2.2
  case ident =>
    intro y hy v t f q0
    have c := conds_of_tube cL iL hx hy t
    have sd := Cert.T2.factsY0 v y x (fun i => congrFun f i)
      (fun o ho hn => c.1 o (List.mem_filter.2 ⟨ho, by simpa using hn⟩)) q0.ge c.2
    have hw : 0 < v 0 - (1 - y - x) := by
      have := Has_sub (vIv_of_tube hy t 0) (Has_sub (Has_sub Has_one (Has_yIv hy)) (Has_xIv hx))
      exact pos_of_Has this (by decide +kernel)
    have id := ident v y x (fun i => congrFun f i) q0 sd.1 hw
    have tw : Tube WY0.BR y (W v y x) := tube_W hx hy t
    exact ⟨W v y x, tw, id.1, id.2⟩

lemma a_le' {u w : Int} (h : u ≤ w) : (u : ℝ) / S ≤ (w : ℝ) / S :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) S_pos.le

theorem covered : ∀ x ∈ Icc (269460244208 / 10 ^ 12 : ℝ) (269460246208 / 10 ^ 12),
    Run.Covered 69401154241976 69403118937310 x estar := by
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
    have e1 : BL.y0 - BL.hy ≤ 69401154241976 := by decide +kernel
    have e2 : 69403118937310 ≤ BL.y0 + BL.hy := by decide +kernel
    unfold yLo yHi
    rw [← Int.cast_sub, ← Int.cast_add]
    exact ⟨le_trans (a_le' e1) h1, le_trans h2 (a_le' e2)⟩
  have hyx : y + x ≤ 1 := by
    have a : ((69403118937310 : Int) : ℝ) / S ≤ 6 / 10 := by norm_num [S]
    have b := hx.2; norm_num at b; linarith
  obtain ⟨μ1, μ2, he, hv⟩ := good x y hxb hyb
  obtain ⟨q1, q2⟩ := Run.subgame_of_priceEq hyx he
  exact ⟨μ1, μ2, q1, q2.trans_le hv⟩

end Sw0

#print axioms Sw0.covered
