import Assembly
import Cover
import W1
import K_b0
import K_b1
import K_b2
import K_b3
import K_b4
import K_b5
import K_b6
import K_b7
import K_j1
import K_j2
import K_j3
import K_j4
import K_j5
import K_j6
import K_j7
import K_bs
import K_lo
import K_hi

/-! # The window around the location: `x*`, the symmetric equilibrium on the path, concavity -/

open IA Cert Hotelling MeasureTheory Set

set_option maxRecDepth 100000

namespace Win

attribute [local irreducible] IA.evalAt IA.rrun IA.J

abbrev P : Progs 6 := Cert.T1c.progs 1
abbrev Q : Progs (6 + 6) := tsys P

lemma InY_int {n : ℕ} (B : BoxData n) (a : Int) (h : (a - B.y0).natAbs ≤ B.hy.toNat) (h0 : 0 ≤ B.hy) :
    InY B ((a : ℝ) / S) := by
  have hS := S_pos
  unfold InY
  rw [← sub_div, abs_div, abs_of_pos hS]
  refine div_le_div_of_nonneg_right ?_ hS.le
  have : ((a - B.y0).natAbs : Int) ≤ B.hy := by omega
  rw [Int.natCast_natAbs] at this
  exact_mod_cast this

lemma two_b0 : eqOK Q b0 = true := by
  rw [show Q = Prog2.L from Prog2.L_eq]; exact K_b0.eq
lemma two_b1 : eqOK Q b1 = true := by
  rw [show Q = Prog2.L from Prog2.L_eq]; exact K_b1.eq
lemma two_b2 : eqOK Q b2 = true := by
  rw [show Q = Prog2.L from Prog2.L_eq]; exact K_b2.eq
lemma two_b3 : eqOK Q b3 = true := by
  rw [show Q = Prog2.L from Prog2.L_eq]; exact K_b3.eq
lemma two_b4 : eqOK Q b4 = true := by
  rw [show Q = Prog2.L from Prog2.L_eq]; exact K_b4.eq
lemma two_b5 : eqOK Q b5 = true := by
  rw [show Q = Prog2.L from Prog2.L_eq]; exact K_b5.eq
lemma two_b6 : eqOK Q b6 = true := by
  rw [show Q = Prog2.L from Prog2.L_eq]; exact K_b6.eq
lemma two_b7 : eqOK Q b7 = true := by
  rw [show Q = Prog2.L from Prog2.L_eq]; exact K_b7.eq
lemma two_j1 : eqOK Q j1 = true := by
  rw [show Q = Prog2.L from Prog2.L_eq]; exact K_j1.eq
lemma two_j2 : eqOK Q j2 = true := by
  rw [show Q = Prog2.L from Prog2.L_eq]; exact K_j2.eq
lemma two_j3 : eqOK Q j3 = true := by
  rw [show Q = Prog2.L from Prog2.L_eq]; exact K_j3.eq
lemma two_j4 : eqOK Q j4 = true := by
  rw [show Q = Prog2.L from Prog2.L_eq]; exact K_j4.eq
lemma two_j5 : eqOK Q j5 = true := by
  rw [show Q = Prog2.L from Prog2.L_eq]; exact K_j5.eq
lemma two_j6 : eqOK Q j6 = true := by
  rw [show Q = Prog2.L from Prog2.L_eq]; exact K_j6.eq
lemma two_j7 : eqOK Q j7 = true := by
  rw [show Q = Prog2.L from Prog2.L_eq]; exact K_j7.eq
lemma two_bs : eqOK Q bs = true := by
  rw [show Q = Prog2.L from Prog2.L_eq]; exact K_bs.eq
lemma two_lo : eqOK Q lo = true := by
  rw [show Q = Prog2.L from Prog2.L_eq]; exact K_lo.eq
lemma two_hi : eqOK Q hi = true := by
  rw [show Q = Prog2.L from Prog2.L_eq]; exact K_hi.eq

lemma InX_congr {n m : ℕ} {B : BoxData n} {B' : BoxData m} (h1 : B.x0 = B'.x0) (h2 : B.hx = B'.hx)
    {x : ℝ} (h : InX B x) : InX B' x := by
  unfold InX at h ⊢; rw [← h1, ← h2]; exact h
lemma inx_b0 {x : ℝ} (h : InX bs x) : InX b0 x :=
  InX_congr (by decide +kernel) (by decide +kernel) h
lemma inx_b1 {x : ℝ} (h : InX bs x) : InX b1 x :=
  InX_congr (by decide +kernel) (by decide +kernel) h
lemma inx_b2 {x : ℝ} (h : InX bs x) : InX b2 x :=
  InX_congr (by decide +kernel) (by decide +kernel) h
lemma inx_b3 {x : ℝ} (h : InX bs x) : InX b3 x :=
  InX_congr (by decide +kernel) (by decide +kernel) h
lemma inx_b4 {x : ℝ} (h : InX bs x) : InX b4 x :=
  InX_congr (by decide +kernel) (by decide +kernel) h
lemma inx_b5 {x : ℝ} (h : InX bs x) : InX b5 x :=
  InX_congr (by decide +kernel) (by decide +kernel) h
lemma inx_b6 {x : ℝ} (h : InX bs x) : InX b6 x :=
  InX_congr (by decide +kernel) (by decide +kernel) h
lemma inx_b7 {x : ℝ} (h : InX bs x) : InX b7 x :=
  InX_congr (by decide +kernel) (by decide +kernel) h
lemma inx_j1 {x : ℝ} (h : InX bs x) : InX j1 x :=
  InX_congr (by decide +kernel) (by decide +kernel) h
lemma inx_j2 {x : ℝ} (h : InX bs x) : InX j2 x :=
  InX_congr (by decide +kernel) (by decide +kernel) h
lemma inx_j3 {x : ℝ} (h : InX bs x) : InX j3 x :=
  InX_congr (by decide +kernel) (by decide +kernel) h
lemma inx_j4 {x : ℝ} (h : InX bs x) : InX j4 x :=
  InX_congr (by decide +kernel) (by decide +kernel) h
lemma inx_j5 {x : ℝ} (h : InX bs x) : InX j5 x :=
  InX_congr (by decide +kernel) (by decide +kernel) h
lemma inx_j6 {x : ℝ} (h : InX bs x) : InX j6 x :=
  InX_congr (by decide +kernel) (by decide +kernel) h
lemma inx_j7 {x : ℝ} (h : InX bs x) : InX j7 x :=
  InX_congr (by decide +kernel) (by decide +kernel) h

lemma ok_b0 : BoxOK (n := 6) P b0 4 where
  idx := by decide +kernel
  one := one_b0
  two := two_b0
  hy := by decide +kernel
  sec := by
    rw [show tsys P = Prog2.L from Prog2.L_eq]
    exact ⟨K_b0.RV, K_b0.m, K_b0.rho, K_b0.v, K_b0.outs, K_b0.sec, K_b0.neg⟩

lemma ok_b1 : BoxOK (n := 6) P b1 4 where
  idx := by decide +kernel
  one := one_b1
  two := two_b1
  hy := by decide +kernel
  sec := by
    rw [show tsys P = Prog2.L from Prog2.L_eq]
    exact ⟨K_b1.RV, K_b1.m, K_b1.rho, K_b1.v, K_b1.outs, K_b1.sec, K_b1.neg⟩

lemma ok_b2 : BoxOK (n := 6) P b2 4 where
  idx := by decide +kernel
  one := one_b2
  two := two_b2
  hy := by decide +kernel
  sec := by
    rw [show tsys P = Prog2.L from Prog2.L_eq]
    exact ⟨K_b2.RV, K_b2.m, K_b2.rho, K_b2.v, K_b2.outs, K_b2.sec, K_b2.neg⟩

lemma ok_b3 : BoxOK (n := 6) P b3 4 where
  idx := by decide +kernel
  one := one_b3
  two := two_b3
  hy := by decide +kernel
  sec := by
    rw [show tsys P = Prog2.L from Prog2.L_eq]
    exact ⟨K_b3.RV, K_b3.m, K_b3.rho, K_b3.v, K_b3.outs, K_b3.sec, K_b3.neg⟩

lemma ok_b4 : BoxOK (n := 6) P b4 4 where
  idx := by decide +kernel
  one := one_b4
  two := two_b4
  hy := by decide +kernel
  sec := by
    rw [show tsys P = Prog2.L from Prog2.L_eq]
    exact ⟨K_b4.RV, K_b4.m, K_b4.rho, K_b4.v, K_b4.outs, K_b4.sec, K_b4.neg⟩

lemma ok_b5 : BoxOK (n := 6) P b5 4 where
  idx := by decide +kernel
  one := one_b5
  two := two_b5
  hy := by decide +kernel
  sec := by
    rw [show tsys P = Prog2.L from Prog2.L_eq]
    exact ⟨K_b5.RV, K_b5.m, K_b5.rho, K_b5.v, K_b5.outs, K_b5.sec, K_b5.neg⟩

lemma ok_b6 : BoxOK (n := 6) P b6 4 where
  idx := by decide +kernel
  one := one_b6
  two := two_b6
  hy := by decide +kernel
  sec := by
    rw [show tsys P = Prog2.L from Prog2.L_eq]
    exact ⟨K_b6.RV, K_b6.m, K_b6.rho, K_b6.v, K_b6.outs, K_b6.sec, K_b6.neg⟩

lemma ok_b7 : BoxOK (n := 6) P b7 4 where
  idx := by decide +kernel
  one := one_b7
  two := two_b7
  hy := by decide +kernel
  sec := by
    rw [show tsys P = Prog2.L from Prog2.L_eq]
    exact ⟨K_b7.RV, K_b7.m, K_b7.rho, K_b7.v, K_b7.outs, K_b7.sec, K_b7.neg⟩

noncomputable abbrev a0 : ℝ := ((75547883749144 : Int) : ℝ) / S
noncomputable abbrev a1 : ℝ := ((j1.y0 : Int) : ℝ) / S
noncomputable abbrev a2 : ℝ := ((j2.y0 : Int) : ℝ) / S
noncomputable abbrev a3 : ℝ := ((j3.y0 : Int) : ℝ) / S
noncomputable abbrev a4 : ℝ := ((j4.y0 : Int) : ℝ) / S
noncomputable abbrev a5 : ℝ := ((j5.y0 : Int) : ℝ) / S
noncomputable abbrev a6 : ℝ := ((j6.y0 : Int) : ℝ) / S
noncomputable abbrev a7 : ℝ := ((j7.y0 : Int) : ℝ) / S
noncomputable abbrev a8 : ℝ := ((76138981200232 : Int) : ℝ) / S

lemma lo0 : yLo b0 = a0 := by
  unfold yLo a0
  rw [← Int.cast_sub]
  congr 2

lemma up0 : yHi b0 = a1 := by
  unfold yHi a1
  rw [← Int.cast_add]
  congr 2

noncomputable abbrev f0 (x : ℝ) : ℝ → ℝ := fun y => sol P (half b0) x y 4
noncomputable abbrev g0 (x : ℝ) : ℝ → ℝ := fun y => sol Q b0 x y (Fin.natAdd 6 (4 : Fin 6))

lemma piece0 {x : ℝ} (hx : InX b0 x) : Piece a0 a1 (f0 x) (g0 x) := by
  have := piece_of_box ok_b0 hx
  rwa [lo0, up0] at this

lemma lo1 : yLo b1 = a1 := by
  unfold yLo a1
  rw [← Int.cast_sub]
  congr 2

lemma up1 : yHi b1 = a2 := by
  unfold yHi a2
  rw [← Int.cast_add]
  congr 2

noncomputable abbrev f1 (x : ℝ) : ℝ → ℝ := fun y => sol P (half b1) x y 4
noncomputable abbrev g1 (x : ℝ) : ℝ → ℝ := fun y => sol Q b1 x y (Fin.natAdd 6 (4 : Fin 6))

lemma piece1 {x : ℝ} (hx : InX b1 x) : Piece a1 a2 (f1 x) (g1 x) := by
  have := piece_of_box ok_b1 hx
  rwa [lo1, up1] at this

lemma lo2 : yLo b2 = a2 := by
  unfold yLo a2
  rw [← Int.cast_sub]
  congr 2

lemma up2 : yHi b2 = a3 := by
  unfold yHi a3
  rw [← Int.cast_add]
  congr 2

noncomputable abbrev f2 (x : ℝ) : ℝ → ℝ := fun y => sol P (half b2) x y 4
noncomputable abbrev g2 (x : ℝ) : ℝ → ℝ := fun y => sol Q b2 x y (Fin.natAdd 6 (4 : Fin 6))

lemma piece2 {x : ℝ} (hx : InX b2 x) : Piece a2 a3 (f2 x) (g2 x) := by
  have := piece_of_box ok_b2 hx
  rwa [lo2, up2] at this

lemma lo3 : yLo b3 = a3 := by
  unfold yLo a3
  rw [← Int.cast_sub]
  congr 2

lemma up3 : yHi b3 = a4 := by
  unfold yHi a4
  rw [← Int.cast_add]
  congr 2

noncomputable abbrev f3 (x : ℝ) : ℝ → ℝ := fun y => sol P (half b3) x y 4
noncomputable abbrev g3 (x : ℝ) : ℝ → ℝ := fun y => sol Q b3 x y (Fin.natAdd 6 (4 : Fin 6))

lemma piece3 {x : ℝ} (hx : InX b3 x) : Piece a3 a4 (f3 x) (g3 x) := by
  have := piece_of_box ok_b3 hx
  rwa [lo3, up3] at this

lemma lo4 : yLo b4 = a4 := by
  unfold yLo a4
  rw [← Int.cast_sub]
  congr 2

lemma up4 : yHi b4 = a5 := by
  unfold yHi a5
  rw [← Int.cast_add]
  congr 2

noncomputable abbrev f4 (x : ℝ) : ℝ → ℝ := fun y => sol P (half b4) x y 4
noncomputable abbrev g4 (x : ℝ) : ℝ → ℝ := fun y => sol Q b4 x y (Fin.natAdd 6 (4 : Fin 6))

lemma piece4 {x : ℝ} (hx : InX b4 x) : Piece a4 a5 (f4 x) (g4 x) := by
  have := piece_of_box ok_b4 hx
  rwa [lo4, up4] at this

lemma lo5 : yLo b5 = a5 := by
  unfold yLo a5
  rw [← Int.cast_sub]
  congr 2

lemma up5 : yHi b5 = a6 := by
  unfold yHi a6
  rw [← Int.cast_add]
  congr 2

noncomputable abbrev f5 (x : ℝ) : ℝ → ℝ := fun y => sol P (half b5) x y 4
noncomputable abbrev g5 (x : ℝ) : ℝ → ℝ := fun y => sol Q b5 x y (Fin.natAdd 6 (4 : Fin 6))

lemma piece5 {x : ℝ} (hx : InX b5 x) : Piece a5 a6 (f5 x) (g5 x) := by
  have := piece_of_box ok_b5 hx
  rwa [lo5, up5] at this

lemma lo6 : yLo b6 = a6 := by
  unfold yLo a6
  rw [← Int.cast_sub]
  congr 2

lemma up6 : yHi b6 = a7 := by
  unfold yHi a7
  rw [← Int.cast_add]
  congr 2

noncomputable abbrev f6 (x : ℝ) : ℝ → ℝ := fun y => sol P (half b6) x y 4
noncomputable abbrev g6 (x : ℝ) : ℝ → ℝ := fun y => sol Q b6 x y (Fin.natAdd 6 (4 : Fin 6))

lemma piece6 {x : ℝ} (hx : InX b6 x) : Piece a6 a7 (f6 x) (g6 x) := by
  have := piece_of_box ok_b6 hx
  rwa [lo6, up6] at this

lemma lo7 : yLo b7 = a7 := by
  unfold yLo a7
  rw [← Int.cast_sub]
  congr 2

lemma up7 : yHi b7 = a8 := by
  unfold yHi a8
  rw [← Int.cast_add]
  congr 2

noncomputable abbrev f7 (x : ℝ) : ℝ → ℝ := fun y => sol P (half b7) x y 4
noncomputable abbrev g7 (x : ℝ) : ℝ → ℝ := fun y => sol Q b7 x y (Fin.natAdd 6 (4 : Fin 6))

lemma piece7 {x : ℝ} (hx : InX b7 x) : Piece a7 a8 (f7 x) (g7 x) := by
  have := piece_of_box ok_b7 hx
  rwa [lo7, up7] at this

lemma junc1 {x : ℝ} (hx : InX bs x) : f0 x a1 = f1 x a1 ∧ g0 x a1 = g1 x a1 := by
  have hxl : InX b0 x := inx_b0 hx
  have hxr : InX b1 x := inx_b1 hx
  have hxj : InX j1 x := inx_j1 hx
  have yj : InY j1 a1 := InY_int _ _ (by decide +kernel) (by decide +kernel)
  have yl : InY b0 a1 := InY_int _ _ (by decide +kernel) (by decide +kernel)
  have yr : InY b1 a1 := InY_int _ _ (by decide +kernel) (by decide +kernel)
  have s := sol_spec two_j1 hxj yj
  have t1 : Tube b0 a1 (sol Q j1 x a1) :=
    inclOK_sound (A := j1) (B := b0) (ya := j1.y0) (yb := j1.y0) (by decide +kernel) s.1
  have t2 : Tube b1 a1 (sol Q j1 x a1) :=
    inclOK_sound (A := j1) (B := b1) (ya := j1.y0) (yb := j1.y0) (by decide +kernel) s.1
  have e1 := sol_unique two_b0 hxl yl t1 s.2
  have e2 := sol_unique two_b1 hxr yr t2 s.2
  have h1 := two_sound (P := P) (B := b0) (by decide +kernel) one_b0 two_b0 hxl yl
  have h2 := two_sound (P := P) (B := b1) (by decide +kernel) one_b1 two_b1 hxr yr
  have e : sol Q b0 x a1 = sol Q b1 x a1 := e1.symm.trans e2
  refine ⟨?_, congrFun e _⟩
  have : sol P (half b0) x a1 = sol P (half b1) x a1 := by
    rw [← h1.1, ← h2.1, e]
  exact congrFun this _

lemma junc2 {x : ℝ} (hx : InX bs x) : f1 x a2 = f2 x a2 ∧ g1 x a2 = g2 x a2 := by
  have hxl : InX b1 x := inx_b1 hx
  have hxr : InX b2 x := inx_b2 hx
  have hxj : InX j2 x := inx_j2 hx
  have yj : InY j2 a2 := InY_int _ _ (by decide +kernel) (by decide +kernel)
  have yl : InY b1 a2 := InY_int _ _ (by decide +kernel) (by decide +kernel)
  have yr : InY b2 a2 := InY_int _ _ (by decide +kernel) (by decide +kernel)
  have s := sol_spec two_j2 hxj yj
  have t1 : Tube b1 a2 (sol Q j2 x a2) :=
    inclOK_sound (A := j2) (B := b1) (ya := j2.y0) (yb := j2.y0) (by decide +kernel) s.1
  have t2 : Tube b2 a2 (sol Q j2 x a2) :=
    inclOK_sound (A := j2) (B := b2) (ya := j2.y0) (yb := j2.y0) (by decide +kernel) s.1
  have e1 := sol_unique two_b1 hxl yl t1 s.2
  have e2 := sol_unique two_b2 hxr yr t2 s.2
  have h1 := two_sound (P := P) (B := b1) (by decide +kernel) one_b1 two_b1 hxl yl
  have h2 := two_sound (P := P) (B := b2) (by decide +kernel) one_b2 two_b2 hxr yr
  have e : sol Q b1 x a2 = sol Q b2 x a2 := e1.symm.trans e2
  refine ⟨?_, congrFun e _⟩
  have : sol P (half b1) x a2 = sol P (half b2) x a2 := by
    rw [← h1.1, ← h2.1, e]
  exact congrFun this _

lemma junc3 {x : ℝ} (hx : InX bs x) : f2 x a3 = f3 x a3 ∧ g2 x a3 = g3 x a3 := by
  have hxl : InX b2 x := inx_b2 hx
  have hxr : InX b3 x := inx_b3 hx
  have hxj : InX j3 x := inx_j3 hx
  have yj : InY j3 a3 := InY_int _ _ (by decide +kernel) (by decide +kernel)
  have yl : InY b2 a3 := InY_int _ _ (by decide +kernel) (by decide +kernel)
  have yr : InY b3 a3 := InY_int _ _ (by decide +kernel) (by decide +kernel)
  have s := sol_spec two_j3 hxj yj
  have t1 : Tube b2 a3 (sol Q j3 x a3) :=
    inclOK_sound (A := j3) (B := b2) (ya := j3.y0) (yb := j3.y0) (by decide +kernel) s.1
  have t2 : Tube b3 a3 (sol Q j3 x a3) :=
    inclOK_sound (A := j3) (B := b3) (ya := j3.y0) (yb := j3.y0) (by decide +kernel) s.1
  have e1 := sol_unique two_b2 hxl yl t1 s.2
  have e2 := sol_unique two_b3 hxr yr t2 s.2
  have h1 := two_sound (P := P) (B := b2) (by decide +kernel) one_b2 two_b2 hxl yl
  have h2 := two_sound (P := P) (B := b3) (by decide +kernel) one_b3 two_b3 hxr yr
  have e : sol Q b2 x a3 = sol Q b3 x a3 := e1.symm.trans e2
  refine ⟨?_, congrFun e _⟩
  have : sol P (half b2) x a3 = sol P (half b3) x a3 := by
    rw [← h1.1, ← h2.1, e]
  exact congrFun this _

lemma junc4 {x : ℝ} (hx : InX bs x) : f3 x a4 = f4 x a4 ∧ g3 x a4 = g4 x a4 := by
  have hxl : InX b3 x := inx_b3 hx
  have hxr : InX b4 x := inx_b4 hx
  have hxj : InX j4 x := inx_j4 hx
  have yj : InY j4 a4 := InY_int _ _ (by decide +kernel) (by decide +kernel)
  have yl : InY b3 a4 := InY_int _ _ (by decide +kernel) (by decide +kernel)
  have yr : InY b4 a4 := InY_int _ _ (by decide +kernel) (by decide +kernel)
  have s := sol_spec two_j4 hxj yj
  have t1 : Tube b3 a4 (sol Q j4 x a4) :=
    inclOK_sound (A := j4) (B := b3) (ya := j4.y0) (yb := j4.y0) (by decide +kernel) s.1
  have t2 : Tube b4 a4 (sol Q j4 x a4) :=
    inclOK_sound (A := j4) (B := b4) (ya := j4.y0) (yb := j4.y0) (by decide +kernel) s.1
  have e1 := sol_unique two_b3 hxl yl t1 s.2
  have e2 := sol_unique two_b4 hxr yr t2 s.2
  have h1 := two_sound (P := P) (B := b3) (by decide +kernel) one_b3 two_b3 hxl yl
  have h2 := two_sound (P := P) (B := b4) (by decide +kernel) one_b4 two_b4 hxr yr
  have e : sol Q b3 x a4 = sol Q b4 x a4 := e1.symm.trans e2
  refine ⟨?_, congrFun e _⟩
  have : sol P (half b3) x a4 = sol P (half b4) x a4 := by
    rw [← h1.1, ← h2.1, e]
  exact congrFun this _

lemma junc5 {x : ℝ} (hx : InX bs x) : f4 x a5 = f5 x a5 ∧ g4 x a5 = g5 x a5 := by
  have hxl : InX b4 x := inx_b4 hx
  have hxr : InX b5 x := inx_b5 hx
  have hxj : InX j5 x := inx_j5 hx
  have yj : InY j5 a5 := InY_int _ _ (by decide +kernel) (by decide +kernel)
  have yl : InY b4 a5 := InY_int _ _ (by decide +kernel) (by decide +kernel)
  have yr : InY b5 a5 := InY_int _ _ (by decide +kernel) (by decide +kernel)
  have s := sol_spec two_j5 hxj yj
  have t1 : Tube b4 a5 (sol Q j5 x a5) :=
    inclOK_sound (A := j5) (B := b4) (ya := j5.y0) (yb := j5.y0) (by decide +kernel) s.1
  have t2 : Tube b5 a5 (sol Q j5 x a5) :=
    inclOK_sound (A := j5) (B := b5) (ya := j5.y0) (yb := j5.y0) (by decide +kernel) s.1
  have e1 := sol_unique two_b4 hxl yl t1 s.2
  have e2 := sol_unique two_b5 hxr yr t2 s.2
  have h1 := two_sound (P := P) (B := b4) (by decide +kernel) one_b4 two_b4 hxl yl
  have h2 := two_sound (P := P) (B := b5) (by decide +kernel) one_b5 two_b5 hxr yr
  have e : sol Q b4 x a5 = sol Q b5 x a5 := e1.symm.trans e2
  refine ⟨?_, congrFun e _⟩
  have : sol P (half b4) x a5 = sol P (half b5) x a5 := by
    rw [← h1.1, ← h2.1, e]
  exact congrFun this _

lemma junc6 {x : ℝ} (hx : InX bs x) : f5 x a6 = f6 x a6 ∧ g5 x a6 = g6 x a6 := by
  have hxl : InX b5 x := inx_b5 hx
  have hxr : InX b6 x := inx_b6 hx
  have hxj : InX j6 x := inx_j6 hx
  have yj : InY j6 a6 := InY_int _ _ (by decide +kernel) (by decide +kernel)
  have yl : InY b5 a6 := InY_int _ _ (by decide +kernel) (by decide +kernel)
  have yr : InY b6 a6 := InY_int _ _ (by decide +kernel) (by decide +kernel)
  have s := sol_spec two_j6 hxj yj
  have t1 : Tube b5 a6 (sol Q j6 x a6) :=
    inclOK_sound (A := j6) (B := b5) (ya := j6.y0) (yb := j6.y0) (by decide +kernel) s.1
  have t2 : Tube b6 a6 (sol Q j6 x a6) :=
    inclOK_sound (A := j6) (B := b6) (ya := j6.y0) (yb := j6.y0) (by decide +kernel) s.1
  have e1 := sol_unique two_b5 hxl yl t1 s.2
  have e2 := sol_unique two_b6 hxr yr t2 s.2
  have h1 := two_sound (P := P) (B := b5) (by decide +kernel) one_b5 two_b5 hxl yl
  have h2 := two_sound (P := P) (B := b6) (by decide +kernel) one_b6 two_b6 hxr yr
  have e : sol Q b5 x a6 = sol Q b6 x a6 := e1.symm.trans e2
  refine ⟨?_, congrFun e _⟩
  have : sol P (half b5) x a6 = sol P (half b6) x a6 := by
    rw [← h1.1, ← h2.1, e]
  exact congrFun this _

lemma junc7 {x : ℝ} (hx : InX bs x) : f6 x a7 = f7 x a7 ∧ g6 x a7 = g7 x a7 := by
  have hxl : InX b6 x := inx_b6 hx
  have hxr : InX b7 x := inx_b7 hx
  have hxj : InX j7 x := inx_j7 hx
  have yj : InY j7 a7 := InY_int _ _ (by decide +kernel) (by decide +kernel)
  have yl : InY b6 a7 := InY_int _ _ (by decide +kernel) (by decide +kernel)
  have yr : InY b7 a7 := InY_int _ _ (by decide +kernel) (by decide +kernel)
  have s := sol_spec two_j7 hxj yj
  have t1 : Tube b6 a7 (sol Q j7 x a7) :=
    inclOK_sound (A := j7) (B := b6) (ya := j7.y0) (yb := j7.y0) (by decide +kernel) s.1
  have t2 : Tube b7 a7 (sol Q j7 x a7) :=
    inclOK_sound (A := j7) (B := b7) (ya := j7.y0) (yb := j7.y0) (by decide +kernel) s.1
  have e1 := sol_unique two_b6 hxl yl t1 s.2
  have e2 := sol_unique two_b7 hxr yr t2 s.2
  have h1 := two_sound (P := P) (B := b6) (by decide +kernel) one_b6 two_b6 hxl yl
  have h2 := two_sound (P := P) (B := b7) (by decide +kernel) one_b7 two_b7 hxr yr
  have e : sol Q b6 x a7 = sol Q b7 x a7 := e1.symm.trans e2
  refine ⟨?_, congrFun e _⟩
  have : sol P (half b6) x a7 = sol P (half b7) x a7 := by
    rw [← h1.1, ← h2.1, e]
  exact congrFun this _

noncomputable abbrev F7 (x : ℝ) := f7 x
noncomputable abbrev G7 (x : ℝ) := g7 x
noncomputable def F6 (x : ℝ) : ℝ → ℝ := fun y => if y ≤ a7 then f6 x y else F7 x y
noncomputable def G6 (x : ℝ) : ℝ → ℝ := fun y => if y ≤ a7 then g6 x y else G7 x y
noncomputable def F5 (x : ℝ) : ℝ → ℝ := fun y => if y ≤ a6 then f5 x y else F6 x y
noncomputable def G5 (x : ℝ) : ℝ → ℝ := fun y => if y ≤ a6 then g5 x y else G6 x y
noncomputable def F4 (x : ℝ) : ℝ → ℝ := fun y => if y ≤ a5 then f4 x y else F5 x y
noncomputable def G4 (x : ℝ) : ℝ → ℝ := fun y => if y ≤ a5 then g4 x y else G5 x y
noncomputable def F3 (x : ℝ) : ℝ → ℝ := fun y => if y ≤ a4 then f3 x y else F4 x y
noncomputable def G3 (x : ℝ) : ℝ → ℝ := fun y => if y ≤ a4 then g3 x y else G4 x y
noncomputable def F2 (x : ℝ) : ℝ → ℝ := fun y => if y ≤ a3 then f2 x y else F3 x y
noncomputable def G2 (x : ℝ) : ℝ → ℝ := fun y => if y ≤ a3 then g2 x y else G3 x y
noncomputable def F1 (x : ℝ) : ℝ → ℝ := fun y => if y ≤ a2 then f1 x y else F2 x y
noncomputable def G1 (x : ℝ) : ℝ → ℝ := fun y => if y ≤ a2 then g1 x y else G2 x y
noncomputable def F0 (x : ℝ) : ℝ → ℝ := fun y => if y ≤ a1 then f0 x y else F1 x y
noncomputable def G0 (x : ℝ) : ℝ → ℝ := fun y => if y ≤ a1 then g0 x y else G1 x y

lemma a_le {u w : Int} (h : u ≤ w) : (u : ℝ) / S ≤ (w : ℝ) / S :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) S_pos.le

lemma glued6 {x : ℝ} (hx : InX bs x) : Piece a6 a8 (F6 x) (G6 x) := by
  have hx1 : InX b6 x := inx_b6 hx
  have hx2 : InX b7 x := inx_b7 hx
  have Q' := piece7 hx2
  have e : F7 x a7 = f7 x a7 ∧ G7 x a7 = g7 x a7 := ⟨rfl, rfl⟩
  have j := junc7 hx
  exact Piece.glue (piece6 hx1) Q' (j.1.trans e.1.symm) (j.2.trans e.2.symm)

lemma glued5 {x : ℝ} (hx : InX bs x) : Piece a5 a8 (F5 x) (G5 x) := by
  have hx1 : InX b5 x := inx_b5 hx
  have Q' := glued6 hx
  have c : a6 ≤ a7 := a_le (by decide +kernel)
  have e : F6 x a6 = f6 x a6 ∧ G6 x a6 = g6 x a6 := by
    unfold F6 G6; exact ⟨if_pos c, if_pos c⟩
  have j := junc6 hx
  exact Piece.glue (piece5 hx1) Q' (j.1.trans e.1.symm) (j.2.trans e.2.symm)

lemma glued4 {x : ℝ} (hx : InX bs x) : Piece a4 a8 (F4 x) (G4 x) := by
  have hx1 : InX b4 x := inx_b4 hx
  have Q' := glued5 hx
  have c : a5 ≤ a6 := a_le (by decide +kernel)
  have e : F5 x a5 = f5 x a5 ∧ G5 x a5 = g5 x a5 := by
    unfold F5 G5; exact ⟨if_pos c, if_pos c⟩
  have j := junc5 hx
  exact Piece.glue (piece4 hx1) Q' (j.1.trans e.1.symm) (j.2.trans e.2.symm)

lemma glued3 {x : ℝ} (hx : InX bs x) : Piece a3 a8 (F3 x) (G3 x) := by
  have hx1 : InX b3 x := inx_b3 hx
  have Q' := glued4 hx
  have c : a4 ≤ a5 := a_le (by decide +kernel)
  have e : F4 x a4 = f4 x a4 ∧ G4 x a4 = g4 x a4 := by
    unfold F4 G4; exact ⟨if_pos c, if_pos c⟩
  have j := junc4 hx
  exact Piece.glue (piece3 hx1) Q' (j.1.trans e.1.symm) (j.2.trans e.2.symm)

lemma glued2 {x : ℝ} (hx : InX bs x) : Piece a2 a8 (F2 x) (G2 x) := by
  have hx1 : InX b2 x := inx_b2 hx
  have Q' := glued3 hx
  have c : a3 ≤ a4 := a_le (by decide +kernel)
  have e : F3 x a3 = f3 x a3 ∧ G3 x a3 = g3 x a3 := by
    unfold F3 G3; exact ⟨if_pos c, if_pos c⟩
  have j := junc3 hx
  exact Piece.glue (piece2 hx1) Q' (j.1.trans e.1.symm) (j.2.trans e.2.symm)

lemma glued1 {x : ℝ} (hx : InX bs x) : Piece a1 a8 (F1 x) (G1 x) := by
  have hx1 : InX b1 x := inx_b1 hx
  have Q' := glued2 hx
  have c : a2 ≤ a3 := a_le (by decide +kernel)
  have e : F2 x a2 = f2 x a2 ∧ G2 x a2 = g2 x a2 := by
    unfold F2 G2; exact ⟨if_pos c, if_pos c⟩
  have j := junc2 hx
  exact Piece.glue (piece1 hx1) Q' (j.1.trans e.1.symm) (j.2.trans e.2.symm)

lemma glued0 {x : ℝ} (hx : InX bs x) : Piece a0 a8 (F0 x) (G0 x) := by
  have hx1 : InX b0 x := inx_b0 hx
  have Q' := glued1 hx
  have c : a1 ≤ a2 := a_le (by decide +kernel)
  have e : F1 x a1 = f1 x a1 ∧ G1 x a1 = g1 x a1 := by
    unfold F1 G1; exact ⟨if_pos c, if_pos c⟩
  have j := junc1 hx
  exact Piece.glue (piece0 hx1) Q' (j.1.trans e.1.symm) (j.2.trans e.2.symm)

/-! ## Price equilibria along the window -/

lemma cov0 {x : ℝ} (hx : InX bs x) (y : ℝ) (hy : y ∈ Icc a0 a1) (hyx : y + x ≤ 1) :
    ∃ α β : Measure ℝ, SubgameEq y x α β ∧ profit y x α β = f0 x y := by
  have hx1 : InX b0 x := inx_b0 hx
  have yy : InY b0 y := (InY_iff _ _).2 (by rw [lo0, up0]; exact hy)
  have s := sol_spec one_b0 (x := x) (y := y) hx1 yy
  have c := conds_of_tube cond_b0 iii_b0 hx1 yy s.1
  have sd := Cert.T1c.sides _ y x (fun i => congrFun s.2 i) c.1 c.2
  obtain ⟨μ1, μ2, h, h1, -⟩ := lemma_D sd.1 sd.2
  obtain ⟨q1, q2⟩ := Run.subgame_of_priceEq hyx h
  exact ⟨μ1, μ2, q1, q2.trans h1⟩
lemma cov1 {x : ℝ} (hx : InX bs x) (y : ℝ) (hy : y ∈ Icc a1 a2) (hyx : y + x ≤ 1) :
    ∃ α β : Measure ℝ, SubgameEq y x α β ∧ profit y x α β = f1 x y := by
  have hx1 : InX b1 x := inx_b1 hx
  have yy : InY b1 y := (InY_iff _ _).2 (by rw [lo1, up1]; exact hy)
  have s := sol_spec one_b1 (x := x) (y := y) hx1 yy
  have c := conds_of_tube cond_b1 iii_b1 hx1 yy s.1
  have sd := Cert.T1c.sides _ y x (fun i => congrFun s.2 i) c.1 c.2
  obtain ⟨μ1, μ2, h, h1, -⟩ := lemma_D sd.1 sd.2
  obtain ⟨q1, q2⟩ := Run.subgame_of_priceEq hyx h
  exact ⟨μ1, μ2, q1, q2.trans h1⟩
lemma cov2 {x : ℝ} (hx : InX bs x) (y : ℝ) (hy : y ∈ Icc a2 a3) (hyx : y + x ≤ 1) :
    ∃ α β : Measure ℝ, SubgameEq y x α β ∧ profit y x α β = f2 x y := by
  have hx1 : InX b2 x := inx_b2 hx
  have yy : InY b2 y := (InY_iff _ _).2 (by rw [lo2, up2]; exact hy)
  have s := sol_spec one_b2 (x := x) (y := y) hx1 yy
  have c := conds_of_tube cond_b2 iii_b2 hx1 yy s.1
  have sd := Cert.T1c.sides _ y x (fun i => congrFun s.2 i) c.1 c.2
  obtain ⟨μ1, μ2, h, h1, -⟩ := lemma_D sd.1 sd.2
  obtain ⟨q1, q2⟩ := Run.subgame_of_priceEq hyx h
  exact ⟨μ1, μ2, q1, q2.trans h1⟩
lemma cov3 {x : ℝ} (hx : InX bs x) (y : ℝ) (hy : y ∈ Icc a3 a4) (hyx : y + x ≤ 1) :
    ∃ α β : Measure ℝ, SubgameEq y x α β ∧ profit y x α β = f3 x y := by
  have hx1 : InX b3 x := inx_b3 hx
  have yy : InY b3 y := (InY_iff _ _).2 (by rw [lo3, up3]; exact hy)
  have s := sol_spec one_b3 (x := x) (y := y) hx1 yy
  have c := conds_of_tube cond_b3 iii_b3 hx1 yy s.1
  have sd := Cert.T1c.sides _ y x (fun i => congrFun s.2 i) c.1 c.2
  obtain ⟨μ1, μ2, h, h1, -⟩ := lemma_D sd.1 sd.2
  obtain ⟨q1, q2⟩ := Run.subgame_of_priceEq hyx h
  exact ⟨μ1, μ2, q1, q2.trans h1⟩
lemma cov4 {x : ℝ} (hx : InX bs x) (y : ℝ) (hy : y ∈ Icc a4 a5) (hyx : y + x ≤ 1) :
    ∃ α β : Measure ℝ, SubgameEq y x α β ∧ profit y x α β = f4 x y := by
  have hx1 : InX b4 x := inx_b4 hx
  have yy : InY b4 y := (InY_iff _ _).2 (by rw [lo4, up4]; exact hy)
  have s := sol_spec one_b4 (x := x) (y := y) hx1 yy
  have c := conds_of_tube cond_b4 iii_b4 hx1 yy s.1
  have sd := Cert.T1c.sides _ y x (fun i => congrFun s.2 i) c.1 c.2
  obtain ⟨μ1, μ2, h, h1, -⟩ := lemma_D sd.1 sd.2
  obtain ⟨q1, q2⟩ := Run.subgame_of_priceEq hyx h
  exact ⟨μ1, μ2, q1, q2.trans h1⟩
lemma cov5 {x : ℝ} (hx : InX bs x) (y : ℝ) (hy : y ∈ Icc a5 a6) (hyx : y + x ≤ 1) :
    ∃ α β : Measure ℝ, SubgameEq y x α β ∧ profit y x α β = f5 x y := by
  have hx1 : InX b5 x := inx_b5 hx
  have yy : InY b5 y := (InY_iff _ _).2 (by rw [lo5, up5]; exact hy)
  have s := sol_spec one_b5 (x := x) (y := y) hx1 yy
  have c := conds_of_tube cond_b5 iii_b5 hx1 yy s.1
  have sd := Cert.T1c.sides _ y x (fun i => congrFun s.2 i) c.1 c.2
  obtain ⟨μ1, μ2, h, h1, -⟩ := lemma_D sd.1 sd.2
  obtain ⟨q1, q2⟩ := Run.subgame_of_priceEq hyx h
  exact ⟨μ1, μ2, q1, q2.trans h1⟩
lemma cov6 {x : ℝ} (hx : InX bs x) (y : ℝ) (hy : y ∈ Icc a6 a7) (hyx : y + x ≤ 1) :
    ∃ α β : Measure ℝ, SubgameEq y x α β ∧ profit y x α β = f6 x y := by
  have hx1 : InX b6 x := inx_b6 hx
  have yy : InY b6 y := (InY_iff _ _).2 (by rw [lo6, up6]; exact hy)
  have s := sol_spec one_b6 (x := x) (y := y) hx1 yy
  have c := conds_of_tube cond_b6 iii_b6 hx1 yy s.1
  have sd := Cert.T1c.sides _ y x (fun i => congrFun s.2 i) c.1 c.2
  obtain ⟨μ1, μ2, h, h1, -⟩ := lemma_D sd.1 sd.2
  obtain ⟨q1, q2⟩ := Run.subgame_of_priceEq hyx h
  exact ⟨μ1, μ2, q1, q2.trans h1⟩
lemma cov7 {x : ℝ} (hx : InX bs x) (y : ℝ) (hy : y ∈ Icc a7 a8) (hyx : y + x ≤ 1) :
    ∃ α β : Measure ℝ, SubgameEq y x α β ∧ profit y x α β = f7 x y := by
  have hx1 : InX b7 x := inx_b7 hx
  have yy : InY b7 y := (InY_iff _ _).2 (by rw [lo7, up7]; exact hy)
  have s := sol_spec one_b7 (x := x) (y := y) hx1 yy
  have c := conds_of_tube cond_b7 iii_b7 hx1 yy s.1
  have sd := Cert.T1c.sides _ y x (fun i => congrFun s.2 i) c.1 c.2
  obtain ⟨μ1, μ2, h, h1, -⟩ := lemma_D sd.1 sd.2
  obtain ⟨q1, q2⟩ := Run.subgame_of_priceEq hyx h
  exact ⟨μ1, μ2, q1, q2.trans h1⟩

lemma cov {x : ℝ} (hx : InX bs x) (y : ℝ) (hy : y ∈ Icc a0 a8) (hyx : y + x ≤ 1) :
    ∃ α β : Measure ℝ, SubgameEq y x α β ∧ profit y x α β = F0 x y := by
  by_cases h1 : y ≤ a1
  · have e : F0 x y = f0 x y := by unfold F0; exact if_pos h1
    rw [e]; exact cov0 hx y ⟨hy.1, h1⟩ hyx
  have e0 : F0 x y = F1 x y := by unfold F0; exact if_neg h1
  rw [e0]
  by_cases h2 : y ≤ a2
  · have e : F1 x y = f1 x y := by unfold F1; exact if_pos h2
    rw [e]; exact cov1 hx y ⟨(not_le.1 h1).le, h2⟩ hyx
  have e1 : F1 x y = F2 x y := by unfold F1; exact if_neg h2
  rw [e1]
  by_cases h3 : y ≤ a3
  · have e : F2 x y = f2 x y := by unfold F2; exact if_pos h3
    rw [e]; exact cov2 hx y ⟨(not_le.1 h2).le, h3⟩ hyx
  have e2 : F2 x y = F3 x y := by unfold F2; exact if_neg h3
  rw [e2]
  by_cases h4 : y ≤ a4
  · have e : F3 x y = f3 x y := by unfold F3; exact if_pos h4
    rw [e]; exact cov3 hx y ⟨(not_le.1 h3).le, h4⟩ hyx
  have e3 : F3 x y = F4 x y := by unfold F3; exact if_neg h4
  rw [e3]
  by_cases h5 : y ≤ a5
  · have e : F4 x y = f4 x y := by unfold F4; exact if_pos h5
    rw [e]; exact cov4 hx y ⟨(not_le.1 h4).le, h5⟩ hyx
  have e4 : F4 x y = F5 x y := by unfold F4; exact if_neg h5
  rw [e4]
  by_cases h6 : y ≤ a6
  · have e : F5 x y = f5 x y := by unfold F5; exact if_pos h6
    rw [e]; exact cov5 hx y ⟨(not_le.1 h5).le, h6⟩ hyx
  have e5 : F5 x y = F6 x y := by unfold F5; exact if_neg h6
  rw [e5]
  by_cases h7 : y ≤ a7
  · have e : F6 x y = f6 x y := by unfold F6; exact if_pos h7
    rw [e]; exact cov6 hx y ⟨(not_le.1 h6).le, h7⟩ hyx
  have e6 : F6 x y = F7 x y := by unfold F6; exact if_neg h7
  rw [e6]
  exact cov7 hx y ⟨(not_le.1 h7).le, hy.2⟩ hyx

/-! ## The location `x*` -/

noncomputable def hfun (x : ℝ) : ℝ := sol Q bs x x (Fin.natAdd 6 (4 : Fin 6))

noncomputable abbrev xa : ℝ := ((lo.y0 : Int) : ℝ) / S
noncomputable abbrev xb : ℝ := ((hi.y0 : Int) : ℝ) / S

lemma InXY_bs : ∀ x ∈ Icc xa xb, InY bs x ∧ InX bs x := by
  intro x hx
  have h : InY bs x := by
    rw [InY_iff]
    refine ⟨le_trans ?_ hx.1, le_trans hx.2 ?_⟩
    · unfold yLo xa; rw [← Int.cast_sub]; exact a_le (by decide +kernel)
    · unfold yHi xb; rw [← Int.cast_add]; exact a_le (by decide +kernel)
  have e1 : bs.x0 = bs.y0 := by decide +kernel
  have e2 : bs.hx = bs.hy := by decide +kernel
  refine ⟨h, ?_⟩
  unfold InX; rw [e1, e2]; exact h

/-- At an end of the bracket the point box determines the solution of the on-path box. -/
lemma end_value {B : BoxData (6 + 6)} (two : eqOK Q B = true) (hB : B.hy = 0) (hBx : B.hx = 0)
    (hxy : B.x0 = B.y0) (hin : inclOK B bs B.y0 B.y0 = true) (hm : (B.y0 : ℝ) / S ∈ Icc xa xb) :
    |hfun ((B.y0 : ℝ) / S) - (B.v0 (Fin.natAdd 6 (4 : Fin 6)) : ℝ) / S|
      ≤ (B.r (Fin.natAdd 6 (4 : Fin 6)) : ℝ) / S := by
  set a : ℝ := (B.y0 : ℝ) / S with ha
  have yB : InY B a := by unfold InY; rw [hB]; simp [ha]
  have xB : InX B a := by unfold InX; rw [hBx, hxy]; simp [ha]
  have s := sol_spec two xB yB
  have t : Tube bs a (sol Q B a a) := inclOK_sound hin s.1
  have e := sol_unique two_bs (InXY_bs a hm).2 (InXY_bs a hm).1 t s.2
  have h := s.1 (Fin.natAdd 6 (4 : Fin 6))
  unfold cen rad at h
  rw [← ha, sub_self, mul_zero, add_zero] at h
  unfold hfun
  rw [← e]; exact h

lemma exists_xstar : ∃ x ∈ Icc xa xb, hfun x = 0 := by
  have hS := S_pos
  have ab : xa ≤ xb := a_le (by decide +kernel)
  have cont : ContinuousOn hfun (Icc xa xb) :=
    diag_cont two_bs (by decide +kernel) InXY_bs (Fin.natAdd 6 (4 : Fin 6))
  have va := end_value two_lo (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (⟨le_rfl, ab⟩ : xa ∈ Icc xa xb)
  have vb := end_value two_hi (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (⟨ab, le_rfl⟩ : xb ∈ Icc xa xb)
  have pa : (lo.r (Fin.natAdd 6 (4 : Fin 6)) : ℝ) < lo.v0 (Fin.natAdd 6 (4 : Fin 6)) := by
    exact_mod_cast (show lo.r (Fin.natAdd 6 (4 : Fin 6)) < lo.v0 (Fin.natAdd 6 (4 : Fin 6)) by decide +kernel)
  have pb : (hi.v0 (Fin.natAdd 6 (4 : Fin 6)) : ℝ) + hi.r (Fin.natAdd 6 (4 : Fin 6)) < 0 := by
    exact_mod_cast (show hi.v0 (Fin.natAdd 6 (4 : Fin 6)) + hi.r (Fin.natAdd 6 (4 : Fin 6)) < 0 by decide +kernel)
  have sa : 0 ≤ hfun xa := by
    have := (abs_le.1 va).1
    have := div_lt_div_of_pos_right pa hS
    change -((lo.r (Fin.natAdd 6 (4 : Fin 6)) : ℝ) / S) ≤ hfun xa - (lo.v0 (Fin.natAdd 6 (4 : Fin 6)) : ℝ) / S at *
    linarith
  have sb : hfun xb ≤ 0 := by
    have := (abs_le.1 vb).2
    have := div_neg_of_neg_of_pos pb hS
    rw [add_div] at this
    change hfun xb - (hi.v0 (Fin.natAdd 6 (4 : Fin 6)) : ℝ) / S ≤ (hi.r (Fin.natAdd 6 (4 : Fin 6)) : ℝ) / S at *
    linarith
  obtain ⟨x, hx, h⟩ := intermediate_value_Icc' ab cont ⟨sb, sa⟩
  exact ⟨x, hx, h⟩

/-! ## The symmetric equilibrium and the window -/

/-- The window around the location: a location `x` with a symmetric price equilibrium on the path
whose profit is at least `estar`, and against which no deviation inside the window pays more. -/
theorem center : ∃ x ∈ Icc (269460244208 / 10 ^ 12 : ℝ) (269460246208 / 10 ^ 12),
    ∃ μ : Measure ℝ, SubgameEq x x μ μ ∧ estar ≤ profit x x μ μ ∧
      Run.Covered 75547883749144 76138981200232 x (profit x x μ μ) := by
  have hS := S_pos
  obtain ⟨x, hx, h0⟩ := exists_xstar
  have hxy := InXY_bs x hx
  have xr : x ∈ Icc (269460244208 / 10 ^ 12 : ℝ) (269460246208 / 10 ^ 12) := by
    refine ⟨le_trans ?_ hx.1, le_trans hx.2 ?_⟩
    · unfold xa lo; norm_num [S]
    · unfold xb hi; norm_num [S]
  have x03 : x ≤ 3 / 10 := le_trans xr.2 (by norm_num)
  -- `x` lies in the box `b4`
  have hx4 : InX b4 x := inx_b4 hxy.2
  have m4 : x ∈ Icc (((bs.y0 - bs.hy : Int) : ℝ) / S) (((bs.y0 + bs.hy : Int) : ℝ) / S) := by
    have := (InY_iff _ _).1 hxy.1
    unfold yLo yHi at this
    push_cast
    exact this
  have x4 : a4 < x := lt_of_lt_of_le (by
    unfold a4; exact div_lt_div_of_pos_right (by exact_mod_cast
      (show j4.y0 < bs.y0 - bs.hy by decide +kernel)) hS) m4.1
  have x5 : x ≤ a5 := le_trans m4.2 (a_le (by decide +kernel))
  have y4 : InY b4 x := (InY_iff _ _).2 (by rw [lo4, up4]; exact ⟨x4.le, x5⟩)
  have s := sol_spec two_bs hxy.2 hxy.1
  have t4 : Tube b4 x (sol Q bs x x) :=
    inclOK_range (A := bs) (B := b4) (ya := bs.y0) (y1 := bs.y0 - bs.hy) (y2 := bs.y0 + bs.hy)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) m4 s.1
  have e4 : sol Q bs x x = sol Q b4 x x := sol_unique two_b4 hx4 y4 t4 s.2
  have hz : g4 x x = 0 := by
    have : hfun x = g4 x x := congrFun e4 _
    rw [← this]; exact h0
  -- the price equilibrium on the path
  have h4 := two_sound (P := P) (B := b4) (by decide +kernel) one_b4 two_b4 hx4 y4
  have hs := two_sound (P := P) (B := bs) (by decide +kernel) one_bs two_bs hxy.2 hxy.1
  have ew : sol P (half b4) x x = sol P (half (n := 6) bs) x x := by rw [← h4.1, ← hs.1, e4]
  set w := sol P (half (n := 6) bs) x x with hw
  have sw := sol_spec one_bs (x := x) (y := x) hxy.2 hxy.1
  rw [← hw] at sw
  have symw : (fun i => w (Cert.T1c.sig i)) = w := by
    have t : Tube (half (n := 6) bs) x (fun i => w (Cert.T1c.sig i)) := by
      intro i
      have sym : ∀ i, (half (n := 6) bs).v0 (Cert.T1c.sig i) = (half (n := 6) bs).v0 i
          ∧ (half (n := 6) bs).r (Cert.T1c.sig i) = (half (n := 6) bs).r i ∧ (half (n := 6) bs).sl i = 0
          ∧ (half (n := 6) bs).sl (Cert.T1c.sig i) = 0 := by decide +kernel
      have := sw.1 (Cert.T1c.sig i)
      unfold cen rad at this ⊢
      rw [(sym i).1, (sym i).2.1, (sym i).2.2.2] at this
      rw [(sym i).2.2.1]
      exact this
    exact sol_unique one_bs hxy.2 hxy.1 t (Cert.T1c.F_sig w x sw.2)
  have y4' : InY b4 x := y4
  have s4 := sol_spec one_b4 (x := x) (y := x) hx4 y4'
  have c := conds_of_tube cond_b4 iii_b4 hx4 y4' s4.1
  have sd := Cert.T1c.sides _ x x (fun i => congrFun s4.2 i) c.1 c.2
  rw [ew] at sd
  have w01 : w 0 = w 1 := (congrFun symw 1)
  have w32 : w 3 = w 2 := (congrFun symw 2)
  have sd1 := sd.1
  rw [w01, w32] at sd1
  obtain ⟨μ, hμ, hv⟩ := Cert.T1c.lemma_D_sym sd1
  have hxx : x + x ≤ 1 := by linarith
  obtain ⟨q1, q2⟩ := Run.subgame_of_priceEq hxx hμ
  have prof : profit x x μ μ = w 4 := q2.trans hv
  refine ⟨x, xr, μ, q1, ?_, ?_⟩
  · rw [prof]
    have := (abs_le.1 (sw.1 4)).1
    have c0 : (half (n := 6) bs).sl 4 = 0 := by decide +kernel
    unfold cen rad at this
    rw [c0] at this
    simp only [Int.cast_zero, zero_div, zero_mul, add_zero] at this
    have k : estar ≤ (((half (n := 6) bs).v0 4 - (half (n := 6) bs).r 4 : Int) : ℝ) / S := by
      have e : (half (n := 6) bs).v0 4 - (half (n := 6) bs).r 4 = (half (n := 6) bs).v0 4 - (half (n := 6) bs).r 4 := rfl
      unfold estar
      rw [div_le_div_iff₀ (by norm_num) hS]
      have : (493067 : Int) * S ≤ ((half (n := 6) bs).v0 4 - (half (n := 6) bs).r 4) * 1000000 := by decide +kernel
      exact_mod_cast this
    push_cast at k
    rw [sub_div] at k
    linarith
  · intro y hy1 hy2
    have hy : y ∈ Icc a0 a8 := ⟨hy1, hy2⟩
    have hyx : y + x ≤ 1 := by
      have : a8 ≤ 3 / 10 := by unfold a8; norm_num [S]
      linarith [hy.2]
    obtain ⟨α, β, p1, p2⟩ := cov hxy.2 y hy hyx
    refine ⟨α, β, p1, ?_⟩
    rw [p2, prof]
    have c45 : a4 ≤ a5 := a_le (by decide +kernel)
    have ev : F0 x x = f4 x x ∧ G0 x x = g4 x x := by
      have n1 : ¬ x ≤ a1 := not_le.2 (lt_of_le_of_lt (a_le (by decide +kernel)) x4)
      have n2 : ¬ x ≤ a2 := not_le.2 (lt_of_le_of_lt (a_le (by decide +kernel)) x4)
      have n3 : ¬ x ≤ a3 := not_le.2 (lt_of_le_of_lt (a_le (by decide +kernel)) x4)
      have n4 : ¬ x ≤ a4 := not_le.2 x4
      constructor
      · unfold F0 F1 F2 F3 F4
        simp only [if_neg n1, if_neg n2, if_neg n3, if_neg n4, if_pos x5]
      · unfold G0 G1 G2 G3 G4
        simp only [if_neg n1, if_neg n2, if_neg n3, if_neg n4, if_pos x5]
    have xin : x ∈ Icc a0 a8 :=
      ⟨le_trans (a_le (by decide +kernel)) x4.le, le_trans x5 (a_le (by decide +kernel))⟩
    have mx := (glued0 hxy.2).le_stationary xin (ev.2.trans hz) hy
    rw [ev.1] at mx
    have e : f4 x x = w 4 := congrFun ew 4
    rwa [e] at mx

end Win

#print axioms Win.center
