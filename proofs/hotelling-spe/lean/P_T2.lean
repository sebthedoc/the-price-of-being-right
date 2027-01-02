import Link
open MeasureTheory Set

namespace Cert.T2
open IA Hotelling Cert MeasureTheory Set
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

def progs (N : Nat) : Progs 3 where
  eq := [.rat 1 1,
    .sub 5 3,
    .sub 6 4,
    .mul 0 0,
    .rat 2 1,
    .inv 9,
    .mul 8 10,
    .add 11 7,
    .mul 9 4,
    .inv 13,
    .mul 5 14,
    .sub 1 11,
    .mul 15 16,
    .exp 17,
    .inv 4,
    .mul 2 19,
    .add 1 7,
    .int 15 16 21,
    .mul 20 22,
    .sub 18 23,
    .rat 0 1,
    .sub 25 17,
    .exp 26,
    .mul 27 25,
    .mul 11 19,
    .sub 25 15,
    .sub 21 7,
    .int 30 16 31,
    .mul 29 32,
    .add 28 33,
    .sub 24 5,
    .mul 13 35,
    .mul 9 2,
    .inv 12,
    .mul 5 38,
    .inv 21,
    .mul 5 40,
    .sub 39 41,
    .mul 37 42,
    .add 36 43,
    .sub 21 12,
    .mul 9 11,
    .inv 11,
    .mul 5 47,
    .inv 1,
    .mul 5 49,
    .sub 48 50,
    .mul 46 51,
    .mul 13 34,
    .sub 52 53,
    .sub 45 54,
    .mul 21 21,
    .mul 24 56,
    .sub 57 37,
    .add 12 55,
    .add 5 3,
    .sub 60 4,
    .add 59 61,
    .mul 62 10,
    .sub 0 63,
    .sub 0 1,
    .mul 24 65,
    .add 44 66,
    .mul 67 10,
    .add 4 68,
    .mul 12 69,
    .sub 70 2]
  eqOut := ![58, 64, 71]
  cond := [.rat 1 1,
    .sub 5 3,
    .sub 6 4,
    .mul 0 0,
    .rat 2 1,
    .inv 9,
    .mul 8 10,
    .add 11 7,
    .mul 9 4,
    .inv 13,
    .mul 5 14,
    .sub 1 11,
    .mul 15 16,
    .exp 17,
    .inv 4,
    .mul 2 19,
    .add 1 7,
    .int 15 16 21,
    .mul 20 22,
    .sub 18 23,
    .rat 0 1,
    .sub 25 17,
    .exp 26,
    .mul 27 25,
    .mul 11 19,
    .sub 25 15,
    .sub 21 7,
    .int 30 16 31,
    .mul 29 32,
    .add 28 33,
    .sub 24 5,
    .mul 13 35,
    .mul 9 2,
    .inv 12,
    .mul 5 38,
    .inv 21,
    .mul 5 40,
    .sub 39 41,
    .mul 37 42,
    .add 36 43,
    .sub 21 12,
    .mul 9 11,
    .inv 11,
    .mul 5 47,
    .inv 1,
    .mul 5 49,
    .sub 48 50,
    .mul 46 51,
    .mul 13 34,
    .sub 52 53,
    .sub 45 54,
    .mul 3 24,
    .add 4 56,
    .mul 7 24,
    .add 57 58,
    .sub 0 7,
    .sub 5 24,
    .mul 60 61,
    .mul 62 10,
    .sub 59 63,
    .rat 493067 1000000,
    .sub 65 11,
    .sub 0 1,
    .mul 9 7,
    .add 11 68,
    .sub 69 0,
    .rat 3 1,
    .sub 71 0,
    .sub 71 21,
    .sub 5 34,
    .mul 1 1,
    .mul 34 75,
    .sub 8 76,
    .sub 11 0,
    .add 78 68,
    .add 79 44,
    .mul 24 67,
    .add 80 81,
    .mul 82 10,
    .add 57 83,
    .mul 60 84,
    .sub 2 85,
    .sub 1 7,
    .mul 3 2,
    .mul 12 12,
    .mul 4 89,
    .inv 90,
    .mul 88 91,
    .mul 87 92,
    .sub 64 93]
  condOut := [3, 4, 7, 66, 0, 2, 16, 67, 70, 72, 73, 74, 77, 86, 64, 94]
  iii := [.rat 1 1,
    .sub 6 3,
    .sub 7 4,
    .mul 0 0,
    .rat 2 1,
    .inv 10,
    .mul 9 11,
    .add 12 8,
    .mul 10 4,
    .inv 14,
    .mul 6 15,
    .sub 1 12,
    .mul 16 17,
    .exp 18,
    .inv 4,
    .mul 2 20,
    .add 1 8,
    .int 16 17 22,
    .mul 21 23,
    .sub 19 24,
    .rat 0 1,
    .sub 26 18,
    .exp 27,
    .mul 28 26,
    .mul 12 20,
    .sub 26 16,
    .sub 22 8,
    .int 31 17 32,
    .mul 30 33,
    .add 29 34,
    .sub 25 6,
    .mul 14 36,
    .mul 10 2,
    .inv 13,
    .mul 6 39,
    .inv 22,
    .mul 6 41,
    .sub 40 42,
    .mul 38 43,
    .add 37 44,
    .sub 22 13,
    .mul 10 12,
    .inv 12,
    .mul 6 48,
    .inv 1,
    .mul 6 50,
    .sub 49 51,
    .mul 47 52,
    .mul 14 35,
    .sub 53 54,
    .sub 46 55,
    .mul 5 17,
    .add 13 57,
    .mul 16 57,
    .sub 26 59,
    .exp 60,
    .mul 61 26,
    .sub 58 8,
    .int 31 57 63,
    .mul 30 64,
    .add 62 65,
    .inv 63,
    .mul 6 67,
    .add 3 4,
    .add 58 8,
    .mul 70 16,
    .sub 6 71,
    .mul 69 72,
    .mul 66 73,
    .mul 12 68,
    .mul 69 20,
    .mul 10 8,
    .mul 77 3,
    .mul 78 20,
    .mul 79 68,
    .add 76 80,
    .mul 75 81,
    .add 74 82,
    .add 83 58,
    .sub 8 22,
    .mul 85 11,
    .add 84 86,
    .sub 87 3,
    .inv 32,
    .mul 12 89,
    .sub 88 90,
    .mul 4 35,
    .sub 91 92]
  iiiOut := [93]
  subs := N

lemma eq0 (v : Fin 3 → ℝ) (y x : ℝ) :
    evalAt (progs 0).eq ((progs 0).eqOut 0) v y x
      = (T2sJ x (1 - y - x) (v 0) (v 1) (v 2)) * (((v 1) + (1 - y - x)) * ((v 1) + (1 - y - x))) - 2 * (v 2) := by
  refine Eq.trans (b :=
    let t5 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t6 : ℝ := t5 - y
    let t7 : ℝ := t6 - x
    let t8 : ℝ := (v 0) * (v 0)
    let t9 : ℝ := ((2 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t10 : ℝ := (t9)⁻¹
    let t11 : ℝ := (t8) * (t10)
    let t13 : ℝ := (t9) * (x)
    let t14 : ℝ := (t13)⁻¹
    let t15 : ℝ := (t5) * (t14)
    let t16 : ℝ := v 1 - t11
    let t17 : ℝ := (t15) * (t16)
    let t18 : ℝ := Real.exp (t17)
    let t19 : ℝ := (x)⁻¹
    let t20 : ℝ := (v 2) * (t19)
    let t21 : ℝ := v 1 + t7
    let t22 : ℝ := J 0 2 (t15) (t16) (t21)
    let t23 : ℝ := (t20) * (t22)
    let t24 : ℝ := t18 - t23
    let t37 : ℝ := (t9) * (v 2)
    let t56 : ℝ := (t21) * (t21)
    let t57 : ℝ := (t24) * (t56)
    let t58 : ℝ := t57 - t37
    t58) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma eq1 (v : Fin 3 → ℝ) (y x : ℝ) :
    evalAt (progs 0).eq ((progs 0).eqOut 1) v y x
      = (v 0) - ((v 0) * (v 0) / 2 + (1 - y - x) + (T2intS2 x (1 - y - x) (v 0) (v 1)) + (1 + y - x)) / 2 := by
  refine Eq.trans (b :=
    let t5 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t6 : ℝ := t5 - y
    let t7 : ℝ := t6 - x
    let t8 : ℝ := (v 0) * (v 0)
    let t9 : ℝ := ((2 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t10 : ℝ := (t9)⁻¹
    let t11 : ℝ := (t8) * (t10)
    let t12 : ℝ := t11 + t7
    let t13 : ℝ := (t9) * (x)
    let t14 : ℝ := (t13)⁻¹
    let t15 : ℝ := (t5) * (t14)
    let t16 : ℝ := v 1 - t11
    let t17 : ℝ := (t15) * (t16)
    let t19 : ℝ := (x)⁻¹
    let t21 : ℝ := v 1 + t7
    let t25 : ℝ := ((0 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t26 : ℝ := t25 - t17
    let t27 : ℝ := Real.exp (t26)
    let t28 : ℝ := (t27) * (t25)
    let t29 : ℝ := (t11) * (t19)
    let t30 : ℝ := t25 - t15
    let t31 : ℝ := t21 - t7
    let t32 : ℝ := J 0 2 (t30) (t16) (t31)
    let t33 : ℝ := (t29) * (t32)
    let t34 : ℝ := t28 + t33
    let t45 : ℝ := t21 - t12
    let t46 : ℝ := (t9) * (t11)
    let t47 : ℝ := (t11)⁻¹
    let t48 : ℝ := (t5) * (t47)
    let t49 : ℝ := (v 1)⁻¹
    let t50 : ℝ := (t5) * (t49)
    let t51 : ℝ := t48 - t50
    let t52 : ℝ := (t46) * (t51)
    let t53 : ℝ := (t13) * (t34)
    let t54 : ℝ := t52 - t53
    let t55 : ℝ := t45 - t54
    let t59 : ℝ := t12 + t55
    let t60 : ℝ := t5 + y
    let t61 : ℝ := t60 - x
    let t62 : ℝ := t59 + t61
    let t63 : ℝ := (t62) * (t10)
    let t64 : ℝ := v 0 - t63
    t64) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma eq2 (v : Fin 3 → ℝ) (y x : ℝ) :
    evalAt (progs 0).eq ((progs 0).eqOut 2) v y x
      = ((v 0) * (v 0) / 2 + (1 - y - x)) * (x + ((T2intS1 x (1 - y - x) (v 0) (v 1) (v 2)) + (T2sJ x (1 - y - x) (v 0) (v 1) (v 2)) * ((v 0) - (v 1))) / 2) - (v 2) := by
  refine Eq.trans (b :=
    let t5 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t6 : ℝ := t5 - y
    let t7 : ℝ := t6 - x
    let t8 : ℝ := (v 0) * (v 0)
    let t9 : ℝ := ((2 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t10 : ℝ := (t9)⁻¹
    let t11 : ℝ := (t8) * (t10)
    let t12 : ℝ := t11 + t7
    let t13 : ℝ := (t9) * (x)
    let t14 : ℝ := (t13)⁻¹
    let t15 : ℝ := (t5) * (t14)
    let t16 : ℝ := v 1 - t11
    let t17 : ℝ := (t15) * (t16)
    let t18 : ℝ := Real.exp (t17)
    let t19 : ℝ := (x)⁻¹
    let t20 : ℝ := (v 2) * (t19)
    let t21 : ℝ := v 1 + t7
    let t22 : ℝ := J 0 2 (t15) (t16) (t21)
    let t23 : ℝ := (t20) * (t22)
    let t24 : ℝ := t18 - t23
    let t35 : ℝ := t24 - t5
    let t36 : ℝ := (t13) * (t35)
    let t37 : ℝ := (t9) * (v 2)
    let t38 : ℝ := (t12)⁻¹
    let t39 : ℝ := (t5) * (t38)
    let t40 : ℝ := (t21)⁻¹
    let t41 : ℝ := (t5) * (t40)
    let t42 : ℝ := t39 - t41
    let t43 : ℝ := (t37) * (t42)
    let t44 : ℝ := t36 + t43
    let t65 : ℝ := v 0 - v 1
    let t66 : ℝ := (t24) * (t65)
    let t67 : ℝ := t44 + t66
    let t68 : ℝ := (t67) * (t10)
    let t69 : ℝ := x + t68
    let t70 : ℝ := (t12) * (t69)
    let t71 : ℝ := t70 - v 2
    t71) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c0 (v : Fin 3 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 3 v y x
      = y := by
  refine Eq.trans (b :=
    y) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c1 (v : Fin 3 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 4 v y x
      = x := by
  refine Eq.trans (b :=
    x) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c2 (v : Fin 3 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 7 v y x
      = (1 - y - x) := by
  refine Eq.trans (b :=
    let t5 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t6 : ℝ := t5 - y
    let t7 : ℝ := t6 - x
    t7) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c3 (v : Fin 3 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 66 v y x
      = estar - ((v 0) * (v 0) / 2) := by
  refine Eq.trans (b :=
    let t8 : ℝ := (v 0) * (v 0)
    let t9 : ℝ := ((2 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t10 : ℝ := (t9)⁻¹
    let t11 : ℝ := (t8) * (t10)
    let t65 : ℝ := ((493067 : Int) : ℝ) / ((1000000 : Int) : ℝ)
    let t66 : ℝ := t65 - t11
    t66) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c4 (v : Fin 3 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 0 v y x
      = (v 0) := by
  refine Eq.trans (b :=
    v 0) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c5 (v : Fin 3 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 2 v y x
      = (v 2) := by
  refine Eq.trans (b :=
    v 2) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c6 (v : Fin 3 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 16 v y x
      = (v 1) - ((v 0) * (v 0) / 2) := by
  refine Eq.trans (b :=
    let t8 : ℝ := (v 0) * (v 0)
    let t9 : ℝ := ((2 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t10 : ℝ := (t9)⁻¹
    let t11 : ℝ := (t8) * (t10)
    let t16 : ℝ := v 1 - t11
    t16) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c7 (v : Fin 3 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 67 v y x
      = (v 0) - (v 1) := by
  refine Eq.trans (b :=
    let t67 : ℝ := v 0 - v 1
    t67) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c8 (v : Fin 3 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 70 v y x
      = ((v 0) * (v 0) / 2) + 2 * (1 - y - x) - (v 0) := by
  refine Eq.trans (b :=
    let t5 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t6 : ℝ := t5 - y
    let t7 : ℝ := t6 - x
    let t8 : ℝ := (v 0) * (v 0)
    let t9 : ℝ := ((2 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t10 : ℝ := (t9)⁻¹
    let t11 : ℝ := (t8) * (t10)
    let t68 : ℝ := (t9) * (t7)
    let t69 : ℝ := t11 + t68
    let t70 : ℝ := t69 - v 0
    t70) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c9 (v : Fin 3 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 72 v y x
      = 3 - (v 0) := by
  refine Eq.trans (b :=
    let t71 : ℝ := ((3 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t72 : ℝ := t71 - v 0
    t72) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c10 (v : Fin 3 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 73 v y x
      = 3 - ((v 1) + (1 - y - x)) := by
  refine Eq.trans (b :=
    let t5 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t6 : ℝ := t5 - y
    let t7 : ℝ := t6 - x
    let t21 : ℝ := v 1 + t7
    let t71 : ℝ := ((3 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t73 : ℝ := t71 - t21
    t73) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c11 (v : Fin 3 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 74 v y x
      = 1 - (T2Fb x (1 - y - x) (v 0) (v 1)) := by
  refine Eq.trans (b :=
    let t5 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t6 : ℝ := t5 - y
    let t7 : ℝ := t6 - x
    let t8 : ℝ := (v 0) * (v 0)
    let t9 : ℝ := ((2 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t10 : ℝ := (t9)⁻¹
    let t11 : ℝ := (t8) * (t10)
    let t13 : ℝ := (t9) * (x)
    let t14 : ℝ := (t13)⁻¹
    let t15 : ℝ := (t5) * (t14)
    let t16 : ℝ := v 1 - t11
    let t17 : ℝ := (t15) * (t16)
    let t19 : ℝ := (x)⁻¹
    let t21 : ℝ := v 1 + t7
    let t25 : ℝ := ((0 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t26 : ℝ := t25 - t17
    let t27 : ℝ := Real.exp (t26)
    let t28 : ℝ := (t27) * (t25)
    let t29 : ℝ := (t11) * (t19)
    let t30 : ℝ := t25 - t15
    let t31 : ℝ := t21 - t7
    let t32 : ℝ := J 0 2 (t30) (t16) (t31)
    let t33 : ℝ := (t29) * (t32)
    let t34 : ℝ := t28 + t33
    let t74 : ℝ := t5 - t34
    t74) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c12 (v : Fin 3 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 77 v y x
      = (v 0) * (v 0) - (T2Fb x (1 - y - x) (v 0) (v 1)) * ((v 1) * (v 1)) := by
  refine Eq.trans (b :=
    let t5 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t6 : ℝ := t5 - y
    let t7 : ℝ := t6 - x
    let t8 : ℝ := (v 0) * (v 0)
    let t9 : ℝ := ((2 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t10 : ℝ := (t9)⁻¹
    let t11 : ℝ := (t8) * (t10)
    let t13 : ℝ := (t9) * (x)
    let t14 : ℝ := (t13)⁻¹
    let t15 : ℝ := (t5) * (t14)
    let t16 : ℝ := v 1 - t11
    let t17 : ℝ := (t15) * (t16)
    let t19 : ℝ := (x)⁻¹
    let t21 : ℝ := v 1 + t7
    let t25 : ℝ := ((0 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t26 : ℝ := t25 - t17
    let t27 : ℝ := Real.exp (t26)
    let t28 : ℝ := (t27) * (t25)
    let t29 : ℝ := (t11) * (t19)
    let t30 : ℝ := t25 - t15
    let t31 : ℝ := t21 - t7
    let t32 : ℝ := J 0 2 (t30) (t16) (t31)
    let t33 : ℝ := (t29) * (t32)
    let t34 : ℝ := t28 + t33
    let t75 : ℝ := (v 1) * (v 1)
    let t76 : ℝ := (t34) * (t75)
    let t77 : ℝ := t8 - t76
    t77) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c13 (v : Fin 3 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 86 v y x
      = (v 2) - ((v 0) - (1 - y - x)) * (x + y * (T2sJ x (1 - y - x) (v 0) (v 1) (v 2)) + ((((v 0) * (v 0) / 2) - (v 0) + 2 * (1 - y - x)) + (T2intS1 x (1 - y - x) (v 0) (v 1) (v 2)) + (T2sJ x (1 - y - x) (v 0) (v 1) (v 2)) * ((v 0) - (v 1))) / 2) := by
  refine Eq.trans (b :=
    let t5 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t6 : ℝ := t5 - y
    let t7 : ℝ := t6 - x
    let t8 : ℝ := (v 0) * (v 0)
    let t9 : ℝ := ((2 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t10 : ℝ := (t9)⁻¹
    let t11 : ℝ := (t8) * (t10)
    let t12 : ℝ := t11 + t7
    let t13 : ℝ := (t9) * (x)
    let t14 : ℝ := (t13)⁻¹
    let t15 : ℝ := (t5) * (t14)
    let t16 : ℝ := v 1 - t11
    let t17 : ℝ := (t15) * (t16)
    let t18 : ℝ := Real.exp (t17)
    let t19 : ℝ := (x)⁻¹
    let t20 : ℝ := (v 2) * (t19)
    let t21 : ℝ := v 1 + t7
    let t22 : ℝ := J 0 2 (t15) (t16) (t21)
    let t23 : ℝ := (t20) * (t22)
    let t24 : ℝ := t18 - t23
    let t35 : ℝ := t24 - t5
    let t36 : ℝ := (t13) * (t35)
    let t37 : ℝ := (t9) * (v 2)
    let t38 : ℝ := (t12)⁻¹
    let t39 : ℝ := (t5) * (t38)
    let t40 : ℝ := (t21)⁻¹
    let t41 : ℝ := (t5) * (t40)
    let t42 : ℝ := t39 - t41
    let t43 : ℝ := (t37) * (t42)
    let t44 : ℝ := t36 + t43
    let t56 : ℝ := (y) * (t24)
    let t57 : ℝ := x + t56
    let t60 : ℝ := v 0 - t7
    let t67 : ℝ := v 0 - v 1
    let t68 : ℝ := (t9) * (t7)
    let t78 : ℝ := t11 - v 0
    let t79 : ℝ := t78 + t68
    let t80 : ℝ := t79 + t44
    let t81 : ℝ := (t24) * (t67)
    let t82 : ℝ := t80 + t81
    let t83 : ℝ := (t82) * (t10)
    let t84 : ℝ := t57 + t83
    let t85 : ℝ := (t60) * (t84)
    let t86 : ℝ := v 2 - t85
    t86) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c14 (v : Fin 3 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 64 v y x
      = (x + y * (T2sJ x (1 - y - x) (v 0) (v 1) (v 2)) + (1 - y - x) * (T2sJ x (1 - y - x) (v 0) (v 1) (v 2)) - ((v 0) - (1 - y - x)) * (1 - (T2sJ x (1 - y - x) (v 0) (v 1) (v 2))) / 2) := by
  refine Eq.trans (b :=
    let t5 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t6 : ℝ := t5 - y
    let t7 : ℝ := t6 - x
    let t8 : ℝ := (v 0) * (v 0)
    let t9 : ℝ := ((2 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t10 : ℝ := (t9)⁻¹
    let t11 : ℝ := (t8) * (t10)
    let t13 : ℝ := (t9) * (x)
    let t14 : ℝ := (t13)⁻¹
    let t15 : ℝ := (t5) * (t14)
    let t16 : ℝ := v 1 - t11
    let t17 : ℝ := (t15) * (t16)
    let t18 : ℝ := Real.exp (t17)
    let t19 : ℝ := (x)⁻¹
    let t20 : ℝ := (v 2) * (t19)
    let t21 : ℝ := v 1 + t7
    let t22 : ℝ := J 0 2 (t15) (t16) (t21)
    let t23 : ℝ := (t20) * (t22)
    let t24 : ℝ := t18 - t23
    let t56 : ℝ := (y) * (t24)
    let t57 : ℝ := x + t56
    let t58 : ℝ := (t7) * (t24)
    let t59 : ℝ := t57 + t58
    let t60 : ℝ := v 0 - t7
    let t61 : ℝ := t5 - t24
    let t62 : ℝ := (t60) * (t61)
    let t63 : ℝ := (t62) * (t10)
    let t64 : ℝ := t59 - t63
    t64) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c15 (v : Fin 3 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 94 v y x
      = (x + y * (T2sJ x (1 - y - x) (v 0) (v 1) (v 2)) + (1 - y - x) * (T2sJ x (1 - y - x) (v 0) (v 1) (v 2)) - ((v 0) - (1 - y - x)) * (1 - (T2sJ x (1 - y - x) (v 0) (v 1) (v 2))) / 2) - ((v 1) - (1 - y - x)) * (y * (v 2) / (x * ((((v 0) * (v 0) / 2) + (1 - y - x)) * (((v 0) * (v 0) / 2) + (1 - y - x))))) := by
  refine Eq.trans (b :=
    let t5 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t6 : ℝ := t5 - y
    let t7 : ℝ := t6 - x
    let t8 : ℝ := (v 0) * (v 0)
    let t9 : ℝ := ((2 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t10 : ℝ := (t9)⁻¹
    let t11 : ℝ := (t8) * (t10)
    let t12 : ℝ := t11 + t7
    let t13 : ℝ := (t9) * (x)
    let t14 : ℝ := (t13)⁻¹
    let t15 : ℝ := (t5) * (t14)
    let t16 : ℝ := v 1 - t11
    let t17 : ℝ := (t15) * (t16)
    let t18 : ℝ := Real.exp (t17)
    let t19 : ℝ := (x)⁻¹
    let t20 : ℝ := (v 2) * (t19)
    let t21 : ℝ := v 1 + t7
    let t22 : ℝ := J 0 2 (t15) (t16) (t21)
    let t23 : ℝ := (t20) * (t22)
    let t24 : ℝ := t18 - t23
    let t56 : ℝ := (y) * (t24)
    let t57 : ℝ := x + t56
    let t58 : ℝ := (t7) * (t24)
    let t59 : ℝ := t57 + t58
    let t60 : ℝ := v 0 - t7
    let t61 : ℝ := t5 - t24
    let t62 : ℝ := (t60) * (t61)
    let t63 : ℝ := (t62) * (t10)
    let t64 : ℝ := t59 - t63
    let t87 : ℝ := v 1 - t7
    let t88 : ℝ := (y) * (v 2)
    let t89 : ℝ := (t12) * (t12)
    let t90 : ℝ := (x) * (t89)
    let t91 : ℝ := (t90)⁻¹
    let t92 : ℝ := (t88) * (t91)
    let t93 : ℝ := (t87) * (t92)
    let t94 : ℝ := t64 - t93
    t94) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma iii0 (v : Fin 3 → ℝ) (y x u : ℝ) :
    (rrun (progs 0).iii (List.ofFn (Fin.snoc (snoc2 v y x) u))).getD 93 0
      = phiJ y x (1 - y - x) ((v 0) * (v 0) / 2) ((v 1) + (1 - y - x)) (T2Fb x (1 - y - x) (v 0) (v 1)) ((((v 0) * (v 0) / 2) + (1 - y - x)) + (u * ((v 1) - ((v 0) * (v 0) / 2)))) (fJ x (1 - y - x) ((v 0) * (v 0) / 2) 0 (u * ((v 1) - ((v 0) * (v 0) / 2))) ((((v 0) * (v 0) / 2) + (1 - y - x)) + (u * ((v 1) - ((v 0) * (v 0) / 2))))) := by
  refine Eq.trans (b :=
    let t6 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t7 : ℝ := t6 - y
    let t8 : ℝ := t7 - x
    let t9 : ℝ := (v 0) * (v 0)
    let t10 : ℝ := ((2 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t11 : ℝ := (t10)⁻¹
    let t12 : ℝ := (t9) * (t11)
    let t13 : ℝ := t12 + t8
    let t14 : ℝ := (t10) * (x)
    let t15 : ℝ := (t14)⁻¹
    let t16 : ℝ := (t6) * (t15)
    let t17 : ℝ := v 1 - t12
    let t18 : ℝ := (t16) * (t17)
    let t20 : ℝ := (x)⁻¹
    let t22 : ℝ := v 1 + t8
    let t26 : ℝ := ((0 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t27 : ℝ := t26 - t18
    let t28 : ℝ := Real.exp (t27)
    let t29 : ℝ := (t28) * (t26)
    let t30 : ℝ := (t12) * (t20)
    let t31 : ℝ := t26 - t16
    let t32 : ℝ := t22 - t8
    let t33 : ℝ := J 0 2 (t31) (t17) (t32)
    let t34 : ℝ := (t30) * (t33)
    let t35 : ℝ := t29 + t34
    let t57 : ℝ := (u) * (t17)
    let t58 : ℝ := t13 + t57
    let t59 : ℝ := (t16) * (t57)
    let t60 : ℝ := t26 - t59
    let t61 : ℝ := Real.exp (t60)
    let t62 : ℝ := (t61) * (t26)
    let t63 : ℝ := t58 - t8
    let t64 : ℝ := J 0 2 (t31) (t57) (t63)
    let t65 : ℝ := (t30) * (t64)
    let t66 : ℝ := t62 + t65
    let t67 : ℝ := (t63)⁻¹
    let t68 : ℝ := (t6) * (t67)
    let t69 : ℝ := y + x
    let t70 : ℝ := t58 + t8
    let t71 : ℝ := (t70) * (t16)
    let t72 : ℝ := t6 - t71
    let t73 : ℝ := (t69) * (t72)
    let t74 : ℝ := (t66) * (t73)
    let t75 : ℝ := (t12) * (t68)
    let t76 : ℝ := (t69) * (t20)
    let t77 : ℝ := (t10) * (t8)
    let t78 : ℝ := (t77) * (y)
    let t79 : ℝ := (t78) * (t20)
    let t80 : ℝ := (t79) * (t68)
    let t81 : ℝ := t76 + t80
    let t82 : ℝ := (t75) * (t81)
    let t83 : ℝ := t74 + t82
    let t84 : ℝ := t83 + t58
    let t85 : ℝ := t8 - t22
    let t86 : ℝ := (t85) * (t11)
    let t87 : ℝ := t84 + t86
    let t88 : ℝ := t87 - y
    let t89 : ℝ := (t32)⁻¹
    let t90 : ℝ := (t12) * (t89)
    let t91 : ℝ := t88 - t90
    let t92 : ℝ := (x) * (t35)
    let t93 : ℝ := t91 - t92
    t93) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

-- stop the elaborator from evaluating the programs while it matches statements
attribute [local irreducible] IA.evalAt IA.rrun IA.J

/-- One box of type T2: `checkBox` implies that for every deviator position `y` and rival position
`x` in the box there is a price equilibrium in which the deviator earns at most `estar`. -/
theorem box (N : Nat) (B : BoxData 3) (hbox : checkBox (progs N) B = true) (y x : ℝ)
    (hy : |y - (B.y0 : ℝ) / S| ≤ (B.hy : ℝ) / S) (hx : |x - (B.x0 : ℝ) / S| ≤ (B.hx : ℝ) / S) :
    Good y x := by
  obtain ⟨v, heq, hcond, hiii⟩ := checkBox_sound (progs N) B hbox y x hy hx
  have e0 := (eq0 v y x).symm.trans (heq 0)
  have e1 := (eq1 v y x).symm.trans (heq 1)
  have e2 := (eq2 v y x).symm.trans (heq 2)
  have p0 := lt_of_lt_of_eq (hcond 3 (by simp [progs])) (c0 v y x)
  have p1 := lt_of_lt_of_eq (hcond 4 (by simp [progs])) (c1 v y x)
  have p2 := lt_of_lt_of_eq (hcond 7 (by simp [progs])) (c2 v y x)
  have p3 := lt_of_lt_of_eq (hcond 66 (by simp [progs])) (c3 v y x)
  have p4 := lt_of_lt_of_eq (hcond 0 (by simp [progs])) (c4 v y x)
  have p5 := lt_of_lt_of_eq (hcond 2 (by simp [progs])) (c5 v y x)
  have p6 := lt_of_lt_of_eq (hcond 16 (by simp [progs])) (c6 v y x)
  have p7 := lt_of_lt_of_eq (hcond 67 (by simp [progs])) (c7 v y x)
  have p8 := lt_of_lt_of_eq (hcond 70 (by simp [progs])) (c8 v y x)
  have p9 := lt_of_lt_of_eq (hcond 72 (by simp [progs])) (c9 v y x)
  have p10 := lt_of_lt_of_eq (hcond 73 (by simp [progs])) (c10 v y x)
  have p11 := lt_of_lt_of_eq (hcond 74 (by simp [progs])) (c11 v y x)
  have p12 := lt_of_lt_of_eq (hcond 77 (by simp [progs])) (c12 v y x)
  have p13 := lt_of_lt_of_eq (hcond 86 (by simp [progs])) (c13 v y x)
  have p14 := lt_of_lt_of_eq (hcond 64 (by simp [progs])) (c14 v y x)
  have p15 := lt_of_lt_of_eq (hcond 94 (by simp [progs])) (c15 v y x)
  have III1 := fun u (hu : u ∈ Icc (0:ℝ) 1) =>
    lt_of_lt_of_eq (hiii u hu 93 (by simp [progs])) (iii0 v y x u)
  have f : Facts2 x y (1 - y - x) (v 0) (v 1) (v 2) :=
    { hy := p0, hx := p1, hz := p2, hb1 := p4, hE2 := p5, hac := p6, hcb := p7, hg := p8, hb3 := p9, hc3 := p10, delta2 := p11, densU := p12, cond_h := p13, R := p14, II := p15, hs := by ring, III := III1, eq_s := e0, eq_b1 := e1, eq_K2 := e2 }
  exact good_of_t2 f p3

end Cert.T2
#print axioms Cert.T2.box
