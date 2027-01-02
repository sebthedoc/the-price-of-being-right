import Link
open MeasureTheory Set

namespace Cert.T1a
open IA Hotelling Cert MeasureTheory Set
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

def progs (N : Nat) : Progs 4 where
  eq := [.rat 1 1,
    .sub 6 4,
    .sub 7 5,
    .rat 2 1,
    .mul 9 8,
    .add 0 10,
    .add 1 10,
    .add 0 8,
    .add 1 8,
    .mul 9 4,
    .inv 15,
    .mul 6 16,
    .mul 9 5,
    .inv 18,
    .mul 6 19,
    .sub 13 1,
    .mul 17 21,
    .exp 22,
    .inv 4,
    .mul 2 24,
    .add 13 8,
    .int 17 21 26,
    .mul 25 27,
    .sub 23 28,
    .sub 12 13,
    .mul 20 30,
    .rat 0 1,
    .sub 32 31,
    .exp 33,
    .sub 6 29,
    .mul 34 35,
    .inv 5,
    .mul 2 37,
    .sub 32 20,
    .sub 12 8,
    .int 39 30 40,
    .mul 38 41,
    .add 36 42,
    .sub 29 6,
    .mul 15 44,
    .mul 9 2,
    .inv 14,
    .mul 6 47,
    .inv 26,
    .mul 6 49,
    .sub 48 50,
    .mul 46 51,
    .add 45 52,
    .sub 1 13,
    .add 54 10,
    .add 55 53,
    .sub 13 8,
    .mul 5 29,
    .add 4 58,
    .inv 9,
    .mul 56 60,
    .add 59 61,
    .mul 57 62,
    .sub 43 6,
    .sub 63 2,
    .sub 14 0,
    .mul 20 66,
    .exp 67,
    .mul 3 37,
    .add 14 8,
    .int 20 66 70,
    .mul 69 71,
    .sub 68 72,
    .sub 11 14,
    .mul 17 74,
    .sub 32 75,
    .exp 76,
    .sub 6 73,
    .mul 77 78,
    .mul 3 24,
    .sub 32 17,
    .sub 11 8,
    .int 81 74 82,
    .mul 80 83,
    .add 79 84,
    .sub 73 6,
    .mul 18 86,
    .mul 9 3,
    .inv 13,
    .mul 6 89,
    .inv 70,
    .mul 6 91,
    .sub 90 92,
    .mul 88 93,
    .add 87 94,
    .sub 0 14,
    .add 96 10,
    .add 97 95,
    .sub 14 8,
    .mul 4 73,
    .add 5 100,
    .mul 98 60,
    .add 101 102,
    .mul 99 103,
    .sub 85 6,
    .sub 104 3]
  eqOut := ![64, 65, 105, 106]
  cond := [.rat 1 1,
    .sub 6 4,
    .sub 7 5,
    .rat 493067 1000000,
    .sub 9 2,
    .rat 2 1,
    .mul 11 8,
    .add 0 12,
    .add 1 12,
    .add 0 8,
    .add 1 8,
    .mul 11 4,
    .inv 17,
    .mul 6 18,
    .mul 11 5,
    .inv 20,
    .mul 6 21,
    .sub 15 1,
    .mul 19 23,
    .exp 24,
    .inv 4,
    .mul 2 26,
    .add 15 8,
    .int 19 23 28,
    .mul 27 29,
    .sub 25 30,
    .sub 14 15,
    .mul 22 32,
    .rat 0 1,
    .sub 34 33,
    .exp 35,
    .sub 6 31,
    .mul 36 37,
    .inv 5,
    .mul 2 39,
    .sub 34 22,
    .sub 14 8,
    .int 41 32 42,
    .mul 40 43,
    .add 38 44,
    .sub 31 6,
    .mul 17 46,
    .mul 11 2,
    .inv 16,
    .mul 6 49,
    .inv 28,
    .mul 6 51,
    .sub 50 52,
    .mul 48 53,
    .add 47 54,
    .sub 1 15,
    .add 56 12,
    .add 57 55,
    .sub 15 8,
    .mul 5 31,
    .add 4 60,
    .inv 11,
    .mul 58 62,
    .add 61 63,
    .mul 59 64,
    .mul 8 31,
    .add 61 66,
    .sub 12 32,
    .rat 3 1,
    .sub 69 14,
    .mul 42 42,
    .mul 45 71,
    .sub 48 72,
    .mul 28 28,
    .mul 31 74,
    .sub 48 75,
    .mul 5 2,
    .mul 16 16,
    .mul 4 78,
    .inv 79,
    .mul 77 80,
    .mul 37 62,
    .add 81 82,
    .mul 59 83,
    .sub 67 84,
    .sub 16 0,
    .mul 22 86,
    .exp 87,
    .mul 3 39,
    .add 16 8,
    .int 22 86 90,
    .mul 89 91,
    .sub 88 92,
    .sub 13 16,
    .mul 19 94,
    .sub 34 95,
    .exp 96,
    .sub 6 93,
    .mul 97 98,
    .mul 3 26,
    .sub 34 19,
    .sub 13 8,
    .int 101 94 102,
    .mul 100 103,
    .add 99 104,
    .sub 93 6,
    .mul 20 106,
    .mul 11 3,
    .inv 15,
    .mul 6 109,
    .inv 90,
    .mul 6 111,
    .sub 110 112,
    .mul 108 113,
    .add 107 114,
    .sub 0 16,
    .add 116 12,
    .add 117 115,
    .sub 16 8,
    .mul 4 93,
    .add 5 120,
    .mul 118 62,
    .add 121 122,
    .mul 119 123,
    .mul 8 93,
    .add 121 125,
    .sub 12 94,
    .sub 69 13,
    .mul 102 102,
    .mul 105 129,
    .sub 108 130,
    .mul 90 90,
    .mul 93 132,
    .sub 108 133,
    .mul 4 3,
    .mul 15 15,
    .mul 5 136,
    .inv 137,
    .mul 135 138,
    .mul 98 62,
    .add 139 140,
    .mul 119 141,
    .sub 126 142]
  condOut := [4, 5, 8, 10, 2, 1, 23, 32, 59, 68, 70, 73, 76, 67, 85, 3, 0, 86, 94, 119, 127, 128, 131, 134, 126, 143]
  iii := [.rat 1 1,
    .sub 7 4,
    .sub 8 5,
    .rat 2 1,
    .mul 10 9,
    .add 0 11,
    .add 1 11,
    .add 0 9,
    .add 1 9,
    .mul 10 4,
    .inv 16,
    .mul 7 17,
    .mul 10 5,
    .inv 19,
    .mul 7 20,
    .sub 14 1,
    .mul 18 22,
    .exp 23,
    .inv 4,
    .mul 2 25,
    .add 14 9,
    .int 18 22 27,
    .mul 26 28,
    .sub 24 29,
    .sub 13 14,
    .mul 21 31,
    .rat 0 1,
    .sub 33 32,
    .exp 34,
    .sub 7 30,
    .mul 35 36,
    .inv 5,
    .mul 2 38,
    .sub 33 21,
    .sub 13 9,
    .int 40 31 41,
    .mul 39 42,
    .add 37 43,
    .sub 30 7,
    .mul 16 45,
    .mul 10 2,
    .inv 15,
    .mul 7 48,
    .inv 27,
    .mul 7 50,
    .sub 49 51,
    .mul 47 52,
    .add 46 53,
    .sub 1 14,
    .add 55 11,
    .add 56 54,
    .sub 14 9,
    .mul 5 30,
    .add 4 59,
    .inv 10,
    .mul 57 61,
    .add 60 62,
    .mul 58 63,
    .mul 6 31,
    .add 14 65,
    .mul 21 65,
    .sub 33 67,
    .exp 68,
    .mul 69 36,
    .sub 66 9,
    .int 40 65 71,
    .mul 39 72,
    .add 70 73,
    .inv 71,
    .mul 7 75,
    .add 4 5,
    .add 66 9,
    .mul 78 21,
    .sub 7 79,
    .mul 77 80,
    .mul 74 81,
    .mul 2 76,
    .mul 77 38,
    .mul 11 4,
    .mul 85 38,
    .mul 86 76,
    .add 84 87,
    .mul 83 88,
    .add 82 89,
    .add 90 66,
    .sub 9 13,
    .mul 92 61,
    .add 91 93,
    .sub 94 4,
    .inv 41,
    .mul 2 96,
    .sub 95 97,
    .mul 5 44,
    .sub 98 99,
    .sub 15 0,
    .mul 21 101,
    .exp 102,
    .mul 3 38,
    .add 15 9,
    .int 21 101 105,
    .mul 104 106,
    .sub 103 107,
    .sub 12 15,
    .mul 18 109,
    .sub 33 110,
    .exp 111,
    .sub 7 108,
    .mul 112 113,
    .mul 3 25,
    .sub 33 18,
    .sub 12 9,
    .int 116 109 117,
    .mul 115 118,
    .add 114 119,
    .sub 108 7,
    .mul 19 121,
    .mul 10 3,
    .inv 14,
    .mul 7 124,
    .inv 105,
    .mul 7 126,
    .sub 125 127,
    .mul 123 128,
    .add 122 129,
    .sub 0 15,
    .add 131 11,
    .add 132 130,
    .sub 15 9,
    .mul 4 108,
    .add 5 135,
    .mul 133 61,
    .add 136 137,
    .mul 134 138,
    .mul 6 109,
    .add 15 140,
    .mul 18 140,
    .sub 33 142,
    .exp 143,
    .mul 144 113,
    .sub 141 9,
    .int 116 140 146,
    .mul 115 147,
    .add 145 148,
    .inv 146,
    .mul 7 150,
    .add 5 4,
    .add 141 9,
    .mul 153 18,
    .sub 7 154,
    .mul 152 155,
    .mul 149 156,
    .mul 3 151,
    .mul 152 25,
    .mul 11 5,
    .mul 160 25,
    .mul 161 151,
    .add 159 162,
    .mul 158 163,
    .add 157 164,
    .add 165 141,
    .sub 9 12,
    .mul 167 61,
    .add 166 168,
    .sub 169 5,
    .inv 117,
    .mul 3 171,
    .sub 170 172,
    .mul 4 120,
    .sub 173 174]
  iiiOut := [100, 175]
  subs := N

lemma eq0 (v : Fin 4 → ℝ) (y x : ℝ) :
    evalAt (progs 0).eq ((progs 0).eqOut 0) v y x
      = (FbJ x (1 - y - x) (v 2) (sJ y (1 - y - x) (v 2) (v 1) ((v 0) + (1 - y - x))) ((v 0) + (1 - y - x)) ((v 1) + 2 * (1 - y - x))) - 1 := by
  refine Eq.trans (b :=
    let t6 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t7 : ℝ := t6 - y
    let t8 : ℝ := t7 - x
    let t9 : ℝ := ((2 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t10 : ℝ := (t9) * (t8)
    let t12 : ℝ := v 1 + t10
    let t13 : ℝ := v 0 + t8
    let t15 : ℝ := (t9) * (y)
    let t16 : ℝ := (t15)⁻¹
    let t17 : ℝ := (t6) * (t16)
    let t18 : ℝ := (t9) * (x)
    let t19 : ℝ := (t18)⁻¹
    let t20 : ℝ := (t6) * (t19)
    let t21 : ℝ := t13 - v 1
    let t22 : ℝ := (t17) * (t21)
    let t23 : ℝ := Real.exp (t22)
    let t24 : ℝ := (y)⁻¹
    let t25 : ℝ := (v 2) * (t24)
    let t26 : ℝ := t13 + t8
    let t27 : ℝ := J 0 2 (t17) (t21) (t26)
    let t28 : ℝ := (t25) * (t27)
    let t29 : ℝ := t23 - t28
    let t30 : ℝ := t12 - t13
    let t31 : ℝ := (t20) * (t30)
    let t32 : ℝ := ((0 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t33 : ℝ := t32 - t31
    let t34 : ℝ := Real.exp (t33)
    let t35 : ℝ := t6 - t29
    let t36 : ℝ := (t34) * (t35)
    let t37 : ℝ := (x)⁻¹
    let t38 : ℝ := (v 2) * (t37)
    let t39 : ℝ := t32 - t20
    let t40 : ℝ := t12 - t8
    let t41 : ℝ := J 0 2 (t39) (t30) (t40)
    let t42 : ℝ := (t38) * (t41)
    let t43 : ℝ := t36 + t42
    let t64 : ℝ := t43 - t6
    t64) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma eq1 (v : Fin 4 → ℝ) (y x : ℝ) :
    evalAt (progs 0).eq ((progs 0).eqOut 1) v y x
      = KAJ y x (1 - y - x) (v 2) (v 1) ((v 0) + (1 - y - x)) ((v 0) + (1 - y - x)) - (v 2) := by
  refine Eq.trans (b :=
    let t6 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t7 : ℝ := t6 - y
    let t8 : ℝ := t7 - x
    let t9 : ℝ := ((2 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t10 : ℝ := (t9) * (t8)
    let t13 : ℝ := v 0 + t8
    let t14 : ℝ := v 1 + t8
    let t15 : ℝ := (t9) * (y)
    let t16 : ℝ := (t15)⁻¹
    let t17 : ℝ := (t6) * (t16)
    let t21 : ℝ := t13 - v 1
    let t22 : ℝ := (t17) * (t21)
    let t23 : ℝ := Real.exp (t22)
    let t24 : ℝ := (y)⁻¹
    let t25 : ℝ := (v 2) * (t24)
    let t26 : ℝ := t13 + t8
    let t27 : ℝ := J 0 2 (t17) (t21) (t26)
    let t28 : ℝ := (t25) * (t27)
    let t29 : ℝ := t23 - t28
    let t44 : ℝ := t29 - t6
    let t45 : ℝ := (t15) * (t44)
    let t46 : ℝ := (t9) * (v 2)
    let t47 : ℝ := (t14)⁻¹
    let t48 : ℝ := (t6) * (t47)
    let t49 : ℝ := (t26)⁻¹
    let t50 : ℝ := (t6) * (t49)
    let t51 : ℝ := t48 - t50
    let t52 : ℝ := (t46) * (t51)
    let t53 : ℝ := t45 + t52
    let t54 : ℝ := v 1 - t13
    let t55 : ℝ := t54 + t10
    let t56 : ℝ := t55 + t53
    let t57 : ℝ := t13 - t8
    let t58 : ℝ := (x) * (t29)
    let t59 : ℝ := y + t58
    let t60 : ℝ := (t9)⁻¹
    let t61 : ℝ := (t56) * (t60)
    let t62 : ℝ := t59 + t61
    let t63 : ℝ := (t57) * (t62)
    let t65 : ℝ := t63 - v 2
    t65) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma eq2 (v : Fin 4 → ℝ) (y x : ℝ) :
    evalAt (progs 0).eq ((progs 0).eqOut 2) v y x
      = (FbJ y (1 - y - x) (v 3) (sJ x (1 - y - x) (v 3) (v 0) ((v 1) + (1 - y - x))) ((v 1) + (1 - y - x)) ((v 0) + 2 * (1 - y - x))) - 1 := by
  refine Eq.trans (b :=
    let t6 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t7 : ℝ := t6 - y
    let t8 : ℝ := t7 - x
    let t9 : ℝ := ((2 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t10 : ℝ := (t9) * (t8)
    let t11 : ℝ := v 0 + t10
    let t14 : ℝ := v 1 + t8
    let t15 : ℝ := (t9) * (y)
    let t16 : ℝ := (t15)⁻¹
    let t17 : ℝ := (t6) * (t16)
    let t18 : ℝ := (t9) * (x)
    let t19 : ℝ := (t18)⁻¹
    let t20 : ℝ := (t6) * (t19)
    let t24 : ℝ := (y)⁻¹
    let t32 : ℝ := ((0 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t37 : ℝ := (x)⁻¹
    let t66 : ℝ := t14 - v 0
    let t67 : ℝ := (t20) * (t66)
    let t68 : ℝ := Real.exp (t67)
    let t69 : ℝ := (v 3) * (t37)
    let t70 : ℝ := t14 + t8
    let t71 : ℝ := J 0 2 (t20) (t66) (t70)
    let t72 : ℝ := (t69) * (t71)
    let t73 : ℝ := t68 - t72
    let t74 : ℝ := t11 - t14
    let t75 : ℝ := (t17) * (t74)
    let t76 : ℝ := t32 - t75
    let t77 : ℝ := Real.exp (t76)
    let t78 : ℝ := t6 - t73
    let t79 : ℝ := (t77) * (t78)
    let t80 : ℝ := (v 3) * (t24)
    let t81 : ℝ := t32 - t17
    let t82 : ℝ := t11 - t8
    let t83 : ℝ := J 0 2 (t81) (t74) (t82)
    let t84 : ℝ := (t80) * (t83)
    let t85 : ℝ := t79 + t84
    let t105 : ℝ := t85 - t6
    t105) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma eq3 (v : Fin 4 → ℝ) (y x : ℝ) :
    evalAt (progs 0).eq ((progs 0).eqOut 3) v y x
      = KAJ x y (1 - y - x) (v 3) (v 0) ((v 1) + (1 - y - x)) ((v 1) + (1 - y - x)) - (v 3) := by
  refine Eq.trans (b :=
    let t6 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t7 : ℝ := t6 - y
    let t8 : ℝ := t7 - x
    let t9 : ℝ := ((2 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t10 : ℝ := (t9) * (t8)
    let t13 : ℝ := v 0 + t8
    let t14 : ℝ := v 1 + t8
    let t18 : ℝ := (t9) * (x)
    let t19 : ℝ := (t18)⁻¹
    let t20 : ℝ := (t6) * (t19)
    let t37 : ℝ := (x)⁻¹
    let t60 : ℝ := (t9)⁻¹
    let t66 : ℝ := t14 - v 0
    let t67 : ℝ := (t20) * (t66)
    let t68 : ℝ := Real.exp (t67)
    let t69 : ℝ := (v 3) * (t37)
    let t70 : ℝ := t14 + t8
    let t71 : ℝ := J 0 2 (t20) (t66) (t70)
    let t72 : ℝ := (t69) * (t71)
    let t73 : ℝ := t68 - t72
    let t86 : ℝ := t73 - t6
    let t87 : ℝ := (t18) * (t86)
    let t88 : ℝ := (t9) * (v 3)
    let t89 : ℝ := (t13)⁻¹
    let t90 : ℝ := (t6) * (t89)
    let t91 : ℝ := (t70)⁻¹
    let t92 : ℝ := (t6) * (t91)
    let t93 : ℝ := t90 - t92
    let t94 : ℝ := (t88) * (t93)
    let t95 : ℝ := t87 + t94
    let t96 : ℝ := v 0 - t14
    let t97 : ℝ := t96 + t10
    let t98 : ℝ := t97 + t95
    let t99 : ℝ := t14 - t8
    let t100 : ℝ := (y) * (t73)
    let t101 : ℝ := x + t100
    let t102 : ℝ := (t98) * (t60)
    let t103 : ℝ := t101 + t102
    let t104 : ℝ := (t99) * (t103)
    let t106 : ℝ := t104 - v 3
    t106) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c0 (v : Fin 4 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 4 v y x
      = y := by
  refine Eq.trans (b :=
    y) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c1 (v : Fin 4 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 5 v y x
      = x := by
  refine Eq.trans (b :=
    x) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c2 (v : Fin 4 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 8 v y x
      = (1 - y - x) := by
  refine Eq.trans (b :=
    let t6 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t7 : ℝ := t6 - y
    let t8 : ℝ := t7 - x
    t8) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c3 (v : Fin 4 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 10 v y x
      = estar - (v 2) := by
  refine Eq.trans (b :=
    let t9 : ℝ := ((493067 : Int) : ℝ) / ((1000000 : Int) : ℝ)
    let t10 : ℝ := t9 - v 2
    t10) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c4 (v : Fin 4 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 2 v y x
      = (v 2) := by
  refine Eq.trans (b :=
    v 2) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c5 (v : Fin 4 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 1 v y x
      = (v 1) := by
  refine Eq.trans (b :=
    v 1) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c6 (v : Fin 4 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 23 v y x
      = ((v 0) + (1 - y - x)) - (v 1) := by
  refine Eq.trans (b :=
    let t6 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t7 : ℝ := t6 - y
    let t8 : ℝ := t7 - x
    let t15 : ℝ := v 0 + t8
    let t23 : ℝ := t15 - v 1
    t23) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c7 (v : Fin 4 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 32 v y x
      = ((v 1) + 2 * (1 - y - x)) - ((v 0) + (1 - y - x)) := by
  refine Eq.trans (b :=
    let t6 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t7 : ℝ := t6 - y
    let t8 : ℝ := t7 - x
    let t11 : ℝ := ((2 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t12 : ℝ := (t11) * (t8)
    let t14 : ℝ := v 1 + t12
    let t15 : ℝ := v 0 + t8
    let t32 : ℝ := t14 - t15
    t32) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c8 (v : Fin 4 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 59 v y x
      = ((v 0) + (1 - y - x)) - (1 - y - x) := by
  refine Eq.trans (b :=
    let t6 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t7 : ℝ := t6 - y
    let t8 : ℝ := t7 - x
    let t15 : ℝ := v 0 + t8
    let t59 : ℝ := t15 - t8
    t59) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c9 (v : Fin 4 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 68 v y x
      = 2 * (1 - y - x) - (((v 1) + 2 * (1 - y - x)) - ((v 0) + (1 - y - x))) := by
  refine Eq.trans (b :=
    let t6 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t7 : ℝ := t6 - y
    let t8 : ℝ := t7 - x
    let t11 : ℝ := ((2 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t12 : ℝ := (t11) * (t8)
    let t14 : ℝ := v 1 + t12
    let t15 : ℝ := v 0 + t8
    let t32 : ℝ := t14 - t15
    let t68 : ℝ := t12 - t32
    t68) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c10 (v : Fin 4 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 70 v y x
      = 3 - ((v 1) + 2 * (1 - y - x)) := by
  refine Eq.trans (b :=
    let t6 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t7 : ℝ := t6 - y
    let t8 : ℝ := t7 - x
    let t11 : ℝ := ((2 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t12 : ℝ := (t11) * (t8)
    let t14 : ℝ := v 1 + t12
    let t69 : ℝ := ((3 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t70 : ℝ := t69 - t14
    t70) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c11 (v : Fin 4 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 73 v y x
      = 2 * (v 2) - (FbJ x (1 - y - x) (v 2) (sJ y (1 - y - x) (v 2) (v 1) ((v 0) + (1 - y - x))) ((v 0) + (1 - y - x)) ((v 1) + 2 * (1 - y - x))) * ((((v 1) + 2 * (1 - y - x)) - (1 - y - x)) * (((v 1) + 2 * (1 - y - x)) - (1 - y - x))) := by
  refine Eq.trans (b :=
    let t6 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t7 : ℝ := t6 - y
    let t8 : ℝ := t7 - x
    let t11 : ℝ := ((2 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t12 : ℝ := (t11) * (t8)
    let t14 : ℝ := v 1 + t12
    let t15 : ℝ := v 0 + t8
    let t17 : ℝ := (t11) * (y)
    let t18 : ℝ := (t17)⁻¹
    let t19 : ℝ := (t6) * (t18)
    let t20 : ℝ := (t11) * (x)
    let t21 : ℝ := (t20)⁻¹
    let t22 : ℝ := (t6) * (t21)
    let t23 : ℝ := t15 - v 1
    let t24 : ℝ := (t19) * (t23)
    let t25 : ℝ := Real.exp (t24)
    let t26 : ℝ := (y)⁻¹
    let t27 : ℝ := (v 2) * (t26)
    let t28 : ℝ := t15 + t8
    let t29 : ℝ := J 0 2 (t19) (t23) (t28)
    let t30 : ℝ := (t27) * (t29)
    let t31 : ℝ := t25 - t30
    let t32 : ℝ := t14 - t15
    let t33 : ℝ := (t22) * (t32)
    let t34 : ℝ := ((0 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t35 : ℝ := t34 - t33
    let t36 : ℝ := Real.exp (t35)
    let t37 : ℝ := t6 - t31
    let t38 : ℝ := (t36) * (t37)
    let t39 : ℝ := (x)⁻¹
    let t40 : ℝ := (v 2) * (t39)
    let t41 : ℝ := t34 - t22
    let t42 : ℝ := t14 - t8
    let t43 : ℝ := J 0 2 (t41) (t32) (t42)
    let t44 : ℝ := (t40) * (t43)
    let t45 : ℝ := t38 + t44
    let t48 : ℝ := (t11) * (v 2)
    let t71 : ℝ := (t42) * (t42)
    let t72 : ℝ := (t45) * (t71)
    let t73 : ℝ := t48 - t72
    t73) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c12 (v : Fin 4 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 76 v y x
      = 2 * (v 2) - (sJ y (1 - y - x) (v 2) (v 1) ((v 0) + (1 - y - x))) * ((((v 0) + (1 - y - x)) + (1 - y - x)) * (((v 0) + (1 - y - x)) + (1 - y - x))) := by
  refine Eq.trans (b :=
    let t6 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t7 : ℝ := t6 - y
    let t8 : ℝ := t7 - x
    let t11 : ℝ := ((2 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t15 : ℝ := v 0 + t8
    let t17 : ℝ := (t11) * (y)
    let t18 : ℝ := (t17)⁻¹
    let t19 : ℝ := (t6) * (t18)
    let t23 : ℝ := t15 - v 1
    let t24 : ℝ := (t19) * (t23)
    let t25 : ℝ := Real.exp (t24)
    let t26 : ℝ := (y)⁻¹
    let t27 : ℝ := (v 2) * (t26)
    let t28 : ℝ := t15 + t8
    let t29 : ℝ := J 0 2 (t19) (t23) (t28)
    let t30 : ℝ := (t27) * (t29)
    let t31 : ℝ := t25 - t30
    let t48 : ℝ := (t11) * (v 2)
    let t74 : ℝ := (t28) * (t28)
    let t75 : ℝ := (t31) * (t74)
    let t76 : ℝ := t48 - t75
    t76) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c13 (v : Fin 4 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 67 v y x
      = (y + x * (sJ y (1 - y - x) (v 2) (v 1) ((v 0) + (1 - y - x))) + (1 - y - x) * (sJ y (1 - y - x) (v 2) (v 1) ((v 0) + (1 - y - x)))) := by
  refine Eq.trans (b :=
    let t6 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t7 : ℝ := t6 - y
    let t8 : ℝ := t7 - x
    let t11 : ℝ := ((2 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t15 : ℝ := v 0 + t8
    let t17 : ℝ := (t11) * (y)
    let t18 : ℝ := (t17)⁻¹
    let t19 : ℝ := (t6) * (t18)
    let t23 : ℝ := t15 - v 1
    let t24 : ℝ := (t19) * (t23)
    let t25 : ℝ := Real.exp (t24)
    let t26 : ℝ := (y)⁻¹
    let t27 : ℝ := (v 2) * (t26)
    let t28 : ℝ := t15 + t8
    let t29 : ℝ := J 0 2 (t19) (t23) (t28)
    let t30 : ℝ := (t27) * (t29)
    let t31 : ℝ := t25 - t30
    let t60 : ℝ := (x) * (t31)
    let t61 : ℝ := y + t60
    let t66 : ℝ := (t8) * (t31)
    let t67 : ℝ := t61 + t66
    t67) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c14 (v : Fin 4 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 85 v y x
      = (y + x * (sJ y (1 - y - x) (v 2) (v 1) ((v 0) + (1 - y - x))) + (1 - y - x) * (sJ y (1 - y - x) (v 2) (v 1) ((v 0) + (1 - y - x)))) - (((v 0) + (1 - y - x)) - (1 - y - x)) * (x * (v 2) / (y * (((v 1) + (1 - y - x)) * ((v 1) + (1 - y - x)))) + (1 - (sJ y (1 - y - x) (v 2) (v 1) ((v 0) + (1 - y - x)))) / 2) := by
  refine Eq.trans (b :=
    let t6 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t7 : ℝ := t6 - y
    let t8 : ℝ := t7 - x
    let t11 : ℝ := ((2 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t15 : ℝ := v 0 + t8
    let t16 : ℝ := v 1 + t8
    let t17 : ℝ := (t11) * (y)
    let t18 : ℝ := (t17)⁻¹
    let t19 : ℝ := (t6) * (t18)
    let t23 : ℝ := t15 - v 1
    let t24 : ℝ := (t19) * (t23)
    let t25 : ℝ := Real.exp (t24)
    let t26 : ℝ := (y)⁻¹
    let t27 : ℝ := (v 2) * (t26)
    let t28 : ℝ := t15 + t8
    let t29 : ℝ := J 0 2 (t19) (t23) (t28)
    let t30 : ℝ := (t27) * (t29)
    let t31 : ℝ := t25 - t30
    let t37 : ℝ := t6 - t31
    let t59 : ℝ := t15 - t8
    let t60 : ℝ := (x) * (t31)
    let t61 : ℝ := y + t60
    let t62 : ℝ := (t11)⁻¹
    let t66 : ℝ := (t8) * (t31)
    let t67 : ℝ := t61 + t66
    let t77 : ℝ := (x) * (v 2)
    let t78 : ℝ := (t16) * (t16)
    let t79 : ℝ := (y) * (t78)
    let t80 : ℝ := (t79)⁻¹
    let t81 : ℝ := (t77) * (t80)
    let t82 : ℝ := (t37) * (t62)
    let t83 : ℝ := t81 + t82
    let t84 : ℝ := (t59) * (t83)
    let t85 : ℝ := t67 - t84
    t85) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c15 (v : Fin 4 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 3 v y x
      = (v 3) := by
  refine Eq.trans (b :=
    v 3) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c16 (v : Fin 4 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 0 v y x
      = (v 0) := by
  refine Eq.trans (b :=
    v 0) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c17 (v : Fin 4 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 86 v y x
      = ((v 1) + (1 - y - x)) - (v 0) := by
  refine Eq.trans (b :=
    let t6 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t7 : ℝ := t6 - y
    let t8 : ℝ := t7 - x
    let t16 : ℝ := v 1 + t8
    let t86 : ℝ := t16 - v 0
    t86) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c18 (v : Fin 4 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 94 v y x
      = ((v 0) + 2 * (1 - y - x)) - ((v 1) + (1 - y - x)) := by
  refine Eq.trans (b :=
    let t6 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t7 : ℝ := t6 - y
    let t8 : ℝ := t7 - x
    let t11 : ℝ := ((2 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t12 : ℝ := (t11) * (t8)
    let t13 : ℝ := v 0 + t12
    let t16 : ℝ := v 1 + t8
    let t94 : ℝ := t13 - t16
    t94) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c19 (v : Fin 4 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 119 v y x
      = ((v 1) + (1 - y - x)) - (1 - y - x) := by
  refine Eq.trans (b :=
    let t6 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t7 : ℝ := t6 - y
    let t8 : ℝ := t7 - x
    let t16 : ℝ := v 1 + t8
    let t119 : ℝ := t16 - t8
    t119) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c20 (v : Fin 4 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 127 v y x
      = 2 * (1 - y - x) - (((v 0) + 2 * (1 - y - x)) - ((v 1) + (1 - y - x))) := by
  refine Eq.trans (b :=
    let t6 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t7 : ℝ := t6 - y
    let t8 : ℝ := t7 - x
    let t11 : ℝ := ((2 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t12 : ℝ := (t11) * (t8)
    let t13 : ℝ := v 0 + t12
    let t16 : ℝ := v 1 + t8
    let t94 : ℝ := t13 - t16
    let t127 : ℝ := t12 - t94
    t127) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c21 (v : Fin 4 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 128 v y x
      = 3 - ((v 0) + 2 * (1 - y - x)) := by
  refine Eq.trans (b :=
    let t6 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t7 : ℝ := t6 - y
    let t8 : ℝ := t7 - x
    let t11 : ℝ := ((2 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t12 : ℝ := (t11) * (t8)
    let t13 : ℝ := v 0 + t12
    let t69 : ℝ := ((3 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t128 : ℝ := t69 - t13
    t128) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c22 (v : Fin 4 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 131 v y x
      = 2 * (v 3) - (FbJ y (1 - y - x) (v 3) (sJ x (1 - y - x) (v 3) (v 0) ((v 1) + (1 - y - x))) ((v 1) + (1 - y - x)) ((v 0) + 2 * (1 - y - x))) * ((((v 0) + 2 * (1 - y - x)) - (1 - y - x)) * (((v 0) + 2 * (1 - y - x)) - (1 - y - x))) := by
  refine Eq.trans (b :=
    let t6 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t7 : ℝ := t6 - y
    let t8 : ℝ := t7 - x
    let t11 : ℝ := ((2 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t12 : ℝ := (t11) * (t8)
    let t13 : ℝ := v 0 + t12
    let t16 : ℝ := v 1 + t8
    let t17 : ℝ := (t11) * (y)
    let t18 : ℝ := (t17)⁻¹
    let t19 : ℝ := (t6) * (t18)
    let t20 : ℝ := (t11) * (x)
    let t21 : ℝ := (t20)⁻¹
    let t22 : ℝ := (t6) * (t21)
    let t26 : ℝ := (y)⁻¹
    let t34 : ℝ := ((0 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t39 : ℝ := (x)⁻¹
    let t86 : ℝ := t16 - v 0
    let t87 : ℝ := (t22) * (t86)
    let t88 : ℝ := Real.exp (t87)
    let t89 : ℝ := (v 3) * (t39)
    let t90 : ℝ := t16 + t8
    let t91 : ℝ := J 0 2 (t22) (t86) (t90)
    let t92 : ℝ := (t89) * (t91)
    let t93 : ℝ := t88 - t92
    let t94 : ℝ := t13 - t16
    let t95 : ℝ := (t19) * (t94)
    let t96 : ℝ := t34 - t95
    let t97 : ℝ := Real.exp (t96)
    let t98 : ℝ := t6 - t93
    let t99 : ℝ := (t97) * (t98)
    let t100 : ℝ := (v 3) * (t26)
    let t101 : ℝ := t34 - t19
    let t102 : ℝ := t13 - t8
    let t103 : ℝ := J 0 2 (t101) (t94) (t102)
    let t104 : ℝ := (t100) * (t103)
    let t105 : ℝ := t99 + t104
    let t108 : ℝ := (t11) * (v 3)
    let t129 : ℝ := (t102) * (t102)
    let t130 : ℝ := (t105) * (t129)
    let t131 : ℝ := t108 - t130
    t131) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c23 (v : Fin 4 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 134 v y x
      = 2 * (v 3) - (sJ x (1 - y - x) (v 3) (v 0) ((v 1) + (1 - y - x))) * ((((v 1) + (1 - y - x)) + (1 - y - x)) * (((v 1) + (1 - y - x)) + (1 - y - x))) := by
  refine Eq.trans (b :=
    let t6 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t7 : ℝ := t6 - y
    let t8 : ℝ := t7 - x
    let t11 : ℝ := ((2 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t16 : ℝ := v 1 + t8
    let t20 : ℝ := (t11) * (x)
    let t21 : ℝ := (t20)⁻¹
    let t22 : ℝ := (t6) * (t21)
    let t39 : ℝ := (x)⁻¹
    let t86 : ℝ := t16 - v 0
    let t87 : ℝ := (t22) * (t86)
    let t88 : ℝ := Real.exp (t87)
    let t89 : ℝ := (v 3) * (t39)
    let t90 : ℝ := t16 + t8
    let t91 : ℝ := J 0 2 (t22) (t86) (t90)
    let t92 : ℝ := (t89) * (t91)
    let t93 : ℝ := t88 - t92
    let t108 : ℝ := (t11) * (v 3)
    let t132 : ℝ := (t90) * (t90)
    let t133 : ℝ := (t93) * (t132)
    let t134 : ℝ := t108 - t133
    t134) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c24 (v : Fin 4 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 126 v y x
      = (x + y * (sJ x (1 - y - x) (v 3) (v 0) ((v 1) + (1 - y - x))) + (1 - y - x) * (sJ x (1 - y - x) (v 3) (v 0) ((v 1) + (1 - y - x)))) := by
  refine Eq.trans (b :=
    let t6 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t7 : ℝ := t6 - y
    let t8 : ℝ := t7 - x
    let t11 : ℝ := ((2 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t16 : ℝ := v 1 + t8
    let t20 : ℝ := (t11) * (x)
    let t21 : ℝ := (t20)⁻¹
    let t22 : ℝ := (t6) * (t21)
    let t39 : ℝ := (x)⁻¹
    let t86 : ℝ := t16 - v 0
    let t87 : ℝ := (t22) * (t86)
    let t88 : ℝ := Real.exp (t87)
    let t89 : ℝ := (v 3) * (t39)
    let t90 : ℝ := t16 + t8
    let t91 : ℝ := J 0 2 (t22) (t86) (t90)
    let t92 : ℝ := (t89) * (t91)
    let t93 : ℝ := t88 - t92
    let t120 : ℝ := (y) * (t93)
    let t121 : ℝ := x + t120
    let t125 : ℝ := (t8) * (t93)
    let t126 : ℝ := t121 + t125
    t126) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c25 (v : Fin 4 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 143 v y x
      = (x + y * (sJ x (1 - y - x) (v 3) (v 0) ((v 1) + (1 - y - x))) + (1 - y - x) * (sJ x (1 - y - x) (v 3) (v 0) ((v 1) + (1 - y - x)))) - (((v 1) + (1 - y - x)) - (1 - y - x)) * (y * (v 3) / (x * (((v 0) + (1 - y - x)) * ((v 0) + (1 - y - x)))) + (1 - (sJ x (1 - y - x) (v 3) (v 0) ((v 1) + (1 - y - x)))) / 2) := by
  refine Eq.trans (b :=
    let t6 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t7 : ℝ := t6 - y
    let t8 : ℝ := t7 - x
    let t11 : ℝ := ((2 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t15 : ℝ := v 0 + t8
    let t16 : ℝ := v 1 + t8
    let t20 : ℝ := (t11) * (x)
    let t21 : ℝ := (t20)⁻¹
    let t22 : ℝ := (t6) * (t21)
    let t39 : ℝ := (x)⁻¹
    let t62 : ℝ := (t11)⁻¹
    let t86 : ℝ := t16 - v 0
    let t87 : ℝ := (t22) * (t86)
    let t88 : ℝ := Real.exp (t87)
    let t89 : ℝ := (v 3) * (t39)
    let t90 : ℝ := t16 + t8
    let t91 : ℝ := J 0 2 (t22) (t86) (t90)
    let t92 : ℝ := (t89) * (t91)
    let t93 : ℝ := t88 - t92
    let t98 : ℝ := t6 - t93
    let t119 : ℝ := t16 - t8
    let t120 : ℝ := (y) * (t93)
    let t121 : ℝ := x + t120
    let t125 : ℝ := (t8) * (t93)
    let t126 : ℝ := t121 + t125
    let t135 : ℝ := (y) * (v 3)
    let t136 : ℝ := (t15) * (t15)
    let t137 : ℝ := (x) * (t136)
    let t138 : ℝ := (t137)⁻¹
    let t139 : ℝ := (t135) * (t138)
    let t140 : ℝ := (t98) * (t62)
    let t141 : ℝ := t139 + t140
    let t142 : ℝ := (t119) * (t141)
    let t143 : ℝ := t126 - t142
    t143) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma iii0 (v : Fin 4 → ℝ) (y x u : ℝ) :
    (rrun (progs 0).iii (List.ofFn (Fin.snoc (snoc2 v y x) u))).getD 100 0
      = phiJ y x (1 - y - x) (v 2) ((v 1) + 2 * (1 - y - x)) (FbJ x (1 - y - x) (v 2) (sJ y (1 - y - x) (v 2) (v 1) ((v 0) + (1 - y - x))) ((v 0) + (1 - y - x)) ((v 1) + 2 * (1 - y - x))) (((v 0) + (1 - y - x)) + (u * (((v 1) + 2 * (1 - y - x)) - ((v 0) + (1 - y - x))))) (fJ x (1 - y - x) (v 2) (1 - (sJ y (1 - y - x) (v 2) (v 1) ((v 0) + (1 - y - x)))) (u * (((v 1) + 2 * (1 - y - x)) - ((v 0) + (1 - y - x)))) (((v 0) + (1 - y - x)) + (u * (((v 1) + 2 * (1 - y - x)) - ((v 0) + (1 - y - x)))))) := by
  refine Eq.trans (b :=
    let t7 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t8 : ℝ := t7 - y
    let t9 : ℝ := t8 - x
    let t10 : ℝ := ((2 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t11 : ℝ := (t10) * (t9)
    let t13 : ℝ := v 1 + t11
    let t14 : ℝ := v 0 + t9
    let t16 : ℝ := (t10) * (y)
    let t17 : ℝ := (t16)⁻¹
    let t18 : ℝ := (t7) * (t17)
    let t19 : ℝ := (t10) * (x)
    let t20 : ℝ := (t19)⁻¹
    let t21 : ℝ := (t7) * (t20)
    let t22 : ℝ := t14 - v 1
    let t23 : ℝ := (t18) * (t22)
    let t24 : ℝ := Real.exp (t23)
    let t25 : ℝ := (y)⁻¹
    let t26 : ℝ := (v 2) * (t25)
    let t27 : ℝ := t14 + t9
    let t28 : ℝ := J 0 2 (t18) (t22) (t27)
    let t29 : ℝ := (t26) * (t28)
    let t30 : ℝ := t24 - t29
    let t31 : ℝ := t13 - t14
    let t32 : ℝ := (t21) * (t31)
    let t33 : ℝ := ((0 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t34 : ℝ := t33 - t32
    let t35 : ℝ := Real.exp (t34)
    let t36 : ℝ := t7 - t30
    let t37 : ℝ := (t35) * (t36)
    let t38 : ℝ := (x)⁻¹
    let t39 : ℝ := (v 2) * (t38)
    let t40 : ℝ := t33 - t21
    let t41 : ℝ := t13 - t9
    let t42 : ℝ := J 0 2 (t40) (t31) (t41)
    let t43 : ℝ := (t39) * (t42)
    let t44 : ℝ := t37 + t43
    let t61 : ℝ := (t10)⁻¹
    let t65 : ℝ := (u) * (t31)
    let t66 : ℝ := t14 + t65
    let t67 : ℝ := (t21) * (t65)
    let t68 : ℝ := t33 - t67
    let t69 : ℝ := Real.exp (t68)
    let t70 : ℝ := (t69) * (t36)
    let t71 : ℝ := t66 - t9
    let t72 : ℝ := J 0 2 (t40) (t65) (t71)
    let t73 : ℝ := (t39) * (t72)
    let t74 : ℝ := t70 + t73
    let t75 : ℝ := (t71)⁻¹
    let t76 : ℝ := (t7) * (t75)
    let t77 : ℝ := y + x
    let t78 : ℝ := t66 + t9
    let t79 : ℝ := (t78) * (t21)
    let t80 : ℝ := t7 - t79
    let t81 : ℝ := (t77) * (t80)
    let t82 : ℝ := (t74) * (t81)
    let t83 : ℝ := (v 2) * (t76)
    let t84 : ℝ := (t77) * (t38)
    let t85 : ℝ := (t11) * (y)
    let t86 : ℝ := (t85) * (t38)
    let t87 : ℝ := (t86) * (t76)
    let t88 : ℝ := t84 + t87
    let t89 : ℝ := (t83) * (t88)
    let t90 : ℝ := t82 + t89
    let t91 : ℝ := t90 + t66
    let t92 : ℝ := t9 - t13
    let t93 : ℝ := (t92) * (t61)
    let t94 : ℝ := t91 + t93
    let t95 : ℝ := t94 - y
    let t96 : ℝ := (t41)⁻¹
    let t97 : ℝ := (v 2) * (t96)
    let t98 : ℝ := t95 - t97
    let t99 : ℝ := (x) * (t44)
    let t100 : ℝ := t98 - t99
    t100) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma iii1 (v : Fin 4 → ℝ) (y x u : ℝ) :
    (rrun (progs 0).iii (List.ofFn (Fin.snoc (snoc2 v y x) u))).getD 175 0
      = phiJ x y (1 - y - x) (v 3) ((v 0) + 2 * (1 - y - x)) (FbJ y (1 - y - x) (v 3) (sJ x (1 - y - x) (v 3) (v 0) ((v 1) + (1 - y - x))) ((v 1) + (1 - y - x)) ((v 0) + 2 * (1 - y - x))) (((v 1) + (1 - y - x)) + (u * (((v 0) + 2 * (1 - y - x)) - ((v 1) + (1 - y - x))))) (fJ y (1 - y - x) (v 3) (1 - (sJ x (1 - y - x) (v 3) (v 0) ((v 1) + (1 - y - x)))) (u * (((v 0) + 2 * (1 - y - x)) - ((v 1) + (1 - y - x)))) (((v 1) + (1 - y - x)) + (u * (((v 0) + 2 * (1 - y - x)) - ((v 1) + (1 - y - x)))))) := by
  refine Eq.trans (b :=
    let t7 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t8 : ℝ := t7 - y
    let t9 : ℝ := t8 - x
    let t10 : ℝ := ((2 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t11 : ℝ := (t10) * (t9)
    let t12 : ℝ := v 0 + t11
    let t15 : ℝ := v 1 + t9
    let t16 : ℝ := (t10) * (y)
    let t17 : ℝ := (t16)⁻¹
    let t18 : ℝ := (t7) * (t17)
    let t19 : ℝ := (t10) * (x)
    let t20 : ℝ := (t19)⁻¹
    let t21 : ℝ := (t7) * (t20)
    let t25 : ℝ := (y)⁻¹
    let t33 : ℝ := ((0 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t38 : ℝ := (x)⁻¹
    let t61 : ℝ := (t10)⁻¹
    let t101 : ℝ := t15 - v 0
    let t102 : ℝ := (t21) * (t101)
    let t103 : ℝ := Real.exp (t102)
    let t104 : ℝ := (v 3) * (t38)
    let t105 : ℝ := t15 + t9
    let t106 : ℝ := J 0 2 (t21) (t101) (t105)
    let t107 : ℝ := (t104) * (t106)
    let t108 : ℝ := t103 - t107
    let t109 : ℝ := t12 - t15
    let t110 : ℝ := (t18) * (t109)
    let t111 : ℝ := t33 - t110
    let t112 : ℝ := Real.exp (t111)
    let t113 : ℝ := t7 - t108
    let t114 : ℝ := (t112) * (t113)
    let t115 : ℝ := (v 3) * (t25)
    let t116 : ℝ := t33 - t18
    let t117 : ℝ := t12 - t9
    let t118 : ℝ := J 0 2 (t116) (t109) (t117)
    let t119 : ℝ := (t115) * (t118)
    let t120 : ℝ := t114 + t119
    let t140 : ℝ := (u) * (t109)
    let t141 : ℝ := t15 + t140
    let t142 : ℝ := (t18) * (t140)
    let t143 : ℝ := t33 - t142
    let t144 : ℝ := Real.exp (t143)
    let t145 : ℝ := (t144) * (t113)
    let t146 : ℝ := t141 - t9
    let t147 : ℝ := J 0 2 (t116) (t140) (t146)
    let t148 : ℝ := (t115) * (t147)
    let t149 : ℝ := t145 + t148
    let t150 : ℝ := (t146)⁻¹
    let t151 : ℝ := (t7) * (t150)
    let t152 : ℝ := x + y
    let t153 : ℝ := t141 + t9
    let t154 : ℝ := (t153) * (t18)
    let t155 : ℝ := t7 - t154
    let t156 : ℝ := (t152) * (t155)
    let t157 : ℝ := (t149) * (t156)
    let t158 : ℝ := (v 3) * (t151)
    let t159 : ℝ := (t152) * (t25)
    let t160 : ℝ := (t11) * (x)
    let t161 : ℝ := (t160) * (t25)
    let t162 : ℝ := (t161) * (t151)
    let t163 : ℝ := t159 + t162
    let t164 : ℝ := (t158) * (t163)
    let t165 : ℝ := t157 + t164
    let t166 : ℝ := t165 + t141
    let t167 : ℝ := t9 - t12
    let t168 : ℝ := (t167) * (t61)
    let t169 : ℝ := t166 + t168
    let t170 : ℝ := t169 - x
    let t171 : ℝ := (t117)⁻¹
    let t172 : ℝ := (v 3) * (t171)
    let t173 : ℝ := t170 - t172
    let t174 : ℝ := (y) * (t120)
    let t175 : ℝ := t173 - t174
    t175) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

-- stop the elaborator from evaluating the programs while it matches statements
attribute [local irreducible] IA.evalAt IA.rrun IA.J

/-- One box of type T1a: `checkBox` implies that for every deviator position `y` and rival position
`x` in the box there is a price equilibrium in which the deviator earns at most `estar`. -/
theorem box (N : Nat) (B : BoxData 4) (hbox : checkBox (progs N) B = true) (y x : ℝ)
    (hy : |y - (B.y0 : ℝ) / S| ≤ (B.hy : ℝ) / S) (hx : |x - (B.x0 : ℝ) / S| ≤ (B.hx : ℝ) / S) :
    Good y x := by
  obtain ⟨v, heq, hcond, hiii⟩ := checkBox_sound (progs N) B hbox y x hy hx
  have e0 := (eq0 v y x).symm.trans (heq 0)
  have e1 := (eq1 v y x).symm.trans (heq 1)
  have e2 := (eq2 v y x).symm.trans (heq 2)
  have e3 := (eq3 v y x).symm.trans (heq 3)
  have p0 := lt_of_lt_of_eq (hcond 4 (by simp [progs])) (c0 v y x)
  have p1 := lt_of_lt_of_eq (hcond 5 (by simp [progs])) (c1 v y x)
  have p2 := lt_of_lt_of_eq (hcond 8 (by simp [progs])) (c2 v y x)
  have p3 := lt_of_lt_of_eq (hcond 10 (by simp [progs])) (c3 v y x)
  have p4 := lt_of_lt_of_eq (hcond 2 (by simp [progs])) (c4 v y x)
  have p5 := lt_of_lt_of_eq (hcond 1 (by simp [progs])) (c5 v y x)
  have p6 := lt_of_lt_of_eq (hcond 23 (by simp [progs])) (c6 v y x)
  have p7 := lt_of_lt_of_eq (hcond 32 (by simp [progs])) (c7 v y x)
  have p8 := lt_of_lt_of_eq (hcond 59 (by simp [progs])) (c8 v y x)
  have p9 := lt_of_lt_of_eq (hcond 68 (by simp [progs])) (c9 v y x)
  have p10 := lt_of_lt_of_eq (hcond 70 (by simp [progs])) (c10 v y x)
  have p11 := lt_of_lt_of_eq (hcond 73 (by simp [progs])) (c11 v y x)
  have p12 := lt_of_lt_of_eq (hcond 76 (by simp [progs])) (c12 v y x)
  have p13 := lt_of_lt_of_eq (hcond 67 (by simp [progs])) (c13 v y x)
  have p14 := lt_of_lt_of_eq (hcond 85 (by simp [progs])) (c14 v y x)
  have p15 := lt_of_lt_of_eq (hcond 3 (by simp [progs])) (c15 v y x)
  have p16 := lt_of_lt_of_eq (hcond 0 (by simp [progs])) (c16 v y x)
  have p17 := lt_of_lt_of_eq (hcond 86 (by simp [progs])) (c17 v y x)
  have p18 := lt_of_lt_of_eq (hcond 94 (by simp [progs])) (c18 v y x)
  have p19 := lt_of_lt_of_eq (hcond 119 (by simp [progs])) (c19 v y x)
  have p20 := lt_of_lt_of_eq (hcond 127 (by simp [progs])) (c20 v y x)
  have p21 := lt_of_lt_of_eq (hcond 128 (by simp [progs])) (c21 v y x)
  have p22 := lt_of_lt_of_eq (hcond 131 (by simp [progs])) (c22 v y x)
  have p23 := lt_of_lt_of_eq (hcond 134 (by simp [progs])) (c23 v y x)
  have p24 := lt_of_lt_of_eq (hcond 126 (by simp [progs])) (c24 v y x)
  have p25 := lt_of_lt_of_eq (hcond 143 (by simp [progs])) (c25 v y x)
  have III1 := fun u (hu : u ∈ Icc (0:ℝ) 1) =>
    lt_of_lt_of_eq (hiii u hu 100 (by simp [progs])) (iii0 v y x u)
  have III2 := fun u (hu : u ∈ Icc (0:ℝ) 1) =>
    lt_of_lt_of_eq (hiii u hu 175 (by simp [progs])) (iii1 v y x u)
  have f1 : Facts y x (1 - y - x) (v 2) (v 1) ((v 0) + (1 - y - x)) ((v 0) + (1 - y - x)) ((v 1) + 2 * (1 - y - x)) :=
    { hX := p0, hY := p1, hz := p2, hs := by ring, hE := p4, ha := p5, hac := p6, hcd := le_of_eq (sub_self _).symm, hdb := p7, hai := p8, hgap := le_of_eq (by ring), hci := p9, hb3 := p10, densU := p11, densL := le_of_lt p12, gapEq := Or.inl (sub_self _), R := p13, II := p14, III := III1, eqA := e1, eqB := Or.inr ⟨by ring, e0⟩ }
  have f2 : Facts x y (1 - y - x) (v 3) (v 0) ((v 1) + (1 - y - x)) ((v 1) + (1 - y - x)) ((v 0) + 2 * (1 - y - x)) :=
    { hX := p1, hY := p0, hz := p2, hs := by ring, hE := p15, ha := p16, hac := p17, hcd := le_of_eq (sub_self _).symm, hdb := p18, hai := p19, hgap := le_of_eq (by ring), hci := p20, hb3 := p21, densU := p22, densL := le_of_lt p23, gapEq := Or.inl (sub_self _), R := p24, II := p25, III := III2, eqA := e3, eqB := Or.inr ⟨by ring, e2⟩ }
  exact good_of_sides f1.side f2.side (by ring) (by ring) p3

end Cert.T1a
#print axioms Cert.T1a.box
