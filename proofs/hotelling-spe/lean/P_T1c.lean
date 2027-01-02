import Link
open MeasureTheory Set

namespace Cert.T1c
open IA Hotelling Cert MeasureTheory Set
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

def progs (N : Nat) : Progs 6 where
  eq := [.rat 1 1,
    .sub 8 6,
    .sub 9 7,
    .sub 2 10,
    .add 0 10,
    .sub 3 10,
    .add 1 10,
    .rat 2 1,
    .mul 15 6,
    .inv 16,
    .mul 8 17,
    .mul 15 7,
    .inv 19,
    .mul 8 20,
    .sub 11 1,
    .mul 18 22,
    .exp 23,
    .inv 6,
    .mul 4 25,
    .add 11 10,
    .int 18 22 27,
    .mul 26 28,
    .sub 24 29,
    .sub 3 12,
    .mul 21 31,
    .rat 0 1,
    .sub 33 32,
    .exp 34,
    .sub 8 30,
    .mul 35 36,
    .inv 7,
    .mul 4 38,
    .sub 33 21,
    .int 40 31 13,
    .mul 39 41,
    .add 37 42,
    .sub 30 8,
    .mul 16 44,
    .mul 15 4,
    .inv 14,
    .mul 8 47,
    .inv 27,
    .mul 8 49,
    .sub 48 50,
    .mul 46 51,
    .add 45 52,
    .sub 1 12,
    .mul 15 10,
    .add 54 55,
    .add 56 53,
    .sub 12 11,
    .mul 30 58,
    .add 57 59,
    .sub 12 10,
    .mul 7 30,
    .add 6 62,
    .inv 15,
    .mul 60 64,
    .add 63 65,
    .mul 61 66,
    .mul 27 27,
    .mul 30 68,
    .sub 69 46,
    .sub 67 4,
    .inv 61,
    .mul 8 72,
    .inv 13,
    .mul 8 74,
    .sub 73 75,
    .mul 46 76,
    .sub 43 36,
    .mul 19 78,
    .sub 77 79,
    .sub 31 80,
    .add 59 81,
    .mul 6 30,
    .mul 82 64,
    .add 83 84,
    .mul 27 85,
    .sub 86 4,
    .sub 13 0,
    .mul 21 88,
    .exp 89,
    .mul 5 38,
    .add 13 10,
    .int 21 88 92,
    .mul 91 93,
    .sub 90 94,
    .sub 2 14,
    .mul 18 96,
    .sub 33 97,
    .exp 98,
    .sub 8 95,
    .mul 99 100,
    .mul 5 25,
    .sub 33 18,
    .int 103 96 11,
    .mul 102 104,
    .add 101 105,
    .sub 95 8,
    .mul 19 107,
    .mul 15 5,
    .inv 12,
    .mul 8 110,
    .inv 92,
    .mul 8 112,
    .sub 111 113,
    .mul 109 114,
    .add 108 115,
    .sub 0 14,
    .add 117 55,
    .add 118 116,
    .sub 14 13,
    .mul 95 120,
    .add 119 121,
    .sub 14 10,
    .mul 6 95,
    .add 7 124,
    .mul 122 64,
    .add 125 126,
    .mul 123 127,
    .mul 92 92,
    .mul 95 129,
    .sub 130 109,
    .sub 128 5,
    .inv 123,
    .mul 8 133,
    .inv 11,
    .mul 8 135,
    .sub 134 136,
    .mul 109 137,
    .sub 106 100,
    .mul 16 139,
    .sub 138 140,
    .sub 96 141,
    .add 121 142,
    .mul 7 95,
    .mul 143 64,
    .add 144 145,
    .mul 92 146,
    .sub 147 5]
  eqOut := ![70, 71, 87, 131, 132, 148]
  cond := [.rat 1 1,
    .sub 8 6,
    .sub 9 7,
    .rat 493067 1000000,
    .sub 11 4,
    .sub 2 10,
    .add 0 10,
    .sub 3 10,
    .add 1 10,
    .rat 2 1,
    .mul 17 6,
    .inv 18,
    .mul 8 19,
    .mul 17 7,
    .inv 21,
    .mul 8 22,
    .sub 13 1,
    .mul 20 24,
    .exp 25,
    .inv 6,
    .mul 4 27,
    .add 13 10,
    .int 20 24 29,
    .mul 28 30,
    .sub 26 31,
    .sub 3 14,
    .mul 23 33,
    .rat 0 1,
    .sub 35 34,
    .exp 36,
    .sub 8 32,
    .mul 37 38,
    .inv 7,
    .mul 4 40,
    .sub 35 23,
    .int 42 33 15,
    .mul 41 43,
    .add 39 44,
    .sub 32 8,
    .mul 18 46,
    .mul 17 4,
    .inv 16,
    .mul 8 49,
    .inv 29,
    .mul 8 51,
    .sub 50 52,
    .mul 48 53,
    .add 47 54,
    .sub 1 14,
    .mul 17 10,
    .add 56 57,
    .add 58 55,
    .sub 14 13,
    .mul 32 60,
    .add 59 61,
    .sub 14 10,
    .mul 7 32,
    .add 6 64,
    .inv 17,
    .mul 62 66,
    .add 65 67,
    .mul 63 68,
    .mul 10 32,
    .add 65 70,
    .sub 3 1,
    .sub 57 72,
    .sub 3 13,
    .sub 57 74,
    .rat 3 1,
    .sub 76 3,
    .mul 15 15,
    .mul 45 78,
    .sub 48 79,
    .sub 13 10,
    .mul 7 4,
    .mul 16 16,
    .mul 6 83,
    .inv 84,
    .mul 82 85,
    .mul 38 66,
    .add 86 87,
    .mul 81 88,
    .sub 71 89,
    .sub 15 0,
    .mul 23 91,
    .exp 92,
    .mul 5 40,
    .add 15 10,
    .int 23 91 95,
    .mul 94 96,
    .sub 93 97,
    .sub 2 16,
    .mul 20 99,
    .sub 35 100,
    .exp 101,
    .sub 8 98,
    .mul 102 103,
    .mul 5 27,
    .sub 35 20,
    .int 106 99 13,
    .mul 105 107,
    .add 104 108,
    .sub 98 8,
    .mul 21 110,
    .mul 17 5,
    .inv 14,
    .mul 8 113,
    .inv 95,
    .mul 8 115,
    .sub 114 116,
    .mul 112 117,
    .add 111 118,
    .sub 0 16,
    .add 120 57,
    .add 121 119,
    .sub 16 15,
    .mul 98 123,
    .add 122 124,
    .sub 16 10,
    .mul 6 98,
    .add 7 127,
    .mul 125 66,
    .add 128 129,
    .mul 126 130,
    .mul 10 98,
    .add 128 132,
    .sub 2 0,
    .sub 57 134,
    .sub 2 15,
    .sub 57 136,
    .sub 76 2,
    .mul 13 13,
    .mul 109 139,
    .sub 112 140,
    .sub 15 10,
    .mul 6 5,
    .mul 14 14,
    .mul 7 144,
    .inv 145,
    .mul 143 146,
    .mul 103 66,
    .add 147 148,
    .mul 142 149,
    .sub 133 150]
  condOut := [6, 7, 10, 12, 4, 1, 24, 60, 33, 63, 73, 75, 77, 80, 71, 90, 5, 0, 91, 123, 99, 126, 135, 137, 138, 141, 133, 151]
  iii := [.rat 1 1,
    .sub 9 6,
    .sub 10 7,
    .sub 2 11,
    .add 0 11,
    .sub 3 11,
    .add 1 11,
    .rat 2 1,
    .mul 16 6,
    .inv 17,
    .mul 9 18,
    .mul 16 7,
    .inv 20,
    .mul 9 21,
    .sub 12 1,
    .mul 19 23,
    .exp 24,
    .inv 6,
    .mul 4 26,
    .add 12 11,
    .int 19 23 28,
    .mul 27 29,
    .sub 25 30,
    .sub 3 13,
    .mul 22 32,
    .rat 0 1,
    .sub 34 33,
    .exp 35,
    .sub 9 31,
    .mul 36 37,
    .inv 7,
    .mul 4 39,
    .sub 34 22,
    .int 41 32 14,
    .mul 40 42,
    .add 38 43,
    .sub 31 9,
    .mul 17 45,
    .mul 16 4,
    .inv 15,
    .mul 9 48,
    .inv 28,
    .mul 9 50,
    .sub 49 51,
    .mul 47 52,
    .add 46 53,
    .sub 1 13,
    .mul 16 11,
    .add 55 56,
    .add 57 54,
    .sub 13 12,
    .mul 31 59,
    .add 58 60,
    .sub 13 11,
    .mul 7 31,
    .add 6 63,
    .inv 16,
    .mul 61 65,
    .add 64 66,
    .mul 62 67,
    .mul 8 32,
    .add 13 69,
    .mul 22 69,
    .sub 34 71,
    .exp 72,
    .mul 73 37,
    .sub 70 11,
    .int 41 69 75,
    .mul 40 76,
    .add 74 77,
    .inv 75,
    .mul 9 79,
    .add 6 7,
    .add 70 11,
    .mul 82 22,
    .sub 9 83,
    .mul 81 84,
    .mul 78 85,
    .mul 4 80,
    .mul 81 39,
    .mul 56 6,
    .mul 89 39,
    .mul 90 80,
    .add 88 91,
    .mul 87 92,
    .add 86 93,
    .add 94 70,
    .sub 11 3,
    .mul 96 65,
    .add 95 97,
    .sub 98 6,
    .inv 14,
    .mul 4 100,
    .sub 99 101,
    .mul 7 44,
    .sub 102 103,
    .sub 14 0,
    .mul 22 105,
    .exp 106,
    .mul 5 39,
    .add 14 11,
    .int 22 105 109,
    .mul 108 110,
    .sub 107 111,
    .sub 2 15,
    .mul 19 113,
    .sub 34 114,
    .exp 115,
    .sub 9 112,
    .mul 116 117,
    .mul 5 26,
    .sub 34 19,
    .int 120 113 12,
    .mul 119 121,
    .add 118 122,
    .sub 112 9,
    .mul 20 124,
    .mul 16 5,
    .inv 13,
    .mul 9 127,
    .inv 109,
    .mul 9 129,
    .sub 128 130,
    .mul 126 131,
    .add 125 132,
    .sub 0 15,
    .add 134 56,
    .add 135 133,
    .sub 15 14,
    .mul 112 137,
    .add 136 138,
    .sub 15 11,
    .mul 6 112,
    .add 7 141,
    .mul 139 65,
    .add 142 143,
    .mul 140 144,
    .mul 8 113,
    .add 15 146,
    .mul 19 146,
    .sub 34 148,
    .exp 149,
    .mul 150 117,
    .sub 147 11,
    .int 120 146 152,
    .mul 119 153,
    .add 151 154,
    .inv 152,
    .mul 9 156,
    .add 7 6,
    .add 147 11,
    .mul 159 19,
    .sub 9 160,
    .mul 158 161,
    .mul 155 162,
    .mul 5 157,
    .mul 158 26,
    .mul 56 7,
    .mul 166 26,
    .mul 167 157,
    .add 165 168,
    .mul 164 169,
    .add 163 170,
    .add 171 147,
    .sub 11 2,
    .mul 173 65,
    .add 172 174,
    .sub 175 7,
    .inv 12,
    .mul 5 177,
    .sub 176 178,
    .mul 6 123,
    .sub 179 180]
  iiiOut := [104, 181]
  subs := N

lemma eq0 (v : Fin 6 → ℝ) (y x : ℝ) :
    evalAt (progs 0).eq ((progs 0).eqOut 0) v y x
      = (sJ y (1 - y - x) (v 4) (v 1) ((v 2) - (1 - y - x))) * ((((v 2) - (1 - y - x)) + (1 - y - x)) * (((v 2) - (1 - y - x)) + (1 - y - x))) - 2 * (v 4) := by
  refine Eq.trans (b :=
    let t8 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t9 : ℝ := t8 - y
    let t10 : ℝ := t9 - x
    let t11 : ℝ := v 2 - t10
    let t15 : ℝ := ((2 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t16 : ℝ := (t15) * (y)
    let t17 : ℝ := (t16)⁻¹
    let t18 : ℝ := (t8) * (t17)
    let t22 : ℝ := t11 - v 1
    let t23 : ℝ := (t18) * (t22)
    let t24 : ℝ := Real.exp (t23)
    let t25 : ℝ := (y)⁻¹
    let t26 : ℝ := (v 4) * (t25)
    let t27 : ℝ := t11 + t10
    let t28 : ℝ := J 0 2 (t18) (t22) (t27)
    let t29 : ℝ := (t26) * (t28)
    let t30 : ℝ := t24 - t29
    let t46 : ℝ := (t15) * (v 4)
    let t68 : ℝ := (t27) * (t27)
    let t69 : ℝ := (t30) * (t68)
    let t70 : ℝ := t69 - t46
    t70) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma eq1 (v : Fin 6 → ℝ) (y x : ℝ) :
    evalAt (progs 0).eq ((progs 0).eqOut 1) v y x
      = KAJ y x (1 - y - x) (v 4) (v 1) ((v 2) - (1 - y - x)) ((v 0) + (1 - y - x)) - (v 4) := by
  refine Eq.trans (b :=
    let t8 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t9 : ℝ := t8 - y
    let t10 : ℝ := t9 - x
    let t11 : ℝ := v 2 - t10
    let t12 : ℝ := v 0 + t10
    let t14 : ℝ := v 1 + t10
    let t15 : ℝ := ((2 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t16 : ℝ := (t15) * (y)
    let t17 : ℝ := (t16)⁻¹
    let t18 : ℝ := (t8) * (t17)
    let t22 : ℝ := t11 - v 1
    let t23 : ℝ := (t18) * (t22)
    let t24 : ℝ := Real.exp (t23)
    let t25 : ℝ := (y)⁻¹
    let t26 : ℝ := (v 4) * (t25)
    let t27 : ℝ := t11 + t10
    let t28 : ℝ := J 0 2 (t18) (t22) (t27)
    let t29 : ℝ := (t26) * (t28)
    let t30 : ℝ := t24 - t29
    let t44 : ℝ := t30 - t8
    let t45 : ℝ := (t16) * (t44)
    let t46 : ℝ := (t15) * (v 4)
    let t47 : ℝ := (t14)⁻¹
    let t48 : ℝ := (t8) * (t47)
    let t49 : ℝ := (t27)⁻¹
    let t50 : ℝ := (t8) * (t49)
    let t51 : ℝ := t48 - t50
    let t52 : ℝ := (t46) * (t51)
    let t53 : ℝ := t45 + t52
    let t54 : ℝ := v 1 - t12
    let t55 : ℝ := (t15) * (t10)
    let t56 : ℝ := t54 + t55
    let t57 : ℝ := t56 + t53
    let t58 : ℝ := t12 - t11
    let t59 : ℝ := (t30) * (t58)
    let t60 : ℝ := t57 + t59
    let t61 : ℝ := t12 - t10
    let t62 : ℝ := (x) * (t30)
    let t63 : ℝ := y + t62
    let t64 : ℝ := (t15)⁻¹
    let t65 : ℝ := (t60) * (t64)
    let t66 : ℝ := t63 + t65
    let t67 : ℝ := (t61) * (t66)
    let t71 : ℝ := t67 - v 4
    t71) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma eq2 (v : Fin 6 → ℝ) (y x : ℝ) :
    evalAt (progs 0).eq ((progs 0).eqOut 2) v y x
      = KBJ y x (1 - y - x) (v 4) (v 1) ((v 2) - (1 - y - x)) ((v 0) + (1 - y - x)) (v 3) - (v 4) := by
  refine Eq.trans (b :=
    let t8 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t9 : ℝ := t8 - y
    let t10 : ℝ := t9 - x
    let t11 : ℝ := v 2 - t10
    let t12 : ℝ := v 0 + t10
    let t13 : ℝ := v 3 - t10
    let t15 : ℝ := ((2 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t16 : ℝ := (t15) * (y)
    let t17 : ℝ := (t16)⁻¹
    let t18 : ℝ := (t8) * (t17)
    let t19 : ℝ := (t15) * (x)
    let t20 : ℝ := (t19)⁻¹
    let t21 : ℝ := (t8) * (t20)
    let t22 : ℝ := t11 - v 1
    let t23 : ℝ := (t18) * (t22)
    let t24 : ℝ := Real.exp (t23)
    let t25 : ℝ := (y)⁻¹
    let t26 : ℝ := (v 4) * (t25)
    let t27 : ℝ := t11 + t10
    let t28 : ℝ := J 0 2 (t18) (t22) (t27)
    let t29 : ℝ := (t26) * (t28)
    let t30 : ℝ := t24 - t29
    let t31 : ℝ := v 3 - t12
    let t32 : ℝ := (t21) * (t31)
    let t33 : ℝ := ((0 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t34 : ℝ := t33 - t32
    let t35 : ℝ := Real.exp (t34)
    let t36 : ℝ := t8 - t30
    let t37 : ℝ := (t35) * (t36)
    let t38 : ℝ := (x)⁻¹
    let t39 : ℝ := (v 4) * (t38)
    let t40 : ℝ := t33 - t21
    let t41 : ℝ := J 0 2 (t40) (t31) (t13)
    let t42 : ℝ := (t39) * (t41)
    let t43 : ℝ := t37 + t42
    let t46 : ℝ := (t15) * (v 4)
    let t58 : ℝ := t12 - t11
    let t59 : ℝ := (t30) * (t58)
    let t61 : ℝ := t12 - t10
    let t64 : ℝ := (t15)⁻¹
    let t72 : ℝ := (t61)⁻¹
    let t73 : ℝ := (t8) * (t72)
    let t74 : ℝ := (t13)⁻¹
    let t75 : ℝ := (t8) * (t74)
    let t76 : ℝ := t73 - t75
    let t77 : ℝ := (t46) * (t76)
    let t78 : ℝ := t43 - t36
    let t79 : ℝ := (t19) * (t78)
    let t80 : ℝ := t77 - t79
    let t81 : ℝ := t31 - t80
    let t82 : ℝ := t59 + t81
    let t83 : ℝ := (y) * (t30)
    let t84 : ℝ := (t82) * (t64)
    let t85 : ℝ := t83 + t84
    let t86 : ℝ := (t27) * (t85)
    let t87 : ℝ := t86 - v 4
    t87) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma eq3 (v : Fin 6 → ℝ) (y x : ℝ) :
    evalAt (progs 0).eq ((progs 0).eqOut 3) v y x
      = (sJ x (1 - y - x) (v 5) (v 0) ((v 3) - (1 - y - x))) * ((((v 3) - (1 - y - x)) + (1 - y - x)) * (((v 3) - (1 - y - x)) + (1 - y - x))) - 2 * (v 5) := by
  refine Eq.trans (b :=
    let t8 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t9 : ℝ := t8 - y
    let t10 : ℝ := t9 - x
    let t13 : ℝ := v 3 - t10
    let t15 : ℝ := ((2 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t19 : ℝ := (t15) * (x)
    let t20 : ℝ := (t19)⁻¹
    let t21 : ℝ := (t8) * (t20)
    let t38 : ℝ := (x)⁻¹
    let t88 : ℝ := t13 - v 0
    let t89 : ℝ := (t21) * (t88)
    let t90 : ℝ := Real.exp (t89)
    let t91 : ℝ := (v 5) * (t38)
    let t92 : ℝ := t13 + t10
    let t93 : ℝ := J 0 2 (t21) (t88) (t92)
    let t94 : ℝ := (t91) * (t93)
    let t95 : ℝ := t90 - t94
    let t109 : ℝ := (t15) * (v 5)
    let t129 : ℝ := (t92) * (t92)
    let t130 : ℝ := (t95) * (t129)
    let t131 : ℝ := t130 - t109
    t131) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma eq4 (v : Fin 6 → ℝ) (y x : ℝ) :
    evalAt (progs 0).eq ((progs 0).eqOut 4) v y x
      = KAJ x y (1 - y - x) (v 5) (v 0) ((v 3) - (1 - y - x)) ((v 1) + (1 - y - x)) - (v 5) := by
  refine Eq.trans (b :=
    let t8 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t9 : ℝ := t8 - y
    let t10 : ℝ := t9 - x
    let t12 : ℝ := v 0 + t10
    let t13 : ℝ := v 3 - t10
    let t14 : ℝ := v 1 + t10
    let t15 : ℝ := ((2 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t19 : ℝ := (t15) * (x)
    let t20 : ℝ := (t19)⁻¹
    let t21 : ℝ := (t8) * (t20)
    let t38 : ℝ := (x)⁻¹
    let t55 : ℝ := (t15) * (t10)
    let t64 : ℝ := (t15)⁻¹
    let t88 : ℝ := t13 - v 0
    let t89 : ℝ := (t21) * (t88)
    let t90 : ℝ := Real.exp (t89)
    let t91 : ℝ := (v 5) * (t38)
    let t92 : ℝ := t13 + t10
    let t93 : ℝ := J 0 2 (t21) (t88) (t92)
    let t94 : ℝ := (t91) * (t93)
    let t95 : ℝ := t90 - t94
    let t107 : ℝ := t95 - t8
    let t108 : ℝ := (t19) * (t107)
    let t109 : ℝ := (t15) * (v 5)
    let t110 : ℝ := (t12)⁻¹
    let t111 : ℝ := (t8) * (t110)
    let t112 : ℝ := (t92)⁻¹
    let t113 : ℝ := (t8) * (t112)
    let t114 : ℝ := t111 - t113
    let t115 : ℝ := (t109) * (t114)
    let t116 : ℝ := t108 + t115
    let t117 : ℝ := v 0 - t14
    let t118 : ℝ := t117 + t55
    let t119 : ℝ := t118 + t116
    let t120 : ℝ := t14 - t13
    let t121 : ℝ := (t95) * (t120)
    let t122 : ℝ := t119 + t121
    let t123 : ℝ := t14 - t10
    let t124 : ℝ := (y) * (t95)
    let t125 : ℝ := x + t124
    let t126 : ℝ := (t122) * (t64)
    let t127 : ℝ := t125 + t126
    let t128 : ℝ := (t123) * (t127)
    let t132 : ℝ := t128 - v 5
    t132) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma eq5 (v : Fin 6 → ℝ) (y x : ℝ) :
    evalAt (progs 0).eq ((progs 0).eqOut 5) v y x
      = KBJ x y (1 - y - x) (v 5) (v 0) ((v 3) - (1 - y - x)) ((v 1) + (1 - y - x)) (v 2) - (v 5) := by
  refine Eq.trans (b :=
    let t8 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t9 : ℝ := t8 - y
    let t10 : ℝ := t9 - x
    let t11 : ℝ := v 2 - t10
    let t13 : ℝ := v 3 - t10
    let t14 : ℝ := v 1 + t10
    let t15 : ℝ := ((2 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t16 : ℝ := (t15) * (y)
    let t17 : ℝ := (t16)⁻¹
    let t18 : ℝ := (t8) * (t17)
    let t19 : ℝ := (t15) * (x)
    let t20 : ℝ := (t19)⁻¹
    let t21 : ℝ := (t8) * (t20)
    let t25 : ℝ := (y)⁻¹
    let t33 : ℝ := ((0 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t38 : ℝ := (x)⁻¹
    let t64 : ℝ := (t15)⁻¹
    let t88 : ℝ := t13 - v 0
    let t89 : ℝ := (t21) * (t88)
    let t90 : ℝ := Real.exp (t89)
    let t91 : ℝ := (v 5) * (t38)
    let t92 : ℝ := t13 + t10
    let t93 : ℝ := J 0 2 (t21) (t88) (t92)
    let t94 : ℝ := (t91) * (t93)
    let t95 : ℝ := t90 - t94
    let t96 : ℝ := v 2 - t14
    let t97 : ℝ := (t18) * (t96)
    let t98 : ℝ := t33 - t97
    let t99 : ℝ := Real.exp (t98)
    let t100 : ℝ := t8 - t95
    let t101 : ℝ := (t99) * (t100)
    let t102 : ℝ := (v 5) * (t25)
    let t103 : ℝ := t33 - t18
    let t104 : ℝ := J 0 2 (t103) (t96) (t11)
    let t105 : ℝ := (t102) * (t104)
    let t106 : ℝ := t101 + t105
    let t109 : ℝ := (t15) * (v 5)
    let t120 : ℝ := t14 - t13
    let t121 : ℝ := (t95) * (t120)
    let t123 : ℝ := t14 - t10
    let t133 : ℝ := (t123)⁻¹
    let t134 : ℝ := (t8) * (t133)
    let t135 : ℝ := (t11)⁻¹
    let t136 : ℝ := (t8) * (t135)
    let t137 : ℝ := t134 - t136
    let t138 : ℝ := (t109) * (t137)
    let t139 : ℝ := t106 - t100
    let t140 : ℝ := (t16) * (t139)
    let t141 : ℝ := t138 - t140
    let t142 : ℝ := t96 - t141
    let t143 : ℝ := t121 + t142
    let t144 : ℝ := (x) * (t95)
    let t145 : ℝ := (t143) * (t64)
    let t146 : ℝ := t144 + t145
    let t147 : ℝ := (t92) * (t146)
    let t148 : ℝ := t147 - v 5
    t148) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c0 (v : Fin 6 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 6 v y x
      = y := by
  refine Eq.trans (b :=
    y) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c1 (v : Fin 6 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 7 v y x
      = x := by
  refine Eq.trans (b :=
    x) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c2 (v : Fin 6 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 10 v y x
      = (1 - y - x) := by
  refine Eq.trans (b :=
    let t8 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t9 : ℝ := t8 - y
    let t10 : ℝ := t9 - x
    t10) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c3 (v : Fin 6 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 12 v y x
      = estar - (v 4) := by
  refine Eq.trans (b :=
    let t11 : ℝ := ((493067 : Int) : ℝ) / ((1000000 : Int) : ℝ)
    let t12 : ℝ := t11 - v 4
    t12) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c4 (v : Fin 6 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 4 v y x
      = (v 4) := by
  refine Eq.trans (b :=
    v 4) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c5 (v : Fin 6 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 1 v y x
      = (v 1) := by
  refine Eq.trans (b :=
    v 1) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c6 (v : Fin 6 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 24 v y x
      = ((v 2) - (1 - y - x)) - (v 1) := by
  refine Eq.trans (b :=
    let t8 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t9 : ℝ := t8 - y
    let t10 : ℝ := t9 - x
    let t13 : ℝ := v 2 - t10
    let t24 : ℝ := t13 - v 1
    t24) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c7 (v : Fin 6 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 60 v y x
      = ((v 0) + (1 - y - x)) - ((v 2) - (1 - y - x)) := by
  refine Eq.trans (b :=
    let t8 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t9 : ℝ := t8 - y
    let t10 : ℝ := t9 - x
    let t13 : ℝ := v 2 - t10
    let t14 : ℝ := v 0 + t10
    let t60 : ℝ := t14 - t13
    t60) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c8 (v : Fin 6 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 33 v y x
      = (v 3) - ((v 0) + (1 - y - x)) := by
  refine Eq.trans (b :=
    let t8 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t9 : ℝ := t8 - y
    let t10 : ℝ := t9 - x
    let t14 : ℝ := v 0 + t10
    let t33 : ℝ := v 3 - t14
    t33) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c9 (v : Fin 6 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 63 v y x
      = ((v 0) + (1 - y - x)) - (1 - y - x) := by
  refine Eq.trans (b :=
    let t8 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t9 : ℝ := t8 - y
    let t10 : ℝ := t9 - x
    let t14 : ℝ := v 0 + t10
    let t63 : ℝ := t14 - t10
    t63) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c10 (v : Fin 6 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 73 v y x
      = 2 * (1 - y - x) - ((v 3) - (v 1)) := by
  refine Eq.trans (b :=
    let t8 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t9 : ℝ := t8 - y
    let t10 : ℝ := t9 - x
    let t17 : ℝ := ((2 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t57 : ℝ := (t17) * (t10)
    let t72 : ℝ := v 3 - v 1
    let t73 : ℝ := t57 - t72
    t73) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c11 (v : Fin 6 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 75 v y x
      = 2 * (1 - y - x) - ((v 3) - ((v 2) - (1 - y - x))) := by
  refine Eq.trans (b :=
    let t8 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t9 : ℝ := t8 - y
    let t10 : ℝ := t9 - x
    let t13 : ℝ := v 2 - t10
    let t17 : ℝ := ((2 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t57 : ℝ := (t17) * (t10)
    let t74 : ℝ := v 3 - t13
    let t75 : ℝ := t57 - t74
    t75) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c12 (v : Fin 6 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 77 v y x
      = 3 - (v 3) := by
  refine Eq.trans (b :=
    let t76 : ℝ := ((3 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t77 : ℝ := t76 - v 3
    t77) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c13 (v : Fin 6 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 80 v y x
      = 2 * (v 4) - (FbJ x (1 - y - x) (v 4) (sJ y (1 - y - x) (v 4) (v 1) ((v 2) - (1 - y - x))) ((v 0) + (1 - y - x)) (v 3)) * (((v 3) - (1 - y - x)) * ((v 3) - (1 - y - x))) := by
  refine Eq.trans (b :=
    let t8 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t9 : ℝ := t8 - y
    let t10 : ℝ := t9 - x
    let t13 : ℝ := v 2 - t10
    let t14 : ℝ := v 0 + t10
    let t15 : ℝ := v 3 - t10
    let t17 : ℝ := ((2 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t18 : ℝ := (t17) * (y)
    let t19 : ℝ := (t18)⁻¹
    let t20 : ℝ := (t8) * (t19)
    let t21 : ℝ := (t17) * (x)
    let t22 : ℝ := (t21)⁻¹
    let t23 : ℝ := (t8) * (t22)
    let t24 : ℝ := t13 - v 1
    let t25 : ℝ := (t20) * (t24)
    let t26 : ℝ := Real.exp (t25)
    let t27 : ℝ := (y)⁻¹
    let t28 : ℝ := (v 4) * (t27)
    let t29 : ℝ := t13 + t10
    let t30 : ℝ := J 0 2 (t20) (t24) (t29)
    let t31 : ℝ := (t28) * (t30)
    let t32 : ℝ := t26 - t31
    let t33 : ℝ := v 3 - t14
    let t34 : ℝ := (t23) * (t33)
    let t35 : ℝ := ((0 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t36 : ℝ := t35 - t34
    let t37 : ℝ := Real.exp (t36)
    let t38 : ℝ := t8 - t32
    let t39 : ℝ := (t37) * (t38)
    let t40 : ℝ := (x)⁻¹
    let t41 : ℝ := (v 4) * (t40)
    let t42 : ℝ := t35 - t23
    let t43 : ℝ := J 0 2 (t42) (t33) (t15)
    let t44 : ℝ := (t41) * (t43)
    let t45 : ℝ := t39 + t44
    let t48 : ℝ := (t17) * (v 4)
    let t78 : ℝ := (t15) * (t15)
    let t79 : ℝ := (t45) * (t78)
    let t80 : ℝ := t48 - t79
    t80) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c14 (v : Fin 6 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 71 v y x
      = (y + x * (sJ y (1 - y - x) (v 4) (v 1) ((v 2) - (1 - y - x))) + (1 - y - x) * (sJ y (1 - y - x) (v 4) (v 1) ((v 2) - (1 - y - x)))) := by
  refine Eq.trans (b :=
    let t8 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t9 : ℝ := t8 - y
    let t10 : ℝ := t9 - x
    let t13 : ℝ := v 2 - t10
    let t17 : ℝ := ((2 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t18 : ℝ := (t17) * (y)
    let t19 : ℝ := (t18)⁻¹
    let t20 : ℝ := (t8) * (t19)
    let t24 : ℝ := t13 - v 1
    let t25 : ℝ := (t20) * (t24)
    let t26 : ℝ := Real.exp (t25)
    let t27 : ℝ := (y)⁻¹
    let t28 : ℝ := (v 4) * (t27)
    let t29 : ℝ := t13 + t10
    let t30 : ℝ := J 0 2 (t20) (t24) (t29)
    let t31 : ℝ := (t28) * (t30)
    let t32 : ℝ := t26 - t31
    let t64 : ℝ := (x) * (t32)
    let t65 : ℝ := y + t64
    let t70 : ℝ := (t10) * (t32)
    let t71 : ℝ := t65 + t70
    t71) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c15 (v : Fin 6 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 90 v y x
      = (y + x * (sJ y (1 - y - x) (v 4) (v 1) ((v 2) - (1 - y - x))) + (1 - y - x) * (sJ y (1 - y - x) (v 4) (v 1) ((v 2) - (1 - y - x)))) - (((v 2) - (1 - y - x)) - (1 - y - x)) * (x * (v 4) / (y * (((v 1) + (1 - y - x)) * ((v 1) + (1 - y - x)))) + (1 - (sJ y (1 - y - x) (v 4) (v 1) ((v 2) - (1 - y - x)))) / 2) := by
  refine Eq.trans (b :=
    let t8 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t9 : ℝ := t8 - y
    let t10 : ℝ := t9 - x
    let t13 : ℝ := v 2 - t10
    let t16 : ℝ := v 1 + t10
    let t17 : ℝ := ((2 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t18 : ℝ := (t17) * (y)
    let t19 : ℝ := (t18)⁻¹
    let t20 : ℝ := (t8) * (t19)
    let t24 : ℝ := t13 - v 1
    let t25 : ℝ := (t20) * (t24)
    let t26 : ℝ := Real.exp (t25)
    let t27 : ℝ := (y)⁻¹
    let t28 : ℝ := (v 4) * (t27)
    let t29 : ℝ := t13 + t10
    let t30 : ℝ := J 0 2 (t20) (t24) (t29)
    let t31 : ℝ := (t28) * (t30)
    let t32 : ℝ := t26 - t31
    let t38 : ℝ := t8 - t32
    let t64 : ℝ := (x) * (t32)
    let t65 : ℝ := y + t64
    let t66 : ℝ := (t17)⁻¹
    let t70 : ℝ := (t10) * (t32)
    let t71 : ℝ := t65 + t70
    let t81 : ℝ := t13 - t10
    let t82 : ℝ := (x) * (v 4)
    let t83 : ℝ := (t16) * (t16)
    let t84 : ℝ := (y) * (t83)
    let t85 : ℝ := (t84)⁻¹
    let t86 : ℝ := (t82) * (t85)
    let t87 : ℝ := (t38) * (t66)
    let t88 : ℝ := t86 + t87
    let t89 : ℝ := (t81) * (t88)
    let t90 : ℝ := t71 - t89
    t90) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c16 (v : Fin 6 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 5 v y x
      = (v 5) := by
  refine Eq.trans (b :=
    v 5) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c17 (v : Fin 6 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 0 v y x
      = (v 0) := by
  refine Eq.trans (b :=
    v 0) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c18 (v : Fin 6 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 91 v y x
      = ((v 3) - (1 - y - x)) - (v 0) := by
  refine Eq.trans (b :=
    let t8 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t9 : ℝ := t8 - y
    let t10 : ℝ := t9 - x
    let t15 : ℝ := v 3 - t10
    let t91 : ℝ := t15 - v 0
    t91) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c19 (v : Fin 6 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 123 v y x
      = ((v 1) + (1 - y - x)) - ((v 3) - (1 - y - x)) := by
  refine Eq.trans (b :=
    let t8 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t9 : ℝ := t8 - y
    let t10 : ℝ := t9 - x
    let t15 : ℝ := v 3 - t10
    let t16 : ℝ := v 1 + t10
    let t123 : ℝ := t16 - t15
    t123) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c20 (v : Fin 6 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 99 v y x
      = (v 2) - ((v 1) + (1 - y - x)) := by
  refine Eq.trans (b :=
    let t8 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t9 : ℝ := t8 - y
    let t10 : ℝ := t9 - x
    let t16 : ℝ := v 1 + t10
    let t99 : ℝ := v 2 - t16
    t99) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c21 (v : Fin 6 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 126 v y x
      = ((v 1) + (1 - y - x)) - (1 - y - x) := by
  refine Eq.trans (b :=
    let t8 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t9 : ℝ := t8 - y
    let t10 : ℝ := t9 - x
    let t16 : ℝ := v 1 + t10
    let t126 : ℝ := t16 - t10
    t126) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c22 (v : Fin 6 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 135 v y x
      = 2 * (1 - y - x) - ((v 2) - (v 0)) := by
  refine Eq.trans (b :=
    let t8 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t9 : ℝ := t8 - y
    let t10 : ℝ := t9 - x
    let t17 : ℝ := ((2 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t57 : ℝ := (t17) * (t10)
    let t134 : ℝ := v 2 - v 0
    let t135 : ℝ := t57 - t134
    t135) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c23 (v : Fin 6 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 137 v y x
      = 2 * (1 - y - x) - ((v 2) - ((v 3) - (1 - y - x))) := by
  refine Eq.trans (b :=
    let t8 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t9 : ℝ := t8 - y
    let t10 : ℝ := t9 - x
    let t15 : ℝ := v 3 - t10
    let t17 : ℝ := ((2 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t57 : ℝ := (t17) * (t10)
    let t136 : ℝ := v 2 - t15
    let t137 : ℝ := t57 - t136
    t137) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c24 (v : Fin 6 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 138 v y x
      = 3 - (v 2) := by
  refine Eq.trans (b :=
    let t76 : ℝ := ((3 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t138 : ℝ := t76 - v 2
    t138) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c25 (v : Fin 6 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 141 v y x
      = 2 * (v 5) - (FbJ y (1 - y - x) (v 5) (sJ x (1 - y - x) (v 5) (v 0) ((v 3) - (1 - y - x))) ((v 1) + (1 - y - x)) (v 2)) * (((v 2) - (1 - y - x)) * ((v 2) - (1 - y - x))) := by
  refine Eq.trans (b :=
    let t8 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t9 : ℝ := t8 - y
    let t10 : ℝ := t9 - x
    let t13 : ℝ := v 2 - t10
    let t15 : ℝ := v 3 - t10
    let t16 : ℝ := v 1 + t10
    let t17 : ℝ := ((2 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t18 : ℝ := (t17) * (y)
    let t19 : ℝ := (t18)⁻¹
    let t20 : ℝ := (t8) * (t19)
    let t21 : ℝ := (t17) * (x)
    let t22 : ℝ := (t21)⁻¹
    let t23 : ℝ := (t8) * (t22)
    let t27 : ℝ := (y)⁻¹
    let t35 : ℝ := ((0 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t40 : ℝ := (x)⁻¹
    let t91 : ℝ := t15 - v 0
    let t92 : ℝ := (t23) * (t91)
    let t93 : ℝ := Real.exp (t92)
    let t94 : ℝ := (v 5) * (t40)
    let t95 : ℝ := t15 + t10
    let t96 : ℝ := J 0 2 (t23) (t91) (t95)
    let t97 : ℝ := (t94) * (t96)
    let t98 : ℝ := t93 - t97
    let t99 : ℝ := v 2 - t16
    let t100 : ℝ := (t20) * (t99)
    let t101 : ℝ := t35 - t100
    let t102 : ℝ := Real.exp (t101)
    let t103 : ℝ := t8 - t98
    let t104 : ℝ := (t102) * (t103)
    let t105 : ℝ := (v 5) * (t27)
    let t106 : ℝ := t35 - t20
    let t107 : ℝ := J 0 2 (t106) (t99) (t13)
    let t108 : ℝ := (t105) * (t107)
    let t109 : ℝ := t104 + t108
    let t112 : ℝ := (t17) * (v 5)
    let t139 : ℝ := (t13) * (t13)
    let t140 : ℝ := (t109) * (t139)
    let t141 : ℝ := t112 - t140
    t141) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c26 (v : Fin 6 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 133 v y x
      = (x + y * (sJ x (1 - y - x) (v 5) (v 0) ((v 3) - (1 - y - x))) + (1 - y - x) * (sJ x (1 - y - x) (v 5) (v 0) ((v 3) - (1 - y - x)))) := by
  refine Eq.trans (b :=
    let t8 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t9 : ℝ := t8 - y
    let t10 : ℝ := t9 - x
    let t15 : ℝ := v 3 - t10
    let t17 : ℝ := ((2 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t21 : ℝ := (t17) * (x)
    let t22 : ℝ := (t21)⁻¹
    let t23 : ℝ := (t8) * (t22)
    let t40 : ℝ := (x)⁻¹
    let t91 : ℝ := t15 - v 0
    let t92 : ℝ := (t23) * (t91)
    let t93 : ℝ := Real.exp (t92)
    let t94 : ℝ := (v 5) * (t40)
    let t95 : ℝ := t15 + t10
    let t96 : ℝ := J 0 2 (t23) (t91) (t95)
    let t97 : ℝ := (t94) * (t96)
    let t98 : ℝ := t93 - t97
    let t127 : ℝ := (y) * (t98)
    let t128 : ℝ := x + t127
    let t132 : ℝ := (t10) * (t98)
    let t133 : ℝ := t128 + t132
    t133) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c27 (v : Fin 6 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 151 v y x
      = (x + y * (sJ x (1 - y - x) (v 5) (v 0) ((v 3) - (1 - y - x))) + (1 - y - x) * (sJ x (1 - y - x) (v 5) (v 0) ((v 3) - (1 - y - x)))) - (((v 3) - (1 - y - x)) - (1 - y - x)) * (y * (v 5) / (x * (((v 0) + (1 - y - x)) * ((v 0) + (1 - y - x)))) + (1 - (sJ x (1 - y - x) (v 5) (v 0) ((v 3) - (1 - y - x)))) / 2) := by
  refine Eq.trans (b :=
    let t8 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t9 : ℝ := t8 - y
    let t10 : ℝ := t9 - x
    let t14 : ℝ := v 0 + t10
    let t15 : ℝ := v 3 - t10
    let t17 : ℝ := ((2 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t21 : ℝ := (t17) * (x)
    let t22 : ℝ := (t21)⁻¹
    let t23 : ℝ := (t8) * (t22)
    let t40 : ℝ := (x)⁻¹
    let t66 : ℝ := (t17)⁻¹
    let t91 : ℝ := t15 - v 0
    let t92 : ℝ := (t23) * (t91)
    let t93 : ℝ := Real.exp (t92)
    let t94 : ℝ := (v 5) * (t40)
    let t95 : ℝ := t15 + t10
    let t96 : ℝ := J 0 2 (t23) (t91) (t95)
    let t97 : ℝ := (t94) * (t96)
    let t98 : ℝ := t93 - t97
    let t103 : ℝ := t8 - t98
    let t127 : ℝ := (y) * (t98)
    let t128 : ℝ := x + t127
    let t132 : ℝ := (t10) * (t98)
    let t133 : ℝ := t128 + t132
    let t142 : ℝ := t15 - t10
    let t143 : ℝ := (y) * (v 5)
    let t144 : ℝ := (t14) * (t14)
    let t145 : ℝ := (x) * (t144)
    let t146 : ℝ := (t145)⁻¹
    let t147 : ℝ := (t143) * (t146)
    let t148 : ℝ := (t103) * (t66)
    let t149 : ℝ := t147 + t148
    let t150 : ℝ := (t142) * (t149)
    let t151 : ℝ := t133 - t150
    t151) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma iii0 (v : Fin 6 → ℝ) (y x u : ℝ) :
    (rrun (progs 0).iii (List.ofFn (Fin.snoc (snoc2 v y x) u))).getD 104 0
      = phiJ y x (1 - y - x) (v 4) (v 3) (FbJ x (1 - y - x) (v 4) (sJ y (1 - y - x) (v 4) (v 1) ((v 2) - (1 - y - x))) ((v 0) + (1 - y - x)) (v 3)) (((v 0) + (1 - y - x)) + (u * ((v 3) - ((v 0) + (1 - y - x))))) (fJ x (1 - y - x) (v 4) (1 - (sJ y (1 - y - x) (v 4) (v 1) ((v 2) - (1 - y - x)))) (u * ((v 3) - ((v 0) + (1 - y - x)))) (((v 0) + (1 - y - x)) + (u * ((v 3) - ((v 0) + (1 - y - x)))))) := by
  refine Eq.trans (b :=
    let t9 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t10 : ℝ := t9 - y
    let t11 : ℝ := t10 - x
    let t12 : ℝ := v 2 - t11
    let t13 : ℝ := v 0 + t11
    let t14 : ℝ := v 3 - t11
    let t16 : ℝ := ((2 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t17 : ℝ := (t16) * (y)
    let t18 : ℝ := (t17)⁻¹
    let t19 : ℝ := (t9) * (t18)
    let t20 : ℝ := (t16) * (x)
    let t21 : ℝ := (t20)⁻¹
    let t22 : ℝ := (t9) * (t21)
    let t23 : ℝ := t12 - v 1
    let t24 : ℝ := (t19) * (t23)
    let t25 : ℝ := Real.exp (t24)
    let t26 : ℝ := (y)⁻¹
    let t27 : ℝ := (v 4) * (t26)
    let t28 : ℝ := t12 + t11
    let t29 : ℝ := J 0 2 (t19) (t23) (t28)
    let t30 : ℝ := (t27) * (t29)
    let t31 : ℝ := t25 - t30
    let t32 : ℝ := v 3 - t13
    let t33 : ℝ := (t22) * (t32)
    let t34 : ℝ := ((0 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t35 : ℝ := t34 - t33
    let t36 : ℝ := Real.exp (t35)
    let t37 : ℝ := t9 - t31
    let t38 : ℝ := (t36) * (t37)
    let t39 : ℝ := (x)⁻¹
    let t40 : ℝ := (v 4) * (t39)
    let t41 : ℝ := t34 - t22
    let t42 : ℝ := J 0 2 (t41) (t32) (t14)
    let t43 : ℝ := (t40) * (t42)
    let t44 : ℝ := t38 + t43
    let t56 : ℝ := (t16) * (t11)
    let t65 : ℝ := (t16)⁻¹
    let t69 : ℝ := (u) * (t32)
    let t70 : ℝ := t13 + t69
    let t71 : ℝ := (t22) * (t69)
    let t72 : ℝ := t34 - t71
    let t73 : ℝ := Real.exp (t72)
    let t74 : ℝ := (t73) * (t37)
    let t75 : ℝ := t70 - t11
    let t76 : ℝ := J 0 2 (t41) (t69) (t75)
    let t77 : ℝ := (t40) * (t76)
    let t78 : ℝ := t74 + t77
    let t79 : ℝ := (t75)⁻¹
    let t80 : ℝ := (t9) * (t79)
    let t81 : ℝ := y + x
    let t82 : ℝ := t70 + t11
    let t83 : ℝ := (t82) * (t22)
    let t84 : ℝ := t9 - t83
    let t85 : ℝ := (t81) * (t84)
    let t86 : ℝ := (t78) * (t85)
    let t87 : ℝ := (v 4) * (t80)
    let t88 : ℝ := (t81) * (t39)
    let t89 : ℝ := (t56) * (y)
    let t90 : ℝ := (t89) * (t39)
    let t91 : ℝ := (t90) * (t80)
    let t92 : ℝ := t88 + t91
    let t93 : ℝ := (t87) * (t92)
    let t94 : ℝ := t86 + t93
    let t95 : ℝ := t94 + t70
    let t96 : ℝ := t11 - v 3
    let t97 : ℝ := (t96) * (t65)
    let t98 : ℝ := t95 + t97
    let t99 : ℝ := t98 - y
    let t100 : ℝ := (t14)⁻¹
    let t101 : ℝ := (v 4) * (t100)
    let t102 : ℝ := t99 - t101
    let t103 : ℝ := (x) * (t44)
    let t104 : ℝ := t102 - t103
    t104) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma iii1 (v : Fin 6 → ℝ) (y x u : ℝ) :
    (rrun (progs 0).iii (List.ofFn (Fin.snoc (snoc2 v y x) u))).getD 181 0
      = phiJ x y (1 - y - x) (v 5) (v 2) (FbJ y (1 - y - x) (v 5) (sJ x (1 - y - x) (v 5) (v 0) ((v 3) - (1 - y - x))) ((v 1) + (1 - y - x)) (v 2)) (((v 1) + (1 - y - x)) + (u * ((v 2) - ((v 1) + (1 - y - x))))) (fJ y (1 - y - x) (v 5) (1 - (sJ x (1 - y - x) (v 5) (v 0) ((v 3) - (1 - y - x)))) (u * ((v 2) - ((v 1) + (1 - y - x)))) (((v 1) + (1 - y - x)) + (u * ((v 2) - ((v 1) + (1 - y - x)))))) := by
  refine Eq.trans (b :=
    let t9 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t10 : ℝ := t9 - y
    let t11 : ℝ := t10 - x
    let t12 : ℝ := v 2 - t11
    let t14 : ℝ := v 3 - t11
    let t15 : ℝ := v 1 + t11
    let t16 : ℝ := ((2 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t17 : ℝ := (t16) * (y)
    let t18 : ℝ := (t17)⁻¹
    let t19 : ℝ := (t9) * (t18)
    let t20 : ℝ := (t16) * (x)
    let t21 : ℝ := (t20)⁻¹
    let t22 : ℝ := (t9) * (t21)
    let t26 : ℝ := (y)⁻¹
    let t34 : ℝ := ((0 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t39 : ℝ := (x)⁻¹
    let t56 : ℝ := (t16) * (t11)
    let t65 : ℝ := (t16)⁻¹
    let t105 : ℝ := t14 - v 0
    let t106 : ℝ := (t22) * (t105)
    let t107 : ℝ := Real.exp (t106)
    let t108 : ℝ := (v 5) * (t39)
    let t109 : ℝ := t14 + t11
    let t110 : ℝ := J 0 2 (t22) (t105) (t109)
    let t111 : ℝ := (t108) * (t110)
    let t112 : ℝ := t107 - t111
    let t113 : ℝ := v 2 - t15
    let t114 : ℝ := (t19) * (t113)
    let t115 : ℝ := t34 - t114
    let t116 : ℝ := Real.exp (t115)
    let t117 : ℝ := t9 - t112
    let t118 : ℝ := (t116) * (t117)
    let t119 : ℝ := (v 5) * (t26)
    let t120 : ℝ := t34 - t19
    let t121 : ℝ := J 0 2 (t120) (t113) (t12)
    let t122 : ℝ := (t119) * (t121)
    let t123 : ℝ := t118 + t122
    let t146 : ℝ := (u) * (t113)
    let t147 : ℝ := t15 + t146
    let t148 : ℝ := (t19) * (t146)
    let t149 : ℝ := t34 - t148
    let t150 : ℝ := Real.exp (t149)
    let t151 : ℝ := (t150) * (t117)
    let t152 : ℝ := t147 - t11
    let t153 : ℝ := J 0 2 (t120) (t146) (t152)
    let t154 : ℝ := (t119) * (t153)
    let t155 : ℝ := t151 + t154
    let t156 : ℝ := (t152)⁻¹
    let t157 : ℝ := (t9) * (t156)
    let t158 : ℝ := x + y
    let t159 : ℝ := t147 + t11
    let t160 : ℝ := (t159) * (t19)
    let t161 : ℝ := t9 - t160
    let t162 : ℝ := (t158) * (t161)
    let t163 : ℝ := (t155) * (t162)
    let t164 : ℝ := (v 5) * (t157)
    let t165 : ℝ := (t158) * (t26)
    let t166 : ℝ := (t56) * (x)
    let t167 : ℝ := (t166) * (t26)
    let t168 : ℝ := (t167) * (t157)
    let t169 : ℝ := t165 + t168
    let t170 : ℝ := (t164) * (t169)
    let t171 : ℝ := t163 + t170
    let t172 : ℝ := t171 + t147
    let t173 : ℝ := t11 - v 2
    let t174 : ℝ := (t173) * (t65)
    let t175 : ℝ := t172 + t174
    let t176 : ℝ := t175 - x
    let t177 : ℝ := (t12)⁻¹
    let t178 : ℝ := (v 5) * (t177)
    let t179 : ℝ := t176 - t178
    let t180 : ℝ := (y) * (t123)
    let t181 : ℝ := t179 - t180
    t181) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

-- stop the elaborator from evaluating the programs while it matches statements
attribute [local irreducible] IA.evalAt IA.rrun IA.J

/-- One box of type T1c: `checkBox` implies that for every deviator position `y` and rival position
`x` in the box there is a price equilibrium in which the deviator earns at most `estar`. -/
theorem box (N : Nat) (B : BoxData 6) (hbox : checkBox (progs N) B = true) (y x : ℝ)
    (hy : |y - (B.y0 : ℝ) / S| ≤ (B.hy : ℝ) / S) (hx : |x - (B.x0 : ℝ) / S| ≤ (B.hx : ℝ) / S) :
    Good y x := by
  obtain ⟨v, heq, hcond, hiii⟩ := checkBox_sound (progs N) B hbox y x hy hx
  have e0 := (eq0 v y x).symm.trans (heq 0)
  have e1 := (eq1 v y x).symm.trans (heq 1)
  have e2 := (eq2 v y x).symm.trans (heq 2)
  have e3 := (eq3 v y x).symm.trans (heq 3)
  have e4 := (eq4 v y x).symm.trans (heq 4)
  have e5 := (eq5 v y x).symm.trans (heq 5)
  have p0 := lt_of_lt_of_eq (hcond 6 (by simp [progs])) (c0 v y x)
  have p1 := lt_of_lt_of_eq (hcond 7 (by simp [progs])) (c1 v y x)
  have p2 := lt_of_lt_of_eq (hcond 10 (by simp [progs])) (c2 v y x)
  have p3 := lt_of_lt_of_eq (hcond 12 (by simp [progs])) (c3 v y x)
  have p4 := lt_of_lt_of_eq (hcond 4 (by simp [progs])) (c4 v y x)
  have p5 := lt_of_lt_of_eq (hcond 1 (by simp [progs])) (c5 v y x)
  have p6 := lt_of_lt_of_eq (hcond 24 (by simp [progs])) (c6 v y x)
  have p7 := lt_of_lt_of_eq (hcond 60 (by simp [progs])) (c7 v y x)
  have p8 := lt_of_lt_of_eq (hcond 33 (by simp [progs])) (c8 v y x)
  have p9 := lt_of_lt_of_eq (hcond 63 (by simp [progs])) (c9 v y x)
  have p10 := lt_of_lt_of_eq (hcond 73 (by simp [progs])) (c10 v y x)
  have p11 := lt_of_lt_of_eq (hcond 75 (by simp [progs])) (c11 v y x)
  have p12 := lt_of_lt_of_eq (hcond 77 (by simp [progs])) (c12 v y x)
  have p13 := lt_of_lt_of_eq (hcond 80 (by simp [progs])) (c13 v y x)
  have p14 := lt_of_lt_of_eq (hcond 71 (by simp [progs])) (c14 v y x)
  have p15 := lt_of_lt_of_eq (hcond 90 (by simp [progs])) (c15 v y x)
  have p16 := lt_of_lt_of_eq (hcond 5 (by simp [progs])) (c16 v y x)
  have p17 := lt_of_lt_of_eq (hcond 0 (by simp [progs])) (c17 v y x)
  have p18 := lt_of_lt_of_eq (hcond 91 (by simp [progs])) (c18 v y x)
  have p19 := lt_of_lt_of_eq (hcond 123 (by simp [progs])) (c19 v y x)
  have p20 := lt_of_lt_of_eq (hcond 99 (by simp [progs])) (c20 v y x)
  have p21 := lt_of_lt_of_eq (hcond 126 (by simp [progs])) (c21 v y x)
  have p22 := lt_of_lt_of_eq (hcond 135 (by simp [progs])) (c22 v y x)
  have p23 := lt_of_lt_of_eq (hcond 137 (by simp [progs])) (c23 v y x)
  have p24 := lt_of_lt_of_eq (hcond 138 (by simp [progs])) (c24 v y x)
  have p25 := lt_of_lt_of_eq (hcond 141 (by simp [progs])) (c25 v y x)
  have p26 := lt_of_lt_of_eq (hcond 133 (by simp [progs])) (c26 v y x)
  have p27 := lt_of_lt_of_eq (hcond 151 (by simp [progs])) (c27 v y x)
  have III1 := fun u (hu : u ∈ Icc (0:ℝ) 1) =>
    lt_of_lt_of_eq (hiii u hu 104 (by simp [progs])) (iii0 v y x u)
  have III2 := fun u (hu : u ∈ Icc (0:ℝ) 1) =>
    lt_of_lt_of_eq (hiii u hu 181 (by simp [progs])) (iii1 v y x u)
  have f1 : Facts y x (1 - y - x) (v 4) (v 1) ((v 2) - (1 - y - x)) ((v 0) + (1 - y - x)) (v 3) :=
    { hX := p0, hY := p1, hz := p2, hs := by ring, hE := p4, ha := p5, hac := p6, hcd := le_of_lt p7, hdb := p8, hai := p9, hgap := le_of_lt p10, hci := p11, hb3 := p12, densU := p13, densL := by linarith only [e0], gapEq := Or.inr e0, R := p14, II := p15, III := III1, eqA := e1, eqB := Or.inl e2 }
  have f2 : Facts x y (1 - y - x) (v 5) (v 0) ((v 3) - (1 - y - x)) ((v 1) + (1 - y - x)) (v 2) :=
    { hX := p1, hY := p0, hz := p2, hs := by ring, hE := p16, ha := p17, hac := p18, hcd := le_of_lt p19, hdb := p20, hai := p21, hgap := le_of_lt p22, hci := p23, hb3 := p24, densU := p25, densL := by linarith only [e3], gapEq := Or.inr e3, R := p26, II := p27, III := III2, eqA := e4, eqB := Or.inl e5 }
  exact good_of_sides f1.side f2.side (by ring) (by ring) p3

end Cert.T1c
#print axioms Cert.T1c.box
