import Link
open MeasureTheory Set

namespace Cert.T1b
open IA Hotelling Cert MeasureTheory Set
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

def progs (N : Nat) : Progs 5 where
  eq := [.rat 1 1,
    .sub 7 5,
    .sub 8 6,
    .rat 2 1,
    .mul 10 9,
    .add 0 11,
    .add 0 9,
    .sub 2 9,
    .add 1 9,
    .mul 10 5,
    .inv 16,
    .mul 7 17,
    .mul 10 6,
    .inv 19,
    .mul 7 20,
    .sub 13 1,
    .mul 18 22,
    .exp 23,
    .inv 5,
    .mul 3 25,
    .add 13 9,
    .int 18 22 27,
    .mul 26 28,
    .sub 24 29,
    .sub 2 13,
    .mul 21 31,
    .rat 0 1,
    .sub 33 32,
    .exp 34,
    .sub 7 30,
    .mul 35 36,
    .inv 6,
    .mul 3 38,
    .sub 33 21,
    .int 40 31 14,
    .mul 39 41,
    .add 37 42,
    .sub 30 7,
    .mul 16 44,
    .mul 10 3,
    .inv 15,
    .mul 7 47,
    .inv 27,
    .mul 7 49,
    .sub 48 50,
    .mul 46 51,
    .add 45 52,
    .sub 1 13,
    .add 54 11,
    .add 55 53,
    .sub 13 9,
    .mul 6 30,
    .add 5 58,
    .inv 10,
    .mul 56 60,
    .add 59 61,
    .mul 57 62,
    .sub 63 3,
    .inv 57,
    .mul 7 65,
    .inv 14,
    .mul 7 67,
    .sub 66 68,
    .mul 46 69,
    .sub 43 36,
    .mul 19 71,
    .sub 70 72,
    .sub 31 73,
    .mul 5 30,
    .mul 74 60,
    .add 75 76,
    .mul 27 77,
    .sub 78 3,
    .sub 14 0,
    .mul 21 80,
    .exp 81,
    .mul 4 38,
    .add 14 9,
    .int 21 80 84,
    .mul 83 85,
    .sub 82 86,
    .sub 12 15,
    .mul 18 88,
    .sub 33 89,
    .exp 90,
    .sub 7 87,
    .mul 91 92,
    .mul 4 25,
    .sub 33 18,
    .sub 12 9,
    .int 95 88 96,
    .mul 94 97,
    .add 93 98,
    .sub 87 7,
    .mul 19 100,
    .mul 10 4,
    .inv 13,
    .mul 7 103,
    .inv 84,
    .mul 7 105,
    .sub 104 106,
    .mul 102 107,
    .add 101 108,
    .sub 0 15,
    .add 110 11,
    .add 111 109,
    .sub 15 14,
    .mul 87 113,
    .add 112 114,
    .sub 15 9,
    .mul 5 87,
    .add 6 117,
    .mul 115 60,
    .add 118 119,
    .mul 116 120,
    .mul 84 84,
    .mul 87 122,
    .sub 123 102,
    .sub 99 7,
    .sub 121 4]
  eqOut := ![64, 79, 124, 125, 126]
  cond := [.rat 1 1,
    .sub 7 5,
    .sub 8 6,
    .rat 493067 1000000,
    .sub 10 3,
    .rat 2 1,
    .mul 12 9,
    .add 0 13,
    .add 0 9,
    .sub 2 9,
    .add 1 9,
    .mul 12 5,
    .inv 18,
    .mul 7 19,
    .mul 12 6,
    .inv 21,
    .mul 7 22,
    .sub 15 1,
    .mul 20 24,
    .exp 25,
    .inv 5,
    .mul 3 27,
    .add 15 9,
    .int 20 24 29,
    .mul 28 30,
    .sub 26 31,
    .sub 2 15,
    .mul 23 33,
    .rat 0 1,
    .sub 35 34,
    .exp 36,
    .sub 7 32,
    .mul 37 38,
    .inv 6,
    .mul 3 40,
    .sub 35 23,
    .int 42 33 16,
    .mul 41 43,
    .add 39 44,
    .sub 32 7,
    .mul 18 46,
    .mul 12 3,
    .inv 17,
    .mul 7 49,
    .inv 29,
    .mul 7 51,
    .sub 50 52,
    .mul 48 53,
    .add 47 54,
    .sub 1 15,
    .add 56 13,
    .add 57 55,
    .sub 15 9,
    .mul 6 32,
    .add 5 60,
    .inv 12,
    .mul 58 62,
    .add 61 63,
    .mul 59 64,
    .mul 9 32,
    .add 61 66,
    .sub 2 1,
    .sub 13 68,
    .sub 13 33,
    .rat 3 1,
    .sub 71 2,
    .mul 16 16,
    .mul 45 73,
    .sub 48 74,
    .mul 29 29,
    .mul 32 76,
    .sub 48 77,
    .mul 6 3,
    .mul 17 17,
    .mul 5 80,
    .inv 81,
    .mul 79 82,
    .mul 38 62,
    .add 83 84,
    .mul 59 85,
    .sub 67 86,
    .sub 16 0,
    .mul 23 88,
    .exp 89,
    .mul 4 40,
    .add 16 9,
    .int 23 88 92,
    .mul 91 93,
    .sub 90 94,
    .sub 14 17,
    .mul 20 96,
    .sub 35 97,
    .exp 98,
    .sub 7 95,
    .mul 99 100,
    .mul 4 27,
    .sub 35 20,
    .sub 14 9,
    .int 103 96 104,
    .mul 102 105,
    .add 101 106,
    .sub 95 7,
    .mul 21 108,
    .mul 12 4,
    .inv 15,
    .mul 7 111,
    .inv 92,
    .mul 7 113,
    .sub 112 114,
    .mul 110 115,
    .add 109 116,
    .sub 0 17,
    .add 118 13,
    .add 119 117,
    .sub 17 16,
    .mul 95 121,
    .add 120 122,
    .sub 17 9,
    .mul 5 95,
    .add 6 125,
    .mul 123 62,
    .add 126 127,
    .mul 124 128,
    .mul 9 95,
    .add 126 130,
    .sub 14 16,
    .sub 13 132,
    .sub 71 14,
    .mul 104 104,
    .mul 107 135,
    .sub 110 136,
    .sub 16 9,
    .mul 5 4,
    .mul 15 15,
    .mul 6 140,
    .inv 141,
    .mul 139 142,
    .mul 100 62,
    .add 143 144,
    .mul 138 145,
    .sub 131 146]
  condOut := [5, 6, 9, 11, 3, 1, 24, 33, 59, 69, 70, 72, 75, 78, 67, 87, 4, 0, 88, 121, 96, 124, 133, 134, 137, 131, 147]
  iii := [.rat 1 1,
    .sub 8 5,
    .sub 9 6,
    .rat 2 1,
    .mul 11 10,
    .add 0 12,
    .add 0 10,
    .sub 2 10,
    .add 1 10,
    .mul 11 5,
    .inv 17,
    .mul 8 18,
    .mul 11 6,
    .inv 20,
    .mul 8 21,
    .sub 14 1,
    .mul 19 23,
    .exp 24,
    .inv 5,
    .mul 3 26,
    .add 14 10,
    .int 19 23 28,
    .mul 27 29,
    .sub 25 30,
    .sub 2 14,
    .mul 22 32,
    .rat 0 1,
    .sub 34 33,
    .exp 35,
    .sub 8 31,
    .mul 36 37,
    .inv 6,
    .mul 3 39,
    .sub 34 22,
    .int 41 32 15,
    .mul 40 42,
    .add 38 43,
    .sub 31 8,
    .mul 17 45,
    .mul 11 3,
    .inv 16,
    .mul 8 48,
    .inv 28,
    .mul 8 50,
    .sub 49 51,
    .mul 47 52,
    .add 46 53,
    .sub 1 14,
    .add 55 12,
    .add 56 54,
    .sub 14 10,
    .mul 6 31,
    .add 5 59,
    .inv 11,
    .mul 57 61,
    .add 60 62,
    .mul 58 63,
    .mul 7 32,
    .add 14 65,
    .mul 22 65,
    .sub 34 67,
    .exp 68,
    .mul 69 37,
    .sub 66 10,
    .int 41 65 71,
    .mul 40 72,
    .add 70 73,
    .inv 71,
    .mul 8 75,
    .add 5 6,
    .add 66 10,
    .mul 78 22,
    .sub 8 79,
    .mul 77 80,
    .mul 74 81,
    .mul 3 76,
    .mul 77 39,
    .mul 12 5,
    .mul 85 39,
    .mul 86 76,
    .add 84 87,
    .mul 83 88,
    .add 82 89,
    .add 90 66,
    .sub 10 2,
    .mul 92 61,
    .add 91 93,
    .sub 94 5,
    .inv 15,
    .mul 3 96,
    .sub 95 97,
    .mul 6 44,
    .sub 98 99,
    .sub 15 0,
    .mul 22 101,
    .exp 102,
    .mul 4 39,
    .add 15 10,
    .int 22 101 105,
    .mul 104 106,
    .sub 103 107,
    .sub 13 16,
    .mul 19 109,
    .sub 34 110,
    .exp 111,
    .sub 8 108,
    .mul 112 113,
    .mul 4 26,
    .sub 34 19,
    .sub 13 10,
    .int 116 109 117,
    .mul 115 118,
    .add 114 119,
    .sub 108 8,
    .mul 20 121,
    .mul 11 4,
    .inv 14,
    .mul 8 124,
    .inv 105,
    .mul 8 126,
    .sub 125 127,
    .mul 123 128,
    .add 122 129,
    .sub 0 16,
    .add 131 12,
    .add 132 130,
    .sub 16 15,
    .mul 108 134,
    .add 133 135,
    .sub 16 10,
    .mul 5 108,
    .add 6 138,
    .mul 136 61,
    .add 139 140,
    .mul 137 141,
    .mul 7 109,
    .add 16 143,
    .mul 19 143,
    .sub 34 145,
    .exp 146,
    .mul 147 113,
    .sub 144 10,
    .int 116 143 149,
    .mul 115 150,
    .add 148 151,
    .inv 149,
    .mul 8 153,
    .add 6 5,
    .add 144 10,
    .mul 156 19,
    .sub 8 157,
    .mul 155 158,
    .mul 152 159,
    .mul 4 154,
    .mul 155 26,
    .mul 12 6,
    .mul 163 26,
    .mul 164 154,
    .add 162 165,
    .mul 161 166,
    .add 160 167,
    .add 168 144,
    .sub 10 13,
    .mul 170 61,
    .add 169 171,
    .sub 172 6,
    .inv 117,
    .mul 4 174,
    .sub 173 175,
    .mul 5 120,
    .sub 176 177]
  iiiOut := [100, 178]
  subs := N

lemma eq0 (v : Fin 5 → ℝ) (y x : ℝ) :
    evalAt (progs 0).eq ((progs 0).eqOut 0) v y x
      = KAJ y x (1 - y - x) (v 3) (v 1) ((v 0) + (1 - y - x)) ((v 0) + (1 - y - x)) - (v 3) := by
  refine Eq.trans (b :=
    let t7 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t8 : ℝ := t7 - y
    let t9 : ℝ := t8 - x
    let t10 : ℝ := ((2 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t11 : ℝ := (t10) * (t9)
    let t13 : ℝ := v 0 + t9
    let t15 : ℝ := v 1 + t9
    let t16 : ℝ := (t10) * (y)
    let t17 : ℝ := (t16)⁻¹
    let t18 : ℝ := (t7) * (t17)
    let t22 : ℝ := t13 - v 1
    let t23 : ℝ := (t18) * (t22)
    let t24 : ℝ := Real.exp (t23)
    let t25 : ℝ := (y)⁻¹
    let t26 : ℝ := (v 3) * (t25)
    let t27 : ℝ := t13 + t9
    let t28 : ℝ := J 0 2 (t18) (t22) (t27)
    let t29 : ℝ := (t26) * (t28)
    let t30 : ℝ := t24 - t29
    let t44 : ℝ := t30 - t7
    let t45 : ℝ := (t16) * (t44)
    let t46 : ℝ := (t10) * (v 3)
    let t47 : ℝ := (t15)⁻¹
    let t48 : ℝ := (t7) * (t47)
    let t49 : ℝ := (t27)⁻¹
    let t50 : ℝ := (t7) * (t49)
    let t51 : ℝ := t48 - t50
    let t52 : ℝ := (t46) * (t51)
    let t53 : ℝ := t45 + t52
    let t54 : ℝ := v 1 - t13
    let t55 : ℝ := t54 + t11
    let t56 : ℝ := t55 + t53
    let t57 : ℝ := t13 - t9
    let t58 : ℝ := (x) * (t30)
    let t59 : ℝ := y + t58
    let t60 : ℝ := (t10)⁻¹
    let t61 : ℝ := (t56) * (t60)
    let t62 : ℝ := t59 + t61
    let t63 : ℝ := (t57) * (t62)
    let t64 : ℝ := t63 - v 3
    t64) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma eq1 (v : Fin 5 → ℝ) (y x : ℝ) :
    evalAt (progs 0).eq ((progs 0).eqOut 1) v y x
      = KBJ y x (1 - y - x) (v 3) (v 1) ((v 0) + (1 - y - x)) ((v 0) + (1 - y - x)) (v 2) - (v 3) := by
  refine Eq.trans (b :=
    let t7 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t8 : ℝ := t7 - y
    let t9 : ℝ := t8 - x
    let t10 : ℝ := ((2 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t13 : ℝ := v 0 + t9
    let t14 : ℝ := v 2 - t9
    let t16 : ℝ := (t10) * (y)
    let t17 : ℝ := (t16)⁻¹
    let t18 : ℝ := (t7) * (t17)
    let t19 : ℝ := (t10) * (x)
    let t20 : ℝ := (t19)⁻¹
    let t21 : ℝ := (t7) * (t20)
    let t22 : ℝ := t13 - v 1
    let t23 : ℝ := (t18) * (t22)
    let t24 : ℝ := Real.exp (t23)
    let t25 : ℝ := (y)⁻¹
    let t26 : ℝ := (v 3) * (t25)
    let t27 : ℝ := t13 + t9
    let t28 : ℝ := J 0 2 (t18) (t22) (t27)
    let t29 : ℝ := (t26) * (t28)
    let t30 : ℝ := t24 - t29
    let t31 : ℝ := v 2 - t13
    let t32 : ℝ := (t21) * (t31)
    let t33 : ℝ := ((0 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t34 : ℝ := t33 - t32
    let t35 : ℝ := Real.exp (t34)
    let t36 : ℝ := t7 - t30
    let t37 : ℝ := (t35) * (t36)
    let t38 : ℝ := (x)⁻¹
    let t39 : ℝ := (v 3) * (t38)
    let t40 : ℝ := t33 - t21
    let t41 : ℝ := J 0 2 (t40) (t31) (t14)
    let t42 : ℝ := (t39) * (t41)
    let t43 : ℝ := t37 + t42
    let t46 : ℝ := (t10) * (v 3)
    let t57 : ℝ := t13 - t9
    let t60 : ℝ := (t10)⁻¹
    let t65 : ℝ := (t57)⁻¹
    let t66 : ℝ := (t7) * (t65)
    let t67 : ℝ := (t14)⁻¹
    let t68 : ℝ := (t7) * (t67)
    let t69 : ℝ := t66 - t68
    let t70 : ℝ := (t46) * (t69)
    let t71 : ℝ := t43 - t36
    let t72 : ℝ := (t19) * (t71)
    let t73 : ℝ := t70 - t72
    let t74 : ℝ := t31 - t73
    let t75 : ℝ := (y) * (t30)
    let t76 : ℝ := (t74) * (t60)
    let t77 : ℝ := t75 + t76
    let t78 : ℝ := (t27) * (t77)
    let t79 : ℝ := t78 - v 3
    t79) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma eq2 (v : Fin 5 → ℝ) (y x : ℝ) :
    evalAt (progs 0).eq ((progs 0).eqOut 2) v y x
      = (sJ x (1 - y - x) (v 4) (v 0) ((v 2) - (1 - y - x))) * ((((v 2) - (1 - y - x)) + (1 - y - x)) * (((v 2) - (1 - y - x)) + (1 - y - x))) - 2 * (v 4) := by
  refine Eq.trans (b :=
    let t7 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t8 : ℝ := t7 - y
    let t9 : ℝ := t8 - x
    let t10 : ℝ := ((2 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t14 : ℝ := v 2 - t9
    let t19 : ℝ := (t10) * (x)
    let t20 : ℝ := (t19)⁻¹
    let t21 : ℝ := (t7) * (t20)
    let t38 : ℝ := (x)⁻¹
    let t80 : ℝ := t14 - v 0
    let t81 : ℝ := (t21) * (t80)
    let t82 : ℝ := Real.exp (t81)
    let t83 : ℝ := (v 4) * (t38)
    let t84 : ℝ := t14 + t9
    let t85 : ℝ := J 0 2 (t21) (t80) (t84)
    let t86 : ℝ := (t83) * (t85)
    let t87 : ℝ := t82 - t86
    let t102 : ℝ := (t10) * (v 4)
    let t122 : ℝ := (t84) * (t84)
    let t123 : ℝ := (t87) * (t122)
    let t124 : ℝ := t123 - t102
    t124) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma eq3 (v : Fin 5 → ℝ) (y x : ℝ) :
    evalAt (progs 0).eq ((progs 0).eqOut 3) v y x
      = (FbJ y (1 - y - x) (v 4) (sJ x (1 - y - x) (v 4) (v 0) ((v 2) - (1 - y - x))) ((v 1) + (1 - y - x)) ((v 0) + 2 * (1 - y - x))) - 1 := by
  refine Eq.trans (b :=
    let t7 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t8 : ℝ := t7 - y
    let t9 : ℝ := t8 - x
    let t10 : ℝ := ((2 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t11 : ℝ := (t10) * (t9)
    let t12 : ℝ := v 0 + t11
    let t14 : ℝ := v 2 - t9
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
    let t80 : ℝ := t14 - v 0
    let t81 : ℝ := (t21) * (t80)
    let t82 : ℝ := Real.exp (t81)
    let t83 : ℝ := (v 4) * (t38)
    let t84 : ℝ := t14 + t9
    let t85 : ℝ := J 0 2 (t21) (t80) (t84)
    let t86 : ℝ := (t83) * (t85)
    let t87 : ℝ := t82 - t86
    let t88 : ℝ := t12 - t15
    let t89 : ℝ := (t18) * (t88)
    let t90 : ℝ := t33 - t89
    let t91 : ℝ := Real.exp (t90)
    let t92 : ℝ := t7 - t87
    let t93 : ℝ := (t91) * (t92)
    let t94 : ℝ := (v 4) * (t25)
    let t95 : ℝ := t33 - t18
    let t96 : ℝ := t12 - t9
    let t97 : ℝ := J 0 2 (t95) (t88) (t96)
    let t98 : ℝ := (t94) * (t97)
    let t99 : ℝ := t93 + t98
    let t125 : ℝ := t99 - t7
    t125) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma eq4 (v : Fin 5 → ℝ) (y x : ℝ) :
    evalAt (progs 0).eq ((progs 0).eqOut 4) v y x
      = KAJ x y (1 - y - x) (v 4) (v 0) ((v 2) - (1 - y - x)) ((v 1) + (1 - y - x)) - (v 4) := by
  refine Eq.trans (b :=
    let t7 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t8 : ℝ := t7 - y
    let t9 : ℝ := t8 - x
    let t10 : ℝ := ((2 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t11 : ℝ := (t10) * (t9)
    let t13 : ℝ := v 0 + t9
    let t14 : ℝ := v 2 - t9
    let t15 : ℝ := v 1 + t9
    let t19 : ℝ := (t10) * (x)
    let t20 : ℝ := (t19)⁻¹
    let t21 : ℝ := (t7) * (t20)
    let t38 : ℝ := (x)⁻¹
    let t60 : ℝ := (t10)⁻¹
    let t80 : ℝ := t14 - v 0
    let t81 : ℝ := (t21) * (t80)
    let t82 : ℝ := Real.exp (t81)
    let t83 : ℝ := (v 4) * (t38)
    let t84 : ℝ := t14 + t9
    let t85 : ℝ := J 0 2 (t21) (t80) (t84)
    let t86 : ℝ := (t83) * (t85)
    let t87 : ℝ := t82 - t86
    let t100 : ℝ := t87 - t7
    let t101 : ℝ := (t19) * (t100)
    let t102 : ℝ := (t10) * (v 4)
    let t103 : ℝ := (t13)⁻¹
    let t104 : ℝ := (t7) * (t103)
    let t105 : ℝ := (t84)⁻¹
    let t106 : ℝ := (t7) * (t105)
    let t107 : ℝ := t104 - t106
    let t108 : ℝ := (t102) * (t107)
    let t109 : ℝ := t101 + t108
    let t110 : ℝ := v 0 - t15
    let t111 : ℝ := t110 + t11
    let t112 : ℝ := t111 + t109
    let t113 : ℝ := t15 - t14
    let t114 : ℝ := (t87) * (t113)
    let t115 : ℝ := t112 + t114
    let t116 : ℝ := t15 - t9
    let t117 : ℝ := (y) * (t87)
    let t118 : ℝ := x + t117
    let t119 : ℝ := (t115) * (t60)
    let t120 : ℝ := t118 + t119
    let t121 : ℝ := (t116) * (t120)
    let t126 : ℝ := t121 - v 4
    t126) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c0 (v : Fin 5 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 5 v y x
      = y := by
  refine Eq.trans (b :=
    y) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c1 (v : Fin 5 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 6 v y x
      = x := by
  refine Eq.trans (b :=
    x) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c2 (v : Fin 5 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 9 v y x
      = (1 - y - x) := by
  refine Eq.trans (b :=
    let t7 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t8 : ℝ := t7 - y
    let t9 : ℝ := t8 - x
    t9) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c3 (v : Fin 5 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 11 v y x
      = estar - (v 3) := by
  refine Eq.trans (b :=
    let t10 : ℝ := ((493067 : Int) : ℝ) / ((1000000 : Int) : ℝ)
    let t11 : ℝ := t10 - v 3
    t11) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c4 (v : Fin 5 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 3 v y x
      = (v 3) := by
  refine Eq.trans (b :=
    v 3) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c5 (v : Fin 5 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 1 v y x
      = (v 1) := by
  refine Eq.trans (b :=
    v 1) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c6 (v : Fin 5 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 24 v y x
      = ((v 0) + (1 - y - x)) - (v 1) := by
  refine Eq.trans (b :=
    let t7 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t8 : ℝ := t7 - y
    let t9 : ℝ := t8 - x
    let t15 : ℝ := v 0 + t9
    let t24 : ℝ := t15 - v 1
    t24) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c7 (v : Fin 5 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 33 v y x
      = (v 2) - ((v 0) + (1 - y - x)) := by
  refine Eq.trans (b :=
    let t7 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t8 : ℝ := t7 - y
    let t9 : ℝ := t8 - x
    let t15 : ℝ := v 0 + t9
    let t33 : ℝ := v 2 - t15
    t33) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c8 (v : Fin 5 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 59 v y x
      = ((v 0) + (1 - y - x)) - (1 - y - x) := by
  refine Eq.trans (b :=
    let t7 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t8 : ℝ := t7 - y
    let t9 : ℝ := t8 - x
    let t15 : ℝ := v 0 + t9
    let t59 : ℝ := t15 - t9
    t59) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c9 (v : Fin 5 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 69 v y x
      = 2 * (1 - y - x) - ((v 2) - (v 1)) := by
  refine Eq.trans (b :=
    let t7 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t8 : ℝ := t7 - y
    let t9 : ℝ := t8 - x
    let t12 : ℝ := ((2 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t13 : ℝ := (t12) * (t9)
    let t68 : ℝ := v 2 - v 1
    let t69 : ℝ := t13 - t68
    t69) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c10 (v : Fin 5 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 70 v y x
      = 2 * (1 - y - x) - ((v 2) - ((v 0) + (1 - y - x))) := by
  refine Eq.trans (b :=
    let t7 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t8 : ℝ := t7 - y
    let t9 : ℝ := t8 - x
    let t12 : ℝ := ((2 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t13 : ℝ := (t12) * (t9)
    let t15 : ℝ := v 0 + t9
    let t33 : ℝ := v 2 - t15
    let t70 : ℝ := t13 - t33
    t70) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c11 (v : Fin 5 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 72 v y x
      = 3 - (v 2) := by
  refine Eq.trans (b :=
    let t71 : ℝ := ((3 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t72 : ℝ := t71 - v 2
    t72) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c12 (v : Fin 5 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 75 v y x
      = 2 * (v 3) - (FbJ x (1 - y - x) (v 3) (sJ y (1 - y - x) (v 3) (v 1) ((v 0) + (1 - y - x))) ((v 0) + (1 - y - x)) (v 2)) * (((v 2) - (1 - y - x)) * ((v 2) - (1 - y - x))) := by
  refine Eq.trans (b :=
    let t7 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t8 : ℝ := t7 - y
    let t9 : ℝ := t8 - x
    let t12 : ℝ := ((2 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t15 : ℝ := v 0 + t9
    let t16 : ℝ := v 2 - t9
    let t18 : ℝ := (t12) * (y)
    let t19 : ℝ := (t18)⁻¹
    let t20 : ℝ := (t7) * (t19)
    let t21 : ℝ := (t12) * (x)
    let t22 : ℝ := (t21)⁻¹
    let t23 : ℝ := (t7) * (t22)
    let t24 : ℝ := t15 - v 1
    let t25 : ℝ := (t20) * (t24)
    let t26 : ℝ := Real.exp (t25)
    let t27 : ℝ := (y)⁻¹
    let t28 : ℝ := (v 3) * (t27)
    let t29 : ℝ := t15 + t9
    let t30 : ℝ := J 0 2 (t20) (t24) (t29)
    let t31 : ℝ := (t28) * (t30)
    let t32 : ℝ := t26 - t31
    let t33 : ℝ := v 2 - t15
    let t34 : ℝ := (t23) * (t33)
    let t35 : ℝ := ((0 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t36 : ℝ := t35 - t34
    let t37 : ℝ := Real.exp (t36)
    let t38 : ℝ := t7 - t32
    let t39 : ℝ := (t37) * (t38)
    let t40 : ℝ := (x)⁻¹
    let t41 : ℝ := (v 3) * (t40)
    let t42 : ℝ := t35 - t23
    let t43 : ℝ := J 0 2 (t42) (t33) (t16)
    let t44 : ℝ := (t41) * (t43)
    let t45 : ℝ := t39 + t44
    let t48 : ℝ := (t12) * (v 3)
    let t73 : ℝ := (t16) * (t16)
    let t74 : ℝ := (t45) * (t73)
    let t75 : ℝ := t48 - t74
    t75) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c13 (v : Fin 5 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 78 v y x
      = 2 * (v 3) - (sJ y (1 - y - x) (v 3) (v 1) ((v 0) + (1 - y - x))) * ((((v 0) + (1 - y - x)) + (1 - y - x)) * (((v 0) + (1 - y - x)) + (1 - y - x))) := by
  refine Eq.trans (b :=
    let t7 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t8 : ℝ := t7 - y
    let t9 : ℝ := t8 - x
    let t12 : ℝ := ((2 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t15 : ℝ := v 0 + t9
    let t18 : ℝ := (t12) * (y)
    let t19 : ℝ := (t18)⁻¹
    let t20 : ℝ := (t7) * (t19)
    let t24 : ℝ := t15 - v 1
    let t25 : ℝ := (t20) * (t24)
    let t26 : ℝ := Real.exp (t25)
    let t27 : ℝ := (y)⁻¹
    let t28 : ℝ := (v 3) * (t27)
    let t29 : ℝ := t15 + t9
    let t30 : ℝ := J 0 2 (t20) (t24) (t29)
    let t31 : ℝ := (t28) * (t30)
    let t32 : ℝ := t26 - t31
    let t48 : ℝ := (t12) * (v 3)
    let t76 : ℝ := (t29) * (t29)
    let t77 : ℝ := (t32) * (t76)
    let t78 : ℝ := t48 - t77
    t78) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c14 (v : Fin 5 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 67 v y x
      = (y + x * (sJ y (1 - y - x) (v 3) (v 1) ((v 0) + (1 - y - x))) + (1 - y - x) * (sJ y (1 - y - x) (v 3) (v 1) ((v 0) + (1 - y - x)))) := by
  refine Eq.trans (b :=
    let t7 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t8 : ℝ := t7 - y
    let t9 : ℝ := t8 - x
    let t12 : ℝ := ((2 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t15 : ℝ := v 0 + t9
    let t18 : ℝ := (t12) * (y)
    let t19 : ℝ := (t18)⁻¹
    let t20 : ℝ := (t7) * (t19)
    let t24 : ℝ := t15 - v 1
    let t25 : ℝ := (t20) * (t24)
    let t26 : ℝ := Real.exp (t25)
    let t27 : ℝ := (y)⁻¹
    let t28 : ℝ := (v 3) * (t27)
    let t29 : ℝ := t15 + t9
    let t30 : ℝ := J 0 2 (t20) (t24) (t29)
    let t31 : ℝ := (t28) * (t30)
    let t32 : ℝ := t26 - t31
    let t60 : ℝ := (x) * (t32)
    let t61 : ℝ := y + t60
    let t66 : ℝ := (t9) * (t32)
    let t67 : ℝ := t61 + t66
    t67) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c15 (v : Fin 5 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 87 v y x
      = (y + x * (sJ y (1 - y - x) (v 3) (v 1) ((v 0) + (1 - y - x))) + (1 - y - x) * (sJ y (1 - y - x) (v 3) (v 1) ((v 0) + (1 - y - x)))) - (((v 0) + (1 - y - x)) - (1 - y - x)) * (x * (v 3) / (y * (((v 1) + (1 - y - x)) * ((v 1) + (1 - y - x)))) + (1 - (sJ y (1 - y - x) (v 3) (v 1) ((v 0) + (1 - y - x)))) / 2) := by
  refine Eq.trans (b :=
    let t7 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t8 : ℝ := t7 - y
    let t9 : ℝ := t8 - x
    let t12 : ℝ := ((2 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t15 : ℝ := v 0 + t9
    let t17 : ℝ := v 1 + t9
    let t18 : ℝ := (t12) * (y)
    let t19 : ℝ := (t18)⁻¹
    let t20 : ℝ := (t7) * (t19)
    let t24 : ℝ := t15 - v 1
    let t25 : ℝ := (t20) * (t24)
    let t26 : ℝ := Real.exp (t25)
    let t27 : ℝ := (y)⁻¹
    let t28 : ℝ := (v 3) * (t27)
    let t29 : ℝ := t15 + t9
    let t30 : ℝ := J 0 2 (t20) (t24) (t29)
    let t31 : ℝ := (t28) * (t30)
    let t32 : ℝ := t26 - t31
    let t38 : ℝ := t7 - t32
    let t59 : ℝ := t15 - t9
    let t60 : ℝ := (x) * (t32)
    let t61 : ℝ := y + t60
    let t62 : ℝ := (t12)⁻¹
    let t66 : ℝ := (t9) * (t32)
    let t67 : ℝ := t61 + t66
    let t79 : ℝ := (x) * (v 3)
    let t80 : ℝ := (t17) * (t17)
    let t81 : ℝ := (y) * (t80)
    let t82 : ℝ := (t81)⁻¹
    let t83 : ℝ := (t79) * (t82)
    let t84 : ℝ := (t38) * (t62)
    let t85 : ℝ := t83 + t84
    let t86 : ℝ := (t59) * (t85)
    let t87 : ℝ := t67 - t86
    t87) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c16 (v : Fin 5 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 4 v y x
      = (v 4) := by
  refine Eq.trans (b :=
    v 4) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c17 (v : Fin 5 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 0 v y x
      = (v 0) := by
  refine Eq.trans (b :=
    v 0) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c18 (v : Fin 5 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 88 v y x
      = ((v 2) - (1 - y - x)) - (v 0) := by
  refine Eq.trans (b :=
    let t7 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t8 : ℝ := t7 - y
    let t9 : ℝ := t8 - x
    let t16 : ℝ := v 2 - t9
    let t88 : ℝ := t16 - v 0
    t88) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c19 (v : Fin 5 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 121 v y x
      = ((v 1) + (1 - y - x)) - ((v 2) - (1 - y - x)) := by
  refine Eq.trans (b :=
    let t7 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t8 : ℝ := t7 - y
    let t9 : ℝ := t8 - x
    let t16 : ℝ := v 2 - t9
    let t17 : ℝ := v 1 + t9
    let t121 : ℝ := t17 - t16
    t121) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c20 (v : Fin 5 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 96 v y x
      = ((v 0) + 2 * (1 - y - x)) - ((v 1) + (1 - y - x)) := by
  refine Eq.trans (b :=
    let t7 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t8 : ℝ := t7 - y
    let t9 : ℝ := t8 - x
    let t12 : ℝ := ((2 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t13 : ℝ := (t12) * (t9)
    let t14 : ℝ := v 0 + t13
    let t17 : ℝ := v 1 + t9
    let t96 : ℝ := t14 - t17
    t96) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c21 (v : Fin 5 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 124 v y x
      = ((v 1) + (1 - y - x)) - (1 - y - x) := by
  refine Eq.trans (b :=
    let t7 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t8 : ℝ := t7 - y
    let t9 : ℝ := t8 - x
    let t17 : ℝ := v 1 + t9
    let t124 : ℝ := t17 - t9
    t124) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c22 (v : Fin 5 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 133 v y x
      = 2 * (1 - y - x) - (((v 0) + 2 * (1 - y - x)) - ((v 2) - (1 - y - x))) := by
  refine Eq.trans (b :=
    let t7 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t8 : ℝ := t7 - y
    let t9 : ℝ := t8 - x
    let t12 : ℝ := ((2 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t13 : ℝ := (t12) * (t9)
    let t14 : ℝ := v 0 + t13
    let t16 : ℝ := v 2 - t9
    let t132 : ℝ := t14 - t16
    let t133 : ℝ := t13 - t132
    t133) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c23 (v : Fin 5 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 134 v y x
      = 3 - ((v 0) + 2 * (1 - y - x)) := by
  refine Eq.trans (b :=
    let t7 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t8 : ℝ := t7 - y
    let t9 : ℝ := t8 - x
    let t12 : ℝ := ((2 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t13 : ℝ := (t12) * (t9)
    let t14 : ℝ := v 0 + t13
    let t71 : ℝ := ((3 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t134 : ℝ := t71 - t14
    t134) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c24 (v : Fin 5 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 137 v y x
      = 2 * (v 4) - (FbJ y (1 - y - x) (v 4) (sJ x (1 - y - x) (v 4) (v 0) ((v 2) - (1 - y - x))) ((v 1) + (1 - y - x)) ((v 0) + 2 * (1 - y - x))) * ((((v 0) + 2 * (1 - y - x)) - (1 - y - x)) * (((v 0) + 2 * (1 - y - x)) - (1 - y - x))) := by
  refine Eq.trans (b :=
    let t7 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t8 : ℝ := t7 - y
    let t9 : ℝ := t8 - x
    let t12 : ℝ := ((2 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t13 : ℝ := (t12) * (t9)
    let t14 : ℝ := v 0 + t13
    let t16 : ℝ := v 2 - t9
    let t17 : ℝ := v 1 + t9
    let t18 : ℝ := (t12) * (y)
    let t19 : ℝ := (t18)⁻¹
    let t20 : ℝ := (t7) * (t19)
    let t21 : ℝ := (t12) * (x)
    let t22 : ℝ := (t21)⁻¹
    let t23 : ℝ := (t7) * (t22)
    let t27 : ℝ := (y)⁻¹
    let t35 : ℝ := ((0 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t40 : ℝ := (x)⁻¹
    let t88 : ℝ := t16 - v 0
    let t89 : ℝ := (t23) * (t88)
    let t90 : ℝ := Real.exp (t89)
    let t91 : ℝ := (v 4) * (t40)
    let t92 : ℝ := t16 + t9
    let t93 : ℝ := J 0 2 (t23) (t88) (t92)
    let t94 : ℝ := (t91) * (t93)
    let t95 : ℝ := t90 - t94
    let t96 : ℝ := t14 - t17
    let t97 : ℝ := (t20) * (t96)
    let t98 : ℝ := t35 - t97
    let t99 : ℝ := Real.exp (t98)
    let t100 : ℝ := t7 - t95
    let t101 : ℝ := (t99) * (t100)
    let t102 : ℝ := (v 4) * (t27)
    let t103 : ℝ := t35 - t20
    let t104 : ℝ := t14 - t9
    let t105 : ℝ := J 0 2 (t103) (t96) (t104)
    let t106 : ℝ := (t102) * (t105)
    let t107 : ℝ := t101 + t106
    let t110 : ℝ := (t12) * (v 4)
    let t135 : ℝ := (t104) * (t104)
    let t136 : ℝ := (t107) * (t135)
    let t137 : ℝ := t110 - t136
    t137) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c25 (v : Fin 5 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 131 v y x
      = (x + y * (sJ x (1 - y - x) (v 4) (v 0) ((v 2) - (1 - y - x))) + (1 - y - x) * (sJ x (1 - y - x) (v 4) (v 0) ((v 2) - (1 - y - x)))) := by
  refine Eq.trans (b :=
    let t7 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t8 : ℝ := t7 - y
    let t9 : ℝ := t8 - x
    let t12 : ℝ := ((2 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t16 : ℝ := v 2 - t9
    let t21 : ℝ := (t12) * (x)
    let t22 : ℝ := (t21)⁻¹
    let t23 : ℝ := (t7) * (t22)
    let t40 : ℝ := (x)⁻¹
    let t88 : ℝ := t16 - v 0
    let t89 : ℝ := (t23) * (t88)
    let t90 : ℝ := Real.exp (t89)
    let t91 : ℝ := (v 4) * (t40)
    let t92 : ℝ := t16 + t9
    let t93 : ℝ := J 0 2 (t23) (t88) (t92)
    let t94 : ℝ := (t91) * (t93)
    let t95 : ℝ := t90 - t94
    let t125 : ℝ := (y) * (t95)
    let t126 : ℝ := x + t125
    let t130 : ℝ := (t9) * (t95)
    let t131 : ℝ := t126 + t130
    t131) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c26 (v : Fin 5 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 147 v y x
      = (x + y * (sJ x (1 - y - x) (v 4) (v 0) ((v 2) - (1 - y - x))) + (1 - y - x) * (sJ x (1 - y - x) (v 4) (v 0) ((v 2) - (1 - y - x)))) - (((v 2) - (1 - y - x)) - (1 - y - x)) * (y * (v 4) / (x * (((v 0) + (1 - y - x)) * ((v 0) + (1 - y - x)))) + (1 - (sJ x (1 - y - x) (v 4) (v 0) ((v 2) - (1 - y - x)))) / 2) := by
  refine Eq.trans (b :=
    let t7 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t8 : ℝ := t7 - y
    let t9 : ℝ := t8 - x
    let t12 : ℝ := ((2 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t15 : ℝ := v 0 + t9
    let t16 : ℝ := v 2 - t9
    let t21 : ℝ := (t12) * (x)
    let t22 : ℝ := (t21)⁻¹
    let t23 : ℝ := (t7) * (t22)
    let t40 : ℝ := (x)⁻¹
    let t62 : ℝ := (t12)⁻¹
    let t88 : ℝ := t16 - v 0
    let t89 : ℝ := (t23) * (t88)
    let t90 : ℝ := Real.exp (t89)
    let t91 : ℝ := (v 4) * (t40)
    let t92 : ℝ := t16 + t9
    let t93 : ℝ := J 0 2 (t23) (t88) (t92)
    let t94 : ℝ := (t91) * (t93)
    let t95 : ℝ := t90 - t94
    let t100 : ℝ := t7 - t95
    let t125 : ℝ := (y) * (t95)
    let t126 : ℝ := x + t125
    let t130 : ℝ := (t9) * (t95)
    let t131 : ℝ := t126 + t130
    let t138 : ℝ := t16 - t9
    let t139 : ℝ := (y) * (v 4)
    let t140 : ℝ := (t15) * (t15)
    let t141 : ℝ := (x) * (t140)
    let t142 : ℝ := (t141)⁻¹
    let t143 : ℝ := (t139) * (t142)
    let t144 : ℝ := (t100) * (t62)
    let t145 : ℝ := t143 + t144
    let t146 : ℝ := (t138) * (t145)
    let t147 : ℝ := t131 - t146
    t147) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma iii0 (v : Fin 5 → ℝ) (y x u : ℝ) :
    (rrun (progs 0).iii (List.ofFn (Fin.snoc (snoc2 v y x) u))).getD 100 0
      = phiJ y x (1 - y - x) (v 3) (v 2) (FbJ x (1 - y - x) (v 3) (sJ y (1 - y - x) (v 3) (v 1) ((v 0) + (1 - y - x))) ((v 0) + (1 - y - x)) (v 2)) (((v 0) + (1 - y - x)) + (u * ((v 2) - ((v 0) + (1 - y - x))))) (fJ x (1 - y - x) (v 3) (1 - (sJ y (1 - y - x) (v 3) (v 1) ((v 0) + (1 - y - x)))) (u * ((v 2) - ((v 0) + (1 - y - x)))) (((v 0) + (1 - y - x)) + (u * ((v 2) - ((v 0) + (1 - y - x)))))) := by
  refine Eq.trans (b :=
    let t8 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t9 : ℝ := t8 - y
    let t10 : ℝ := t9 - x
    let t11 : ℝ := ((2 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t12 : ℝ := (t11) * (t10)
    let t14 : ℝ := v 0 + t10
    let t15 : ℝ := v 2 - t10
    let t17 : ℝ := (t11) * (y)
    let t18 : ℝ := (t17)⁻¹
    let t19 : ℝ := (t8) * (t18)
    let t20 : ℝ := (t11) * (x)
    let t21 : ℝ := (t20)⁻¹
    let t22 : ℝ := (t8) * (t21)
    let t23 : ℝ := t14 - v 1
    let t24 : ℝ := (t19) * (t23)
    let t25 : ℝ := Real.exp (t24)
    let t26 : ℝ := (y)⁻¹
    let t27 : ℝ := (v 3) * (t26)
    let t28 : ℝ := t14 + t10
    let t29 : ℝ := J 0 2 (t19) (t23) (t28)
    let t30 : ℝ := (t27) * (t29)
    let t31 : ℝ := t25 - t30
    let t32 : ℝ := v 2 - t14
    let t33 : ℝ := (t22) * (t32)
    let t34 : ℝ := ((0 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t35 : ℝ := t34 - t33
    let t36 : ℝ := Real.exp (t35)
    let t37 : ℝ := t8 - t31
    let t38 : ℝ := (t36) * (t37)
    let t39 : ℝ := (x)⁻¹
    let t40 : ℝ := (v 3) * (t39)
    let t41 : ℝ := t34 - t22
    let t42 : ℝ := J 0 2 (t41) (t32) (t15)
    let t43 : ℝ := (t40) * (t42)
    let t44 : ℝ := t38 + t43
    let t61 : ℝ := (t11)⁻¹
    let t65 : ℝ := (u) * (t32)
    let t66 : ℝ := t14 + t65
    let t67 : ℝ := (t22) * (t65)
    let t68 : ℝ := t34 - t67
    let t69 : ℝ := Real.exp (t68)
    let t70 : ℝ := (t69) * (t37)
    let t71 : ℝ := t66 - t10
    let t72 : ℝ := J 0 2 (t41) (t65) (t71)
    let t73 : ℝ := (t40) * (t72)
    let t74 : ℝ := t70 + t73
    let t75 : ℝ := (t71)⁻¹
    let t76 : ℝ := (t8) * (t75)
    let t77 : ℝ := y + x
    let t78 : ℝ := t66 + t10
    let t79 : ℝ := (t78) * (t22)
    let t80 : ℝ := t8 - t79
    let t81 : ℝ := (t77) * (t80)
    let t82 : ℝ := (t74) * (t81)
    let t83 : ℝ := (v 3) * (t76)
    let t84 : ℝ := (t77) * (t39)
    let t85 : ℝ := (t12) * (y)
    let t86 : ℝ := (t85) * (t39)
    let t87 : ℝ := (t86) * (t76)
    let t88 : ℝ := t84 + t87
    let t89 : ℝ := (t83) * (t88)
    let t90 : ℝ := t82 + t89
    let t91 : ℝ := t90 + t66
    let t92 : ℝ := t10 - v 2
    let t93 : ℝ := (t92) * (t61)
    let t94 : ℝ := t91 + t93
    let t95 : ℝ := t94 - y
    let t96 : ℝ := (t15)⁻¹
    let t97 : ℝ := (v 3) * (t96)
    let t98 : ℝ := t95 - t97
    let t99 : ℝ := (x) * (t44)
    let t100 : ℝ := t98 - t99
    t100) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma iii1 (v : Fin 5 → ℝ) (y x u : ℝ) :
    (rrun (progs 0).iii (List.ofFn (Fin.snoc (snoc2 v y x) u))).getD 178 0
      = phiJ x y (1 - y - x) (v 4) ((v 0) + 2 * (1 - y - x)) (FbJ y (1 - y - x) (v 4) (sJ x (1 - y - x) (v 4) (v 0) ((v 2) - (1 - y - x))) ((v 1) + (1 - y - x)) ((v 0) + 2 * (1 - y - x))) (((v 1) + (1 - y - x)) + (u * (((v 0) + 2 * (1 - y - x)) - ((v 1) + (1 - y - x))))) (fJ y (1 - y - x) (v 4) (1 - (sJ x (1 - y - x) (v 4) (v 0) ((v 2) - (1 - y - x)))) (u * (((v 0) + 2 * (1 - y - x)) - ((v 1) + (1 - y - x)))) (((v 1) + (1 - y - x)) + (u * (((v 0) + 2 * (1 - y - x)) - ((v 1) + (1 - y - x)))))) := by
  refine Eq.trans (b :=
    let t8 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t9 : ℝ := t8 - y
    let t10 : ℝ := t9 - x
    let t11 : ℝ := ((2 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t12 : ℝ := (t11) * (t10)
    let t13 : ℝ := v 0 + t12
    let t15 : ℝ := v 2 - t10
    let t16 : ℝ := v 1 + t10
    let t17 : ℝ := (t11) * (y)
    let t18 : ℝ := (t17)⁻¹
    let t19 : ℝ := (t8) * (t18)
    let t20 : ℝ := (t11) * (x)
    let t21 : ℝ := (t20)⁻¹
    let t22 : ℝ := (t8) * (t21)
    let t26 : ℝ := (y)⁻¹
    let t34 : ℝ := ((0 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t39 : ℝ := (x)⁻¹
    let t61 : ℝ := (t11)⁻¹
    let t101 : ℝ := t15 - v 0
    let t102 : ℝ := (t22) * (t101)
    let t103 : ℝ := Real.exp (t102)
    let t104 : ℝ := (v 4) * (t39)
    let t105 : ℝ := t15 + t10
    let t106 : ℝ := J 0 2 (t22) (t101) (t105)
    let t107 : ℝ := (t104) * (t106)
    let t108 : ℝ := t103 - t107
    let t109 : ℝ := t13 - t16
    let t110 : ℝ := (t19) * (t109)
    let t111 : ℝ := t34 - t110
    let t112 : ℝ := Real.exp (t111)
    let t113 : ℝ := t8 - t108
    let t114 : ℝ := (t112) * (t113)
    let t115 : ℝ := (v 4) * (t26)
    let t116 : ℝ := t34 - t19
    let t117 : ℝ := t13 - t10
    let t118 : ℝ := J 0 2 (t116) (t109) (t117)
    let t119 : ℝ := (t115) * (t118)
    let t120 : ℝ := t114 + t119
    let t143 : ℝ := (u) * (t109)
    let t144 : ℝ := t16 + t143
    let t145 : ℝ := (t19) * (t143)
    let t146 : ℝ := t34 - t145
    let t147 : ℝ := Real.exp (t146)
    let t148 : ℝ := (t147) * (t113)
    let t149 : ℝ := t144 - t10
    let t150 : ℝ := J 0 2 (t116) (t143) (t149)
    let t151 : ℝ := (t115) * (t150)
    let t152 : ℝ := t148 + t151
    let t153 : ℝ := (t149)⁻¹
    let t154 : ℝ := (t8) * (t153)
    let t155 : ℝ := x + y
    let t156 : ℝ := t144 + t10
    let t157 : ℝ := (t156) * (t19)
    let t158 : ℝ := t8 - t157
    let t159 : ℝ := (t155) * (t158)
    let t160 : ℝ := (t152) * (t159)
    let t161 : ℝ := (v 4) * (t154)
    let t162 : ℝ := (t155) * (t26)
    let t163 : ℝ := (t12) * (x)
    let t164 : ℝ := (t163) * (t26)
    let t165 : ℝ := (t164) * (t154)
    let t166 : ℝ := t162 + t165
    let t167 : ℝ := (t161) * (t166)
    let t168 : ℝ := t160 + t167
    let t169 : ℝ := t168 + t144
    let t170 : ℝ := t10 - t13
    let t171 : ℝ := (t170) * (t61)
    let t172 : ℝ := t169 + t171
    let t173 : ℝ := t172 - x
    let t174 : ℝ := (t117)⁻¹
    let t175 : ℝ := (v 4) * (t174)
    let t176 : ℝ := t173 - t175
    let t177 : ℝ := (y) * (t120)
    let t178 : ℝ := t176 - t177
    t178) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

-- stop the elaborator from evaluating the programs while it matches statements
attribute [local irreducible] IA.evalAt IA.rrun IA.J

/-- One box of type T1b: `checkBox` implies that for every deviator position `y` and rival position
`x` in the box there is a price equilibrium in which the deviator earns at most `estar`. -/
theorem box (N : Nat) (B : BoxData 5) (hbox : checkBox (progs N) B = true) (y x : ℝ)
    (hy : |y - (B.y0 : ℝ) / S| ≤ (B.hy : ℝ) / S) (hx : |x - (B.x0 : ℝ) / S| ≤ (B.hx : ℝ) / S) :
    Good y x := by
  obtain ⟨v, heq, hcond, hiii⟩ := checkBox_sound (progs N) B hbox y x hy hx
  have e0 := (eq0 v y x).symm.trans (heq 0)
  have e1 := (eq1 v y x).symm.trans (heq 1)
  have e2 := (eq2 v y x).symm.trans (heq 2)
  have e3 := (eq3 v y x).symm.trans (heq 3)
  have e4 := (eq4 v y x).symm.trans (heq 4)
  have p0 := lt_of_lt_of_eq (hcond 5 (by simp [progs])) (c0 v y x)
  have p1 := lt_of_lt_of_eq (hcond 6 (by simp [progs])) (c1 v y x)
  have p2 := lt_of_lt_of_eq (hcond 9 (by simp [progs])) (c2 v y x)
  have p3 := lt_of_lt_of_eq (hcond 11 (by simp [progs])) (c3 v y x)
  have p4 := lt_of_lt_of_eq (hcond 3 (by simp [progs])) (c4 v y x)
  have p5 := lt_of_lt_of_eq (hcond 1 (by simp [progs])) (c5 v y x)
  have p6 := lt_of_lt_of_eq (hcond 24 (by simp [progs])) (c6 v y x)
  have p7 := lt_of_lt_of_eq (hcond 33 (by simp [progs])) (c7 v y x)
  have p8 := lt_of_lt_of_eq (hcond 59 (by simp [progs])) (c8 v y x)
  have p9 := lt_of_lt_of_eq (hcond 69 (by simp [progs])) (c9 v y x)
  have p10 := lt_of_lt_of_eq (hcond 70 (by simp [progs])) (c10 v y x)
  have p11 := lt_of_lt_of_eq (hcond 72 (by simp [progs])) (c11 v y x)
  have p12 := lt_of_lt_of_eq (hcond 75 (by simp [progs])) (c12 v y x)
  have p13 := lt_of_lt_of_eq (hcond 78 (by simp [progs])) (c13 v y x)
  have p14 := lt_of_lt_of_eq (hcond 67 (by simp [progs])) (c14 v y x)
  have p15 := lt_of_lt_of_eq (hcond 87 (by simp [progs])) (c15 v y x)
  have p16 := lt_of_lt_of_eq (hcond 4 (by simp [progs])) (c16 v y x)
  have p17 := lt_of_lt_of_eq (hcond 0 (by simp [progs])) (c17 v y x)
  have p18 := lt_of_lt_of_eq (hcond 88 (by simp [progs])) (c18 v y x)
  have p19 := lt_of_lt_of_eq (hcond 121 (by simp [progs])) (c19 v y x)
  have p20 := lt_of_lt_of_eq (hcond 96 (by simp [progs])) (c20 v y x)
  have p21 := lt_of_lt_of_eq (hcond 124 (by simp [progs])) (c21 v y x)
  have p22 := lt_of_lt_of_eq (hcond 133 (by simp [progs])) (c22 v y x)
  have p23 := lt_of_lt_of_eq (hcond 134 (by simp [progs])) (c23 v y x)
  have p24 := lt_of_lt_of_eq (hcond 137 (by simp [progs])) (c24 v y x)
  have p25 := lt_of_lt_of_eq (hcond 131 (by simp [progs])) (c25 v y x)
  have p26 := lt_of_lt_of_eq (hcond 147 (by simp [progs])) (c26 v y x)
  have III1 := fun u (hu : u ∈ Icc (0:ℝ) 1) =>
    lt_of_lt_of_eq (hiii u hu 100 (by simp [progs])) (iii0 v y x u)
  have III2 := fun u (hu : u ∈ Icc (0:ℝ) 1) =>
    lt_of_lt_of_eq (hiii u hu 178 (by simp [progs])) (iii1 v y x u)
  have f1 : Facts y x (1 - y - x) (v 3) (v 1) ((v 0) + (1 - y - x)) ((v 0) + (1 - y - x)) (v 2) :=
    { hX := p0, hY := p1, hz := p2, hs := by ring, hE := p4, ha := p5, hac := p6, hcd := le_of_eq (sub_self _).symm, hdb := p7, hai := p8, hgap := le_of_lt p9, hci := p10, hb3 := p11, densU := p12, densL := le_of_lt p13, gapEq := Or.inl (sub_self _), R := p14, II := p15, III := III1, eqA := e0, eqB := Or.inl e1 }
  have f2 : Facts x y (1 - y - x) (v 4) (v 0) ((v 2) - (1 - y - x)) ((v 1) + (1 - y - x)) ((v 0) + 2 * (1 - y - x)) :=
    { hX := p1, hY := p0, hz := p2, hs := by ring, hE := p16, ha := p17, hac := p18, hcd := le_of_lt p19, hdb := p20, hai := p21, hgap := le_of_eq (by ring), hci := p22, hb3 := p23, densU := p24, densL := by linarith only [e2], gapEq := Or.inr e2, R := p25, II := p26, III := III2, eqA := e4, eqB := Or.inr ⟨by ring, e3⟩ }
  exact good_of_sides f1.side f2.side (by ring) (by ring) p3

end Cert.T1b
#print axioms Cert.T1b.box
