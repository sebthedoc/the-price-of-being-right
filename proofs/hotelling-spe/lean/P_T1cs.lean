import Link
open MeasureTheory Set

namespace Cert.T1cs
open IA Hotelling Cert MeasureTheory Set
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-- The integral of `sJ` written with two shifted integrals, both of nonnegative length. -/
noncomputable def sJs (X z E a c : ℝ) : ℝ :=
  Real.exp (1 / (2 * X) * (c - a)) - E / X * (Real.exp (0 - 1 / (2 * X) * (1 / 65536))
    * (J 0 2 (1 / (2 * X)) ((c - a) + 1 / 65536) ((c + z) + 1 / 65536)
      - J 0 2 (1 / (2 * X)) (1 / 65536) ((c + z) + 1 / 65536)))

lemma J_shift (k L B h : ℝ) (hB : 0 < B) (hL : L < B) (hh : 0 ≤ h) :
    Real.exp (0 - k * h) * (J 0 2 k (L + h) (B + h) - J 0 2 k h (B + h)) = J 0 2 k L B := by
  have cont : ∀ u v : ℝ, u < B + h → v < B + h →
      IntervalIntegrable (fun s => Real.exp (k * s) / (B + h - s) ^ 2) volume u v := by
    intro u v hu hv
    refine ContinuousOn.intervalIntegrable fun s hs => ?_
    have : s < B + h := lt_of_le_of_lt hs.2 (max_lt hu hv)
    have ne : (B + h - s) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
    exact ((by fun_prop : Continuous fun s : ℝ => Real.exp (k * s)).continuousAt.div
      (by fun_prop : Continuous fun s : ℝ => (B + h - s) ^ 2).continuousAt ne).continuousWithinAt
  rw [J02, J02, J02]
  rw [intervalIntegral.integral_interval_sub_left (cont 0 (L + h) (by linarith) (by linarith))
    (cont 0 h (by linarith) (by linarith))]
  have sh := intervalIntegral.integral_comp_add_right (a := 0) (b := L)
    (f := fun s => Real.exp (k * s) / (B + h - s) ^ 2) h
  rw [zero_add] at sh
  rw [← sh, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ => ?_
  show Real.exp (0 - k * h) * (Real.exp (k * (s + h)) / (B + h - (s + h)) ^ 2)
    = Real.exp (k * s) / (B - s) ^ 2
  rw [show B + h - (s + h) = B - s by ring, ← mul_div_assoc, ← Real.exp_add]
  congr 2; ring

lemma sJs_eq {X z E a c : ℝ} (hc : 0 < c + z) (ha : c - a < c + z) : sJs X z E a c = sJ X z E a c := by
  unfold sJs sJ
  rw [J_shift _ _ _ _ hc ha (by norm_num)]

noncomputable def intUJs (X Y z E a c d b : ℝ) : ℝ :=
  (b - d) - (2 * E * (1 / (d - z) - 1 / (b - z))
    - 2 * Y * (FbJ Y z E (sJs X z E a c) d b - (1 - sJs X z E a c)))

noncomputable def KAJs (X Y z E a c d : ℝ) : ℝ :=
  (d - z) * (X + Y * sJs X z E a c + ((a - d + 2 * z)
    + (2 * X * (sJs X z E a c - 1) + 2 * E * (1 / (a + z) - 1 / (c + z)))
    + sJs X z E a c * (d - c)) / 2)

noncomputable def KBJs (X Y z E a c d b : ℝ) : ℝ :=
  (c + z) * (X * sJs X z E a c + (sJs X z E a c * (d - c) + intUJs X Y z E a c d b) / 2)

lemma intUJs_eq {X Y z E a c d b : ℝ} (h : sJs X z E a c = sJ X z E a c) : intUJs X Y z E a c d b = intUJ X Y z E a c d b := by
  unfold intUJs intUJ; first | rw [h] | simp only [h]

lemma KAJs_eq {X Y z E a c d : ℝ} (h : sJs X z E a c = sJ X z E a c) : KAJs X Y z E a c d = KAJ X Y z E a c d := by
  unfold KAJs KAJ; first | rw [h] | simp only [h]

lemma KBJs_eq {X Y z E a c d b : ℝ} (h : sJs X z E a c = sJ X z E a c) : KBJs X Y z E a c d b = KBJ X Y z E a c d b := by
  unfold KBJs KBJ; first | rw [h, intUJs_eq h] | simp only [h, intUJs_eq h]

/-- `fJ` with its integral written as a difference of two shifted integrals. -/
noncomputable def fJs (Y z E F0 L t : ℝ) : ℝ :=
  Real.exp (-(1 / (2 * Y) * L)) * F0 + E / Y * (Real.exp (0 - -(1 / (2 * Y)) * (1 / 65536))
    * (J 0 2 (-(1 / (2 * Y))) (L + 1 / 65536) ((t - z) + 1 / 65536)
      - J 0 2 (-(1 / (2 * Y))) (1 / 65536) ((t - z) + 1 / 65536)))

lemma fJs_eq {Y z E F0 L t : ℝ} (hc : 0 < t - z) (hL : L < t - z) : fJs Y z E F0 L t = fJ Y z E F0 L t := by
  unfold fJs fJ
  rw [J_shift _ _ _ _ hc hL (by norm_num)]

noncomputable def FbJs (Y z E s d b : ℝ) : ℝ := fJs Y z E (1 - s) (b - d) b
noncomputable def intUJt (X Y z E a c d b : ℝ) : ℝ :=
  (b - d) - (2 * E * (1 / (d - z) - 1 / (b - z))
    - 2 * Y * (FbJs Y z E (sJ X z E a c) d b - (1 - sJ X z E a c)))
noncomputable def KBJt (X Y z E a c d b : ℝ) : ℝ :=
  (c + z) * (X * sJ X z E a c + (sJ X z E a c * (d - c) + intUJt X Y z E a c d b) / 2)

lemma FbJs_eq {Y z E s d b : ℝ} (hc : 0 < b - z) (hd : 0 < d - z) : FbJs Y z E s d b = FbJ Y z E s d b := by
  unfold FbJs FbJ
  exact fJs_eq hc (by linarith)

lemma KBJt_eq {X Y z E a c d b : ℝ} (hc : 0 < b - z) (hd : 0 < d - z) : KBJt X Y z E a c d b = KBJ X Y z E a c d b := by
  unfold KBJt KBJ intUJt intUJ
  rw [FbJs_eq hc hd]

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
    .rat 1 65536,
    .mul 18 28,
    .rat 0 1,
    .sub 30 29,
    .exp 31,
    .add 22 28,
    .add 27 28,
    .int 18 33 34,
    .int 18 28 34,
    .sub 35 36,
    .mul 32 37,
    .mul 26 38,
    .sub 24 39,
    .sub 3 12,
    .mul 21 41,
    .sub 30 42,
    .exp 43,
    .sub 8 40,
    .mul 44 45,
    .inv 7,
    .mul 4 47,
    .sub 30 21,
    .int 49 41 13,
    .mul 48 50,
    .add 46 51,
    .sub 40 8,
    .mul 16 53,
    .mul 15 4,
    .inv 14,
    .mul 8 56,
    .inv 27,
    .mul 8 58,
    .sub 57 59,
    .mul 55 60,
    .add 54 61,
    .sub 1 12,
    .mul 15 10,
    .add 63 64,
    .add 65 62,
    .sub 12 11,
    .mul 40 67,
    .add 66 68,
    .sub 12 10,
    .mul 7 40,
    .add 6 71,
    .inv 15,
    .mul 69 73,
    .add 72 74,
    .mul 70 75,
    .mul 27 27,
    .mul 40 77,
    .sub 78 55,
    .sub 76 4,
    .inv 70,
    .mul 8 81,
    .inv 13,
    .mul 8 83,
    .sub 82 84,
    .mul 55 85,
    .sub 52 45,
    .mul 19 87,
    .sub 86 88,
    .sub 41 89,
    .add 68 90,
    .mul 6 40,
    .mul 91 73,
    .add 92 93,
    .mul 27 94,
    .sub 95 4,
    .sub 13 0,
    .mul 21 97,
    .exp 98,
    .mul 5 47,
    .add 13 10,
    .int 21 97 101,
    .mul 100 102,
    .sub 99 103,
    .sub 2 14,
    .mul 18 105,
    .sub 30 106,
    .exp 107,
    .sub 8 104,
    .mul 108 109,
    .mul 5 25,
    .sub 30 18,
    .mul 112 28,
    .sub 30 113,
    .exp 114,
    .add 105 28,
    .add 11 28,
    .int 112 116 117,
    .int 112 28 117,
    .sub 118 119,
    .mul 115 120,
    .mul 111 121,
    .add 110 122,
    .sub 104 8,
    .mul 19 124,
    .mul 15 5,
    .inv 12,
    .mul 8 127,
    .inv 101,
    .mul 8 129,
    .sub 128 130,
    .mul 126 131,
    .add 125 132,
    .sub 0 14,
    .add 134 64,
    .add 135 133,
    .sub 14 13,
    .mul 104 137,
    .add 136 138,
    .sub 14 10,
    .mul 6 104,
    .add 7 141,
    .mul 139 73,
    .add 142 143,
    .mul 140 144,
    .mul 101 101,
    .mul 104 146,
    .sub 147 126,
    .sub 145 5,
    .inv 140,
    .mul 8 150,
    .inv 11,
    .mul 8 152,
    .sub 151 153,
    .mul 126 154,
    .sub 123 109,
    .mul 16 156,
    .sub 155 157,
    .sub 105 158,
    .add 138 159,
    .mul 7 104,
    .mul 160 73,
    .add 161 162,
    .mul 101 163,
    .sub 164 5]
  eqOut := ![79, 80, 96, 148, 149, 165]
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
    .rat 1 65536,
    .mul 20 30,
    .rat 0 1,
    .sub 32 31,
    .exp 33,
    .add 24 30,
    .add 29 30,
    .int 20 35 36,
    .int 20 30 36,
    .sub 37 38,
    .mul 34 39,
    .mul 28 40,
    .sub 26 41,
    .sub 3 14,
    .mul 23 43,
    .sub 32 44,
    .exp 45,
    .sub 8 42,
    .mul 46 47,
    .inv 7,
    .mul 4 49,
    .sub 32 23,
    .int 51 43 15,
    .mul 50 52,
    .add 48 53,
    .sub 42 8,
    .mul 18 55,
    .mul 17 4,
    .inv 16,
    .mul 8 58,
    .inv 29,
    .mul 8 60,
    .sub 59 61,
    .mul 57 62,
    .add 56 63,
    .sub 1 14,
    .mul 17 10,
    .add 65 66,
    .add 67 64,
    .sub 14 13,
    .mul 42 69,
    .add 68 70,
    .sub 14 10,
    .mul 7 42,
    .add 6 73,
    .inv 17,
    .mul 71 75,
    .add 74 76,
    .mul 72 77,
    .mul 10 42,
    .add 74 79,
    .sub 3 1,
    .sub 66 81,
    .sub 3 13,
    .sub 66 83,
    .rat 3 1,
    .sub 85 3,
    .mul 15 15,
    .mul 54 87,
    .sub 57 88,
    .sub 13 10,
    .mul 7 4,
    .mul 16 16,
    .mul 6 92,
    .inv 93,
    .mul 91 94,
    .mul 47 75,
    .add 95 96,
    .mul 90 97,
    .sub 80 98,
    .sub 15 0,
    .mul 23 100,
    .exp 101,
    .mul 5 49,
    .add 15 10,
    .int 23 100 104,
    .mul 103 105,
    .sub 102 106,
    .sub 2 16,
    .mul 20 108,
    .sub 32 109,
    .exp 110,
    .sub 8 107,
    .mul 111 112,
    .mul 5 27,
    .sub 32 20,
    .mul 115 30,
    .sub 32 116,
    .exp 117,
    .add 108 30,
    .add 13 30,
    .int 115 119 120,
    .int 115 30 120,
    .sub 121 122,
    .mul 118 123,
    .mul 114 124,
    .add 113 125,
    .sub 107 8,
    .mul 21 127,
    .mul 17 5,
    .inv 14,
    .mul 8 130,
    .inv 104,
    .mul 8 132,
    .sub 131 133,
    .mul 129 134,
    .add 128 135,
    .sub 0 16,
    .add 137 66,
    .add 138 136,
    .sub 16 15,
    .mul 107 140,
    .add 139 141,
    .sub 16 10,
    .mul 6 107,
    .add 7 144,
    .mul 142 75,
    .add 145 146,
    .mul 143 147,
    .mul 10 107,
    .add 145 149,
    .sub 2 0,
    .sub 66 151,
    .sub 2 15,
    .sub 66 153,
    .sub 85 2,
    .mul 13 13,
    .mul 126 156,
    .sub 129 157,
    .sub 15 10,
    .mul 6 5,
    .mul 14 14,
    .mul 7 161,
    .inv 162,
    .mul 160 163,
    .mul 112 75,
    .add 164 165,
    .mul 159 166,
    .sub 150 167]
  condOut := [6, 7, 10, 12, 4, 1, 24, 69, 43, 72, 82, 84, 86, 89, 80, 99, 5, 0, 100, 140, 108, 143, 152, 154, 155, 158, 150, 168]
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
    .rat 1 65536,
    .mul 19 29,
    .rat 0 1,
    .sub 31 30,
    .exp 32,
    .add 23 29,
    .add 28 29,
    .int 19 34 35,
    .int 19 29 35,
    .sub 36 37,
    .mul 33 38,
    .mul 27 39,
    .sub 25 40,
    .sub 3 13,
    .mul 22 42,
    .sub 31 43,
    .exp 44,
    .sub 9 41,
    .mul 45 46,
    .inv 7,
    .mul 4 48,
    .sub 31 22,
    .int 50 42 14,
    .mul 49 51,
    .add 47 52,
    .sub 41 9,
    .mul 17 54,
    .mul 16 4,
    .inv 15,
    .mul 9 57,
    .inv 28,
    .mul 9 59,
    .sub 58 60,
    .mul 56 61,
    .add 55 62,
    .sub 1 13,
    .mul 16 11,
    .add 64 65,
    .add 66 63,
    .sub 13 12,
    .mul 41 68,
    .add 67 69,
    .sub 13 11,
    .mul 7 41,
    .add 6 72,
    .inv 16,
    .mul 70 74,
    .add 73 75,
    .mul 71 76,
    .mul 8 42,
    .add 13 78,
    .mul 22 78,
    .sub 31 80,
    .exp 81,
    .mul 82 46,
    .sub 79 11,
    .int 50 78 84,
    .mul 49 85,
    .add 83 86,
    .inv 84,
    .mul 9 88,
    .add 6 7,
    .add 79 11,
    .mul 91 22,
    .sub 9 92,
    .mul 90 93,
    .mul 87 94,
    .mul 4 89,
    .mul 90 48,
    .mul 65 6,
    .mul 98 48,
    .mul 99 89,
    .add 97 100,
    .mul 96 101,
    .add 95 102,
    .add 103 79,
    .sub 11 3,
    .mul 105 74,
    .add 104 106,
    .sub 107 6,
    .inv 14,
    .mul 4 109,
    .sub 108 110,
    .mul 7 53,
    .sub 111 112,
    .sub 14 0,
    .mul 22 114,
    .exp 115,
    .mul 5 48,
    .add 14 11,
    .int 22 114 118,
    .mul 117 119,
    .sub 116 120,
    .sub 2 15,
    .mul 19 122,
    .sub 31 123,
    .exp 124,
    .sub 9 121,
    .mul 125 126,
    .mul 5 26,
    .sub 31 19,
    .mul 129 29,
    .sub 31 130,
    .exp 131,
    .add 122 29,
    .add 12 29,
    .int 129 133 134,
    .int 129 29 134,
    .sub 135 136,
    .mul 132 137,
    .mul 128 138,
    .add 127 139,
    .sub 121 9,
    .mul 20 141,
    .mul 16 5,
    .inv 13,
    .mul 9 144,
    .inv 118,
    .mul 9 146,
    .sub 145 147,
    .mul 143 148,
    .add 142 149,
    .sub 0 15,
    .add 151 65,
    .add 152 150,
    .sub 15 14,
    .mul 121 154,
    .add 153 155,
    .sub 15 11,
    .mul 6 121,
    .add 7 158,
    .mul 156 74,
    .add 159 160,
    .mul 157 161,
    .mul 8 122,
    .add 15 163,
    .mul 19 163,
    .sub 31 165,
    .exp 166,
    .mul 167 126,
    .sub 164 11,
    .add 163 29,
    .add 169 29,
    .int 129 170 171,
    .int 129 29 171,
    .sub 172 173,
    .mul 132 174,
    .mul 128 175,
    .add 168 176,
    .inv 169,
    .mul 9 178,
    .add 7 6,
    .add 164 11,
    .mul 181 19,
    .sub 9 182,
    .mul 180 183,
    .mul 177 184,
    .mul 5 179,
    .mul 180 26,
    .mul 65 7,
    .mul 188 26,
    .mul 189 179,
    .add 187 190,
    .mul 186 191,
    .add 185 192,
    .add 193 164,
    .sub 11 2,
    .mul 195 74,
    .add 194 196,
    .sub 197 7,
    .inv 12,
    .mul 5 199,
    .sub 198 200,
    .mul 6 140,
    .sub 201 202]
  iiiOut := [113, 203]
  subs := N

lemma eq0 (v : Fin 6 → ℝ) (y x : ℝ) :
    evalAt (progs 0).eq ((progs 0).eqOut 0) v y x
      = (sJs y (1 - y - x) (v 4) (v 1) ((v 2) - (1 - y - x))) * ((((v 2) - (1 - y - x)) + (1 - y - x)) * (((v 2) - (1 - y - x)) + (1 - y - x))) - 2 * (v 4) := by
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
    let t28 : ℝ := ((1 : Int) : ℝ) / ((65536 : Int) : ℝ)
    let t29 : ℝ := (t18) * (t28)
    let t30 : ℝ := ((0 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t31 : ℝ := t30 - t29
    let t32 : ℝ := Real.exp (t31)
    let t33 : ℝ := t22 + t28
    let t34 : ℝ := t27 + t28
    let t35 : ℝ := J 0 2 (t18) (t33) (t34)
    let t36 : ℝ := J 0 2 (t18) (t28) (t34)
    let t37 : ℝ := t35 - t36
    let t38 : ℝ := (t32) * (t37)
    let t39 : ℝ := (t26) * (t38)
    let t40 : ℝ := t24 - t39
    let t55 : ℝ := (t15) * (v 4)
    let t77 : ℝ := (t27) * (t27)
    let t78 : ℝ := (t40) * (t77)
    let t79 : ℝ := t78 - t55
    t79) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJs, KAJs, KBJs, intUJs, fJs, FbJs, KBJt, intUJt, sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma eq1 (v : Fin 6 → ℝ) (y x : ℝ) :
    evalAt (progs 0).eq ((progs 0).eqOut 1) v y x
      = KAJs y x (1 - y - x) (v 4) (v 1) ((v 2) - (1 - y - x)) ((v 0) + (1 - y - x)) - (v 4) := by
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
    let t28 : ℝ := ((1 : Int) : ℝ) / ((65536 : Int) : ℝ)
    let t29 : ℝ := (t18) * (t28)
    let t30 : ℝ := ((0 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t31 : ℝ := t30 - t29
    let t32 : ℝ := Real.exp (t31)
    let t33 : ℝ := t22 + t28
    let t34 : ℝ := t27 + t28
    let t35 : ℝ := J 0 2 (t18) (t33) (t34)
    let t36 : ℝ := J 0 2 (t18) (t28) (t34)
    let t37 : ℝ := t35 - t36
    let t38 : ℝ := (t32) * (t37)
    let t39 : ℝ := (t26) * (t38)
    let t40 : ℝ := t24 - t39
    let t53 : ℝ := t40 - t8
    let t54 : ℝ := (t16) * (t53)
    let t55 : ℝ := (t15) * (v 4)
    let t56 : ℝ := (t14)⁻¹
    let t57 : ℝ := (t8) * (t56)
    let t58 : ℝ := (t27)⁻¹
    let t59 : ℝ := (t8) * (t58)
    let t60 : ℝ := t57 - t59
    let t61 : ℝ := (t55) * (t60)
    let t62 : ℝ := t54 + t61
    let t63 : ℝ := v 1 - t12
    let t64 : ℝ := (t15) * (t10)
    let t65 : ℝ := t63 + t64
    let t66 : ℝ := t65 + t62
    let t67 : ℝ := t12 - t11
    let t68 : ℝ := (t40) * (t67)
    let t69 : ℝ := t66 + t68
    let t70 : ℝ := t12 - t10
    let t71 : ℝ := (x) * (t40)
    let t72 : ℝ := y + t71
    let t73 : ℝ := (t15)⁻¹
    let t74 : ℝ := (t69) * (t73)
    let t75 : ℝ := t72 + t74
    let t76 : ℝ := (t70) * (t75)
    let t80 : ℝ := t76 - v 4
    t80) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJs, KAJs, KBJs, intUJs, fJs, FbJs, KBJt, intUJt, sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma eq2 (v : Fin 6 → ℝ) (y x : ℝ) :
    evalAt (progs 0).eq ((progs 0).eqOut 2) v y x
      = KBJs y x (1 - y - x) (v 4) (v 1) ((v 2) - (1 - y - x)) ((v 0) + (1 - y - x)) (v 3) - (v 4) := by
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
    let t28 : ℝ := ((1 : Int) : ℝ) / ((65536 : Int) : ℝ)
    let t29 : ℝ := (t18) * (t28)
    let t30 : ℝ := ((0 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t31 : ℝ := t30 - t29
    let t32 : ℝ := Real.exp (t31)
    let t33 : ℝ := t22 + t28
    let t34 : ℝ := t27 + t28
    let t35 : ℝ := J 0 2 (t18) (t33) (t34)
    let t36 : ℝ := J 0 2 (t18) (t28) (t34)
    let t37 : ℝ := t35 - t36
    let t38 : ℝ := (t32) * (t37)
    let t39 : ℝ := (t26) * (t38)
    let t40 : ℝ := t24 - t39
    let t41 : ℝ := v 3 - t12
    let t42 : ℝ := (t21) * (t41)
    let t43 : ℝ := t30 - t42
    let t44 : ℝ := Real.exp (t43)
    let t45 : ℝ := t8 - t40
    let t46 : ℝ := (t44) * (t45)
    let t47 : ℝ := (x)⁻¹
    let t48 : ℝ := (v 4) * (t47)
    let t49 : ℝ := t30 - t21
    let t50 : ℝ := J 0 2 (t49) (t41) (t13)
    let t51 : ℝ := (t48) * (t50)
    let t52 : ℝ := t46 + t51
    let t55 : ℝ := (t15) * (v 4)
    let t67 : ℝ := t12 - t11
    let t68 : ℝ := (t40) * (t67)
    let t70 : ℝ := t12 - t10
    let t73 : ℝ := (t15)⁻¹
    let t81 : ℝ := (t70)⁻¹
    let t82 : ℝ := (t8) * (t81)
    let t83 : ℝ := (t13)⁻¹
    let t84 : ℝ := (t8) * (t83)
    let t85 : ℝ := t82 - t84
    let t86 : ℝ := (t55) * (t85)
    let t87 : ℝ := t52 - t45
    let t88 : ℝ := (t19) * (t87)
    let t89 : ℝ := t86 - t88
    let t90 : ℝ := t41 - t89
    let t91 : ℝ := t68 + t90
    let t92 : ℝ := (y) * (t40)
    let t93 : ℝ := (t91) * (t73)
    let t94 : ℝ := t92 + t93
    let t95 : ℝ := (t27) * (t94)
    let t96 : ℝ := t95 - v 4
    t96) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJs, KAJs, KBJs, intUJs, fJs, FbJs, KBJt, intUJt, sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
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
    let t47 : ℝ := (x)⁻¹
    let t97 : ℝ := t13 - v 0
    let t98 : ℝ := (t21) * (t97)
    let t99 : ℝ := Real.exp (t98)
    let t100 : ℝ := (v 5) * (t47)
    let t101 : ℝ := t13 + t10
    let t102 : ℝ := J 0 2 (t21) (t97) (t101)
    let t103 : ℝ := (t100) * (t102)
    let t104 : ℝ := t99 - t103
    let t126 : ℝ := (t15) * (v 5)
    let t146 : ℝ := (t101) * (t101)
    let t147 : ℝ := (t104) * (t146)
    let t148 : ℝ := t147 - t126
    t148) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJs, KAJs, KBJs, intUJs, fJs, FbJs, KBJt, intUJt, sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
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
    let t47 : ℝ := (x)⁻¹
    let t64 : ℝ := (t15) * (t10)
    let t73 : ℝ := (t15)⁻¹
    let t97 : ℝ := t13 - v 0
    let t98 : ℝ := (t21) * (t97)
    let t99 : ℝ := Real.exp (t98)
    let t100 : ℝ := (v 5) * (t47)
    let t101 : ℝ := t13 + t10
    let t102 : ℝ := J 0 2 (t21) (t97) (t101)
    let t103 : ℝ := (t100) * (t102)
    let t104 : ℝ := t99 - t103
    let t124 : ℝ := t104 - t8
    let t125 : ℝ := (t19) * (t124)
    let t126 : ℝ := (t15) * (v 5)
    let t127 : ℝ := (t12)⁻¹
    let t128 : ℝ := (t8) * (t127)
    let t129 : ℝ := (t101)⁻¹
    let t130 : ℝ := (t8) * (t129)
    let t131 : ℝ := t128 - t130
    let t132 : ℝ := (t126) * (t131)
    let t133 : ℝ := t125 + t132
    let t134 : ℝ := v 0 - t14
    let t135 : ℝ := t134 + t64
    let t136 : ℝ := t135 + t133
    let t137 : ℝ := t14 - t13
    let t138 : ℝ := (t104) * (t137)
    let t139 : ℝ := t136 + t138
    let t140 : ℝ := t14 - t10
    let t141 : ℝ := (y) * (t104)
    let t142 : ℝ := x + t141
    let t143 : ℝ := (t139) * (t73)
    let t144 : ℝ := t142 + t143
    let t145 : ℝ := (t140) * (t144)
    let t149 : ℝ := t145 - v 5
    t149) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJs, KAJs, KBJs, intUJs, fJs, FbJs, KBJt, intUJt, sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma eq5 (v : Fin 6 → ℝ) (y x : ℝ) :
    evalAt (progs 0).eq ((progs 0).eqOut 5) v y x
      = KBJt x y (1 - y - x) (v 5) (v 0) ((v 3) - (1 - y - x)) ((v 1) + (1 - y - x)) (v 2) - (v 5) := by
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
    let t28 : ℝ := ((1 : Int) : ℝ) / ((65536 : Int) : ℝ)
    let t30 : ℝ := ((0 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t47 : ℝ := (x)⁻¹
    let t73 : ℝ := (t15)⁻¹
    let t97 : ℝ := t13 - v 0
    let t98 : ℝ := (t21) * (t97)
    let t99 : ℝ := Real.exp (t98)
    let t100 : ℝ := (v 5) * (t47)
    let t101 : ℝ := t13 + t10
    let t102 : ℝ := J 0 2 (t21) (t97) (t101)
    let t103 : ℝ := (t100) * (t102)
    let t104 : ℝ := t99 - t103
    let t105 : ℝ := v 2 - t14
    let t106 : ℝ := (t18) * (t105)
    let t107 : ℝ := t30 - t106
    let t108 : ℝ := Real.exp (t107)
    let t109 : ℝ := t8 - t104
    let t110 : ℝ := (t108) * (t109)
    let t111 : ℝ := (v 5) * (t25)
    let t112 : ℝ := t30 - t18
    let t113 : ℝ := (t112) * (t28)
    let t114 : ℝ := t30 - t113
    let t115 : ℝ := Real.exp (t114)
    let t116 : ℝ := t105 + t28
    let t117 : ℝ := t11 + t28
    let t118 : ℝ := J 0 2 (t112) (t116) (t117)
    let t119 : ℝ := J 0 2 (t112) (t28) (t117)
    let t120 : ℝ := t118 - t119
    let t121 : ℝ := (t115) * (t120)
    let t122 : ℝ := (t111) * (t121)
    let t123 : ℝ := t110 + t122
    let t126 : ℝ := (t15) * (v 5)
    let t137 : ℝ := t14 - t13
    let t138 : ℝ := (t104) * (t137)
    let t140 : ℝ := t14 - t10
    let t150 : ℝ := (t140)⁻¹
    let t151 : ℝ := (t8) * (t150)
    let t152 : ℝ := (t11)⁻¹
    let t153 : ℝ := (t8) * (t152)
    let t154 : ℝ := t151 - t153
    let t155 : ℝ := (t126) * (t154)
    let t156 : ℝ := t123 - t109
    let t157 : ℝ := (t16) * (t156)
    let t158 : ℝ := t155 - t157
    let t159 : ℝ := t105 - t158
    let t160 : ℝ := t138 + t159
    let t161 : ℝ := (x) * (t104)
    let t162 : ℝ := (t160) * (t73)
    let t163 : ℝ := t161 + t162
    let t164 : ℝ := (t101) * (t163)
    let t165 : ℝ := t164 - v 5
    t165) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJs, KAJs, KBJs, intUJs, fJs, FbJs, KBJt, intUJt, sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c0 (v : Fin 6 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 6 v y x
      = y := by
  refine Eq.trans (b :=
    y) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJs, KAJs, KBJs, intUJs, fJs, FbJs, KBJt, intUJt, sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c1 (v : Fin 6 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 7 v y x
      = x := by
  refine Eq.trans (b :=
    x) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJs, KAJs, KBJs, intUJs, fJs, FbJs, KBJt, intUJt, sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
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
  all_goals (try simp only [sJs, KAJs, KBJs, intUJs, fJs, FbJs, KBJt, intUJt, sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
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
  all_goals (try simp only [sJs, KAJs, KBJs, intUJs, fJs, FbJs, KBJt, intUJt, sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c4 (v : Fin 6 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 4 v y x
      = (v 4) := by
  refine Eq.trans (b :=
    v 4) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJs, KAJs, KBJs, intUJs, fJs, FbJs, KBJt, intUJt, sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c5 (v : Fin 6 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 1 v y x
      = (v 1) := by
  refine Eq.trans (b :=
    v 1) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJs, KAJs, KBJs, intUJs, fJs, FbJs, KBJt, intUJt, sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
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
  all_goals (try simp only [sJs, KAJs, KBJs, intUJs, fJs, FbJs, KBJt, intUJt, sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c7 (v : Fin 6 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 69 v y x
      = ((v 0) + (1 - y - x)) - ((v 2) - (1 - y - x)) := by
  refine Eq.trans (b :=
    let t8 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t9 : ℝ := t8 - y
    let t10 : ℝ := t9 - x
    let t13 : ℝ := v 2 - t10
    let t14 : ℝ := v 0 + t10
    let t69 : ℝ := t14 - t13
    t69) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJs, KAJs, KBJs, intUJs, fJs, FbJs, KBJt, intUJt, sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c8 (v : Fin 6 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 43 v y x
      = (v 3) - ((v 0) + (1 - y - x)) := by
  refine Eq.trans (b :=
    let t8 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t9 : ℝ := t8 - y
    let t10 : ℝ := t9 - x
    let t14 : ℝ := v 0 + t10
    let t43 : ℝ := v 3 - t14
    t43) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJs, KAJs, KBJs, intUJs, fJs, FbJs, KBJt, intUJt, sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c9 (v : Fin 6 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 72 v y x
      = ((v 0) + (1 - y - x)) - (1 - y - x) := by
  refine Eq.trans (b :=
    let t8 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t9 : ℝ := t8 - y
    let t10 : ℝ := t9 - x
    let t14 : ℝ := v 0 + t10
    let t72 : ℝ := t14 - t10
    t72) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJs, KAJs, KBJs, intUJs, fJs, FbJs, KBJt, intUJt, sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c10 (v : Fin 6 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 82 v y x
      = 2 * (1 - y - x) - ((v 3) - (v 1)) := by
  refine Eq.trans (b :=
    let t8 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t9 : ℝ := t8 - y
    let t10 : ℝ := t9 - x
    let t17 : ℝ := ((2 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t66 : ℝ := (t17) * (t10)
    let t81 : ℝ := v 3 - v 1
    let t82 : ℝ := t66 - t81
    t82) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJs, KAJs, KBJs, intUJs, fJs, FbJs, KBJt, intUJt, sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c11 (v : Fin 6 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 84 v y x
      = 2 * (1 - y - x) - ((v 3) - ((v 2) - (1 - y - x))) := by
  refine Eq.trans (b :=
    let t8 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t9 : ℝ := t8 - y
    let t10 : ℝ := t9 - x
    let t13 : ℝ := v 2 - t10
    let t17 : ℝ := ((2 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t66 : ℝ := (t17) * (t10)
    let t83 : ℝ := v 3 - t13
    let t84 : ℝ := t66 - t83
    t84) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJs, KAJs, KBJs, intUJs, fJs, FbJs, KBJt, intUJt, sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c12 (v : Fin 6 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 86 v y x
      = 3 - (v 3) := by
  refine Eq.trans (b :=
    let t85 : ℝ := ((3 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t86 : ℝ := t85 - v 3
    t86) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJs, KAJs, KBJs, intUJs, fJs, FbJs, KBJt, intUJt, sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c13 (v : Fin 6 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 89 v y x
      = 2 * (v 4) - (FbJ x (1 - y - x) (v 4) (sJs y (1 - y - x) (v 4) (v 1) ((v 2) - (1 - y - x))) ((v 0) + (1 - y - x)) (v 3)) * (((v 3) - (1 - y - x)) * ((v 3) - (1 - y - x))) := by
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
    let t30 : ℝ := ((1 : Int) : ℝ) / ((65536 : Int) : ℝ)
    let t31 : ℝ := (t20) * (t30)
    let t32 : ℝ := ((0 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t33 : ℝ := t32 - t31
    let t34 : ℝ := Real.exp (t33)
    let t35 : ℝ := t24 + t30
    let t36 : ℝ := t29 + t30
    let t37 : ℝ := J 0 2 (t20) (t35) (t36)
    let t38 : ℝ := J 0 2 (t20) (t30) (t36)
    let t39 : ℝ := t37 - t38
    let t40 : ℝ := (t34) * (t39)
    let t41 : ℝ := (t28) * (t40)
    let t42 : ℝ := t26 - t41
    let t43 : ℝ := v 3 - t14
    let t44 : ℝ := (t23) * (t43)
    let t45 : ℝ := t32 - t44
    let t46 : ℝ := Real.exp (t45)
    let t47 : ℝ := t8 - t42
    let t48 : ℝ := (t46) * (t47)
    let t49 : ℝ := (x)⁻¹
    let t50 : ℝ := (v 4) * (t49)
    let t51 : ℝ := t32 - t23
    let t52 : ℝ := J 0 2 (t51) (t43) (t15)
    let t53 : ℝ := (t50) * (t52)
    let t54 : ℝ := t48 + t53
    let t57 : ℝ := (t17) * (v 4)
    let t87 : ℝ := (t15) * (t15)
    let t88 : ℝ := (t54) * (t87)
    let t89 : ℝ := t57 - t88
    t89) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJs, KAJs, KBJs, intUJs, fJs, FbJs, KBJt, intUJt, sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c14 (v : Fin 6 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 80 v y x
      = (y + x * (sJs y (1 - y - x) (v 4) (v 1) ((v 2) - (1 - y - x))) + (1 - y - x) * (sJs y (1 - y - x) (v 4) (v 1) ((v 2) - (1 - y - x)))) := by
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
    let t30 : ℝ := ((1 : Int) : ℝ) / ((65536 : Int) : ℝ)
    let t31 : ℝ := (t20) * (t30)
    let t32 : ℝ := ((0 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t33 : ℝ := t32 - t31
    let t34 : ℝ := Real.exp (t33)
    let t35 : ℝ := t24 + t30
    let t36 : ℝ := t29 + t30
    let t37 : ℝ := J 0 2 (t20) (t35) (t36)
    let t38 : ℝ := J 0 2 (t20) (t30) (t36)
    let t39 : ℝ := t37 - t38
    let t40 : ℝ := (t34) * (t39)
    let t41 : ℝ := (t28) * (t40)
    let t42 : ℝ := t26 - t41
    let t73 : ℝ := (x) * (t42)
    let t74 : ℝ := y + t73
    let t79 : ℝ := (t10) * (t42)
    let t80 : ℝ := t74 + t79
    t80) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJs, KAJs, KBJs, intUJs, fJs, FbJs, KBJt, intUJt, sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c15 (v : Fin 6 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 99 v y x
      = (y + x * (sJs y (1 - y - x) (v 4) (v 1) ((v 2) - (1 - y - x))) + (1 - y - x) * (sJs y (1 - y - x) (v 4) (v 1) ((v 2) - (1 - y - x)))) - (((v 2) - (1 - y - x)) - (1 - y - x)) * (x * (v 4) / (y * (((v 1) + (1 - y - x)) * ((v 1) + (1 - y - x)))) + (1 - (sJs y (1 - y - x) (v 4) (v 1) ((v 2) - (1 - y - x)))) / 2) := by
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
    let t30 : ℝ := ((1 : Int) : ℝ) / ((65536 : Int) : ℝ)
    let t31 : ℝ := (t20) * (t30)
    let t32 : ℝ := ((0 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t33 : ℝ := t32 - t31
    let t34 : ℝ := Real.exp (t33)
    let t35 : ℝ := t24 + t30
    let t36 : ℝ := t29 + t30
    let t37 : ℝ := J 0 2 (t20) (t35) (t36)
    let t38 : ℝ := J 0 2 (t20) (t30) (t36)
    let t39 : ℝ := t37 - t38
    let t40 : ℝ := (t34) * (t39)
    let t41 : ℝ := (t28) * (t40)
    let t42 : ℝ := t26 - t41
    let t47 : ℝ := t8 - t42
    let t73 : ℝ := (x) * (t42)
    let t74 : ℝ := y + t73
    let t75 : ℝ := (t17)⁻¹
    let t79 : ℝ := (t10) * (t42)
    let t80 : ℝ := t74 + t79
    let t90 : ℝ := t13 - t10
    let t91 : ℝ := (x) * (v 4)
    let t92 : ℝ := (t16) * (t16)
    let t93 : ℝ := (y) * (t92)
    let t94 : ℝ := (t93)⁻¹
    let t95 : ℝ := (t91) * (t94)
    let t96 : ℝ := (t47) * (t75)
    let t97 : ℝ := t95 + t96
    let t98 : ℝ := (t90) * (t97)
    let t99 : ℝ := t80 - t98
    t99) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJs, KAJs, KBJs, intUJs, fJs, FbJs, KBJt, intUJt, sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c16 (v : Fin 6 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 5 v y x
      = (v 5) := by
  refine Eq.trans (b :=
    v 5) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJs, KAJs, KBJs, intUJs, fJs, FbJs, KBJt, intUJt, sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c17 (v : Fin 6 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 0 v y x
      = (v 0) := by
  refine Eq.trans (b :=
    v 0) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJs, KAJs, KBJs, intUJs, fJs, FbJs, KBJt, intUJt, sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c18 (v : Fin 6 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 100 v y x
      = ((v 3) - (1 - y - x)) - (v 0) := by
  refine Eq.trans (b :=
    let t8 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t9 : ℝ := t8 - y
    let t10 : ℝ := t9 - x
    let t15 : ℝ := v 3 - t10
    let t100 : ℝ := t15 - v 0
    t100) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJs, KAJs, KBJs, intUJs, fJs, FbJs, KBJt, intUJt, sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c19 (v : Fin 6 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 140 v y x
      = ((v 1) + (1 - y - x)) - ((v 3) - (1 - y - x)) := by
  refine Eq.trans (b :=
    let t8 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t9 : ℝ := t8 - y
    let t10 : ℝ := t9 - x
    let t15 : ℝ := v 3 - t10
    let t16 : ℝ := v 1 + t10
    let t140 : ℝ := t16 - t15
    t140) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJs, KAJs, KBJs, intUJs, fJs, FbJs, KBJt, intUJt, sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c20 (v : Fin 6 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 108 v y x
      = (v 2) - ((v 1) + (1 - y - x)) := by
  refine Eq.trans (b :=
    let t8 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t9 : ℝ := t8 - y
    let t10 : ℝ := t9 - x
    let t16 : ℝ := v 1 + t10
    let t108 : ℝ := v 2 - t16
    t108) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJs, KAJs, KBJs, intUJs, fJs, FbJs, KBJt, intUJt, sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c21 (v : Fin 6 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 143 v y x
      = ((v 1) + (1 - y - x)) - (1 - y - x) := by
  refine Eq.trans (b :=
    let t8 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t9 : ℝ := t8 - y
    let t10 : ℝ := t9 - x
    let t16 : ℝ := v 1 + t10
    let t143 : ℝ := t16 - t10
    t143) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJs, KAJs, KBJs, intUJs, fJs, FbJs, KBJt, intUJt, sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c22 (v : Fin 6 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 152 v y x
      = 2 * (1 - y - x) - ((v 2) - (v 0)) := by
  refine Eq.trans (b :=
    let t8 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t9 : ℝ := t8 - y
    let t10 : ℝ := t9 - x
    let t17 : ℝ := ((2 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t66 : ℝ := (t17) * (t10)
    let t151 : ℝ := v 2 - v 0
    let t152 : ℝ := t66 - t151
    t152) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJs, KAJs, KBJs, intUJs, fJs, FbJs, KBJt, intUJt, sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c23 (v : Fin 6 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 154 v y x
      = 2 * (1 - y - x) - ((v 2) - ((v 3) - (1 - y - x))) := by
  refine Eq.trans (b :=
    let t8 : ℝ := ((1 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t9 : ℝ := t8 - y
    let t10 : ℝ := t9 - x
    let t15 : ℝ := v 3 - t10
    let t17 : ℝ := ((2 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t66 : ℝ := (t17) * (t10)
    let t153 : ℝ := v 2 - t15
    let t154 : ℝ := t66 - t153
    t154) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJs, KAJs, KBJs, intUJs, fJs, FbJs, KBJt, intUJt, sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c24 (v : Fin 6 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 155 v y x
      = 3 - (v 2) := by
  refine Eq.trans (b :=
    let t85 : ℝ := ((3 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t155 : ℝ := t85 - v 2
    t155) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJs, KAJs, KBJs, intUJs, fJs, FbJs, KBJt, intUJt, sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c25 (v : Fin 6 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 158 v y x
      = 2 * (v 5) - (FbJs y (1 - y - x) (v 5) (sJ x (1 - y - x) (v 5) (v 0) ((v 3) - (1 - y - x))) ((v 1) + (1 - y - x)) (v 2)) * (((v 2) - (1 - y - x)) * ((v 2) - (1 - y - x))) := by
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
    let t30 : ℝ := ((1 : Int) : ℝ) / ((65536 : Int) : ℝ)
    let t32 : ℝ := ((0 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t49 : ℝ := (x)⁻¹
    let t100 : ℝ := t15 - v 0
    let t101 : ℝ := (t23) * (t100)
    let t102 : ℝ := Real.exp (t101)
    let t103 : ℝ := (v 5) * (t49)
    let t104 : ℝ := t15 + t10
    let t105 : ℝ := J 0 2 (t23) (t100) (t104)
    let t106 : ℝ := (t103) * (t105)
    let t107 : ℝ := t102 - t106
    let t108 : ℝ := v 2 - t16
    let t109 : ℝ := (t20) * (t108)
    let t110 : ℝ := t32 - t109
    let t111 : ℝ := Real.exp (t110)
    let t112 : ℝ := t8 - t107
    let t113 : ℝ := (t111) * (t112)
    let t114 : ℝ := (v 5) * (t27)
    let t115 : ℝ := t32 - t20
    let t116 : ℝ := (t115) * (t30)
    let t117 : ℝ := t32 - t116
    let t118 : ℝ := Real.exp (t117)
    let t119 : ℝ := t108 + t30
    let t120 : ℝ := t13 + t30
    let t121 : ℝ := J 0 2 (t115) (t119) (t120)
    let t122 : ℝ := J 0 2 (t115) (t30) (t120)
    let t123 : ℝ := t121 - t122
    let t124 : ℝ := (t118) * (t123)
    let t125 : ℝ := (t114) * (t124)
    let t126 : ℝ := t113 + t125
    let t129 : ℝ := (t17) * (v 5)
    let t156 : ℝ := (t13) * (t13)
    let t157 : ℝ := (t126) * (t156)
    let t158 : ℝ := t129 - t157
    t158) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJs, KAJs, KBJs, intUJs, fJs, FbJs, KBJt, intUJt, sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c26 (v : Fin 6 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 150 v y x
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
    let t49 : ℝ := (x)⁻¹
    let t100 : ℝ := t15 - v 0
    let t101 : ℝ := (t23) * (t100)
    let t102 : ℝ := Real.exp (t101)
    let t103 : ℝ := (v 5) * (t49)
    let t104 : ℝ := t15 + t10
    let t105 : ℝ := J 0 2 (t23) (t100) (t104)
    let t106 : ℝ := (t103) * (t105)
    let t107 : ℝ := t102 - t106
    let t144 : ℝ := (y) * (t107)
    let t145 : ℝ := x + t144
    let t149 : ℝ := (t10) * (t107)
    let t150 : ℝ := t145 + t149
    t150) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJs, KAJs, KBJs, intUJs, fJs, FbJs, KBJt, intUJt, sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma c27 (v : Fin 6 → ℝ) (y x : ℝ) :
    evalAt (progs 0).cond 168 v y x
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
    let t49 : ℝ := (x)⁻¹
    let t75 : ℝ := (t17)⁻¹
    let t100 : ℝ := t15 - v 0
    let t101 : ℝ := (t23) * (t100)
    let t102 : ℝ := Real.exp (t101)
    let t103 : ℝ := (v 5) * (t49)
    let t104 : ℝ := t15 + t10
    let t105 : ℝ := J 0 2 (t23) (t100) (t104)
    let t106 : ℝ := (t103) * (t105)
    let t107 : ℝ := t102 - t106
    let t112 : ℝ := t8 - t107
    let t144 : ℝ := (y) * (t107)
    let t145 : ℝ := x + t144
    let t149 : ℝ := (t10) * (t107)
    let t150 : ℝ := t145 + t149
    let t159 : ℝ := t15 - t10
    let t160 : ℝ := (y) * (v 5)
    let t161 : ℝ := (t14) * (t14)
    let t162 : ℝ := (x) * (t161)
    let t163 : ℝ := (t162)⁻¹
    let t164 : ℝ := (t160) * (t163)
    let t165 : ℝ := (t112) * (t75)
    let t166 : ℝ := t164 + t165
    let t167 : ℝ := (t159) * (t166)
    let t168 : ℝ := t150 - t167
    t168) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJs, KAJs, KBJs, intUJs, fJs, FbJs, KBJt, intUJt, sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma iii0 (v : Fin 6 → ℝ) (y x u : ℝ) :
    (rrun (progs 0).iii (List.ofFn (Fin.snoc (snoc2 v y x) u))).getD 113 0
      = phiJ y x (1 - y - x) (v 4) (v 3) (FbJ x (1 - y - x) (v 4) (sJs y (1 - y - x) (v 4) (v 1) ((v 2) - (1 - y - x))) ((v 0) + (1 - y - x)) (v 3)) (((v 0) + (1 - y - x)) + (u * ((v 3) - ((v 0) + (1 - y - x))))) (fJ x (1 - y - x) (v 4) (1 - (sJs y (1 - y - x) (v 4) (v 1) ((v 2) - (1 - y - x)))) (u * ((v 3) - ((v 0) + (1 - y - x)))) (((v 0) + (1 - y - x)) + (u * ((v 3) - ((v 0) + (1 - y - x)))))) := by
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
    let t29 : ℝ := ((1 : Int) : ℝ) / ((65536 : Int) : ℝ)
    let t30 : ℝ := (t19) * (t29)
    let t31 : ℝ := ((0 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t32 : ℝ := t31 - t30
    let t33 : ℝ := Real.exp (t32)
    let t34 : ℝ := t23 + t29
    let t35 : ℝ := t28 + t29
    let t36 : ℝ := J 0 2 (t19) (t34) (t35)
    let t37 : ℝ := J 0 2 (t19) (t29) (t35)
    let t38 : ℝ := t36 - t37
    let t39 : ℝ := (t33) * (t38)
    let t40 : ℝ := (t27) * (t39)
    let t41 : ℝ := t25 - t40
    let t42 : ℝ := v 3 - t13
    let t43 : ℝ := (t22) * (t42)
    let t44 : ℝ := t31 - t43
    let t45 : ℝ := Real.exp (t44)
    let t46 : ℝ := t9 - t41
    let t47 : ℝ := (t45) * (t46)
    let t48 : ℝ := (x)⁻¹
    let t49 : ℝ := (v 4) * (t48)
    let t50 : ℝ := t31 - t22
    let t51 : ℝ := J 0 2 (t50) (t42) (t14)
    let t52 : ℝ := (t49) * (t51)
    let t53 : ℝ := t47 + t52
    let t65 : ℝ := (t16) * (t11)
    let t74 : ℝ := (t16)⁻¹
    let t78 : ℝ := (u) * (t42)
    let t79 : ℝ := t13 + t78
    let t80 : ℝ := (t22) * (t78)
    let t81 : ℝ := t31 - t80
    let t82 : ℝ := Real.exp (t81)
    let t83 : ℝ := (t82) * (t46)
    let t84 : ℝ := t79 - t11
    let t85 : ℝ := J 0 2 (t50) (t78) (t84)
    let t86 : ℝ := (t49) * (t85)
    let t87 : ℝ := t83 + t86
    let t88 : ℝ := (t84)⁻¹
    let t89 : ℝ := (t9) * (t88)
    let t90 : ℝ := y + x
    let t91 : ℝ := t79 + t11
    let t92 : ℝ := (t91) * (t22)
    let t93 : ℝ := t9 - t92
    let t94 : ℝ := (t90) * (t93)
    let t95 : ℝ := (t87) * (t94)
    let t96 : ℝ := (v 4) * (t89)
    let t97 : ℝ := (t90) * (t48)
    let t98 : ℝ := (t65) * (y)
    let t99 : ℝ := (t98) * (t48)
    let t100 : ℝ := (t99) * (t89)
    let t101 : ℝ := t97 + t100
    let t102 : ℝ := (t96) * (t101)
    let t103 : ℝ := t95 + t102
    let t104 : ℝ := t103 + t79
    let t105 : ℝ := t11 - v 3
    let t106 : ℝ := (t105) * (t74)
    let t107 : ℝ := t104 + t106
    let t108 : ℝ := t107 - y
    let t109 : ℝ := (t14)⁻¹
    let t110 : ℝ := (v 4) * (t109)
    let t111 : ℝ := t108 - t110
    let t112 : ℝ := (x) * (t53)
    let t113 : ℝ := t111 - t112
    t113) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJs, KAJs, KBJs, intUJs, fJs, FbJs, KBJt, intUJt, sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

lemma iii1 (v : Fin 6 → ℝ) (y x u : ℝ) :
    (rrun (progs 0).iii (List.ofFn (Fin.snoc (snoc2 v y x) u))).getD 203 0
      = phiJ x y (1 - y - x) (v 5) (v 2) (FbJs y (1 - y - x) (v 5) (sJ x (1 - y - x) (v 5) (v 0) ((v 3) - (1 - y - x))) ((v 1) + (1 - y - x)) (v 2)) (((v 1) + (1 - y - x)) + (u * ((v 2) - ((v 1) + (1 - y - x))))) (fJs y (1 - y - x) (v 5) (1 - (sJ x (1 - y - x) (v 5) (v 0) ((v 3) - (1 - y - x)))) (u * ((v 2) - ((v 1) + (1 - y - x)))) (((v 1) + (1 - y - x)) + (u * ((v 2) - ((v 1) + (1 - y - x)))))) := by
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
    let t29 : ℝ := ((1 : Int) : ℝ) / ((65536 : Int) : ℝ)
    let t31 : ℝ := ((0 : Int) : ℝ) / ((1 : Int) : ℝ)
    let t48 : ℝ := (x)⁻¹
    let t65 : ℝ := (t16) * (t11)
    let t74 : ℝ := (t16)⁻¹
    let t114 : ℝ := t14 - v 0
    let t115 : ℝ := (t22) * (t114)
    let t116 : ℝ := Real.exp (t115)
    let t117 : ℝ := (v 5) * (t48)
    let t118 : ℝ := t14 + t11
    let t119 : ℝ := J 0 2 (t22) (t114) (t118)
    let t120 : ℝ := (t117) * (t119)
    let t121 : ℝ := t116 - t120
    let t122 : ℝ := v 2 - t15
    let t123 : ℝ := (t19) * (t122)
    let t124 : ℝ := t31 - t123
    let t125 : ℝ := Real.exp (t124)
    let t126 : ℝ := t9 - t121
    let t127 : ℝ := (t125) * (t126)
    let t128 : ℝ := (v 5) * (t26)
    let t129 : ℝ := t31 - t19
    let t130 : ℝ := (t129) * (t29)
    let t131 : ℝ := t31 - t130
    let t132 : ℝ := Real.exp (t131)
    let t133 : ℝ := t122 + t29
    let t134 : ℝ := t12 + t29
    let t135 : ℝ := J 0 2 (t129) (t133) (t134)
    let t136 : ℝ := J 0 2 (t129) (t29) (t134)
    let t137 : ℝ := t135 - t136
    let t138 : ℝ := (t132) * (t137)
    let t139 : ℝ := (t128) * (t138)
    let t140 : ℝ := t127 + t139
    let t163 : ℝ := (u) * (t122)
    let t164 : ℝ := t15 + t163
    let t165 : ℝ := (t19) * (t163)
    let t166 : ℝ := t31 - t165
    let t167 : ℝ := Real.exp (t166)
    let t168 : ℝ := (t167) * (t126)
    let t169 : ℝ := t164 - t11
    let t170 : ℝ := t163 + t29
    let t171 : ℝ := t169 + t29
    let t172 : ℝ := J 0 2 (t129) (t170) (t171)
    let t173 : ℝ := J 0 2 (t129) (t29) (t171)
    let t174 : ℝ := t172 - t173
    let t175 : ℝ := (t132) * (t174)
    let t176 : ℝ := (t128) * (t175)
    let t177 : ℝ := t168 + t176
    let t178 : ℝ := (t169)⁻¹
    let t179 : ℝ := (t9) * (t178)
    let t180 : ℝ := x + y
    let t181 : ℝ := t164 + t11
    let t182 : ℝ := (t181) * (t19)
    let t183 : ℝ := t9 - t182
    let t184 : ℝ := (t180) * (t183)
    let t185 : ℝ := (t177) * (t184)
    let t186 : ℝ := (v 5) * (t179)
    let t187 : ℝ := (t180) * (t26)
    let t188 : ℝ := (t65) * (x)
    let t189 : ℝ := (t188) * (t26)
    let t190 : ℝ := (t189) * (t179)
    let t191 : ℝ := t187 + t190
    let t192 : ℝ := (t186) * (t191)
    let t193 : ℝ := t185 + t192
    let t194 : ℝ := t193 + t164
    let t195 : ℝ := t11 - v 2
    let t196 : ℝ := (t195) * (t74)
    let t197 : ℝ := t194 + t196
    let t198 : ℝ := t197 - x
    let t199 : ℝ := (t12)⁻¹
    let t200 : ℝ := (v 5) * (t199)
    let t201 : ℝ := t198 - t200
    let t202 : ℝ := (y) * (t140)
    let t203 : ℝ := t201 - t202
    t203) (by kernel_rfl) ?_
  all_goals (try dsimp only)
  all_goals (try simp only [sJs, KAJs, KBJs, intUJs, fJs, FbJs, KBJt, intUJt, sJ, fJ, FbJ, KAJ, KBJ, intUJ, T2sJ, T2Fb, T2intS1, T2intS2, estar, phiJ])
  all_goals (try push_cast)
  all_goals (try ring_nf)

attribute [local irreducible] IA.evalAt IA.rrun IA.J

/-- The sides of type T1c where the lower piece of side 1 has positive length. -/
theorem sidesY0 (v : Fin 6 → ℝ) (y x : ℝ)
    (heq : ∀ i, evalAt (progs 1).eq ((progs 1).eqOut i) v y x = 0)
    (hcond : ∀ o ∈ (progs 1).condOut, o ∉ ([24, 108] : List Nat) → 0 < evalAt (progs 1).cond o v y x)
    (hq : 0 < evalAt (progs 1).cond 24 v y x)
    (hiii : ∀ u ∈ Icc (0 : ℝ) 1, ∀ o ∈ (progs 1).iiiOut,
      0 < (rrun (progs 1).iii (List.ofFn (Fin.snoc (snoc2 v y x) u))).getD o 0) :
    Side y x (1 - y - x) (v 4) (v 1) ((v 2) - (1 - y - x)) ((v 0) + (1 - y - x)) (v 3) ∧
    Side x y (1 - y - x) (v 5) (v 0) ((v 3) - (1 - y - x)) ((v 1) + (1 - y - x)) (v 2) ∧
    0 < estar - (v 4) := by
  have e0 := (eq0 v y x).symm.trans (heq 0)
  have e1 := (eq1 v y x).symm.trans (heq 1)
  have e2 := (eq2 v y x).symm.trans (heq 2)
  have e3 := (eq3 v y x).symm.trans (heq 3)
  have e4 := (eq4 v y x).symm.trans (heq 4)
  have e5 := (eq5 v y x).symm.trans (heq 5)
  have p0 := lt_of_lt_of_eq (hcond 6 (by decide) (by decide)) (c0 v y x)
  have p1 := lt_of_lt_of_eq (hcond 7 (by decide) (by decide)) (c1 v y x)
  have p2 := lt_of_lt_of_eq (hcond 10 (by decide) (by decide)) (c2 v y x)
  have p3 := lt_of_lt_of_eq (hcond 12 (by decide) (by decide)) (c3 v y x)
  have p4 := lt_of_lt_of_eq (hcond 4 (by decide) (by decide)) (c4 v y x)
  have p5 := lt_of_lt_of_eq (hcond 1 (by decide) (by decide)) (c5 v y x)
  have p6 := lt_of_lt_of_eq hq (c6 v y x)
  have p20 : 0 < (v 2) - ((v 1) + (1 - y - x)) := by linarith only [p6]
  have p7 := lt_of_lt_of_eq (hcond 69 (by decide) (by decide)) (c7 v y x)
  have p8 := lt_of_lt_of_eq (hcond 43 (by decide) (by decide)) (c8 v y x)
  have p9 := lt_of_lt_of_eq (hcond 72 (by decide) (by decide)) (c9 v y x)
  have p10 := lt_of_lt_of_eq (hcond 82 (by decide) (by decide)) (c10 v y x)
  have p11 := lt_of_lt_of_eq (hcond 84 (by decide) (by decide)) (c11 v y x)
  have p12 := lt_of_lt_of_eq (hcond 86 (by decide) (by decide)) (c12 v y x)
  have p13 := lt_of_lt_of_eq (hcond 89 (by decide) (by decide)) (c13 v y x)
  have p14 := lt_of_lt_of_eq (hcond 80 (by decide) (by decide)) (c14 v y x)
  have p15 := lt_of_lt_of_eq (hcond 99 (by decide) (by decide)) (c15 v y x)
  have p16 := lt_of_lt_of_eq (hcond 5 (by decide) (by decide)) (c16 v y x)
  have p17 := lt_of_lt_of_eq (hcond 0 (by decide) (by decide)) (c17 v y x)
  have p18 := lt_of_lt_of_eq (hcond 100 (by decide) (by decide)) (c18 v y x)
  have p19 := lt_of_lt_of_eq (hcond 140 (by decide) (by decide)) (c19 v y x)
  have p21 := lt_of_lt_of_eq (hcond 143 (by decide) (by decide)) (c21 v y x)
  have p22 := lt_of_lt_of_eq (hcond 152 (by decide) (by decide)) (c22 v y x)
  have p23 := lt_of_lt_of_eq (hcond 154 (by decide) (by decide)) (c23 v y x)
  have p24 := lt_of_lt_of_eq (hcond 155 (by decide) (by decide)) (c24 v y x)
  have p25 := lt_of_lt_of_eq (hcond 158 (by decide) (by decide)) (c25 v y x)
  have p26 := lt_of_lt_of_eq (hcond 150 (by decide) (by decide)) (c26 v y x)
  have p27 := lt_of_lt_of_eq (hcond 168 (by decide) (by decide)) (c27 v y x)
  have III1 := fun u (hu : u ∈ Icc (0:ℝ) 1) =>
    lt_of_lt_of_eq (hiii u hu 113 (by decide)) (iii0 v y x u)
  have III2 := fun u (hu : u ∈ Icc (0:ℝ) 1) =>
    lt_of_lt_of_eq (hiii u hu 203 (by decide)) (iii1 v y x u)
  have hs : sJs y (1 - y - x) (v 4) (v 1) ((v 2) - (1 - y - x))
      = sJ y (1 - y - x) (v 4) (v 1) ((v 2) - (1 - y - x)) :=
    sJs_eq (by linarith only [p5, p6, p2]) (by linarith only [p5, p2])
  have hb2 : 0 < (v 2) - (1 - y - x) := by linarith only [p5, p6]
  have hd2 : 0 < ((v 1) + (1 - y - x)) - (1 - y - x) := by linarith only [p5]
  simp only [KAJs_eq hs, KBJs_eq hs, hs, KBJt_eq hb2 hd2, FbJs_eq hb2 hd2] at e0 e1 e2 e3 e4 e5 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p21 p22 p23 p24 p25 p26 p27 III1
  replace III2 : ∀ u ∈ Icc (0 : ℝ) 1, _ := fun u hu => by
    have h := III2 u hu
    have q : 0 ≤ u * ((v 2) - ((v 1) + (1 - y - x))) :=
      mul_nonneg hu.1 (by linarith only [p6])
    rw [fJs_eq (by linarith only [q, p5]) (by linarith only [p5]), FbJs_eq hb2 hd2] at h
    exact h
  have f1 : Facts y x (1 - y - x) (v 4) (v 1) ((v 2) - (1 - y - x)) ((v 0) + (1 - y - x)) (v 3) :=
    { hX := p0, hY := p1, hz := p2, hs := by ring, hE := p4, ha := p5, hac := p6, hcd := le_of_lt p7, hdb := p8, hai := p9, hgap := le_of_lt p10, hci := p11, hb3 := p12, densU := p13, densL := by linarith only [e0], gapEq := Or.inr e0, R := p14, II := p15, III := III1, eqA := e1, eqB := Or.inl e2 }
  have f2 : Facts x y (1 - y - x) (v 5) (v 0) ((v 3) - (1 - y - x)) ((v 1) + (1 - y - x)) (v 2) :=
    { hX := p1, hY := p0, hz := p2, hs := by ring, hE := p16, ha := p17, hac := p18, hcd := le_of_lt p19, hdb := p20, hai := p21, hgap := le_of_lt p22, hci := p23, hb3 := p24, densU := p25, densL := by linarith only [e3], gapEq := Or.inr e3, R := p26, II := p27, III := III2, eqA := e4, eqB := Or.inl e5 }
  exact ⟨f1.side, f2.side, p3⟩

end Cert.T1cs
#print axioms Cert.T1cs.sidesY0
