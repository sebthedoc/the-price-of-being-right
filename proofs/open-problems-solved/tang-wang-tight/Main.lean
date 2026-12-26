/-
  Draft.lean — Lean 4.36 verified certificate for the tightened upper bound
  rho* <= 2000000 / 3292309 (≈ 0.607476394227 < 10000 / 16461) on
  Tang & Wang (2026, arXiv:2602.20429v3), Section 6.

  Certifies the exact asymptotic 2-level recurrence:
    s_m + ((m - s_m) + t * (1 - s_{m+1}/(m+1))) / sqrt((m+t)^2 - m) >= vCert
  for ALL integers m >= 2 and ALL real t >= 0, with zero floating-point error
  and zero sorry.

  Verified certificate:
    vCert = 3292309 / 2000000 = 1.6461545  (exact 2-level sup v_2* ≈ 1.646154911812)
    sStar = 1292309 / 2000000 = vCert - 1
    kTail = 8077 / 12500      = 0.64616 > sStar
    M0    = 12
-/
import Mathlib.Tactic

namespace TangWang2026

/-- Target revenue ratio certificate: `vCert = 3292309 / 2000000 = 1.6461545`. -/
def vCert : ℚ := 3292309 / 2000000

/-- Asymptotic limit parameter `sStar = vCert - 1 = 1292309 / 2000000`. -/
def sStar : ℚ := 1292309 / 2000000

/-- Tail constant `kTail = 8077 / 12500 = 0.64616 > sStar`. -/
def kTail : ℚ := 8077 / 12500

/-- Explicit backup-allocation weights `s m = m * b_m ∈ [0, 1]` for `m ≥ 2`. -/
def sWeight : ℕ → ℚ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 8616027 / 10000000
  | 4 => 251929 / 312500
  | 5 => 7742053 / 10000000
  | 6 => 1507239 / 2000000
  | 7 => 1486807 / 2000000
  | 8 => 7753181 / 10000000
  | 9 => 1
  | 10 => 1
  | 11 => 1
  | m => sStar + kTail / (m : ℚ)

/-- Exact strict improvement over the previous Lean certificate `10000 / 16461`. -/
theorem ratio_lt_prev : (2000000 : ℚ) / 3292309 < (10000 : ℚ) / 16461 := by
  norm_num

/-- Exact strict improvement over `1 / 1.646 = 1000 / 1646`. -/
theorem ratio_lt_tw : (2000000 : ℚ) / 3292309 < (1000 : ℚ) / 1646 := by
  norm_num

/-- Quadratic coefficients for `(B + C*t)^2 - A^2*((m+t)^2 - m) = a2*t^2 + a1*t + a0`. -/
def coeffA (m : ℕ) : ℚ := vCert - sWeight m
def coeffB (m : ℕ) : ℚ := (m : ℚ) - sWeight m
def coeffC (m : ℕ) : ℚ := 1 - sWeight (m + 1) / ((m : ℚ) + 1)

def quadA2 (m : ℕ) : ℚ := (coeffC m) ^ 2 - (coeffA m) ^ 2
def quadA1 (m : ℕ) : ℚ := 2 * (coeffB m * coeffC m - (m : ℚ) * (coeffA m) ^ 2)
def quadA0 (m : ℕ) : ℚ := (coeffB m) ^ 2 - (coeffA m) ^ 2 * ((m : ℚ) ^ 2 - (m : ℚ))
def quadDisc (m : ℕ) : ℚ := 4 * quadA2 m * quadA0 m - (quadA1 m) ^ 2

/-- Weights lie in `[0, 1]` for all `m ≥ 2`. -/
theorem sWeight_mem_Icc {m : ℕ} (hm : 2 ≤ m) :
    0 ≤ sWeight m ∧ sWeight m ≤ 1 := by
  match m with
  | 2 => norm_num [sWeight]
  | 3 => norm_num [sWeight]
  | 4 => norm_num [sWeight]
  | 5 => norm_num [sWeight]
  | 6 => norm_num [sWeight]
  | 7 => norm_num [sWeight]
  | 8 => norm_num [sWeight]
  | 9 => norm_num [sWeight]
  | 10 => norm_num [sWeight]
  | 11 => norm_num [sWeight]
  | m + 12 =>
    have hm12 : (12 : ℚ) ≤ ((m + 12 : ℕ) : ℚ) := by exact_mod_cast (Nat.le_add_left 12 m)
    simp only [sWeight, sStar, kTail]
    constructor
    · positivity
    · have : (8077 : ℚ) / 12500 / ((m + 12 : ℕ) : ℚ) ≤ (8077 : ℚ) / 12500 / 12 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hm12
      linarith

/-- Positivity of `A, B, C` for all `m ≥ 2`. -/
theorem coeff_pos {m : ℕ} (hm : 2 ≤ m) :
    0 < coeffA m ∧ 0 < coeffB m ∧ 0 < coeffC m := by
  have ⟨_, hs1⟩ := sWeight_mem_Icc hm
  have ⟨_, hs1'⟩ := sWeight_mem_Icc (Nat.le_succ_of_le hm)
  have hm2 : (2 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
  refine ⟨?_, ?_, ?_⟩
  · unfold coeffA vCert; linarith
  · unfold coeffB; linarith
  · unfold coeffC
    have hden : (0 : ℚ) < (m : ℚ) + 1 := by linarith
    have : sWeight (m + 1) / ((m : ℚ) + 1) ≤ 1 / ((m : ℚ) + 1) :=
      div_le_div_of_nonneg_right hs1' hden.le
    have : 1 / ((m : ℚ) + 1) < 1 := by
      rw [div_lt_one hden]; linarith
    linarith

/-- Tail positivity of `quadA2` for all `m ≥ 12` (via `u = m - 12 ≥ 0`). -/
theorem quadA2_nonneg_tail (k : ℕ) : 0 ≤ quadA2 (k + 12) := by
  set u : ℚ := (k : ℚ)
  have hu : 0 ≤ u := Nat.cast_nonneg k
  have hm : ((k + 12 : ℕ) : ℚ) = u + 12 := by push_cast; ring
  have hden : (0 : ℚ) < 4000000000000 * (u + 12) ^ 2 * (u + 13) ^ 4 := by positivity
  have hident : quadA2 (k + 12) =
      (44000000 * u ^ 5 +
       2743569081 * u ^ 4 +
       5237658023010 * u ^ 3 +
       193943930315617 * u ^ 2 +
       2404876607192760 * u +
       9933654253179536) /
      (4000000000000 * (u + 12) ^ 2 * (u + 13) ^ 4) := by
    unfold quadA2 coeffA coeffC vCert
    rw [show sWeight (k + 12) = sStar + kTail / ((k + 12 : ℕ) : ℚ) by rfl]
    rw [show sWeight (k + 12 + 1) = sStar + kTail / ((k + 12 + 1 : ℕ) : ℚ) by rfl]
    unfold sStar kTail
    have hm1 : ((k + 12 + 1 : ℕ) : ℚ) = u + 13 := by push_cast; ring
    rw [hm1, hm]
    field_simp
    ring
  rw [hident]
  exact div_nonneg (by positivity) hden.le

/-- Tail positivity of `quadA0` for all `m ≥ 12` (via `u = m - 12 ≥ 0`). -/
theorem quadA0_nonneg_tail (k : ℕ) : 0 ≤ quadA0 (k + 12) := by
  set u : ℚ := (k : ℚ)
  have hu : 0 ≤ u := Nat.cast_nonneg k
  have hm : ((k + 12 : ℕ) : ℚ) = u + 12 := by push_cast; ring
  have hden : (0 : ℚ) < 4000000000000 * (u + 12) ^ 2 := by positivity
  have hident : quadA0 (k + 12) =
      (4000044000000 * u ^ 3 +
       133662995569081 * u ^ 2 +
       1484903130174104 * u +
       5485112323123984) /
      (4000000000000 * (u + 12) ^ 2) := by
    unfold quadA0 coeffA coeffB vCert
    rw [show sWeight (k + 12) = sStar + kTail / ((k + 12 : ℕ) : ℚ) by rfl]
    unfold sStar kTail
    rw [hm]
    field_simp
    ring
  rw [hident]
  exact div_nonneg (by positivity) hden.le

/-- Tail positivity of `quadDisc = 4*a2*a0 - a1^2` for all `m ≥ 12` (via `u = m - 12 ≥ 0`). -/
theorem quadDisc_nonneg_tail (k : ℕ) : 0 ≤ quadDisc (k + 12) := by
  set u : ℚ := (k : ℚ)
  have hu : 0 ≤ u := Nat.cast_nonneg k
  have hm : ((k + 12 : ℕ) : ℚ) = u + 12 := by push_cast; ring
  have hden : (0 : ℚ) < 4000000000000000000000000 * (u + 12) ^ 4 * (u + 13) ^ 4 := by positivity
  have hident : quadDisc (k + 12) =
      (176000000000000000000 * u ^ 8 +
       17082828004000000000000 * u ^ 7 +
       14721920281324193920000000 * u ^ 6 +
       995174185137598287315174400 * u ^ 5 +
       28630743334228583912382182400 * u ^ 4 +
       440119839221700964853994060800 * u ^ 3 +
       3799427263310074734359153740800 * u ^ 2 +
       17443608328232827225867743846400 * u +
       33253955890964293132634676838400) /
      (4000000000000000000000000 * (u + 12) ^ 4 * (u + 13) ^ 4) := by
    unfold quadDisc quadA2 quadA1 quadA0 coeffA coeffB coeffC vCert
    rw [show sWeight (k + 12) = sStar + kTail / ((k + 12 : ℕ) : ℚ) by rfl]
    rw [show sWeight (k + 12 + 1) = sStar + kTail / ((k + 12 + 1 : ℕ) : ℚ) by rfl]
    unfold sStar kTail
    have hm1 : ((k + 12 + 1 : ℕ) : ℚ) = u + 13 := by push_cast; ring
    rw [hm1, hm]
    field_simp
    ring
  rw [hident]
  exact div_nonneg (by positivity) hden.le

/-- Head verification (`m = 2..11`) + tail verification (`m ≥ 12`):
    for all `m ≥ 2`, `quadA2 m ≥ 0`, `quadA0 m ≥ 0`, and `quadA1 m ≥ 0 ∨ quadDisc m ≥ 0`. -/
theorem cert_quad_conditions {m : ℕ} (hm : 2 ≤ m) :
    0 ≤ quadA2 m ∧ 0 ≤ quadA0 m ∧ (0 ≤ quadA1 m ∨ 0 ≤ quadDisc m) := by
  match m with
  | 2 => norm_num [quadA2, quadA1, quadA0, quadDisc, coeffA, coeffB, coeffC, vCert, sWeight]
  | 3 => norm_num [quadA2, quadA1, quadA0, quadDisc, coeffA, coeffB, coeffC, vCert, sWeight]
  | 4 => norm_num [quadA2, quadA1, quadA0, quadDisc, coeffA, coeffB, coeffC, vCert, sWeight]
  | 5 => norm_num [quadA2, quadA1, quadA0, quadDisc, coeffA, coeffB, coeffC, vCert, sWeight]
  | 6 => norm_num [quadA2, quadA1, quadA0, quadDisc, coeffA, coeffB, coeffC, vCert, sWeight]
  | 7 => norm_num [quadA2, quadA1, quadA0, quadDisc, coeffA, coeffB, coeffC, vCert, sWeight]
  | 8 => norm_num [quadA2, quadA1, quadA0, quadDisc, coeffA, coeffB, coeffC, vCert, sWeight]
  | 9 => norm_num [quadA2, quadA1, quadA0, quadDisc, coeffA, coeffB, coeffC, vCert, sWeight]
  | 10 => norm_num [quadA2, quadA1, quadA0, quadDisc, coeffA, coeffB, coeffC, vCert, sWeight]
  | 11 => norm_num [quadA2, quadA1, quadA0, quadDisc, coeffA, coeffB, coeffC, vCert, sWeight, sStar, kTail]
  | k + 12 => exact ⟨quadA2_nonneg_tail k, quadA0_nonneg_tail k, Or.inr (quadDisc_nonneg_tail k)⟩

/-- Main algebraic inequality: for every `m ≥ 2` and every real `t ≥ 0`,
    `sWeight m + ((m - sWeight m) + t * (1 - sWeight (m+1) / (m+1))) / sqrt((m+t)^2 - m) ≥ vCert`. -/
theorem main_recurrence_bound {m : ℕ} (hm : 2 ≤ m) {t : ℝ} (ht : 0 ≤ t) :
    (sWeight m : ℝ) +
      (((coeffB m : ℝ) + (coeffC m : ℝ) * t) /
        Real.sqrt (((m : ℝ) + t) ^ 2 - (m : ℝ))) ≥ (vCert : ℝ) := by
  have ⟨hApos, hBpos, hCpos⟩ := coeff_pos hm
  have ⟨ha2, ha0, hmid⟩ := cert_quad_conditions hm
  have hAr : (0 : ℝ) < (coeffA m : ℝ) := by exact_mod_cast hApos
  have hBr : (0 : ℝ) < (coeffB m : ℝ) := by exact_mod_cast hBpos
  have hCr : (0 : ℝ) < (coeffC m : ℝ) := by exact_mod_cast hCpos
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hrad : (0 : ℝ) < ((m : ℝ) + t) ^ 2 - (m : ℝ) := by nlinarith
  have hsq : (0 : ℝ) < Real.sqrt (((m : ℝ) + t) ^ 2 - (m : ℝ)) := Real.sqrt_pos.mpr hrad
  have hpoly : (0 : ℝ) ≤ (quadA2 m : ℝ) * t ^ 2 + (quadA1 m : ℝ) * t + (quadA0 m : ℝ) := by
    have ha2r : (0 : ℝ) ≤ (quadA2 m : ℝ) := by exact_mod_cast ha2
    have ha0r : (0 : ℝ) ≤ (quadA0 m : ℝ) := by exact_mod_cast ha0
    rcases hmid with ha1 | hd
    · have ha1r : (0 : ℝ) ≤ (quadA1 m : ℝ) := by exact_mod_cast ha1
      nlinarith
    · have hdr : (0 : ℝ) ≤ (quadDisc m : ℝ) := by exact_mod_cast hd
      have hdisc_r : (quadA1 m : ℝ) ^ 2 ≤ 4 * (quadA2 m : ℝ) * (quadA0 m : ℝ) := by
        unfold quadDisc at hdr; push_cast at hdr; linarith
      by_cases ha2z : (quadA2 m : ℝ) = 0
      · have ha1z : (quadA1 m : ℝ) = 0 := by nlinarith
        nlinarith
      · have ha2p : 0 < (quadA2 m : ℝ) := lt_of_le_of_ne ha2r (Ne.symm ha2z)
        have hcomp : 4 * (quadA2 m : ℝ) * ((quadA2 m : ℝ) * t ^ 2 + (quadA1 m : ℝ) * t + (quadA0 m : ℝ)) =
            (2 * (quadA2 m : ℝ) * t + (quadA1 m : ℝ)) ^ 2 + (4 * (quadA2 m : ℝ) * (quadA0 m : ℝ) - (quadA1 m : ℝ) ^ 2) := by ring
        nlinarith [sq_nonneg (2 * (quadA2 m : ℝ) * t + (quadA1 m : ℝ))]
  have hsq_ineq :
      ((coeffA m : ℝ) * Real.sqrt (((m : ℝ) + t) ^ 2 - (m : ℝ))) ^ 2 ≤
      ((coeffB m : ℝ) + (coeffC m : ℝ) * t) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hrad.le]
    unfold quadA2 quadA1 quadA0 at hpoly
    push_cast at hpoly
    nlinarith
  have hlin : (coeffA m : ℝ) * Real.sqrt (((m : ℝ) + t) ^ 2 - (m : ℝ)) ≤
      (coeffB m : ℝ) + (coeffC m : ℝ) * t := by
    nlinarith [mul_nonneg hAr.le hsq.le, add_nonneg hBr.le (mul_nonneg hCr.le ht)]
  have hdiv : (coeffA m : ℝ) ≤
      ((coeffB m : ℝ) + (coeffC m : ℝ) * t) / Real.sqrt (((m : ℝ) + t) ^ 2 - (m : ℝ)) :=
    (le_div_iff₀ hsq).mpr hlin
  unfold coeffA at hdiv
  push_cast at hdiv
  linarith

end TangWang2026
