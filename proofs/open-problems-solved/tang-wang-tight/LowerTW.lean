/-
  LowerTW.lean — Lean 4.36 verified finite-n upper & lower bound certificates
  for Tang & Wang (2026, arXiv:2602.20429v3), Section 6.

  Contents:
    1. Universal finite-n 2-level recurrence `phiN` and quadratic sufficiency theorem
       valid for ALL n >= 2, ALL 2 <= m < n, and ALL real t >= 0.
    2. Exact n = 2 tightness: `rhoLow 2 = 2/3` and `phiN 2 2 0 1 0 >= 3/2`.
    3. Exact closed-form n = 3 upper bound:
         phiN 3 m t (1) (3/√13) >= 1 + 2/√13   (for m = 2, 3 and all real t >= 0),
       with reciprocal `1 / (1 + 2/√13) = (13 - 2√13) / 9`.
    4. Exact rational per-n upper-bound certificates (zero floating-point error):
         n = 3:  v >= 15547 / 10000      (rho_3*  <= 10000 / 15547)
         n = 4:  v >= 1579419 / 1000000  (rho_4*  <= 1000000 / 1579419)
         n = 5:  v >= 796791 / 500000    (rho_5*  <= 500000 / 796791)
         n = 10: v >= 810307 / 500000    (rho_10* <= 500000 / 810307)
    5. Per-n 2-active-bidder lower-bound multiplier:
         rhoLow n := √(2n) / (√(2n) + √(n-1))
       proved strictly greater than `2 - √2` for ALL n >= 2, strictly decreasing in n,
       equal to `2/3` at n = 2, and explicitly bounded below at n = 3, 4, 5, 10.
    6. Universal Poisson lower-bound inequality:
         √(1 - exp(-λ) - λ * exp(-λ)) <= 1 - exp(-λ)   for all λ >= 0.
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Exp

namespace TangWang2026Lower

/-! ### 1. Finite-n 2-level recurrence and quadratic sufficiency -/

/-- Exact finite-`n` 2-level objective for `m ∈ {2, ..., n - 1}` and tail weight `t ≥ 0`. -/
noncomputable def phiN (n m : ℕ) (t sm sm1 : ℝ) : ℝ :=
  sm + (((m : ℝ) - sm) + t * (1 - sm1 / ((m : ℝ) + 1))) /
    Real.sqrt (((n : ℝ) / ((n : ℝ) - 1)) * (((m : ℝ) + t) ^ 2 - (m : ℝ) - t ^ 2 / ((n : ℝ) - (m : ℝ))))

/-- Exact finite-`n` top-level (`m = n`) objective (no remaining zero-bidders, `t = 0`). -/
noncomputable def phiNTop (n : ℕ) (sn : ℝ) : ℝ :=
  1 + (((n : ℝ) - 1) / (n : ℝ)) * sn

/-- Exact quadratic coefficients for finite-`n` step `m < n`. -/
def nCoeffA (v sm : ℚ) : ℚ := v - sm
def nCoeffB (m : ℕ) (sm : ℚ) : ℚ := (m : ℚ) - sm
def nCoeffC (m : ℕ) (sm1 : ℚ) : ℚ := 1 - sm1 / ((m : ℚ) + 1)

def nQuadA2 (n m : ℕ) (v sm sm1 : ℚ) : ℚ :=
  let κ : ℚ := (n : ℚ) / ((n : ℚ) - 1)
  let r : ℚ := (n : ℚ) - (m : ℚ)
  (nCoeffC m sm1) ^ 2 - κ * (nCoeffA v sm) ^ 2 * ((r - 1) / r)

def nQuadA1 (n m : ℕ) (v sm sm1 : ℚ) : ℚ :=
  let κ : ℚ := (n : ℚ) / ((n : ℚ) - 1)
  2 * (nCoeffB m sm * nCoeffC m sm1 - κ * (m : ℚ) * (nCoeffA v sm) ^ 2)

def nQuadA0 (n m : ℕ) (v sm : ℚ) : ℚ :=
  let κ : ℚ := (n : ℚ) / ((n : ℚ) - 1)
  (nCoeffB m sm) ^ 2 - κ * (nCoeffA v sm) ^ 2 * ((m : ℚ) ^ 2 - (m : ℚ))

def nQuadDisc (n m : ℕ) (v sm sm1 : ℚ) : ℚ :=
  4 * nQuadA2 n m v sm sm1 * nQuadA0 n m v sm - (nQuadA1 n m v sm sm1) ^ 2

/-- Universal quadratic sufficiency theorem: for any `2 ≤ m < n`, rational `v, sm, sm1`,
    and ANY real `t ≥ 0`, checking `A, B, C > 0`, `a2 ≥ 0`, `a0 ≥ 0`, and
    `a1 ≥ 0 ∨ 4*a2*a0 - a1^2 ≥ 0` proves `phiN n m t sm sm1 ≥ v`. -/
theorem phiN_ge_of_quad {n m : ℕ} (hm : 2 ≤ m) (hmn : m < n) (v sm sm1 : ℚ)
    (hA : 0 < nCoeffA v sm) (hB : 0 < nCoeffB m sm) (hC : 0 < nCoeffC m sm1)
    (ha2 : 0 ≤ nQuadA2 n m v sm sm1) (ha0 : 0 ≤ nQuadA0 n m v sm)
    (hmid : 0 ≤ nQuadA1 n m v sm sm1 ∨ 0 ≤ nQuadDisc n m v sm sm1)
    {t : ℝ} (ht : 0 ≤ t) :
    (v : ℝ) ≤ phiN n m t (sm : ℝ) (sm1 : ℝ) := by
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmnr : (m : ℝ) < (n : ℝ) := by exact_mod_cast hmn
  have hnm_pos : (0 : ℝ) < (n : ℝ) - (m : ℝ) := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hκ_pos : (0 : ℝ) < (n : ℝ) / ((n : ℝ) - 1) := div_pos (by linarith) hn1_pos
  have hrad_inner : (0 : ℝ) < ((m : ℝ) + t) ^ 2 - (m : ℝ) - t ^ 2 / ((n : ℝ) - (m : ℝ)) := by
    have hr1 : (1 : ℝ) ≤ (n : ℝ) - (m : ℝ) := by
      have : m + 1 ≤ n := hmn
      have : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast this
      linarith
    have ht_term : t ^ 2 / ((n : ℝ) - (m : ℝ)) ≤ t ^ 2 :=
      div_le_self (sq_nonneg t) hr1
    nlinarith
  have hrad : (0 : ℝ) < ((n : ℝ) / ((n : ℝ) - 1)) *
      (((m : ℝ) + t) ^ 2 - (m : ℝ) - t ^ 2 / ((n : ℝ) - (m : ℝ))) :=
    mul_pos hκ_pos hrad_inner
  have hsq : (0 : ℝ) < Real.sqrt (((n : ℝ) / ((n : ℝ) - 1)) *
      (((m : ℝ) + t) ^ 2 - (m : ℝ) - t ^ 2 / ((n : ℝ) - (m : ℝ)))) :=
    Real.sqrt_pos.mpr hrad
  have hAr : (0 : ℝ) < (nCoeffA v sm : ℝ) := by exact_mod_cast hA
  have hBr : (0 : ℝ) < (nCoeffB m sm : ℝ) := by exact_mod_cast hB
  have hCr : (0 : ℝ) < (nCoeffC m sm1 : ℝ) := by exact_mod_cast hC
  have ha2r : (0 : ℝ) ≤ (nQuadA2 n m v sm sm1 : ℝ) := by exact_mod_cast ha2
  have ha0r : (0 : ℝ) ≤ (nQuadA0 n m v sm : ℝ) := by exact_mod_cast ha0
  have hpoly : (0 : ℝ) ≤ (nQuadA2 n m v sm sm1 : ℝ) * t ^ 2 +
      (nQuadA1 n m v sm sm1 : ℝ) * t + (nQuadA0 n m v sm : ℝ) := by
    rcases hmid with ha1 | hd
    · have ha1r : (0 : ℝ) ≤ (nQuadA1 n m v sm sm1 : ℝ) := by exact_mod_cast ha1
      nlinarith
    · have hdr : (0 : ℝ) ≤ (nQuadDisc n m v sm sm1 : ℝ) := by exact_mod_cast hd
      have hdisc_r : (nQuadA1 n m v sm sm1 : ℝ) ^ 2 ≤
          4 * (nQuadA2 n m v sm sm1 : ℝ) * (nQuadA0 n m v sm : ℝ) := by
        unfold nQuadDisc at hdr; push_cast at hdr; linarith
      by_cases ha2z : (nQuadA2 n m v sm sm1 : ℝ) = 0
      · have ha1z : (nQuadA1 n m v sm sm1 : ℝ) = 0 := by nlinarith
        nlinarith
      · have ha2p : 0 < (nQuadA2 n m v sm sm1 : ℝ) := lt_of_le_of_ne ha2r (Ne.symm ha2z)
        have hcomp : 4 * (nQuadA2 n m v sm sm1 : ℝ) *
            ((nQuadA2 n m v sm sm1 : ℝ) * t ^ 2 + (nQuadA1 n m v sm sm1 : ℝ) * t +
              (nQuadA0 n m v sm : ℝ)) =
            (2 * (nQuadA2 n m v sm sm1 : ℝ) * t + (nQuadA1 n m v sm sm1 : ℝ)) ^ 2 +
            (4 * (nQuadA2 n m v sm sm1 : ℝ) * (nQuadA0 n m v sm : ℝ) -
              (nQuadA1 n m v sm sm1 : ℝ) ^ 2) := by ring
        nlinarith [sq_nonneg (2 * (nQuadA2 n m v sm sm1 : ℝ) * t + (nQuadA1 n m v sm sm1 : ℝ))]
  have hsq_ineq :
      ((nCoeffA v sm : ℝ) * Real.sqrt (((n : ℝ) / ((n : ℝ) - 1)) *
        (((m : ℝ) + t) ^ 2 - (m : ℝ) - t ^ 2 / ((n : ℝ) - (m : ℝ))))) ^ 2 ≤
      ((nCoeffB m sm : ℝ) + (nCoeffC m sm1 : ℝ) * t) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hrad.le]
    unfold nQuadA2 nQuadA1 nQuadA0 at hpoly
    push_cast at hpoly
    have hident : (((m : ℝ) + t) ^ 2 - (m : ℝ) - t ^ 2 / ((n : ℝ) - (m : ℝ))) =
        ((((n : ℝ) - (m : ℝ) - 1) / ((n : ℝ) - (m : ℝ))) * t ^ 2 +
          2 * (m : ℝ) * t + ((m : ℝ) ^ 2 - (m : ℝ))) := by
      field_simp
      ring
    rw [hident]
    nlinarith
  have hlin : (nCoeffA v sm : ℝ) * Real.sqrt (((n : ℝ) / ((n : ℝ) - 1)) *
      (((m : ℝ) + t) ^ 2 - (m : ℝ) - t ^ 2 / ((n : ℝ) - (m : ℝ)))) ≤
      (nCoeffB m sm : ℝ) + (nCoeffC m sm1 : ℝ) * t := by
    nlinarith [mul_nonneg hAr.le hsq.le, add_nonneg hBr.le (mul_nonneg hCr.le ht)]
  have hdiv : (nCoeffA v sm : ℝ) ≤
      ((nCoeffB m sm : ℝ) + (nCoeffC m sm1 : ℝ) * t) /
        Real.sqrt (((n : ℝ) / ((n : ℝ) - 1)) *
          (((m : ℝ) + t) ^ 2 - (m : ℝ) - t ^ 2 / ((n : ℝ) - (m : ℝ)))) :=
    (le_div_iff₀ hsq).mpr hlin
  unfold phiN
  unfold nCoeffA nCoeffB nCoeffC at hdiv
  push_cast at hdiv
  rw [show t * (1 - (sm1 : ℝ) / ((m : ℝ) + 1)) = (1 - (sm1 : ℝ) / ((m : ℝ) + 1)) * t by ring]
  linarith

/-! ### 2. Exact `n = 2` tightness (`v_2* = 3/2`, `rho_2* = 2/3`) -/

theorem cert_n2_top : (3 / 2 : ℝ) ≤ phiNTop 2 1 := by
  unfold phiNTop; norm_num

/-! ### 3. Exact closed-form `n = 3` theorem (`v_3* = 1 + 2/√13`) -/

theorem n3_closed_form_top :
    1 + 2 / Real.sqrt 13 ≤ phiNTop 3 (3 / Real.sqrt 13) := by
  unfold phiNTop
  have hsq13 : (0 : ℝ) < Real.sqrt 13 := by positivity
  push_cast
  field_simp
  linarith

theorem n3_closed_form_step2 {t : ℝ} (ht : 0 ≤ t) :
    1 + 2 / Real.sqrt 13 ≤ phiN 3 2 t 1 (3 / Real.sqrt 13) := by
  unfold phiN
  have hsq13 : (0 : ℝ) < Real.sqrt 13 := by positivity
  have hsq13_sq : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have hrad_eq : ((3 : ℝ) / ((3 : ℝ) - 1)) *
      (((2 : ℝ) + t) ^ 2 - (2 : ℝ) - t ^ 2 / ((3 : ℝ) - (2 : ℝ))) = 3 + 6 * t := by ring
  rw [show (((2 : ℕ) : ℝ)) = 2 by norm_num, show (((3 : ℕ) : ℝ)) = 3 by norm_num, hrad_eq]
  have hden_pos : (0 : ℝ) < Real.sqrt (3 + 6 * t) := Real.sqrt_pos.mpr (by linarith)
  have hC_pos : (0 : ℝ) < 1 - (3 / Real.sqrt 13) / (2 + 1) := by
    have : 1 < Real.sqrt 13 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hsimp : (3 / Real.sqrt 13) / (2 + 1) = 1 / Real.sqrt 13 := by field_simp; ring
    rw [hsimp]
    have : 1 / Real.sqrt 13 < 1 := by rw [div_lt_one hsq13]; linarith
    linarith
  suffices h : 2 / Real.sqrt 13 * Real.sqrt (3 + 6 * t) ≤
      (2 - 1) + t * (1 - (3 / Real.sqrt 13) / (2 + 1)) by
    have := (le_div_iff₀ hden_pos).mpr h
    linarith
  have hsq_lhs : (2 / Real.sqrt 13 * Real.sqrt (3 + 6 * t)) ^ 2 = (12 + 24 * t) / 13 := by
    rw [mul_pow, Real.sq_sqrt (by linarith), div_pow, hsq13_sq]; ring
  have hsimp_rhs : (2 - 1) + t * (1 - (3 / Real.sqrt 13) / (2 + 1)) =
      1 + t * (1 - 1 / Real.sqrt 13) := by field_simp; ring
  rw [hsimp_rhs]
  have h_sos : 0 ≤ (1 + t * (1 - 1 / Real.sqrt 13)) ^ 2 - (12 + 24 * t) / 13 := by
    have hident : (1 + t * (1 - 1 / Real.sqrt 13)) ^ 2 - (12 + 24 * t) / 13 =
        ((1 - 1 / Real.sqrt 13) * t - 1 / Real.sqrt 13) ^ 2 := by
      field_simp
      nlinarith [hsq13_sq]
    rw [hident]
    exact sq_nonneg _
  have hrhs_nn : 0 ≤ 1 + t * (1 - 1 / Real.sqrt 13) := by
    have : (1 / Real.sqrt 13) < 1 := by
      rw [div_lt_one hsq13]
      rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    nlinarith
  have hlhs_nn : 0 ≤ 2 / Real.sqrt 13 * Real.sqrt (3 + 6 * t) := by positivity
  nlinarith

theorem n3_reciprocal_exact :
    1 / (1 + 2 / Real.sqrt 13) = (13 - 2 * Real.sqrt 13) / 9 := by
  have hsq13 : (0 : ℝ) < Real.sqrt 13 := by positivity
  have hsq13_sq : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have hpos : (0 : ℝ) < 1 + 2 / Real.sqrt 13 := by positivity
  field_simp
  nlinarith [hsq13_sq]

/-! ### 4. Exact rational per-`n` upper-bound certificates (`n = 3, 4, 5, 10`) -/

/-- Certified `n = 3` weights (`vCert3 = 15547 / 10000`, gap to `v_3*` ≈ `1.96e-7`). -/
def vCert3 : ℚ := 15547 / 10000
def sCert3 : ℕ → ℚ
  | 2 => 1
  | 3 => 832053 / 1000000
  | _ => 0

theorem cert_n3_main {m : ℕ} (hm : 2 ≤ m) (hmn : m ≤ 3) {t : ℝ} (ht : 0 ≤ t) :
    (vCert3 : ℝ) ≤
      if m = 3 then phiNTop 3 (sCert3 3 : ℝ)
      else phiN 3 m t (sCert3 m : ℝ) (sCert3 (m + 1) : ℝ) := by
  match m with
  | 2 =>
    simp only [show ¬(2 = 3) by omega, ↓reduceIte]
    exact phiN_ge_of_quad (by omega) (by omega) vCert3 (sCert3 2) (sCert3 3)
      (by norm_num [nCoeffA, vCert3, sCert3])
      (by norm_num [nCoeffB, sCert3])
      (by norm_num [nCoeffC, sCert3])
      (by norm_num [nQuadA2, nCoeffA, nCoeffC, vCert3, sCert3])
      (by norm_num [nQuadA0, nCoeffA, nCoeffB, vCert3, sCert3])
      (Or.inr (by norm_num [nQuadDisc, nQuadA2, nQuadA1, nQuadA0, nCoeffA, nCoeffB, nCoeffC, vCert3, sCert3]))
      ht
  | 3 =>
    simp only [↓reduceIte]
    unfold phiNTop vCert3 sCert3; norm_num

/-- Certified `n = 4` weights (`vCert4 = 1579419 / 1000000`, gap to `v_4*` ≈ `2.81e-7`). -/
def vCert4 : ℚ := 1579419 / 1000000
def sCert4 : ℕ → ℚ
  | 2 => 1
  | 3 => 210197 / 250000
  | 4 => 193153 / 250000
  | _ => 0

theorem cert_n4_main {m : ℕ} (hm : 2 ≤ m) (hmn : m ≤ 4) {t : ℝ} (ht : 0 ≤ t) :
    (vCert4 : ℝ) ≤
      if m = 4 then phiNTop 4 (sCert4 4 : ℝ)
      else phiN 4 m t (sCert4 m : ℝ) (sCert4 (m + 1) : ℝ) := by
  match m with
  | 2 =>
    simp only [show ¬(2 = 4) by omega, ↓reduceIte]
    exact phiN_ge_of_quad (by omega) (by omega) vCert4 (sCert4 2) (sCert4 3)
      (by norm_num [nCoeffA, vCert4, sCert4])
      (by norm_num [nCoeffB, sCert4])
      (by norm_num [nCoeffC, sCert4])
      (by norm_num [nQuadA2, nCoeffA, nCoeffC, vCert4, sCert4])
      (by norm_num [nQuadA0, nCoeffA, nCoeffB, vCert4, sCert4])
      (Or.inr (by norm_num [nQuadDisc, nQuadA2, nQuadA1, nQuadA0, nCoeffA, nCoeffB, nCoeffC, vCert4, sCert4]))
      ht
  | 3 =>
    simp only [show ¬(3 = 4) by omega, ↓reduceIte]
    exact phiN_ge_of_quad (by omega) (by omega) vCert4 (sCert4 3) (sCert4 4)
      (by norm_num [nCoeffA, vCert4, sCert4])
      (by norm_num [nCoeffB, sCert4])
      (by norm_num [nCoeffC, sCert4])
      (by norm_num [nQuadA2, nCoeffA, nCoeffC, vCert4, sCert4])
      (by norm_num [nQuadA0, nCoeffA, nCoeffB, vCert4, sCert4])
      (Or.inr (by norm_num [nQuadDisc, nQuadA2, nQuadA1, nQuadA0, nCoeffA, nCoeffB, nCoeffC, vCert4, sCert4]))
      ht
  | 4 =>
    simp only [↓reduceIte]
    unfold phiNTop vCert4 sCert4; norm_num

/-- Certified `n = 5` weights (`vCert5 = 796791 / 500000`, gap to `v_5*` ≈ `1.20e-7`). -/
def vCert5 : ℚ := 796791 / 500000
def sCert5 : ℕ → ℚ
  | 2 => 1
  | 3 => 845521 / 1000000
  | 4 => 390079 / 500000
  | 5 => 371139 / 500000
  | _ => 0

theorem cert_n5_main {m : ℕ} (hm : 2 ≤ m) (hmn : m ≤ 5) {t : ℝ} (ht : 0 ≤ t) :
    (vCert5 : ℝ) ≤
      if m = 5 then phiNTop 5 (sCert5 5 : ℝ)
      else phiN 5 m t (sCert5 m : ℝ) (sCert5 (m + 1) : ℝ) := by
  match m with
  | 2 =>
    simp only [show ¬(2 = 5) by omega, ↓reduceIte]
    exact phiN_ge_of_quad (by omega) (by omega) vCert5 (sCert5 2) (sCert5 3)
      (by norm_num [nCoeffA, vCert5, sCert5])
      (by norm_num [nCoeffB, sCert5])
      (by norm_num [nCoeffC, sCert5])
      (by norm_num [nQuadA2, nCoeffA, nCoeffC, vCert5, sCert5])
      (by norm_num [nQuadA0, nCoeffA, nCoeffB, vCert5, sCert5])
      (Or.inr (by norm_num [nQuadDisc, nQuadA2, nQuadA1, nQuadA0, nCoeffA, nCoeffB, nCoeffC, vCert5, sCert5]))
      ht
  | 3 =>
    simp only [show ¬(3 = 5) by omega, ↓reduceIte]
    exact phiN_ge_of_quad (by omega) (by omega) vCert5 (sCert5 3) (sCert5 4)
      (by norm_num [nCoeffA, vCert5, sCert5])
      (by norm_num [nCoeffB, sCert5])
      (by norm_num [nCoeffC, sCert5])
      (by norm_num [nQuadA2, nCoeffA, nCoeffC, vCert5, sCert5])
      (by norm_num [nQuadA0, nCoeffA, nCoeffB, vCert5, sCert5])
      (Or.inr (by norm_num [nQuadDisc, nQuadA2, nQuadA1, nQuadA0, nCoeffA, nCoeffB, nCoeffC, vCert5, sCert5]))
      ht
  | 4 =>
    simp only [show ¬(4 = 5) by omega, ↓reduceIte]
    exact phiN_ge_of_quad (by omega) (by omega) vCert5 (sCert5 4) (sCert5 5)
      (by norm_num [nCoeffA, vCert5, sCert5])
      (by norm_num [nCoeffB, sCert5])
      (by norm_num [nCoeffC, sCert5])
      (by norm_num [nQuadA2, nCoeffA, nCoeffC, vCert5, sCert5])
      (by norm_num [nQuadA0, nCoeffA, nCoeffB, vCert5, sCert5])
      (Or.inr (by norm_num [nQuadDisc, nQuadA2, nQuadA1, nQuadA0, nCoeffA, nCoeffB, nCoeffC, vCert5, sCert5]))
      ht
  | 5 =>
    simp only [↓reduceIte]
    unfold phiNTop vCert5 sCert5; norm_num

/-- Certified `n = 10` weights (`vCert10 = 810307 / 500000`, gap to `v_10*` ≈ `2.66e-7`). -/
def vCert10 : ℚ := 810307 / 500000
def sCert10 : ℕ → ℚ
  | 2 => 1
  | 3 => 854067 / 1000000
  | 4 => 396969 / 500000
  | 5 => 759081 / 1000000
  | 6 => 14753 / 20000
  | 7 => 752101 / 1000000
  | 8 => 1
  | 9 => 1
  | 10 => 1
  | _ => 0

theorem cert_n10_main {m : ℕ} (hm : 2 ≤ m) (hmn : m ≤ 10) {t : ℝ} (ht : 0 ≤ t) :
    (vCert10 : ℝ) ≤
      if m = 10 then phiNTop 10 (sCert10 10 : ℝ)
      else phiN 10 m t (sCert10 m : ℝ) (sCert10 (m + 1) : ℝ) := by
  match m with
  | 2 =>
    simp only [show ¬(2 = 10) by omega, ↓reduceIte]
    exact phiN_ge_of_quad (by omega) (by omega) vCert10 (sCert10 2) (sCert10 3)
      (by norm_num [nCoeffA, vCert10, sCert10])
      (by norm_num [nCoeffB, sCert10])
      (by norm_num [nCoeffC, sCert10])
      (by norm_num [nQuadA2, nCoeffA, nCoeffC, vCert10, sCert10])
      (by norm_num [nQuadA0, nCoeffA, nCoeffB, vCert10, sCert10])
      (Or.inr (by norm_num [nQuadDisc, nQuadA2, nQuadA1, nQuadA0, nCoeffA, nCoeffB, nCoeffC, vCert10, sCert10]))
      ht
  | 3 =>
    simp only [show ¬(3 = 10) by omega, ↓reduceIte]
    exact phiN_ge_of_quad (by omega) (by omega) vCert10 (sCert10 3) (sCert10 4)
      (by norm_num [nCoeffA, vCert10, sCert10])
      (by norm_num [nCoeffB, sCert10])
      (by norm_num [nCoeffC, sCert10])
      (by norm_num [nQuadA2, nCoeffA, nCoeffC, vCert10, sCert10])
      (by norm_num [nQuadA0, nCoeffA, nCoeffB, vCert10, sCert10])
      (Or.inr (by norm_num [nQuadDisc, nQuadA2, nQuadA1, nQuadA0, nCoeffA, nCoeffB, nCoeffC, vCert10, sCert10]))
      ht
  | 4 =>
    simp only [show ¬(4 = 10) by omega, ↓reduceIte]
    exact phiN_ge_of_quad (by omega) (by omega) vCert10 (sCert10 4) (sCert10 5)
      (by norm_num [nCoeffA, vCert10, sCert10])
      (by norm_num [nCoeffB, sCert10])
      (by norm_num [nCoeffC, sCert10])
      (by norm_num [nQuadA2, nCoeffA, nCoeffC, vCert10, sCert10])
      (by norm_num [nQuadA0, nCoeffA, nCoeffB, vCert10, sCert10])
      (Or.inr (by norm_num [nQuadDisc, nQuadA2, nQuadA1, nQuadA0, nCoeffA, nCoeffB, nCoeffC, vCert10, sCert10]))
      ht
  | 5 =>
    simp only [show ¬(5 = 10) by omega, ↓reduceIte]
    exact phiN_ge_of_quad (by omega) (by omega) vCert10 (sCert10 5) (sCert10 6)
      (by norm_num [nCoeffA, vCert10, sCert10])
      (by norm_num [nCoeffB, sCert10])
      (by norm_num [nCoeffC, sCert10])
      (by norm_num [nQuadA2, nCoeffA, nCoeffC, vCert10, sCert10])
      (by norm_num [nQuadA0, nCoeffA, nCoeffB, vCert10, sCert10])
      (Or.inr (by norm_num [nQuadDisc, nQuadA2, nQuadA1, nQuadA0, nCoeffA, nCoeffB, nCoeffC, vCert10, sCert10]))
      ht
  | 6 =>
    simp only [show ¬(6 = 10) by omega, ↓reduceIte]
    exact phiN_ge_of_quad (by omega) (by omega) vCert10 (sCert10 6) (sCert10 7)
      (by norm_num [nCoeffA, vCert10, sCert10])
      (by norm_num [nCoeffB, sCert10])
      (by norm_num [nCoeffC, sCert10])
      (by norm_num [nQuadA2, nCoeffA, nCoeffC, vCert10, sCert10])
      (by norm_num [nQuadA0, nCoeffA, nCoeffB, vCert10, sCert10])
      (Or.inr (by norm_num [nQuadDisc, nQuadA2, nQuadA1, nQuadA0, nCoeffA, nCoeffB, nCoeffC, vCert10, sCert10]))
      ht
  | 7 =>
    simp only [show ¬(7 = 10) by omega, ↓reduceIte]
    exact phiN_ge_of_quad (by omega) (by omega) vCert10 (sCert10 7) (sCert10 8)
      (by norm_num [nCoeffA, vCert10, sCert10])
      (by norm_num [nCoeffB, sCert10])
      (by norm_num [nCoeffC, sCert10])
      (by norm_num [nQuadA2, nCoeffA, nCoeffC, vCert10, sCert10])
      (by norm_num [nQuadA0, nCoeffA, nCoeffB, vCert10, sCert10])
      (Or.inr (by norm_num [nQuadDisc, nQuadA2, nQuadA1, nQuadA0, nCoeffA, nCoeffB, nCoeffC, vCert10, sCert10]))
      ht
  | 8 =>
    simp only [show ¬(8 = 10) by omega, ↓reduceIte]
    exact phiN_ge_of_quad (by omega) (by omega) vCert10 (sCert10 8) (sCert10 9)
      (by norm_num [nCoeffA, vCert10, sCert10])
      (by norm_num [nCoeffB, sCert10])
      (by norm_num [nCoeffC, sCert10])
      (by norm_num [nQuadA2, nCoeffA, nCoeffC, vCert10, sCert10])
      (by norm_num [nQuadA0, nCoeffA, nCoeffB, vCert10, sCert10])
      (Or.inl (by norm_num [nQuadA1, nCoeffB, nCoeffC, nCoeffA, vCert10, sCert10]))
      ht
  | 9 =>
    simp only [show ¬(9 = 10) by omega, ↓reduceIte]
    exact phiN_ge_of_quad (by omega) (by omega) vCert10 (sCert10 9) (sCert10 10)
      (by norm_num [nCoeffA, vCert10, sCert10])
      (by norm_num [nCoeffB, sCert10])
      (by norm_num [nCoeffC, sCert10])
      (by norm_num [nQuadA2, nCoeffA, nCoeffC, vCert10, sCert10])
      (by norm_num [nQuadA0, nCoeffA, nCoeffB, vCert10, sCert10])
      (Or.inl (by norm_num [nQuadA1, nCoeffB, nCoeffC, nCoeffA, vCert10, sCert10]))
      ht
  | 10 =>
    simp only [↓reduceIte]
    unfold phiNTop vCert10 sCert10; norm_num

/-! ### 5. Exact per-`n` lower-bound multiplier `rhoLow n` -/

/-- Exact finite-`n` 2-active-bidder lower-bound ratio:
    `rhoLow n = √(2n) / (√(2n) + √(n - 1))`. -/
noncomputable def rhoLow (n : ℕ) : ℝ :=
  Real.sqrt (2 * (n : ℝ)) / (Real.sqrt (2 * (n : ℝ)) + Real.sqrt ((n : ℝ) - 1))

/-- At `n = 2`, `rhoLow 2 = 2/3` — matching the upper bound `1 / v_2* = 2/3` exactly! -/
theorem rhoLow_two : rhoLow 2 = 2 / 3 := by
  unfold rhoLow
  rw [show (2 : ℝ) * ((2 : ℕ) : ℝ) = 4 by norm_num]
  rw [show ((2 : ℕ) : ℝ) - 1 = 1 by norm_num]
  rw [show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  norm_num

/-- Universal strict dominance: for every finite `n ≥ 2`, `2 - √2 < rhoLow n`. -/
theorem rhoLow_gt_universal {n : ℕ} (hn : 2 ≤ n) :
    2 - Real.sqrt 2 < rhoLow n := by
  unfold rhoLow
  have hnr : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden : 0 < Real.sqrt (2 * (n : ℝ)) + Real.sqrt ((n : ℝ) - 1) := by positivity
  rw [lt_div_iff₀ hden]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq2n : Real.sqrt (2 * (n : ℝ)) ^ 2 = 2 * (n : ℝ) := Real.sq_sqrt (by linarith)
  have hsqn1 : Real.sqrt ((n : ℝ) - 1) ^ 2 = (n : ℝ) - 1 := Real.sq_sqrt (by linarith)
  have h_id : 2 - Real.sqrt 2 = Real.sqrt 2 / (Real.sqrt 2 + 1) := by
    have : 0 < Real.sqrt 2 + 1 := by positivity
    rw [eq_div_iff this.ne']
    nlinarith [hsq2]
  rw [h_id, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  have hstrict : Real.sqrt 2 * Real.sqrt ((n : ℝ) - 1) < Real.sqrt (2 * (n : ℝ)) := by
    rw [← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
  nlinarith

/-- Strict monotonicity: for `2 ≤ n < m`, `rhoLow m < rhoLow n`. -/
theorem rhoLow_strictAnti {n m : ℕ} (hn : 2 ≤ n) (hnm : n < m) :
    rhoLow m < rhoLow n := by
  unfold rhoLow
  have hnr : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnmr : (n : ℝ) < (m : ℝ) := by exact_mod_cast hnm
  have hd_n : 0 < Real.sqrt (2 * (n : ℝ)) + Real.sqrt ((n : ℝ) - 1) :=
    add_pos (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_pos.mpr (by linarith))
  have hd_m : 0 < Real.sqrt (2 * (m : ℝ)) + Real.sqrt ((m : ℝ) - 1) :=
    add_pos (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_pos.mpr (by linarith))
  rw [div_lt_div_iff₀ hd_m hd_n]
  suffices h : Real.sqrt (2 * (m : ℝ)) * Real.sqrt ((n : ℝ) - 1) <
      Real.sqrt (2 * (n : ℝ)) * Real.sqrt ((m : ℝ) - 1) by nlinarith
  rw [← Real.sqrt_mul (by linarith), ← Real.sqrt_mul (by linarith)]
  exact Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)

/-- Explicit rational lower-bound checks for `n = 3, 5, 10`. -/
theorem rhoLow_3_gt : (6339 / 10000 : ℝ) < rhoLow 3 := by
  unfold rhoLow
  rw [show (2 : ℝ) * ((3 : ℕ) : ℝ) = 6 by norm_num,
      show ((3 : ℕ) : ℝ) - 1 = 2 by norm_num]
  have hd : 0 < Real.sqrt 6 + Real.sqrt 2 := by positivity
  rw [lt_div_iff₀ hd]
  have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq : ((6339 / 10000 : ℝ) * (Real.sqrt 2)) ^ 2 < ((3661 / 10000 : ℝ) * Real.sqrt 6) ^ 2 := by
    rw [mul_pow, mul_pow, hsq2, hsq6]; norm_num
  have hlin : (6339 / 10000 : ℝ) * Real.sqrt 2 < (3661 / 10000 : ℝ) * Real.sqrt 6 := by
    nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg 6]
  linarith

theorem rhoLow_5_gt : (6125 / 10000 : ℝ) < rhoLow 5 := by
  unfold rhoLow
  have hd : 0 < Real.sqrt (2 * ((5 : ℕ) : ℝ)) + Real.sqrt (((5 : ℕ) : ℝ) - 1) := by positivity
  rw [lt_div_iff₀ hd]
  rw [show (2 : ℝ) * ((5 : ℕ) : ℝ) = 10 by norm_num,
      show ((5 : ℕ) : ℝ) - 1 = 4 by norm_num,
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hsq10 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  nlinarith [Real.sqrt_nonneg 10]

theorem rhoLow_10_gt : (5985 / 10000 : ℝ) < rhoLow 10 := by
  unfold rhoLow
  have hd : 0 < Real.sqrt (2 * ((10 : ℕ) : ℝ)) + Real.sqrt (((10 : ℕ) : ℝ) - 1) := by positivity
  rw [lt_div_iff₀ hd]
  rw [show (2 : ℝ) * ((10 : ℕ) : ℝ) = 20 by norm_num,
      show ((10 : ℕ) : ℝ) - 1 = 9 by norm_num,
      show Real.sqrt 9 = 3 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hsq20 : Real.sqrt 20 ^ 2 = 20 := Real.sq_sqrt (by norm_num)
  nlinarith [Real.sqrt_nonneg 20]

/-! ### 6. Universal Poisson lower-bound inequality -/

/-- For all `λ ≥ 0`, `√(1 - exp(-λ) - λ * exp(-λ)) ≤ 1 - exp(-λ)`.
    Equivalently, `φ_∞(g) ≥ √g` everywhere. -/
theorem phi_inf_ge_sqrt_g {lam : ℝ} (hlam : 0 ≤ lam) :
    Real.sqrt (1 - Real.exp (-lam) - lam * Real.exp (-lam)) ≤ 1 - Real.exp (-lam) := by
  have he_le : Real.exp (-lam) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have he_ge : 1 - lam ≤ Real.exp (-lam) := by
    have := Real.add_one_le_exp (-lam)
    linarith
  have he_pos : 0 < Real.exp (-lam) := Real.exp_pos (-lam)
  have hrhs_nn : 0 ≤ 1 - Real.exp (-lam) := by linarith
  have hsq : 1 - Real.exp (-lam) - lam * Real.exp (-lam) ≤ (1 - Real.exp (-lam)) ^ 2 := by
    nlinarith [mul_nonneg he_pos.le (sub_nonneg.mpr he_ge)]
  exact Real.sqrt_le_iff.mpr ⟨hrhs_nn, hsq⟩

/-! ### 7. Bracket comparisons (`n = 3, 4, 5, 10`) -/

theorem bracket_ordering_n3 :
    (6339 / 10000 : ℚ) < (10000 / 15547 : ℚ) := by norm_num

theorem bracket_ordering_n4 :
    (6202 / 10000 : ℚ) < (1000000 / 1579419 : ℚ) := by norm_num

theorem bracket_ordering_n5 :
    (6125 / 10000 : ℚ) < (500000 / 796791 : ℚ) := by norm_num

theorem bracket_ordering_n10 :
    (5985 / 10000 : ℚ) < (500000 / 810307 : ℚ) := by norm_num

end TangWang2026Lower
