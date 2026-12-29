import Mathlib

/-!
# Formalisation of the unequal-block generalized 2-outcome composition (`rand(2, 1, 2)`)

This file formalises Section 8 of `swarm6/randomized-gd/REPORT.md` (and mirrors
`$RCT_SWARM_TMP/2612.42935/verify_all_exact.py`):

1. The generalized unequal-weight 2-outcome inequality system over `ℚ`, and all 6 exact
   algebraic identities (plus the Lemma 3.1 sum-of-squares nonnegativity corollary) over
   any real inner product space `E`.
2. Exact rational verification of:
   - Base 2-block silver schedule: `b_s = 70/169`, `W_2 = 408/169`, `b_s * W_2 = 28560/28561 ≤ 1`.
   - Base 3-block schedule `rand(1, 1, 1)`: `W_3 = 50883/12500`.
   - Outer 5-block schedule `rand(2, 1, 2)`: `W_5 = 6659/845`.
3. Clean proof of the exponent comparisons:
   - `1.282 < Real.log (6659 / 845) / Real.log 5`
   - `Real.log (118 / 29) / Real.log 3 < Real.log (6659 / 845) / Real.log 5`
   - `Real.log (50883 / 12500) / Real.log 3 < Real.log (6659 / 845) / Real.log 5`

No `sorry`, no `admit`, no `native_decide`, no added axioms.
-/

namespace RandGD

section RationalSystem

/-- Parameters for the generalized unequal-weight 2-outcome composition. -/
structure Params where
  w1 : ℚ
  w2 : ℚ
  w3 : ℚ
  w23 : ℚ
  a1 : ℚ
  b1 : ℚ
  p : ℚ

namespace Params

def u (P : Params) : ℚ := P.w2 / P.w1
def v (P : Params) : ℚ := P.w3 / P.w1
def w (P : Params) : ℚ := P.w23 / P.w1
def s (P : Params) : ℚ := P.v + P.b1
def q (P : Params) : ℚ := 1 + P.u + P.a1 + P.s
def a2 (P : Params) : ℚ := P.q - 1 - P.w
def W (P : Params) : ℚ := P.w1 * P.q

def lam (P : Params) : ℚ :=
  (P.q - P.v) * (P.b1 * P.q - P.v * (1 + P.u + P.a1)) / (P.v * P.v)

def cD (P : Params) : ℚ := (1 + P.a1) / (P.u + P.a1)
def c1 (P : Params) : ℚ := P.cD * (P.u - P.a1 * (1 + P.u + P.a1))
def kappa (P : Params) : ℚ := P.c1 + P.lam * P.s * (P.u - P.a1) / (P.u + P.a1)
def C (P : Params) : ℚ := P.s * P.kappa / (P.lam * P.u * P.u)
def K (P : Params) : ℚ := P.s * (1 + P.cD / P.lam + P.s / (P.u + P.a1))
def t (P : Params) : ℚ := P.s * (1 / P.w + 1 / P.q)

def theta (P : Params) : ℚ :=
  (P.p / (1 - P.p)) * P.lam * P.w / (P.q * (1 + P.a2))

/-- All strict inequalities and parameter bounds required by the generalized
Lemmas 3.4, 3.5, and 3.1 (Section 8.1 of `REPORT.md`). -/
def Valid (P : Params) : Prop :=
  P.w1 > 0 ∧ P.w2 > 0 ∧ P.w3 > 0 ∧ P.w23 > 0 ∧
  P.a1 ≥ 0 ∧ P.b1 ≥ 0 ∧ P.a2 ≥ 0 ∧
  0 < P.p ∧ P.p < 1 ∧
  P.lam > 0 ∧
  P.b1 * P.q > P.v * (1 + P.u + P.a1) ∧
  P.C > 1 ∧
  P.t > 1 ∧
  P.theta * P.K > P.w ∧
  P.theta * P.s < P.w * (1 - P.s / P.q) ∧
  2 - P.theta - P.t > 0 ∧
  P.theta * (P.C - 1) * (2 - P.theta - P.t) > (1 - P.theta) ^ 2

/-- The `p`-identity relating `theta` and `p`. -/
theorem p_identity (P : Params)
    (hp0 : P.p ≠ 0) (hp : 1 - P.p ≠ 0) (hlam : P.lam ≠ 0) (hw : P.w ≠ 0)
    (hq : P.q ≠ 0) (ha2 : 1 + P.a2 ≠ 0) :
    (1 - P.p) * (1 + P.a2) = P.p * P.lam * P.w / (P.q * P.theta) := by
  unfold theta
  field_simp

end Params

end RationalSystem

section AlgebraicIdentities

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Linearised Bregman / subgradient gap functional `D_f(x, g) = f(x) + f*(g) - ⟪x, g⟫`. -/
def Df (x : E) (px : ℝ) (y : E) (py : ℝ) : ℝ :=
  px + py - inner ℝ x y

section Identities

variable (u v w a1 b1 p : ℝ)
variable (g1 m2 g2 m23 x1p : E)
variable (px1 px2 px32 psm2 psm23 : ℝ)

private noncomputable abbrev sR (v b1 : ℝ) : ℝ := v + b1
private noncomputable abbrev qR (u v a1 b1 : ℝ) : ℝ := 1 + u + a1 + sR v b1
private noncomputable abbrev a2R (u v w a1 b1 : ℝ) : ℝ := qR u v a1 b1 - 1 - w
private noncomputable abbrev lamR (u v a1 b1 : ℝ) : ℝ :=
  (qR u v a1 b1 - v) * (b1 * qR u v a1 b1 - v * (1 + u + a1)) / (v * v)
private noncomputable abbrev cDR (u a1 : ℝ) : ℝ := (1 + a1) / (u + a1)
private noncomputable abbrev c1R (u a1 : ℝ) : ℝ := cDR u a1 * (u - a1 * (1 + u + a1))
private noncomputable abbrev kappaR (u v a1 b1 : ℝ) : ℝ :=
  c1R u a1 + lamR u v a1 b1 * sR v b1 * (u - a1) / (u + a1)
private noncomputable abbrev CR (u v a1 b1 : ℝ) : ℝ :=
  sR v b1 * kappaR u v a1 b1 / (lamR u v a1 b1 * u * u)
private noncomputable abbrev KR (u v a1 b1 : ℝ) : ℝ :=
  sR v b1 * (1 + cDR u a1 / lamR u v a1 b1 + sR v b1 / (u + a1))
private noncomputable abbrev tR (v w u a1 b1 : ℝ) : ℝ :=
  sR v b1 * (1 / w + 1 / qR u v a1 b1)
private noncomputable abbrev thetaR (u v w a1 b1 p : ℝ) : ℝ :=
  (p / (1 - p)) * lamR u v a1 b1 * w / (qR u v a1 b1 * (1 + a2R u v w a1 b1))

private abbrev x2pR (x1p g1 m2 : E) (a1 u : ℝ) : E := x1p - a1 • g1 - u • m2
private abbrev x32pR (x1p g1 m23 : E) (a2 w : ℝ) : E := x1p - a2 • g1 - w • m23
private abbrev psg1R (x1p g1 : E) (px1 : ℝ) : ℝ := inner ℝ x1p g1 - px1

/-- Helper: `D_f(x1^+, g1) = 0` by definition of `psg1`. -/
theorem Df_x1p_g1 : Df x1p px1 g1 (psg1R x1p g1 px1) = 0 := by
  unfold Df psg1R
  ring

/-- Identity (a): coefficient matching for `eq:composition_third`. -/
theorem eq_composition_third_coeff (hv : v ≠ 0) (hs : sR v b1 ≠ 0) :
    let eta1 := 1 + u + a1
    let alpha := b1
    let eta2 := v
    let q := qR u v a1 b1
    let s := sR v b1
    let lam := lamR u v a1 b1
    eta1 + alpha + eta2 = q ∧
    (eta1 + alpha) * (alpha * q - eta1 * eta2) / (eta2 * eta2 * (eta2 + alpha)) = lam / s := by
  constructor
  · simp only [qR, sR]; ring
  · simp only [qR, sR, lamR]
    field_simp
    ring

/-- Identity (b): exact gradient elimination identity (generalized `eq:PI_grad`). -/
theorem grad_elim_identity (hu : u ≠ 0) (hua1 : u + a1 ≠ 0) :
    let x2p := x2pR x1p g1 m2 a1 u
    let psg1 := psg1R x1p g1 px1
    (1 / 2 : ℝ) * (‖g1‖ ^ 2 - ‖m2‖ ^ 2) + (1 / u) * Df x2p px2 m2 psm2 =
      (1 / (u + a1)) * (Df x1p px1 m2 psm2 + Df x2p px2 g1 psg1 + (a1 / u) * Df x2p px2 m2 psm2) +
      (1 / 2 : ℝ) * ((u - a1) / (u + a1)) * ‖g1 - m2‖ ^ 2 := by
  simp only [x2pR, psg1R, Df, inner_sub_left, inner_smul_left,
    norm_sub_sq_real, real_inner_self_eq_norm_sq, RCLike.conj_to_real]
  rw [real_inner_comm m2 g1]
  field_simp
  ring

/-- Identity (c): exact generalized Lemma 3.4 combination. -/
theorem lemma_3_4_identity
    (hv : v ≠ 0) (hs : sR v b1 ≠ 0) (hua1 : u + a1 ≠ 0) :
    let s := sR v b1
    let a2 := a2R u v w a1 b1
    let lam := lamR u v a1 b1
    let cD := cDR u a1
    let kappa := kappaR u v a1 b1
    let x2p := x2pR x1p g1 m2 a1 u
    let x32p := x32pR x1p g1 m23 a2 w
    let psg1 := psg1R x1p g1 px1
    let inner_rhs :=
      cD * (Df x2p px2 g1 psg1 + (1 / 2 : ℝ) * (u - a1 * (1 + u + a1)) * ‖g1 - m2‖ ^ 2)
    let outer_lhs :=
      (lam / s) * (s * (px2 - px32) - (1 / 2 : ℝ) * ‖x32p - x2p‖ ^ 2 -
        (1 / 2 : ℝ) * s * s * ‖g2‖ ^ 2)
    let grad_eq := (1 / 2 : ℝ) * (‖g1‖ ^ 2 - ‖g2‖ ^ 2)
    let grad_rhs :=
      (1 / (u + a1)) * Df x2p px2 g1 psg1 + (1 / 2 : ℝ) * ((u - a1) / (u + a1)) * ‖g1 - m2‖ ^ 2
    let vec_v := w • (g1 - m23) - u • (g1 - m2)
    inner_rhs + outer_lhs + lam * s * (grad_rhs - grad_eq) =
      (cD + lam + lam * s / (u + a1)) * Df x2p px2 g1 psg1 -
      lam * Df x32p px32 g1 psg1 +
      (1 / 2 : ℝ) * kappa * ‖g1 - m2‖ ^ 2 -
      (1 / 2 : ℝ) * (lam / s) * ‖vec_v‖ ^ 2 := by
  simp only [x2pR, x32pR, psg1R, Df, kappaR, c1R, cDR, qR, a2R, sR]
  have hvec : x1p - (1 + u + a1 + (v + b1) - 1 - w) • g1 - w • m23 - (x1p - a1 • g1 - u • m2) =
      (w • (g1 - m23) - u • (g1 - m2)) - (v + b1) • g1 := by
    module
  rw [hvec]
  simp only [norm_sub_sq_real, norm_smul, inner_sub_left, inner_sub_right,
    inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, RCLike.conj_to_real]
  simp only [Real.norm_eq_abs, mul_pow, sq_abs]
  rw [real_inner_comm g1 m2]
  field_simp
  ring

/-- Identity (d): exact generalized Lemma 3.5 identity. -/
theorem lemma_3_5_identity (hw : w ≠ 0) :
    let q := qR u v a1 b1
    let a2 := a2R u v w a1 b1
    let x32p := x32pR x1p g1 m23 a2 w
    let psg1 := psg1R x1p g1 px1
    (1 + a2) * (px1 - px32) + (1 / 2 : ℝ) * (1 - a2 * a2) * ‖g1‖ ^ 2 -
      (1 / 2 : ℝ) * (q * q - w * w) * ‖m23‖ ^ 2 +
      ((q * q - w * w) / w) * Df x32p px32 m23 psm23 =
      (1 + a2) * (((q + w) / w) * Df x32p px32 m23 psm23 - Df x32p px32 g1 psg1 +
        q * inner ℝ g1 (g1 - m23) - (1 / 2 : ℝ) * (q + w) * ‖g1 - m23‖ ^ 2) := by
  simp only [x32pR, psg1R, Df, a2R, inner_sub_left, inner_sub_right,
    inner_smul_left, norm_sub_sq_real, real_inner_self_eq_norm_sq,
    RCLike.conj_to_real]
  rw [real_inner_comm m23 g1]
  field_simp
  ring

/-- Identity (e): exact 4-gap (`Df`) identity. -/
theorem four_df_identity :
    let s := sR v b1
    let a2 := a2R u v w a1 b1
    let x2p := x2pR x1p g1 m2 a1 u
    let x32p := x32pR x1p g1 m23 a2 w
    let psg1 := psg1R x1p g1 px1
    w * (-Df x2p px2 g1 psg1 + Df x32p px32 g1 psg1 +
          Df x2p px2 m23 psm23 - Df x32p px32 m23 psm23) -
      s * w * inner ℝ g1 (g1 - m23) +
      w * w * ‖g1 - m23‖ ^ 2 -
      u * w * inner ℝ (g1 - m2) (g1 - m23) = 0 := by
  simp only [x2pR, x32pR, psg1R, Df, a2R, qR, sR, inner_sub_left, inner_sub_right,
    inner_smul_left, norm_sub_sq_real, real_inner_self_eq_norm_sq,
    RCLike.conj_to_real]
  rw [real_inner_comm m23 g1]
  ring

/-- Core algebraic lemma for Identity (f), keeping all derived quantities abstract. -/
private theorem lemma_3_1_sos_core
    (u w a1 s q lam cD kappa C K t th p : ℝ)
    (d1 d2 d3 d4 ig1 n1 n2 c12 : ℝ)
    (hw : w ≠ 0) (hua1 : u + a1 ≠ 0) (hs : s ≠ 0) (hq : q ≠ 0)
    (hlam : lam ≠ 0) (hth : th ≠ 0) (hC1 : C - 1 ≠ 0)
    (hkap : kappa = C * lam * u * u / s)
    (hK : K = s * (1 + cD / lam + s / (u + a1)))
    (ht : t = s * (1 / w + 1 / q))
    (hp_id : (1 - p) * (1 + (q - 1 - w)) = p * lam * w / (q * th)) :
    let pref := p * lam / (s * th)
    let rhs_I :=
      (cD + lam + lam * s / (u + a1)) * d1 - lam * d2 +
      (1 / 2 : ℝ) * kappa * n1 -
      (1 / 2 : ℝ) * (lam / s) * (w ^ 2 * n2 - 2 * w * u * c12 + u ^ 2 * n1)
    let rhs_II :=
      (1 + (q - 1 - w)) * (((q + w) / w) * d3 - d2 + q * ig1 - (1 / 2 : ℝ) * (q + w) * n2)
    let ident :=
      w * (-d1 + d2 + d4 - d3) - s * w * ig1 + w * w * n2 - u * w * c12
    p * rhs_I + (1 - p) * rhs_II + pref * ident =
      pref * (
        (th * K - w) * d1 +
        (w * (1 - s / q) - th * s) * d2 +
        w * (t - 1) * d3 +
        w * d4 +
        (1 / 2 : ℝ) * th * (C - 1) *
          (u ^ 2 * n1 - 2 * u * ((1 - th) * w / (th * (C - 1))) * c12 +
            ((1 - th) * w / (th * (C - 1))) ^ 2 * n2) +
        (1 / 2 : ℝ) * w * w * (2 - th - t - (1 - th) ^ 2 / (th * (C - 1))) * n2) := by
  dsimp only
  rw [hkap, hK, ht]
  rw [show (1 - p) * ((1 + (q - 1 - w)) * (((q + w) / w) * d3 - d2 + q * ig1 -
        (1 / 2 : ℝ) * (q + w) * n2)) =
      ((1 - p) * (1 + (q - 1 - w))) * (((q + w) / w) * d3 - d2 + q * ig1 -
        (1 / 2 : ℝ) * (q + w) * n2) by ring]
  rw [hp_id]
  field_simp
  ring

/-- Identity (f): exact Lemma 3.1 sum-of-squares decomposition. -/
theorem lemma_3_1_sos_identity
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) (hua1 : u + a1 ≠ 0)
    (hs : sR v b1 ≠ 0) (hq : qR u v a1 b1 ≠ 0)
    (hlam : lamR u v a1 b1 ≠ 0) (hp1 : 1 - p ≠ 0) (hp0 : p ≠ 0)
    (ha2_1 : 1 + a2R u v w a1 b1 ≠ 0)
    (hC1 : CR u v a1 b1 - 1 ≠ 0) :
    let s := sR v b1
    let q := qR u v a1 b1
    let a2 := a2R u v w a1 b1
    let lam := lamR u v a1 b1
    let cD := cDR u a1
    let kappa := kappaR u v a1 b1
    let C := CR u v a1 b1
    let K := KR u v a1 b1
    let t := tR v w u a1 b1
    let theta := thetaR u v w a1 b1 p
    let x2p := x2pR x1p g1 m2 a1 u
    let x32p := x32pR x1p g1 m23 a2 w
    let psg1 := psg1R x1p g1 px1
    let vec_v := w • (g1 - m23) - u • (g1 - m2)
    let rhs_I :=
      (cD + lam + lam * s / (u + a1)) * Df x2p px2 g1 psg1 -
      lam * Df x32p px32 g1 psg1 +
      (1 / 2 : ℝ) * kappa * ‖g1 - m2‖ ^ 2 -
      (1 / 2 : ℝ) * (lam / s) * ‖vec_v‖ ^ 2
    let rhs_II :=
      (1 + a2) * (((q + w) / w) * Df x32p px32 m23 psm23 - Df x32p px32 g1 psg1 +
        q * inner ℝ g1 (g1 - m23) - (1 / 2 : ℝ) * (q + w) * ‖g1 - m23‖ ^ 2)
    let ident :=
      w * (-Df x2p px2 g1 psg1 + Df x32p px32 g1 psg1 +
            Df x2p px2 m23 psm23 - Df x32p px32 m23 psm23) -
        s * w * inner ℝ g1 (g1 - m23) +
        w * w * ‖g1 - m23‖ ^ 2 -
        u * w * inner ℝ (g1 - m2) (g1 - m23)
    let pref := p * lam / (s * theta)
    let sq_vec := u • (g1 - m2) - ((1 - theta) * w / (theta * (C - 1))) • (g1 - m23)
    p * rhs_I + (1 - p) * rhs_II + pref * ident =
      pref * (
        (theta * K - w) * Df x2p px2 g1 psg1 +
        (w * (1 - s / q) - theta * s) * Df x32p px32 g1 psg1 +
        w * (t - 1) * Df x32p px32 m23 psm23 +
        w * Df x2p px2 m23 psm23 +
        (1 / 2 : ℝ) * theta * (C - 1) * ‖sq_vec‖ ^ 2 +
        (1 / 2 : ℝ) * w * w * (2 - theta - t - (1 - theta) ^ 2 / (theta * (C - 1))) *
          ‖g1 - m23‖ ^ 2) := by
  have htheta : thetaR u v w a1 b1 p ≠ 0 := by
    unfold thetaR
    apply div_ne_zero
    · exact mul_ne_zero (mul_ne_zero (div_ne_zero hp0 hp1) hlam) hw
    · exact mul_ne_zero hq ha2_1
  have hnorm_v : ‖w • (g1 - m23) - u • (g1 - m2)‖ ^ 2 =
      w ^ 2 * ‖g1 - m23‖ ^ 2 - 2 * w * u * inner ℝ (g1 - m2) (g1 - m23) +
      u ^ 2 * ‖g1 - m2‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
      real_inner_comm (g1 - m23) (g1 - m2)]
    simp only [Real.norm_eq_abs, RCLike.conj_to_real]
    nlinarith [sq_abs w, sq_abs u]
  have hnorm_sq :
      ‖u • (g1 - m2) -
          ((1 - thetaR u v w a1 b1 p) * w / (thetaR u v w a1 b1 p * (CR u v a1 b1 - 1))) •
            (g1 - m23)‖ ^ 2 =
      u ^ 2 * ‖g1 - m2‖ ^ 2 -
      2 * u * ((1 - thetaR u v w a1 b1 p) * w / (thetaR u v w a1 b1 p * (CR u v a1 b1 - 1))) *
        inner ℝ (g1 - m2) (g1 - m23) +
      ((1 - thetaR u v w a1 b1 p) * w / (thetaR u v w a1 b1 p * (CR u v a1 b1 - 1))) ^ 2 *
        ‖g1 - m23‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right]
    simp only [Real.norm_eq_abs, RCLike.conj_to_real]
    nlinarith [sq_abs u,
      sq_abs ((1 - thetaR u v w a1 b1 p) * w / (thetaR u v w a1 b1 p * (CR u v a1 b1 - 1)))]
  have hp_id : (1 - p) * (1 + (qR u v a1 b1 - 1 - w)) =
      p * lamR u v a1 b1 * w / (qR u v a1 b1 * thetaR u v w a1 b1 p) := by
    have hlam' := hlam
    unfold thetaR a2R
    generalize hL : lamR u v a1 b1 = L at hlam' ⊢
    generalize hQ : qR u v a1 b1 = Q at hq ⊢
    field_simp
  have hkap : kappaR u v a1 b1 = CR u v a1 b1 * lamR u v a1 b1 * u * u / sR v b1 := by
    have hlam' := hlam
    unfold CR
    generalize hL : lamR u v a1 b1 = L at hlam' ⊢
    generalize hS : sR v b1 = S at hs ⊢
    field_simp
  dsimp only
  rw [hnorm_v, hnorm_sq]
  exact lemma_3_1_sos_core u w a1 (sR v b1) (qR u v a1 b1) (lamR u v a1 b1) (cDR u a1)
    (kappaR u v a1 b1) (CR u v a1 b1) (KR u v a1 b1) (tR v w u a1 b1)
    (thetaR u v w a1 b1 p) p
    (Df (x2pR x1p g1 m2 a1 u) px2 g1 (psg1R x1p g1 px1))
    (Df (x32pR x1p g1 m23 (a2R u v w a1 b1) w) px32 g1 (psg1R x1p g1 px1))
    (Df (x32pR x1p g1 m23 (a2R u v w a1 b1) w) px32 m23 psm23)
    (Df (x2pR x1p g1 m2 a1 u) px2 m23 psm23)
    (inner ℝ g1 (g1 - m23)) (‖g1 - m2‖ ^ 2) (‖g1 - m23‖ ^ 2) (inner ℝ (g1 - m2) (g1 - m23))
    hw hua1 hs hq hlam htheta hC1 hkap rfl rfl hp_id

/-- Nonnegativity corollary of Identity (f): whenever the generalized Lemma 3.1
inequalities hold and the four `Df` gaps are nonnegative, the expected combination
`p * rhs_I + (1 - p) * rhs_II` is nonnegative. -/
theorem lemma_3_1_nonneg
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hua1 : 0 < u + a1)
    (hs : 0 < sR v b1) (hq : 0 < qR u v a1 b1)
    (hlam : 0 < lamR u v a1 b1) (hp0 : 0 < p) (hp1 : p < 1)
    (ha2_1 : 0 < 1 + a2R u v w a1 b1)
    (hC : 1 < CR u v a1 b1)
    (ht : 1 < tR v w u a1 b1)
    (hK : w < thetaR u v w a1 b1 p * KR u v a1 b1)
    (hcond6 : thetaR u v w a1 b1 p * sR v b1 < w * (1 - sR v b1 / qR u v a1 b1))
    (hcond8 : 0 < 2 - thetaR u v w a1 b1 p - tR v w u a1 b1)
    (hcond7 : (1 - thetaR u v w a1 b1 p) ^ 2 <
      thetaR u v w a1 b1 p * (CR u v a1 b1 - 1) * (2 - thetaR u v w a1 b1 p - tR v w u a1 b1))
    (hd1 : 0 ≤ Df (x2pR x1p g1 m2 a1 u) px2 g1 (psg1R x1p g1 px1))
    (hd2 : 0 ≤ Df (x32pR x1p g1 m23 (a2R u v w a1 b1) w) px32 g1 (psg1R x1p g1 px1))
    (hd3 : 0 ≤ Df (x32pR x1p g1 m23 (a2R u v w a1 b1) w) px32 m23 psm23)
    (hd4 : 0 ≤ Df (x2pR x1p g1 m2 a1 u) px2 m23 psm23) :
    let s := sR v b1
    let q := qR u v a1 b1
    let a2 := a2R u v w a1 b1
    let lam := lamR u v a1 b1
    let cD := cDR u a1
    let kappa := kappaR u v a1 b1
    let x2p := x2pR x1p g1 m2 a1 u
    let x32p := x32pR x1p g1 m23 a2 w
    let psg1 := psg1R x1p g1 px1
    let vec_v := w • (g1 - m23) - u • (g1 - m2)
    let rhs_I :=
      (cD + lam + lam * s / (u + a1)) * Df x2p px2 g1 psg1 -
      lam * Df x32p px32 g1 psg1 +
      (1 / 2 : ℝ) * kappa * ‖g1 - m2‖ ^ 2 -
      (1 / 2 : ℝ) * (lam / s) * ‖vec_v‖ ^ 2
    let rhs_II :=
      (1 + a2) * (((q + w) / w) * Df x32p px32 m23 psm23 - Df x32p px32 g1 psg1 +
        q * inner ℝ g1 (g1 - m23) - (1 / 2 : ℝ) * (q + w) * ‖g1 - m23‖ ^ 2)
    0 ≤ p * rhs_I + (1 - p) * rhs_II := by
  have htheta : 0 < thetaR u v w a1 b1 p := by
    unfold thetaR
    exact div_pos (mul_pos (mul_pos (div_pos hp0 (sub_pos.mpr hp1)) hlam) hw)
      (mul_pos hq ha2_1)
  have hpref : 0 < p * lamR u v a1 b1 / (sR v b1 * thetaR u v w a1 b1 p) :=
    div_pos (mul_pos hp0 hlam) (mul_pos hs htheta)
  have hident := four_df_identity u v w a1 b1 g1 m2 m23 x1p px1 px2 px32 psm23
  have hsos := lemma_3_1_sos_identity u v w a1 b1 p g1 m2 m23 x1p px1 px2 px32 psm23
    (ne_of_gt hu) (ne_of_gt hv) (ne_of_gt hw) (ne_of_gt hua1)
    (ne_of_gt hs) (ne_of_gt hq) (ne_of_gt hlam) (ne_of_gt (sub_pos.mpr hp1))
    (ne_of_gt hp0) (ne_of_gt ha2_1) (ne_of_gt (sub_pos.mpr hC))
  dsimp only at hsos hident ⊢
  rw [hident, mul_zero, add_zero] at hsos
  rw [hsos]
  apply mul_nonneg (le_of_lt hpref)
  have hcoeff_last :
      0 ≤ 2 - thetaR u v w a1 b1 p - tR v w u a1 b1 -
        (1 - thetaR u v w a1 b1 p) ^ 2 / (thetaR u v w a1 b1 p * (CR u v a1 b1 - 1)) := by
    have hden : 0 < thetaR u v w a1 b1 p * (CR u v a1 b1 - 1) :=
      mul_pos htheta (sub_pos.mpr hC)
    exact sub_nonneg.mpr ((div_le_iff₀ hden).mpr (le_of_lt (by rw [mul_comm]; exact hcond7)))
  have h1 : 0 ≤ (thetaR u v w a1 b1 p * KR u v a1 b1 - w) *
      Df (x2pR x1p g1 m2 a1 u) px2 g1 (psg1R x1p g1 px1) :=
    mul_nonneg (sub_nonneg.mpr (le_of_lt hK)) hd1
  have h2 : 0 ≤ (w * (1 - sR v b1 / qR u v a1 b1) - thetaR u v w a1 b1 p * sR v b1) *
      Df (x32pR x1p g1 m23 (a2R u v w a1 b1) w) px32 g1 (psg1R x1p g1 px1) :=
    mul_nonneg (sub_nonneg.mpr (le_of_lt hcond6)) hd2
  have h3 : 0 ≤ w * (tR v w u a1 b1 - 1) *
      Df (x32pR x1p g1 m23 (a2R u v w a1 b1) w) px32 m23 psm23 :=
    mul_nonneg (mul_nonneg (le_of_lt hw) (sub_nonneg.mpr (le_of_lt ht))) hd3
  have h4 : 0 ≤ w * Df (x2pR x1p g1 m2 a1 u) px2 m23 psm23 :=
    mul_nonneg (le_of_lt hw) hd4
  have h5 : 0 ≤ (1 / 2 : ℝ) * thetaR u v w a1 b1 p * (CR u v a1 b1 - 1) *
      ‖u • (g1 - m2) -
        ((1 - thetaR u v w a1 b1 p) * w / (thetaR u v w a1 b1 p * (CR u v a1 b1 - 1))) •
          (g1 - m23)‖ ^ 2 :=
    mul_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt htheta)) (sub_nonneg.mpr (le_of_lt hC)))
      (sq_nonneg _)
  have h6 : 0 ≤ (1 / 2 : ℝ) * w * w *
      (2 - thetaR u v w a1 b1 p - tR v w u a1 b1 -
        (1 - thetaR u v w a1 b1 p) ^ 2 / (thetaR u v w a1 b1 p * (CR u v a1 b1 - 1))) *
      ‖g1 - m23‖ ^ 2 :=
    mul_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hw)) (le_of_lt hw)) hcoeff_last)
      (sq_nonneg _)
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg h1 h2) h3) h4) h5) h6

end Identities

end AlgebraicIdentities

section ExactCertificates

/-! ### Exact verification of the three rational certificates -/

/-- Step 1: Silver 2-block schedule (`b_s = 70/169`, `W_2 = 408/169`). -/
def b_silver : ℚ := 70 / 169
def W2 : ℚ := 2 + b_silver

theorem W2_eq : W2 = 408 / 169 := by
  unfold W2 b_silver; norm_num

theorem silver_condition : b_silver * W2 ≤ 1 := by
  simp only [b_silver, W2]; norm_num

theorem silver_product_eq : b_silver * W2 = 28560 / 28561 := by
  simp only [b_silver, W2]; norm_num

/-- Step 2: Sharp 3-block schedule `rand(1, 1, 1)` with `w_23 = W_2`. -/
def P3 : Params := {
  w1 := 1
  w2 := 1
  w3 := 1
  w23 := W2
  a1 := 6613 / 50000
  b1 := 46919 / 50000
  p := 233 / 1000
}

def W3 : ℚ := 50883 / 12500

theorem P3_W_eq : P3.W = W3 := by
  unfold Params.W Params.q Params.s Params.u Params.v P3 W2 b_silver W3
  norm_num

theorem P3_valid : P3.Valid := by
  unfold Params.Valid Params.theta Params.t Params.K Params.C Params.kappa Params.c1
    Params.cD Params.lam Params.a2 Params.q Params.s Params.w Params.v Params.u P3 W2 b_silver
  norm_num

theorem P3_p_identity :
    (1 - P3.p) * (1 + P3.a2) = P3.p * P3.lam * P3.w / (P3.q * P3.theta) := by
  apply Params.p_identity
  all_goals
    simp only [Params.lam, Params.a2, Params.q, Params.s, Params.w, Params.v, Params.u,
      P3, W2, b_silver]
    norm_num

/-- Step 3: Clean 5-block schedule `rand(2, 1, 2)` with `(w_1, w_2, w_3, w_23) = (W_2, 1, W_2, W_3)`. -/
def P5 : Params := {
  w1 := W2
  w2 := 1
  w3 := W2
  w23 := W3
  a1 := 81 / 1000
  b1 := 769 / 1000
  p := 51 / 200
}

def W5 : ℚ := 6659 / 845

theorem P5_a2_eq : P5.a2 = 2948273 / 5100000 := by
  unfold Params.a2 Params.q Params.s Params.w Params.v Params.u P5 W2 b_silver W3
  norm_num

theorem P5_q_eq : P5.q = 6659 / 2040 := by
  unfold Params.q Params.s Params.v Params.u P5 W2 b_silver
  norm_num

theorem P5_W_eq : P5.W = W5 := by
  unfold Params.W Params.q Params.s Params.v Params.u P5 W2 b_silver W5
  norm_num

theorem P5_valid : P5.Valid := by
  unfold Params.Valid Params.theta Params.t Params.K Params.C Params.kappa Params.c1
    Params.cD Params.lam Params.a2 Params.q Params.s Params.w Params.v Params.u
    P5 W2 b_silver W3
  norm_num

theorem P5_p_identity :
    (1 - P5.p) * (1 + P5.a2) = P5.p * P5.lam * P5.w / (P5.q * P5.theta) := by
  apply Params.p_identity
  all_goals
    simp only [Params.lam, Params.a2, Params.q, Params.s, Params.w, Params.v, Params.u,
      P5, W2, b_silver, W3]
    norm_num

end ExactCertificates

section ExponentComparisons

/-! ### Clean proofs of the exponent bounds

We use the rational chain
  `log_3(118/29) < log_3(50883/12500) < 32/25 < 1.282 < 50/39 < log_5(6659/845)`.
-/

private theorem log_ratio_lt_rat {a b : ℝ} {p q : ℕ}
    (ha : 0 < a) (hb : 1 < b) (hq : 0 < q) (hpow : a ^ q < b ^ p) :
    Real.log a / Real.log b < (p : ℝ) / (q : ℝ) := by
  have hlogb : 0 < Real.log b := Real.log_pos hb
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  rw [div_lt_div_iff₀ hlogb hqR]
  have hlog : Real.log (a ^ q) < Real.log (b ^ p) :=
    Real.log_lt_log (pow_pos ha q) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  linarith

private theorem rat_lt_log_ratio {a b : ℝ} {p q : ℕ}
    (hb : 1 < b) (hq : 0 < q) (hpow : b ^ p < a ^ q) :
    (p : ℝ) / (q : ℝ) < Real.log a / Real.log b := by
  have hlogb : 0 < Real.log b := Real.log_pos hb
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hbpos : 0 < b := lt_trans zero_lt_one hb
  rw [div_lt_div_iff₀ hqR hlogb]
  have hlog : Real.log (b ^ p) < Real.log (a ^ q) :=
    Real.log_lt_log (pow_pos hbpos p) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  linarith

theorem beta5_gt_50_div_39 :
    (50 / 39 : ℝ) < Real.log (6659 / 845) / Real.log 5 := by
  have h := rat_lt_log_ratio (a := (6659 / 845 : ℝ)) (b := (5 : ℝ)) (p := 50) (q := 39)
    (by norm_num) (by norm_num) (by norm_num)
  simpa using h

theorem beta5_gt_1_282 :
    (1.282 : ℝ) < Real.log (6659 / 845) / Real.log 5 := by
  linarith [beta5_gt_50_div_39]

theorem beta3_lt_32_div_25 :
    Real.log (50883 / 12500) / Real.log 3 < (32 / 25 : ℝ) := by
  have h := log_ratio_lt_rat (a := (50883 / 12500 : ℝ)) (b := (3 : ℝ)) (p := 32) (q := 25)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa using h

theorem gsw_lt_32_div_25 :
    Real.log (118 / 29) / Real.log 3 < (32 / 25 : ℝ) := by
  have h := log_ratio_lt_rat (a := (118 / 29 : ℝ)) (b := (3 : ℝ)) (p := 32) (q := 25)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa using h

/-- Primary exponent comparison: 5-block `rand(2, 1, 2)` strictly beats GSW Theorem 1.2. -/
theorem gsw_lt_beta5 :
    Real.log (118 / 29) / Real.log 3 < Real.log (6659 / 845) / Real.log 5 := by
  linarith [gsw_lt_32_div_25, beta5_gt_50_div_39]

/-- 5-block `rand(2, 1, 2)` also strictly beats the sharp 3-block certificate. -/
theorem beta3_lt_beta5 :
    Real.log (50883 / 12500) / Real.log 3 < Real.log (6659 / 845) / Real.log 5 := by
  linarith [beta3_lt_32_div_25, beta5_gt_50_div_39]

/-- Recursive schedule length and weight formula for `m ≥ 0`. -/
def schedLen : ℕ → ℕ
  | 0 => 0
  | m + 1 => 5 * schedLen m + 4

theorem schedLen_eq (m : ℕ) : schedLen m + 1 = 5 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [schedLen, pow_succ]
    omega

end ExponentComparisons

end RandGD

#print axioms RandGD.silver_condition
#print axioms RandGD.P3_W_eq
#print axioms RandGD.P3_valid
#print axioms RandGD.P3_p_identity
#print axioms RandGD.P5_a2_eq
#print axioms RandGD.P5_q_eq
#print axioms RandGD.P5_W_eq
#print axioms RandGD.P5_valid
#print axioms RandGD.P5_p_identity
#print axioms RandGD.eq_composition_third_coeff
#print axioms RandGD.grad_elim_identity
#print axioms RandGD.lemma_3_4_identity
#print axioms RandGD.lemma_3_5_identity
#print axioms RandGD.four_df_identity
#print axioms RandGD.lemma_3_1_sos_identity
#print axioms RandGD.lemma_3_1_nonneg
#print axioms RandGD.beta5_gt_1_282
#print axioms RandGD.gsw_lt_beta5
#print axioms RandGD.beta3_lt_beta5
#print axioms RandGD.schedLen_eq
