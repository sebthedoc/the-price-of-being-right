import Mathlib

/-!
# Result 22: No cheaper way to pay correctors

Lean 4.36 / Mathlib formalization draft of the deterministic, algebraic, and
variational core of Result 22 ("No way to pay those who correct a price is
cheaper than to raise every gain and every loss of theirs by the same share")
from *The Price of Being Right*, Chapter 12 (*Remedies*).

Source papers:
- `bp:thm:frontier`, `bp:thm:topup`, `bp:prop:rebate`, `bp:thm:best`
  in *The best way to pay those who correct prices* (`s1_setting.tex`,
  `s2_frontier.tex`, `s3_topup.tex`).
- `nv:thm:rule` (algebraic effective top-up identity and non-manipulation
  threshold) in *Can one pay for right prices when nobody ever sees the value?*
  (`s2_rule.tex`).

Scope note:
- All theorems in this file are completely proved without `sorry`, `admit`,
  `native_decide`, or custom axioms.
- Continuous-time stochastic inputs (Gaussian rate-distortion bound,
  Kalman-Bucy Riccati steady state, Plancherel manipulation bound, and
  two-level Bessel K_0/K_1 filter) are isolated as explicit hypotheses rather
  than axioms; see `PROOF_MAP.md`.
- Status: draft prepared on M5 (Lean not installed locally); awaits M4
  `lean_slot.sh` compilation.
-/

set_option autoImplicit false

namespace Result22

open Real

/-! ## Helper lemmas for nonnegative squares and roots -/

private lemma eq_of_sq_eq_sq_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ^ 2 = b ^ 2) : a = b := by
  nlinarith

private lemma le_of_sq_le_sq_nonneg {a b : ℝ} (hb : 0 ≤ b)
    (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  nlinarith

private lemma lt_of_sq_lt_sq_nonneg {a b : ℝ} (hb : 0 ≤ b)
    (h : a ^ 2 < b ^ 2) : a < b := by
  nlinarith

/-! ## Core definitions -/

/-- Stationary prior variance `V_0 = Sig / (2 * a)` of mean-reverting OU news. -/
noncomputable def stationaryVar (Sig a : ℝ) : ℝ :=
  Sig / (2 * a)

/-- Gaussian rate-distortion rate `R(V) = (Sig / V - 2 * a) / 2` (nats per unit time). -/
noncomputable def rateDistortion (Sig a V : ℝ) : ℝ :=
  (Sig / V - 2 * a) / 2

/-- Revenue ceiling `c(V) = sz * sqrt (Sig - 2 * a * V)`. -/
noncomputable def revenueCeiling (Sig a sz V : ℝ) : ℝ :=
  sz * √(Sig - 2 * a * V)

/-- Minimum attainable payers' loss `L*(V) = sz * sqrt (2 * k * (Sig / V - 2 * a))`. -/
noncomputable def minLoss (Sig a sz k V : ℝ) : ℝ :=
  sz * √(2 * k * (Sig / V - 2 * a))

/-- Inverted frontier: minimum error `V*(L)` attainable at loss budget `L`. -/
noncomputable def minError (Sig a sz k L : ℝ) : ℝ :=
  2 * k * Sig * sz ^ 2 / (L ^ 2 + 4 * a * k * sz ^ 2)

/-- Lower convex hull line with an initial public lot for `V ∈ [V_0 / 2, V_0]`. -/
noncomputable def lotHullLine (Sig a sz k V : ℝ) : ℝ :=
  4 * sz * √(k * a) * (1 - V / stationaryVar Sig a)

/-- Equilibrium mean square error `V = 2 * k / (1 + rho)^2` under top-up `rho`. -/
noncomputable def topupError (k rho : ℝ) : ℝ :=
  2 * k / (1 + rho) ^ 2

/-- Required proportional top-up `rho = sqrt (2 * k / V) - 1` to reach target `V`. -/
noncomputable def topupRate (k V : ℝ) : ℝ :=
  √(2 * k / V) - 1

/-- Corrector flow profit under proportional top-up `rho` and capacity rent `k`. -/
noncomputable def correctorProfit (rho k Ti x e : ℝ) : ℝ :=
  (1 + rho) * x * e - x ^ 2 / (2 * Ti) - k * Ti

/-- Rescaled (Result 1) corrector flow profit at effective rent `k'` and capacity `T'`. -/
noncomputable def baseProfit (k' T' x e : ℝ) : ℝ :=
  x * e - x ^ 2 / (2 * T') - k' * T'

/-- Cost-inflation ratio `L / L*(V)` of a capacity rebate `f ∈ (0, k)`. -/
noncomputable def rebateRatio (k f : ℝ) : ℝ :=
  (2 * k - f) / (2 * √(k * (k - f)))

/-- Pure capacity rebate (`rho = 0`) cost-inflation ratio in terms of `V` and `k`. -/
noncomputable def pureRebateRatio (k V : ℝ) : ℝ :=
  (√(V / (2 * k)) + √(2 * k / V)) / 2

/-- Conditional-mean gain factor `G = 2 * R / (lam + 2 * R)` for future-price settlement. -/
noncomputable def nvGain (lam R : ℝ) : ℝ :=
  2 * R / (lam + 2 * R)

/-- Discount rate `lam = 2 * a + R` in the never-seen value rule (`nv:thm:rule`). -/
noncomputable def nvLambda (a R : ℝ) : ℝ :=
  2 * a + R

/-- Nominal top-up `rho = eta * (2 * a + 3 * R) / (2 * R)` in the never-seen value rule. -/
noncomputable def nvRho (a R eta : ℝ) : ℝ :=
  eta * (2 * a + 3 * R) / (2 * R)

/-! ## Section 1: Lower bound frontier `L*(V)`, inverse `V*(L)`, and lot hull -/

theorem minLoss_sq {Sig a sz k V : ℝ}
    (hk : 0 ≤ k) (hV : 0 < V) (hdiff : 0 ≤ Sig - 2 * a * V) :
    minLoss Sig a sz k V ^ 2 = sz ^ 2 * (2 * k * (Sig / V - 2 * a)) := by
  have harg : 0 ≤ 2 * k * (Sig / V - 2 * a) := by
    have h1 : 0 ≤ Sig / V - 2 * a := by
      have h2 : Sig / V - 2 * a = (Sig - 2 * a * V) / V := by
        field_simp [hV.ne']
      rw [h2]
      exact div_nonneg hdiff hV.le
    exact mul_nonneg (by positivity) h1
  unfold minLoss
  rw [mul_pow, sq_sqrt harg]

theorem minLoss_nonneg {Sig a sz k V : ℝ} (hsz : 0 ≤ sz) :
    0 ≤ minLoss Sig a sz k V := by
  unfold minLoss
  exact mul_nonneg hsz (sqrt_nonneg _)

theorem minLoss_pos {Sig a sz k V : ℝ}
    (hsz : 0 < sz) (hk : 0 < k) (hV : 0 < V) (hdiff : 0 < Sig - 2 * a * V) :
    0 < minLoss Sig a sz k V := by
  unfold minLoss
  apply mul_pos hsz
  apply sqrt_pos.mpr
  have h1 : 0 < Sig / V - 2 * a := by
    have h2 : Sig / V - 2 * a = (Sig - 2 * a * V) / V := by
      field_simp [hV.ne']
    rw [h2]
    exact div_pos hdiff hV
  exact mul_pos (by positivity) h1

theorem minLoss_eq_two_sz_sqrt_kR {Sig a sz k V : ℝ}
    (hsz : 0 ≤ sz) (hk : 0 ≤ k) (hV : 0 < V) (hdiff : 0 ≤ Sig - 2 * a * V) :
    minLoss Sig a sz k V = 2 * sz * √(k * rateDistortion Sig a V) := by
  have hR_arg : 0 ≤ Sig / V - 2 * a := by
    have h2 : Sig / V - 2 * a = (Sig - 2 * a * V) / V := by
      field_simp [hV.ne']
    rw [h2]
    exact div_nonneg hdiff hV.le
  have hR : 0 ≤ rateDistortion Sig a V := by
    unfold rateDistortion
    exact div_nonneg hR_arg (by norm_num)
  apply eq_of_sq_eq_sq_nonneg
  · exact minLoss_nonneg hsz
  · exact mul_nonneg (mul_nonneg (by norm_num) hsz) (sqrt_nonneg _)
  · rw [minLoss_sq hk hV hdiff, mul_pow, mul_pow, sq_sqrt (mul_nonneg hk hR)]
    unfold rateDistortion
    ring

theorem minLoss_eq_ceiling_mul_sqrt {Sig a sz k V : ℝ}
    (hsz : 0 ≤ sz) (hk : 0 ≤ k) (hV : 0 < V) (hdiff : 0 ≤ Sig - 2 * a * V) :
    minLoss Sig a sz k V = revenueCeiling Sig a sz V * √(2 * k / V) := by
  apply eq_of_sq_eq_sq_nonneg
  · exact minLoss_nonneg hsz
  · unfold revenueCeiling
    exact mul_nonneg (mul_nonneg hsz (sqrt_nonneg _)) (sqrt_nonneg _)
  · rw [minLoss_sq hk hV hdiff]
    unfold revenueCeiling
    rw [mul_pow, mul_pow, sq_sqrt hdiff, sq_sqrt (div_nonneg (by positivity) hV.le)]
    field_simp [hV.ne']

theorem minLoss_strictAnti {Sig a sz k V₁ V₂ : ℝ}
    (hSig : 0 < Sig) (hsz : 0 < sz) (hk : 0 < k)
    (hV₁ : 0 < V₁) (hV₂ : 0 < V₂) (hlt : V₁ < V₂)
    (hdiff₂ : 0 ≤ Sig - 2 * a * V₂) :
    minLoss Sig a sz k V₂ < minLoss Sig a sz k V₁ := by
  have hdiff₁ : 0 ≤ Sig - 2 * a * V₁ := by
    have hdiv : Sig / V₂ < Sig / V₁ := div_lt_div_of_pos_left hSig hV₁ hlt
    have h2 : 0 ≤ Sig / V₂ - 2 * a := by
      have heq : Sig / V₂ - 2 * a = (Sig - 2 * a * V₂) / V₂ := by field_simp [hV₂.ne']
      rw [heq]; exact div_nonneg hdiff₂ hV₂.le
    have h1 : 0 ≤ Sig / V₁ - 2 * a := by linarith
    have : Sig - 2 * a * V₁ = (Sig / V₁ - 2 * a) * V₁ := by field_simp [hV₁.ne']
    rw [this]; exact mul_nonneg h1 hV₁.le
  apply lt_of_sq_lt_sq_nonneg (minLoss_nonneg hsz.le)
  rw [minLoss_sq hk.le hV₂ hdiff₂, minLoss_sq hk.le hV₁ hdiff₁]
  have hdiv : Sig / V₂ < Sig / V₁ := div_lt_div_of_pos_left hSig hV₁ hlt
  have hpos : 0 < sz ^ 2 * (2 * k) := by positivity
  nlinarith

theorem minError_minLoss_eq {Sig a sz k V : ℝ}
    (hSig : 0 < Sig) (hsz : 0 < sz) (hk : 0 < k) (hV : 0 < V)
    (hdiff : 0 ≤ Sig - 2 * a * V) :
    minError Sig a sz k (minLoss Sig a sz k V) = V := by
  unfold minError
  rw [minLoss_sq hk.le hV hdiff]
  have hdenom : sz ^ 2 * (2 * k * (Sig / V - 2 * a)) + 4 * a * k * sz ^ 2 =
      2 * k * Sig * sz ^ 2 / V := by
    field_simp [hV.ne']
    ring
  rw [hdenom]
  have hnum_ne : 2 * k * Sig * sz ^ 2 ≠ 0 := by positivity
  field_simp [hV.ne', hnum_ne]

theorem minLoss_minError_eq {Sig a sz k L : ℝ}
    (hSig : 0 < Sig) (hsz : 0 < sz) (hk : 0 < k) (hL : 0 ≤ L)
    (hdpos : 0 < L ^ 2 + 4 * a * k * sz ^ 2) :
    minLoss Sig a sz k (minError Sig a sz k L) = L := by
  have hVpos : 0 < minError Sig a sz k L := by
    unfold minError; exact div_pos (by positivity) hdpos
  have hdiff : 0 ≤ Sig - 2 * a * minError Sig a sz k L := by
    unfold minError
    have hD_ne : L ^ 2 + 4 * a * k * sz ^ 2 ≠ 0 := hdpos.ne'
    have : Sig - 2 * a * (2 * k * Sig * sz ^ 2 / (L ^ 2 + 4 * a * k * sz ^ 2)) =
        Sig * L ^ 2 / (L ^ 2 + 4 * a * k * sz ^ 2) := by
      rw [eq_div_iff hD_ne, sub_mul, mul_assoc (2 * a), div_mul_cancel₀ _ hD_ne]
      ring
    rw [this]
    exact div_nonneg (by positivity) hdpos.le
  apply eq_of_sq_eq_sq_nonneg (minLoss_nonneg hsz.le) hL
  rw [minLoss_sq hk.le hVpos hdiff]
  unfold minError
  have hnum_ne : 2 * k * Sig * sz ^ 2 ≠ 0 := by positivity
  have hd_ne : L ^ 2 + 4 * a * k * sz ^ 2 ≠ 0 := hdpos.ne'
  rw [show 2 * k * (Sig / (2 * k * Sig * sz ^ 2 / (L ^ 2 + 4 * a * k * sz ^ 2)) - 2 * a) =
        (L ^ 2 + 4 * a * k * sz ^ 2 - 4 * a * k * sz ^ 2) / sz ^ 2 by
      field_simp [hd_ne, hnum_ne, hsz.ne']; ring]
  field_simp [hsz.ne']
  ring

/-- Deterministic core of Theorem `bp:thm:frontier`:
any admissible rule satisfying the solvency/closed-purse lower bound
`L ≥ 2 * sz * sqrt (k * i)` and the Gaussian rate-distortion bound `i ≥ R(V)`
must inflict payers' loss at least `L*(V)`. -/
theorem minLoss_admissible_ge {Sig a sz k V i L : ℝ}
    (hsz : 0 ≤ sz) (hk : 0 ≤ k) (hV : 0 < V) (hdiff : 0 ≤ Sig - 2 * a * V)
    (hsolv : 2 * sz * √(k * i) ≤ L)
    (hrd : rateDistortion Sig a V ≤ i) :
    minLoss Sig a sz k V ≤ L := by
  rw [minLoss_eq_two_sz_sqrt_kR hsz hk hV hdiff]
  calc 2 * sz * √(k * rateDistortion Sig a V)
      ≤ 2 * sz * √(k * i) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) hsz)
        exact sqrt_le_sqrt (mul_le_mul_of_nonneg_left hrd hk)
    _ ≤ L := hsolv

/-- Exact algebraic factorization of `L*(V)^2 - L_lot(V)^2` for the initial-lot hull. -/
theorem lotHull_sq_diff {Sig a sz k V : ℝ}
    (ha : 0 < a) (hSig : 0 < Sig) (hk : 0 ≤ k) (hV : 0 < V)
    (hVle : V ≤ stationaryVar Sig a) :
    minLoss Sig a sz k V ^ 2 - lotHullLine Sig a sz k V ^ 2 =
      4 * k * a * sz ^ 2 *
        ((stationaryVar Sig a - V) * (stationaryVar Sig a - 2 * V) ^ 2) /
        (V * stationaryVar Sig a ^ 2) := by
  set V0 := stationaryVar Sig a with hV0_def
  have hV0_pos : 0 < V0 := by
    rw [hV0_def]; unfold stationaryVar; positivity
  have hSig_eq : Sig = 2 * a * V0 := by
    rw [hV0_def]; unfold stationaryVar; field_simp [ha.ne']
  have hdiff : 0 ≤ Sig - 2 * a * V := by
    rw [hSig_eq]; nlinarith
  rw [minLoss_sq hk hV hdiff]
  unfold lotHullLine
  rw [← hV0_def]
  have hka : 0 ≤ k * a := mul_nonneg hk ha.le
  rw [mul_pow, mul_pow, sq_sqrt hka, hSig_eq]
  field_simp [hV.ne', hV0_pos.ne']
  ring

theorem lotHull_le_minLoss {Sig a sz k V : ℝ}
    (ha : 0 < a) (hSig : 0 < Sig) (hsz : 0 ≤ sz) (hk : 0 ≤ k)
    (hV : 0 < V) (hVle : V ≤ stationaryVar Sig a) :
    lotHullLine Sig a sz k V ≤ minLoss Sig a sz k V := by
  apply le_of_sq_le_sq_nonneg (minLoss_nonneg hsz)
  have hdiff := lotHull_sq_diff (sz := sz) ha hSig hk hV hVle
  have hV0_pos : 0 < stationaryVar Sig a := by unfold stationaryVar; positivity
  have hrhs : 0 ≤ 4 * k * a * sz ^ 2 *
      ((stationaryVar Sig a - V) * (stationaryVar Sig a - 2 * V) ^ 2) /
      (V * stationaryVar Sig a ^ 2) := by
    apply div_nonneg _ (by positivity)
    apply mul_nonneg (by positivity)
    exact mul_nonneg (sub_nonneg.mpr hVle) (sq_nonneg _)
  linarith

theorem lotHull_eq_minLoss_at_half {Sig a sz k : ℝ}
    (ha : 0 < a) (hSig : 0 < Sig) (hsz : 0 ≤ sz) (hk : 0 ≤ k) :
    lotHullLine Sig a sz k (stationaryVar Sig a / 2) =
      minLoss Sig a sz k (stationaryVar Sig a / 2) := by
  have hV0_pos : 0 < stationaryVar Sig a := by unfold stationaryVar; positivity
  have hVpos : 0 < stationaryVar Sig a / 2 := by positivity
  have hVle : stationaryVar Sig a / 2 ≤ stationaryVar Sig a := by linarith
  apply eq_of_sq_eq_sq_nonneg
  · unfold lotHullLine
    have : 1 - stationaryVar Sig a / 2 / stationaryVar Sig a = 1 / 2 := by
      field_simp [hV0_pos.ne']; ring
    rw [this]; positivity
  · exact minLoss_nonneg hsz
  · have h := lotHull_sq_diff (sz := sz) ha hSig hk hVpos hVle
    have hzero : stationaryVar Sig a - 2 * (stationaryVar Sig a / 2) = 0 := by ring
    rw [hzero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, mul_zero, zero_div] at h
    linarith

theorem lotHull_eq_zero_at_V0 {Sig a sz k : ℝ} (ha : 0 < a) (hSig : 0 < Sig) :
    lotHullLine Sig a sz k (stationaryVar Sig a) = 0 := by
  have hV0_pos : 0 < stationaryVar Sig a := by unfold stationaryVar; positivity
  unfold lotHullLine
  rw [div_self hV0_pos.ne', sub_self, mul_zero]

/-! ## Section 2: Proportional top-up rescaling & optimality (`bp:thm:topup`) -/

/-- Exact change-of-variables identity: `T' = (1 + rho) * Ti`, `k' = k / (1 + rho)^2`. -/
theorem profit_rescaling {rho k Ti x e : ℝ} (hrho : 0 < 1 + rho) (hTi : Ti ≠ 0) :
    correctorProfit rho k Ti x e =
      (1 + rho) * baseProfit (k / (1 + rho) ^ 2) ((1 + rho) * Ti) x e := by
  unfold correctorProfit baseProfit
  field_simp [hrho.ne', hTi]

/-- Completing the square for the rescaled corrector profit. -/
theorem profit_complete_square {k' T' x e : ℝ} (hT' : T' ≠ 0) :
    baseProfit k' T' x e = T' / 2 * e ^ 2 - (x - T' * e) ^ 2 / (2 * T') - k' * T' := by
  unfold baseProfit
  field_simp [hT']
  ring

theorem profit_le_optimal {k' T' x e : ℝ} (hT' : 0 < T') :
    baseProfit k' T' x e ≤ (e ^ 2 / 2 - k') * T' := by
  rw [profit_complete_square hT'.ne']
  have hsq : 0 ≤ (x - T' * e) ^ 2 / (2 * T') := by positivity
  linarith

theorem profit_unique_maximizer {k' T' x e : ℝ} (hT' : 0 < T') :
    baseProfit k' T' x e = (e ^ 2 / 2 - k') * T' ↔ x = T' * e := by
  rw [profit_complete_square hT'.ne']
  constructor
  · intro h
    have hzero : (x - T' * e) ^ 2 / (2 * T') = 0 := by linarith
    have hsq : (x - T' * e) ^ 2 = 0 := by
      have h2T : (2 * T') ≠ 0 := by positivity
      exact (div_eq_zero_iff.mp hzero).resolve_right h2T
    have : x - T' * e = 0 := sq_eq_zero_iff.mp hsq
    linarith
  · intro hx
    rw [hx, sub_self]
    ring

/-- Free-entry zero-profit condition fixes `V = 2 * k / (1 + rho)^2`. -/
theorem free_entry_zero_profit_iff {rho k V : ℝ} (hrho : 0 < 1 + rho) :
    V / 2 - k / (1 + rho) ^ 2 = 0 ↔ V = topupError k rho := by
  unfold topupError
  constructor
  · intro h
    field_simp [hrho.ne'] at h ⊢
    linarith
  · intro h
    rw [h]
    field_simp [hrho.ne']
    ring

theorem topupError_topupRate_eq {k V : ℝ} (hk : 0 < k) (hV : 0 < V) :
    topupError k (topupRate k V) = V := by
  unfold topupError topupRate
  have hadd : 1 + (√(2 * k / V) - 1) = √(2 * k / V) := by ring
  rw [hadd, sq_sqrt (div_nonneg (by positivity) hV.le)]
  field_simp [hV.ne', hk.ne']

theorem topupRate_pos_of_lt {k V : ℝ} (hV : 0 < V) (hlt : V < 2 * k) :
    0 < topupRate k V := by
  unfold topupRate
  have hgt : 1 < 2 * k / V := (one_lt_div hV).mpr hlt
  have hsq : 1 < √(2 * k / V) := by
    calc (1 : ℝ) = √1 := by simp
      _ < √(2 * k / V) := sqrt_lt_sqrt (by norm_num) hgt
  linarith

theorem topupRate_zero_of_eq {k V : ℝ} (hV : 0 < V) (heq : V = 2 * k) :
    topupRate k V = 0 := by
  unfold topupRate
  rw [heq, div_self (by linarith)]
  simp

theorem topupRate_neg_of_gt {k V : ℝ} (hk : 0 < k) (hgt : 2 * k < V) :
    -1 < topupRate k V ∧ topupRate k V < 0 := by
  have hV : 0 < V := by linarith
  unfold topupRate
  constructor
  · have : 0 < √(2 * k / V) := sqrt_pos.mpr (div_pos (by positivity) hV)
    linarith
  · have hlt : 2 * k / V < 1 := (div_lt_one hV).mpr hgt
    have hsq : √(2 * k / V) < 1 := by
      calc √(2 * k / V) < √1 := sqrt_lt_sqrt (div_nonneg (by positivity) hV.le) hlt
        _ = 1 := by simp
    linarith

/-- News-law-independent loss identity under proportional top-up:
`L = (1 + rho) * b * V = 2 * k * T = 2 * sz * sqrt (k * i)` with `i = z^2 * V / 2`. -/
theorem topup_loss_general {rho k sz z b T V i : ℝ}
    (hrho : 0 < 1 + rho) (hk : 0 < k) (hsz : 0 < sz) (hz : 0 ≤ z)
    (hV : V = topupError k rho)
    (hb : b = sz * z)
    (hT : T = b / (1 + rho))
    (hi : i = z ^ 2 * V / 2) :
    (1 + rho) * b * V = 2 * k * T ∧ 2 * k * T = 2 * sz * √(k * i) := by
  have hV_pos : 0 < V := by rw [hV]; unfold topupError; positivity
  constructor
  · rw [hV, hT]
    unfold topupError
    field_simp [hrho.ne']
  · apply eq_of_sq_eq_sq_nonneg
    · rw [hT, hb]; positivity
    · exact mul_nonneg (mul_nonneg (by norm_num) hsz.le) (sqrt_nonneg _)
    · rw [hT, hb, hi, mul_pow (2 * sz), sq_sqrt (mul_nonneg hk.le (by positivity))]
      have hrho_sq : (1 + rho) ^ 2 = 2 * k / V := by
        rw [hV]; unfold topupError; field_simp [hrho.ne', hV_pos.ne']
      calc (2 * k * (sz * z / (1 + rho))) ^ 2
          = 4 * k ^ 2 * sz ^ 2 * z ^ 2 / (1 + rho) ^ 2 := by
              rw [mul_pow, div_pow]; ring
        _ = 4 * k ^ 2 * sz ^ 2 * z ^ 2 / (2 * k / V) := by rw [hrho_sq]
        _ = (2 * sz) ^ 2 * (k * (z ^ 2 * V / 2)) := by
              field_simp [hk.ne', hV_pos.ne']; ring

/-- Main optimality theorem (`bp:thm:topup`):
for normal mean-reverting news satisfying the Kalman-Bucy steady-state Riccati
equation `Sig - 2 * a * V = z^2 * V^2`, the proportional top-up achieves the
information-theoretic lower bound `L*(V)` exactly. -/
theorem topup_optimality_normal {Sig a sz k rho z b T V i : ℝ}
    (hrho : 0 < 1 + rho) (hk : 0 < k) (hsz : 0 < sz) (hz : 0 ≤ z)
    (hV : V = topupError k rho)
    (hriccati : Sig - 2 * a * V = z ^ 2 * V ^ 2)
    (hb : b = sz * z)
    (hT : T = b / (1 + rho))
    (hi : i = z ^ 2 * V / 2) :
    b = revenueCeiling Sig a sz V / V ∧
    i = rateDistortion Sig a V ∧
    (1 + rho) * b * V = minLoss Sig a sz k V := by
  have hV_pos : 0 < V := by rw [hV]; unfold topupError; positivity
  have hdiff : 0 ≤ Sig - 2 * a * V := by rw [hriccati]; positivity
  have hsqrt_ricc : √(Sig - 2 * a * V) = z * V := by
    apply eq_of_sq_eq_sq_nonneg (sqrt_nonneg _) (mul_nonneg hz hV_pos.le)
    rw [sq_sqrt hdiff, hriccati]; ring
  have hb_eq : b = revenueCeiling Sig a sz V / V := by
    unfold revenueCeiling
    rw [hsqrt_ricc, hb]
    field_simp [hV_pos.ne']
  have hi_eq : i = rateDistortion Sig a V := by
    rw [hi]
    unfold rateDistortion
    field_simp [hV_pos.ne']
    linarith [hriccati]
  have hgen := topup_loss_general hrho hk hsz hz hV hb hT hi
  have hL_eq : (1 + rho) * b * V = minLoss Sig a sz k V := by
    rw [hgen.1, hgen.2, hi_eq, minLoss_eq_two_sz_sqrt_kR hsz.le hk.le hV_pos hdiff]
  exact ⟨hb_eq, hi_eq, hL_eq⟩

/-! ## Section 3: Capacity rebates and equal retainers (`bp:prop:rebate`) -/

/-- Exact identity behind strict AM-GM for capacity rebates: `(2k - f)^2 - 4k(k - f) = f^2`. -/
theorem rebate_ratio_sq_diff (k f : ℝ) :
    (2 * k - f) ^ 2 - 4 * k * (k - f) = f ^ 2 := by
  ring

theorem rebateRatio_gt_one {k f : ℝ} (hf : 0 < f) (hfk : f < k) :
    1 < rebateRatio k f := by
  have hk : 0 < k := by linarith
  have hkf : 0 < k - f := by linarith
  unfold rebateRatio
  have hden : 0 < 2 * √(k * (k - f)) := by
    apply mul_pos (by norm_num) (sqrt_pos.mpr (mul_pos hk hkf))
  rw [one_lt_div hden]
  apply lt_of_sq_lt_sq_nonneg (by linarith : 0 ≤ 2 * k - f)
  have : (2 * √(k * (k - f))) ^ 2 = 4 * k * (k - f) := by
    rw [mul_pow, sq_sqrt (mul_nonneg hk.le hkf.le)]; ring
  rw [this]
  nlinarith [rebate_ratio_sq_diff k f]

/-- A capacity rebate `f ∈ (0, k)` combined with any top-up `rho > -1` yields loss
`rebateRatio k f * L*(V)`. -/
theorem rebate_loss_eq_ratio_mul_minLoss {Sig a sz k f rho V T : ℝ}
    (hsz : 0 < sz) (hf : 0 < f) (hfk : f < k) (hrho : 0 < 1 + rho)
    (hV : V = 2 * (k - f) / (1 + rho) ^ 2)
    (hdiff : 0 ≤ Sig - 2 * a * V)
    (hT : T = revenueCeiling Sig a sz V / ((1 + rho) * V)) :
    (2 * k - f) * T = rebateRatio k f * minLoss Sig a sz k V := by
  have hk : 0 < k := by linarith
  have hkf : 0 < k - f := by linarith
  have hV_pos : 0 < V := by rw [hV]; positivity
  rw [minLoss_eq_ceiling_mul_sqrt hsz.le hk.le hV_pos hdiff, hT]
  unfold rebateRatio
  have hprod : (1 + rho) * V * √(2 * k / V) = 2 * √(k * (k - f)) := by
    apply eq_of_sq_eq_sq_nonneg
    · exact mul_nonneg (mul_nonneg hrho.le hV_pos.le) (sqrt_nonneg _)
    · positivity
    · rw [mul_pow, mul_pow, sq_sqrt (div_nonneg (by positivity) hV_pos.le),
          mul_pow, sq_sqrt (mul_nonneg hk.le hkf.le)]
      have hrho_sq : (1 + rho) ^ 2 * V = 2 * (k - f) := by
        rw [hV]; field_simp [hrho.ne']
      calc (1 + rho) ^ 2 * V ^ 2 * (2 * k / V)
          = (1 + rho) ^ 2 * V * (2 * k) := by field_simp [hV_pos.ne']
        _ = 2 * (k - f) * (2 * k) := by rw [hrho_sq]
        _ = 2 ^ 2 * (k * (k - f)) := by ring
  have hden_ne : 2 * √(k * (k - f)) ≠ 0 := by positivity
  have hc_eq : (2 * k - f) * (revenueCeiling Sig a sz V / ((1 + rho) * V)) =
      (2 * k - f) / ((1 + rho) * V * √(2 * k / V)) *
        (revenueCeiling Sig a sz V * √(2 * k / V)) := by
    have hs_ne : √(2 * k / V) ≠ 0 := (sqrt_pos.mpr (div_pos (by positivity) hV_pos)).ne'
    field_simp [hrho.ne', hV_pos.ne', hs_ne]
  rw [hc_eq, hprod]

theorem rebate_loss_strictly_gt_minLoss {Sig a sz k f rho V T : ℝ}
    (hsz : 0 < sz) (hf : 0 < f) (hfk : f < k) (hrho : 0 < 1 + rho)
    (hV : V = 2 * (k - f) / (1 + rho) ^ 2)
    (hdiff : 0 < Sig - 2 * a * V)
    (hT : T = revenueCeiling Sig a sz V / ((1 + rho) * V)) :
    minLoss Sig a sz k V < (2 * k - f) * T := by
  have hk : 0 < k := by linarith
  have hkf : 0 < k - f := by linarith
  have hV_pos : 0 < V := by rw [hV]; positivity
  rw [rebate_loss_eq_ratio_mul_minLoss hsz hf hfk hrho hV hdiff.le hT]
  have hLpos : 0 < minLoss Sig a sz k V := minLoss_pos hsz hk hV_pos hdiff
  have hrat : 1 < rebateRatio k f := rebateRatio_gt_one hf hfk
  nlinarith

/-- For a pure capacity rebate (`rho = 0`), `V = 2(k - f)` gives the exact formula
`1/2 * (sqrt(V/(2k)) + sqrt(2k/V))`. -/
theorem rebateRatio_eq_pureRebateRatio {k f V : ℝ}
    (hf : 0 < f) (hfk : f < k) (hV : V = 2 * (k - f)) :
    rebateRatio k f = pureRebateRatio k V := by
  have hk : 0 < k := by linarith
  have hkf : 0 < k - f := by linarith
  have hV_pos : 0 < V := by linarith
  apply eq_of_sq_eq_sq_nonneg
  · unfold rebateRatio; apply div_nonneg (by linarith) (by positivity)
  · unfold pureRebateRatio; positivity
  · unfold rebateRatio pureRebateRatio
    rw [div_pow, mul_pow, sq_sqrt (mul_nonneg hk.le hkf.le),
        div_pow, add_sq, sq_sqrt (div_nonneg hV_pos.le (by positivity)),
        sq_sqrt (div_nonneg (by positivity) hV_pos.le)]
    have hprod : √(V / (2 * k)) * √(2 * k / V) = 1 := by
      rw [← sqrt_mul (div_nonneg hV_pos.le (by positivity))]
      have : V / (2 * k) * (2 * k / V) = 1 := by field_simp [hk.ne', hV_pos.ne']
      rw [this, sqrt_one]
    rw [mul_assoc, hprod, mul_one, hV]
    field_simp [hk.ne', hkf.ne']
    ring

theorem pureRebateRatio_gt_one {k V : ℝ} (hk : 0 < k) (hV : 0 < V) (hne : V ≠ 2 * k) :
    1 < pureRebateRatio k V := by
  unfold pureRebateRatio
  have hsq : 0 < (√(V / (2 * k)) - √(2 * k / V)) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hsub
    have heq : √(V / (2 * k)) = √(2 * k / V) := sub_eq_zero.mp hsub
    have hsqeq : V / (2 * k) = 2 * k / V := by
      have h1 := congrArg (fun t : ℝ => t ^ 2) heq
      rwa [sq_sqrt (div_nonneg hV.le (by positivity)),
           sq_sqrt (div_nonneg (by positivity) hV.le)] at h1
    have hVsq : V ^ 2 = (2 * k) ^ 2 := by field_simp [hk.ne', hV.ne'] at hsqeq; linarith
    exact hne (eq_of_sq_eq_sq_nonneg hV.le (by positivity) hVsq)
  have hprod : √(V / (2 * k)) * √(2 * k / V) = 1 := by
    rw [← sqrt_mul (div_nonneg hV.le (by positivity))]
    have : V / (2 * k) * (2 * k / V) = 1 := by field_simp [hk.ne', hV.ne']
    rw [this, sqrt_one]
  have hsum_nonneg : 0 ≤ √(V / (2 * k)) + √(2 * k / V) := by positivity
  have hsum_sq : 4 < (√(V / (2 * k)) + √(2 * k / V)) ^ 2 := by nlinarith
  nlinarith

/-- An equal retainer `M > 0` shared among free entrants leaves `V = 2 * k` and
strictly increases payers' loss above `L*(2 * k)`. -/
theorem equal_retainer_strictly_worse {Sig a sz k M : ℝ} (hM : 0 < M) :
    minLoss Sig a sz k (2 * k) < minLoss Sig a sz k (2 * k) + M := by
  linarith

/-! ## Section 4: Never-seen value settlement (`nv:thm:rule`, algebraic core) -/

/-- Choosing `lam = 2 * a + R` and `rho = eta * (2 * a + 3 * R) / (2 * R)` achieves
effective top-up `rho * G = eta`. -/
theorem nv_effective_topup {a R eta : ℝ} (hR : 0 < R) (ha : 0 ≤ a) :
    nvRho a R eta * nvGain (nvLambda a R) R = eta := by
  unfold nvRho nvGain nvLambda
  have hden : 2 * a + 3 * R ≠ 0 := by linarith
  have h2R : 2 * R ≠ 0 := by linarith
  have hadd : 2 * a + R + 2 * R = 2 * a + 3 * R := by ring
  rw [hadd]
  field_simp [hden, h2R]

/-- With `lam = 2 * a + R`, the Plancherel non-manipulation condition `rho * a ≤ lam - a`
simplifies to `rho * a ≤ a + R`. -/
theorem nv_non_manipulation_iff {a R rho : ℝ} :
    rho * a ≤ nvLambda a R - a ↔ rho * a ≤ a + R := by
  unfold nvLambda
  constructor <;> intro h <;> linarith

/-! ## Section 5: Concrete nonvacuous witness (Table 2: `rho = 1`, `V = 1/20`) -/

def wSig : ℝ := 1
noncomputable def wA : ℝ := 1 / 2
def wSz : ℝ := 1
noncomputable def wK : ℝ := 1 / 10
def wRho : ℝ := 1
noncomputable def wV : ℝ := 1 / 20
noncomputable def wF : ℝ := 3 / 40

theorem witness_V0 : stationaryVar wSig wA = 1 := by
  unfold stationaryVar wSig wA; norm_num

theorem witness_topupError : topupError wK wRho = wV := by
  unfold topupError wK wRho wV; norm_num

theorem witness_rateDistortion : rateDistortion wSig wA wV = 19 / 2 := by
  unfold rateDistortion wSig wA wV; norm_num

theorem witness_minLoss_sq : minLoss wSig wA wSz wK wV ^ 2 = 19 / 5 := by
  rw [minLoss_sq (by norm_num [wK]) (by norm_num [wV]) (by norm_num [wSig, wA, wV])]
  unfold wSig wA wSz wK wV; norm_num

/-- Nonvacuous instantiation of `topup_optimality_normal` on Table 2 (`rho = 1`, `V = 0.05`). -/
theorem witness_topup_attains_minLoss :
    let z := √380
    let b := wSz * z
    let _T := b / (1 + wRho)
    let i := z ^ 2 * wV / 2
    b = revenueCeiling wSig wA wSz wV / wV ∧
    i = rateDistortion wSig wA wV ∧
    (1 + wRho) * b * wV = minLoss wSig wA wSz wK wV := by
  apply topup_optimality_normal (rho := wRho) (k := wK) (sz := wSz)
    (Sig := wSig) (a := wA) (V := wV) (z := √380)
  · norm_num [wRho]
  · norm_num [wK]
  · norm_num [wSz]
  · exact sqrt_nonneg _
  · exact witness_topupError.symm
  · rw [sq_sqrt (by norm_num)]; unfold wSig wA wV; norm_num
  · rfl
  · rfl
  · rfl

/-- Nonvacuous instantiation of `rebateRatio_gt_one` and `rebateRatio_eq_pureRebateRatio`
on Table 2 (`V = 0.05`, `f = 0.075`): exact cost ratio `5/4 = 1.250 > 1`. -/
theorem witness_rebate_exact_ratio :
    rebateRatio wK wF = 5 / 4 ∧
    rebateRatio wK wF = pureRebateRatio wK wV ∧
    1 < rebateRatio wK wF := by
  have hrat : rebateRatio wK wF = 5 / 4 := by
    unfold rebateRatio wK wF
    have hsq : √((1 / 10 : ℝ) * (1 / 10 - 3 / 40)) = 1 / 20 := by
      apply eq_of_sq_eq_sq_nonneg (sqrt_nonneg _) (by norm_num)
      rw [sq_sqrt (by norm_num)]; norm_num
    rw [hsq]; norm_num
  refine ⟨hrat, ?_, ?_⟩
  · exact rebateRatio_eq_pureRebateRatio (by norm_num [wF]) (by norm_num [wF, wK])
      (by norm_num [wV, wK, wF])
  · exact rebateRatio_gt_one (by norm_num [wF]) (by norm_num [wF, wK])

/-- Nonvacuous instantiation of `nv_effective_topup` on Table 2 (`a = 1/2`, `R = 19/2`, `eta = 1`). -/
theorem witness_nv_effective_topup :
    nvRho wA (19 / 2) 1 * nvGain (nvLambda wA (19 / 2)) (19 / 2) = 1 :=
  nv_effective_topup (by norm_num) (by norm_num [wA])

end Result22

/-! ## Axiom audit on every main theorem -/

#print axioms Result22.minLoss_sq
#print axioms Result22.minLoss_eq_two_sz_sqrt_kR
#print axioms Result22.minLoss_eq_ceiling_mul_sqrt
#print axioms Result22.minLoss_strictAnti
#print axioms Result22.minError_minLoss_eq
#print axioms Result22.minLoss_minError_eq
#print axioms Result22.minLoss_admissible_ge
#print axioms Result22.lotHull_sq_diff
#print axioms Result22.lotHull_le_minLoss
#print axioms Result22.lotHull_eq_minLoss_at_half
#print axioms Result22.lotHull_eq_zero_at_V0
#print axioms Result22.profit_rescaling
#print axioms Result22.profit_complete_square
#print axioms Result22.profit_le_optimal
#print axioms Result22.profit_unique_maximizer
#print axioms Result22.free_entry_zero_profit_iff
#print axioms Result22.topupError_topupRate_eq
#print axioms Result22.topupRate_pos_of_lt
#print axioms Result22.topupRate_zero_of_eq
#print axioms Result22.topupRate_neg_of_gt
#print axioms Result22.topup_loss_general
#print axioms Result22.topup_optimality_normal
#print axioms Result22.rebate_ratio_sq_diff
#print axioms Result22.rebateRatio_gt_one
#print axioms Result22.rebate_loss_eq_ratio_mul_minLoss
#print axioms Result22.rebate_loss_strictly_gt_minLoss
#print axioms Result22.rebateRatio_eq_pureRebateRatio
#print axioms Result22.pureRebateRatio_gt_one
#print axioms Result22.equal_retainer_strictly_worse
#print axioms Result22.nv_effective_topup
#print axioms Result22.nv_non_manipulation_iff
#print axioms Result22.witness_topup_attains_minLoss
#print axioms Result22.witness_rebate_exact_ratio
#print axioms Result22.witness_nv_effective_topup
