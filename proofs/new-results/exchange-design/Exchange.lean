/-
Rostek and Yoon, "Exchange Design and Efficiency", Econometrica 89(6), 2021, Theorem 2.
Nonexistence certificate for a three-asset market with uncontingent demand schedules.

WHAT IS ENCODED.  `I` traders with common risk aversion `α > 0`, three assets, one per exchange,
asset covariance `S`, endowments `q0 = common value (variance σcv ≥ 0) + private value
(variance σpv > 0)`, independent across assets, mean `m`; expected payoffs `δ`.  A symmetric linear
profile is `q_k(p_k) = a k - (b k) ⬝ᵥ q0 - c k * p_k` with `0 < c k` (strictly downward sloping in
every exchange).  `FOC` is the trader's first-order condition (paper, eq. (10)) in every exchange,
at every endowment `q0` and every price in the support of `p_k`, with
  * the price impact `lam = 1 / ((I-1) c k)` implied by market clearing,
  * the expected trades in the other exchanges computed from market clearing and the Gaussian
    projection formula (`EP`, `Eq`).  `R b k l` is the regression coefficient of `b l ⬝ᵥ Sᵢ` on
    `b k ⬝ᵥ Sᵢ`, where `Sᵢ` = sum of the others' endowments (conditionally on own endowment its
    covariance is a positive multiple of the identity).  If `b k = 0` it is `0/0 = 0`, the correct
    value, and the price `p_k` is then the single number `a k / c k`.
NOT ENCODED (proved on paper, not here): that a Bayesian Nash equilibrium in this linear class must
satisfy `FOC` (paper, Proposition 2 and Lemma S2), and the Gaussian projection formula itself.
Asymmetric equilibria, nonlinear equilibria and schedules with a zero slope are outside the claim.
-/
import Mathlib

namespace Exchange

open Matrix

variable (S : Matrix (Fin 3) (Fin 3) ℝ) (I α σcv σpv : ℝ) (δ m a c : Fin 3 → ℝ)
  (b : Matrix (Fin 3) (Fin 3) ℝ)

/-- Conditional mean, given own endowment `q0`, of the sum of the other traders' endowments. -/
noncomputable def mu (q0 : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun j => (I - 1) * (m j + σcv / (σcv + σpv) * (q0 j - m j))

/-- Inference coefficient: exchange `k` price used to predict exchange `l`. -/
noncomputable def R (k l : Fin 3) : ℝ := (b l ⬝ᵥ b k) / (b k ⬝ᵥ b k)

/-- Expected price in exchange `l` conditional on `p_k = p` and own endowment `q0`. -/
noncomputable def EP (k l : Fin 3) (p : ℝ) (q0 : Fin 3 → ℝ) : ℝ :=
  (a l - (b l ⬝ᵥ q0 + (b l ⬝ᵥ mu I σcv σpv m q0 +
      R b k l * (I * (a k - c k * p) - b k ⬝ᵥ q0 - b k ⬝ᵥ mu I σcv σpv m q0))) / I) / c l

/-- Expected trade in exchange `l` conditional on `p_k = p` and own endowment `q0`. -/
noncomputable def Eq (k l : Fin 3) (p : ℝ) (q0 : Fin 3 → ℝ) : ℝ :=
  if l = k then a k - b k ⬝ᵥ q0 - c k * p
  else a l - b l ⬝ᵥ q0 - c l * EP I σcv σpv m a c b k l p q0

/-- First-order conditions of a symmetric linear equilibrium. -/
def FOC : Prop :=
  ∀ (k : Fin 3) (q0 : Fin 3 → ℝ) (p : ℝ), (b k = 0 → a k - c k * p = 0) →
    δ k - α * ∑ l, S k l * (Eq I σcv σpv m a c b k l p q0 + q0 l)
      = p + 1 / ((I - 1) * c k) * (a k - b k ⬝ᵥ q0 - c k * p)

/-- The covariance matrix of the counterexample. -/
def Sig : Matrix (Fin 3) (Fin 3) ℝ := !![3, 2, 1; 2, 2, 2; 1, 2, 4]

theorem Sig_posDef : Sig.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun v hv => ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Sig]
  · have e : star v ⬝ᵥ (Sig *ᵥ v)
        = 3 * (v 0 + (2 * v 1 + v 2) / 3) ^ 2 + 2 / 3 * (v 1 + 2 * v 2) ^ 2 + (v 2) ^ 2 := by
      simp [Sig, dotProduct, mulVec, Fin.sum_univ_three]
      ring
    rw [e]
    by_contra h
    push Not at h
    have h2 : v 2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by
      nlinarith [sq_nonneg (v 0 + (2 * v 1 + v 2) / 3), sq_nonneg (v 1 + 2 * v 2),
        sq_nonneg (v 2)])
    have h1 : v 1 + 2 * v 2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by
      nlinarith [sq_nonneg (v 0 + (2 * v 1 + v 2) / 3), sq_nonneg (v 1 + 2 * v 2),
        sq_nonneg (v 2)])
    have h0 : v 0 + (2 * v 1 + v 2) / 3 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by
      nlinarith [sq_nonneg (v 0 + (2 * v 1 + v 2) / 3), sq_nonneg (v 1 + 2 * v 2),
        sq_nonneg (v 2)])
    apply hv
    have e1 : v 1 = 0 := by linarith
    have e0 : v 0 = 0 := by linarith
    funext i
    fin_cases i
    · exact e0
    · exact e1
    · exact h2

/-! ### Polynomial data -/

def A (x y z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![3*y*z + 11*y + 2*z + 2, 2*y*z + 6*y, y*z - 2*z;
     2*x*z + 6*x, 2*x*z + 4*x + 2*z + 2, 2*x*z + 4*z;
     x*y - 2*x, 2*x*y + 4*y, 4*x*y + 4*x + 11*y + 2]

def D (x y z : ℝ) : ℝ := x*y*z + 4*x*y + 2*x*z + 4*x + 3*y*z + 11*y + 2*z + 2

def h0 (x y z : ℝ) : ℝ := 40*x^3 + 906*x^2*z + 716*x^2 + 13*x*z^2 + 3102*x*z + 2717*x - 36*z^2 + 1445*z - 303
def h1 (x y z : ℝ) : ℝ := -56*x^2*y - 33*x^2 - 1982*x*y*z - 2574*x*y - 847*x*z - 1635*x - 37*y*z^2 - 5613*y*z - 10000*y - 17*z^2 - 892*z - 1236
def h2 (x y z : ℝ) : ℝ := 9*x^2*z - 41*x^2 + 533*x*z^2 + 918*x*z - 33*x + 17*z^3 + 778*z^2 + 1644*z + 748


theorem adj_identity (x y z : ℝ) :
    (Sig + diagonal ![x, y, z]) * A x y z = D x y z • Sig := by
  ext i j
  rw [Matrix.add_mul]
  simp only [Matrix.add_apply, diagonal_mul, Matrix.smul_apply, smul_eq_mul]
  simp only [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [Sig, A, D] <;> ring

theorem D_pos (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 < D x y z := by
  lift x to NNReal using hx
  lift y to NNReal using hy
  lift z to NNReal using hz
  unfold D
  positivity

def P (x y z : ℝ) (k l : Fin 3) : ℝ := A x y z k ⬝ᵥ A x y z l

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Positivstellensatz certificate: the three reduced equilibrium equations have no common
solution in the closed positive orthant when `1/3 + s ≥ 1/3`. -/
theorem no_root (x y z s : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hs : 0 ≤ s)
    (e0 : x * P x y z 0 0 - (1/3 + s) * ∑ l, Sig 0 l * P x y z l 0 = 0)
    (e1 : y * P x y z 1 1 - (1/3 + s) * ∑ l, Sig 1 l * P x y z l 1 = 0)
    (e2 : z * P x y z 2 2 - (1/3 + s) * ∑ l, Sig 2 l * P x y z l 2 = 0) : False := by
  have key : h0 x y z * (x * P x y z 0 0 - (1/3 + s) * ∑ l, Sig 0 l * P x y z l 0)
      + h1 x y z * (y * P x y z 1 1 - (1/3 + s) * ∑ l, Sig 1 l * P x y z l 1)
      + h2 x y z * (z * P x y z 2 2 - (1/3 + s) * ∑ l, Sig 2 l * P x y z l 2)
      = (77) * x^4 * y^2 * z^2 + (372) * x^4 * y^2 * z^1 * s^1 + (623) * x^4 * y^2 * z^1 + (4092) * x^4 * y^2 * s^1 + (4732) * x^4 * y^2 + (132) * x^4 * y^1 * z^2 * s^1 + (220) * x^4 * y^1 * z^2 + (1260) * x^4 * y^1 * z^1 * s^1 + (192) * x^4 * y^1 * z^1 + (4744) * x^4 * y^1 * s^1 + (4876/3) * x^4 * y^1 + (720) * x^4 * z^2 * s^1 + (740) * x^4 * z^2 + (1928) * x^4 * z^1 * s^1 + (428/3) * x^4 * z^1 + (4136) * x^4 * s^1 + (4616/3) * x^4 + (93) * x^3 * y^2 * z^3 + (323) * x^3 * y^2 * z^2 * s^1 + (1121/3) * x^3 * y^2 * z^2 + (19002) * x^3 * y^2 * z^1 * s^1 + (691) * x^3 * y^2 * z^1 + (68895) * x^3 * y^2 * s^1 + (633) * x^3 * y^2 + (10900) * x^3 * y^1 * z^3 * s^1 + (46924/3) * x^3 * y^1 * z^3 + (41980) * x^3 * y^1 * z^2 * s^1 + (128416/3) * x^3 * y^1 * z^2 + (108448) * x^3 * y^1 * z^1 * s^1 + (2056/3) * x^3 * y^1 * z^1 + (163792) * x^3 * y^1 * s^1 + (1660/3) * x^3 * y^1 + (16064) * x^3 * z^3 * s^1 + (69788/3) * x^3 * z^3 + (59476) * x^3 * z^2 * s^1 + (153916/3) * x^3 * z^2 + (131824) * x^3 * z^1 * s^1 + (155932/3) * x^3 * z^1 + (122156) * x^3 * s^1 + (130748/3) * x^3 + (95) * x^2 * y^2 * z^4 + (3118) * x^2 * y^2 * z^3 * s^1 + (3010/3) * x^2 * y^2 * z^3 + (20977) * x^2 * y^2 * z^2 * s^1 + (1717/3) * x^2 * y^2 * z^2 + (145369) * x^2 * y^2 * z^1 * s^1 + (2542/3) * x^2 * y^2 * z^1 + (406716) * x^2 * y^2 * s^1 + (733) * x^2 * y^2 + (100) * x^2 * y^1 * z^4 * s^1 + (1228/3) * x^2 * y^1 * z^4 + (68564) * x^2 * y^1 * z^3 * s^1 + (281708/3) * x^2 * y^1 * z^3 + (272216) * x^2 * y^1 * z^2 * s^1 + (951104/3) * x^2 * y^1 * z^2 + (643376) * x^2 * y^1 * z^1 * s^1 + (1109780/3) * x^2 * y^1 * z^1 + (711344) * x^2 * y^1 * s^1 + (798296/3) * x^2 * y^1 + (272) * x^2 * z^4 * s^1 + (1604/3) * x^2 * z^4 + (33952) * x^2 * z^3 * s^1 + (180976/3) * x^2 * z^3 + (89772) * x^2 * z^2 * s^1 + (124132) * x^2 * z^2 + (131388) * x^2 * z^1 * s^1 + (92208) * x^2 * z^1 + (88520) * x^2 * s^1 + (121124/3) * x^2 + (155) * x^1 * y^2 * z^4 * s^1 + (1283/3) * x^1 * y^2 * z^4 + (14771) * x^1 * y^2 * z^3 * s^1 + (1820/3) * x^1 * y^2 * z^3 + (79698) * x^1 * y^2 * z^2 * s^1 + (824) * x^1 * y^2 * z^2 + (259186) * x^1 * y^2 * z^1 * s^1 + (2800/3) * x^1 * y^2 * z^1 + (655518) * x^1 * y^2 * s^1 + (639) * x^1 * y^2 + (964) * x^1 * y^1 * z^4 * s^1 + (4180/3) * x^1 * y^1 * z^4 + (79304) * x^1 * y^1 * z^3 * s^1 + (304760/3) * x^1 * y^1 * z^3 + (164048) * x^1 * y^1 * z^2 * s^1 + (756428/3) * x^1 * y^1 * z^2 + (207632) * x^1 * y^1 * z^1 * s^1 + (395276/3) * x^1 * y^1 * z^1 + (222748) * x^1 * y^1 * s^1 + (103804/3) * x^1 * y^1 + (236) * x^1 * z^4 * s^1 + (188/3) * x^1 * z^4 + (11628) * x^1 * z^3 * s^1 + (29728) * x^1 * z^3 + (9296) * x^1 * z^2 * s^1 + (126200/3) * x^1 * z^2 + (9088) * x^1 * z^1 * s^1 + (54664/3) * x^1 * z^1 + (11400) * x^1 * s^1 + (2588) * x^1 + (1781) * y^2 * z^4 * s^1 + (6548/3) * y^2 * z^4 + (20048) * y^2 * z^3 * s^1 + (2138/3) * y^2 * z^3 + (61537) * y^2 * z^2 * s^1 + (2065/3) * y^2 * z^2 + (2232) * y^2 * z^1 * s^1 + (768) * y^2 * z^1 + (122129) * y^2 * s^1 + (2129/3) * y^2 + (1172) * y^1 * z^4 * s^1 + (2396/3) * y^1 * z^4 + (32544) * y^1 * z^3 * s^1 + (27104) * y^1 * z^3 + (31844) * y^1 * z^2 * s^1 + (153080/3) * y^1 * z^2 + (19320) * y^1 * z^1 * s^1 + (25896) * y^1 * z^1 + (33092) * y^1 * s^1 + (18260/3) * y^1 + (492) * z^4 * s^1 + (232) * z^4 + (1504) * z^3 * s^1 + (10840/3) * z^3 + (124) * z^2 * s^1 + (19852/3) * z^2 + (128) * z^1 * s^1 + (9104/3) * z^1 + (1556) * s^1 + (1556/3) := by
    simp only [P, h0, h1, h2, A, Sig, dotProduct, Fin.sum_univ_three, of_apply, cons_val',
      cons_val_zero, cons_val_one, cons_val_two, empty_val', cons_val_fin_one, head_cons,
      tail_cons, head_fin_const]
    ring
  rw [e0, e1, e2] at key
  simp only [mul_zero, add_zero] at key
  refine absurd key (ne_of_lt ?_)
  clear key e0 e1 e2
  lift x to NNReal using hx
  lift y to NNReal using hy
  lift z to NNReal using hz
  lift s to NNReal using hs
  positivity

/-! ### Main theorem -/

/-- **No symmetric linear equilibrium with strictly downward-sloping demand in every exchange**,
for every number of traders from 3 to 8, every `α > 0`, every common-value variance `σcv ≥ 0`,
every private-value variance `σpv > 0`, and every `δ`, `m`. -/
theorem no_equilibrium (I : ℕ) (hI3 : 3 ≤ I) (hI8 : I ≤ 8) (hα : 0 < α)
    (hcv : 0 ≤ σcv) (hpv : 0 < σpv) :
    ¬ ∃ (a c : Fin 3 → ℝ) (b : Matrix (Fin 3) (Fin 3) ℝ),
      (∀ k, 0 < c k) ∧ FOC Sig (I : ℝ) α σcv σpv δ m a c b := by
  rintro ⟨a, c, b, hc, hF⟩
  have hn3 : (3 : ℝ) ≤ (I : ℝ) := by exact_mod_cast hI3
  have hn8 : (I : ℝ) ≤ 8 := by exact_mod_cast hI8
  set n : ℝ := (I : ℝ) with hn
  set ρ : ℝ := σcv / (σcv + σpv) with hρ
  have hρ0 : 0 ≤ ρ := div_nonneg hcv (by linarith)
  have hρ1 : ρ < 1 := (div_lt_one (by linarith)).2 (by linarith)
  set g : ℝ := (n - 1) * (1 - ρ) / n with hg
  set h : ℝ := (1 + (n - 1) * ρ) / n with hh
  have hgpos : 0 < g := div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have hgh : g + h = 1 := by
    rw [hg, hh]; field_simp; ring
  have hh0 : 0 ≤ h := div_nonneg (by nlinarith) (by linarith)
  set lam : Fin 3 → ℝ := fun k => 1 / ((n - 1) * c k) with hlam
  have hlampos : ∀ k, 0 < lam k := fun k =>
    one_div_pos.2 (mul_pos (by linarith) (hc k))
  have hn0 : n ≠ 0 := by positivity
  -- coefficients on own endowment
  have endow : ∀ k j, α * ∑ l, Sig k l *
        ((if l = j then 1 else 0) - (if l = k then b k j else g * b l j + h * R b k l * b k j))
      = lam k * b k j := by
    intro k j
    have hp : a k - c k * (a k / c k) = 0 := by
      have := (hc k).ne'
      field_simp; ring
    have h1 := hF k (Pi.single j 1) (a k / c k) (fun _ => hp)
    have h2 := hF k 0 (a k / c k) (fun _ => hp)
    have hmu : ∀ v : Fin 3 → ℝ, v ⬝ᵥ mu n σcv σpv m (Pi.single j 1)
        = v ⬝ᵥ mu n σcv σpv m 0 + (n - 1) * ρ * v j := by
      intro v
      have : mu n σcv σpv m (Pi.single j 1)
          = mu n σcv σpv m 0 + Pi.single j ((n - 1) * ρ) := by
        funext i
        by_cases hij : i = j
        · subst hij; simp [mu, ← hρ]; ring
        · simp [mu, hij]
      rw [this, dotProduct_add, dotProduct_single]; ring
    have hEq : ∀ l, Eq n σcv σpv m a c b k l (a k / c k) (Pi.single j 1)
        = Eq n σcv σpv m a c b k l (a k / c k) 0
          - (if l = k then b k j else g * b l j + h * R b k l * b k j) := by
      intro l
      unfold Eq
      split_ifs with hlk
      · simp only [dotProduct_single, dotProduct_zero, mul_one]; ring
      · have := (hc l).ne'
        simp only [EP, hmu, dotProduct_single, dotProduct_zero, mul_one, hg, hh]
        field_simp
        ring
    have hsum : ∑ l, Sig k l *
          (Eq n σcv σpv m a c b k l (a k / c k) (Pi.single j 1) + (Pi.single j 1 : Fin 3 → ℝ) l)
        = ∑ l, Sig k l * (Eq n σcv σpv m a c b k l (a k / c k) 0 + (0 : Fin 3 → ℝ) l)
          + ∑ l, Sig k l * ((if l = j then 1 else 0)
              - (if l = k then b k j else g * b l j + h * R b k l * b k j)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hEq l, Pi.single_apply, Pi.zero_apply]; ring
    rw [hsum, dotProduct_single, mul_one] at h1
    rw [dotProduct_zero] at h2
    simp only [hlam]
    linear_combination h2 - h1
  -- every row of `b` is non-zero
  set e : Fin 3 → ℝ := fun k => if b k = 0 then 0 else
    (h * ∑ l, Sig k l * R b k l) + lam k / α with he
  have hsys : (g • Sig + diagonal e) * b = Sig := by
    ext k j
    have E := endow k j
    have lhs : ((g • Sig + diagonal e) * b) k j = g * (∑ l, Sig k l * b l j) + e k * b k j := by
      rw [Matrix.add_mul, Matrix.smul_mul]
      simp only [Matrix.add_apply, diagonal_mul, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
      simp [diagonal_apply]
    rw [lhs]
    have E' : ∑ l, Sig k l *
        ((if l = j then 1 else 0) - (if l = k then b k j else g * b l j + h * R b k l * b k j))
        = lam k / α * b k j := by
      rw [div_mul_eq_mul_div, eq_div_iff hα.ne', mul_comm]; exact E
    have hg' : g = 1 - h := by linarith
    have hδ : ∑ l, Sig k l * (if l = j then 1 else 0) = Sig k j := by simp
    by_cases hk : b k = 0
    · have hR : ∀ l, R b k l = 0 := fun l => by simp [R, hk]
      have hterm : ∀ l, (if l = k then b k j else g * b l j + h * R b k l * b k j)
          = g * b l j := by
        intro l
        split_ifs with hl
        · subst hl; simp [hk]
        · rw [hR]; ring
      have hsum : ∑ l, Sig k l *
          ((if l = j then 1 else 0) - (if l = k then b k j else g * b l j + h * R b k l * b k j))
          = Sig k j - g * ∑ l, Sig k l * b l j := by
        rw [← hδ, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [hterm]; ring
      have hkj : b k j = 0 := by rw [hk]; rfl
      rw [hsum, hkj, mul_zero] at E'
      simp only [e, hk, ite_true, zero_mul, add_zero]
      linear_combination -E'
    · have hR : R b k k = 1 := by
        have : b k ⬝ᵥ b k ≠ 0 := fun h0 => hk (dotProduct_self_eq_zero.1 h0)
        exact div_self this
      have hterm : ∀ l, (if l = k then b k j else g * b l j + h * R b k l * b k j)
          = g * b l j + h * R b k l * b k j := by
        intro l
        split_ifs with hl
        · subst hl; rw [hR, hg']; ring
        · rfl
      have hsum : ∑ l, Sig k l *
          ((if l = j then 1 else 0) - (if l = k then b k j else g * b l j + h * R b k l * b k j))
          = Sig k j - g * (∑ l, Sig k l * b l j) - h * (∑ l, Sig k l * R b k l) * b k j := by
        rw [← hδ, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [hterm]; ring
      rw [hsum] at E'
      simp only [e, hk, ite_false]
      linear_combination -E'

  have hSdet : Sig.det = 2 := by simp [Sig, det_fin_three]; norm_num
  have hbdet : b.det ≠ 0 := by
    intro h0
    have := congrArg det hsys
    rw [det_mul, h0, mul_zero, hSdet] at this
    norm_num at this
  have hbrow : ∀ k, b k ≠ 0 := fun k hk =>
    hbdet (det_eq_zero_of_row_eq_zero k fun j => by rw [hk]; rfl)
  -- coefficient on the price
  have slope : ∀ k, α * ∑ l, Sig k l * R b k l = (n - 2) * lam k := by
    intro k
    have h1 := hF k 0 1 (fun h0 => absurd h0 (hbrow k))
    have h2 := hF k 0 0 (fun h0 => absurd h0 (hbrow k))
    have hR : R b k k = 1 := by
      have : b k ⬝ᵥ b k ≠ 0 := fun h0 => hbrow k (dotProduct_self_eq_zero.1 h0)
      exact div_self this
    have hEq : ∀ l, Eq n σcv σpv m a c b k l 1 0
        = Eq n σcv σpv m a c b k l 0 0 - c k * R b k l := by
      intro l
      unfold Eq
      split_ifs with hlk
      · subst hlk; rw [hR]; ring
      · have := (hc l).ne'
        simp only [EP]
        field_simp
        ring
    have hsum : ∑ l, Sig k l * (Eq n σcv σpv m a c b k l 1 0 + (0 : Fin 3 → ℝ) l)
        = ∑ l, Sig k l * (Eq n σcv σpv m a c b k l 0 0 + (0 : Fin 3 → ℝ) l)
          - c k * ∑ l, Sig k l * R b k l := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hEq l]; ring
    rw [hsum] at h1
    have hck := (hc k).ne'
    have hn1 : n - 1 ≠ 0 := by intro h0; linarith
    have key : α * (c k * ∑ l, Sig k l * R b k l) = 1 - lam k * c k := by
      simp only [dotProduct_zero, sub_zero, mul_one, mul_zero] at h1 h2
      simp only [hlam]
      linear_combination h1 - h2
    have hlc : lam k * ((n - 1) * c k) = 1 := by
      simp only [hlam]; field_simp
    apply mul_left_cancel₀ hck
    linear_combination key - hlc
  -- reduction to the polynomial system
  set κ : ℝ := (1 + (n - 2) * h) / g with hκ
  have hκ2 : 2 ≤ κ := by
    rw [hκ, le_div_iff₀ hgpos]
    have : 0 ≤ (1 + (n - 2) * h) - 2 * g := by
      have e1 : (1 + (n - 2) * h) - 2 * g = (n * (n - 1) * ρ + 2 * (n - 1) * ρ - 2 * (n - 1) * ρ) / n
          := by
        rw [hg, hh]; field_simp; ring
      rw [e1]
      apply div_nonneg _ (by linarith)
      have : 0 ≤ n * (n - 1) * ρ := mul_nonneg (mul_nonneg (by linarith) (by linarith)) hρ0
      linarith
    linarith
  set d : Fin 3 → ℝ := fun k => κ * lam k / α with hd
  have hd0 : ∀ k, 0 ≤ d k := fun k =>
    div_nonneg (mul_nonneg (by linarith) (hlampos k).le) hα.le
  have hed : ∀ k, e k = g * d k := by
    intro k
    have hr : ∑ l, Sig k l * R b k l = (n - 2) * lam k / α := by
      rw [eq_div_iff hα.ne', mul_comm]; exact slope k
    simp only [e, hbrow k, ite_false, hr, hd, hκ]
    field_simp
    ring
  set x := d 0 with hx
  set y := d 1 with hy
  set z := d 2 with hz
  have hdiag : diagonal e = g • diagonal ![x, y, z] := by
    rw [← diagonal_smul]
    congr 1
    funext k
    fin_cases k <;> simp [hed, hx, hy, hz]
  set T := Sig + diagonal ![x, y, z] with hT
  have hTb : T * (g • b) = Sig := by
    rw [Matrix.mul_smul, ← Matrix.smul_mul, hT, smul_add, ← hdiag]; exact hsys
  have hDpos : 0 < D x y z := D_pos x y z (hd0 0) (hd0 1) (hd0 2)
  have hTdet : T.det ≠ 0 := by
    intro h0
    have := congrArg det hTb
    rw [det_mul, h0, zero_mul, hSdet] at this
    norm_num at this
  have hA : A x y z = (D x y z * g) • b := by
    have h1 : T * A x y z = T * (D x y z • (g • b)) := by
      rw [hT, adj_identity, ← hT, Matrix.mul_smul, hTb]
    have h2 := congrArg (fun M => T⁻¹ * M) h1
    simp only [← Matrix.mul_assoc, nonsing_inv_mul T (isUnit_iff_ne_zero.2 hTdet),
      Matrix.one_mul] at h2
    rw [h2, smul_smul]
  set w := D x y z * g with hw
  have hw0 : w ≠ 0 := (mul_pos hDpos hgpos).ne'
  have hP : ∀ k l, P x y z k l = w ^ 2 * (b k ⬝ᵥ b l) := by
    intro k l
    have hr : ∀ i, A x y z i = w • b i := fun i => by rw [hA]; rfl
    rw [P, hr, hr, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
  set τ : ℝ := κ / (n - 2) with hτ
  have hτ3 : 1/3 ≤ τ := by
    rw [hτ, le_div_iff₀ (by linarith)]; linarith
  have eqs : ∀ k, d k * P x y z k k - τ * ∑ l, Sig k l * P x y z l k = 0 := by
    intro k
    have hbk : b k ⬝ᵥ b k ≠ 0 := fun h0 => hbrow k (dotProduct_self_eq_zero.1 h0)
    have hsum : ∑ l, Sig k l * P x y z l k
        = w ^ 2 * ((∑ l, Sig k l * R b k l) * (b k ⬝ᵥ b k)) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hP, R]; field_simp
    have hr : ∑ l, Sig k l * R b k l = (n - 2) * lam k / α := by
      rw [eq_div_iff hα.ne', mul_comm]; exact slope k
    have hn2 : n - 2 ≠ 0 := by intro h0; linarith
    have hkey : τ * ∑ l, Sig k l * R b k l = d k := by
      rw [hr, hτ, hd]; field_simp
    rw [hsum, hP]
    linear_combination (-(w ^ 2) * (b k ⬝ᵥ b k)) * hkey
  have hs : τ = 1/3 + (τ - 1/3) := by ring
  apply no_root x y z (τ - 1/3) (hd0 0) (hd0 1) (hd0 2) (by linarith)
  · rw [← hs]; exact eqs 0
  · rw [← hs]; exact eqs 1
  · rw [← hs]; exact eqs 2

/-! ### Sanity check: the encoded conditions are satisfiable for independent assets -/

theorem equilibrium_identity (I : ℕ) (hI3 : 3 ≤ I) (hα : 0 < α) :
    ∃ (a c : Fin 3 → ℝ) (b : Matrix (Fin 3) (Fin 3) ℝ),
      (∀ k, 0 < c k) ∧ FOC 1 (I : ℝ) α σcv σpv δ m a c b := by
  have hn3 : (3 : ℝ) ≤ (I : ℝ) := by exact_mod_cast hI3
  set n : ℝ := (I : ℝ)
  have h1 : n - 1 ≠ 0 := by intro h; linarith
  have h2 : n - 2 ≠ 0 := by intro h; linarith
  have hα0 := hα.ne'
  have hpos : 0 < (n - 2) / ((n - 1) * α) := div_pos (by linarith) (mul_pos (by linarith) hα)
  refine ⟨fun k => δ k * ((n - 2) / ((n - 1) * α)), fun _ => (n - 2) / ((n - 1) * α),
    ((n - 2) / (n - 1)) • 1, fun _ => hpos, ?_⟩
  intro k q0 p _
  have hrow : (((n - 2) / (n - 1)) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) k
      = Pi.single k ((n - 2) / (n - 1)) := by
    funext j
    show (n - 2) / (n - 1) * (1 : Matrix (Fin 3) (Fin 3) ℝ) k j = _
    by_cases h : j = k
    · subst h; rw [one_apply_eq, Pi.single_eq_same, mul_one]
    · rw [one_apply_ne (Ne.symm h), Pi.single_eq_of_ne h, mul_zero]
  have hsum : ∀ f : Fin 3 → ℝ, ∑ l, (1 : Matrix (Fin 3) (Fin 3) ℝ) k l * f l = f k := by
    intro f; exact congrFun (one_mulVec f) k
  rw [hsum]
  have hE : Eq n σcv σpv m (fun k => δ k * ((n - 2) / ((n - 1) * α)))
      (fun _ => (n - 2) / ((n - 1) * α)) (((n - 2) / (n - 1)) • 1) k k p q0
      = δ k * ((n - 2) / ((n - 1) * α)) - (n - 2) / (n - 1) * q0 k
        - (n - 2) / ((n - 1) * α) * p := by
    unfold Eq
    rw [if_pos rfl, hrow, single_dotProduct]
  rw [hE, hrow, single_dotProduct]
  field_simp
  ring

end Exchange

#print axioms Exchange.no_equilibrium
#print axioms Exchange.Sig_posDef
#print axioms Exchange.equilibrium_identity
