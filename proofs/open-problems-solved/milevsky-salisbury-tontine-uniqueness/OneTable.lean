/-
Natural equitable tontines (Milevsky and Salisbury, arXiv 1610.09384, Conjecture 7),
two cohorts, second price normalised to 1.
* `two_prices_one_table`: ONE life table (a mixture of Gompertz laws), two ages 65 and 85,
  two different equitable price vectors.
* `unique_one_one`: with one person in each cohort there is at most one, for any survival curves.
-/
import Mathlib

open MeasureTheory Filter Set Finset
open scoped Topology ContDiff

noncomputable section

namespace Tontine

/-! ### The model -/

def bin (n k : ℕ) (p : ℝ) : ℝ := (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)

/-- Expectation of `π₁ / Σ πⱼwⱼNⱼ` given that a fixed member of cohort 1 is alive. -/
def E1 (n₁ n₂ : ℕ) (w₁ w₂ π₁ π₂ a b : ℝ) : ℝ :=
  ∑ k ∈ range n₁, ∑ l ∈ range (n₂ + 1),
    bin (n₁ - 1) k a * bin n₂ l b * (π₁ / (π₁ * w₁ * (1 + k) + π₂ * w₂ * l))

def E2 (n₁ n₂ : ℕ) (w₁ w₂ π₁ π₂ a b : ℝ) : ℝ :=
  ∑ k ∈ range (n₁ + 1), ∑ l ∈ range n₂,
    bin n₁ k a * bin (n₂ - 1) l b * (π₂ / (π₁ * w₁ * k + π₂ * w₂ * (1 + l)))

/-- Expected number of surviving shares. -/
def mean (n₁ n₂ : ℕ) (w₁ w₂ π₁ π₂ a b : ℝ) : ℝ := π₁ * w₁ * n₁ * a + π₂ * w₂ * n₂ * b

/-- Natural payout: proportional to `mean`, with present value 1. -/
def d (r : ℝ) (n₁ n₂ : ℕ) (w₁ w₂ π₁ π₂ : ℝ) (p₁ p₂ : ℝ → ℝ) (t : ℝ) : ℝ :=
  mean n₁ n₂ w₁ w₂ π₁ π₂ (p₁ t) (p₂ t) /
    ∫ s in Ioi 0, Real.exp (-r * s) * mean n₁ n₂ w₁ w₂ π₁ π₂ (p₁ s) (p₂ s)

/-- Present value per invested unit for cohort 1. -/
def F1 (r : ℝ) (n₁ n₂ : ℕ) (w₁ w₂ π₁ π₂ : ℝ) (p₁ p₂ : ℝ → ℝ) : ℝ :=
  ∫ t in Ioi 0, Real.exp (-r * t) * p₁ t * ((n₁ * w₁ + n₂ * w₂) * d r n₁ n₂ w₁ w₂ π₁ π₂ p₁ p₂ t)
    * E1 n₁ n₂ w₁ w₂ π₁ π₂ (p₁ t) (p₂ t)

def F2 (r : ℝ) (n₁ n₂ : ℕ) (w₁ w₂ π₁ π₂ : ℝ) (p₁ p₂ : ℝ → ℝ) : ℝ :=
  ∫ t in Ioi 0, Real.exp (-r * t) * p₂ t * ((n₁ * w₁ + n₂ * w₂) * d r n₁ n₂ w₁ w₂ π₁ π₂ p₁ p₂ t)
    * E2 n₁ n₂ w₁ w₂ π₁ π₂ (p₁ t) (p₂ t)

/-- `F1` and `F2` without the common factor. -/
def J1 (r : ℝ) (n₁ n₂ : ℕ) (w₁ w₂ π₁ π₂ : ℝ) (p₁ p₂ : ℝ → ℝ) : ℝ :=
  ∫ t in Ioi 0, Real.exp (-r * t) * (p₁ t * mean n₁ n₂ w₁ w₂ π₁ π₂ (p₁ t) (p₂ t)
    * E1 n₁ n₂ w₁ w₂ π₁ π₂ (p₁ t) (p₂ t))

def J2 (r : ℝ) (n₁ n₂ : ℕ) (w₁ w₂ π₁ π₂ : ℝ) (p₁ p₂ : ℝ → ℝ) : ℝ :=
  ∫ t in Ioi 0, Real.exp (-r * t) * (p₂ t * mean n₁ n₂ w₁ w₂ π₁ π₂ (p₁ t) (p₂ t)
    * E2 n₁ n₂ w₁ w₂ π₁ π₂ (p₁ t) (p₂ t))

lemma F1_eq (r : ℝ) (n₁ n₂ : ℕ) (w₁ w₂ π₁ π₂ : ℝ) (p₁ p₂ : ℝ → ℝ) :
    F1 r n₁ n₂ w₁ w₂ π₁ π₂ p₁ p₂ = ((n₁ * w₁ + n₂ * w₂) /
      ∫ s in Ioi 0, Real.exp (-r * s) * mean n₁ n₂ w₁ w₂ π₁ π₂ (p₁ s) (p₂ s))
      * J1 r n₁ n₂ w₁ w₂ π₁ π₂ p₁ p₂ := by
  rw [F1, J1, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [d]; ring

lemma F2_eq (r : ℝ) (n₁ n₂ : ℕ) (w₁ w₂ π₁ π₂ : ℝ) (p₁ p₂ : ℝ → ℝ) :
    F2 r n₁ n₂ w₁ w₂ π₁ π₂ p₁ p₂ = ((n₁ * w₁ + n₂ * w₂) /
      ∫ s in Ioi 0, Real.exp (-r * s) * mean n₁ n₂ w₁ w₂ π₁ π₂ (p₁ s) (p₂ s))
      * J2 r n₁ n₂ w₁ w₂ π₁ π₂ p₁ p₂ := by
  rw [F2, J2, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [d]; ring

/-! ### The counterexample -/

/-- Gompertz survival function with modal age `T` and dispersion `1/n`. -/
def g (n T t : ℝ) : ℝ := Real.exp (-(Real.exp (n * (t - T)) - Real.exp (n * (0 - T))))

def T₂ : ℝ := -25 * Real.log (51 * Real.exp (-1/100) - 50)

lemma g_contDiff (n T : ℝ) : ContDiff ℝ ∞ (g n T) := by
  unfold g; fun_prop

lemma g_anti {n : ℝ} (hn : 0 < n) (T : ℝ) : StrictAnti (g n T) := by
  intro a b h
  unfold g
  apply Real.exp_lt_exp.2
  have : Real.exp (n * (a - T)) < Real.exp (n * (b - T)) :=
    Real.exp_lt_exp.2 (by nlinarith)
  linarith

lemma g_zero (n T : ℝ) : g n T 0 = 1 := by simp [g]

lemma g_nonneg (n T t : ℝ) : 0 ≤ g n T t := (Real.exp_pos _).le

lemma g_le_one {n t : ℝ} (hn : 0 ≤ n) (T : ℝ) (ht : 0 ≤ t) : g n T t ≤ 1 := by
  unfold g
  rw [Real.exp_le_one_iff]
  have : Real.exp (n * (0 - T)) ≤ Real.exp (n * (t - T)) :=
    Real.exp_le_exp.2 (by nlinarith)
  linarith

lemma g_atTop {n : ℝ} (hn : 0 < n) (T : ℝ) : Tendsto (g n T) atTop (𝓝 0) := by
  have h : Tendsto (fun t => n * (t - T)) atTop atTop :=
    (tendsto_atTop_add_const_right _ (-T) tendsto_id).const_mul_atTop hn
  have h2 := tendsto_atTop_add_const_right _ (-Real.exp (n * (0 - T)))
    (Real.tendsto_exp_atTop.comp h)
  exact Real.tendsto_exp_neg_atTop_nhds_zero.comp h2

lemma nat_succ_atTop : Tendsto (fun N : ℕ => (N:ℝ) + 1) atTop atTop :=
  tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop

lemma exp_nat (c : ℝ) (hc : c < 0) :
    Tendsto (fun N : ℕ => Real.exp (((N:ℝ)+1) * c)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (nat_succ_atTop.atTop_mul_const_of_neg hc)

lemma g_lim_before {T t : ℝ} (ht : 0 < t) (h : t < T) :
    Tendsto (fun N : ℕ => g (N+1) T t) atTop (𝓝 1) := by
  have h1 := exp_nat (t - T) (by linarith)
  have h2 := exp_nat (0 - T) (by linarith)
  have := (h1.sub h2).neg.rexp
  simpa [g] using this

lemma g_lim_after {T t : ℝ} (hT : 0 ≤ T) (ht : 0 < t) (h : T < t) :
    Tendsto (fun N : ℕ => g (N+1) T t) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ => Real.exp (((N:ℝ)+1) * (t - T))) atTop atTop :=
    Real.tendsto_exp_atTop.comp (nat_succ_atTop.atTop_mul_const (by linarith))
  have h2 : ∀ N : ℕ, -Real.exp (((N:ℝ)+1) * (0 - T)) ≥ -1 := by
    intro N
    have : Real.exp (((N:ℝ)+1) * (0 - T)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : (0:ℝ) ≤ (N:ℝ)+1 := by positivity
      nlinarith
    linarith
  have h3 : Tendsto (fun N : ℕ => Real.exp (((N:ℝ)+1) * (t - T))
      - Real.exp (((N:ℝ)+1) * (0 - T))) atTop atTop := by
    refine tendsto_atTop_mono (fun N => ?_) (tendsto_atTop_add_const_right _ (-1) h1)
    have := h2 N
    linarith
  exact Real.tendsto_exp_neg_atTop_nhds_zero.comp h3

lemma log_arg : 0 < 51 * Real.exp (-1/100) - 50 := by
  have := Real.add_one_le_exp (-1/100 : ℝ)
  linarith

lemma exp_T₂ : Real.exp (-(1/25) * T₂) = 51 * Real.exp (-1/100) - 50 := by
  have : -(1/25) * T₂ = Real.log (51 * Real.exp (-1/100) - 50) := by unfold T₂; ring
  rw [this, Real.exp_log log_arg]

lemma T₂_gt : 1/4 < T₂ := by
  have h : Real.exp (-(1/25) * T₂) < Real.exp (-1/100) := by
    rw [exp_T₂]
    have : Real.exp (-1/100) < 1 := by rw [Real.exp_lt_one_iff]; norm_num
    linarith
  have := Real.exp_lt_exp.1 h
  linarith

/-- A survival function: smooth, strictly decreasing, from 1 to 0. -/
def Survival (p : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ p ∧ StrictAnti p ∧ p 0 = 1 ∧ Tendsto p atTop (𝓝 0)

/-! #### One life table -/

def eps (N : ℕ) : ℝ := 1 / ((N:ℝ) + 1000)

def K : ℝ := 99/100 * Real.exp 1 + 9/1000 + 1/1000

/-- The part of the table that matters for the older cohort. -/
def R (N : ℕ) (x : ℝ) : ℝ :=
  99/100 * Real.exp 1 * g (N+1) 85 x + 9/1000 * g (N+1) (85+1/4) x + 1/1000 * g (N+1) (85+T₂) x

/-- One life table: a mixture of five Gompertz laws, as a function of age. -/
def S (N : ℕ) (x : ℝ) : ℝ :=
  98/100 * g (N+1) (65+1/4) x + (2/100 - eps N * K) * g (N+1) (65+T₂) x + eps N * R N x

/-- Survival curves of the cohorts of ages 65 and 85. -/
def P1 (N : ℕ) (t : ℝ) : ℝ := S N (65+t) / S N 65
def P2 (N : ℕ) (t : ℝ) : ℝ := S N (85+t) / S N 85

lemma eps_pos (N : ℕ) : 0 < eps N := by unfold eps; positivity

lemma K_pos : 0 < K := by unfold K; positivity

lemma w2_pos (N : ℕ) : 0 < 2/100 - eps N * K := by
  have h1 : eps N ≤ 1/1000 := by
    unfold eps
    exact one_div_le_one_div_of_le (by norm_num) (by simp)
  have h2 : K ≤ 3 := by
    unfold K
    have := Real.exp_one_lt_d9
    linarith
  have := mul_le_mul h1 h2 K_pos.le (by norm_num : (0:ℝ) ≤ 1/1000)
  linarith

lemma S_contDiff (N : ℕ) : ContDiff ℝ ∞ (S N) := by
  have c := fun T => g_contDiff ((N:ℝ)+1) T
  unfold S R
  exact ((contDiff_const.mul (c _)).add (contDiff_const.mul (c _))).add
    (contDiff_const.mul (((contDiff_const.mul (c _)).add (contDiff_const.mul (c _))).add
      (contDiff_const.mul (c _))))

lemma S_anti (N : ℕ) : StrictAnti (S N) := by
  intro a b h
  have hn : (0:ℝ) < (N:ℝ)+1 := by positivity
  have m := fun T => g_anti hn T h
  have w := w2_pos N
  have e := eps_pos N
  have h1 := m (65+1/4)
  have h2 := mul_lt_mul_of_pos_left (m (65+T₂)) w
  have h3 : R N b ≤ R N a := by
    unfold R
    have x := (m 85).le
    have y := (m (85+1/4)).le
    have z := (m (85+T₂)).le
    gcongr
  have h4 := mul_le_mul_of_nonneg_left h3 e.le
  unfold S; linarith

lemma R_nonneg (N : ℕ) (x : ℝ) : 0 ≤ R N x := by
  unfold R
  have a := g_nonneg ((N:ℝ)+1) 85 x
  have b := g_nonneg ((N:ℝ)+1) (85+1/4) x
  have c := g_nonneg ((N:ℝ)+1) (85+T₂) x
  positivity

lemma S_pos (N : ℕ) (x : ℝ) : 0 < S N x := by
  have a : 0 < g ((N:ℝ)+1) (65+1/4) x := Real.exp_pos _
  have b := g_nonneg ((N:ℝ)+1) (65+T₂) x
  have w := w2_pos N
  have e := eps_pos N
  have r := R_nonneg N x
  unfold S; positivity

lemma S_survival (N : ℕ) : Survival (S N) := by
  have hn : (0:ℝ) < (N:ℝ)+1 := by positivity
  refine ⟨S_contDiff N, S_anti N, ?_, ?_⟩
  · simp only [S, R, g_zero, K]; ring
  · have l := fun T => g_atTop hn T
    have r : Tendsto (R N) atTop (𝓝 0) := by
      have := (((l 85).const_mul (99/100 * Real.exp 1)).add ((l (85+1/4)).const_mul (9/1000))).add
        ((l (85+T₂)).const_mul (1/1000))
      rw [mul_zero, mul_zero, mul_zero, add_zero, add_zero] at this; exact this
    have := (((l (65+1/4)).const_mul (98/100)).add
      ((l (65+T₂)).const_mul (2/100 - eps N * K))).add (r.const_mul (eps N))
    rw [mul_zero, mul_zero, mul_zero, add_zero, add_zero] at this; exact this

lemma ratio_mem (N : ℕ) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) : S N (x+t) / S N x ∈ Icc (0:ℝ) 1 :=
  ⟨div_nonneg (S_pos N _).le (S_pos N _).le,
    (div_le_one (S_pos N _)).2 ((S_anti N).antitone (by linarith))⟩

lemma P1_mem (N : ℕ) {t : ℝ} (ht : 0 ≤ t) : P1 N t ∈ Icc (0:ℝ) 1 := ratio_mem N 65 ht
lemma P2_mem (N : ℕ) {t : ℝ} (ht : 0 ≤ t) : P2 N t ∈ Icc (0:ℝ) 1 := ratio_mem N 85 ht

lemma P_cont (N : ℕ) : Continuous (P1 N) ∧ Continuous (P2 N) := by
  have h := (S_contDiff N).continuous
  exact ⟨(h.comp (continuous_const.add continuous_id)).div_const _,
    (h.comp (continuous_const.add continuous_id)).div_const _⟩

/-! #### Bounds on the expectations -/

lemma bin_nonneg (n k : ℕ) {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) : 0 ≤ bin n k p := by
  have h1 := hp.1
  have h2 : 0 ≤ 1 - p := by linarith [hp.2]
  unfold bin; positivity

lemma bin_le (n k : ℕ) {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) : bin n k p ≤ (n.choose k : ℝ) := by
  have h1 := hp.1
  have h2 : 0 ≤ 1 - p := by linarith [hp.2]
  have a : p ^ k ≤ 1 := pow_le_one₀ h1 hp.2
  have b : (1-p) ^ (n-k) ≤ 1 := pow_le_one₀ h2 (by linarith)
  unfold bin
  calc (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)
      ≤ (n.choose k : ℝ) * 1 * 1 := by gcongr
    _ = _ := by ring

/-- The weights `w₁ = 9827/692`, `w₂ = 1`, cohorts of 8 and 2, `π₂ = 1`. -/
def w : ℝ := 9827/692

def V1 (y a b : ℝ) : ℝ := a * mean 8 2 w 1 y 1 a b * E1 8 2 w 1 y 1 a b
def V2 (y a b : ℝ) : ℝ := b * mean 8 2 w 1 y 1 a b * E2 8 2 w 1 y 1 a b

def K1 : ℝ := ∑ k ∈ range 8, ∑ l ∈ range 3,
  ((7:ℕ).choose k : ℝ) * ((2:ℕ).choose l : ℝ) * (1/w)
def K2 : ℝ := ∑ k ∈ range 9, ∑ l ∈ range 2,
  ((8:ℕ).choose k : ℝ) * ((1:ℕ).choose l : ℝ) * 1

lemma w_pos : 0 < w := by norm_num [w]

attribute [local irreducible] w

lemma E1_bound {y a b : ℝ} (hy : 0 < y) (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    ‖E1 8 2 w 1 y 1 a b‖ ≤ K1 := by
  unfold E1 K1
  refine norm_sum_le_of_le _ fun k _ => norm_sum_le_of_le _ fun l _ => ?_
  have hw := w_pos
  have hq : 0 ≤ y / (y * w * (1 + k) + 1 * 1 * l) := by positivity
  have hq2 : y / (y * w * (1 + k) + 1 * 1 * l) ≤ 1/w := by
    rw [div_le_div_iff₀ (by positivity) hw]
    have h1 : 0 ≤ y * w * k := by positivity
    have h2 : (0:ℝ) ≤ l := by positivity
    nlinarith
  have h1 := bin_nonneg (8-1) k ha
  have h2 := bin_nonneg 2 l hb
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul (mul_le_mul (bin_le 7 k ha) (bin_le 2 l hb) h2 (by positivity)) hq2 hq
    (by positivity)

lemma E2_bound {y a b : ℝ} (hy : 0 < y) (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    ‖E2 8 2 w 1 y 1 a b‖ ≤ K2 := by
  unfold E2 K2
  refine norm_sum_le_of_le _ fun k _ => norm_sum_le_of_le _ fun l _ => ?_
  have hw := w_pos
  have hq : (0:ℝ) ≤ 1 / (y * w * k + 1 * 1 * (1 + l)) := by positivity
  have hq2 : 1 / (y * w * k + 1 * 1 * (1 + (l:ℝ))) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have h1 : 0 ≤ y * w * k := by positivity
    have h2 : (0:ℝ) ≤ l := by positivity
    nlinarith
  have h1 := bin_nonneg 8 k ha
  have h2 := bin_nonneg (2-1) l hb
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul (mul_le_mul (bin_le 8 k ha) (bin_le 1 l hb) h2 (by positivity)) hq2 hq
    (by positivity)

lemma mean_bound {y Y a b : ℝ} (hy : 0 < y) (hY : y ≤ Y) (ha : a ∈ Icc (0:ℝ) 1)
    (hb : b ∈ Icc (0:ℝ) 1) : ‖mean 8 2 w 1 y 1 a b‖ ≤ Y * w * 8 + 2 := by
  have hw := w_pos
  have a0 := ha.1
  have b0 := hb.1
  have hY0 : 0 ≤ Y := by linarith
  unfold mean
  rw [Real.norm_of_nonneg (by push_cast; positivity)]
  have h1 : y * w * 8 * a ≤ Y * w * 8 * 1 := by
    have := ha.2; gcongr
  have h2 := hb.2
  push_cast
  linarith

lemma V_bound {y Y a b : ℝ} (hy : 0 < y) (hY : y ≤ Y) (ha : a ∈ Icc (0:ℝ) 1)
    (hb : b ∈ Icc (0:ℝ) 1) :
    ‖V1 y a b‖ ≤ (Y * w * 8 + 2) * K1 ∧ ‖V2 y a b‖ ≤ (Y * w * 8 + 2) * K2 := by
  have na : ‖a‖ ≤ 1 := by rw [Real.norm_of_nonneg ha.1]; exact ha.2
  have nb : ‖b‖ ≤ 1 := by rw [Real.norm_of_nonneg hb.1]; exact hb.2
  have hm := mean_bound hy hY ha hb
  have hm0 : 0 ≤ Y * w * 8 + 2 := le_trans (norm_nonneg _) hm
  constructor
  · unfold V1
    rw [norm_mul, norm_mul]
    have := mul_le_mul (mul_le_mul na hm (norm_nonneg _) zero_le_one) (E1_bound hy ha hb)
      (norm_nonneg _) (by positivity)
    simpa using this
  · unfold V2
    rw [norm_mul, norm_mul]
    have := mul_le_mul (mul_le_mul nb hm (norm_nonneg _) zero_le_one) (E2_bound hy ha hb)
      (norm_nonneg _) (by positivity)
    simpa using this

/-! #### Continuity in the price and the step limit -/

lemma int_exp : IntegrableOn (fun t : ℝ => Real.exp (-(1/25) * t)) (Ioi 0) :=
  exp_neg_integrableOn_Ioi 0 (by norm_num)

lemma V_meas (N : ℕ) (y : ℝ) :
    Measurable (fun t => V1 y (P1 N t) (P2 N t)) ∧
    Measurable (fun t => V2 y (P1 N t) (P2 N t)) := by
  have h1 := (P_cont N).1.measurable
  have h2 := (P_cont N).2.measurable
  unfold V1 V2 mean E1 E2 bin
  constructor <;> fun_prop

lemma E_cont (a b : ℝ) :
    ContinuousOn (fun y => V1 y a b) (Ioi 0) ∧ ContinuousOn (fun y => V2 y a b) (Ioi 0) := by
  have hw := w_pos
  constructor
  · have h1 : Continuous fun y => a * mean 8 2 w 1 y 1 a b := by unfold mean; fun_prop
    have h2 : ContinuousOn (fun y => E1 8 2 w 1 y 1 a b) (Ioi 0) := by
      unfold E1
      refine continuousOn_finsetSum _ fun k _ => continuousOn_finsetSum _ fun l _ => ?_
      refine continuousOn_const.mul (continuousOn_id.div
        (((continuous_id.mul continuous_const).mul continuous_const).add continuous_const).continuousOn ?_)
      intro y (hy : 0 < y)
      have := w_pos
      show y * w * (1 + (k:ℝ)) + 1 * 1 * (l:ℝ) ≠ 0
      positivity
    exact h1.continuousOn.mul h2
  · have h1 : Continuous fun y => b * mean 8 2 w 1 y 1 a b := by unfold mean; fun_prop
    have h2 : ContinuousOn (fun y => E2 8 2 w 1 y 1 a b) (Ioi 0) := by
      unfold E2
      refine continuousOn_finsetSum _ fun k _ => continuousOn_finsetSum _ fun l _ => ?_
      refine continuousOn_const.mul
        (continuousOn_const.div
        (((continuous_id.mul continuous_const).mul continuous_const).add continuous_const).continuousOn ?_)
      intro y (hy : 0 < y)
      have := w_pos
      show y * w * (k:ℝ) + 1 * 1 * (1 + (l:ℝ)) ≠ 0
      positivity
    exact h1.continuousOn.mul h2

def D (N : ℕ) (y : ℝ) : ℝ :=
  J1 (1/25) 8 2 w 1 y 1 (P1 N) (P2 N) - J2 (1/25) 8 2 w 1 y 1 (P1 N) (P2 N)

lemma J1_V (N : ℕ) (y : ℝ) : J1 (1/25) 8 2 w 1 y 1 (P1 N) (P2 N)
    = ∫ t in Ioi 0, Real.exp (-(1/25) * t) * V1 y (P1 N t) (P2 N t) := rfl
lemma J2_V (N : ℕ) (y : ℝ) : J2 (1/25) 8 2 w 1 y 1 (P1 N) (P2 N)
    = ∫ t in Ioi 0, Real.exp (-(1/25) * t) * V2 y (P1 N t) (P2 N t) := rfl

lemma D_cont (N : ℕ) {lo hi : ℝ} (hlo : 0 < lo) : ContinuousOn (D N) (Icc lo hi) := by
  have key : ∀ (V : ℝ → ℝ → ℝ → ℝ) (C : ℝ),
      (∀ y, Measurable fun t => V y (P1 N t) (P2 N t)) →
      (∀ a b, ContinuousOn (fun y => V y a b) (Ioi 0)) →
      (∀ y a b, 0 < y → y ≤ hi → a ∈ Icc (0:ℝ) 1 → b ∈ Icc (0:ℝ) 1 → ‖V y a b‖ ≤ C) →
      ContinuousOn (fun y => ∫ t in Ioi 0, Real.exp (-(1/25) * t) * V y (P1 N t) (P2 N t))
        (Icc lo hi) := by
    intro V C hm hc hb
    refine continuousOn_of_dominated (bound := fun t => Real.exp (-(1/25) * t) * C)
      (fun y _ => ?_) (fun y hy => ?_) (int_exp.mul_const C) ?_
    · exact ((by fun_prop : Measurable fun t : ℝ => Real.exp (-(1/25) * t)).mul
        (hm y)).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t (ht : 0 < t) => ?_)
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (hb y _ _ (lt_of_lt_of_le hlo hy.1) hy.2
        (P1_mem N ht.le) (P2_mem N ht.le)) (Real.exp_pos _).le
    · refine ae_of_all _ fun t => continuousOn_const.mul ((hc _ _).mono ?_)
      intro y hy
      exact lt_of_lt_of_le hlo hy.1
  exact (key V1 _ (fun y => (V_meas N y).1) (fun a b => (E_cont a b).1)
      (fun y a b h1 h2 h3 h4 => (V_bound h1 h2 h3 h4).1)).sub
    (key V2 _ (fun y => (V_meas N y).2) (fun a b => (E_cont a b).2)
      (fun y a b h1 h2 h3 h4 => (V_bound h1 h2 h3 h4).2))

def step (V : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (Ioc (0:ℝ) (1/4)).indicator (fun s => Real.exp (-(1/25) * s) * V 1 (1/100)) t +
  (Ioc (1/4) T₂).indicator (fun s => Real.exp (-(1/25) * s) * V (1/50) (1/1000)) t

lemma int_piece (a b : ℝ) (h : a ≤ b) :
    ∫ s in Ioc a b, Real.exp (-(1/25) * s)
      = 25 * (Real.exp (-(1/25) * a) - Real.exp (-(1/25) * b)) := by
  rw [← intervalIntegral.integral_of_le h,
    intervalIntegral.integral_comp_mul_left (fun s => Real.exp s) (by norm_num : (-(1/25):ℝ) ≠ 0),
    integral_exp, smul_eq_mul]
  ring

lemma int_step (V : ℝ → ℝ → ℝ) : ∫ t in Ioi 0, step V t
    = 25 * (1 - Real.exp (-1/100)) * (V 1 (1/100) + 50 * V (1/50) (1/1000)) := by
  have hT := T₂_gt
  have i1 : ∀ (a b c : ℝ), 0 ≤ a → IntegrableOn
      ((Ioc a b).indicator fun s => Real.exp (-(1/25) * s) * c) (Ioi 0) := by
    intro a b c _
    exact (int_exp.mul_const c).indicator measurableSet_Ioc
  have i2 : ∀ (a b c : ℝ), 0 ≤ a → a ≤ b →
      ∫ t in Ioi 0, (Ioc a b).indicator (fun s => Real.exp (-(1/25) * s) * c) t
      = 25 * (Real.exp (-(1/25) * a) - Real.exp (-(1/25) * b)) * c := by
    intro a b c ha hab
    rw [setIntegral_indicator measurableSet_Ioc,
      inter_eq_self_of_subset_right (show Ioc a b ⊆ Ioi 0 from
        fun x hx => lt_of_le_of_lt ha hx.1), integral_mul_const, int_piece a b hab]
  unfold step
  rw [integral_add (i1 _ _ _ le_rfl) (i1 _ _ _ (by norm_num)),
    i2 0 (1/4) _ le_rfl (by norm_num), i2 (1/4) T₂ _ (by norm_num) hT.le, exp_T₂]
  have e1 : (-(1/25) * (0:ℝ)) = 0 := by ring
  have e2 : (-(1/25) * (1/4:ℝ)) = -1/100 := by norm_num
  rw [e1, e2, Real.exp_zero]
  ring

lemma T₂_lt : T₂ < 20 := by
  have h : Real.exp (-(4/5)) < Real.exp (-(1/25) * T₂) := by
    rw [exp_T₂]
    have a := Real.add_one_le_exp (-1/100 : ℝ)
    have b := Real.quadratic_le_exp_of_nonneg (show (0:ℝ) ≤ 4/5 by norm_num)
    have c : Real.exp (-(4/5)) < 49/100 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith
    linarith
  have := Real.exp_lt_exp.1 h
  linarith

lemma eps_lim : Tendsto eps atTop (𝓝 0) := by
  have : Tendsto (fun N : ℕ => (N:ℝ) + 1000) atTop atTop :=
    tendsto_atTop_add_const_right _ 1000 tendsto_natCast_atTop_atTop
  unfold eps
  simp only [one_div]
  exact this.inv_tendsto_atTop

/-- A Gompertz component that has already died is negligible even relative to `eps`. -/
lemma g_div_eps {T x : ℝ} (hT : 0 ≤ T) (h : T < x) :
    Tendsto (fun N : ℕ => g (N+1) T x / eps N) atTop (𝓝 0) := by
  set c := x - T with hc
  have c0 : 0 < c := by linarith
  have up : ∀ N : ℕ, g (N+1) T x ≤ Real.exp (-(((N:ℝ)+1) * c)) := by
    intro N
    unfold g
    apply Real.exp_le_exp.2
    have a := Real.add_one_le_exp (((N:ℝ)+1) * (x - T))
    have b : Real.exp (((N:ℝ)+1) * (0 - T)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : (0:ℝ) ≤ (N:ℝ)+1 := by positivity
      nlinarith
    linarith
  have y : Tendsto (fun N : ℕ => ((N:ℝ)+1) * c) atTop atTop := nat_succ_atTop.atTop_mul_const c0
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp y
  have h0 := Real.tendsto_exp_neg_atTop_nhds_zero.comp y
  have lim := (h1.const_mul (1/c)).add (h0.const_mul 999)
  rw [mul_zero, mul_zero, add_zero] at lim
  refine squeeze_zero (fun N => div_nonneg (g_nonneg _ _ _) (eps_pos N).le) (fun N => ?_) lim
  have e : (1/c) * ((((N:ℝ)+1) * c) ^ 1 * Real.exp (-(((N:ℝ)+1) * c)))
      + 999 * Real.exp (-(((N:ℝ)+1) * c)) = Real.exp (-(((N:ℝ)+1) * c)) / eps N := by
    unfold eps; field_simp; ring
  simp only [Function.comp_apply]
  rw [e]
  exact div_le_div_of_nonneg_right (up N) (eps_pos N).le

lemma R_lim {x r₁ r₂ r₃ : ℝ} (h1 : Tendsto (fun N : ℕ => g (N+1) 85 x) atTop (𝓝 r₁))
    (h2 : Tendsto (fun N : ℕ => g (N+1) (85+1/4) x) atTop (𝓝 r₂))
    (h3 : Tendsto (fun N : ℕ => g (N+1) (85+T₂) x) atTop (𝓝 r₃)) :
    Tendsto (fun N => R N x) atTop
      (𝓝 (99/100 * Real.exp 1 * r₁ + 9/1000 * r₂ + 1/1000 * r₃)) :=
  ((h1.const_mul _).add (h2.const_mul _)).add (h3.const_mul _)

lemma P1_lim {t u v : ℝ} (ht : 0 < t)
    (hu : Tendsto (fun N : ℕ => g (N+1) (65+1/4) (65+t)) atTop (𝓝 u))
    (hv : Tendsto (fun N : ℕ => g (N+1) (65+T₂) (65+t)) atTop (𝓝 v)) :
    Tendsto (fun N => P1 N t) atTop (𝓝 (98/100 * u + 2/100 * v)) := by
  have hT := T₂_gt
  have Rb : ∀ x : ℝ, 0 ≤ x → Tendsto (fun N => eps N * R N x) atTop (𝓝 0) := by
    intro x hx
    have := eps_lim.mul_const (99/100 * Real.exp 1 + 9/1000 + 1/1000)
    rw [zero_mul] at this
    refine squeeze_zero (fun N => mul_nonneg (eps_pos N).le (R_nonneg N x)) (fun N => ?_) this
    refine mul_le_mul_of_nonneg_left ?_ (eps_pos N).le
    have hn : (0:ℝ) ≤ (N:ℝ)+1 := by positivity
    have a := g_le_one hn 85 hx
    have b := g_le_one hn (85+1/4) hx
    have c := g_le_one hn (85+T₂) hx
    have e := (Real.exp_pos 1).le
    have := mul_le_mul_of_nonneg_left a (show 0 ≤ 99/100 * Real.exp 1 by positivity)
    unfold R; linarith
  have lim : ∀ (x a b : ℝ), 0 ≤ x → Tendsto (fun N : ℕ => g (N+1) (65+1/4) x) atTop (𝓝 a) →
      Tendsto (fun N : ℕ => g (N+1) (65+T₂) x) atTop (𝓝 b) →
      Tendsto (fun N => S N x) atTop (𝓝 (98/100 * a + 2/100 * b)) := by
    intro x a b hx ha hb
    have := ((ha.const_mul (98/100)).add (((eps_lim.mul_const K).const_sub (2/100)).mul hb)).add
      (Rb x hx)
    rw [zero_mul, sub_zero, add_zero] at this
    exact this
  have num := lim (65+t) u v (by linarith) hu hv
  have den := lim 65 1 1 (by norm_num) (g_lim_before (by norm_num) (by norm_num))
    (g_lim_before (by norm_num) (by linarith))
  have := num.div den (by norm_num)
  have e : (98/100 * u + 2/100 * v) / (98/100 * 1 + 2/100 * 1) = 98/100 * u + 2/100 * v := by
    norm_num
  rw [e] at this
  exact this

/-- `S(85+t)/eps`, for `t ≥ 0`. -/
lemma S85 {t r : ℝ} (ht : 0 ≤ t) (hr : Tendsto (fun N => R N (85+t)) atTop (𝓝 r)) :
    Tendsto (fun N => S N (85+t) / eps N) atTop (𝓝 r) := by
  have hT := T₂_gt
  have hT' := T₂_lt
  have a := g_div_eps (T := 65+1/4) (x := 85+t) (by norm_num) (by linarith)
  have b := g_div_eps (T := 65+T₂) (x := 85+t) (by linarith) (by linarith)
  have := ((a.const_mul (98/100)).add (((eps_lim.mul_const K).const_sub (2/100)).mul b)).add hr
  rw [mul_zero, mul_zero, zero_add, zero_add] at this
  refine this.congr fun N => ?_
  have := (eps_pos N).ne'
  unfold S; field_simp

lemma P2_lim {t r : ℝ} (ht : 0 < t) (hr : Tendsto (fun N => R N (85+t)) atTop (𝓝 r)) :
    Tendsto (fun N => P2 N t) atTop (𝓝 r) := by
  have hT := T₂_gt
  have r0 : Tendsto (fun N => R N (85+0)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun N : ℕ => g (N+1) 85 85) atTop (𝓝 (Real.exp (-1))) := by
      have h := (exp_nat (0 - 85) (by norm_num)).const_sub 1
      rw [sub_zero] at h
      refine h.neg.rexp.congr fun N => ?_
      simp [g]
    have := R_lim (x := 85) h1 (g_lim_before (by norm_num) (by norm_num))
      (g_lim_before (by norm_num) (by linarith))
    have e : 99/100 * Real.exp 1 * Real.exp (-1) + 9/1000 * 1 + 1/1000 * 1 = (1:ℝ) := by
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero]; norm_num
    rw [e] at this
    rwa [add_zero]
  have := (S85 ht.le hr).div (S85 le_rfl r0) one_ne_zero
  rw [div_one] at this
  refine this.congr fun N => ?_
  have := (eps_pos N).ne'
  have := (S_pos N 85).ne'
  simp only [Pi.div_apply, P2, add_zero]
  field_simp

lemma P_lim {t : ℝ} (ht : 0 < t) (h1 : t ≠ 1/4) (h2 : t ≠ T₂) :
    ∃ a b : ℝ, Tendsto (fun N => P1 N t) atTop (𝓝 a) ∧ Tendsto (fun N => P2 N t) atTop (𝓝 b)
      ∧ ((t < 1/4 ∧ a = 1 ∧ b = 1/100) ∨ (1/4 < t ∧ t < T₂ ∧ a = 1/50 ∧ b = 1/1000)
        ∨ (T₂ < t ∧ a = 0 ∧ b = 0)) := by
  have hT := T₂_gt
  have z : Tendsto (fun N : ℕ => g (N+1) 85 (85+t)) atTop (𝓝 0) :=
    g_lim_after (by norm_num) (by linarith) (by linarith)
  have mk : ∀ (u v : ℝ), Tendsto (fun N : ℕ => g (N+1) (65+1/4) (65+t)) atTop (𝓝 u) →
      Tendsto (fun N : ℕ => g (N+1) (65+T₂) (65+t)) atTop (𝓝 v) →
      Tendsto (fun N : ℕ => g (N+1) (85+1/4) (85+t)) atTop (𝓝 u) →
      Tendsto (fun N : ℕ => g (N+1) (85+T₂) (85+t)) atTop (𝓝 v) →
      Tendsto (fun N => P1 N t) atTop (𝓝 (98/100 * u + 2/100 * v)) ∧
      Tendsto (fun N => P2 N t) atTop
        (𝓝 (99/100 * Real.exp 1 * 0 + 9/1000 * u + 1/1000 * v)) := by
    intro u v hu hv hu' hv'
    exact ⟨P1_lim ht hu hv, P2_lim ht (R_lim z hu' hv')⟩
  have before : ∀ (c T : ℝ), 0 ≤ c → t < T →
      Tendsto (fun N : ℕ => g (N+1) (c+T) (c+t)) atTop (𝓝 1) :=
    fun c T hc h => g_lim_before (by linarith) (by linarith)
  have after : ∀ (c T : ℝ), 0 ≤ c → 0 ≤ T → T < t →
      Tendsto (fun N : ℕ => g (N+1) (c+T) (c+t)) atTop (𝓝 0) :=
    fun c T hc hT0 h => g_lim_after (by linarith) (by linarith) (by linarith)
  rcases lt_or_gt_of_ne h1 with h | h
  · have h' : t < T₂ := by linarith
    have := mk 1 1 (before 65 _ (by norm_num) h) (before 65 _ (by norm_num) h')
      (before 85 _ (by norm_num) h) (before 85 _ (by norm_num) h')
    exact ⟨_, _, this.1, this.2, Or.inl ⟨h, by norm_num, by norm_num⟩⟩
  · have u := fun c (hc : (0:ℝ) ≤ c) => after c (1/4) hc (by norm_num) h
    rcases lt_or_gt_of_ne h2 with h' | h'
    · have := mk 0 1 (u 65 (by norm_num)) (before 65 _ (by norm_num) h')
        (u 85 (by norm_num)) (before 85 _ (by norm_num) h')
      exact ⟨_, _, this.1, this.2, Or.inr (Or.inl ⟨h, h', by norm_num, by norm_num⟩)⟩
    · have v := fun c (hc : (0:ℝ) ≤ c) => after c T₂ hc (by linarith) h'
      have := mk 0 0 (u 65 (by norm_num)) (v 65 (by norm_num)) (u 85 (by norm_num))
        (v 85 (by norm_num))
      exact ⟨_, _, this.1, this.2, Or.inr (Or.inr ⟨h', by norm_num, by norm_num⟩)⟩

lemma J_lim (V : ℝ → ℝ → ℝ) (C : ℝ)
    (hm : ∀ N, Measurable fun t => V (P1 N t) (P2 N t))
    (hc : ∀ (f h : ℕ → ℝ) (a b : ℝ), Tendsto f atTop (𝓝 a) → Tendsto h atTop (𝓝 b) →
      (a = 1 ∧ b = 1/100) ∨ (a = 1/50 ∧ b = 1/1000) ∨ (a = 0 ∧ b = 0) →
      Tendsto (fun N => V (f N) (h N)) atTop (𝓝 (V a b)))
    (hb : ∀ a b, a ∈ Icc (0:ℝ) 1 → b ∈ Icc (0:ℝ) 1 → ‖V a b‖ ≤ C) (h0 : V 0 0 = 0) :
    Tendsto (fun N => ∫ t in Ioi 0, Real.exp (-(1/25) * t) * V (P1 N t) (P2 N t)) atTop
      (𝓝 (25 * (1 - Real.exp (-1/100)) * (V 1 (1/100) + 50 * V (1/50) (1/1000)))) := by
  rw [← int_step V]
  refine tendsto_integral_of_dominated_convergence (fun t => Real.exp (-(1/25) * t) * C)
    (fun N => ?_) (int_exp.mul_const C) (fun N => ?_) ?_
  · exact ((by fun_prop : Measurable fun t : ℝ => Real.exp (-(1/25) * t)).mul
      (hm N)).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t (ht : 0 < t) => ?_)
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (hb _ _ (P1_mem N ht.le) (P2_mem N ht.le)) (Real.exp_pos _).le
  · have hne : ∀ c : ℝ, ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), t ≠ c := fun c =>
      ae_restrict_of_ae (Measure.ae_ne volume c)
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hne (1/4), hne T₂] with t ht h1 h2
    obtain ⟨a, b, ha, hb', hcase⟩ := P_lim ht h1 h2
    have hT := T₂_gt
    have ht0 : (0:ℝ) < t := ht
    have hv : step V t = Real.exp (-(1/25) * t) * V a b := by
      unfold step
      rcases hcase with ⟨h, rfl, rfl⟩ | ⟨h, h', rfl, rfl⟩ | ⟨h, rfl, rfl⟩
      · rw [indicator_of_mem (show t ∈ Ioc (0:ℝ) (1/4) from ⟨ht0, h.le⟩),
          indicator_of_notMem (fun m : t ∈ Ioc (1/4) T₂ => absurd m.1 (not_lt.2 h.le)), add_zero]
      · rw [indicator_of_notMem (fun m : t ∈ Ioc (0:ℝ) (1/4) => absurd m.2 (not_le.2 h)),
          indicator_of_mem (show t ∈ Ioc (1/4) T₂ from ⟨h, h'.le⟩), zero_add]
      · rw [indicator_of_notMem (fun m : t ∈ Ioc (0:ℝ) (1/4) =>
            absurd m.2 (not_le.2 (hT.trans h))),
          indicator_of_notMem (fun m : t ∈ Ioc (1/4) T₂ => absurd m.2 (not_le.2 h)), h0]
        ring
    rw [hv]
    refine (hc _ _ a b ha hb' ?_).const_mul _
    rcases hcase with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

attribute [local irreducible] V1 V2 in
lemma V_tendsto {y : ℝ} (hy : 0 < y) (f h : ℕ → ℝ) (a b : ℝ) (hf : Tendsto f atTop (𝓝 a))
    (hh : Tendsto h atTop (𝓝 b))
    (hab : (a = 1 ∧ b = 1/100) ∨ (a = 1/50 ∧ b = 1/1000) ∨ (a = 0 ∧ b = 0)) :
    Tendsto (fun N => V1 y (f N) (h N)) atTop (𝓝 (V1 y a b)) ∧
    Tendsto (fun N => V2 y (f N) (h N)) atTop (𝓝 (V2 y a b)) := by
  have hE1 : Continuous fun q : ℝ × ℝ => E1 8 2 w 1 y 1 q.1 q.2 := by
    unfold E1 bin; fun_prop
  have hE2 : Continuous fun q : ℝ × ℝ => E2 8 2 w 1 y 1 q.1 q.2 := by
    unfold E2 bin; fun_prop
  have hm : Continuous fun q : ℝ × ℝ => mean 8 2 w 1 y 1 q.1 q.2 := by
    unfold mean; fun_prop
  have c1 : Continuous fun q : ℝ × ℝ => V1 y q.1 q.2 := by
    unfold V1; exact (continuous_fst.mul hm).mul hE1
  have c2 : Continuous fun q : ℝ × ℝ => V2 y q.1 q.2 := by
    unfold V2; exact (continuous_snd.mul hm).mul hE2
  have hp := hf.prodMk_nhds hh
  exact ⟨Tendsto.comp (g := fun q : ℝ × ℝ => V1 y q.1 q.2) (c1.tendsto (a, b)) hp,
    Tendsto.comp (g := fun q : ℝ × ℝ => V2 y q.1 q.2) (c2.tendsto (a, b)) hp⟩

def L (y : ℝ) : ℝ :=
  (V1 y 1 (1/100) + 50 * V1 y (1/50) (1/1000)) - (V2 y 1 (1/100) + 50 * V2 y (1/50) (1/1000))

lemma D_lim {y : ℝ} (hy : 0 < y) :
    Tendsto (fun N => D N y) atTop (𝓝 (25 * (1 - Real.exp (-1/100)) * L y)) := by
  have z : V1 y 0 0 = 0 ∧ V2 y 0 0 = 0 := by simp [V1, V2]
  have h1 := J_lim (V1 y) _ (fun N => (V_meas N y).1)
    (fun f h a b hf hh hab => (V_tendsto hy f h a b hf hh hab).1)
    (fun a b ha hb => (V_bound hy le_rfl ha hb).1) z.1
  have h2 := J_lim (V2 y) _ (fun N => (V_meas N y).2)
    (fun f h a b hf hh hab => (V_tendsto hy f h a b hf hh hab).2)
    (fun a b ha hb => (V_bound hy le_rfl ha hb).2) z.2
  unfold L D
  rw [mul_sub]
  exact h1.sub h2

/-- The three prices, `u = π₁ w₁ = 2⁻¹⁴, 2⁻⁸, 2⁻⁴`. -/
def ya : ℝ := (1/16384) / w
def yb : ℝ := (1/256) / w
def yc : ℝ := (1/16) / w

lemma L_a : 0 < L ya := by
  norm_num [L, V1, V2, E1, E2, mean, bin, ya, w, sum_range_succ, Nat.choose]
lemma L_b : L yb < 0 := by
  norm_num [L, V1, V2, E1, E2, mean, bin, yb, w, sum_range_succ, Nat.choose]
lemma L_c : 0 < L yc := by
  norm_num [L, V1, V2, E1, E2, mean, bin, yc, w, sum_range_succ, Nat.choose]

lemma two_roots : ∃ N : ℕ, ∃ π π' : ℝ, 0 < π ∧ π < π' ∧ D N π = 0 ∧ D N π' = 0 := by
  have hw := w_pos
  have pa : 0 < ya := by unfold ya; positivity
  have pb : 0 < yb := by unfold yb; positivity
  have pc : 0 < yc := by unfold yc; positivity
  have ab : ya ≤ yb := by unfold ya yb; gcongr; norm_num
  have bc : yb ≤ yc := by unfold yb yc; gcongr; norm_num
  have hk : 0 < 25 * (1 - Real.exp (-1/100)) := by
    have : Real.exp (-1/100) < 1 := by rw [Real.exp_lt_one_iff]; norm_num
    linarith
  have ea := (D_lim pa).eventually_const_lt (mul_pos hk L_a)
  have eb := (D_lim pb).eventually_lt_const (mul_neg_of_pos_of_neg hk L_b)
  have ec := (D_lim pc).eventually_const_lt (mul_pos hk L_c)
  obtain ⟨N, ha, hb, hc⟩ := (ea.and (eb.and ec)).exists
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Ioo' ab (D_cont N pa) ⟨hb, ha⟩
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Ioo bc (D_cont N pb) ⟨hb, hc⟩
  exact ⟨N, x, z, pa.trans hx.1, hx.2.trans hz.1, hx0, hz0⟩

/-- Non-uniqueness: r = 4 %, one life table, 8 people aged 65 and 2 aged 85,
investments 9827/692 and 1. -/
theorem two_prices_one_table : ∃ N : ℕ, Survival (S N) ∧ ∃ π π' : ℝ, 0 < π ∧ π < π' ∧
    F1 (1/25) 8 2 (9827/692) 1 π 1 (fun t => S N (65+t) / S N 65) (fun t => S N (85+t) / S N 85)
      = F2 (1/25) 8 2 (9827/692) 1 π 1 (fun t => S N (65+t) / S N 65)
          (fun t => S N (85+t) / S N 85) ∧
    F1 (1/25) 8 2 (9827/692) 1 π' 1 (fun t => S N (65+t) / S N 65) (fun t => S N (85+t) / S N 85)
      = F2 (1/25) 8 2 (9827/692) 1 π' 1 (fun t => S N (65+t) / S N 65)
          (fun t => S N (85+t) / S N 85) := by
  obtain ⟨N, π, π', h0, h1, h2, h3⟩ := two_roots
  have hW : (9827/692 : ℝ) = w := by simp only [w]
  rw [hW]
  refine ⟨N, S_survival N, π, π', h0, h1, ?_, ?_⟩
  · rw [F1_eq, F2_eq]
    exact congrArg _ (sub_eq_zero.1 h2)
  · rw [F1_eq, F2_eq]
    exact congrArg _ (sub_eq_zero.1 h3)

/-! ### Uniqueness for one person per cohort -/

section Unique

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

lemma cauchy_schwarz (f h : α → ℝ) (hf : Integrable (fun x => f x ^ 2) μ)
    (hh : Integrable (fun x => h x ^ 2) μ) (hfh : Integrable (fun x => f x * h x) μ) :
    (∫ x, f x * h x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * ∫ x, h x ^ 2 ∂μ := by
  have key : ∀ s : ℝ, 0 ≤ (∫ x, f x ^ 2 ∂μ) * (s * s) + (-2 * ∫ x, f x * h x ∂μ) * s
      + ∫ x, h x ^ 2 ∂μ := by
    intro s
    have e : ∫ x, (s * f x - h x) ^ 2 ∂μ = (∫ x, f x ^ 2 ∂μ) * (s * s)
        + (-2 * ∫ x, f x * h x ∂μ) * s + ∫ x, h x ^ 2 ∂μ := by
      have : (fun x => (s * f x - h x) ^ 2)
          = fun x => (s * s) * f x ^ 2 + (-2 * s) * (f x * h x) + h x ^ 2 := by
        funext x; ring
      have i1 : Integrable (fun x => (s * s) * f x ^ 2) μ := hf.const_mul _
      have i2 : Integrable (fun x => (-2 * s) * (f x * h x)) μ := hfh.const_mul _
      have i12 : Integrable (fun x => (s * s) * f x ^ 2 + (-2 * s) * (f x * h x)) μ := i1.add i2
      rw [this, integral_add i12 hh, integral_add i1 i2,
        integral_const_mul, integral_const_mul]
      ring
    rw [← e]
    exact integral_nonneg fun x => sq_nonneg _
  have := discrim_le_zero key
  unfold discrim at this
  nlinarith

end Unique

set_option maxHeartbeats 1600000 in
/-- One person in each cohort: at most one equitable price, for all measurable survival
functions that are not almost surely zero. No monotonicity is needed. -/
theorem unique_one_one (r w₁ w₂ : ℝ) (hr : 0 < r) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (p₁ p₂ : ℝ → ℝ) (m₁ : Measurable p₁) (m₂ : Measurable p₂)
    (b₁ : ∀ t, p₁ t ∈ Icc (0:ℝ) 1) (b₂ : ∀ t, p₂ t ∈ Icc (0:ℝ) 1)
    (n₁ : 0 < ∫ t in Ioi 0, Real.exp (-r * t) * p₁ t ^ 2)
    (n₂ : 0 < ∫ t in Ioi 0, Real.exp (-r * t) * p₂ t ^ 2)
    (π π' : ℝ) (hπ : 0 < π) (hπ' : 0 < π')
    (h : F1 r 1 1 w₁ w₂ π 1 p₁ p₂ = F2 r 1 1 w₁ w₂ π 1 p₁ p₂)
    (h' : F1 r 1 1 w₁ w₂ π' 1 p₁ p₂ = F2 r 1 1 w₁ w₂ π' 1 p₁ p₂) : π = π' := by
  set μ : Measure ℝ := volume.restrict (Ioi 0) with hμ
  set q : ℝ → ℝ := fun t => Real.exp (-r * t) with hq
  have qpos : ∀ t, 0 < q t := fun t => Real.exp_pos _
  have mq : Measurable q := by fun_prop
  have intq : Integrable q μ := exp_neg_integrableOn_Ioi 0 hr
  -- every product used below is integrable
  have I : ∀ f : ℝ → ℝ, Measurable f → (∀ t, f t ∈ Icc (0:ℝ) 1) →
      Integrable (fun t => q t * f t) μ := by
    intro f mf bf
    refine intq.mono' (mq.mul mf).aestronglyMeasurable (ae_of_all _ fun t => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (qpos t).le (bf t).1)]
    exact mul_le_of_le_one_right (qpos t).le (bf t).2
  have prod : ∀ a b : ℝ, a ∈ Icc (0:ℝ) 1 → b ∈ Icc (0:ℝ) 1 → a * b ∈ Icc (0:ℝ) 1 :=
    fun a b ha hb => ⟨mul_nonneg ha.1 hb.1, mul_le_one₀ ha.2 hb.1 hb.2⟩
  have iA : Integrable (fun t => q t * (p₁ t * p₁ t)) μ :=
    I _ (m₁.mul m₁) fun t => prod _ _ (b₁ t) (b₁ t)
  have iB : Integrable (fun t => q t * (p₂ t * p₂ t)) μ :=
    I _ (m₂.mul m₂) fun t => prod _ _ (b₂ t) (b₂ t)
  have iC : Integrable (fun t => q t * (p₁ t * p₂ t)) μ :=
    I _ (m₁.mul m₂) fun t => prod _ _ (b₁ t) (b₂ t)
  have iD : Integrable (fun t => q t * (p₁ t * p₁ t * p₂ t)) μ :=
    I _ ((m₁.mul m₁).mul m₂) fun t => prod _ _ (prod _ _ (b₁ t) (b₁ t)) (b₂ t)
  have iE : Integrable (fun t => q t * (p₁ t * p₂ t * p₂ t)) μ :=
    I _ ((m₁.mul m₂).mul m₂) fun t => prod _ _ (prod _ _ (b₁ t) (b₂ t)) (b₂ t)
  set A := ∫ t, q t * (p₁ t * p₁ t) ∂μ with hA
  set B := ∫ t, q t * (p₂ t * p₂ t) ∂μ with hB
  set C := ∫ t, q t * (p₁ t * p₂ t) ∂μ with hC
  set D := ∫ t, q t * (p₁ t * p₁ t * p₂ t) ∂μ with hD
  set E := ∫ t, q t * (p₁ t * p₂ t * p₂ t) ∂μ with hE
  have Apos : 0 < A := by
    have : A = ∫ t in Ioi 0, Real.exp (-r * t) * p₁ t ^ 2 := by
      simp only [hA, hμ, hq, sq]
    rw [this]; exact n₁
  have Bpos : 0 < B := by
    have : B = ∫ t in Ioi 0, Real.exp (-r * t) * p₂ t ^ 2 := by
      simp only [hB, hμ, hq, sq]
    rw [this]; exact n₂
  have nn : ∀ f : ℝ → ℝ, (∀ t, 0 ≤ f t) → 0 ≤ ∫ t, q t * f t ∂μ :=
    fun f hf => integral_nonneg fun t => mul_nonneg (qpos t).le (hf t)
  have D0 : 0 ≤ D := nn _ fun t => mul_nonneg (mul_nonneg (b₁ t).1 (b₁ t).1) (b₂ t).1
  have E0 : 0 ≤ E := nn _ fun t => mul_nonneg (mul_nonneg (b₁ t).1 (b₂ t).1) (b₂ t).1
  have mono : ∀ f h : ℝ → ℝ, Integrable (fun t => q t * f t) μ → Integrable (fun t => q t * h t) μ →
      (∀ t, f t ≤ h t) → ∫ t, q t * f t ∂μ ≤ ∫ t, q t * h t ∂μ :=
    fun f h hf hh le => integral_mono hf hh fun t => mul_le_mul_of_nonneg_left (le t) (qpos t).le
  have DC : D ≤ C := mono _ _ iD iC fun t => by
    have := mul_le_of_le_one_left (mul_nonneg (b₁ t).1 (b₂ t).1) (b₁ t).2
    nlinarith
  have EC : E ≤ C := mono _ _ iE iC fun t =>
    mul_le_of_le_one_right (mul_nonneg (b₁ t).1 (b₂ t).1) (b₂ t).2
  -- Cauchy-Schwarz with weight q
  set s : ℝ → ℝ := fun t => Real.sqrt (q t) with hs
  have ss : ∀ t, s t * s t = q t := fun t => Real.mul_self_sqrt (qpos t).le
  have ms : Measurable s := by fun_prop
  have CS : ∀ f h : ℝ → ℝ, Measurable f → Measurable h → (∀ t, f t ∈ Icc (0:ℝ) 1) →
      (∀ t, h t ∈ Icc (0:ℝ) 1) →
      (∫ t, q t * (f t * h t) ∂μ) ^ 2
        ≤ (∫ t, q t * (f t * f t) ∂μ) * ∫ t, q t * (h t * h t) ∂μ := by
    intro f h mf mh bf bh
    have e : ∀ a b : ℝ → ℝ, (fun t => (s t * a t) * (s t * b t)) = fun t => q t * (a t * b t) := by
      intro a b; funext t; rw [← ss t]; ring
    have e2 : ∀ a : ℝ → ℝ, (fun t => (s t * a t) ^ 2) = fun t => q t * (a t * a t) := by
      intro a; rw [← e a a]; funext t; ring
    have := cauchy_schwarz (μ := μ) (fun t => s t * f t) (fun t => s t * h t)
      (by rw [e2]; exact I _ (mf.mul mf) fun t => prod _ _ (bf t) (bf t))
      (by rw [e2]; exact I _ (mh.mul mh) fun t => prod _ _ (bh t) (bh t))
      (by rw [e]; exact I _ (mf.mul mh) fun t => prod _ _ (bf t) (bh t))
    rwa [e, e2, e2] at this
  have CAB : C ^ 2 ≤ A * B := CS p₁ p₂ m₁ m₂ b₁ b₂
  -- the two cross inequalities
  have one : ∀ t, (1:ℝ) - p₁ t ∈ Icc (0:ℝ) 1 := fun t =>
    ⟨by linarith [(b₁ t).2], by linarith [(b₁ t).1]⟩
  have two : ∀ t, (1:ℝ) - p₂ t ∈ Icc (0:ℝ) 1 := fun t =>
    ⟨by linarith [(b₂ t).2], by linarith [(b₂ t).1]⟩
  have K1' : (C - D) ^ 2 ≤ A * (B - E + D) := by
    have h1 := CS p₁ (fun t => p₂ t * (1 - p₁ t)) m₁ (m₂.mul (measurable_const.sub m₁)) b₁
      fun t => prod _ _ (b₂ t) (one t)
    have e : (∫ t, q t * (p₁ t * (p₂ t * (1 - p₁ t))) ∂μ) = C - D := by
      rw [hC, hD, ← integral_sub iC iD]; congr 1; funext t; ring
    have le : (∫ t, q t * ((p₂ t * (1 - p₁ t)) * (p₂ t * (1 - p₁ t))) ∂μ) ≤ B - E + D := by
      have iBE : Integrable (fun t => q t * (p₂ t * p₂ t) - q t * (p₁ t * p₂ t * p₂ t)) μ :=
        iB.sub iE
      rw [hB, hE, hD, ← integral_sub iB iE, ← integral_add iBE iD]
      refine integral_mono (I _ ((m₂.mul (measurable_const.sub m₁)).mul
        (m₂.mul (measurable_const.sub m₁))) fun t => prod _ _ (prod _ _ (b₂ t) (one t))
        (prod _ _ (b₂ t) (one t))) (iBE.add iD) fun t => ?_
      have x := (b₁ t).1
      have y := (b₂ t).1
      have z := (b₁ t).2
      have k : 0 ≤ p₁ t * p₂ t * (p₂ t * (1 - p₁ t) + p₁ t) :=
        mul_nonneg (mul_nonneg x y) (add_nonneg (mul_nonneg y (by linarith)) x)
      have := mul_nonneg (qpos t).le k
      nlinarith
    rw [e] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left le Apos.le)
  have K2' : (C - E) ^ 2 ≤ B * (A - D + E) := by
    have h1 := CS p₂ (fun t => p₁ t * (1 - p₂ t)) m₂ (m₁.mul (measurable_const.sub m₂)) b₂
      fun t => prod _ _ (b₁ t) (two t)
    have e : (∫ t, q t * (p₂ t * (p₁ t * (1 - p₂ t))) ∂μ) = C - E := by
      rw [hC, hE, ← integral_sub iC iE]; congr 1; funext t; ring
    have le : (∫ t, q t * ((p₁ t * (1 - p₂ t)) * (p₁ t * (1 - p₂ t))) ∂μ) ≤ A - D + E := by
      have iAD : Integrable (fun t => q t * (p₁ t * p₁ t) - q t * (p₁ t * p₁ t * p₂ t)) μ :=
        iA.sub iD
      rw [hA, hD, hE, ← integral_sub iA iD, ← integral_add iAD iE]
      refine integral_mono (I _ ((m₁.mul (measurable_const.sub m₂)).mul
        (m₁.mul (measurable_const.sub m₂))) fun t => prod _ _ (prod _ _ (b₁ t) (two t))
        (prod _ _ (b₁ t) (two t))) (iAD.add iE) fun t => ?_
      have x := (b₁ t).1
      have y := (b₂ t).1
      have z := (b₂ t).2
      have k : 0 ≤ p₁ t * p₂ t * (p₁ t * (1 - p₂ t) + p₂ t) :=
        mul_nonneg (mul_nonneg x y) (add_nonneg (mul_nonneg x (by linarith)) y)
      have := mul_nonneg (qpos t).le k
      nlinarith
    rw [e] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left le Bpos.le)
  have strict : (C - E) * (C - D) < A * B := by
    have C0 : 0 ≤ C := D0.trans DC
    have le : (C - E) * (C - D) ≤ C * (C - D) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    rcases C0.lt_or_eq with Cp | C0'
    · have Dp : 0 < D := by
        rcases D0.lt_or_eq with Dp | D0'
        · exact Dp
        have z : (fun t => q t * (p₁ t * p₁ t * p₂ t)) =ᵐ[μ] 0 :=
          (integral_eq_zero_iff_of_nonneg (fun t => mul_nonneg (qpos t).le
            (mul_nonneg (mul_nonneg (b₁ t).1 (b₁ t).1) (b₂ t).1)) iD).1 D0'.symm
        have : C = 0 := by
          rw [hC]
          refine integral_eq_zero_of_ae (z.mono fun t ht => ?_)
          have : p₁ t * p₁ t * p₂ t = 0 := (mul_eq_zero.1 ht).resolve_left (qpos t).ne'
          have : p₁ t * p₂ t = 0 := by
            rcases mul_eq_zero.1 this with h2 | h2
            · rw [mul_self_eq_zero.1 h2, zero_mul]
            · rw [h2, mul_zero]
          simp [this]
        linarith
      nlinarith [mul_pos Cp Dp]
    · have : (C - E) * (C - D) ≤ 0 := by rw [← C0'] at le ⊢; simpa using le
      exact this.trans_lt (mul_pos Apos Bpos)
  -- turn equity into a polynomial equation in u = π w₁ / w₂
  have eqn : ∀ y : ℝ, 0 < y → F1 r 1 1 w₁ w₂ y 1 p₁ p₂ = F2 r 1 1 w₁ w₂ y 1 p₁ p₂ →
      let u := y * w₁ / w₂
      w₂ * (u ^ 2 * A + u * (A + C - D) + (C - E))
        = w₁ * (u ^ 2 * (C - D) + u * (C + B - E) + B) := by
    intro y hy hF u
    have upos : 0 < u := by positivity
    have yu : y = u * w₂ / w₁ := by
      simp only [u]; field_simp
    have e1 : ∀ a b : ℝ, E1 1 1 w₁ w₂ y 1 a b = (1 - b + b * (u/(u+1))) / w₁ := by
      intro a b
      have : y * w₁ + w₂ ≠ 0 := by positivity
      simp [E1, bin, sum_range_succ, u]
      field_simp
    have e2 : ∀ a b : ℝ, E2 1 1 w₁ w₂ y 1 a b = (1 - a + a * (1/(u+1))) / w₂ := by
      intro a b
      have : y * w₁ + w₂ ≠ 0 := by positivity
      simp [E2, bin, sum_range_succ, u]
      field_simp
    have em : ∀ a b : ℝ, mean 1 1 w₁ w₂ y 1 a b = w₂ * (u * a + b) := by
      intro a b
      simp only [mean, u]; push_cast; field_simp
    have j1 : J1 r 1 1 w₁ w₂ y 1 p₁ p₂
        = w₂ / (w₁ * (u+1)) * (u ^ 2 * A + u * (A + C - D) + (C - E)) := by
      have i1 : Integrable (fun t => (u^2+u) * (q t * (p₁ t * p₁ t))) μ := iA.const_mul _
      have i2 : Integrable (fun t => (u+1) * (q t * (p₁ t * p₂ t))) μ := iC.const_mul _
      have i3 : Integrable (fun t => u * (q t * (p₁ t * p₁ t * p₂ t))) μ := iD.const_mul _
      have i4 : Integrable (fun t => (1:ℝ) * (q t * (p₁ t * p₂ t * p₂ t))) μ := iE.const_mul _
      have i12 : Integrable (fun t => (u^2+u) * (q t * (p₁ t * p₁ t))
          + (u+1) * (q t * (p₁ t * p₂ t))) μ := i1.add i2
      have i123 : Integrable (fun t => (u^2+u) * (q t * (p₁ t * p₁ t))
          + (u+1) * (q t * (p₁ t * p₂ t)) - u * (q t * (p₁ t * p₁ t * p₂ t))) μ := i12.sub i3
      have : u ^ 2 * A + u * (A + C - D) + (C - E)
          = ∫ t, ((u^2+u) * (q t * (p₁ t * p₁ t)) + (u+1) * (q t * (p₁ t * p₂ t))
            - u * (q t * (p₁ t * p₁ t * p₂ t)) - 1 * (q t * (p₁ t * p₂ t * p₂ t))) ∂μ := by
        rw [integral_sub i123 i4, integral_sub i12 i3, integral_add i1 i2,
          integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
          ← hA, ← hC, ← hD, ← hE]
        ring
      rw [this, ← integral_const_mul, J1, ← hμ]
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      have : u + 1 ≠ 0 := by positivity
      simp only [e1, em, hq]
      field_simp
      ring
    have j2 : J2 r 1 1 w₁ w₂ y 1 p₁ p₂
        = 1 / (u+1) * (u ^ 2 * (C - D) + u * (C + B - E) + B) := by
      have i1 : Integrable (fun t => (u^2+u) * (q t * (p₁ t * p₂ t))) μ := iC.const_mul _
      have i2 : Integrable (fun t => (u+1) * (q t * (p₂ t * p₂ t))) μ := iB.const_mul _
      have i3 : Integrable (fun t => u^2 * (q t * (p₁ t * p₁ t * p₂ t))) μ := iD.const_mul _
      have i4 : Integrable (fun t => u * (q t * (p₁ t * p₂ t * p₂ t))) μ := iE.const_mul _
      have i12 : Integrable (fun t => (u^2+u) * (q t * (p₁ t * p₂ t))
          + (u+1) * (q t * (p₂ t * p₂ t))) μ := i1.add i2
      have i123 : Integrable (fun t => (u^2+u) * (q t * (p₁ t * p₂ t))
          + (u+1) * (q t * (p₂ t * p₂ t)) - u^2 * (q t * (p₁ t * p₁ t * p₂ t))) μ := i12.sub i3
      have : u ^ 2 * (C - D) + u * (C + B - E) + B
          = ∫ t, ((u^2+u) * (q t * (p₁ t * p₂ t)) + (u+1) * (q t * (p₂ t * p₂ t))
            - u^2 * (q t * (p₁ t * p₁ t * p₂ t)) - u * (q t * (p₁ t * p₂ t * p₂ t))) ∂μ := by
        rw [integral_sub i123 i4, integral_sub i12 i3, integral_add i1 i2,
          integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
          ← hB, ← hC, ← hD, ← hE]
        ring
      rw [this, ← integral_const_mul, J2, ← hμ]
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      have : u + 1 ≠ 0 := by positivity
      simp only [e2, em, hq]
      field_simp
      ring
    -- the common factor is positive
    have Z : 0 < ∫ t in Ioi 0, Real.exp (-r * t) * mean 1 1 w₁ w₂ y 1 (p₁ t) (p₂ t) := by
      have : (∫ t in Ioi 0, Real.exp (-r * t) * mean 1 1 w₁ w₂ y 1 (p₁ t) (p₂ t))
          = (w₂ * u) * (∫ t, q t * p₁ t ∂μ) + w₂ * ∫ t, q t * p₂ t ∂μ := by
        have i1 : Integrable (fun t => (w₂*u) * (q t * p₁ t)) μ := (I _ m₁ b₁).const_mul _
        have i2 : Integrable (fun t => w₂ * (q t * p₂ t)) μ := (I _ m₂ b₂).const_mul _
        rw [← integral_const_mul, ← integral_const_mul, ← integral_add i1 i2]
        refine integral_congr_ae (ae_of_all _ fun t => ?_)
        simp only [em, hq]; ring
      rw [this]
      have l1 : A ≤ ∫ t, q t * p₁ t ∂μ := mono _ _ iA (I _ m₁ b₁) fun t =>
        mul_le_of_le_one_left (b₁ t).1 (b₁ t).2
      have l2 : B ≤ ∫ t, q t * p₂ t ∂μ := mono _ _ iB (I _ m₂ b₂) fun t =>
        mul_le_of_le_one_left (b₂ t).1 (b₂ t).2
      exact add_pos (mul_pos (mul_pos hw₂ upos) (Apos.trans_le l1)) (mul_pos hw₂ (Bpos.trans_le l2))
    rw [F1_eq, F2_eq] at hF
    have hJ := mul_left_cancel₀ (div_ne_zero (by positivity) Z.ne') hF
    rw [j1, j2] at hJ
    have : u + 1 ≠ 0 := by positivity
    field_simp at hJ
    linear_combination hJ
  have P := eqn π hπ h
  have Q := eqn π' hπ' h'
  set u := π * w₁ / w₂ with hu
  set v := π' * w₁ / w₂ with hv
  have upos : 0 < u := by positivity
  have vpos : 0 < v := by positivity
  have key : (v - u) * ((A * (C + B - E) - (A + C - D) * (C - D)) * (u * v)
      + (A * B - (C - E) * (C - D)) * (u + v)
      + ((A + C - D) * B - (C - E) * (C + B - E))) = 0 := by
    have : w₂ * ((v - u) * ((A * (C + B - E) - (A + C - D) * (C - D)) * (u * v)
        + (A * B - (C - E) * (C - D)) * (u + v)
        + ((A + C - D) * B - (C - E) * (C + B - E)))) = 0 := by
      linear_combination (u ^ 2 * (C - D) + u * (C + B - E) + B) * Q
        - (v ^ 2 * (C - D) + v * (C + B - E) + B) * P
    exact (mul_eq_zero.1 this).resolve_left hw₂.ne'
  have c2 : 0 ≤ A * (C + B - E) - (A + C - D) * (C - D) := by nlinarith [K1']
  have c1 : 0 < A * B - (C - E) * (C - D) := by linarith
  have c0 : 0 ≤ (A + C - D) * B - (C - E) * (C + B - E) := by nlinarith [K2']
  have pos : 0 < (A * (C + B - E) - (A + C - D) * (C - D)) * (u * v)
      + (A * B - (C - E) * (C - D)) * (u + v)
      + ((A + C - D) * B - (C - E) * (C + B - E)) := by
    have := mul_nonneg c2 (mul_nonneg upos.le vpos.le)
    have := mul_pos c1 (add_pos upos vpos)
    linarith
  have uv : v = u := by
    have := (mul_eq_zero.1 key).resolve_right pos.ne'
    linarith
  rw [hu, hv] at uv
  field_simp at uv
  exact uv.symm

end Tontine

#print axioms Tontine.two_prices_one_table
#print axioms Tontine.unique_one_one
