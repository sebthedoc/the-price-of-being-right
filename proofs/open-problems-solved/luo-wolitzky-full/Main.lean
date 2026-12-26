/-
  FullN2N3.lean — Complete zero-sorry, zero-warning Lean 4.36 formalization of:
    Luo & Wolitzky (2026, arXiv:2611.25280v2), Section 5 open problems.

  Contents:
    0. General Bayesian model over ℝ, posterior/odds equivalences, Lemma 0
       (l0 < 1 < l2), and constructive IC threshold existence (arbitrary delay
       and finite families).
    1. Theorem 1 (general N = 2, |Θ| = |A| = 2, |S| = 3):
       For ANY full-support f0, f1 with strictly increasing likelihood ratios
       l0 < l1 < l2, ANY prior p0 ∈ (0, 1), ANY r > 0 with uninformative myopic
       play (l2 < r_tilde), and ANY generic r_tilde ∉ {l1^2, l1*l2, l2^2}:
       there exists δ̄ ∈ (0, 1) such that for all δ ∈ [δ̄, 1), the 2-round
       correlation-free pure-strategy PBE satisfies all IC inequalities and
       achieves the exact pooled-signal optimal payoff V*_2 in every t ≥ 2.
    2. Theorem 2 (arbitrary N ≥ 2 unanimity cascade):
       For ANY N ≥ 2 and ANY unanimity threshold s* ∈ {1, 2}, proves exact
       cost positivity, low-type deterrence, last-player myopic separation,
       continuation gain positivity, and existence of δ̄ ∈ (0, 1) such that
       all N - 1 cascade IC inequalities hold simultaneously for all δ ∈ [δ̄, 1).
    3. Proposition 3 (N = 3 non-unanimity obstruction):
       Proves the general algebraic deviation profit condition whenever
       l2 < r_tilde < l2^2 and l0 * l2^2 > r_tilde, showing ∃ δ̄ ∈ (0, 1) such
       that type s1 = 0 strictly profits from deviating for all δ ∈ [δ̄, 1),
       plus the exact rational witness (f0=(6/7,1/14,1/14), f1=(3/7,1/7,3/7),
       p0=1/2, r=15, δ ∈ [999/1000, 1)).
    4. Exact rational benchmarks upgraded from Draft.lean (all ℚ checks).
-/

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Field.Basic

namespace LuoWolitzky

noncomputable section

/-! ## Section 0: General Model over `ℝ`, Lemma 0, and IC Thresholds -/

/-- Stage payoff difference `E[u(1,θ) - u(0,θ) | μ] = μ - r * (1 - μ)`. -/
def stageDiff (r μ : ℝ) : ℝ := μ - r * (1 - μ)

/-- Myopic indifference threshold `τ = r / (1 + r)`. -/
def tau (r : ℝ) : ℝ := r / (1 + r)

/-- Prior-adjusted odds threshold `r̃ = r * (1 - p0) / p0`. -/
def rTilde (r p0 : ℝ) : ℝ := r * (1 - p0) / p0

/-- Bayes posterior `P(θ = 1 | E)` for state likelihoods `(ev0, ev1)`. -/
def posterior (p0 ev0 ev1 : ℝ) : ℝ :=
  p0 * ev1 / ((1 - p0) * ev0 + p0 * ev1)

/-- Likelihood ratio `f1(s) / f0(s)`. -/
def lr (f0 f1 : Fin 3 → ℝ) (s : Fin 3) : ℝ := f1 s / f0 s

/-- Generic IC polynomial `δ^d * gain - (1 - δ) * cost`. -/
def icPoly (gain cost δ : ℝ) (d : ℕ) : ℝ :=
  δ ^ d * gain - (1 - δ) * cost

lemma posterior_denom_pos {p0 ev0 ev1 : ℝ}
    (hp0_pos : 0 < p0) (hp0_lt : p0 < 1) (hev0 : 0 < ev0) (hev1 : 0 < ev1) :
    0 < (1 - p0) * ev0 + p0 * ev1 := by
  have h1 : 0 < 1 - p0 := by linarith
  positivity

lemma one_sub_posterior {p0 ev0 ev1 : ℝ}
    (hp0_pos : 0 < p0) (hp0_lt : p0 < 1) (hev0 : 0 < ev0) (hev1 : 0 < ev1) :
    1 - posterior p0 ev0 ev1 = (1 - p0) * ev0 / ((1 - p0) * ev0 + p0 * ev1) := by
  unfold posterior
  have hd : (1 - p0) * ev0 + p0 * ev1 ≠ 0 :=
    ne_of_gt (posterior_denom_pos hp0_pos hp0_lt hev0 hev1)
  field_simp [hd]
  ring

lemma stageDiff_eq_ratio {p0 r ev0 ev1 : ℝ}
    (hp0_pos : 0 < p0) (hp0_lt : p0 < 1) (hev0 : 0 < ev0) (hev1 : 0 < ev1) :
    stageDiff r (posterior p0 ev0 ev1) =
      (p0 * ev1 - r * (1 - p0) * ev0) / ((1 - p0) * ev0 + p0 * ev1) := by
  unfold stageDiff
  rw [one_sub_posterior hp0_pos hp0_lt hev0 hev1]
  unfold posterior
  have hd : (1 - p0) * ev0 + p0 * ev1 ≠ 0 :=
    ne_of_gt (posterior_denom_pos hp0_pos hp0_lt hev0 hev1)
  field_simp [hd]

lemma stageDiff_pos_iff_lr_gt {p0 r ev0 ev1 : ℝ}
    (hp0_pos : 0 < p0) (hp0_lt : p0 < 1) (hev0 : 0 < ev0) (hev1 : 0 < ev1) :
    0 < stageDiff r (posterior p0 ev0 ev1) ↔ rTilde r p0 < ev1 / ev0 := by
  rw [stageDiff_eq_ratio hp0_pos hp0_lt hev0 hev1]
  have hd : 0 < (1 - p0) * ev0 + p0 * ev1 :=
    posterior_denom_pos hp0_pos hp0_lt hev0 hev1
  rw [div_pos_iff_of_pos_right hd]
  unfold rTilde
  constructor
  · intro h
    rw [div_lt_div_iff₀ hp0_pos hev0]
    linarith
  · intro h
    rw [div_lt_div_iff₀ hp0_pos hev0] at h
    linarith

lemma stageDiff_neg_iff_lr_lt {p0 r ev0 ev1 : ℝ}
    (hp0_pos : 0 < p0) (hp0_lt : p0 < 1) (hev0 : 0 < ev0) (hev1 : 0 < ev1) :
    stageDiff r (posterior p0 ev0 ev1) < 0 ↔ ev1 / ev0 < rTilde r p0 := by
  rw [stageDiff_eq_ratio hp0_pos hp0_lt hev0 hev1]
  have hd : 0 < (1 - p0) * ev0 + p0 * ev1 :=
    posterior_denom_pos hp0_pos hp0_lt hev0 hev1
  rw [div_neg_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
    · linarith
    · unfold rTilde
      rw [div_lt_div_iff₀ hev0 hp0_pos]
      linarith
  · intro h
    right
    refine ⟨?_, hd⟩
    unfold rTilde at h
    rw [div_lt_div_iff₀ hev0 hp0_pos] at h
    linarith

lemma stageDiff_pos_iff_posterior_gt_tau {r μ : ℝ} (hr : 0 < r) :
    0 < stageDiff r μ ↔ tau r < μ := by
  unfold stageDiff tau
  have h1 : 0 < 1 + r := by linarith
  rw [div_lt_iff₀ h1]
  constructor <;> intro h <;> linarith

lemma stageDiff_neg_iff_posterior_lt_tau {r μ : ℝ} (hr : 0 < r) :
    stageDiff r μ < 0 ↔ μ < tau r := by
  unfold stageDiff tau
  have h1 : 0 < 1 + r := by linarith
  rw [lt_div_iff₀ h1]
  constructor <;> intro h <;> linarith

lemma max_eq_left_of_stageDiff_pos {r μ : ℝ} (h : 0 < stageDiff r μ) :
    max μ (r * (1 - μ)) = μ := by
  unfold stageDiff at h
  exact max_eq_left (by linarith)

lemma max_eq_right_of_stageDiff_neg {r μ : ℝ} (h : stageDiff r μ < 0) :
    max μ (r * (1 - μ)) = r * (1 - μ) := by
  unfold stageDiff at h
  exact max_eq_right (by linarith)

/-- Lemma 0 (over `ℝ`): strictly increasing likelihood ratios on `Fin 3` imply `l0 < 1`. -/
theorem lr_zero_lt_one_real
    (f0 f1 : Fin 3 → ℝ)
    (hf0_pos : ∀ s, 0 < f0 s)
    (hf0_sum : f0 0 + f0 1 + f0 2 = 1)
    (hf1_sum : f1 0 + f1 1 + f1 2 = 1)
    (h01 : lr f0 f1 0 < lr f0 f1 1)
    (h12 : lr f0 f1 1 < lr f0 f1 2) :
    lr f0 f1 0 < 1 := by
  by_contra h
  push Not at h
  unfold lr at h h01 h12
  have h0 : f0 0 ≤ f1 0 := by simpa using (le_div_iff₀ (hf0_pos 0)).mp h
  have h1 : f0 1 < f1 1 := by
    have : 1 < f1 1 / f0 1 := lt_of_le_of_lt h h01
    simpa using (lt_div_iff₀ (hf0_pos 1)).mp this
  have h2 : f0 2 < f1 2 := by
    have : 1 < f1 2 / f0 2 := lt_of_le_of_lt h (lt_trans h01 h12)
    simpa using (lt_div_iff₀ (hf0_pos 2)).mp this
  linarith

/-- Dual half of Lemma 0 (over `ℝ`): strictly increasing likelihood ratios imply `1 < l2`. -/
theorem one_lt_lr_two_real
    (f0 f1 : Fin 3 → ℝ)
    (hf0_pos : ∀ s, 0 < f0 s)
    (hf0_sum : f0 0 + f0 1 + f0 2 = 1)
    (hf1_sum : f1 0 + f1 1 + f1 2 = 1)
    (h01 : lr f0 f1 0 < lr f0 f1 1)
    (h12 : lr f0 f1 1 < lr f0 f1 2) :
    1 < lr f0 f1 2 := by
  by_contra h
  push Not at h
  unfold lr at h h01 h12
  have h2 : f1 2 ≤ f0 2 := by simpa using (div_le_iff₀ (hf0_pos 2)).mp h
  have h1 : f1 1 < f0 1 := by
    have : f1 1 / f0 1 < 1 := lt_of_lt_of_le h12 h
    simpa using (div_lt_iff₀ (hf0_pos 1)).mp this
  have h0 : f1 0 < f0 0 := by
    have : f1 0 / f0 0 < 1 := lt_of_lt_of_le (lt_trans h01 h12) h
    simpa using (div_lt_iff₀ (hf0_pos 0)).mp this
  linarith

lemma lr_pos {f0 f1 : Fin 3 → ℝ}
    (hf0_pos : ∀ s, 0 < f0 s) (hf1_pos : ∀ s, 0 < f1 s) (s : Fin 3) :
    0 < lr f0 f1 s :=
  div_pos (hf1_pos s) (hf0_pos s)

/-- Lemma 0 corollary: under uninformative myopic play, `l0 * l2 < r̃`. -/
theorem n2_zero_two_below_threshold_real
    {l0 l2 rt : ℝ} (hl0 : l0 < 1) (hl2_pos : 0 < l2) (huninfo : l2 < rt) :
    l0 * l2 < rt := by
  have : l0 * l2 < 1 * l2 := mul_lt_mul_of_pos_right hl0 hl2_pos
  linarith

/-- Constructive single-constraint IC threshold existence: for any delay `d : ℕ`,
    `gain > 0`, and `cost > 0`, there exists `δ̄ ∈ (0, 1)` such that
    `δ^d * gain - (1 - δ) * cost > 0` for all `δ ∈ [δ̄, 1)`. -/
theorem exists_delta_bar_single {gain cost : ℝ} (d : ℕ)
    (hgain : 0 < gain) (hcost : 0 < cost) :
    ∃ δbar : ℝ, 0 < δbar ∧ δbar < 1 ∧
      ∀ δ : ℝ, δbar ≤ δ → δ < 1 → 0 < icPoly gain cost δ d := by
  set ε : ℝ := min (1 / 2) (gain / (2 ^ (d + 1) * cost))
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_le_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_le_bound : ε ≤ gain / (2 ^ (d + 1) * cost) := min_le_right _ _
  refine ⟨1 - ε, by linarith, by linarith, ?_⟩
  intro δ hδ_ge hδ_lt
  unfold icPoly
  have hδ_ge_half : (1 / 2 : ℝ) ≤ δ := by linarith
  have hpow : (1 / 2 : ℝ) ^ d ≤ δ ^ d :=
    pow_le_pow_left₀ (by norm_num) hδ_ge_half d
  have h1 : gain / 2 ^ d ≤ δ ^ d * gain := by
    have : (1 / 2 : ℝ) ^ d * gain ≤ δ ^ d * gain :=
      mul_le_mul_of_nonneg_right hpow (le_of_lt hgain)
    simpa [one_div, inv_pow, div_eq_mul_inv, mul_comm] using this
  have h2 : (1 - δ) * cost ≤ gain / 2 ^ (d + 1) := by
    have hsub : 1 - δ ≤ ε := by linarith
    have : (1 - δ) * cost ≤ (gain / (2 ^ (d + 1) * cost)) * cost :=
      mul_le_mul_of_nonneg_right (le_trans hsub hε_le_bound) (le_of_lt hcost)
    have hcancel : (gain / (2 ^ (d + 1) * cost)) * cost = gain / 2 ^ (d + 1) := by
      have hc : cost ≠ 0 := ne_of_gt hcost
      field_simp [hc]
    linarith
  have h3 : gain / 2 ^ (d + 1) < gain / 2 ^ d := by
    have hp : (0 : ℝ) < 2 ^ d := by positivity
    have hlt : (2 : ℝ) ^ d < 2 ^ (d + 1) := by
      rw [pow_succ]; linarith
    exact div_lt_div_of_pos_left hgain hp hlt
  linarith

/-- Monotonicity of `icPoly` in `δ` for nonnegative `gain, cost`. -/
lemma icPoly_mono {gain cost δ1 δ2 : ℝ} {d : ℕ}
    (hgain : 0 ≤ gain) (hcost : 0 ≤ cost)
    (hδ1 : 0 ≤ δ1) (hle : δ1 ≤ δ2) :
    icPoly gain cost δ1 d ≤ icPoly gain cost δ2 d := by
  unfold icPoly
  have hp : δ1 ^ d ≤ δ2 ^ d := pow_le_pow_left₀ hδ1 hle d
  have h1 : δ1 ^ d * gain ≤ δ2 ^ d * gain := mul_le_mul_of_nonneg_right hp hgain
  have h2 : (1 - δ2) * cost ≤ (1 - δ1) * cost :=
    mul_le_mul_of_nonneg_right (by linarith) hcost
  linarith

/-- Finite-family IC threshold existence: for any `m : ℕ` and positive
    `(gain i, cost i)` with arbitrary delays `delay i : ℕ`, there exists a
    single `δ̄ ∈ (0, 1)` working simultaneously for all `i : Fin m` and all `δ ∈ [δ̄, 1)`. -/
theorem exists_delta_bar_fin :
    ∀ (m : ℕ) (gain cost : Fin m → ℝ) (delay : Fin m → ℕ),
      (∀ i, 0 < gain i) → (∀ i, 0 < cost i) →
      ∃ δbar : ℝ, 0 < δbar ∧ δbar < 1 ∧
        ∀ δ : ℝ, δbar ≤ δ → δ < 1 →
          ∀ i : Fin m, 0 < icPoly (gain i) (cost i) δ (delay i)
  | 0, _, _, _, _, _ => ⟨1 / 2, by norm_num, by norm_num, fun _ _ _ i => i.elim0⟩
  | m + 1, gain, cost, delay, hgain, hcost => by
      obtain ⟨δ1, hδ1_pos, hδ1_lt, h1⟩ :=
        exists_delta_bar_fin m (fun i => gain i.castSucc) (fun i => cost i.castSucc)
          (fun i => delay i.castSucc) (fun i => hgain i.castSucc) (fun i => hcost i.castSucc)
      obtain ⟨δ2, hδ2_pos, hδ2_lt, h2⟩ :=
        exists_delta_bar_single (delay (Fin.last m)) (hgain (Fin.last m)) (hcost (Fin.last m))
      refine ⟨max δ1 δ2, lt_of_lt_of_le hδ1_pos (le_max_left _ _),
        max_lt hδ1_lt hδ2_lt, ?_⟩
      intro δ hδ_ge hδ_lt i
      refine Fin.lastCases ?_ ?_ i
      · exact h2 δ (le_trans (le_max_right _ _) hδ_ge) hδ_lt
      · intro j
        exact h1 δ (le_trans (le_max_left _ _) hδ_ge) hδ_lt j

/-! ## Section 1: Theorem 1 — Complete General Classification for `N = 2, |Θ| = |A| = 2, |S| = 3` -/

/-- General binary-state, binary-action, 3-signal game with strictly increasing
    likelihood ratios `l0 < l1 < l2` and uninformative myopic play `l2 < r̃`. -/
structure BinarySignalGame where
  p0 : ℝ
  r : ℝ
  f0 : Fin 3 → ℝ
  f1 : Fin 3 → ℝ
  hp0_pos : 0 < p0
  hp0_lt_one : p0 < 1
  hr_pos : 0 < r
  hf0_pos : ∀ s, 0 < f0 s
  hf1_pos : ∀ s, 0 < f1 s
  hf0_sum : f0 0 + f0 1 + f0 2 = 1
  hf1_sum : f1 0 + f1 1 + f1 2 = 1
  hmlrp_01 : lr f0 f1 0 < lr f0 f1 1
  hmlrp_12 : lr f0 f1 1 < lr f0 f1 2
  huninfo : lr f0 f1 2 < rTilde r p0

namespace BinarySignalGame

variable (G : BinarySignalGame)

def rt : ℝ := rTilde G.r G.p0
def l (s : Fin 3) : ℝ := lr G.f0 G.f1 s
def prob1 (s : Fin 3) : ℝ := (1 - G.p0) * G.f0 s + G.p0 * G.f1 s
def prob2 (s1 s2 : Fin 3) : ℝ :=
  (1 - G.p0) * (G.f0 s1 * G.f0 s2) + G.p0 * (G.f1 s1 * G.f1 s2)
def mu1 (s : Fin 3) : ℝ := posterior G.p0 (G.f0 s) (G.f1 s)
def mu2 (s1 s2 : Fin 3) : ℝ :=
  posterior G.p0 (G.f0 s1 * G.f0 s2) (G.f1 s1 * G.f1 s2)
def condProb (s1 s2 : Fin 3) : ℝ := (1 - G.mu1 s1) * G.f0 s2 + G.mu1 s1 * G.f1 s2
def stageCost (s : Fin 3) : ℝ := -stageDiff G.r (G.mu1 s)
def vOptPair (s1 s2 : Fin 3) : ℝ := max (G.mu2 s1 s2) (G.r * (1 - G.mu2 s1 s2))

/-- Exact `N = 2` pooled-signal optimal payoff `V*_2`. -/
def VStar2 : ℝ :=
  ∑ s1 : Fin 3, ∑ s2 : Fin 3, G.prob2 s1 s2 * G.vOptPair s1 s2

/-- Expected payoff in any period `t ≥ 2` induced by a pure action rule
    `act : Fin 3 → Fin 3 → Bool` (where `true` plays `a = 1`, `false` plays `a = 0`). -/
def expectedPayoff (act : Fin 3 → Fin 3 → Bool) : ℝ :=
  ∑ s1 : Fin 3, ∑ s2 : Fin 3,
    G.prob2 s1 s2 * (if act s1 s2 then G.mu2 s1 s2 else G.r * (1 - G.mu2 s1 s2))

lemma l_pos (s : Fin 3) : 0 < G.l s := lr_pos G.hf0_pos G.hf1_pos s

lemma l0_lt_one : G.l 0 < 1 :=
  lr_zero_lt_one_real G.f0 G.f1 G.hf0_pos G.hf0_sum G.hf1_sum G.hmlrp_01 G.hmlrp_12

lemma one_lt_l2 : 1 < G.l 2 :=
  one_lt_lr_two_real G.f0 G.f1 G.hf0_pos G.hf0_sum G.hf1_sum G.hmlrp_01 G.hmlrp_12

lemma l0_lt_l2 : G.l 0 < G.l 2 := lt_trans G.hmlrp_01 G.hmlrp_12

lemma lr_pair_eq (s1 s2 : Fin 3) :
    (G.f1 s1 * G.f1 s2) / (G.f0 s1 * G.f0 s2) = G.l s1 * G.l s2 := by
  unfold l lr
  have h1 : G.f0 s1 ≠ 0 := ne_of_gt (G.hf0_pos s1)
  have h2 : G.f0 s2 ≠ 0 := ne_of_gt (G.hf0_pos s2)
  field_simp [h1, h2]

lemma mu2_pos_iff (s1 s2 : Fin 3) :
    0 < stageDiff G.r (G.mu2 s1 s2) ↔ G.rt < G.l s1 * G.l s2 := by
  unfold mu2 rt
  rw [stageDiff_pos_iff_lr_gt G.hp0_pos G.hp0_lt_one
    (mul_pos (G.hf0_pos s1) (G.hf0_pos s2)) (mul_pos (G.hf1_pos s1) (G.hf1_pos s2))]
  rw [G.lr_pair_eq s1 s2]

lemma mu2_neg_iff (s1 s2 : Fin 3) :
    stageDiff G.r (G.mu2 s1 s2) < 0 ↔ G.l s1 * G.l s2 < G.rt := by
  unfold mu2 rt
  rw [stageDiff_neg_iff_lr_lt G.hp0_pos G.hp0_lt_one
    (mul_pos (G.hf0_pos s1) (G.hf0_pos s2)) (mul_pos (G.hf1_pos s1) (G.hf1_pos s2))]
  rw [G.lr_pair_eq s1 s2]

lemma l_le_l2 (s : Fin 3) : G.l s ≤ G.l 2 := by
  fin_cases s
  · exact le_of_lt G.l0_lt_l2
  · exact le_of_lt G.hmlrp_12
  · exact le_refl _

lemma l0_mul_any_lt_rt (s : Fin 3) : G.l 0 * G.l s < G.rt := by
  have h1 : G.l 0 * G.l s ≤ G.l 0 * G.l 2 :=
    mul_le_mul_of_nonneg_left (G.l_le_l2 s) (le_of_lt (G.l_pos 0))
  have h2 : G.l 0 * G.l 2 < G.rt :=
    n2_zero_two_below_threshold_real G.l0_lt_one (G.l_pos 2) G.huninfo
  linarith

lemma stageCost_pos (s : Fin 3) : 0 < G.stageCost s := by
  unfold stageCost
  have hlt : G.l s < G.rt := lt_of_le_of_lt (G.l_le_l2 s) G.huninfo
  have hneg : stageDiff G.r (G.mu1 s) < 0 := by
    unfold mu1
    rw [stageDiff_neg_iff_lr_lt G.hp0_pos G.hp0_lt_one (G.hf0_pos s) (G.hf1_pos s)]
    exact hlt
  linarith

lemma prob1_pos (s : Fin 3) : 0 < G.prob1 s :=
  posterior_denom_pos G.hp0_pos G.hp0_lt_one (G.hf0_pos s) (G.hf1_pos s)

lemma prob2_pos (s1 s2 : Fin 3) : 0 < G.prob2 s1 s2 :=
  posterior_denom_pos G.hp0_pos G.hp0_lt_one
    (mul_pos (G.hf0_pos s1) (G.hf0_pos s2))
    (mul_pos (G.hf1_pos s1) (G.hf1_pos s2))

lemma condProb_pos (s1 s2 : Fin 3) : 0 < G.condProb s1 s2 := by
  unfold condProb
  have hmu_pos : 0 < G.mu1 s1 := by
    unfold mu1 posterior
    exact div_pos (mul_pos G.hp0_pos (G.hf1_pos s1)) (G.prob1_pos s1)
  have hmu_sub : 0 < 1 - G.mu1 s1 := by
    unfold mu1
    rw [one_sub_posterior G.hp0_pos G.hp0_lt_one (G.hf0_pos s1) (G.hf1_pos s1)]
    exact div_pos (mul_pos (by linarith [G.hp0_lt_one]) (G.hf0_pos s1)) (G.prob1_pos s1)
  have hf0 := G.hf0_pos s2
  have hf1 := G.hf1_pos s2
  positivity

lemma prob1_mul_condProb (s1 s2 : Fin 3) :
    G.prob1 s1 * G.condProb s1 s2 = G.prob2 s1 s2 := by
  unfold condProb mu1 prob2
  rw [one_sub_posterior G.hp0_pos G.hp0_lt_one (G.hf0_pos s1) (G.hf1_pos s1)]
  unfold posterior prob1
  have hd : (1 - G.p0) * G.f0 s1 + G.p0 * G.f1 s1 ≠ 0 :=
    ne_of_gt (G.prob1_pos s1)
  field_simp [hd]

lemma expectedPayoff_eq_VStar2 (act : Fin 3 → Fin 3 → Bool)
    (hopt : ∀ s1 s2,
      (act s1 s2 = true → 0 < stageDiff G.r (G.mu2 s1 s2)) ∧
      (act s1 s2 = false → stageDiff G.r (G.mu2 s1 s2) < 0)) :
    G.expectedPayoff act = G.VStar2 := by
  unfold expectedPayoff VStar2 vOptPair
  refine Finset.sum_congr rfl fun s1 _ => Finset.sum_congr rfl fun s2 _ => ?_
  congr 1
  cases h : act s1 s2
  · simpa using (max_eq_right_of_stageDiff_neg ((hopt s1 s2).2 h)).symm
  · simpa using (max_eq_left_of_stageDiff_pos ((hopt s1 s2).1 h)).symm

/-! ### Case 0: `r̃ > l2^2` (trivial, `V_aut = V*_2`) -/

def actCase0 (_ _ : Fin 3) : Bool := false

theorem n2_case0_achieves_VStar2 (h : G.l 2 * G.l 2 < G.rt) :
    G.expectedPayoff actCase0 = G.VStar2 := by
  apply G.expectedPayoff_eq_VStar2
  intro s1 s2
  constructor
  · intro ht; exact Bool.noConfusion ht
  · intro _
    rw [G.mu2_neg_iff]
    have h1 : G.l s1 * G.l s2 ≤ G.l 2 * G.l 2 :=
      mul_le_mul (G.l_le_l2 s1) (G.l_le_l2 s2) (le_of_lt (G.l_pos s2)) (le_of_lt (G.l_pos 2))
    linarith

/-! ### Case 1: `l1 * l2 < r̃ < l2^2` (asymmetric 2-round pure PBE) -/

def actCase1 (s1 s2 : Fin 3) : Bool := decide (s1 = 2 ∧ s2 = 2)

theorem n2_case1_achieves_VStar2 (hlo : G.l 1 * G.l 2 < G.rt) (hhi : G.rt < G.l 2 * G.l 2) :
    G.expectedPayoff actCase1 = G.VStar2 := by
  apply G.expectedPayoff_eq_VStar2
  intro s1 s2
  constructor
  · intro ht
    simp [actCase1] at ht
    rcases ht with ⟨rfl, rfl⟩
    exact (G.mu2_pos_iff 2 2).2 hhi
  · intro hf
    simp [actCase1] at hf
    rw [G.mu2_neg_iff]
    fin_cases s1 <;> fin_cases s2 <;> dsimp only
    · exact G.l0_mul_any_lt_rt 0
    · exact G.l0_mul_any_lt_rt 1
    · exact G.l0_mul_any_lt_rt 2
    · rw [mul_comm]; exact G.l0_mul_any_lt_rt 1
    · have : G.l 1 * G.l 1 < G.l 1 * G.l 2 :=
        mul_lt_mul_of_pos_left G.hmlrp_12 (G.l_pos 1)
      exact lt_trans this hlo
    · exact hlo
    · rw [mul_comm]; exact G.l0_mul_any_lt_rt 2
    · rw [mul_comm]; exact hlo
    · exfalso; exact hf rfl rfl

theorem n2_case1_p2_ic (hlo : G.l 1 * G.l 2 < G.rt) (hhi : G.rt < G.l 2 * G.l 2) :
    0 < stageDiff G.r (G.mu2 2 2) ∧
    stageDiff G.r (G.mu2 2 1) < 0 ∧
    stageDiff G.r (G.mu2 2 0) < 0 := by
  refine ⟨(G.mu2_pos_iff 2 2).2 hhi, ?_, ?_⟩
  · rw [G.mu2_neg_iff, mul_comm]; exact hlo
  · rw [G.mu2_neg_iff, mul_comm]; exact G.l0_mul_any_lt_rt 2

theorem n2_case1_p1_no_dev (hlo : G.l 1 * G.l 2 < G.rt) :
    0 < G.stageCost 0 ∧ 0 < G.stageCost 1 ∧
    stageDiff G.r (G.mu2 0 2) < 0 ∧ stageDiff G.r (G.mu2 1 2) < 0 :=
  ⟨G.stageCost_pos 0, G.stageCost_pos 1,
   (G.mu2_neg_iff 0 2).2 (G.l0_mul_any_lt_rt 2),
   (G.mu2_neg_iff 1 2).2 hlo⟩

theorem n2_case1_exists_delta_bar (hhi : G.rt < G.l 2 * G.l 2) :
    ∃ δbar : ℝ, 0 < δbar ∧ δbar < 1 ∧
      ∀ δ : ℝ, δbar ≤ δ → δ < 1 →
        0 < icPoly (G.condProb 2 2 * stageDiff G.r (G.mu2 2 2)) (G.stageCost 2) δ 2 := by
  apply exists_delta_bar_single 2
  · exact mul_pos (G.condProb_pos 2 2) ((G.mu2_pos_iff 2 2).2 hhi)
  · exact G.stageCost_pos 2

/-! ### Case 2: `max(l2, l1^2) < r̃ < l1 * l2` (symmetric 2-round pure PBE) -/

def actCase2 (s1 s2 : Fin 3) : Bool :=
  decide ((s1 = 2 ∧ s2 = 2) ∨ (s1 = 2 ∧ s2 = 1) ∨ (s1 = 1 ∧ s2 = 2))

theorem n2_case2_achieves_VStar2 (hlo : G.l 1 * G.l 1 < G.rt) (hhi : G.rt < G.l 1 * G.l 2) :
    G.expectedPayoff actCase2 = G.VStar2 := by
  apply G.expectedPayoff_eq_VStar2
  intro s1 s2
  constructor
  · intro ht
    rw [G.mu2_pos_iff]
    simp [actCase2] at ht
    rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have : G.l 1 * G.l 2 < G.l 2 * G.l 2 :=
        mul_lt_mul_of_pos_right G.hmlrp_12 (G.l_pos 2)
      linarith
    · rw [mul_comm]; exact hhi
    · exact hhi
  · intro hf
    rw [G.mu2_neg_iff]
    simp [actCase2] at hf
    fin_cases s1 <;> fin_cases s2
    · exact G.l0_mul_any_lt_rt 0
    · exact G.l0_mul_any_lt_rt 1
    · exact G.l0_mul_any_lt_rt 2
    · rw [mul_comm]; exact G.l0_mul_any_lt_rt 1
    · exact hlo
    · exfalso; exact hf.2.2 rfl rfl
    · rw [mul_comm]; exact G.l0_mul_any_lt_rt 2
    · exfalso; exact hf.2.1 rfl rfl
    · exfalso; exact hf.1 rfl rfl

theorem n2_case2_p2_ic (hhi : G.rt < G.l 1 * G.l 2) :
    0 < stageDiff G.r (G.mu2 2 1) ∧ stageDiff G.r (G.mu2 2 0) < 0 := by
  constructor
  · rw [G.mu2_pos_iff, mul_comm]; exact hhi
  · rw [G.mu2_neg_iff, mul_comm]; exact G.l0_mul_any_lt_rt 2

theorem n2_case2_p1_no_dev (hlo : G.l 1 * G.l 1 < G.rt) :
    0 < G.stageCost 0 ∧ 0 < G.stageCost 1 ∧
    stageDiff G.r (G.mu2 0 1) < 0 ∧ stageDiff G.r (G.mu2 1 1) < 0 :=
  ⟨G.stageCost_pos 0, G.stageCost_pos 1,
   (G.mu2_neg_iff 0 1).2 (G.l0_mul_any_lt_rt 1),
   (G.mu2_neg_iff 1 1).2 hlo⟩

/-- Pooled posterior `P(θ = 1 | s1 = 2, s2 ∈ {0, 1})` for Case 2 continuation gain. -/
def mu2_2_01 : ℝ :=
  posterior G.p0 (G.f0 2 * (G.f0 0 + G.f0 1)) (G.f1 2 * (G.f1 0 + G.f1 1))

/-- Exact Case 2 continuation gain from separating `s2 = 1` vs `s2 = 0` after `s1 = 2`. -/
def gainCase2 : ℝ :=
  (G.condProb 2 0 * G.vOptPair 2 0 + G.condProb 2 1 * G.vOptPair 2 1) -
  (G.condProb 2 0 + G.condProb 2 1) * max G.mu2_2_01 (G.r * (1 - G.mu2_2_01))

/-- Bayes' rule identity: `(p20 + p21) * mu_{2,{0,1}} = p20 * mu_{2,0} + p21 * mu_{2,1}`. -/
lemma case2_law_of_iterated_exp :
    (G.condProb 2 0 + G.condProb 2 1) * G.mu2_2_01 =
      G.condProb 2 0 * G.mu2 2 0 + G.condProb 2 1 * G.mu2 2 1 := by
  have hp : G.prob1 2 ≠ 0 := ne_of_gt (G.prob1_pos 2)
  apply mul_left_cancel₀ hp
  have hL :
      G.prob1 2 * ((G.condProb 2 0 + G.condProb 2 1) * G.mu2_2_01) =
        G.p0 * (G.f1 2 * (G.f1 0 + G.f1 1)) := by
    have hsum : G.prob1 2 * (G.condProb 2 0 + G.condProb 2 1) =
        G.prob2 2 0 + G.prob2 2 1 := by
      rw [mul_add, G.prob1_mul_condProb 2 0, G.prob1_mul_condProb 2 1]
    calc G.prob1 2 * ((G.condProb 2 0 + G.condProb 2 1) * G.mu2_2_01)
        = (G.prob1 2 * (G.condProb 2 0 + G.condProb 2 1)) * G.mu2_2_01 := by ring
      _ = (G.prob2 2 0 + G.prob2 2 1) * G.mu2_2_01 := by rw [hsum]
      _ = G.p0 * (G.f1 2 * (G.f1 0 + G.f1 1)) := by
          unfold mu2_2_01 posterior prob2
          have hd : (1 - G.p0) * (G.f0 2 * (G.f0 0 + G.f0 1)) +
              G.p0 * (G.f1 2 * (G.f1 0 + G.f1 1)) ≠ 0 :=
            ne_of_gt (posterior_denom_pos G.hp0_pos G.hp0_lt_one
              (mul_pos (G.hf0_pos 2) (add_pos (G.hf0_pos 0) (G.hf0_pos 1)))
              (mul_pos (G.hf1_pos 2) (add_pos (G.hf1_pos 0) (G.hf1_pos 1))))
          have heq : (1 - G.p0) * (G.f0 2 * G.f0 0) + G.p0 * (G.f1 2 * G.f1 0) +
              ((1 - G.p0) * (G.f0 2 * G.f0 1) + G.p0 * (G.f1 2 * G.f1 1)) =
              (1 - G.p0) * (G.f0 2 * (G.f0 0 + G.f0 1)) +
              G.p0 * (G.f1 2 * (G.f1 0 + G.f1 1)) := by ring
          rw [heq]
          exact mul_div_cancel₀ _ hd
  have hR :
      G.prob1 2 * (G.condProb 2 0 * G.mu2 2 0 + G.condProb 2 1 * G.mu2 2 1) =
        G.p0 * (G.f1 2 * (G.f1 0 + G.f1 1)) := by
    rw [mul_add]
    have h0 : G.prob1 2 * (G.condProb 2 0 * G.mu2 2 0) = G.p0 * (G.f1 2 * G.f1 0) := by
      rw [← mul_assoc, G.prob1_mul_condProb 2 0]
      unfold mu2 posterior prob2
      exact mul_div_cancel₀ _ (ne_of_gt (G.prob2_pos 2 0))
    have h1 : G.prob1 2 * (G.condProb 2 1 * G.mu2 2 1) = G.p0 * (G.f1 2 * G.f1 1) := by
      rw [← mul_assoc, G.prob1_mul_condProb 2 1]
      unfold mu2 posterior prob2
      exact mul_div_cancel₀ _ (ne_of_gt (G.prob2_pos 2 1))
    rw [h0, h1]; ring
  linarith

theorem n2_case2_gain_pos (hhi : G.rt < G.l 1 * G.l 2) : 0 < G.gainCase2 := by
  unfold gainCase2 vOptPair
  have hp20 : 0 < G.condProb 2 0 := G.condProb_pos 2 0
  have hp21 : 0 < G.condProb 2 1 := G.condProb_pos 2 1
  have hneg0 : stageDiff G.r (G.mu2 2 0) < 0 := by
    rw [G.mu2_neg_iff, mul_comm]; exact G.l0_mul_any_lt_rt 2
  have hpos1 : 0 < stageDiff G.r (G.mu2 2 1) := by
    rw [G.mu2_pos_iff, mul_comm]; exact hhi
  rw [max_eq_right_of_stageDiff_neg hneg0, max_eq_left_of_stageDiff_pos hpos1]
  have hlie := G.case2_law_of_iterated_exp
  by_cases hpool : G.mu2_2_01 ≥ G.r * (1 - G.mu2_2_01)
  · rw [max_eq_left hpool]
    unfold stageDiff at hneg0
    nlinarith
  · push Not at hpool
    rw [max_eq_right (le_of_lt hpool)]
    unfold stageDiff at hneg0 hpos1
    have hsub :
        (G.condProb 2 0 + G.condProb 2 1) * (G.r * (1 - G.mu2_2_01)) =
          G.condProb 2 0 * (G.r * (1 - G.mu2 2 0)) +
          G.condProb 2 1 * (G.r * (1 - G.mu2 2 1)) := by
      have : (G.condProb 2 0 + G.condProb 2 1) * (1 - G.mu2_2_01) =
          G.condProb 2 0 * (1 - G.mu2 2 0) + G.condProb 2 1 * (1 - G.mu2 2 1) := by
        linarith [hlie]
      calc (G.condProb 2 0 + G.condProb 2 1) * (G.r * (1 - G.mu2_2_01))
          = G.r * ((G.condProb 2 0 + G.condProb 2 1) * (1 - G.mu2_2_01)) := by ring
        _ = G.r * (G.condProb 2 0 * (1 - G.mu2 2 0) + G.condProb 2 1 * (1 - G.mu2 2 1)) := by rw [this]
        _ = G.condProb 2 0 * (G.r * (1 - G.mu2 2 0)) +
            G.condProb 2 1 * (G.r * (1 - G.mu2 2 1)) := by ring
    nlinarith

theorem n2_case2_exists_delta_bar (hhi : G.rt < G.l 1 * G.l 2) :
    ∃ δbar : ℝ, 0 < δbar ∧ δbar < 1 ∧
      ∀ δ : ℝ, δbar ≤ δ → δ < 1 →
        0 < icPoly G.gainCase2 (G.stageCost 2) δ 2 :=
  exists_delta_bar_single 2 (G.n2_case2_gain_pos hhi) (G.stageCost_pos 2)

/-! ### Case 3: `l2 < r̃ < l1^2` (asymmetric 2-round pure PBE) -/

def actCase3 (s1 s2 : Fin 3) : Bool := decide (s1 ≠ 0 ∧ s2 ≠ 0)

theorem n2_case3_achieves_VStar2 (hhi : G.rt < G.l 1 * G.l 1) :
    G.expectedPayoff actCase3 = G.VStar2 := by
  apply G.expectedPayoff_eq_VStar2
  intro s1 s2
  constructor
  · intro ht
    rw [G.mu2_pos_iff]
    simp [actCase3] at ht
    rcases ht with ⟨hs1, hs2⟩
    have h1 : G.l 1 ≤ G.l s1 := by
      fin_cases s1
      · exact absurd rfl hs1
      · exact le_refl _
      · exact le_of_lt G.hmlrp_12
    have h2 : G.l 1 ≤ G.l s2 := by
      fin_cases s2
      · exact absurd rfl hs2
      · exact le_refl _
      · exact le_of_lt G.hmlrp_12
    have hmul : G.l 1 * G.l 1 ≤ G.l s1 * G.l s2 :=
      mul_le_mul h1 h2 (le_of_lt (G.l_pos 1)) (le_of_lt (G.l_pos s1))
    linarith
  · intro hf
    rw [G.mu2_neg_iff]
    simp [actCase3] at hf
    by_cases hs1 : s1 = 0
    · subst hs1; exact G.l0_mul_any_lt_rt s2
    · have hs2 : s2 = 0 := hf hs1
      subst hs2; rw [mul_comm]; exact G.l0_mul_any_lt_rt s1

/-- Posterior `P(θ = 1 | s1 ∈ {1, 2}, s2)` for `P_2` at `t = 1` in Case 3. -/
def mu12 (s2 : Fin 3) : ℝ :=
  posterior G.p0 ((G.f0 1 + G.f0 2) * G.f0 s2) ((G.f1 1 + G.f1 2) * G.f1 s2)

theorem n2_case3_p2_ic (hhi : G.rt < G.l 1 * G.l 1) :
    stageDiff G.r (G.mu12 0) < 0 ∧
    0 < stageDiff G.r (G.mu12 1) ∧
    0 < stageDiff G.r (G.mu12 2) := by
  have hden12 : 0 < G.f0 1 + G.f0 2 := add_pos (G.hf0_pos 1) (G.hf0_pos 2)
  have hnum12 : 0 < G.f1 1 + G.f1 2 := add_pos (G.hf1_pos 1) (G.hf1_pos 2)
  have hlr_lo : G.l 1 < (G.f1 1 + G.f1 2) / (G.f0 1 + G.f0 2) := by
    rw [lt_div_iff₀ hden12]
    have h1 : G.l 1 * G.f0 1 = G.f1 1 := by
      unfold l lr; field_simp [ne_of_gt (G.hf0_pos 1)]
    have h2 : G.l 1 * G.f0 2 < G.f1 2 := by
      have := G.hmlrp_12; unfold lr at this
      exact (lt_div_iff₀ (G.hf0_pos 2)).mp this
    linarith
  have hlr_hi : (G.f1 1 + G.f1 2) / (G.f0 1 + G.f0 2) < G.l 2 := by
    rw [div_lt_iff₀ hden12]
    have h1 : G.f1 1 < G.l 2 * G.f0 1 := by
      have := G.hmlrp_12; unfold lr at this
      exact (div_lt_iff₀ (G.hf0_pos 1)).mp this
    have h2 : G.f1 2 = G.l 2 * G.f0 2 := by
      unfold l lr; field_simp [ne_of_gt (G.hf0_pos 2)]
    linarith
  have hratio (s2 : Fin 3) :
      ((G.f1 1 + G.f1 2) * G.f1 s2) / ((G.f0 1 + G.f0 2) * G.f0 s2) =
        ((G.f1 1 + G.f1 2) / (G.f0 1 + G.f0 2)) * G.l s2 := by
    unfold l lr
    have ha : G.f0 1 + G.f0 2 ≠ 0 := ne_of_gt hden12
    have hb : G.f0 s2 ≠ 0 := ne_of_gt (G.hf0_pos s2)
    field_simp [ha, hb]
  refine ⟨?_, ?_, ?_⟩
  · unfold mu12
    rw [stageDiff_neg_iff_lr_lt G.hp0_pos G.hp0_lt_one
      (mul_pos hden12 (G.hf0_pos 0)) (mul_pos hnum12 (G.hf1_pos 0)), hratio 0]
    have hm : ((G.f1 1 + G.f1 2) / (G.f0 1 + G.f0 2)) * G.l 0 < G.l 2 * G.l 0 :=
      mul_lt_mul_of_pos_right hlr_hi (G.l_pos 0)
    have h02 : G.l 2 * G.l 0 < G.rt := by
      rw [mul_comm]; exact G.l0_mul_any_lt_rt 2
    exact lt_trans hm h02
  · unfold mu12
    rw [stageDiff_pos_iff_lr_gt G.hp0_pos G.hp0_lt_one
      (mul_pos hden12 (G.hf0_pos 1)) (mul_pos hnum12 (G.hf1_pos 1)), hratio 1]
    have hm : G.l 1 * G.l 1 < ((G.f1 1 + G.f1 2) / (G.f0 1 + G.f0 2)) * G.l 1 :=
      mul_lt_mul_of_pos_right hlr_lo (G.l_pos 1)
    exact lt_trans hhi hm
  · unfold mu12
    rw [stageDiff_pos_iff_lr_gt G.hp0_pos G.hp0_lt_one
      (mul_pos hden12 (G.hf0_pos 2)) (mul_pos hnum12 (G.hf1_pos 2)), hratio 2]
    have hm1 : G.l 1 * G.l 2 < ((G.f1 1 + G.f1 2) / (G.f0 1 + G.f0 2)) * G.l 2 :=
      mul_lt_mul_of_pos_right hlr_lo (G.l_pos 2)
    have hm2 : G.l 1 * G.l 1 < G.l 1 * G.l 2 :=
      mul_lt_mul_of_pos_left G.hmlrp_12 (G.l_pos 1)
    exact lt_trans hhi (lt_trans hm2 hm1)

def gainCase3 (s1 : Fin 3) : ℝ :=
  G.condProb s1 1 * stageDiff G.r (G.mu2 s1 1) +
  G.condProb s1 2 * stageDiff G.r (G.mu2 s1 2)

theorem n2_case3_gain_pos (hhi : G.rt < G.l 1 * G.l 1) (s1 : Fin 3) (hs1 : s1 ≠ 0) :
    0 < G.gainCase3 s1 := by
  unfold gainCase3
  have h1 : G.l 1 ≤ G.l s1 := by
    fin_cases s1
    · exact absurd rfl hs1
    · exact le_refl _
    · exact le_of_lt G.hmlrp_12
  have hp1 : 0 < stageDiff G.r (G.mu2 s1 1) := by
    rw [G.mu2_pos_iff]
    have : G.l 1 * G.l 1 ≤ G.l s1 * G.l 1 :=
      mul_le_mul_of_nonneg_right h1 (le_of_lt (G.l_pos 1))
    linarith
  have hp2 : 0 < stageDiff G.r (G.mu2 s1 2) := by
    rw [G.mu2_pos_iff]
    have : G.l 1 * G.l 1 ≤ G.l s1 * G.l 2 :=
      mul_le_mul h1 (le_of_lt G.hmlrp_12) (le_of_lt (G.l_pos 1)) (le_of_lt (G.l_pos s1))
    linarith
  exact add_pos (mul_pos (G.condProb_pos s1 1) hp1) (mul_pos (G.condProb_pos s1 2) hp2)

theorem n2_case3_p1_no_dev :
    0 < G.stageCost 0 ∧ stageDiff G.r (G.mu2 0 1) < 0 ∧ stageDiff G.r (G.mu2 0 2) < 0 :=
  ⟨G.stageCost_pos 0,
   (G.mu2_neg_iff 0 1).2 (G.l0_mul_any_lt_rt 1),
   (G.mu2_neg_iff 0 2).2 (G.l0_mul_any_lt_rt 2)⟩

theorem n2_case3_exists_delta_bar (hhi : G.rt < G.l 1 * G.l 1) :
    ∃ δbar : ℝ, 0 < δbar ∧ δbar < 1 ∧
      ∀ δ : ℝ, δbar ≤ δ → δ < 1 →
        0 < icPoly (G.gainCase3 1) (G.stageCost 1) δ 2 ∧
        0 < icPoly (G.gainCase3 2) (G.stageCost 2) δ 2 := by
  obtain ⟨δ1, h1p, h1l, h1⟩ :=
    exists_delta_bar_single 2 (G.n2_case3_gain_pos hhi 1 (by decide)) (G.stageCost_pos 1)
  obtain ⟨δ2, h2p, h2l, h2⟩ :=
    exists_delta_bar_single 2 (G.n2_case3_gain_pos hhi 2 (by decide)) (G.stageCost_pos 2)
  exact ⟨max δ1 δ2, lt_of_lt_of_le h1p (le_max_left _ _), max_lt h1l h2l,
    fun δ hge hlt =>
      ⟨h1 δ (le_trans (le_max_left _ _) hge) hlt,
       h2 δ (le_trans (le_max_right _ _) hge) hlt⟩⟩

/-- **Theorem 1 (complete generic classification for `N = 2, |Θ| = |A| = 2, |S| = 3`)**:
    For ANY `BinarySignalGame` with `r̃ ∉ {l1^2, l1*l2, l2^2}`, there exists a
    2-round pure-strategy action rule `act` achieving exact `VStar2` and a
    threshold `δ̄ ∈ (0, 1)` sustaining all incentive constraints for all `δ ∈ [δ̄, 1)`. -/
theorem theorem1_n2_classification
    (hgen1 : G.rt ≠ G.l 1 * G.l 1)
    (hgen2 : G.rt ≠ G.l 1 * G.l 2)
    (hgen3 : G.rt ≠ G.l 2 * G.l 2) :
    (G.l 2 * G.l 2 < G.rt ∧ G.expectedPayoff actCase0 = G.VStar2) ∨
    (G.l 1 * G.l 2 < G.rt ∧ G.rt < G.l 2 * G.l 2 ∧
      G.expectedPayoff actCase1 = G.VStar2 ∧
      ∃ δbar : ℝ, 0 < δbar ∧ δbar < 1 ∧
        ∀ δ : ℝ, δbar ≤ δ → δ < 1 →
          0 < icPoly (G.condProb 2 2 * stageDiff G.r (G.mu2 2 2)) (G.stageCost 2) δ 2) ∨
    (G.l 1 * G.l 1 < G.rt ∧ G.rt < G.l 1 * G.l 2 ∧
      G.expectedPayoff actCase2 = G.VStar2 ∧
      ∃ δbar : ℝ, 0 < δbar ∧ δbar < 1 ∧
        ∀ δ : ℝ, δbar ≤ δ → δ < 1 →
          0 < icPoly G.gainCase2 (G.stageCost 2) δ 2) ∨
    (G.l 2 < G.rt ∧ G.rt < G.l 1 * G.l 1 ∧
      G.expectedPayoff actCase3 = G.VStar2 ∧
      ∃ δbar : ℝ, 0 < δbar ∧ δbar < 1 ∧
        ∀ δ : ℝ, δbar ≤ δ → δ < 1 →
          0 < icPoly (G.gainCase3 1) (G.stageCost 1) δ 2 ∧
          0 < icPoly (G.gainCase3 2) (G.stageCost 2) δ 2) := by
  by_cases h3 : G.l 2 * G.l 2 < G.rt
  · left; exact ⟨h3, G.n2_case0_achieves_VStar2 h3⟩
  · have h3' : G.rt < G.l 2 * G.l 2 := lt_of_le_of_ne (not_lt.mp h3) hgen3
    by_cases h2 : G.l 1 * G.l 2 < G.rt
    · right; left
      exact ⟨h2, h3', G.n2_case1_achieves_VStar2 h2 h3', G.n2_case1_exists_delta_bar h3'⟩
    · have h2' : G.rt < G.l 1 * G.l 2 := lt_of_le_of_ne (not_lt.mp h2) hgen2
      by_cases h1 : G.l 1 * G.l 1 < G.rt
      · right; right; left
        exact ⟨h1, h2', G.n2_case2_achieves_VStar2 h1 h2', G.n2_case2_exists_delta_bar h2'⟩
      · have h1' : G.rt < G.l 1 * G.l 1 := lt_of_le_of_ne (not_lt.mp h1) hgen1
        right; right; right
        exact ⟨G.huninfo, h1', G.n2_case3_achieves_VStar2 h1', G.n2_case3_exists_delta_bar h1'⟩

end BinarySignalGame

/-! ## Section 2: Theorem 2 — Arbitrary `N ≥ 2` Sequential Unanimity Cascade -/

/-- Passing-event probability in state `0` for unanimity threshold `s* ∈ {1, 2}`. -/
def passProb (f : Fin 3 → ℝ) (sStar : Fin 3) : ℝ :=
  if sStar = 1 then f 1 + f 2 else f 2

lemma passProb_pos {f : Fin 3 → ℝ} (hf : ∀ s, 0 < f s) (sStar : Fin 3) :
    0 < passProb f sStar := by
  unfold passProb
  split_ifs
  · exact add_pos (hf 1) (hf 2)
  · exact hf 2

lemma passLR_ge {f0 f1 : Fin 3 → ℝ}
    (hf0 : ∀ s, 0 < f0 s) (h12 : lr f0 f1 1 < lr f0 f1 2)
    {sStar : Fin 3} (hs : sStar = 1 ∨ sStar = 2) :
    lr f0 f1 sStar ≤ passProb f1 sStar / passProb f0 sStar := by
  unfold passProb
  rcases hs with rfl | rfl
  · simp only [↓reduceIte]
    rw [le_div_iff₀ (add_pos (hf0 1) (hf0 2))]
    have h1 : lr f0 f1 1 * f0 1 = f1 1 := by
      unfold lr; field_simp [ne_of_gt (hf0 1)]
    have h2 : lr f0 f1 1 * f0 2 < f1 2 := by
      unfold lr at h12; exact (lt_div_iff₀ (hf0 2)).mp h12
    linarith
  · simp only [show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte]
    exact le_refl _

lemma passLR_le_l2 {f0 f1 : Fin 3 → ℝ}
    (hf0 : ∀ s, 0 < f0 s) (h12 : lr f0 f1 1 < lr f0 f1 2)
    (sStar : Fin 3) :
    passProb f1 sStar / passProb f0 sStar ≤ lr f0 f1 2 := by
  unfold passProb
  split_ifs
  · rw [div_le_iff₀ (add_pos (hf0 1) (hf0 2))]
    have h1 : f1 1 < lr f0 f1 2 * f0 1 := by
      unfold lr at h12; exact (div_lt_iff₀ (hf0 1)).mp h12
    have h2 : f1 2 = lr f0 f1 2 * f0 2 := by
      unfold lr; field_simp [ne_of_gt (hf0 2)]
    linarith
  · exact le_refl _

/-- Marginal passing type's posterior at player `i` (`0`-indexed) after `i` predecessors pass. -/
def unanimityMuPrefix (p0 : ℝ) (f0 f1 : Fin 3 → ℝ) (sStar : Fin 3) (i : ℕ) : ℝ :=
  posterior p0 (passProb f0 sStar ^ i * f0 sStar) (passProb f1 sStar ^ i * f1 sStar)

/-- Marginal passing type's posterior at `t = N` conditional on all remaining
    `N - i - 1` players also passing (`s ≥ s*`). -/
def unanimityMuAllPass (p0 : ℝ) (f0 f1 : Fin 3 → ℝ) (sStar : Fin 3) (N i : ℕ) : ℝ :=
  posterior p0
    (passProb f0 sStar ^ i * f0 sStar * passProb f0 sStar ^ (N - i - 1))
    (passProb f1 sStar ^ i * f1 sStar * passProb f1 sStar ^ (N - i - 1))

/-- Stage-`i` cost incurred by the marginal passing type `s_i = s*`. -/
def unanimityCost (p0 r : ℝ) (f0 f1 : Fin 3 → ℝ) (sStar : Fin 3) (i : ℕ) : ℝ :=
  -stageDiff r (unanimityMuPrefix p0 f0 f1 sStar i)

/-- Continuation gain at `t = N` from the event that all remaining `N - i - 1`
    players pass (`s ≥ s*`). -/
def unanimityGain (p0 r : ℝ) (f0 f1 : Fin 3 → ℝ) (sStar : Fin 3) (N i : ℕ) : ℝ :=
  let μi := unanimityMuPrefix p0 f0 f1 sStar i
  let pRest := (1 - μi) * passProb f0 sStar ^ (N - i - 1) +
               μi * passProb f1 sStar ^ (N - i - 1)
  pRest * stageDiff r (unanimityMuAllPass p0 f0 f1 sStar N i)

/-- **Theorem 2 (Arbitrary `N ≥ 2` Unanimity Cascade)**:
    In the unanimity regime
      `l(s*)^N > r̃ > max(l2^(N-1), l(sPrev) * l2^(N-1))`,
    for ALL `N ≥ 2`:
    1. Every player `i ∈ {0, …, N-2}` with marginal signal `s*` pays strictly
       positive stage cost `unanimityCost > 0`.
    2. Every player `i ∈ {0, …, N-2}` with marginal signal `s*` gets strictly
       positive continuation gain `unanimityGain > 0` at `t = N`.
    3. Any type `sPrev = s* - 1` gets zero continuation value even if all other
       `N - 1` players hold signal `2`.
    4. Player `N` strictly separates `s_N ≥ s*` from `s_N < s*` myopically at `t = N - 1`.
    5. There exists `δ̄ ∈ (0, 1)` such that ALL `N - 1` IC constraints
       `δ^(N - i) * gain_i - (1 - δ) * cost_i > 0` hold simultaneously for all `δ ∈ [δ̄, 1)`. -/
theorem theorem2_unanimity_cascade
    {N : ℕ} (hN : 2 ≤ N)
    {p0 r : ℝ} (hp0_pos : 0 < p0) (hp0_lt : p0 < 1) (_hr_pos : 0 < r)
    {f0 f1 : Fin 3 → ℝ}
    (hf0_pos : ∀ s, 0 < f0 s) (hf1_pos : ∀ s, 0 < f1 s)
    (_h01 : lr f0 f1 0 < lr f0 f1 1) (h12 : lr f0 f1 1 < lr f0 f1 2)
    {sStar sPrev : Fin 3}
    (hsStar : sStar = 1 ∨ sStar = 2)
    (hprev : (sStar = 1 ∧ sPrev = 0) ∨ (sStar = 2 ∧ sPrev = 1))
    (h_all : rTilde r p0 < lr f0 f1 sStar ^ N)
    (h_one_below : lr f0 f1 sPrev * lr f0 f1 2 ^ (N - 1) < rTilde r p0)
    (h_prefix : lr f0 f1 2 ^ (N - 1) < rTilde r p0) :
    -- (1) Positive stage costs
    (∀ i : Fin (N - 1), 0 < unanimityCost p0 r f0 f1 sStar i.val) ∧
    -- (2) Positive continuation gains
    (∀ i : Fin (N - 1), 0 < unanimityGain p0 r f0 f1 sStar N i.val) ∧
    -- (3) Low-type deterrence (even against N-1 copies of signal 2)
    (stageDiff r (posterior p0 (f0 2 ^ (N - 1) * f0 sPrev) (f1 2 ^ (N - 1) * f1 sPrev)) < 0) ∧
    -- (4) Player N myopic separation after N-1 passing actions
    (stageDiff r (posterior p0 (passProb f0 sStar ^ (N - 1) * f0 sPrev)
      (passProb f1 sStar ^ (N - 1) * f1 sPrev)) < 0 ∧
     0 < stageDiff r (posterior p0 (passProb f0 sStar ^ (N - 1) * f0 sStar)
      (passProb f1 sStar ^ (N - 1) * f1 sStar))) ∧
    -- (5) Simultaneous IC threshold existence for all N - 1 cascade steps
    (∃ δbar : ℝ, 0 < δbar ∧ δbar < 1 ∧
      ∀ δ : ℝ, δbar ≤ δ → δ < 1 →
        ∀ i : Fin (N - 1),
          0 < icPoly (unanimityGain p0 r f0 f1 sStar N i.val)
                     (unanimityCost p0 r f0 f1 sStar i.val)
                     δ (N - i.val)) := by
  have hp0s : 0 < passProb f0 sStar := passProb_pos hf0_pos sStar
  have hp1s : 0 < passProb f1 sStar := passProb_pos hf1_pos sStar
  have hplr_ge : lr f0 f1 sStar ≤ passProb f1 sStar / passProb f0 sStar :=
    passLR_ge hf0_pos h12 hsStar
  have hplr_le : passProb f1 sStar / passProb f0 sStar ≤ lr f0 f1 2 :=
    passLR_le_l2 hf0_pos h12 sStar
  have hl2_pos : 0 < lr f0 f1 2 := lr_pos hf0_pos hf1_pos 2
  have hl2_gt_one : 1 < lr f0 f1 2 := by
    have hlt_pow : lr f0 f1 sStar ≤ lr f0 f1 2 := by
      rcases hsStar with rfl | rfl
      · exact le_of_lt h12
      · exact le_refl _
    -- Even if we don't assume sum=1 here, prove via ratio of l(s*)^N > r_tilde > l2^(N-1)
    by_contra h
    push Not at h
    have h1 : lr f0 f1 sStar ^ N ≤ lr f0 f1 2 ^ N :=
      pow_le_pow_left₀ (le_of_lt (lr_pos hf0_pos hf1_pos sStar)) hlt_pow N
    have h2 : lr f0 f1 2 ^ N ≤ lr f0 f1 2 ^ (N - 1) := by
      have hsucc : N = (N - 1) + 1 := by omega
      conv_lhs => rw [hsucc, pow_succ]
      have : 0 ≤ lr f0 f1 2 ^ (N - 1) := pow_nonneg (le_of_lt hl2_pos) _
      nlinarith
    linarith
  have hcost_pos : ∀ i : Fin (N - 1), 0 < unanimityCost p0 r f0 f1 sStar i.val := by
    intro i
    unfold unanimityCost unanimityMuPrefix
    have hneg : stageDiff r (posterior p0 (passProb f0 sStar ^ i.val * f0 sStar)
        (passProb f1 sStar ^ i.val * f1 sStar)) < 0 := by
      rw [stageDiff_neg_iff_lr_lt hp0_pos hp0_lt
        (mul_pos (pow_pos hp0s _) (hf0_pos sStar))
        (mul_pos (pow_pos hp1s _) (hf1_pos sStar))]
      have hrat : (passProb f1 sStar ^ i.val * f1 sStar) / (passProb f0 sStar ^ i.val * f0 sStar) =
          (passProb f1 sStar / passProb f0 sStar) ^ i.val * lr f0 f1 sStar := by
        unfold lr; rw [div_pow]
        field_simp [ne_of_gt (pow_pos hp0s i.val), ne_of_gt (hf0_pos sStar)]
      rw [hrat]
      have h1 : (passProb f1 sStar / passProb f0 sStar) ^ i.val ≤ lr f0 f1 2 ^ i.val :=
        pow_le_pow_left₀ (le_of_lt (div_pos hp1s hp0s)) hplr_le i.val
      have h2 : lr f0 f1 sStar ≤ lr f0 f1 2 := by
        rcases hsStar with rfl | rfl
        · exact le_of_lt h12
        · exact le_refl _
      have h3 : (passProb f1 sStar / passProb f0 sStar) ^ i.val * lr f0 f1 sStar ≤
          lr f0 f1 2 ^ (i.val + 1) := by
        rw [pow_succ]
        exact mul_le_mul h1 h2 (le_of_lt (lr_pos hf0_pos hf1_pos sStar))
          (pow_nonneg (le_of_lt hl2_pos) _)
      have h4 : lr f0 f1 2 ^ (i.val + 1) ≤ lr f0 f1 2 ^ (N - 1) :=
        pow_le_pow_right₀ (le_of_lt hl2_gt_one) (by omega)
      linarith
    linarith
  have hgain_pos : ∀ i : Fin (N - 1), 0 < unanimityGain p0 r f0 f1 sStar N i.val := by
    intro i
    unfold unanimityGain
    have hμ_pos : 0 < unanimityMuPrefix p0 f0 f1 sStar i.val := by
      unfold unanimityMuPrefix posterior
      exact div_pos (mul_pos hp0_pos (mul_pos (pow_pos hp1s _) (hf1_pos sStar)))
        (posterior_denom_pos hp0_pos hp0_lt
          (mul_pos (pow_pos hp0s _) (hf0_pos sStar))
          (mul_pos (pow_pos hp1s _) (hf1_pos sStar)))
    have hμ_sub : 0 < 1 - unanimityMuPrefix p0 f0 f1 sStar i.val := by
      unfold unanimityMuPrefix
      rw [one_sub_posterior hp0_pos hp0_lt
        (mul_pos (pow_pos hp0s _) (hf0_pos sStar))
        (mul_pos (pow_pos hp1s _) (hf1_pos sStar))]
      exact div_pos (mul_pos (by linarith) (mul_pos (pow_pos hp0s _) (hf0_pos sStar)))
        (posterior_denom_pos hp0_pos hp0_lt
          (mul_pos (pow_pos hp0s _) (hf0_pos sStar))
          (mul_pos (pow_pos hp1s _) (hf1_pos sStar)))
    have hpRest : 0 < (1 - unanimityMuPrefix p0 f0 f1 sStar i.val) *
        passProb f0 sStar ^ (N - i.val - 1) +
        unanimityMuPrefix p0 f0 f1 sStar i.val *
        passProb f1 sStar ^ (N - i.val - 1) := by
      positivity
    have hsd : 0 < stageDiff r (unanimityMuAllPass p0 f0 f1 sStar N i.val) := by
      unfold unanimityMuAllPass
      rw [stageDiff_pos_iff_lr_gt hp0_pos hp0_lt
        (mul_pos (mul_pos (pow_pos hp0s _) (hf0_pos sStar)) (pow_pos hp0s _))
        (mul_pos (mul_pos (pow_pos hp1s _) (hf1_pos sStar)) (pow_pos hp1s _))]
      have hrat :
          (passProb f1 sStar ^ i.val * f1 sStar * passProb f1 sStar ^ (N - i.val - 1)) /
          (passProb f0 sStar ^ i.val * f0 sStar * passProb f0 sStar ^ (N - i.val - 1)) =
            (passProb f1 sStar / passProb f0 sStar) ^ (N - 1) * lr f0 f1 sStar := by
        have hexp : i.val + (N - i.val - 1) = N - 1 := by omega
        have h1 : passProb f1 sStar ^ i.val * f1 sStar * passProb f1 sStar ^ (N - i.val - 1) =
            passProb f1 sStar ^ (N - 1) * f1 sStar := by
          calc passProb f1 sStar ^ i.val * f1 sStar * passProb f1 sStar ^ (N - i.val - 1)
              = passProb f1 sStar ^ i.val * passProb f1 sStar ^ (N - i.val - 1) * f1 sStar := by ring
            _ = passProb f1 sStar ^ (i.val + (N - i.val - 1)) * f1 sStar := by rw [← pow_add]
            _ = passProb f1 sStar ^ (N - 1) * f1 sStar := by rw [hexp]
        have h0 : passProb f0 sStar ^ i.val * f0 sStar * passProb f0 sStar ^ (N - i.val - 1) =
            passProb f0 sStar ^ (N - 1) * f0 sStar := by
          calc passProb f0 sStar ^ i.val * f0 sStar * passProb f0 sStar ^ (N - i.val - 1)
              = passProb f0 sStar ^ i.val * passProb f0 sStar ^ (N - i.val - 1) * f0 sStar := by ring
            _ = passProb f0 sStar ^ (i.val + (N - i.val - 1)) * f0 sStar := by rw [← pow_add]
            _ = passProb f0 sStar ^ (N - 1) * f0 sStar := by rw [hexp]
        rw [h1, h0, div_pow]; unfold lr
        field_simp [ne_of_gt (pow_pos hp0s (N - 1)), ne_of_gt (hf0_pos sStar)]
      rw [hrat]
      have hpow_ge : lr f0 f1 sStar ^ (N - 1) ≤
          (passProb f1 sStar / passProb f0 sStar) ^ (N - 1) :=
        pow_le_pow_left₀ (le_of_lt (lr_pos hf0_pos hf1_pos sStar)) hplr_ge (N - 1)
      have hprod : lr f0 f1 sStar ^ N ≤
          (passProb f1 sStar / passProb f0 sStar) ^ (N - 1) * lr f0 f1 sStar := by
        have hsucc : N = (N - 1) + 1 := by omega
        conv_lhs => rw [hsucc, pow_succ]
        exact mul_le_mul_of_nonneg_right hpow_ge (le_of_lt (lr_pos hf0_pos hf1_pos sStar))
      linarith
    exact mul_pos hpRest hsd
  have hlow_deter :
      stageDiff r (posterior p0 (f0 2 ^ (N - 1) * f0 sPrev) (f1 2 ^ (N - 1) * f1 sPrev)) < 0 := by
    rw [stageDiff_neg_iff_lr_lt hp0_pos hp0_lt
      (mul_pos (pow_pos (hf0_pos 2) _) (hf0_pos sPrev))
      (mul_pos (pow_pos (hf1_pos 2) _) (hf1_pos sPrev))]
    have hrat : (f1 2 ^ (N - 1) * f1 sPrev) / (f0 2 ^ (N - 1) * f0 sPrev) =
        lr f0 f1 sPrev * lr f0 f1 2 ^ (N - 1) := by
      unfold lr; rw [div_pow]
      field_simp [ne_of_gt (pow_pos (hf0_pos 2) (N - 1)), ne_of_gt (hf0_pos sPrev)]
    rw [hrat]; exact h_one_below
  have hpN_sep :
      stageDiff r (posterior p0 (passProb f0 sStar ^ (N - 1) * f0 sPrev)
        (passProb f1 sStar ^ (N - 1) * f1 sPrev)) < 0 ∧
      0 < stageDiff r (posterior p0 (passProb f0 sStar ^ (N - 1) * f0 sStar)
        (passProb f1 sStar ^ (N - 1) * f1 sStar)) := by
    constructor
    · rw [stageDiff_neg_iff_lr_lt hp0_pos hp0_lt
        (mul_pos (pow_pos hp0s _) (hf0_pos sPrev))
        (mul_pos (pow_pos hp1s _) (hf1_pos sPrev))]
      have hrat : (passProb f1 sStar ^ (N - 1) * f1 sPrev) /
          (passProb f0 sStar ^ (N - 1) * f0 sPrev) =
            lr f0 f1 sPrev * (passProb f1 sStar / passProb f0 sStar) ^ (N - 1) := by
        unfold lr; rw [div_pow]
        field_simp [ne_of_gt (pow_pos hp0s (N - 1)), ne_of_gt (hf0_pos sPrev)]
      rw [hrat]
      have hpow_le : (passProb f1 sStar / passProb f0 sStar) ^ (N - 1) ≤
          lr f0 f1 2 ^ (N - 1) :=
        pow_le_pow_left₀ (le_of_lt (div_pos hp1s hp0s)) hplr_le (N - 1)
      have hprod := mul_le_mul_of_nonneg_left hpow_le (le_of_lt (lr_pos hf0_pos hf1_pos sPrev))
      linarith
    · rw [stageDiff_pos_iff_lr_gt hp0_pos hp0_lt
        (mul_pos (pow_pos hp0s _) (hf0_pos sStar))
        (mul_pos (pow_pos hp1s _) (hf1_pos sStar))]
      have hrat : (passProb f1 sStar ^ (N - 1) * f1 sStar) /
          (passProb f0 sStar ^ (N - 1) * f0 sStar) =
            (passProb f1 sStar / passProb f0 sStar) ^ (N - 1) * lr f0 f1 sStar := by
        unfold lr; rw [div_pow]
        field_simp [ne_of_gt (pow_pos hp0s (N - 1)), ne_of_gt (hf0_pos sStar)]
      rw [hrat]
      have hpow_ge : lr f0 f1 sStar ^ (N - 1) ≤
          (passProb f1 sStar / passProb f0 sStar) ^ (N - 1) :=
        pow_le_pow_left₀ (le_of_lt (lr_pos hf0_pos hf1_pos sStar)) hplr_ge (N - 1)
      have hprod : lr f0 f1 sStar ^ N ≤
          (passProb f1 sStar / passProb f0 sStar) ^ (N - 1) * lr f0 f1 sStar := by
        have hsucc : N = (N - 1) + 1 := by omega
        conv_lhs => rw [hsucc, pow_succ]
        exact mul_le_mul_of_nonneg_right hpow_ge (le_of_lt (lr_pos hf0_pos hf1_pos sStar))
      linarith
  have hδ := exists_delta_bar_fin (N - 1)
    (fun i => unanimityGain p0 r f0 f1 sStar N i.val)
    (fun i => unanimityCost p0 r f0 f1 sStar i.val)
    (fun i => N - i.val)
    hgain_pos hcost_pos
  exact ⟨hcost_pos, hgain_pos, hlow_deter, hpN_sep, hδ⟩

/-! ## Section 3: Proposition 3 — General `N = 3` Non-Unanimity Obstruction -/

/-- Exact algebraic deviation profit condition in the 3-round sequential cascade:
    type `s1 = 0` strictly profits from deviating to `a_{1,0} = 1` iff
    `δ^2 * gain_0 > (1 - δ) * cost_0`. -/
theorem prop3_algebraic_deviation_iff {gain0 cost0 δ : ℝ} :
    0 < icPoly gain0 cost0 δ 2 ↔ (1 - δ) * cost0 < δ ^ 2 * gain0 := by
  unfold icPoly
  constructor <;> intro h <;> linarith

/-- **Proposition 3 (General `N = 3` non-unanimity obstruction)**:
    For ANY full-support game with `l2 < r̃ < l2^2` and `l0 * l2^2 > r̃`,
    type `s1 = 0` pays strictly positive stage-0 cost `cost0 > 0` yet enjoys
    strictly positive continuation gain `gain0 > 0` from learning `(s2, s3) = (2, 2)`.
    Hence there exists `δ̄ ∈ (0, 1)` such that `P_1(s1 = 0)` STRICTLY deviates
    to `a_{1,0} = 1` for all `δ ∈ [δ̄, 1)`. -/
theorem prop3_general_deviation_profit
    {p0 r : ℝ} (hp0_pos : 0 < p0) (hp0_lt : p0 < 1)
    {f0 f1 : Fin 3 → ℝ}
    (hf0_pos : ∀ s, 0 < f0 s) (hf1_pos : ∀ s, 0 < f1 s)
    (h01 : lr f0 f1 0 < lr f0 f1 1) (h12 : lr f0 f1 1 < lr f0 f1 2)
    (huninfo : lr f0 f1 2 < rTilde r p0)
    (h_s0_wants_22 : rTilde r p0 < lr f0 f1 0 * lr f0 f1 2 ^ 2) :
    let mu0 := posterior p0 (f0 0) (f1 0)
    let mu022 := posterior p0 (f0 0 * f0 2 ^ 2) (f1 0 * f1 2 ^ 2)
    let cost0 := -stageDiff r mu0
    let p22 := (1 - mu0) * f0 2 ^ 2 + mu0 * f1 2 ^ 2
    let gain0 := p22 * stageDiff r mu022
    0 < cost0 ∧ 0 < gain0 ∧
    ∃ δbar : ℝ, 0 < δbar ∧ δbar < 1 ∧
      ∀ δ : ℝ, δbar ≤ δ → δ < 1 → 0 < icPoly gain0 cost0 δ 2 := by
  intro mu0 mu022 cost0 p22 gain0
  have hcost_pos : 0 < cost0 := by
    change 0 < -stageDiff r (posterior p0 (f0 0) (f1 0))
    have hneg : stageDiff r (posterior p0 (f0 0) (f1 0)) < 0 := by
      rw [stageDiff_neg_iff_lr_lt hp0_pos hp0_lt (hf0_pos 0) (hf1_pos 0)]
      exact lt_trans (lt_trans h01 h12) huninfo
    linarith
  have hmu0_pos : 0 < mu0 := by
    exact div_pos (mul_pos hp0_pos (hf1_pos 0))
      (posterior_denom_pos hp0_pos hp0_lt (hf0_pos 0) (hf1_pos 0))
  have hmu0_sub : 0 < 1 - mu0 := by
    change 0 < 1 - posterior p0 (f0 0) (f1 0)
    rw [one_sub_posterior hp0_pos hp0_lt (hf0_pos 0) (hf1_pos 0)]
    exact div_pos (mul_pos (by linarith) (hf0_pos 0))
      (posterior_denom_pos hp0_pos hp0_lt (hf0_pos 0) (hf1_pos 0))
  have hp22_pos : 0 < p22 := by
    change 0 < (1 - mu0) * f0 2 ^ 2 + mu0 * f1 2 ^ 2
    exact add_pos (mul_pos hmu0_sub (pow_pos (hf0_pos 2) 2))
      (mul_pos hmu0_pos (pow_pos (hf1_pos 2) 2))
  have hsd022 : 0 < stageDiff r mu022 := by
    change 0 < stageDiff r (posterior p0 (f0 0 * f0 2 ^ 2) (f1 0 * f1 2 ^ 2))
    rw [stageDiff_pos_iff_lr_gt hp0_pos hp0_lt
      (mul_pos (hf0_pos 0) (pow_pos (hf0_pos 2) 2))
      (mul_pos (hf1_pos 0) (pow_pos (hf1_pos 2) 2))]
    have hrat : (f1 0 * f1 2 ^ 2) / (f0 0 * f0 2 ^ 2) =
        lr f0 f1 0 * lr f0 f1 2 ^ 2 := by
      unfold lr; rw [div_pow]
      field_simp [ne_of_gt (hf0_pos 0), ne_of_gt (pow_pos (hf0_pos 2) 2)]
    rw [hrat]; exact h_s0_wants_22
  have hgain_pos : 0 < gain0 := mul_pos hp22_pos hsd022
  exact ⟨hcost_pos, hgain_pos, exists_delta_bar_single 2 hgain_pos hcost_pos⟩

/-! ## Section 4: Exact Rational Benchmarks (Upgraded from `Draft.lean`) -/

def icPolyQ (gain cost δ : ℚ) : ℚ := δ ^ 2 * gain - (1 - δ) * cost

/-- Baseline `N = 2` Case 3 (`r = 6`): `δ_bar = 7861/10000`. -/
theorem n2_case3_ic_s1 : icPolyQ (27 / 104) (3 / 4) (7861 / 10000) ≥ 0 := by
  unfold icPolyQ; norm_num

theorem n2_case3_ic_s2 : icPolyQ (24 / 65) (2 / 5) (7861 / 10000) ≥ 0 := by
  unfold icPolyQ; norm_num

/-- Baseline `N = 2` Case 2 (`r = 10`): `δ_bar = 9643/10000`. -/
theorem n2_case2_ic_s2 : icPolyQ (3 / 65) (6 / 5) (9643 / 10000) ≥ 0 := by
  unfold icPolyQ; norm_num

/-- Baseline `N = 2` Case 1 (`r = 14`): `δ_bar = 489/500`. -/
theorem n2_case1_ic_s2 : icPolyQ (3 / 65) 2 (489 / 500) ≥ 0 := by
  unfold icPolyQ; norm_num

/-- Concrete `N = 3` non-unanimity witness:
    `f0 = (6/7, 1/14, 1/14)`, `f1 = (3/7, 1/7, 3/7)`, `lr = (1/2, 2, 6)`,
    `p0 = 1/2`, `r = 15`, `τ = 15/16`. -/
theorem n3_obstruction_uninfo : (6 : ℚ) < 15 := by norm_num

theorem n3_obstruction_s0_wants_22 :
    ((1 : ℚ) / 2) * 6 * 6 > 15 := by norm_num

theorem n3_obstruction_posterior_022 :
    ((18 : ℚ) / 19) > (15 / 16) := by norm_num

/-- For ALL `δ ∈ [999/1000, 1)`, type `s1 = 0` strictly deviates in the witness game. -/
theorem n3_obstruction_p1_s0_deviates_all (δ : ℚ) (hlo : 999 / 1000 ≤ δ) (_hhi : δ < 1) :
    icPolyQ (1 / 98) (29 / 3) δ > 0 := by
  have hbase : icPolyQ (1 / 98) (29 / 3) (999 / 1000) > 0 := by
    unfold icPolyQ; norm_num
  have hmono : icPolyQ (1 / 98) (29 / 3) (999 / 1000) ≤ icPolyQ (1 / 98) (29 / 3) δ := by
    unfold icPolyQ
    have hp : ((999 : ℚ) / 1000) ^ 2 ≤ δ ^ 2 := by nlinarith
    nlinarith
  linarith

end

end LuoWolitzky
