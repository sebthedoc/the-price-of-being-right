/-
Werner, "Rational asset pricing bubbles and debt constraints", J. Math. Econ. 53 (2014) 145-152,
Theorem 3: with all infinitely lived assets in zero supply, `(p + ε, c)` is said to be an
equilibrium whenever `(p, c)` is one, for every positive asset-span preserving discounted
martingale `ε`. Zero net supply does not suffice: the households need zero initial holdings.

The instance: no uncertainty, two households with endowment 1 and utility `Σ (1/2)^t √c_t`,
one security without dividends, initial holdings +1 and -1, price `2^t`, debt bound 2.
-/
import Mathlib

open Finset Filter Topology

namespace WernerZeroSupply

/-- Lifetime utility `∑ β^t √c_t`. -/
noncomputable def Vw (c : ℕ → ℝ) : ℝ := ∑' t, (1 / 2) ^ t * √(c t)

/-- Budget in terms of beginning-of-period wealth, debt bound `D`. -/
def WB (w0 D : ℝ) (c W : ℕ → ℝ) : Prop :=
  (∀ t, 0 ≤ c t) ∧ W 0 = w0 ∧ (∀ t, c t + W (t + 1) / 2 ≤ 1 + W t) ∧ ∀ t, -D ≤ W (t + 1)

lemma summable_const_plan (k : ℝ) : Summable fun t : ℕ => (1 / 2 : ℝ) ^ t * k :=
  summable_geometric_two.mul_right k

/-- The constant plan is optimal. -/
lemma wb_opt {w0 D : ℝ} (hD : -D ≤ w0) (hk : 0 < 1 + w0 / 2) {c W : ℕ → ℝ} (h : WB w0 D c W) :
    Summable (fun t => (1 / 2 : ℝ) ^ t * √(c t)) ∧ Vw c ≤ Vw (fun _ => 1 + w0 / 2) := by
  obtain ⟨hc, h0, hb, hd⟩ := h
  set k := 1 + w0 / 2 with hkdef
  have hsk : 0 < √k := Real.sqrt_pos.2 hk
  have hbud : ∀ n, ∑ t ∈ range n, (1 / 2 : ℝ) ^ t * c t + (1 / 2) ^ n * W n
      ≤ ∑ t ∈ range n, (1 / 2 : ℝ) ^ t + w0 := by
    intro n
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      have := mul_le_mul_of_nonneg_left (hb n) (pow_nonneg (by norm_num : (0:ℝ) ≤ 1 / 2) n)
      have e : (1 / 2 : ℝ) ^ (n + 1) * W (n + 1) = (1 / 2) ^ n * (W (n + 1) / 2) := by
        rw [pow_succ]; ring
      rw [sum_range_succ, sum_range_succ, e]
      linarith
  have hcst : ∀ n, ∑ t ∈ range n, (1 / 2 : ℝ) ^ t * k + (1 / 2) ^ n * w0
      = ∑ t ∈ range n, (1 / 2 : ℝ) ^ t + w0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, sum_range_succ, pow_succ, hkdef]
      rw [hkdef] at ih
      linear_combination ih
  have htan : ∀ t, √(c t) ≤ √k + (c t - k) / (2 * √k) := by
    intro t
    have h1 := Real.mul_self_sqrt (hc t)
    have h2 := Real.mul_self_sqrt hk.le
    rw [← sub_nonneg]
    have e : √k + (c t - k) / (2 * √k) - √(c t) = (√(c t) - √k) ^ 2 / (2 * √k) := by
      field_simp
      linear_combination -h1 + h2
    rw [e]
    positivity
  have hpart : ∀ n, ∑ t ∈ range n, (1 / 2 : ℝ) ^ t * √(c t)
      ≤ ∑ t ∈ range n, (1 / 2 : ℝ) ^ t * √k + (1 / 2) ^ n * ((D + w0) / (2 * √k)) := by
    intro n
    have h1 : ∑ t ∈ range n, (1 / 2 : ℝ) ^ t * c t - ∑ t ∈ range n, (1 / 2 : ℝ) ^ t * k
        ≤ (1 / 2) ^ n * (D + w0) := by
      have hW : -D ≤ W n := by
        cases n with
        | zero => rw [h0]; exact hD
        | succ n => exact hd n
      have := mul_le_mul_of_nonneg_left hW (pow_nonneg (by norm_num : (0:ℝ) ≤ 1 / 2) n)
      linarith [hbud n, hcst n]
    have h2 : ∑ t ∈ range n, (1 / 2 : ℝ) ^ t * √(c t) ≤ ∑ t ∈ range n, (1 / 2 : ℝ) ^ t * √k
        + (∑ t ∈ range n, (1 / 2 : ℝ) ^ t * c t - ∑ t ∈ range n, (1 / 2 : ℝ) ^ t * k)
          / (2 * √k) := by
      rw [← sum_sub_distrib, sum_div, ← sum_add_distrib]
      refine sum_le_sum fun t _ => ?_
      have := mul_le_mul_of_nonneg_left (htan t)
        (pow_nonneg (by norm_num : (0:ℝ) ≤ 1 / 2) t)
      refine this.trans_eq ?_
      ring
    have h3 := div_le_div_of_nonneg_right h1 (by positivity : 0 ≤ 2 * √k)
    rw [mul_div_assoc] at h3
    linarith
  have hnn : ∀ t, 0 ≤ (1 / 2 : ℝ) ^ t * √(c t) := fun t => by positivity
  have hsum := summable_const_plan (√k)
  have hDw : 0 ≤ (D + w0) / (2 * √k) := div_nonneg (by linarith) (by positivity)
  have hs : Summable fun t => (1 / 2 : ℝ) ^ t * √(c t) := by
    refine summable_of_sum_range_le (c := ∑' t, (1 / 2 : ℝ) ^ t * √k + (D + w0) / (2 * √k))
      hnn fun n => (hpart n).trans (add_le_add ?_ ?_)
    · exact hsum.sum_le_tsum _ fun t _ => by positivity
    · exact mul_le_of_le_one_left hDw (pow_le_one₀ (by norm_num) (by norm_num))
  refine ⟨hs, ?_⟩
  have hlim : Tendsto (fun n : ℕ => ∑' t, (1 / 2 : ℝ) ^ t * √k
      + (1 / 2) ^ n * ((D + w0) / (2 * √k))) atTop (𝓝 (∑' t, (1 / 2 : ℝ) ^ t * √k)) := by
    have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_const ((D + w0) / (2 * √k))).const_add
      (∑' t, (1 / 2 : ℝ) ^ t * √k)
    rw [zero_mul, add_zero] at h
    exact h
  refine le_of_tendsto_of_tendsto' hs.hasSum.tendsto_sum_nat hlim fun n => (hpart n).trans ?_
  exact add_le_add (hsum.sum_le_tsum _ fun t _ => by positivity) le_rfl

/-- Werner's budget constraints (1)-(3) with one security without dividends, endowment `1`,
initial wealth `w0 = p₀ α₀` and debt bound `D`; `h t` is the holding after trade at `t`. -/
def WerB (price : ℕ → ℝ) (w0 D : ℝ) (c h : ℕ → ℝ) : Prop :=
  (∀ t, 0 ≤ c t) ∧ c 0 + price 0 * h 0 ≤ 1 + w0 ∧
  (∀ t, c (t + 1) + price (t + 1) * h (t + 1) ≤ 1 + price (t + 1) * h t) ∧
  ∀ t, -D ≤ price (t + 1) * h t

lemma werB_wb {p0 w0 D : ℝ} {c h : ℕ → ℝ} (H : WerB (fun t => p0 * 2 ^ t) w0 D c h) :
    WB w0 D c (fun t => if t = 0 then w0 else p0 * 2 ^ t * h (t - 1)) := by
  obtain ⟨hc, h0, hb, hd⟩ := H
  refine ⟨hc, rfl, fun t => ?_, fun t => by simpa using hd t⟩
  cases t with
  | zero =>
    have e : p0 * 2 ^ 1 * h 0 / 2 = p0 * h 0 := by ring
    simp only [pow_zero, mul_one] at h0
    simp only [zero_add, one_ne_zero, ite_false, ite_true, Nat.sub_self, e]
    exact h0
  | succ t =>
    have e : p0 * 2 ^ (t + 1 + 1) * h (t + 1) / 2 = p0 * 2 ^ (t + 1) * h (t + 1) := by
      rw [pow_succ _ (t + 1)]; ring
    simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel, e]
    exact hb t

lemma werB_const {p0 w0 D : ℝ} (hp : p0 ≠ 0) (hD : -D ≤ w0) (hk : 0 ≤ 1 + w0 / 2) :
    WerB (fun t => p0 * 2 ^ t) w0 D (fun _ => 1 + w0 / 2) (fun t => w0 / (p0 * 2 ^ (t + 1))) := by
  have e : ∀ t : ℕ, p0 * 2 ^ (t + 1) * (w0 / (p0 * 2 ^ (t + 1))) = w0 := fun t =>
    mul_div_cancel₀ _ (mul_ne_zero hp (by positivity))
  have e2 : ∀ t : ℕ, p0 * 2 ^ t * (w0 / (p0 * 2 ^ (t + 1))) = w0 / 2 := fun t => by
    rw [pow_succ]; field_simp
  refine ⟨fun _ => hk, ?_, fun t => ?_, fun t => ?_⟩
  · dsimp only; rw [e2 0]; linarith
  · dsimp only; rw [e2 (t + 1), e t]; linarith
  · dsimp only; rw [e t]; exact hD

/-- Optimality in Werner's budget set. -/
def WerOpt (price : ℕ → ℝ) (w0 D : ℝ) (c h : ℕ → ℝ) : Prop :=
  WerB price w0 D c h ∧ ∀ c' h', WerB price w0 D c' h' → Vw c' ≤ Vw c

lemma werOpt_const {p0 w0 D : ℝ} (hp : p0 ≠ 0) (hD : -D ≤ w0) (hk : 0 < 1 + w0 / 2) :
    WerOpt (fun t => p0 * 2 ^ t) w0 D (fun _ => 1 + w0 / 2)
      (fun t => w0 / (p0 * 2 ^ (t + 1))) :=
  ⟨werB_const hp hD hk.le, fun _ _ H => (wb_opt hD hk (werB_wb H)).2⟩

lemma Vw_const_lt {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : Vw (fun _ => a) < Vw (fun _ => b) := by
  have h := Real.sqrt_lt_sqrt ha hab
  unfold Vw
  rw [tsum_mul_right, tsum_mul_right, tsum_geometric_two]
  linarith

/-- **Counterexample to Werner's Theorem 3 (as printed).** Two agents hold `+1` and `-1`
units (zero net supply) of a security priced `p_t = 2^t`, with debt bound `2`. This is an
equilibrium with consumptions `3/2` and `1/2`. The process `ε_t = 2^t` is a positive discounted
martingale preserving the asset span, but at prices `p + ε` consumption `3/2` is no longer
optimal for the first agent: `2` in every period is affordable. -/
theorem werner_theorem3_counterexample :
    -- equilibrium at `p`
    (WerOpt (fun t => 2 ^ t) 1 2 (fun _ => 3 / 2) (fun t => 1 / 2 ^ (t + 1)) ∧
     WerOpt (fun t => 2 ^ t) (-1) 2 (fun _ => 1 / 2) (fun t => -1 / 2 ^ (t + 1)) ∧
     (∀ t : ℕ, (1 : ℝ) / 2 ^ (t + 1) + -1 / 2 ^ (t + 1) = 0) ∧ (3 / 2 : ℝ) + 1 / 2 = 1 + 1) ∧
    -- `ε` is positive and discounted by the event price `(1/2)^t` it is a martingale
    ((∀ t : ℕ, (0 : ℝ) < 2 ^ t) ∧
      ∀ t : ℕ, (1 / 2 : ℝ) ^ t * 2 ^ t = (1 / 2) ^ (t + 1) * 2 ^ (t + 1)) ∧
    -- `ε` preserves the one-period asset span (the security pays no dividend)
    (∀ t : ℕ, Set.range (fun h : ℝ => (2 : ℝ) ^ (t + 1) * h)
      = Set.range fun h : ℝ => ((2 : ℝ) ^ (t + 1) + 2 ^ (t + 1)) * h) ∧
    -- at `p + ε`, under any nonnegative bounds `D'`, household 1 can consume `2` for ever
    (∀ D' : ℕ → ℝ, (∀ t, 0 ≤ D' t) → ∃ h : ℕ → ℝ,
      (2 : ℝ) + (2 ^ 0 + 2 ^ 0) * h 0 = 1 + 2 ∧
      (∀ t : ℕ, (2 : ℝ) + (2 ^ (t + 1) + 2 ^ (t + 1)) * h (t + 1)
        = 1 + (2 ^ (t + 1) + 2 ^ (t + 1)) * h t) ∧
      ∀ t : ℕ, -D' t ≤ (2 ^ (t + 1) + 2 ^ (t + 1)) * h t) ∧
    -- not an equilibrium at `p + ε`
    ∀ h, ¬ WerOpt (fun t => 2 ^ t + 2 ^ t) 2 2 (fun _ => 3 / 2) h := by
  have hm : ∀ t : ℕ, (1 / 2 : ℝ) ^ t * 2 ^ t = 1 := fun t => by rw [← mul_pow]; norm_num
  refine ⟨⟨?_, ?_, fun t => by ring, by norm_num⟩,
    ⟨fun t => by positivity, fun t => by rw [hm, hm]⟩, fun t => ?_, fun D' hD' => ?_,
    fun h H => ?_⟩
  · have := werOpt_const (p0 := 1) (w0 := 1) (D := 2) one_ne_zero (by norm_num) (by norm_num)
    rw [show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num] at this
    simpa using this
  · have := werOpt_const (p0 := 1) (w0 := -1) (D := 2) one_ne_zero (by norm_num) (by norm_num)
    rw [show (1 : ℝ) + -1 / 2 = 1 / 2 by norm_num] at this
    simpa using this
  · ext x
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨h / 2, by ring⟩
    · rintro ⟨h, rfl⟩
      exact ⟨2 * h, by ring⟩
  · have h2 : ∀ t : ℕ, ((2 : ℝ) ^ (t + 1) + 2 ^ (t + 1)) * (1 / 2 ^ (t + 1)) = 2 := fun t => by
      have : (2 : ℝ) ^ (t + 1) ≠ 0 := by positivity
      field_simp
      ring
    refine ⟨fun t => 1 / 2 ^ (t + 1), by norm_num, fun t => ?_, fun t => ?_⟩
    · have e : ((2 : ℝ) ^ (t + 1) + 2 ^ (t + 1)) * (1 / 2 ^ (t + 1 + 1)) = 1 := by
        have : (2 : ℝ) ^ (t + 1) ≠ 0 := by positivity
        rw [pow_succ (2 : ℝ) (t + 1)]
        field_simp
        ring
      rw [e, h2]
      norm_num
    · rw [h2]
      linarith [hD' t]
  · have e : (fun t : ℕ => (2 : ℝ) ^ t + 2 ^ t) = fun t => 2 * 2 ^ t := by funext t; ring
    rw [e] at H
    have hb := werB_const (p0 := 2) (w0 := 2) (D := 2) two_ne_zero (by norm_num) (by norm_num)
    rw [show (1 : ℝ) + 2 / 2 = 2 by norm_num] at hb
    exact absurd (H.2 _ _ hb)
      (not_le.2 (Vw_const_lt (a := 3 / 2) (b := 2) (by norm_num) (by norm_num)))

#print axioms werner_theorem3_counterexample

end WernerZeroSupply
